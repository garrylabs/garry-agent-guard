#!/usr/bin/env python3
"""Reproducible Python ctypes latency benchmark for garry-agent-guard (stdlib only)."""

import ctypes
import platform
import statistics
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def load_library() -> ctypes.CDLL:
    system = platform.system()
    if system == "Windows":
        name = "garry_drawing_guard.dll"
    elif system == "Darwin":
        name = "libgarry_drawing_guard.dylib"
    else:
        name = "libgarry_drawing_guard.so"

    lib_path = ROOT / "target" / "release" / name
    if not lib_path.exists():
        raise FileNotFoundError(
            f"{lib_path} not found. Run `cargo build --release` first."
        )
    return ctypes.CDLL(str(lib_path))


class GarryGuardVerdict(ctypes.Structure):
    _fields_ = [
        ("margin_nm", ctypes.c_int64),
        ("elapsed_ns", ctypes.c_uint64),
        ("checkpoint_crc32", ctypes.c_uint32),
        ("checkpoint_bytes", ctypes.c_uint32),
        ("reason_code", ctypes.c_uint32),
        ("rule_version", ctypes.c_uint32),
        ("dag_nodes_verified", ctypes.c_uint32),
        ("axiom_id", ctypes.c_uint32),
        ("axiom_signature_crc32", ctypes.c_uint32),
        ("hypergraph_edges", ctypes.c_uint16),
        ("pipeline_stages_verified", ctypes.c_uint16),
        ("verdict_code", ctypes.c_uint8),
        ("smt_sat", ctypes.c_uint8),
        ("fsm_state", ctypes.c_uint8),
        ("l1_promoted", ctypes.c_uint8),
        ("reserved", ctypes.c_uint8 * 4),
    ]


class GarryConstraintSpec(ctypes.Structure):
    _fields_ = [
        ("lhs_var", ctypes.c_uint32),
        ("rhs_var", ctypes.c_uint32),
        ("rhs_offset", ctypes.c_int64),
        ("op", ctypes.c_uint8),
        ("reserved", ctypes.c_uint8 * 7),
    ]


class GarryCustomSystemSpec(ctypes.Structure):
    _fields_ = [
        ("rule_version", ctypes.c_uint32),
        ("constraint_count", ctypes.c_uint32),
        ("denom_var", ctypes.c_uint32),
        ("has_evidence_doc", ctypes.c_uint8),
        ("reserved", ctypes.c_uint8 * 3),
        ("constraints", GarryConstraintSpec * 32),
    ]


assert ctypes.sizeof(GarryGuardVerdict) == 56
assert ctypes.sizeof(GarryConstraintSpec) == 24
assert ctypes.sizeof(GarryCustomSystemSpec) == 784


def bench(label: str, fn, iterations: int, warmup: int = 200) -> None:
    for _ in range(warmup):
        v = fn()
        assert v.verdict_code == 1

    samples_us = []
    for _ in range(iterations):
        t0 = time.perf_counter_ns()
        v = fn()
        t1 = time.perf_counter_ns()
        assert v.verdict_code == 1
        samples_us.append((t1 - t0) / 1_000.0)

    samples_us.sort()
    p50 = statistics.median(samples_us)
    p95 = samples_us[int(iterations * 0.95)]
    p99 = samples_us[int(iterations * 0.99)]
    mean = statistics.fmean(samples_us)
    print(
        f"{label:<28} | n={iterations:<5} | mean={mean:6.2f} us | "
        f"p50={p50:6.2f} us | p95={p95:6.2f} us | p99={p99:6.2f} us"
    )


def main() -> None:
    iterations = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    lib = load_library()

    lib.garry_verify_min_threshold.argtypes = [
        ctypes.c_double,
        ctypes.c_double,
        ctypes.c_uint8,
        ctypes.c_uint32,
    ]
    lib.garry_verify_min_threshold.restype = GarryGuardVerdict

    lib.garry_verify_custom_system.argtypes = [GarryCustomSystemSpec]
    lib.garry_verify_custom_system.restype = GarryGuardVerdict

    spec = GarryCustomSystemSpec()
    spec.rule_version = 1
    spec.constraint_count = 3
    spec.denom_var = 0
    spec.has_evidence_doc = 1
    spec.constraints[0] = GarryConstraintSpec(0, 0xFFFFFFFF, 100, 1)  # v0 >= 100
    spec.constraints[1] = GarryConstraintSpec(1, 0, 50, 1)            # v1 >= v0 + 50
    spec.constraints[2] = GarryConstraintSpec(1, 0xFFFFFFFF, 500, 3)  # v1 <= 500

    print(f"Platform: {platform.system()} {platform.machine()} | Python {platform.python_version()}")
    bench(
        "min_threshold",
        lambda: lib.garry_verify_min_threshold(12.5, 10.0, 1, 1),
        iterations,
    )
    bench(
        "custom_system (3 QF_LIA)",
        lambda: lib.garry_verify_custom_system(spec),
        iterations,
    )


if __name__ == "__main__":
    main()