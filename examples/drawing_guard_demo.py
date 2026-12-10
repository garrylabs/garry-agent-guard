"""Minimal Python ctypes example calling garry_drawing_guard."""

import ctypes
import os
import platform
import sys
import time


class GarryGuardVerdict(ctypes.Structure):
    _fields_ = [
        ("margin_nm", ctypes.c_int64),
        ("elapsed_ns", ctypes.c_uint64),
        ("checkpoint_crc32", ctypes.c_uint32),
        ("checkpoint_bytes", ctypes.c_uint32),
        ("reason_code", ctypes.c_uint32),
        ("rule_version", ctypes.c_uint32),
        ("dag_nodes_verified", ctypes.c_uint32),
        ("verdict_code", ctypes.c_uint8),
        ("smt_sat", ctypes.c_uint8),
        ("fsm_state", ctypes.c_uint8),
        ("l1_promoted", ctypes.c_uint8),
    ]


REASONS = {
    0: "OK",
    101: "MISSING_EVIDENCE",
    102: "INVALID_NUMERIC",
    103: "SMT_INVARIANT_VIOLATED",
    104: "ARITHMETIC_OVERFLOW",
    105: "FUNNEL_DENIED",
}

FSM_STATES = {4: "Completed", 5: "Failed"}


def load_lib() -> ctypes.CDLL:
    system = platform.system()
    if system == "Windows":
        name = "garry_drawing_guard.dll"
    elif system == "Darwin":
        name = "libgarry_drawing_guard.dylib"
    else:
        name = "libgarry_drawing_guard.so"

    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    for build in ("release", "debug"):
        path = os.path.join(root, "target", build, name)
        if os.path.isfile(path):
            lib = ctypes.CDLL(path)
            lib.garry_verify_taper_ratio.argtypes = [
                ctypes.c_double,
                ctypes.c_double,
                ctypes.c_uint32,
                ctypes.c_uint32,
                ctypes.c_uint32,
            ]
            lib.garry_verify_taper_ratio.restype = GarryGuardVerdict
            lib.garry_verify_min_threshold.argtypes = [
                ctypes.c_double,
                ctypes.c_double,
                ctypes.c_uint8,
                ctypes.c_uint32,
            ]
            lib.garry_verify_min_threshold.restype = GarryGuardVerdict
            return lib

    print(f"Library not found: {name}. Run `cargo build --release` first.")
    sys.exit(1)


def show(case: str, inputs: str, v: GarryGuardVerdict) -> None:
    verdict = "PASS" if v.verdict_code == 1 else "FAIL_CLOSED"
    reason = REASONS.get(v.reason_code, f"CODE_{v.reason_code}")
    fsm = FSM_STATES.get(v.fsm_state, f"STATE_{v.fsm_state}")
    margin_mm = v.margin_nm / 1_000_000.0

    print(f"[{verdict}] {case}")
    print(f"  input   : {inputs}")
    print(f"  reason  : {reason} (margin={margin_mm:+.4f} mm, dag={v.dag_nodes_verified}/3, l1={v.l1_promoted}, fsm={fsm}, rule=v{v.rule_version})")
    print(f"  seal    : crc32=0x{v.checkpoint_crc32:08X} ({v.checkpoint_bytes} B), kernel={v.elapsed_ns / 1000.0:.2f} us\n")


def main() -> None:
    lib = load_lib()

    show(
        "hull_bilge_taper (below 1:3 boundary)",
        "len=299.4 mm, height=100.0 mm, min_ratio=3:1",
        lib.garry_verify_taper_ratio(299.4, 100.0, 3, 1, 20),
    )
    show(
        "shaft_strength (missing calc sheet)",
        "actual=520.0 mm, required=None, has_evidence=0",
        lib.garry_verify_min_threshold(520.0, float("nan"), 0, 1),
    )
    show(
        "shaft_strength (NaN extraction)",
        "actual=NaN, required=400.0 mm, has_evidence=1",
        lib.garry_verify_min_threshold(float("nan"), 400.0, 1, 1),
    )
    show(
        "hull_bilge_taper (compliant)",
        "len=305.0 mm, height=100.0 mm, min_ratio=3:1",
        lib.garry_verify_taper_ratio(305.0, 100.0, 3, 1, 20),
    )

    iters = 1000
    t0 = time.perf_counter_ns()
    for _ in range(iters):
        lib.garry_verify_taper_ratio(299.4, 100.0, 3, 1, 20)
    mean_us = (time.perf_counter_ns() - t0) / iters / 1000.0
    print(f"benchmark ({iters} calls via Python ctypes): {mean_us:.2f} us/verdict")


if __name__ == "__main__":
    main()