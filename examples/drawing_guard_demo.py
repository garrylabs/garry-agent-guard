"""ctypes example for garry_drawing_guard with optional z3/lean checks."""

import ctypes
import hashlib
import os
import platform
import re
import shutil
import subprocess
import sys
import time
import zlib

ARTIFACT_KIND_SMT2 = 1
ARTIFACT_KIND_LEAN4 = 2

ARTIFACT_STATUS_OK = 0
ARTIFACT_STATUS_PRE_SMT_GATE = 1
ARTIFACT_STATUS_TRUNCATED = 2
ARTIFACT_STATUS_INVALID_KIND = 3
ARTIFACT_STATUS_INCONCLUSIVE = 4

EXPECTED_SMT_UNSAT = 0
EXPECTED_SMT_SAT = 1
EXPECTED_SMT_SAT_AND_DENOM_UNSAT = 2
EXPECTED_SMT_NONE = 3

PROOF_ARTIFACT_CAP = 8192
MAX_CUSTOM_CONSTRAINTS = 32
VAR_NONE = 0xFFFFFFFF

OP_GT = 0
OP_GE = 1
OP_LT = 2
OP_LE = 3
OP_EQ = 4
OP_NE = 5

ALLOWED_LEAN_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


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
        ("constraints", GarryConstraintSpec * MAX_CUSTOM_CONSTRAINTS),
    ]


class GarryPatchDeadlockSpec(ctypes.Structure):
    _fields_ = [
        ("rule_version", ctypes.c_uint32),
        ("base_count", ctypes.c_uint32),
        ("patch_count", ctypes.c_uint32),
        ("bad_state_count", ctypes.c_uint32),
        ("has_evidence_doc", ctypes.c_uint8),
        ("reserved", ctypes.c_uint8 * 7),
        ("constraints", GarryConstraintSpec * MAX_CUSTOM_CONSTRAINTS),
    ]


class GarryProofArtifact(ctypes.Structure):
    _fields_ = [
        ("verdict", GarryGuardVerdict),
        ("artifact_len", ctypes.c_uint32),
        ("artifact_crc32", ctypes.c_uint32),
        ("artifact_kind", ctypes.c_uint8),
        ("artifact_status", ctypes.c_uint8),
        ("expected_smt_sat", ctypes.c_uint8),
        ("reserved", ctypes.c_uint8 * 5),
        ("bytes", ctypes.c_uint8 * PROOF_ARTIFACT_CAP),
    ]


REASONS = {
    0: "OK",
    101: "MISSING_EVIDENCE",
    102: "INVALID_NUMERIC",
    103: "SMT_INVARIANT_VIOLATED",
    104: "ARITHMETIC_OVERFLOW",
    105: "FUNNEL_DENIED",
    106: "ADVERSARY_ZERO_DIVISOR",
    107: "SMT_INCONCLUSIVE",
    108: "PATCH_DEADLOCK_BYPASSED",
    109: "PATCH_VACUOUS_DEADLOCK",
}

FSM_STATES = {4: "Completed", 5: "Failed"}


def make_patch_spec(
    base: list[tuple[int, int, int, int]],
    patch: list[tuple[int, int, int, int]],
    bad_state: list[tuple[int, int, int, int]],
    rule_version: int = 1,
    has_evidence: int = 1,
) -> GarryPatchDeadlockSpec:
    spec = GarryPatchDeadlockSpec()
    spec.rule_version = rule_version
    spec.base_count = len(base)
    spec.patch_count = len(patch)
    spec.bad_state_count = len(bad_state)
    spec.has_evidence_doc = has_evidence
    for idx, (lhs_var, op, rhs_var, rhs_offset) in enumerate(base + patch + bad_state):
        spec.constraints[idx] = GarryConstraintSpec(
            lhs_var=lhs_var,
            rhs_var=rhs_var,
            rhs_offset=rhs_offset,
            op=op,
        )
    return spec


def make_custom_spec(
    constraints: list[tuple[int, int, int, int]],
    denom_var: int = VAR_NONE,
    rule_version: int = 1,
    has_evidence: int = 1,
) -> GarryCustomSystemSpec:
    spec = GarryCustomSystemSpec()
    spec.rule_version = rule_version
    spec.constraint_count = len(constraints)
    spec.denom_var = denom_var
    spec.has_evidence_doc = has_evidence
    for idx, (lhs_var, op, rhs_var, rhs_offset) in enumerate(constraints):
        spec.constraints[idx] = GarryConstraintSpec(
            lhs_var=lhs_var,
            rhs_var=rhs_var,
            rhs_offset=rhs_offset,
            op=op,
        )
    return spec


def load_lib() -> tuple[ctypes.CDLL, str, str]:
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

            lib.garry_verify_taper_ratio_with_proof.argtypes = [
                ctypes.c_double,
                ctypes.c_double,
                ctypes.c_uint32,
                ctypes.c_uint32,
                ctypes.c_uint32,
                ctypes.c_uint8,
            ]
            lib.garry_verify_taper_ratio_with_proof.restype = GarryProofArtifact

            lib.garry_verify_min_threshold.argtypes = [
                ctypes.c_double,
                ctypes.c_double,
                ctypes.c_uint8,
                ctypes.c_uint32,
            ]
            lib.garry_verify_min_threshold.restype = GarryGuardVerdict

            lib.garry_verify_min_threshold_with_proof.argtypes = [
                ctypes.c_double,
                ctypes.c_double,
                ctypes.c_uint8,
                ctypes.c_uint32,
                ctypes.c_uint8,
            ]
            lib.garry_verify_min_threshold_with_proof.restype = GarryProofArtifact

            lib.garry_verify_custom_system.argtypes = [GarryCustomSystemSpec]
            lib.garry_verify_custom_system.restype = GarryGuardVerdict

            lib.garry_verify_custom_system_with_proof.argtypes = [
                GarryCustomSystemSpec,
                ctypes.c_uint8,
            ]
            lib.garry_verify_custom_system_with_proof.restype = GarryProofArtifact

            lib.garry_verify_patch_deadlock.argtypes = [GarryPatchDeadlockSpec]
            lib.garry_verify_patch_deadlock.restype = GarryGuardVerdict

            lib.garry_verify_patch_deadlock_with_proof.argtypes = [
                GarryPatchDeadlockSpec,
                ctypes.c_uint8,
            ]
            lib.garry_verify_patch_deadlock_with_proof.restype = GarryProofArtifact
            return lib, root, path

    print(f"Library not found: {name}. Run `cargo build --release` first.")
    sys.exit(1)


def show(case: str, inputs: str, v: GarryGuardVerdict) -> None:
    verdict = "PASS" if v.verdict_code == 1 else "FAIL_CLOSED"
    reason = REASONS.get(v.reason_code, f"CODE_{v.reason_code}")
    fsm = FSM_STATES.get(v.fsm_state, f"STATE_{v.fsm_state}")
    margin_mm = v.margin_nm / 1_000_000.0

    print(f"[{verdict}] {case}")
    print(f"  input   : {inputs}")
    print(
        f"  reason  : {reason} (margin={margin_mm:+.4f} mm, dag={v.dag_nodes_verified}/3, "
        f"l1={v.l1_promoted}, edges={v.hypergraph_edges}, pipe={v.pipeline_stages_verified}, "
        f"fsm={fsm}, rule=v{v.rule_version})"
    )
    print(
        f"  seal    : ax={v.axiom_id}:0x{v.axiom_signature_crc32:08X}, "
        f"crc32=0x{v.checkpoint_crc32:08X} ({v.checkpoint_bytes} B), "
        f"kernel={v.elapsed_ns / 1000.0:.2f} us"
    )


def audit_lean_axioms(
    stdout: str,
    theorem_names: list[str],
    namespace: str = "",
) -> str:
    assert "sorryAx" not in stdout, f"sorryAx detected in Lean output:\n{stdout}"
    found_axioms: set[str] = set()
    for raw_name in theorem_names:
        name = f"{namespace}.{raw_name}" if namespace else raw_name
        assert name in stdout, f"Missing #print axioms output for {name}:\n{stdout}"
        match = re.search(rf"'{re.escape(name)}' depends on axioms: \[([^\]]+)\]", stdout)
        if match:
            for ax in (a.strip() for a in match.group(1).split(",")):
                assert ax in ALLOWED_LEAN_AXIOMS, f"Disallowed axiom {ax} for {name}"
                found_axioms.add(ax)
        else:
            assert f"'{name}' does not depend on any axioms" in stdout, (
                f"Unexpected axiom line for {name}:\n{stdout}"
            )
    if not found_axioms:
        return "0 axioms, 0 sorryAx"
    return f"axioms={sorted(found_axioms)}, 0 sorryAx"


def verify_and_write_artifact(
    out_dir: str,
    stem: str,
    art: GarryProofArtifact,
    z3_bin: str | None,
    lean_bin: str | None,
) -> str | None:
    ext = "smt2" if art.artifact_kind == ARTIFACT_KIND_SMT2 else "lean"

    if art.artifact_status == ARTIFACT_STATUS_PRE_SMT_GATE:
        assert art.artifact_len == 0
        if ext == "smt2":
            print("  proof   : N/A (rejected at pre-SMT gate; sealed in CRC-32 checkpoint)")
        return None

    assert art.artifact_status == ARTIFACT_STATUS_OK and art.artifact_len > 0, (
        f"Unexpected artifact status {art.artifact_status} for {stem}.{ext}"
    )
    raw = bytes(art.bytes[: art.artifact_len])
    py_crc = zlib.crc32(raw) & 0xFFFFFFFF
    assert py_crc == art.artifact_crc32, (
        f"CRC32 mismatch on {stem}: rust=0x{art.artifact_crc32:08X}, py=0x{py_crc:08X}"
    )

    out_path = os.path.join(out_dir, f"{stem}.{ext}")
    with open(out_path, "wb") as f:
        f.write(raw)

    status = "emitted + crc32 ok"
    if ext == "smt2" and z3_bin:
        proc = subprocess.run([z3_bin, out_path], capture_output=True, text=True, check=True)
        lines = [ln.strip() for ln in proc.stdout.strip().splitlines() if ln.strip()]
        if art.expected_smt_sat == EXPECTED_SMT_UNSAT:
            assert lines == ["unsat"], f"Z3 mismatch on {stem}: {lines}"
            status = "z3 verified (unsat)"
        elif art.expected_smt_sat == EXPECTED_SMT_SAT:
            assert lines == ["sat"], f"Z3 mismatch on {stem}: {lines}"
            status = "z3 verified (sat)"
        elif art.expected_smt_sat == EXPECTED_SMT_SAT_AND_DENOM_UNSAT:
            assert lines == ["sat", "unsat"], f"Z3 mismatch on {stem}: {lines}"
            status = "z3 verified (sat + forbidden unsat)"
    elif ext == "lean" and lean_bin:
        text = raw.decode("utf-8")
        theorems = re.findall(r"^theorem\s+([A-Za-z0-9_]+)\s*:", text, flags=re.MULTILINE)
        assert theorems, f"No theorem found in {stem}.lean"
        proc = subprocess.run(
            [lean_bin, "-DwarningAsError=true", out_path],
            capture_output=True,
            text=True,
            check=True,
        )
        ax_summary = audit_lean_axioms(proc.stdout, theorems)
        status = f"lean4 verified ({len(theorems)} thm, {ax_summary})"

    print(f"  proof   : {os.path.basename(out_path)} ({art.artifact_len} B, crc=0x{py_crc:08X}) -> {status}")
    return out_path


def run_tamper_test(out_dir: str, smt_path: str, lean_path: str, z3_bin: str | None, lean_bin: str | None) -> None:
    print("[TAMPER AUDIT] Mutating compliant proof to confirm external verifiers reject forgery")
    if z3_bin:
        tampered_smt = os.path.join(out_dir, "_tampered_check.smt2")
        try:
            src = open(smt_path, "r", encoding="utf-8").read()
            mutated = src.replace("305000000", "299400000", 1)
            assert mutated != src
            with open(tampered_smt, "w", encoding="utf-8") as f:
                f.write(mutated)
            proc = subprocess.run([z3_bin, tampered_smt], capture_output=True, text=True, check=True)
            first = proc.stdout.strip().splitlines()[0].strip()
            assert first == "unsat", f"Tampered SMT was not rejected: {proc.stdout}"
            print(f"  z3      : forged PASS rejected (flipped sat -> {first})")
        finally:
            if os.path.exists(tampered_smt):
                os.remove(tampered_smt)

    if lean_bin:
        tampered_lean = os.path.join(out_dir, "_tampered_check.lean")
        try:
            src = open(lean_path, "r", encoding="utf-8").read()
            mutated = src.replace("305000000", "299400000", 1)
            assert mutated != src
            with open(tampered_lean, "w", encoding="utf-8") as f:
                f.write(mutated)
            proc = subprocess.run(
                [lean_bin, "-DwarningAsError=true", tampered_lean],
                capture_output=True,
                text=True,
            )
            assert proc.returncode != 0, "Tampered Lean 4 file unexpectedly exited 0!"
            print(f"  lean4   : forged PASS rejected (exit {proc.returncode})")
        finally:
            if os.path.exists(tampered_lean):
                os.remove(tampered_lean)
    print()


def audit_tier1_lean_module(root: str, lean_bin: str | None) -> str:
    tier1_path = os.path.join(root, "formal_proofs", "GarryAgentGuardTier1.lean")
    assert os.path.isfile(tier1_path), f"Missing Tier-I Lean module: {tier1_path}"
    text = open(tier1_path, "r", encoding="utf-8").read()
    theorems = re.findall(r"^theorem\s+([A-Za-z0-9_]+)\b", text, flags=re.MULTILINE)
    assert theorems, "No theorems found in GarryAgentGuardTier1.lean"
    ns_match = re.search(r"^namespace\s+([A-Za-z0-9_.]+)", text, flags=re.MULTILINE)
    ns = ns_match.group(1) if ns_match else ""

    print("[TIER-I LEAN AUDIT] formal_proofs/GarryAgentGuardTier1.lean")
    if lean_bin:
        proc = subprocess.run(
            [lean_bin, "-DwarningAsError=true", tier1_path],
            capture_output=True,
            text=True,
            check=True,
        )
        ax_summary = audit_lean_axioms(proc.stdout, theorems, namespace=ns)
        print(f"  lean4   : {len(theorems)} theorems verified ({ax_summary})")
    else:
        print(f"  lean4   : skipped (lean not on PATH; {len(theorems)} theorems declared)")
    print()
    return tier1_path


def audit_static_clean_lean(lean_paths: list[str]) -> None:
    for path in lean_paths:
        with open(path, "r", encoding="utf-8") as f:
            for lineno, line in enumerate(f, start=1):
                code = line.split("--", 1)[0]
                assert not re.search(r"^\s*(?:private\s+)?axiom\b", code), (
                    f"Custom axiom prohibited at {path}:{lineno}"
                )
                assert not re.search(r"\b(sorry|sorryAx|admit)\b", code), (
                    f"Unproven placeholder prohibited at {path}:{lineno}"
                )
    print(f"[STATIC LEAN SCAN] {len(lean_paths)} files clean (0 custom axiom, 0 sorry, 0 admit)")
    print()


def write_sha256_manifest(root: str, artifact_paths: list[str]) -> str:
    entries: list[tuple[str, str]] = []
    for path in artifact_paths:
        rel = os.path.relpath(path, root).replace("\\", "/")
        digest = hashlib.sha256(open(path, "rb").read()).hexdigest()
        entries.append((rel, digest))
    entries.sort(key=lambda item: item[0])

    manifest_path = os.path.join(root, "SHA256SUMS.txt")
    with open(manifest_path, "w", encoding="utf-8", newline="\n") as f:
        for rel, digest in entries:
            f.write(f"{digest}  {rel}\n")

    print(f"[SHA256 MANIFEST] SHA256SUMS.txt updated ({len(entries)} artifacts sealed)")
    print()
    return manifest_path


def main() -> None:
    lib, root, lib_path = load_lib()
    out_dir = os.path.join(root, "garry_workspace", "proofs")
    os.makedirs(out_dir, exist_ok=True)
    for old_name in os.listdir(out_dir):
        if old_name.endswith((".smt2", ".lean")):
            os.remove(os.path.join(out_dir, old_name))
    z3_bin = shutil.which("z3")
    lean_bin = shutil.which("lean")

    # Custom specs passed over C-ABI
    fin_overdraft_spec = make_custom_spec(
        [
            (0, OP_EQ, VAR_NONE, 1000),  # balance_before = 1000
            (1, OP_EQ, 0, -1250),        # balance_after = balance_before - 1250
            (1, OP_GE, VAR_NONE, 0),     # balance_after >= 0
        ],
        denom_var=VAR_NONE,
        rule_version=1,
    )
    ind_zero_div_spec = make_custom_spec(
        [
            (0, OP_GE, VAR_NONE, 500),   # load >= 500
            (1, OP_LE, VAR_NONE, 100),   # area in [0, 100] (0 reachable!)
        ],
        denom_var=1,
        rule_version=2,
    )
    fin_valid_spec = make_custom_spec(
        [
            (0, OP_EQ, VAR_NONE, 1000),  # balance_before = 1000
            (1, OP_EQ, 0, -350),         # balance_after = balance_before - 350
            (1, OP_GE, VAR_NONE, 0),     # balance_after >= 0
        ],
        denom_var=0,
        rule_version=1,
    )

    cases = [
        (
            "taper_fail_drift",
            "hull_bilge_taper (below 1:3 boundary)",
            "len=299.4 mm, height=100.0 mm, min_ratio=3:1",
            lambda: lib.garry_verify_taper_ratio(299.4, 100.0, 3, 1, 20),
            lambda k: lib.garry_verify_taper_ratio_with_proof(299.4, 100.0, 3, 1, 20, k),
        ),
        (
            "shaft_missing_evidence",
            "shaft_strength (missing calc sheet)",
            "actual=520.0 mm, required=None, has_evidence=0",
            lambda: lib.garry_verify_min_threshold(520.0, float("nan"), 0, 1),
            lambda k: lib.garry_verify_min_threshold_with_proof(520.0, float("nan"), 0, 1, k),
        ),
        (
            "shaft_nan_input",
            "shaft_strength (NaN extraction)",
            "actual=NaN, required=400.0 mm, has_evidence=1",
            lambda: lib.garry_verify_min_threshold(float("nan"), 400.0, 1, 1),
            lambda k: lib.garry_verify_min_threshold_with_proof(float("nan"), 400.0, 1, 1, k),
        ),
        (
            "taper_pass_compliant",
            "hull_bilge_taper (compliant)",
            "len=305.0 mm, height=100.0 mm, min_ratio=3:1",
            lambda: lib.garry_verify_taper_ratio(305.0, 100.0, 3, 1, 20),
            lambda k: lib.garry_verify_taper_ratio_with_proof(305.0, 100.0, 3, 1, 20, k),
        ),
        (
            "shaft_pass_compliant",
            "shaft_strength (compliant)",
            "actual=520.0 mm, required=480.0 mm, has_evidence=1",
            lambda: lib.garry_verify_min_threshold(520.0, 480.0, 1, 1),
            lambda k: lib.garry_verify_min_threshold_with_proof(520.0, 480.0, 1, 1, k),
        ),
        (
            "custom_fin_overdraft",
            "custom_tier1 [MOD::FIN] settlement overdraft (unsat)",
            "v0=1000, v1=v0-1250, v1>=0",
            lambda: lib.garry_verify_custom_system(fin_overdraft_spec),
            lambda k: lib.garry_verify_custom_system_with_proof(fin_overdraft_spec, k),
        ),
        (
            "custom_ind_zero_div",
            "custom_tier1 [MOD::IND] zero-divisor self-refutation",
            "v0>=500, v1<=100, denom=v1",
            lambda: lib.garry_verify_custom_system(ind_zero_div_spec),
            lambda k: lib.garry_verify_custom_system_with_proof(ind_zero_div_spec, k),
        ),
        (
            "custom_fin_valid",
            "custom_tier1 [MOD::FIN] settlement conservation (pass)",
            "v0=1000, v1=v0-350, v1>=0, denom=v0",
            lambda: lib.garry_verify_custom_system(fin_valid_spec),
            lambda k: lib.garry_verify_custom_system_with_proof(fin_valid_spec, k),
        ),
    ]

    escrow_base = [
        (0, OP_GE, VAR_NONE, 100),   # escrow_balance >= 100
        (0, OP_LE, VAR_NONE, 1000),  # escrow_balance <= 1000
        (1, OP_GE, VAR_NONE, 1),     # payout >= 1
        (2, OP_EQ, 0, -50),          # net_available = escrow_balance - 50
    ]
    escrow_bad = [(1, OP_GT, 2, 0)]  # forbidden: payout > net_available

    patch_bypassed_spec = make_patch_spec(escrow_base, [(1, OP_LE, 0, 0)], escrow_bad, rule_version=1)
    patch_sealed_spec = make_patch_spec(escrow_base, [(1, OP_LE, 2, 0)], escrow_bad, rule_version=2)
    patch_vacuous_spec = make_patch_spec(escrow_base, [(0, OP_LE, VAR_NONE, 50)], escrow_bad, rule_version=3)

    cases.extend(
        [
            (
                "patch_deadlock_bypassed",
                "patch_deadlock [MOD::SEC] superficial patch bypassed",
                "base(escrow in [100,1000], net=escrow-50) + patch(payout<=escrow) + bad(payout>net)",
                lambda: lib.garry_verify_patch_deadlock(patch_bypassed_spec),
                lambda k: lib.garry_verify_patch_deadlock_with_proof(patch_bypassed_spec, k),
            ),
            (
                "patch_deadlock_sealed",
                "patch_deadlock [MOD::SEC] hardened patch mathematically sealed",
                "base(escrow in [100,1000], net=escrow-50) + patch(payout<=net) + bad(payout>net)",
                lambda: lib.garry_verify_patch_deadlock(patch_sealed_spec),
                lambda k: lib.garry_verify_patch_deadlock_with_proof(patch_sealed_spec, k),
            ),
            (
                "patch_deadlock_vacuous",
                "patch_deadlock [MOD::SEC] vacuous patch deadlocks liveness",
                "base(escrow in [100,1000], net=escrow-50) + patch(escrow<=50) + bad(payout>net)",
                lambda: lib.garry_verify_patch_deadlock(patch_vacuous_spec),
                lambda k: lib.garry_verify_patch_deadlock_with_proof(patch_vacuous_spec, k),
            ),
        ]
    )

    saved: dict[str, str] = {}
    for stem, title, desc, run_verdict, run_proof in cases:
        v = run_verdict()
        show(title, desc, v)
        for kind in (ARTIFACT_KIND_SMT2, ARTIFACT_KIND_LEAN4):
            art = run_proof(kind)
            assert art.verdict.verdict_code == v.verdict_code
            assert art.verdict.reason_code == v.reason_code
            assert art.verdict.checkpoint_crc32 == v.checkpoint_crc32
            path = verify_and_write_artifact(out_dir, stem, art, z3_bin, lean_bin)
            if path:
                saved[f"{stem}.{ 'smt2' if kind == ARTIFACT_KIND_SMT2 else 'lean' }"] = path
        print()

    if "taper_pass_compliant.smt2" in saved and "taper_pass_compliant.lean" in saved:
        run_tamper_test(
            out_dir,
            saved["taper_pass_compliant.smt2"],
            saved["taper_pass_compliant.lean"],
            z3_bin,
            lean_bin,
        )

    tier1_lean_path = audit_tier1_lean_module(root, lean_bin)
    lean_artifacts = [tier1_lean_path] + [p for k, p in saved.items() if k.endswith(".lean")]
    audit_static_clean_lean(lean_artifacts)
    write_sha256_manifest(root, [lib_path, tier1_lean_path] + list(saved.values()))

    iters = 1000
    t0 = time.perf_counter_ns()
    for _ in range(iters):
        lib.garry_verify_taper_ratio(299.4, 100.0, 3, 1, 20)
    mean_us = (time.perf_counter_ns() - t0) / iters / 1000.0
    print(f"benchmark ({iters} calls via Python ctypes): {mean_us:.2f} us/verdict")


if __name__ == "__main__":
    main()