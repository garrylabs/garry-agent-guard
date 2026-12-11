"""MOD::FIN ctypes example: swarmed settlement axioms and escrow patch deadlock."""

import ctypes
import os
import platform
import re
import shutil
import subprocess
import sys
import zlib

ARTIFACT_KIND_SMT2 = 1
ARTIFACT_KIND_LEAN4 = 2
ARTIFACT_STATUS_OK = 0
ARTIFACT_STATUS_PRE_SMT_GATE = 1
EXPECTED_SMT_UNSAT = 0
EXPECTED_SMT_SAT = 1
EXPECTED_SMT_SAT_AND_DENOM_UNSAT = 2

PROOF_ARTIFACT_CAP = 8192
MAX_CUSTOM_CONSTRAINTS = 32
MAX_SWARM_AXIOMS = 8
MAX_STATE_CONSTRAINTS = 16
VAR_NONE = 0xFFFFFFFF

OP_GT, OP_GE, OP_LT, OP_LE, OP_EQ, OP_NE = 0, 1, 2, 3, 4, 5
MASK_FIN_SETTLEMENT = 1 << 0
MASK_IND_THERMAL = 1 << 4
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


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


class GarrySwarmAxiomSpec(ctypes.Structure):
    _fields_ = [
        ("semantic_mask", ctypes.c_uint64),
        ("constraint", GarryConstraintSpec),
        ("key", ctypes.c_uint8 * 32),
        ("key_len", ctypes.c_uint8),
        ("reserved", ctypes.c_uint8 * 7),
    ]


class GarrySwarmVerifySpec(ctypes.Structure):
    _fields_ = [
        ("problem_mask", ctypes.c_uint64),
        ("rule_version", ctypes.c_uint32),
        ("axiom_count", ctypes.c_uint32),
        ("state_count", ctypes.c_uint32),
        ("denom_var", ctypes.c_uint32),
        ("has_evidence_doc", ctypes.c_uint8),
        ("reserved", ctypes.c_uint8 * 7),
        ("axioms", GarrySwarmAxiomSpec * MAX_SWARM_AXIOMS),
        ("state_constraints", GarryConstraintSpec * MAX_STATE_CONSTRAINTS),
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
    103: "SMT_INVARIANT_VIOLATED",
    105: "FUNNEL_DENIED",
    106: "ADVERSARY_ZERO_DIVISOR",
    108: "PATCH_DEADLOCK_BYPASSED",
    109: "PATCH_VACUOUS_DEADLOCK",
}


def make_constraint(lhs: int, op: int, rhs: int, offset: int) -> GarryConstraintSpec:
    return GarryConstraintSpec(lhs_var=lhs, rhs_var=rhs, rhs_offset=offset, op=op)


def make_axiom(name: str, mask: int, c: GarryConstraintSpec) -> GarrySwarmAxiomSpec:
    raw = name.encode("ascii")[:32]
    ax = GarrySwarmAxiomSpec()
    ax.semantic_mask = mask
    ax.constraint = c
    ax.key_len = len(raw)
    for i, b in enumerate(raw):
        ax.key[i] = b
    return ax


def make_swarm_spec(
    mask: int,
    axioms: list[GarrySwarmAxiomSpec],
    state: list[GarryConstraintSpec],
    denom_var: int = VAR_NONE,
    rule_version: int = 1,
) -> GarrySwarmVerifySpec:
    spec = GarrySwarmVerifySpec()
    spec.problem_mask = mask
    spec.rule_version = rule_version
    spec.axiom_count = len(axioms)
    spec.state_count = len(state)
    spec.denom_var = denom_var
    spec.has_evidence_doc = 1
    for i, ax in enumerate(axioms):
        spec.axioms[i] = ax
    for i, st in enumerate(state):
        spec.state_constraints[i] = st
    return spec


def make_patch_spec(
    base: list[GarryConstraintSpec],
    patch: list[GarryConstraintSpec],
    bad: list[GarryConstraintSpec],
    rule_version: int = 1,
) -> GarryPatchDeadlockSpec:
    spec = GarryPatchDeadlockSpec()
    spec.rule_version = rule_version
    spec.base_count = len(base)
    spec.patch_count = len(patch)
    spec.bad_state_count = len(bad)
    spec.has_evidence_doc = 1
    for i, c in enumerate(base + patch + bad):
        spec.constraints[i] = c
    return spec


def load_lib() -> tuple[ctypes.CDLL, str]:
    sys_name = platform.system()
    lib_name = (
        "garry_drawing_guard.dll"
        if sys_name == "Windows"
        else ("libgarry_drawing_guard.dylib" if sys_name == "Darwin" else "libgarry_drawing_guard.so")
    )
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    for build in ("release", "debug"):
        path = os.path.join(root, "target", build, lib_name)
        if os.path.isfile(path):
            lib = ctypes.CDLL(path)
            lib.garry_verify_swarm_system_with_proof.argtypes = [GarrySwarmVerifySpec, ctypes.c_uint8]
            lib.garry_verify_swarm_system_with_proof.restype = GarryProofArtifact
            lib.garry_verify_patch_deadlock_with_proof.argtypes = [GarryPatchDeadlockSpec, ctypes.c_uint8]
            lib.garry_verify_patch_deadlock_with_proof.restype = GarryProofArtifact
            return lib, root
    print(f"Library not found: {lib_name}. Run `cargo build --release` first.")
    sys.exit(1)


def check_artifact(out_dir: str, stem: str, art: GarryProofArtifact, z3_bin: str | None, lean_bin: str | None) -> None:
    ext = "smt2" if art.artifact_kind == ARTIFACT_KIND_SMT2 else "lean"
    if art.artifact_status == ARTIFACT_STATUS_PRE_SMT_GATE:
        assert art.artifact_len == 0
        if ext == "smt2":
            print("  proof   : N/A (rejected at funnel/pre-SMT gate)")
        return

    assert art.artifact_status == ARTIFACT_STATUS_OK and art.artifact_len > 0
    raw = bytes(art.bytes[: art.artifact_len])
    crc = zlib.crc32(raw) & 0xFFFFFFFF
    assert crc == art.artifact_crc32
    path = os.path.join(out_dir, f"{stem}.{ext}")
    with open(path, "wb") as f:
        f.write(raw)

    status = "emitted + crc32 ok"
    if ext == "smt2" and z3_bin:
        out = subprocess.run([z3_bin, path], capture_output=True, text=True, check=True).stdout
        lines = [ln.strip() for ln in out.strip().splitlines() if ln.strip()]
        if art.expected_smt_sat == EXPECTED_SMT_UNSAT:
            assert lines == ["unsat"], lines
            status = "z3 verified (unsat)"
        elif art.expected_smt_sat == EXPECTED_SMT_SAT:
            assert lines == ["sat"], lines
            status = "z3 verified (sat)"
        elif art.expected_smt_sat == EXPECTED_SMT_SAT_AND_DENOM_UNSAT:
            assert lines == ["sat", "unsat"], lines
            status = "z3 verified (sat + forbidden unsat)"
    elif ext == "lean" and lean_bin:
        text = raw.decode("utf-8")
        thms = re.findall(r"^theorem\s+([A-Za-z0-9_]+)\s*:", text, flags=re.MULTILINE)
        assert thms
        out = subprocess.run([lean_bin, "-DwarningAsError=true", path], capture_output=True, text=True, check=True).stdout
        assert "sorryAx" not in out
        for name in thms:
            m = re.search(rf"'{re.escape(name)}' depends on axioms: \[([^\]]+)\]", out)
            if m:
                for ax in (a.strip() for a in m.group(1).split(",")):
                    assert ax in ALLOWED_AXIOMS, ax
        status = f"lean4 verified ({len(thms)} thm, 0 sorryAx)"
    print(f"  proof   : {stem}.{ext} ({art.artifact_len} B, crc=0x{crc:08X}) -> {status}")


def main() -> None:
    lib, root = load_lib()
    out_dir = os.path.join(root, "garry_workspace", "proofs", "fin_demo")
    os.makedirs(out_dir, exist_ok=True)
    for fn in os.listdir(out_dir):
        if fn.endswith((".smt2", ".lean")):
            os.remove(os.path.join(out_dir, fn))
    z3_bin, lean_bin = shutil.which("z3"), shutil.which("lean")

    # Swarmed L2 pool: 3 MOD::FIN axioms + 1 off-domain MOD::IND axiom (must be ignored by funnel).
    # v0 = vault_assets, v1 = payout, v2 = fee, v3 = unrelated_sensor
    swarm_pool = [
        make_axiom("fin_reserve_floor", MASK_FIN_SETTLEMENT, make_constraint(0, OP_GE, 1, 100)),
        make_axiom("fin_fee_min", MASK_FIN_SETTLEMENT, make_constraint(2, OP_GE, VAR_NONE, 5)),
        make_axiom("fin_payout_pos", MASK_FIN_SETTLEMENT, make_constraint(1, OP_GE, VAR_NONE, 1)),
        make_axiom("ind_thermal_offdomain", MASK_IND_THERMAL, make_constraint(3, OP_LE, VAR_NONE, 80)),
    ]

    cases = [
        (
            "fin_unswarmed_domain",
            "MOD::FIN fail-closed on unmatched domain mask",
            "mask=0x0 -> funnel rejects all 4 axioms",
            lambda k: lib.garry_verify_swarm_system_with_proof(
                make_swarm_spec(0, swarm_pool, [make_constraint(0, OP_EQ, VAR_NONE, 1000)], denom_var=0),
                k,
            ),
            0,
            105,
        ),
        (
            "fin_reserve_breach",
            "MOD::FIN swarmed reserve floor catches payout breach",
            "vault=1000, payout=950, fee=10 (violates vault >= payout + 100)",
            lambda k: lib.garry_verify_swarm_system_with_proof(
                make_swarm_spec(
                    MASK_FIN_SETTLEMENT,
                    swarm_pool,
                    [
                        make_constraint(0, OP_EQ, VAR_NONE, 1000),
                        make_constraint(1, OP_EQ, VAR_NONE, 950),
                        make_constraint(2, OP_EQ, VAR_NONE, 10),
                    ],
                    denom_var=0,
                ),
                k,
            ),
            0,
            103,
        ),
        (
            "fin_settlement_pass",
            "MOD::FIN compliant settlement (off-domain thermal axiom filtered out)",
            "vault=1000, payout=850, fee=15, unrelated_v3=999 (>80 ignored)",
            lambda k: lib.garry_verify_swarm_system_with_proof(
                make_swarm_spec(
                    MASK_FIN_SETTLEMENT,
                    swarm_pool,
                    [
                        make_constraint(0, OP_EQ, VAR_NONE, 1000),
                        make_constraint(1, OP_EQ, VAR_NONE, 850),
                        make_constraint(2, OP_EQ, VAR_NONE, 15),
                        make_constraint(3, OP_EQ, VAR_NONE, 999),
                    ],
                    denom_var=0,
                ),
                k,
            ),
            1,
            0,
        ),
        (
            "fin_fee_patch_bypassed",
            "MOD::FIN patch deadlock catches leaky settlement fee patch",
            "base(bal in [500,5000], cap=bal-200) + patch(withdraw<=bal) + bad(withdraw>cap)",
            lambda k: lib.garry_verify_patch_deadlock_with_proof(
                make_patch_spec(
                    [
                        make_constraint(0, OP_GE, VAR_NONE, 500),
                        make_constraint(0, OP_LE, VAR_NONE, 5000),
                        make_constraint(1, OP_GE, VAR_NONE, 1),
                        make_constraint(2, OP_EQ, 0, -200),
                    ],
                    [make_constraint(1, OP_LE, 0, 0)],
                    [make_constraint(1, OP_GT, 2, 0)],
                    rule_version=1,
                ),
                k,
            ),
            0,
            108,
        ),
        (
            "fin_fee_patch_sealed",
            "MOD::FIN patch deadlock certifies hardened settlement cap",
            "base(bal in [500,5000], cap=bal-200) + patch(withdraw<=cap) + bad(withdraw>cap)",
            lambda k: lib.garry_verify_patch_deadlock_with_proof(
                make_patch_spec(
                    [
                        make_constraint(0, OP_GE, VAR_NONE, 500),
                        make_constraint(0, OP_LE, VAR_NONE, 5000),
                        make_constraint(1, OP_GE, VAR_NONE, 1),
                        make_constraint(2, OP_EQ, 0, -200),
                    ],
                    [make_constraint(1, OP_LE, 2, 0)],
                    [make_constraint(1, OP_GT, 2, 0)],
                    rule_version=2,
                ),
                k,
            ),
            1,
            0,
        ),
    ]

    for stem, title, desc, run_fn, exp_verdict, exp_reason in cases:
        smt_art = run_fn(ARTIFACT_KIND_SMT2)
        lean_art = run_fn(ARTIFACT_KIND_LEAN4)
        v = smt_art.verdict
        assert v.verdict_code == exp_verdict and v.reason_code == exp_reason
        assert lean_art.verdict.checkpoint_crc32 == v.checkpoint_crc32
        tag = "PASS" if v.verdict_code == 1 else "FAIL_CLOSED"
        print(f"[{tag}] {title}")
        print(f"  input   : {desc}")
        print(
            f"  meta    : reason={REASONS.get(v.reason_code, v.reason_code)}, l1={v.l1_promoted}, "
            f"edges={v.hypergraph_edges}, pipe={v.pipeline_stages_verified}, "
            f"ax={v.axiom_id}:0x{v.axiom_signature_crc32:08X}, crc32=0x{v.checkpoint_crc32:08X}"
        )
        check_artifact(out_dir, stem, smt_art, z3_bin, lean_bin)
        check_artifact(out_dir, stem, lean_art, z3_bin, lean_bin)
        print()


if __name__ == "__main__":
    main()