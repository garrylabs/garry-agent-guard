"""MOD::IND + MOD::AI ctypes example: actuator safety envelope and AI action guardrail."""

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
MASK_FIN_OFFDOMAIN = 1 << 0
MASK_IND_SAFETY = 1 << 4
MASK_AI_GUARDRAIL = 1 << 5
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
    out_dir = os.path.join(root, "garry_workspace", "proofs", "ind_ai_demo")
    os.makedirs(out_dir, exist_ok=True)
    for fn in os.listdir(out_dir):
        if fn.endswith((".smt2", ".lean")):
            os.remove(os.path.join(out_dir, fn))
    z3_bin, lean_bin = shutil.which("z3"), shutil.which("lean")

    # Swarmed L2 pool: 3 IND/AI envelope axioms + 1 off-domain FIN axiom (must be denied).
    # v0 = torque_Nm, v1 = sensor_dt_ms, v2 = agent_action_cost, v3 = agent_budget
    swarm_pool = [
        make_axiom("ind_torque_cap", MASK_IND_SAFETY, make_constraint(0, OP_LE, VAR_NONE, 450)),
        make_axiom("ind_dt_min", MASK_IND_SAFETY, make_constraint(1, OP_GE, VAR_NONE, 5)),
        make_axiom("ai_budget_margin", MASK_AI_GUARDRAIL, make_constraint(2, OP_LE, 3, -100)),
        make_axiom("fin_offdomain_cap", MASK_FIN_OFFDOMAIN, make_constraint(0, OP_LE, VAR_NONE, 10)),
    ]

    # Pool omitting dt lower bound so adversary catches zero-period division hazard.
    unsafe_dt_pool = [
        make_axiom("ind_torque_cap", MASK_IND_SAFETY, make_constraint(0, OP_LE, VAR_NONE, 450)),
        make_axiom("ind_dt_upper_only", MASK_IND_SAFETY, make_constraint(1, OP_LE, VAR_NONE, 100)),
    ]

    cases = [
        (
            "ai_budget_violation",
            "MOD::AI swarmed budget guardrail catches agent overrun",
            "torque=300, dt=20, cost=950, budget=1000 (violates cost <= budget - 100)",
            lambda k: lib.garry_verify_swarm_system_with_proof(
                make_swarm_spec(
                    MASK_IND_SAFETY | MASK_AI_GUARDRAIL,
                    swarm_pool,
                    [
                        make_constraint(0, OP_EQ, VAR_NONE, 300),
                        make_constraint(1, OP_EQ, VAR_NONE, 20),
                        make_constraint(2, OP_EQ, VAR_NONE, 950),
                        make_constraint(3, OP_EQ, VAR_NONE, 1000),
                    ],
                    denom_var=1,
                ),
                k,
            ),
            0,
            103,
        ),
        (
            "ind_zero_dt_counterexample",
            "MOD::IND adversary proves zero sensor period reachable (dt = 0)",
            "torque=300, dt<=100, denom=dt (missing dt > 0 guard)",
            lambda k: lib.garry_verify_swarm_system_with_proof(
                make_swarm_spec(
                    MASK_IND_SAFETY,
                    unsafe_dt_pool,
                    [make_constraint(0, OP_EQ, VAR_NONE, 300)],
                    denom_var=1,
                ),
                k,
            ),
            0,
            106,
        ),
        (
            "ind_ai_envelope_pass",
            "MOD::IND+AI compliant control step (off-domain FIN cap filtered out)",
            "torque=300 (>10 off-domain ignored), dt=20, cost=800, budget=1000",
            lambda k: lib.garry_verify_swarm_system_with_proof(
                make_swarm_spec(
                    MASK_IND_SAFETY | MASK_AI_GUARDRAIL,
                    swarm_pool,
                    [
                        make_constraint(0, OP_EQ, VAR_NONE, 300),
                        make_constraint(1, OP_EQ, VAR_NONE, 20),
                        make_constraint(2, OP_EQ, VAR_NONE, 800),
                        make_constraint(3, OP_EQ, VAR_NONE, 1000),
                    ],
                    denom_var=1,
                ),
                k,
            ),
            1,
            0,
        ),
        (
            "ind_ctrl_patch_bypassed",
            "MOD::IND patch deadlock catches loose actuator clamp",
            "base(cmd in [0,600], limit=450) + patch(cmd<=500) + bad(cmd>limit)",
            lambda k: lib.garry_verify_patch_deadlock_with_proof(
                make_patch_spec(
                    [
                        make_constraint(0, OP_GE, VAR_NONE, 0),
                        make_constraint(0, OP_LE, VAR_NONE, 600),
                        make_constraint(1, OP_EQ, VAR_NONE, 450),
                    ],
                    [make_constraint(0, OP_LE, VAR_NONE, 500)],
                    [make_constraint(0, OP_GT, 1, 0)],
                    rule_version=1,
                ),
                k,
            ),
            0,
            108,
        ),
        (
            "ind_ctrl_patch_sealed",
            "MOD::IND patch deadlock certifies strict actuator clamp",
            "base(cmd in [0,600], limit=450) + patch(cmd<=limit) + bad(cmd>limit)",
            lambda k: lib.garry_verify_patch_deadlock_with_proof(
                make_patch_spec(
                    [
                        make_constraint(0, OP_GE, VAR_NONE, 0),
                        make_constraint(0, OP_LE, VAR_NONE, 600),
                        make_constraint(1, OP_EQ, VAR_NONE, 450),
                    ],
                    [make_constraint(0, OP_LE, 1, 0)],
                    [make_constraint(0, OP_GT, 1, 0)],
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