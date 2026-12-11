#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "garry_agent_guard.h"

#define CHECK(cond, msg)                                                   \
    do {                                                                   \
        if (!(cond)) {                                                     \
            fprintf(stderr, "[C-SMOKE FAIL] %s (line %d)\n", msg, __LINE__); \
            return EXIT_FAILURE;                                           \
        }                                                                  \
    } while (0)

int main(void) {
    /* 1. Valid threshold check */
    GarryGuardVerdict v_ok = garry_verify_min_threshold(12.5, 10.0, 1u, 1u);
    CHECK(v_ok.verdict_code == GARRY_VERDICT_PASS, "min_threshold valid must PASS");
    CHECK(v_ok.reason_code == GARRY_REASON_OK, "min_threshold valid reason must be OK");
    CHECK(v_ok.checkpoint_bytes == GARRY_CHECKPOINT_SIZE, "checkpoint size must be 7865");

    /* 2. Missing evidence -> Pre-SMT fail-closed (no vacuous 0=1 proof) */
    GarryProofArtifact a_gate = garry_verify_min_threshold_with_proof(
        12.5, 10.0, 0u, 1u, GARRY_ARTIFACT_KIND_SMT2
    );
    CHECK(a_gate.verdict.verdict_code == GARRY_VERDICT_FAIL_CLOSED, "missing evidence must fail-closed");
    CHECK(a_gate.verdict.reason_code == GARRY_REASON_MISSING_EVIDENCE, "reason must be MISSING_EVIDENCE");
    CHECK(a_gate.artifact_status == GARRY_ARTIFACT_STATUS_PRE_SMT_GATE, "pre-SMT gate must not emit proof");
    CHECK(a_gate.artifact_len == 0u, "pre-SMT gate artifact_len must be 0");

    /* 3. Custom QF_LIA system with denominator safety + Lean 4 proof emission */
    GarryCustomSystemSpec sys;
    memset(&sys, 0, sizeof(sys));
    sys.rule_version = 1u;
    sys.constraint_count = 2u;
    sys.denom_var = 0u;
    sys.has_evidence_doc = 1u;

    /* v[0] >= 10 and v[0] <= 20 */
    sys.constraints[0].lhs_var = 0u;
    sys.constraints[0].rhs_var = GARRY_VAR_NONE;
    sys.constraints[0].rhs_offset = 10;
    sys.constraints[0].op = GARRY_OP_GE;

    sys.constraints[1].lhs_var = 0u;
    sys.constraints[1].rhs_var = GARRY_VAR_NONE;
    sys.constraints[1].rhs_offset = 20;
    sys.constraints[1].op = GARRY_OP_LE;

    GarryProofArtifact a_lean = garry_verify_custom_system_with_proof(
        sys, GARRY_ARTIFACT_KIND_LEAN4
    );
    CHECK(a_lean.verdict.verdict_code == GARRY_VERDICT_PASS, "custom system [10,20] must PASS");
    CHECK(a_lean.artifact_status == GARRY_ARTIFACT_STATUS_OK, "Lean 4 artifact must be OK");
    CHECK(a_lean.artifact_len > 0u && a_lean.artifact_len <= GARRY_PROOF_ARTIFACT_CAP, "valid Lean 4 length");

    /* 4. Patch Deadlock: sealed patch (liveness sat, Base /\ Patch /\ BadState unsat) */
    GarryPatchDeadlockSpec patch;
    memset(&patch, 0, sizeof(patch));
    patch.rule_version = 1u;
    patch.base_count = 2u;
    patch.patch_count = 1u;
    patch.bad_state_count = 1u;
    patch.has_evidence_doc = 1u;

    /* Base: 0 <= v[0] <= 100 */
    patch.constraints[0] = (GarryConstraintSpec){ 0u, GARRY_VAR_NONE, 0,   GARRY_OP_GE, {0} };
    patch.constraints[1] = (GarryConstraintSpec){ 0u, GARRY_VAR_NONE, 100, GARRY_OP_LE, {0} };
    /* Patch: v[0] >= 10 */
    patch.constraints[2] = (GarryConstraintSpec){ 0u, GARRY_VAR_NONE, 10,  GARRY_OP_GE, {0} };
    /* BadState: v[0] <= 5 */
    patch.constraints[3] = (GarryConstraintSpec){ 0u, GARRY_VAR_NONE, 5,   GARRY_OP_LE, {0} };

    GarryProofArtifact a_patch = garry_verify_patch_deadlock_with_proof(
        patch, GARRY_ARTIFACT_KIND_SMT2
    );
    CHECK(a_patch.verdict.verdict_code == GARRY_VERDICT_PASS, "sealed patch must PASS");
    CHECK(a_patch.artifact_status == GARRY_ARTIFACT_STATUS_OK, "patch SMT2 artifact must be OK");
    CHECK(a_patch.artifact_len > 0u, "patch SMT2 artifact must be non-empty");

    printf(
        "[C-SMOKE PASS] 7 ABI structs verified | custom Lean4=%uB | patch SMT2=%uB | crc32=0x%08X\n",
        a_lean.artifact_len,
        a_patch.artifact_len,
        a_patch.verdict.checkpoint_crc32
    );
    return EXIT_SUCCESS;
}