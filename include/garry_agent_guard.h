#ifndef GARRY_AGENT_GUARD_H
#define GARRY_AGENT_GUARD_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Compile-time size check */
#if defined(__cplusplus)
#define GARRY_STATIC_ASSERT(cond, msg) static_assert(cond, msg)
#elif defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
#define GARRY_STATIC_ASSERT(cond, msg) _Static_assert(cond, msg)
#else
#define GARRY_STATIC_ASSERT(cond, msg) \
    typedef char garry_static_assert_##__LINE__[(cond) ? 1 : -1]
#endif

/* Fixed stack bounds */
#define GARRY_CHECKPOINT_SIZE         7865u
#define GARRY_MAX_SMT_VARS            16u
#define GARRY_MAX_CUSTOM_CONSTRAINTS  32u
#define GARRY_MAX_SWARM_AXIOMS        8u
#define GARRY_MAX_STATE_CONSTRAINTS   16u
#define GARRY_PROOF_ARTIFACT_CAP      8192u
#define GARRY_VAR_NONE                0xFFFFFFFFu

/* Verdict codes */
#define GARRY_VERDICT_FAIL_CLOSED     0u
#define GARRY_VERDICT_PASS            1u

/* Reason codes */
#define GARRY_REASON_OK                       0u
#define GARRY_REASON_MISSING_EVIDENCE         101u
#define GARRY_REASON_INVALID_NUMERIC          102u
#define GARRY_REASON_SMT_INVARIANT_VIOLATED   103u
#define GARRY_REASON_ARITHMETIC_OVERFLOW      104u
#define GARRY_REASON_FUNNEL_DENIED            105u
#define GARRY_REASON_ADVERSARY_ZERO_DIVISOR   106u
#define GARRY_REASON_SMT_INCONCLUSIVE         107u
#define GARRY_REASON_PATCH_DEADLOCK_BYPASSED  108u
#define GARRY_REASON_PATCH_VACUOUS_DEADLOCK   109u

/* Linear relation operators (QF_LIA) */
#define GARRY_OP_GT 0u
#define GARRY_OP_GE 1u
#define GARRY_OP_LT 2u
#define GARRY_OP_LE 3u
#define GARRY_OP_EQ 4u
#define GARRY_OP_NE 5u

/* Proof artifact kinds */
#define GARRY_ARTIFACT_KIND_SMT2  1u
#define GARRY_ARTIFACT_KIND_LEAN4 2u

/* Proof artifact statuses */
#define GARRY_ARTIFACT_STATUS_OK           0u
#define GARRY_ARTIFACT_STATUS_PRE_SMT_GATE 1u
#define GARRY_ARTIFACT_STATUS_TRUNCATED    2u
#define GARRY_ARTIFACT_STATUS_INVALID_KIND 3u
#define GARRY_ARTIFACT_STATUS_INCONCLUSIVE 4u

/* Expected external SMT outcome */
#define GARRY_EXPECTED_SMT_UNSAT               0u
#define GARRY_EXPECTED_SMT_SAT                 1u
#define GARRY_EXPECTED_SMT_SAT_AND_DENOM_UNSAT 2u
#define GARRY_EXPECTED_SMT_NONE                3u

/* 56-byte C-ABI verdict */
typedef struct {
    int64_t  margin_nm;
    uint64_t elapsed_ns;
    uint32_t checkpoint_crc32;
    uint32_t checkpoint_bytes;
    uint32_t reason_code;
    uint32_t rule_version;
    uint32_t dag_nodes_verified;
    uint32_t axiom_id;
    uint32_t axiom_signature_crc32;
    uint16_t hypergraph_edges;
    uint16_t pipeline_stages_verified;
    uint8_t  verdict_code;
    uint8_t  smt_sat;
    uint8_t  fsm_state;
    uint8_t  l1_promoted;
    uint8_t  reserved[4];
} GarryGuardVerdict;

/* 24-byte C-ABI constraint: v[lhs_var] <op> (v[rhs_var] + rhs_offset) or v[lhs_var] <op> rhs_offset */
typedef struct {
    uint32_t lhs_var;
    uint32_t rhs_var;
    int64_t  rhs_offset;
    uint8_t  op;
    uint8_t  reserved[7];
} GarryConstraintSpec;

/* 784-byte C-ABI custom constraint system */
typedef struct {
    uint32_t            rule_version;
    uint32_t            constraint_count;
    uint32_t            denom_var;
    uint8_t             has_evidence_doc;
    uint8_t             reserved[3];
    GarryConstraintSpec constraints[GARRY_MAX_CUSTOM_CONSTRAINTS];
} GarryCustomSystemSpec;

/* 792-byte C-ABI patch deadlock spec: base, patch, then bad-state constraints */
typedef struct {
    uint32_t            rule_version;
    uint32_t            base_count;
    uint32_t            patch_count;
    uint32_t            bad_state_count;
    uint8_t             has_evidence_doc;
    uint8_t             reserved[7];
    GarryConstraintSpec constraints[GARRY_MAX_CUSTOM_CONSTRAINTS];
} GarryPatchDeadlockSpec;

/* 72-byte C-ABI swarm axiom entry */
typedef struct {
    uint64_t            semantic_mask;
    GarryConstraintSpec constraint;
    uint8_t             key[32];
    uint8_t             key_len;
    uint8_t             reserved[7];
} GarrySwarmAxiomSpec;

/* 992-byte C-ABI swarm verification spec */
typedef struct {
    uint64_t            problem_mask;
    uint32_t            rule_version;
    uint32_t            axiom_count;
    uint32_t            state_count;
    uint32_t            denom_var;
    uint8_t             has_evidence_doc;
    uint8_t             reserved[7];
    GarrySwarmAxiomSpec axioms[GARRY_MAX_SWARM_AXIOMS];
    GarryConstraintSpec state_constraints[GARRY_MAX_STATE_CONSTRAINTS];
} GarrySwarmVerifySpec;

/* 8264-byte C-ABI standalone proof artifact */
typedef struct {
    GarryGuardVerdict verdict;
    uint32_t          artifact_len;
    uint32_t          artifact_crc32;
    uint8_t           artifact_kind;
    uint8_t           artifact_status;
    uint8_t           expected_smt_sat;
    uint8_t           reserved[5];
    uint8_t           bytes[GARRY_PROOF_ARTIFACT_CAP];
} GarryProofArtifact;

/* Struct layout checks (LP64 / LLP64) */
GARRY_STATIC_ASSERT(sizeof(GarryGuardVerdict)      == 56u,   "GarryGuardVerdict must be 56 bytes");
GARRY_STATIC_ASSERT(sizeof(GarryConstraintSpec)    == 24u,   "GarryConstraintSpec must be 24 bytes");
GARRY_STATIC_ASSERT(sizeof(GarryCustomSystemSpec)  == 784u,  "GarryCustomSystemSpec must be 784 bytes");
GARRY_STATIC_ASSERT(sizeof(GarryPatchDeadlockSpec) == 792u,  "GarryPatchDeadlockSpec must be 792 bytes");
GARRY_STATIC_ASSERT(sizeof(GarrySwarmAxiomSpec)    == 72u,   "GarrySwarmAxiomSpec must be 72 bytes");
GARRY_STATIC_ASSERT(sizeof(GarrySwarmVerifySpec)   == 992u,  "GarrySwarmVerifySpec must be 992 bytes");
GARRY_STATIC_ASSERT(sizeof(GarryProofArtifact)     == 8264u, "GarryProofArtifact must be 8264 bytes");

/* Exported C-ABI functions (libgarry_drawing_guard / garry_drawing_guard.dll) */
GarryGuardVerdict garry_verify_taper_ratio(
    double   length_mm,
    double   height_mm,
    uint32_t min_ratio_num,
    uint32_t min_ratio_den,
    uint32_t rule_version
);

GarryProofArtifact garry_verify_taper_ratio_with_proof(
    double   length_mm,
    double   height_mm,
    uint32_t min_ratio_num,
    uint32_t min_ratio_den,
    uint32_t rule_version,
    uint8_t  artifact_kind
);

GarryGuardVerdict garry_verify_min_threshold(
    double   actual_mm,
    double   required_min_mm,
    uint8_t  has_evidence_doc,
    uint32_t rule_version
);

GarryProofArtifact garry_verify_min_threshold_with_proof(
    double   actual_mm,
    double   required_min_mm,
    uint8_t  has_evidence_doc,
    uint32_t rule_version,
    uint8_t  artifact_kind
);

GarryGuardVerdict garry_verify_custom_system(GarryCustomSystemSpec spec);

GarryProofArtifact garry_verify_custom_system_with_proof(
    GarryCustomSystemSpec spec,
    uint8_t               artifact_kind
);

GarryGuardVerdict garry_verify_patch_deadlock(GarryPatchDeadlockSpec spec);

GarryProofArtifact garry_verify_patch_deadlock_with_proof(
    GarryPatchDeadlockSpec spec,
    uint8_t                artifact_kind
);

GarryGuardVerdict garry_verify_swarm_system(GarrySwarmVerifySpec spec);

GarryProofArtifact garry_verify_swarm_system_with_proof(
    GarrySwarmVerifySpec spec,
    uint8_t              artifact_kind
);

#ifdef __cplusplus
}
#endif

#endif /* GARRY_AGENT_GUARD_H */