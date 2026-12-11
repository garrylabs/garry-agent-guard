//! C-ABI entry points for rule verification and proof export.

use std::time::Instant;

use crate::crc::calculate_crc32;
use crate::ephemeral::{
    filter_axioms_through_funnel, fnv1a_hash_ascii_lower, AcceptDenyFunnel, AxiomFastGateEntry,
    SlidingAxiomPipeline, SEMANTIC_CEI_STATE_LOCK, SEMANTIC_INVARIANT_CONSERVATION,
    SEMANTIC_PRECISION_DIV, SEMANTIC_SHARE_ACCOUNTING, SEMANTIC_SOLVENCY_BOUNDARY,
};
use crate::proof::{
    custom_var_hash, emit_proof_artifact, GarryProofArtifact, ProofOutcome, ProofTrace,
    TaperScaleTrace,
};
use crate::{
    ActionProposal, AxiomHyperGraphL2, BoundedStorage, CheckpointMetadata, DeterministicEngine,
    DeterministicSmtProver, EngineError, EngineState, MathematicalAdversaryEngine, NodeStatus,
    PlanGraph, RefutationVerdict, SmtConstraint, SmtRelationOp, CHECKPOINT_SIZE,
    HYPERGRAPH_L2_CAPACITY, MAX_SMT_CONSTRAINTS, MAX_SMT_VARS, MAX_VALUE_SIZE,
};

pub const VERDICT_FAIL_CLOSED: u8 = 0;
pub const VERDICT_PASS: u8 = 1;

pub const REASON_OK: u32 = 0;
pub const REASON_MISSING_EVIDENCE: u32 = 101;
pub const REASON_INVALID_NUMERIC: u32 = 102;
pub const REASON_SMT_INVARIANT_VIOLATED: u32 = 103;
pub const REASON_ARITHMETIC_OVERFLOW: u32 = 104;
pub const REASON_FUNNEL_DENIED: u32 = 105;
pub const REASON_ADVERSARY_ZERO_DIVISOR: u32 = 106;
pub const REASON_SMT_INCONCLUSIVE: u32 = 107;
pub const REASON_PATCH_DEADLOCK_BYPASSED: u32 = 108;
pub const REASON_PATCH_VACUOUS_DEADLOCK: u32 = 109;

pub const OP_GT: u8 = 0;
pub const OP_GE: u8 = 1;
pub const OP_LT: u8 = 2;
pub const OP_LE: u8 = 3;
pub const OP_EQ: u8 = 4;
pub const OP_NE: u8 = 5;

pub const VAR_NONE: u32 = u32::MAX;
pub const MAX_CUSTOM_CONSTRAINTS: usize = MAX_SMT_CONSTRAINTS;

const HEX_UPPER: [u8; 16] = *b"0123456789ABCDEF";

const HASH_LHS: u32 = fnv1a_hash_ascii_lower(b"lhs_scaled_nm");
const HASH_RHS: u32 = fnv1a_hash_ascii_lower(b"rhs_scaled_nm");
const HASH_DENOM: u32 = fnv1a_hash_ascii_lower(b"taper_height_nm");
const HASH_ACTUAL: u32 = fnv1a_hash_ascii_lower(b"actual_diameter_nm");
const HASH_REQUIRED: u32 = fnv1a_hash_ascii_lower(b"required_min_diameter_nm");

const TAPER_SEMANTIC_MASK: u64 = SEMANTIC_INVARIANT_CONSERVATION | SEMANTIC_PRECISION_DIV;
const THRESHOLD_SEMANTIC_MASK: u64 =
    SEMANTIC_INVARIANT_CONSERVATION | SEMANTIC_SOLVENCY_BOUNDARY | SEMANTIC_CEI_STATE_LOCK;
const CUSTOM_SEMANTIC_MASK: u64 = SEMANTIC_INVARIANT_CONSERVATION
    | SEMANTIC_PRECISION_DIV
    | SEMANTIC_SOLVENCY_BOUNDARY
    | SEMANTIC_SHARE_ACCOUNTING;

/// 56-byte C-ABI verdict struct.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GarryGuardVerdict {
    pub margin_nm: i64,
    pub elapsed_ns: u64,
    pub checkpoint_crc32: u32,
    pub checkpoint_bytes: u32,
    pub reason_code: u32,
    pub rule_version: u32,
    pub dag_nodes_verified: u32,
    pub axiom_id: u32,
    pub axiom_signature_crc32: u32,
    pub hypergraph_edges: u16,
    pub pipeline_stages_verified: u16,
    pub verdict_code: u8,
    pub smt_sat: u8,
    pub fsm_state: u8,
    pub l1_promoted: u8,
    pub reserved: [u8; 4],
}

/// 24-byte C-ABI constraint: `v[lhs_var] <op> (v[rhs_var] + rhs_offset)` or `v[lhs_var] <op> rhs_offset`.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GarryConstraintSpec {
    pub lhs_var: u32,
    pub rhs_var: u32,
    pub rhs_offset: i64,
    pub op: u8,
    pub reserved: [u8; 7],
}

/// 784-byte C-ABI constraint system spec.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GarryCustomSystemSpec {
    pub rule_version: u32,
    pub constraint_count: u32,
    pub denom_var: u32,
    pub has_evidence_doc: u8,
    pub reserved: [u8; 3],
    pub constraints: [GarryConstraintSpec; MAX_CUSTOM_CONSTRAINTS],
}

/// 792-byte C-ABI patch deadlock spec: base, patch, then bad-state constraints.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GarryPatchDeadlockSpec {
    pub rule_version: u32,
    pub base_count: u32,
    pub patch_count: u32,
    pub bad_state_count: u32,
    pub has_evidence_doc: u8,
    pub reserved: [u8; 7],
    pub constraints: [GarryConstraintSpec; MAX_CUSTOM_CONSTRAINTS],
}

pub const MAX_SWARM_AXIOMS: usize = 8;
pub const MAX_STATE_CONSTRAINTS: usize = 16;

/// 72-byte C-ABI axiom entry (mask, constraint, key).
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GarrySwarmAxiomSpec {
    pub semantic_mask: u64,
    pub constraint: GarryConstraintSpec,
    pub key: [u8; 32],
    pub key_len: u8,
    pub reserved: [u8; 7],
}

/// 992-byte C-ABI swarm spec: L2 axioms filtered by problem_mask plus runtime state.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GarrySwarmVerifySpec {
    pub problem_mask: u64,
    pub rule_version: u32,
    pub axiom_count: u32,
    pub state_count: u32,
    pub denom_var: u32,
    pub has_evidence_doc: u8,
    pub reserved: [u8; 7],
    pub axioms: [GarrySwarmAxiomSpec; MAX_SWARM_AXIOMS],
    pub state_constraints: [GarryConstraintSpec; MAX_STATE_CONSTRAINTS],
}

fn decode_op(code: u8) -> Option<SmtRelationOp> {
    match code {
        OP_GT => Some(SmtRelationOp::GreaterThan),
        OP_GE => Some(SmtRelationOp::GreaterOrEqual),
        OP_LT => Some(SmtRelationOp::LessThan),
        OP_LE => Some(SmtRelationOp::LessOrEqual),
        OP_EQ => Some(SmtRelationOp::Equal),
        OP_NE => Some(SmtRelationOp::NotEqual),
        _ => None,
    }
}

fn store_verdict_handler(payload: &[u8], storage: &mut BoundedStorage) -> Result<(), EngineError> {
    let len = payload.len().min(MAX_VALUE_SIZE);
    storage.set(b"last_guard_verdict", &payload[..len])
}

fn scale_mm_to_nm(val_mm: f64) -> Option<i128> {
    let valid = val_mm.is_finite() && val_mm > 0.0 && val_mm <= 1_000_000_000.0;
    match valid {
        true => Some((val_mm * 1_000_000.0).round() as i128),
        false => None,
    }
}

fn clamp_i128_to_i64(val: i128) -> i64 {
    match val > i64::MAX as i128 {
        true => i64::MAX,
        false => match val < i64::MIN as i128 {
            true => i64::MIN,
            false => val as i64,
        },
    }
}

fn build_verification_dag() -> PlanGraph {
    let mut dag = PlanGraph::new();
    let n0 = dag
        .add_node("EVIDENCE_GATE", b"input_evidence_check", &[])
        .unwrap_or(0);
    let n1 = dag
        .add_node("SMT_PROVER", b"interval_bound_check", &[n0])
        .unwrap_or(1);
    let _ = dag.add_node("CRC32_SEAL", b"garrymth_v3_seal", &[n1]);
    dag
}

#[derive(Debug, Clone, Copy)]
struct L2PipelineActivation {
    axiom_id: u32,
    axiom_signature_crc32: u32,
    hypergraph_edges: u16,
    pipeline_stages_verified: u16,
    l1_promoted: u8,
    gate_ok: bool,
}

fn write_hex_u32_slice(dst: &mut [u8], offset: usize, val: u32) -> usize {
    let mut k = 0usize;
    while k < 8 && offset + k < dst.len() {
        let shift = (7 - k) * 4;
        let idx = ((val >> shift) & 0xF) as usize;
        dst[offset + k] = HEX_UPPER[idx];
        k += 1;
    }
    offset + k
}

fn encode_custom_system_formula_stack(spec: &GarryCustomSystemSpec) -> ([u8; 32], usize) {
    let mut header = [0u8; 12];
    header[0..4].copy_from_slice(&spec.rule_version.to_le_bytes());
    header[4..8].copy_from_slice(&spec.constraint_count.to_le_bytes());
    header[8..12].copy_from_slice(&spec.denom_var.to_le_bytes());

    let mut mix_crc = calculate_crc32(&header);
    let count = (spec.constraint_count as usize).min(MAX_CUSTOM_CONSTRAINTS);
    let mut i = 0usize;
    while i < count {
        let c = spec.constraints[i];
        let mut item = [0u8; 17];
        item[0..4].copy_from_slice(&c.lhs_var.to_le_bytes());
        item[4..8].copy_from_slice(&c.rhs_var.to_le_bytes());
        item[8..16].copy_from_slice(&c.rhs_offset.to_le_bytes());
        item[16] = c.op;
        mix_crc = mix_crc.rotate_left(5) ^ calculate_crc32(&item);
        i += 1;
    }

    let mut out = [0u8; 32];
    let prefix = b"sys_lin_";
    out[..prefix.len()].copy_from_slice(prefix);
    let end = write_hex_u32_slice(&mut out, prefix.len(), mix_crc);
    (out, end)
}

fn encode_patch_deadlock_formula_stack(spec: &GarryPatchDeadlockSpec) -> ([u8; 32], usize) {
    let mut header = [0u8; 16];
    header[0..4].copy_from_slice(&spec.rule_version.to_le_bytes());
    header[4..8].copy_from_slice(&spec.base_count.to_le_bytes());
    header[8..12].copy_from_slice(&spec.patch_count.to_le_bytes());
    header[12..16].copy_from_slice(&spec.bad_state_count.to_le_bytes());

    let mut mix_crc = calculate_crc32(&header);
    let total = spec
        .base_count
        .saturating_add(spec.patch_count)
        .saturating_add(spec.bad_state_count) as usize;
    let limit = total.min(MAX_CUSTOM_CONSTRAINTS);
    let mut i = 0usize;
    while i < limit {
        let c = spec.constraints[i];
        let mut item = [0u8; 17];
        item[0..4].copy_from_slice(&c.lhs_var.to_le_bytes());
        item[4..8].copy_from_slice(&c.rhs_var.to_le_bytes());
        item[8..16].copy_from_slice(&c.rhs_offset.to_le_bytes());
        item[16] = c.op;
        mix_crc = mix_crc.rotate_left(5) ^ calculate_crc32(&item);
        i += 1;
    }

    let mut out = [0u8; 32];
    let prefix = b"patch_dl_";
    out[..prefix.len()].copy_from_slice(prefix);
    let end = write_hex_u32_slice(&mut out, prefix.len(), mix_crc);
    (out, end)
}

fn make_verdict(
    margin_nm: i64,
    t0: Instant,
    checkpoint_crc32: u32,
    reason_code: u32,
    rule_version: u32,
    dag_nodes_verified: u32,
    verdict_code: u8,
    smt_sat: u8,
    fsm_state: u8,
    l2_act: L2PipelineActivation,
) -> GarryGuardVerdict {
    GarryGuardVerdict {
        margin_nm,
        elapsed_ns: t0.elapsed().as_nanos() as u64,
        checkpoint_crc32,
        checkpoint_bytes: CHECKPOINT_SIZE as u32,
        reason_code,
        rule_version,
        dag_nodes_verified,
        axiom_id: l2_act.axiom_id,
        axiom_signature_crc32: l2_act.axiom_signature_crc32,
        hypergraph_edges: l2_act.hypergraph_edges,
        pipeline_stages_verified: l2_act.pipeline_stages_verified,
        verdict_code,
        smt_sat,
        fsm_state,
        l1_promoted: l2_act.l1_promoted,
        reserved: [0u8; 4],
    }
}

fn run_l2_hypergraph_and_sliding_pipeline(
    engine: &mut DeterministicEngine,
    rule_key: &[u8],
    formula: &[u8],
    rule_mask: u64,
) -> L2PipelineActivation {
    let mut l2 = AxiomHyperGraphL2::new();

    let _ = l2.upsert_axiom(
        b"inv_interval_bounds",
        b"0 <= v <= i128::MAX/2",
        SEMANTIC_INVARIANT_CONSERVATION | SEMANTIC_SOLVENCY_BOUNDARY,
    );
    let _ = l2.upsert_axiom(
        b"inv_nonzero_divisor",
        b"denom != 0",
        SEMANTIC_PRECISION_DIV | SEMANTIC_INVARIANT_CONSERVATION,
    );
    let _ = l2.upsert_axiom(
        b"inv_solvency_floor",
        b"lhs >= rhs",
        SEMANTIC_SOLVENCY_BOUNDARY | SEMANTIC_SHARE_ACCOUNTING,
    );
    let _ = l2.upsert_axiom(
        b"inv_fail_closed_gate",
        b"evidence == 1 && finite",
        SEMANTIC_CEI_STATE_LOCK | SEMANTIC_INVARIANT_CONSERVATION,
    );

    let axiom_id = l2.upsert_axiom(rule_key, formula, rule_mask);
    let _ = l2.apply_epoch_decay(25, rule_mask);

    let axiom_signature_crc32 = match l2.lookup_axiom_by_id(axiom_id) {
        Some(node) => node.signature_crc32,
        None => 0,
    };
    let hypergraph_edges = l2.active_edge_count() as u16;

    let promoted = l2
        .promote_top_resonating_to_l1(rule_mask, 4, engine.storage_mut())
        .unwrap_or(0);

    let mut entries = [AxiomFastGateEntry::new(0, 0, 0, 0); 16];
    let mut entry_count = 0usize;
    let mut idx = 0usize;
    while idx < HYPERGRAPH_L2_CAPACITY && entry_count < entries.len() {
        match l2.nodes[idx] {
            Some(node) => {
                entries[entry_count] = AxiomFastGateEntry::new(
                    node.signature_crc32,
                    node.semantic_bitmask,
                    node.semantic_bitmask,
                    node.axiom_id,
                );
                entry_count += 1;
            }
            None => {}
        }
        idx += 1;
    }

    let funnel = filter_axioms_through_funnel(rule_mask, &entries[..entry_count]);
    let mut pipeline = SlidingAxiomPipeline::new();
    let pipe_report = pipeline.execute_sliding_chain(&funnel, |entry, slot_idx, scratch| {
        let valid = entry.axiom_id > 0 && entry.signature_hash != 0;
        let slot = slot_idx % 4;
        scratch[slot] += 1.0;
        valid
    });

    let gate_ok = promoted > 0
        && axiom_signature_crc32 != 0
        && funnel.accepted_count > 0
        && pipe_report.converged
        && pipe_report.stages_verified > 0;

    L2PipelineActivation {
        axiom_id,
        axiom_signature_crc32,
        hypergraph_edges,
        pipeline_stages_verified: pipe_report.stages_verified as u16,
        l1_promoted: promoted as u8,
        gate_ok,
    }
}

fn seal_engine_checkpoint(
    engine: &mut DeterministicEngine,
    rule_key: &[u8],
    passed: bool,
    reason_code: u32,
    rule_version: u32,
    l2_act: L2PipelineActivation,
) -> (u32, u8) {
    let verdict_bytes: &[u8] = match passed {
        true => b"PASS",
        false => b"FAIL_CLOSED",
    };
    let mut axiom_seal = [0u8; 8];
    axiom_seal[0..4].copy_from_slice(&l2_act.axiom_id.to_le_bytes());
    axiom_seal[4..8].copy_from_slice(&l2_act.axiom_signature_crc32.to_le_bytes());

    let _ = engine.storage_mut().set(b"rule_key", rule_key);
    let _ = engine.storage_mut().set(b"verdict", verdict_bytes);
    let _ = engine
        .storage_mut()
        .set(b"reason_code", &reason_code.to_le_bytes());
    let _ = engine
        .storage_mut()
        .set(b"rule_version", &rule_version.to_le_bytes());
    let _ = engine.storage_mut().set(b"axiom_seal", &axiom_seal);

    match passed {
        true => match ActionProposal::new("VERIFY_RULE", verdict_bytes).and_then(|p| p.validate(1))
        {
            Ok(prop) => {
                let _ = engine.execute_proposal(prop);
                let _ = engine.finalize_verification(true);
            }
            Err(_) => {
                let _ = engine.apply_transition(EngineState::Failed, "ProposalInvalid");
            }
        },
        false => {
            let _ = engine.apply_transition(EngineState::Failed, "FailClosedRejected");
        }
    }

    let cp = engine.export_checkpoint_array();
    let crc = match CheckpointMetadata::inspect(&cp) {
        Ok(meta) => meta.checksum,
        Err(_) => 0,
    };
    (crc, engine.state().to_u8())
}

fn eval_taper_ratio(
    length_mm: f64,
    height_mm: f64,
    min_ratio_num: u32,
    min_ratio_den: u32,
    rule_version: u32,
) -> (GarryGuardVerdict, ProofTrace) {
    let t0 = Instant::now();
    let rule_name = "hull_bilge_taper";
    let rule_key = b"hull_bilge_taper";

    let mut engine = DeterministicEngine::new(1000);
    let _ = engine.register_action("VERIFY_RULE", store_verdict_handler);
    let _ = engine.trigger_planning();

    let l2_act = run_l2_hypergraph_and_sliding_pipeline(
        &mut engine,
        rule_key,
        b"L * den >= H * num",
        TAPER_SEMANTIC_MASK,
    );

    let mut dag = build_verification_dag();

    match l2_act.gate_ok {
        false => {
            let _ = dag.set_node_status(0, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            let (crc, fsm) = seal_engine_checkpoint(
                &mut engine,
                rule_key,
                false,
                REASON_FUNNEL_DENIED,
                rule_version,
                l2_act,
            );
            return (
                make_verdict(
                    0,
                    t0,
                    crc,
                    REASON_FUNNEL_DENIED,
                    rule_version,
                    0,
                    VERDICT_FAIL_CLOSED,
                    0,
                    fsm,
                    l2_act,
                ),
                ProofTrace {
                    rule_name,
                    prover: DeterministicSmtProver::new(),
                    adversary_denom_hash: None,
                    taper_scale: None,
                    outcome: ProofOutcome::PreSmtGate,
                },
            );
        }
        true => {}
    }

    let ratio_valid = min_ratio_num > 0 && min_ratio_den > 0;
    let (len_nm, h_nm) = match (
        scale_mm_to_nm(length_mm),
        scale_mm_to_nm(height_mm),
        ratio_valid,
    ) {
        (Some(l), Some(h), true) => (l, h),
        _ => {
            let _ = dag.set_node_status(0, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            let (crc, fsm) = seal_engine_checkpoint(
                &mut engine,
                rule_key,
                false,
                REASON_INVALID_NUMERIC,
                rule_version,
                l2_act,
            );
            return (
                make_verdict(
                    0,
                    t0,
                    crc,
                    REASON_INVALID_NUMERIC,
                    rule_version,
                    0,
                    VERDICT_FAIL_CLOSED,
                    0,
                    fsm,
                    l2_act,
                ),
                ProofTrace {
                    rule_name,
                    prover: DeterministicSmtProver::new(),
                    adversary_denom_hash: None,
                    taper_scale: None,
                    outcome: ProofOutcome::PreSmtGate,
                },
            );
        }
    };

    let _ = dag.set_node_status(0, NodeStatus::Succeeded);
    let _ = dag.resolve_readiness(engine.meter_mut());

    let (lhs_scaled, rhs_scaled) = match (
        len_nm.checked_mul(min_ratio_den as i128),
        h_nm.checked_mul(min_ratio_num as i128),
    ) {
        (Some(lhs), Some(rhs)) => (lhs, rhs),
        _ => {
            let _ = dag.set_node_status(1, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            let (crc, fsm) = seal_engine_checkpoint(
                &mut engine,
                rule_key,
                false,
                REASON_ARITHMETIC_OVERFLOW,
                rule_version,
                l2_act,
            );
            return (
                make_verdict(
                    0,
                    t0,
                    crc,
                    REASON_ARITHMETIC_OVERFLOW,
                    rule_version,
                    1,
                    VERDICT_FAIL_CLOSED,
                    0,
                    fsm,
                    l2_act,
                ),
                ProofTrace {
                    rule_name,
                    prover: DeterministicSmtProver::new(),
                    adversary_denom_hash: None,
                    taper_scale: None,
                    outcome: ProofOutcome::PreSmtGate,
                },
            );
        }
    };

    let mut prover = DeterministicSmtProver::new();
    let _ = prover.add_precondition(SmtConstraint {
        lhs_var_hash: HASH_DENOM,
        op: SmtRelationOp::Equal,
        rhs_constant: h_nm,
        rhs_var_hash: None,
    });

    let adversary = MathematicalAdversaryEngine::new();
    let adversary_ok = matches!(
        adversary.challenge_theorem(true, true, Some(HASH_DENOM), 0, &mut prover),
        RefutationVerdict::SurvivedAdversary { .. }
    );

    let _ = prover.add_precondition(SmtConstraint {
        lhs_var_hash: HASH_LHS,
        op: SmtRelationOp::Equal,
        rhs_constant: lhs_scaled,
        rhs_var_hash: None,
    });
    let _ = prover.add_precondition(SmtConstraint {
        lhs_var_hash: HASH_RHS,
        op: SmtRelationOp::Equal,
        rhs_constant: rhs_scaled,
        rhs_var_hash: None,
    });
    let _ = prover.add_precondition(SmtConstraint {
        lhs_var_hash: HASH_LHS,
        op: SmtRelationOp::GreaterOrEqual,
        rhs_constant: 0,
        rhs_var_hash: Some(HASH_RHS),
    });

    let propagated = prover.propagate_bounds();
    let margin_nm =
        clamp_i128_to_i64(lhs_scaled.saturating_sub(rhs_scaled) / (min_ratio_den as i128));

    let (reason_code, dag_verified, verdict_code, smt_sat, outcome) =
        match (adversary_ok, propagated) {
            (true, true) => match prover.find_verified_witness() {
                Some(witness) => {
                    let _ = dag.set_node_status(1, NodeStatus::Succeeded);
                    let _ = dag.resolve_readiness(engine.meter_mut());
                    let _ = dag.set_node_status(2, NodeStatus::Succeeded);
                    (
                        REASON_OK,
                        3u32,
                        VERDICT_PASS,
                        1u8,
                        ProofOutcome::Pass { witness },
                    )
                }
                None => {
                    let _ = dag.set_node_status(1, NodeStatus::Failed);
                    let _ = dag.resolve_readiness(engine.meter_mut());
                    (
                        REASON_SMT_INCONCLUSIVE,
                        1u32,
                        VERDICT_FAIL_CLOSED,
                        0u8,
                        ProofOutcome::Inconclusive,
                    )
                }
            },
            (_, false) => {
                let _ = dag.set_node_status(1, NodeStatus::Failed);
                let _ = dag.resolve_readiness(engine.meter_mut());
                (
                    REASON_SMT_INVARIANT_VIOLATED,
                    1u32,
                    VERDICT_FAIL_CLOSED,
                    0u8,
                    ProofOutcome::Unsat,
                )
            }
            (false, true) => {
                let _ = dag.set_node_status(1, NodeStatus::Failed);
                let _ = dag.resolve_readiness(engine.meter_mut());
                (
                    REASON_ADVERSARY_ZERO_DIVISOR,
                    1u32,
                    VERDICT_FAIL_CLOSED,
                    0u8,
                    ProofOutcome::Inconclusive,
                )
            }
        };

    let (crc, fsm) = seal_engine_checkpoint(
        &mut engine,
        rule_key,
        verdict_code == VERDICT_PASS,
        reason_code,
        rule_version,
        l2_act,
    );

    (
        make_verdict(
            margin_nm,
            t0,
            crc,
            reason_code,
            rule_version,
            dag_verified,
            verdict_code,
            smt_sat,
            fsm,
            l2_act,
        ),
        ProofTrace {
            rule_name,
            prover,
            adversary_denom_hash: Some(HASH_DENOM),
            taper_scale: Some(TaperScaleTrace {
                length_nm: len_nm,
                min_ratio_num,
                min_ratio_den,
            }),
            outcome,
        },
    )
}

fn eval_min_threshold(
    actual_mm: f64,
    required_min_mm: f64,
    has_evidence_doc: u8,
    rule_version: u32,
) -> (GarryGuardVerdict, ProofTrace) {
    let t0 = Instant::now();
    let rule_name = "shaft_strength";
    let rule_key = b"shaft_strength";

    let mut engine = DeterministicEngine::new(1000);
    let _ = engine.register_action("VERIFY_RULE", store_verdict_handler);
    let _ = engine.trigger_planning();

    let l2_act = run_l2_hypergraph_and_sliding_pipeline(
        &mut engine,
        rule_key,
        b"D_actual >= D_calc_min",
        THRESHOLD_SEMANTIC_MASK,
    );

    let mut dag = build_verification_dag();

    match l2_act.gate_ok {
        false => {
            let _ = dag.set_node_status(0, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            let (crc, fsm) = seal_engine_checkpoint(
                &mut engine,
                rule_key,
                false,
                REASON_FUNNEL_DENIED,
                rule_version,
                l2_act,
            );
            return (
                make_verdict(
                    0,
                    t0,
                    crc,
                    REASON_FUNNEL_DENIED,
                    rule_version,
                    0,
                    VERDICT_FAIL_CLOSED,
                    0,
                    fsm,
                    l2_act,
                ),
                ProofTrace {
                    rule_name,
                    prover: DeterministicSmtProver::new(),
                    adversary_denom_hash: None,
                    taper_scale: None,
                    outcome: ProofOutcome::PreSmtGate,
                },
            );
        }
        true => {}
    }

    match has_evidence_doc == 1 {
        false => {
            let _ = dag.set_node_status(0, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            let (crc, fsm) = seal_engine_checkpoint(
                &mut engine,
                rule_key,
                false,
                REASON_MISSING_EVIDENCE,
                rule_version,
                l2_act,
            );
            return (
                make_verdict(
                    0,
                    t0,
                    crc,
                    REASON_MISSING_EVIDENCE,
                    rule_version,
                    0,
                    VERDICT_FAIL_CLOSED,
                    0,
                    fsm,
                    l2_act,
                ),
                ProofTrace {
                    rule_name,
                    prover: DeterministicSmtProver::new(),
                    adversary_denom_hash: None,
                    taper_scale: None,
                    outcome: ProofOutcome::PreSmtGate,
                },
            );
        }
        true => {}
    }

    let (actual_nm, req_nm) = match (scale_mm_to_nm(actual_mm), scale_mm_to_nm(required_min_mm)) {
        (Some(a), Some(r)) => (a, r),
        _ => {
            let _ = dag.set_node_status(0, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            let (crc, fsm) = seal_engine_checkpoint(
                &mut engine,
                rule_key,
                false,
                REASON_INVALID_NUMERIC,
                rule_version,
                l2_act,
            );
            return (
                make_verdict(
                    0,
                    t0,
                    crc,
                    REASON_INVALID_NUMERIC,
                    rule_version,
                    0,
                    VERDICT_FAIL_CLOSED,
                    0,
                    fsm,
                    l2_act,
                ),
                ProofTrace {
                    rule_name,
                    prover: DeterministicSmtProver::new(),
                    adversary_denom_hash: None,
                    taper_scale: None,
                    outcome: ProofOutcome::PreSmtGate,
                },
            );
        }
    };

    let _ = dag.set_node_status(0, NodeStatus::Succeeded);
    let _ = dag.resolve_readiness(engine.meter_mut());

    let mut prover = DeterministicSmtProver::new();
    let _ = prover.add_precondition(SmtConstraint {
        lhs_var_hash: HASH_REQUIRED,
        op: SmtRelationOp::Equal,
        rhs_constant: req_nm,
        rhs_var_hash: None,
    });

    let adversary = MathematicalAdversaryEngine::new();
    let adversary_ok = matches!(
        adversary.challenge_theorem(true, true, Some(HASH_REQUIRED), 0, &mut prover),
        RefutationVerdict::SurvivedAdversary { .. }
    );

    let _ = prover.add_precondition(SmtConstraint {
        lhs_var_hash: HASH_ACTUAL,
        op: SmtRelationOp::Equal,
        rhs_constant: actual_nm,
        rhs_var_hash: None,
    });
    let _ = prover.add_precondition(SmtConstraint {
        lhs_var_hash: HASH_ACTUAL,
        op: SmtRelationOp::GreaterOrEqual,
        rhs_constant: 0,
        rhs_var_hash: Some(HASH_REQUIRED),
    });

    let propagated = prover.propagate_bounds();
    let margin_nm = clamp_i128_to_i64(actual_nm.saturating_sub(req_nm));

    let (reason_code, dag_verified, verdict_code, smt_sat, outcome) =
        match (adversary_ok, propagated) {
            (true, true) => match prover.find_verified_witness() {
                Some(witness) => {
                    let _ = dag.set_node_status(1, NodeStatus::Succeeded);
                    let _ = dag.resolve_readiness(engine.meter_mut());
                    let _ = dag.set_node_status(2, NodeStatus::Succeeded);
                    (
                        REASON_OK,
                        3u32,
                        VERDICT_PASS,
                        1u8,
                        ProofOutcome::Pass { witness },
                    )
                }
                None => {
                    let _ = dag.set_node_status(1, NodeStatus::Failed);
                    let _ = dag.resolve_readiness(engine.meter_mut());
                    (
                        REASON_SMT_INCONCLUSIVE,
                        1u32,
                        VERDICT_FAIL_CLOSED,
                        0u8,
                        ProofOutcome::Inconclusive,
                    )
                }
            },
            (_, false) => {
                let _ = dag.set_node_status(1, NodeStatus::Failed);
                let _ = dag.resolve_readiness(engine.meter_mut());
                (
                    REASON_SMT_INVARIANT_VIOLATED,
                    1u32,
                    VERDICT_FAIL_CLOSED,
                    0u8,
                    ProofOutcome::Unsat,
                )
            }
            (false, true) => {
                let _ = dag.set_node_status(1, NodeStatus::Failed);
                let _ = dag.resolve_readiness(engine.meter_mut());
                (
                    REASON_ADVERSARY_ZERO_DIVISOR,
                    1u32,
                    VERDICT_FAIL_CLOSED,
                    0u8,
                    ProofOutcome::Inconclusive,
                )
            }
        };

    let (crc, fsm) = seal_engine_checkpoint(
        &mut engine,
        rule_key,
        verdict_code == VERDICT_PASS,
        reason_code,
        rule_version,
        l2_act,
    );

    (
        make_verdict(
            margin_nm,
            t0,
            crc,
            reason_code,
            rule_version,
            dag_verified,
            verdict_code,
            smt_sat,
            fsm,
            l2_act,
        ),
        ProofTrace {
            rule_name,
            prover,
            adversary_denom_hash: Some(HASH_REQUIRED),
            taper_scale: None,
            outcome,
        },
    )
}

fn eval_custom_system(spec: GarryCustomSystemSpec) -> (GarryGuardVerdict, ProofTrace) {
    let t0 = Instant::now();
    let rule_name = "custom_tier1";
    let rule_key = b"custom_tier1";

    let mut engine = DeterministicEngine::new(1000);
    let _ = engine.register_action("VERIFY_RULE", store_verdict_handler);
    let _ = engine.trigger_planning();

    let (formula_buf, formula_len) = encode_custom_system_formula_stack(&spec);
    let l2_act = run_l2_hypergraph_and_sliding_pipeline(
        &mut engine,
        rule_key,
        &formula_buf[..formula_len],
        CUSTOM_SEMANTIC_MASK,
    );

    let mut dag = build_verification_dag();

    match l2_act.gate_ok {
        false => {
            let _ = dag.set_node_status(0, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            let (crc, fsm) = seal_engine_checkpoint(
                &mut engine,
                rule_key,
                false,
                REASON_FUNNEL_DENIED,
                spec.rule_version,
                l2_act,
            );
            return (
                make_verdict(
                    0,
                    t0,
                    crc,
                    REASON_FUNNEL_DENIED,
                    spec.rule_version,
                    0,
                    VERDICT_FAIL_CLOSED,
                    0,
                    fsm,
                    l2_act,
                ),
                ProofTrace {
                    rule_name,
                    prover: DeterministicSmtProver::new(),
                    adversary_denom_hash: None,
                    taper_scale: None,
                    outcome: ProofOutcome::PreSmtGate,
                },
            );
        }
        true => {}
    }

    match spec.has_evidence_doc == 1 {
        false => {
            let _ = dag.set_node_status(0, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            let (crc, fsm) = seal_engine_checkpoint(
                &mut engine,
                rule_key,
                false,
                REASON_MISSING_EVIDENCE,
                spec.rule_version,
                l2_act,
            );
            return (
                make_verdict(
                    0,
                    t0,
                    crc,
                    REASON_MISSING_EVIDENCE,
                    spec.rule_version,
                    0,
                    VERDICT_FAIL_CLOSED,
                    0,
                    fsm,
                    l2_act,
                ),
                ProofTrace {
                    rule_name,
                    prover: DeterministicSmtProver::new(),
                    adversary_denom_hash: None,
                    taper_scale: None,
                    outcome: ProofOutcome::PreSmtGate,
                },
            );
        }
        true => {}
    }

    let count = spec.constraint_count as usize;
    let denom_valid = spec.denom_var == VAR_NONE || (spec.denom_var as usize) < MAX_SMT_VARS;
    let count_valid = count > 0 && count <= MAX_CUSTOM_CONSTRAINTS;

    match count_valid && denom_valid {
        false => {
            let _ = dag.set_node_status(0, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            let (crc, fsm) = seal_engine_checkpoint(
                &mut engine,
                rule_key,
                false,
                REASON_INVALID_NUMERIC,
                spec.rule_version,
                l2_act,
            );
            return (
                make_verdict(
                    0,
                    t0,
                    crc,
                    REASON_INVALID_NUMERIC,
                    spec.rule_version,
                    0,
                    VERDICT_FAIL_CLOSED,
                    0,
                    fsm,
                    l2_act,
                ),
                ProofTrace {
                    rule_name,
                    prover: DeterministicSmtProver::new(),
                    adversary_denom_hash: None,
                    taper_scale: None,
                    outcome: ProofOutcome::PreSmtGate,
                },
            );
        }
        true => {}
    }

    let mut prover = DeterministicSmtProver::new();
    let mut c_idx = 0usize;
    while c_idx < count {
        let item = spec.constraints[c_idx];
        let lhs_ok = (item.lhs_var as usize) < MAX_SMT_VARS;
        let rhs_ok = item.rhs_var == VAR_NONE || (item.rhs_var as usize) < MAX_SMT_VARS;
        let op_opt = decode_op(item.op);

        match (lhs_ok, rhs_ok, op_opt) {
            (true, true, Some(op)) => {
                let rhs_hash = match item.rhs_var == VAR_NONE {
                    true => None,
                    false => Some(custom_var_hash(item.rhs_var)),
                };
                let added = prover.add_precondition(SmtConstraint {
                    lhs_var_hash: custom_var_hash(item.lhs_var),
                    op,
                    rhs_constant: item.rhs_offset as i128,
                    rhs_var_hash: rhs_hash,
                });
                match added {
                    false => {
                        let _ = dag.set_node_status(0, NodeStatus::Failed);
                        let _ = dag.resolve_readiness(engine.meter_mut());
                        let (crc, fsm) = seal_engine_checkpoint(
                            &mut engine,
                            rule_key,
                            false,
                            REASON_INVALID_NUMERIC,
                            spec.rule_version,
                            l2_act,
                        );
                        return (
                            make_verdict(
                                0,
                                t0,
                                crc,
                                REASON_INVALID_NUMERIC,
                                spec.rule_version,
                                0,
                                VERDICT_FAIL_CLOSED,
                                0,
                                fsm,
                                l2_act,
                            ),
                            ProofTrace {
                                rule_name,
                                prover: DeterministicSmtProver::new(),
                                adversary_denom_hash: None,
                                taper_scale: None,
                                outcome: ProofOutcome::PreSmtGate,
                            },
                        );
                    }
                    true => {}
                }
            }
            _ => {
                let _ = dag.set_node_status(0, NodeStatus::Failed);
                let _ = dag.resolve_readiness(engine.meter_mut());
                let (crc, fsm) = seal_engine_checkpoint(
                    &mut engine,
                    rule_key,
                    false,
                    REASON_INVALID_NUMERIC,
                    spec.rule_version,
                    l2_act,
                );
                return (
                    make_verdict(
                        0,
                        t0,
                        crc,
                        REASON_INVALID_NUMERIC,
                        spec.rule_version,
                        0,
                        VERDICT_FAIL_CLOSED,
                        0,
                        fsm,
                        l2_act,
                    ),
                    ProofTrace {
                        rule_name,
                        prover: DeterministicSmtProver::new(),
                        adversary_denom_hash: None,
                        taper_scale: None,
                        outcome: ProofOutcome::PreSmtGate,
                    },
                );
            }
        }
        c_idx += 1;
    }

    let denom_hash_opt = match spec.denom_var == VAR_NONE {
        true => None,
        false => {
            let h = custom_var_hash(spec.denom_var);
            let _ = prover.ensure_variable(h);
            Some(h)
        }
    };

    let _ = dag.set_node_status(0, NodeStatus::Succeeded);
    let _ = dag.resolve_readiness(engine.meter_mut());

    let propagated = prover.propagate_bounds();
    let (reason_code, dag_verified, verdict_code, smt_sat, outcome) = match propagated {
        false => {
            let _ = dag.set_node_status(1, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            (
                REASON_SMT_INVARIANT_VIOLATED,
                1u32,
                VERDICT_FAIL_CLOSED,
                0u8,
                ProofOutcome::Unsat,
            )
        }
        true => {
            let adversary = MathematicalAdversaryEngine::new();
            let adversary_survived = match denom_hash_opt {
                Some(dh) => matches!(
                    adversary.challenge_theorem(true, true, Some(dh), 0, &mut prover),
                    RefutationVerdict::SurvivedAdversary { .. }
                ),
                None => true,
            };

            match (adversary_survived, denom_hash_opt) {
                (false, Some(dh)) => {
                    let mut ce_prover = prover;
                    let added_zero = ce_prover.add_precondition(SmtConstraint {
                        lhs_var_hash: dh,
                        op: SmtRelationOp::Equal,
                        rhs_constant: 0,
                        rhs_var_hash: None,
                    });
                    match added_zero && ce_prover.propagate_bounds() {
                        true => match ce_prover.find_verified_witness() {
                            Some(ce_witness) => {
                                let _ = dag.set_node_status(1, NodeStatus::Failed);
                                let _ = dag.resolve_readiness(engine.meter_mut());
                                (
                                    REASON_ADVERSARY_ZERO_DIVISOR,
                                    1u32,
                                    VERDICT_FAIL_CLOSED,
                                    0u8,
                                    ProofOutcome::ZeroDivisorCounterexample {
                                        denom_hash: dh,
                                        witness: ce_witness,
                                    },
                                )
                            }
                            None => {
                                let _ = dag.set_node_status(1, NodeStatus::Failed);
                                let _ = dag.resolve_readiness(engine.meter_mut());
                                (
                                    REASON_SMT_INCONCLUSIVE,
                                    1u32,
                                    VERDICT_FAIL_CLOSED,
                                    0u8,
                                    ProofOutcome::Inconclusive,
                                )
                            }
                        },
                        false => match prover.find_verified_witness() {
                            Some(witness) => {
                                let _ = dag.set_node_status(1, NodeStatus::Succeeded);
                                let _ = dag.resolve_readiness(engine.meter_mut());
                                let _ = dag.set_node_status(2, NodeStatus::Succeeded);
                                (
                                    REASON_OK,
                                    3u32,
                                    VERDICT_PASS,
                                    1u8,
                                    ProofOutcome::Pass { witness },
                                )
                            }
                            None => {
                                let _ = dag.set_node_status(1, NodeStatus::Failed);
                                let _ = dag.resolve_readiness(engine.meter_mut());
                                (
                                    REASON_SMT_INCONCLUSIVE,
                                    1u32,
                                    VERDICT_FAIL_CLOSED,
                                    0u8,
                                    ProofOutcome::Inconclusive,
                                )
                            }
                        },
                    }
                }
                _ => match prover.find_verified_witness() {
                    Some(witness) => {
                        let _ = dag.set_node_status(1, NodeStatus::Succeeded);
                        let _ = dag.resolve_readiness(engine.meter_mut());
                        let _ = dag.set_node_status(2, NodeStatus::Succeeded);
                        (
                            REASON_OK,
                            3u32,
                            VERDICT_PASS,
                            1u8,
                            ProofOutcome::Pass { witness },
                        )
                    }
                    None => {
                        let _ = dag.set_node_status(1, NodeStatus::Failed);
                        let _ = dag.resolve_readiness(engine.meter_mut());
                        (
                            REASON_SMT_INCONCLUSIVE,
                            1u32,
                            VERDICT_FAIL_CLOSED,
                            0u8,
                            ProofOutcome::Inconclusive,
                        )
                    }
                },
            }
        }
    };

    let (crc, fsm) = seal_engine_checkpoint(
        &mut engine,
        rule_key,
        verdict_code == VERDICT_PASS,
        reason_code,
        spec.rule_version,
        l2_act,
    );

    (
        make_verdict(
            0,
            t0,
            crc,
            reason_code,
            spec.rule_version,
            dag_verified,
            verdict_code,
            smt_sat,
            fsm,
            l2_act,
        ),
        ProofTrace {
            rule_name,
            prover,
            adversary_denom_hash: denom_hash_opt,
            taper_scale: None,
            outcome,
        },
    )
}

/// Checks length_mm / height_mm >= min_ratio_num / min_ratio_den in exact i128 nanometers.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn garry_verify_taper_ratio(
    length_mm: f64,
    height_mm: f64,
    min_ratio_num: u32,
    min_ratio_den: u32,
    rule_version: u32,
) -> GarryGuardVerdict {
    eval_taper_ratio(
        length_mm,
        height_mm,
        min_ratio_num,
        min_ratio_den,
        rule_version,
    )
    .0
}

/// Same as `garry_verify_taper_ratio`, also returning an SMT-LIB2 (1) or Lean 4 (2) proof.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn garry_verify_taper_ratio_with_proof(
    length_mm: f64,
    height_mm: f64,
    min_ratio_num: u32,
    min_ratio_den: u32,
    rule_version: u32,
    artifact_kind: u8,
) -> GarryProofArtifact {
    let (verdict, trace) = eval_taper_ratio(
        length_mm,
        height_mm,
        min_ratio_num,
        min_ratio_den,
        rule_version,
    );
    emit_proof_artifact(&trace, verdict, artifact_kind)
}

/// Checks actual_mm >= required_min_mm; fails closed if evidence is missing or non-finite.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn garry_verify_min_threshold(
    actual_mm: f64,
    required_min_mm: f64,
    has_evidence_doc: u8,
    rule_version: u32,
) -> GarryGuardVerdict {
    eval_min_threshold(actual_mm, required_min_mm, has_evidence_doc, rule_version).0
}

/// Same as `garry_verify_min_threshold`, also returning an SMT-LIB2 (1) or Lean 4 (2) proof.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn garry_verify_min_threshold_with_proof(
    actual_mm: f64,
    required_min_mm: f64,
    has_evidence_doc: u8,
    rule_version: u32,
    artifact_kind: u8,
) -> GarryProofArtifact {
    let (verdict, trace) =
        eval_min_threshold(actual_mm, required_min_mm, has_evidence_doc, rule_version);
    emit_proof_artifact(&trace, verdict, artifact_kind)
}

/// Evaluates an arbitrary caller-supplied integer constraint system over up to 16 variables.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn garry_verify_custom_system(spec: GarryCustomSystemSpec) -> GarryGuardVerdict {
    eval_custom_system(spec).0
}

/// Same as `garry_verify_custom_system`, also returning an SMT-LIB2 (1) or Lean 4 (2) proof.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn garry_verify_custom_system_with_proof(
    spec: GarryCustomSystemSpec,
    artifact_kind: u8,
) -> GarryProofArtifact {
    let (verdict, trace) = eval_custom_system(spec);
    emit_proof_artifact(&trace, verdict, artifact_kind)
}

fn eval_patch_deadlock(spec: GarryPatchDeadlockSpec) -> (GarryGuardVerdict, ProofTrace) {
    let t0 = Instant::now();
    let rule_name = "patch_deadlock";
    let rule_key = b"patch_deadlock";

    let mut engine = DeterministicEngine::new(1000);
    let _ = engine.register_action("VERIFY_RULE", store_verdict_handler);
    let _ = engine.trigger_planning();

    let (formula_buf, formula_len) = encode_patch_deadlock_formula_stack(&spec);
    let l2_act = run_l2_hypergraph_and_sliding_pipeline(
        &mut engine,
        rule_key,
        &formula_buf[..formula_len],
        CUSTOM_SEMANTIC_MASK | SEMANTIC_CEI_STATE_LOCK,
    );

    let mut dag = build_verification_dag();

    match l2_act.gate_ok {
        false => {
            let _ = dag.set_node_status(0, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            let (crc, fsm) = seal_engine_checkpoint(
                &mut engine,
                rule_key,
                false,
                REASON_FUNNEL_DENIED,
                spec.rule_version,
                l2_act,
            );
            return (
                make_verdict(
                    0,
                    t0,
                    crc,
                    REASON_FUNNEL_DENIED,
                    spec.rule_version,
                    0,
                    VERDICT_FAIL_CLOSED,
                    0,
                    fsm,
                    l2_act,
                ),
                ProofTrace {
                    rule_name,
                    prover: DeterministicSmtProver::new(),
                    adversary_denom_hash: None,
                    taper_scale: None,
                    outcome: ProofOutcome::PreSmtGate,
                },
            );
        }
        true => {}
    }

    match spec.has_evidence_doc == 1 {
        false => {
            let _ = dag.set_node_status(0, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            let (crc, fsm) = seal_engine_checkpoint(
                &mut engine,
                rule_key,
                false,
                REASON_MISSING_EVIDENCE,
                spec.rule_version,
                l2_act,
            );
            return (
                make_verdict(
                    0,
                    t0,
                    crc,
                    REASON_MISSING_EVIDENCE,
                    spec.rule_version,
                    0,
                    VERDICT_FAIL_CLOSED,
                    0,
                    fsm,
                    l2_act,
                ),
                ProofTrace {
                    rule_name,
                    prover: DeterministicSmtProver::new(),
                    adversary_denom_hash: None,
                    taper_scale: None,
                    outcome: ProofOutcome::PreSmtGate,
                },
            );
        }
        true => {}
    }

    let base_c = spec.base_count as usize;
    let patch_c = spec.patch_count as usize;
    let bad_c = spec.bad_state_count as usize;
    let live_c = base_c.saturating_add(patch_c);
    let total_c = live_c.saturating_add(bad_c);
    let counts_valid = base_c > 0 && patch_c > 0 && bad_c > 0 && total_c <= MAX_CUSTOM_CONSTRAINTS;

    match counts_valid {
        false => {
            let _ = dag.set_node_status(0, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            let (crc, fsm) = seal_engine_checkpoint(
                &mut engine,
                rule_key,
                false,
                REASON_INVALID_NUMERIC,
                spec.rule_version,
                l2_act,
            );
            return (
                make_verdict(
                    0,
                    t0,
                    crc,
                    REASON_INVALID_NUMERIC,
                    spec.rule_version,
                    0,
                    VERDICT_FAIL_CLOSED,
                    0,
                    fsm,
                    l2_act,
                ),
                ProofTrace {
                    rule_name,
                    prover: DeterministicSmtProver::new(),
                    adversary_denom_hash: None,
                    taper_scale: None,
                    outcome: ProofOutcome::PreSmtGate,
                },
            );
        }
        true => {}
    }

    let mut live_prover = DeterministicSmtProver::new();
    let mut c_idx = 0usize;
    while c_idx < live_c {
        let item = spec.constraints[c_idx];
        let lhs_ok = (item.lhs_var as usize) < MAX_SMT_VARS;
        let rhs_ok = item.rhs_var == VAR_NONE || (item.rhs_var as usize) < MAX_SMT_VARS;
        let op_opt = decode_op(item.op);

        match (lhs_ok, rhs_ok, op_opt) {
            (true, true, Some(op)) => {
                let rhs_hash = match item.rhs_var == VAR_NONE {
                    true => None,
                    false => Some(custom_var_hash(item.rhs_var)),
                };
                let added = live_prover.add_precondition(SmtConstraint {
                    lhs_var_hash: custom_var_hash(item.lhs_var),
                    op,
                    rhs_constant: item.rhs_offset as i128,
                    rhs_var_hash: rhs_hash,
                });
                match added {
                    false => {
                        let _ = dag.set_node_status(0, NodeStatus::Failed);
                        let _ = dag.resolve_readiness(engine.meter_mut());
                        let (crc, fsm) = seal_engine_checkpoint(
                            &mut engine,
                            rule_key,
                            false,
                            REASON_INVALID_NUMERIC,
                            spec.rule_version,
                            l2_act,
                        );
                        return (
                            make_verdict(
                                0,
                                t0,
                                crc,
                                REASON_INVALID_NUMERIC,
                                spec.rule_version,
                                0,
                                VERDICT_FAIL_CLOSED,
                                0,
                                fsm,
                                l2_act,
                            ),
                            ProofTrace {
                                rule_name,
                                prover: DeterministicSmtProver::new(),
                                adversary_denom_hash: None,
                                taper_scale: None,
                                outcome: ProofOutcome::PreSmtGate,
                            },
                        );
                    }
                    true => {}
                }
            }
            _ => {
                let _ = dag.set_node_status(0, NodeStatus::Failed);
                let _ = dag.resolve_readiness(engine.meter_mut());
                let (crc, fsm) = seal_engine_checkpoint(
                    &mut engine,
                    rule_key,
                    false,
                    REASON_INVALID_NUMERIC,
                    spec.rule_version,
                    l2_act,
                );
                return (
                    make_verdict(
                        0,
                        t0,
                        crc,
                        REASON_INVALID_NUMERIC,
                        spec.rule_version,
                        0,
                        VERDICT_FAIL_CLOSED,
                        0,
                        fsm,
                        l2_act,
                    ),
                    ProofTrace {
                        rule_name,
                        prover: DeterministicSmtProver::new(),
                        adversary_denom_hash: None,
                        taper_scale: None,
                        outcome: ProofOutcome::PreSmtGate,
                    },
                );
            }
        }
        c_idx += 1;
    }

    // Register bad-state vars in live_prover so variable indices match.
    let mut b_idx = live_c;
    while b_idx < total_c {
        let item = spec.constraints[b_idx];
        let lhs_ok = (item.lhs_var as usize) < MAX_SMT_VARS;
        let rhs_ok = item.rhs_var == VAR_NONE || (item.rhs_var as usize) < MAX_SMT_VARS;
        let op_opt = decode_op(item.op);

        match (lhs_ok, rhs_ok, op_opt) {
            (true, true, Some(_)) => {
                let _ = live_prover.ensure_variable(custom_var_hash(item.lhs_var));
                match item.rhs_var == VAR_NONE {
                    true => {}
                    false => {
                        let _ = live_prover.ensure_variable(custom_var_hash(item.rhs_var));
                    }
                }
            }
            _ => {
                let _ = dag.set_node_status(0, NodeStatus::Failed);
                let _ = dag.resolve_readiness(engine.meter_mut());
                let (crc, fsm) = seal_engine_checkpoint(
                    &mut engine,
                    rule_key,
                    false,
                    REASON_INVALID_NUMERIC,
                    spec.rule_version,
                    l2_act,
                );
                return (
                    make_verdict(
                        0,
                        t0,
                        crc,
                        REASON_INVALID_NUMERIC,
                        spec.rule_version,
                        0,
                        VERDICT_FAIL_CLOSED,
                        0,
                        fsm,
                        l2_act,
                    ),
                    ProofTrace {
                        rule_name,
                        prover: DeterministicSmtProver::new(),
                        adversary_denom_hash: None,
                        taper_scale: None,
                        outcome: ProofOutcome::PreSmtGate,
                    },
                );
            }
        }
        b_idx += 1;
    }

    let mut full_prover = live_prover;
    let mut f_idx = live_c;
    while f_idx < total_c {
        let item = spec.constraints[f_idx];
        let op = match decode_op(item.op) {
            Some(o) => o,
            None => SmtRelationOp::Equal,
        };
        let rhs_hash = match item.rhs_var == VAR_NONE {
            true => None,
            false => Some(custom_var_hash(item.rhs_var)),
        };
        let _ = full_prover.add_precondition(SmtConstraint {
            lhs_var_hash: custom_var_hash(item.lhs_var),
            op,
            rhs_constant: item.rhs_offset as i128,
            rhs_var_hash: rhs_hash,
        });
        f_idx += 1;
    }

    let _ = dag.set_node_status(0, NodeStatus::Succeeded);
    let _ = dag.resolve_readiness(engine.meter_mut());

    // Check Base /\ Patch liveness.
    let live_ok = live_prover.propagate_bounds();
    let (reason_code, dag_verified, verdict_code, smt_sat, trace_prover, outcome) = match live_ok {
        false => {
            let _ = dag.set_node_status(1, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            (
                REASON_PATCH_VACUOUS_DEADLOCK,
                1u32,
                VERDICT_FAIL_CLOSED,
                0u8,
                live_prover,
                ProofOutcome::PatchVacuousUnsat,
            )
        }
        true => match live_prover.find_verified_witness() {
            None => {
                let _ = dag.set_node_status(1, NodeStatus::Failed);
                let _ = dag.resolve_readiness(engine.meter_mut());
                (
                    REASON_SMT_INCONCLUSIVE,
                    1u32,
                    VERDICT_FAIL_CLOSED,
                    0u8,
                    live_prover,
                    ProofOutcome::Inconclusive,
                )
            }
            Some(liveness_witness) => {
                // Check Base /\ Patch /\ BadState reachability.
                match full_prover.propagate_bounds() {
                    false => {
                        let _ = dag.set_node_status(1, NodeStatus::Succeeded);
                        let _ = dag.resolve_readiness(engine.meter_mut());
                        let _ = dag.set_node_status(2, NodeStatus::Succeeded);
                        (
                            REASON_OK,
                            3u32,
                            VERDICT_PASS,
                            1u8,
                            full_prover,
                            ProofOutcome::PatchSealed {
                                live_constraint_count: live_c,
                                liveness_witness,
                            },
                        )
                    }
                    true => match full_prover.find_verified_witness() {
                        Some(ce_witness) => {
                            let _ = dag.set_node_status(1, NodeStatus::Failed);
                            let _ = dag.resolve_readiness(engine.meter_mut());
                            (
                                REASON_PATCH_DEADLOCK_BYPASSED,
                                1u32,
                                VERDICT_FAIL_CLOSED,
                                0u8,
                                full_prover,
                                ProofOutcome::PatchBypassed {
                                    witness: ce_witness,
                                },
                            )
                        }
                        None => {
                            let _ = dag.set_node_status(1, NodeStatus::Failed);
                            let _ = dag.resolve_readiness(engine.meter_mut());
                            (
                                REASON_SMT_INCONCLUSIVE,
                                1u32,
                                VERDICT_FAIL_CLOSED,
                                0u8,
                                full_prover,
                                ProofOutcome::Inconclusive,
                            )
                        }
                    },
                }
            }
        },
    };

    let (crc, fsm) = seal_engine_checkpoint(
        &mut engine,
        rule_key,
        verdict_code == VERDICT_PASS,
        reason_code,
        spec.rule_version,
        l2_act,
    );

    (
        make_verdict(
            0,
            t0,
            crc,
            reason_code,
            spec.rule_version,
            dag_verified,
            verdict_code,
            smt_sat,
            fsm,
            l2_act,
        ),
        ProofTrace {
            rule_name,
            prover: trace_prover,
            adversary_denom_hash: None,
            taper_scale: None,
            outcome,
        },
    )
}

/// Checks whether proposed patch constraints seal forbidden states while preserving liveness.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn garry_verify_patch_deadlock(spec: GarryPatchDeadlockSpec) -> GarryGuardVerdict {
    eval_patch_deadlock(spec).0
}

/// Same as `garry_verify_patch_deadlock`, also returning an SMT-LIB2 (1) or Lean 4 (2) proof.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn garry_verify_patch_deadlock_with_proof(
    spec: GarryPatchDeadlockSpec,
    artifact_kind: u8,
) -> GarryProofArtifact {
    let (verdict, trace) = eval_patch_deadlock(spec);
    emit_proof_artifact(&trace, verdict, artifact_kind)
}

fn encode_constraint_formula_stack(c: &GarryConstraintSpec) -> ([u8; 24], usize) {
    let mut raw = [0u8; 17];
    raw[0..4].copy_from_slice(&c.lhs_var.to_le_bytes());
    raw[4..8].copy_from_slice(&c.rhs_var.to_le_bytes());
    raw[8..16].copy_from_slice(&c.rhs_offset.to_le_bytes());
    raw[16] = c.op;
    let crc = calculate_crc32(&raw);
    let mut out = [0u8; 24];
    let prefix = b"ax_lin_";
    out[..prefix.len()].copy_from_slice(prefix);
    let end = write_hex_u32_slice(&mut out, prefix.len(), crc);
    (out, end)
}

fn eval_swarm_verified_system(spec: GarrySwarmVerifySpec) -> (GarryGuardVerdict, ProofTrace) {
    let t0 = Instant::now();
    let rule_name = "swarm_tier1";
    let rule_key = b"swarm_tier1";

    let mut engine = DeterministicEngine::new(1000);
    let _ = engine.register_action("VERIFY_RULE", store_verdict_handler);
    let _ = engine.trigger_planning();

    let mut dag = build_verification_dag();
    let empty_l2 = L2PipelineActivation {
        axiom_id: 0,
        axiom_signature_crc32: 0,
        hypergraph_edges: 0,
        pipeline_stages_verified: 0,
        l1_promoted: 0,
        gate_ok: false,
    };

    match spec.has_evidence_doc == 1 {
        false => {
            let _ = dag.set_node_status(0, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            let (crc, fsm) = seal_engine_checkpoint(
                &mut engine,
                rule_key,
                false,
                REASON_MISSING_EVIDENCE,
                spec.rule_version,
                empty_l2,
            );
            return (
                make_verdict(
                    0,
                    t0,
                    crc,
                    REASON_MISSING_EVIDENCE,
                    spec.rule_version,
                    0,
                    VERDICT_FAIL_CLOSED,
                    0,
                    fsm,
                    empty_l2,
                ),
                ProofTrace {
                    rule_name,
                    prover: DeterministicSmtProver::new(),
                    adversary_denom_hash: None,
                    taper_scale: None,
                    outcome: ProofOutcome::PreSmtGate,
                },
            );
        }
        true => {}
    }

    let ax_count = spec.axiom_count as usize;
    let st_count = spec.state_count as usize;
    let denom_valid = spec.denom_var == VAR_NONE || (spec.denom_var as usize) < MAX_SMT_VARS;
    let counts_valid = ax_count > 0
        && ax_count <= MAX_SWARM_AXIOMS
        && st_count > 0
        && st_count <= MAX_STATE_CONSTRAINTS;

    match counts_valid && denom_valid {
        false => {
            let _ = dag.set_node_status(0, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            let (crc, fsm) = seal_engine_checkpoint(
                &mut engine,
                rule_key,
                false,
                REASON_INVALID_NUMERIC,
                spec.rule_version,
                empty_l2,
            );
            return (
                make_verdict(
                    0,
                    t0,
                    crc,
                    REASON_INVALID_NUMERIC,
                    spec.rule_version,
                    0,
                    VERDICT_FAIL_CLOSED,
                    0,
                    fsm,
                    empty_l2,
                ),
                ProofTrace {
                    rule_name,
                    prover: DeterministicSmtProver::new(),
                    adversary_denom_hash: None,
                    taper_scale: None,
                    outcome: ProofOutcome::PreSmtGate,
                },
            );
        }
        true => {}
    }

    // Ingest axioms into L2 hypergraph.
    let mut l2 = AxiomHyperGraphL2::new();
    let mut assigned_ids = [0u32; MAX_SWARM_AXIOMS];
    let mut a_idx = 0usize;
    while a_idx < ax_count {
        let ax = spec.axioms[a_idx];
        let k_len = ax.key_len as usize;
        let key_ok = k_len > 0 && k_len <= ax.key.len();
        let lhs_ok = (ax.constraint.lhs_var as usize) < MAX_SMT_VARS;
        let rhs_ok =
            ax.constraint.rhs_var == VAR_NONE || (ax.constraint.rhs_var as usize) < MAX_SMT_VARS;
        let op_ok = decode_op(ax.constraint.op).is_some();

        match key_ok && lhs_ok && rhs_ok && op_ok {
            false => {
                let _ = dag.set_node_status(0, NodeStatus::Failed);
                let _ = dag.resolve_readiness(engine.meter_mut());
                let (crc, fsm) = seal_engine_checkpoint(
                    &mut engine,
                    rule_key,
                    false,
                    REASON_INVALID_NUMERIC,
                    spec.rule_version,
                    empty_l2,
                );
                return (
                    make_verdict(
                        0,
                        t0,
                        crc,
                        REASON_INVALID_NUMERIC,
                        spec.rule_version,
                        0,
                        VERDICT_FAIL_CLOSED,
                        0,
                        fsm,
                        empty_l2,
                    ),
                    ProofTrace {
                        rule_name,
                        prover: DeterministicSmtProver::new(),
                        adversary_denom_hash: None,
                        taper_scale: None,
                        outcome: ProofOutcome::PreSmtGate,
                    },
                );
            }
            true => {
                let (f_buf, f_len) = encode_constraint_formula_stack(&ax.constraint);
                let id = l2.upsert_axiom(&ax.key[..k_len], &f_buf[..f_len], ax.semantic_mask);
                assigned_ids[a_idx] = id;
            }
        }
        a_idx += 1;
    }

    let _ = l2.apply_epoch_decay(25, spec.problem_mask);
    let hypergraph_edges = l2.active_edge_count() as u16;

    // Filter L2 axioms against problem_mask.
    let mut funnel = AcceptDenyFunnel::new();
    let mut f_idx = 0usize;
    while f_idx < ax_count {
        let id = assigned_ids[f_idx];
        match l2.lookup_axiom_by_id(id) {
            Some(node) => {
                let entry = AxiomFastGateEntry::new(
                    node.signature_crc32,
                    node.semantic_bitmask,
                    node.semantic_bitmask,
                    node.axiom_id,
                );
                funnel.evaluate(spec.problem_mask, entry);
            }
            None => {}
        }
        f_idx += 1;
    }

    let mut pipeline = SlidingAxiomPipeline::new();
    let pipe_report = pipeline.execute_sliding_chain(&funnel, |entry, slot_idx, scratch| {
        let valid = entry.axiom_id > 0 && entry.signature_hash != 0;
        let slot = slot_idx % 4;
        scratch[slot] += 1.0;
        valid
    });

    let promoted = match funnel.accepted_count > 0 {
        true => l2
            .promote_top_resonating_to_l1(
                spec.problem_mask,
                funnel.accepted_count,
                engine.storage_mut(),
            )
            .unwrap_or(0),
        false => 0,
    };

    let mut combined_sig = 0u32;
    let mut primary_axiom_id = 0u32;
    let mut acc_i = 0usize;
    while acc_i < funnel.accepted_count {
        match funnel.accepted[acc_i] {
            Some(entry) => {
                match primary_axiom_id == 0 {
                    true => primary_axiom_id = entry.axiom_id,
                    false => {}
                }
                combined_sig = combined_sig.rotate_left(3) ^ entry.signature_hash;
            }
            None => {}
        }
        acc_i += 1;
    }

    let l2_act = L2PipelineActivation {
        axiom_id: primary_axiom_id,
        axiom_signature_crc32: combined_sig,
        hypergraph_edges,
        pipeline_stages_verified: pipe_report.stages_verified as u16,
        l1_promoted: promoted as u8,
        gate_ok: promoted > 0
            && funnel.accepted_count > 0
            && combined_sig != 0
            && pipe_report.converged
            && pipe_report.stages_verified > 0,
    };

    match l2_act.gate_ok {
        false => {
            let _ = dag.set_node_status(0, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            let (crc, fsm) = seal_engine_checkpoint(
                &mut engine,
                rule_key,
                false,
                REASON_FUNNEL_DENIED,
                spec.rule_version,
                l2_act,
            );
            return (
                make_verdict(
                    0,
                    t0,
                    crc,
                    REASON_FUNNEL_DENIED,
                    spec.rule_version,
                    0,
                    VERDICT_FAIL_CLOSED,
                    0,
                    fsm,
                    l2_act,
                ),
                ProofTrace {
                    rule_name,
                    prover: DeterministicSmtProver::new(),
                    adversary_denom_hash: None,
                    taper_scale: None,
                    outcome: ProofOutcome::PreSmtGate,
                },
            );
        }
        true => {}
    }

    // Load accepted axioms and runtime state into SMT prover.
    let mut prover = DeterministicSmtProver::new();
    let mut p_idx = 0usize;
    while p_idx < funnel.accepted_count {
        match funnel.accepted[p_idx] {
            Some(entry) => {
                let mut scan = 0usize;
                while scan < ax_count {
                    match assigned_ids[scan] == entry.axiom_id {
                        true => {
                            let item = spec.axioms[scan].constraint;
                            let op = match decode_op(item.op) {
                                Some(o) => o,
                                None => SmtRelationOp::Equal,
                            };
                            let rhs_hash = match item.rhs_var == VAR_NONE {
                                true => None,
                                false => Some(custom_var_hash(item.rhs_var)),
                            };
                            let _ = prover.add_precondition(SmtConstraint {
                                lhs_var_hash: custom_var_hash(item.lhs_var),
                                op,
                                rhs_constant: item.rhs_offset as i128,
                                rhs_var_hash: rhs_hash,
                            });
                            break;
                        }
                        false => scan += 1,
                    }
                }
            }
            None => {}
        }
        p_idx += 1;
    }

    let mut s_idx = 0usize;
    while s_idx < st_count {
        let item = spec.state_constraints[s_idx];
        let lhs_ok = (item.lhs_var as usize) < MAX_SMT_VARS;
        let rhs_ok = item.rhs_var == VAR_NONE || (item.rhs_var as usize) < MAX_SMT_VARS;
        let op_opt = decode_op(item.op);

        match (lhs_ok, rhs_ok, op_opt) {
            (true, true, Some(op)) => {
                let rhs_hash = match item.rhs_var == VAR_NONE {
                    true => None,
                    false => Some(custom_var_hash(item.rhs_var)),
                };
                let added = prover.add_precondition(SmtConstraint {
                    lhs_var_hash: custom_var_hash(item.lhs_var),
                    op,
                    rhs_constant: item.rhs_offset as i128,
                    rhs_var_hash: rhs_hash,
                });
                match added {
                    false => {
                        let _ = dag.set_node_status(0, NodeStatus::Failed);
                        let _ = dag.resolve_readiness(engine.meter_mut());
                        let (crc, fsm) = seal_engine_checkpoint(
                            &mut engine,
                            rule_key,
                            false,
                            REASON_INVALID_NUMERIC,
                            spec.rule_version,
                            l2_act,
                        );
                        return (
                            make_verdict(
                                0,
                                t0,
                                crc,
                                REASON_INVALID_NUMERIC,
                                spec.rule_version,
                                0,
                                VERDICT_FAIL_CLOSED,
                                0,
                                fsm,
                                l2_act,
                            ),
                            ProofTrace {
                                rule_name,
                                prover: DeterministicSmtProver::new(),
                                adversary_denom_hash: None,
                                taper_scale: None,
                                outcome: ProofOutcome::PreSmtGate,
                            },
                        );
                    }
                    true => {}
                }
            }
            _ => {
                let _ = dag.set_node_status(0, NodeStatus::Failed);
                let _ = dag.resolve_readiness(engine.meter_mut());
                let (crc, fsm) = seal_engine_checkpoint(
                    &mut engine,
                    rule_key,
                    false,
                    REASON_INVALID_NUMERIC,
                    spec.rule_version,
                    l2_act,
                );
                return (
                    make_verdict(
                        0,
                        t0,
                        crc,
                        REASON_INVALID_NUMERIC,
                        spec.rule_version,
                        0,
                        VERDICT_FAIL_CLOSED,
                        0,
                        fsm,
                        l2_act,
                    ),
                    ProofTrace {
                        rule_name,
                        prover: DeterministicSmtProver::new(),
                        adversary_denom_hash: None,
                        taper_scale: None,
                        outcome: ProofOutcome::PreSmtGate,
                    },
                );
            }
        }
        s_idx += 1;
    }

    let denom_hash_opt = match spec.denom_var == VAR_NONE {
        true => None,
        false => {
            let h = custom_var_hash(spec.denom_var);
            let _ = prover.ensure_variable(h);
            Some(h)
        }
    };

    let _ = dag.set_node_status(0, NodeStatus::Succeeded);
    let _ = dag.resolve_readiness(engine.meter_mut());

    let propagated = prover.propagate_bounds();
    let (reason_code, dag_verified, verdict_code, smt_sat, outcome) = match propagated {
        false => {
            let _ = dag.set_node_status(1, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            (
                REASON_SMT_INVARIANT_VIOLATED,
                1u32,
                VERDICT_FAIL_CLOSED,
                0u8,
                ProofOutcome::Unsat,
            )
        }
        true => {
            let adversary = MathematicalAdversaryEngine::new();
            let adversary_survived = match denom_hash_opt {
                Some(dh) => matches!(
                    adversary.challenge_theorem(true, true, Some(dh), 0, &mut prover),
                    RefutationVerdict::SurvivedAdversary { .. }
                ),
                None => true,
            };

            match (adversary_survived, denom_hash_opt) {
                (false, Some(dh)) => {
                    let mut ce_prover = prover;
                    let added_zero = ce_prover.add_precondition(SmtConstraint {
                        lhs_var_hash: dh,
                        op: SmtRelationOp::Equal,
                        rhs_constant: 0,
                        rhs_var_hash: None,
                    });
                    match added_zero && ce_prover.propagate_bounds() {
                        true => match ce_prover.find_verified_witness() {
                            Some(ce_witness) => {
                                let _ = dag.set_node_status(1, NodeStatus::Failed);
                                let _ = dag.resolve_readiness(engine.meter_mut());
                                (
                                    REASON_ADVERSARY_ZERO_DIVISOR,
                                    1u32,
                                    VERDICT_FAIL_CLOSED,
                                    0u8,
                                    ProofOutcome::ZeroDivisorCounterexample {
                                        denom_hash: dh,
                                        witness: ce_witness,
                                    },
                                )
                            }
                            None => {
                                let _ = dag.set_node_status(1, NodeStatus::Failed);
                                let _ = dag.resolve_readiness(engine.meter_mut());
                                (
                                    REASON_SMT_INCONCLUSIVE,
                                    1u32,
                                    VERDICT_FAIL_CLOSED,
                                    0u8,
                                    ProofOutcome::Inconclusive,
                                )
                            }
                        },
                        false => match prover.find_verified_witness() {
                            Some(witness) => {
                                let _ = dag.set_node_status(1, NodeStatus::Succeeded);
                                let _ = dag.resolve_readiness(engine.meter_mut());
                                let _ = dag.set_node_status(2, NodeStatus::Succeeded);
                                (
                                    REASON_OK,
                                    3u32,
                                    VERDICT_PASS,
                                    1u8,
                                    ProofOutcome::Pass { witness },
                                )
                            }
                            None => {
                                let _ = dag.set_node_status(1, NodeStatus::Failed);
                                let _ = dag.resolve_readiness(engine.meter_mut());
                                (
                                    REASON_SMT_INCONCLUSIVE,
                                    1u32,
                                    VERDICT_FAIL_CLOSED,
                                    0u8,
                                    ProofOutcome::Inconclusive,
                                )
                            }
                        },
                    }
                }
                _ => match prover.find_verified_witness() {
                    Some(witness) => {
                        let _ = dag.set_node_status(1, NodeStatus::Succeeded);
                        let _ = dag.resolve_readiness(engine.meter_mut());
                        let _ = dag.set_node_status(2, NodeStatus::Succeeded);
                        (
                            REASON_OK,
                            3u32,
                            VERDICT_PASS,
                            1u8,
                            ProofOutcome::Pass { witness },
                        )
                    }
                    None => {
                        let _ = dag.set_node_status(1, NodeStatus::Failed);
                        let _ = dag.resolve_readiness(engine.meter_mut());
                        (
                            REASON_SMT_INCONCLUSIVE,
                            1u32,
                            VERDICT_FAIL_CLOSED,
                            0u8,
                            ProofOutcome::Inconclusive,
                        )
                    }
                },
            }
        }
    };

    let (crc, fsm) = seal_engine_checkpoint(
        &mut engine,
        rule_key,
        verdict_code == VERDICT_PASS,
        reason_code,
        spec.rule_version,
        l2_act,
    );

    (
        make_verdict(
            0,
            t0,
            crc,
            reason_code,
            spec.rule_version,
            dag_verified,
            verdict_code,
            smt_sat,
            fsm,
            l2_act,
        ),
        ProofTrace {
            rule_name,
            prover,
            adversary_denom_hash: denom_hash_opt,
            taper_scale: None,
            outcome,
        },
    )
}

/// Filters caller-supplied L2 axioms via AcceptDenyFunnel and verifies runtime state constraints.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn garry_verify_swarm_system(spec: GarrySwarmVerifySpec) -> GarryGuardVerdict {
    eval_swarm_verified_system(spec).0
}

/// Same as `garry_verify_swarm_system`, also returning an SMT-LIB2 (1) or Lean 4 (2) proof.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn garry_verify_swarm_system_with_proof(
    spec: GarrySwarmVerifySpec,
    artifact_kind: u8,
) -> GarryProofArtifact {
    let (verdict, trace) = eval_swarm_verified_system(spec);
    emit_proof_artifact(&trace, verdict, artifact_kind)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof::{
        ARTIFACT_KIND_LEAN4, ARTIFACT_KIND_SMT2, ARTIFACT_STATUS_OK, ARTIFACT_STATUS_PRE_SMT_GATE,
    };

    fn empty_custom_spec(rule_version: u32, denom_var: u32) -> GarryCustomSystemSpec {
        GarryCustomSystemSpec {
            rule_version,
            constraint_count: 0,
            denom_var,
            has_evidence_doc: 1,
            reserved: [0u8; 3],
            constraints: [GarryConstraintSpec {
                lhs_var: 0,
                rhs_var: VAR_NONE,
                rhs_offset: 0,
                op: OP_EQ,
                reserved: [0u8; 7],
            }; MAX_CUSTOM_CONSTRAINTS],
        }
    }

    #[test]
    fn test_taper_ratio_catches_llm_rounding_drift() {
        let v = garry_verify_taper_ratio(299.4, 100.0, 3, 1, 20);
        assert_eq!(v.verdict_code, VERDICT_FAIL_CLOSED);
        assert_eq!(v.reason_code, REASON_SMT_INVARIANT_VIOLATED);
        assert_eq!(v.margin_nm, -600_000);
        assert_eq!(v.l1_promoted, 4);
        assert!(v.axiom_id > 0);
        assert_ne!(v.axiom_signature_crc32, 0);
        assert!(v.hypergraph_edges > 0);
        assert!(v.pipeline_stages_verified >= 4);
        assert_eq!(v.checkpoint_bytes, 7865);
        assert_ne!(v.checkpoint_crc32, 0);
    }

    #[test]
    fn test_taper_ratio_passes_exact_boundary() {
        let v = garry_verify_taper_ratio(300.0, 100.0, 3, 1, 20);
        assert_eq!(v.verdict_code, VERDICT_PASS);
        assert_eq!(v.reason_code, REASON_OK);
        assert_eq!(v.margin_nm, 0);
        assert_eq!(v.dag_nodes_verified, 3);
        assert_eq!(v.l1_promoted, 4);
        assert!(v.pipeline_stages_verified >= 4);
    }

    #[test]
    fn test_shaft_missing_calc_sheet_fails_closed() {
        let v = garry_verify_min_threshold(520.0, f64::NAN, 0, 1);
        assert_eq!(v.verdict_code, VERDICT_FAIL_CLOSED);
        assert_eq!(v.reason_code, REASON_MISSING_EVIDENCE);
        assert_eq!(v.dag_nodes_verified, 0);
        assert_eq!(v.fsm_state, EngineState::Failed.to_u8());
        assert!(v.axiom_id > 0);
        assert_ne!(v.axiom_signature_crc32, 0);
    }

    #[test]
    fn test_shaft_nan_extraction_fails_closed() {
        let v = garry_verify_min_threshold(f64::NAN, 480.0, 1, 1);
        assert_eq!(v.verdict_code, VERDICT_FAIL_CLOSED);
        assert_eq!(v.reason_code, REASON_INVALID_NUMERIC);
    }

    #[test]
    fn test_proof_artifact_abi_size_and_no_vacuous_gate_proof() {
        assert_eq!(core::mem::size_of::<GarryGuardVerdict>(), 56);
        assert_eq!(core::mem::size_of::<GarryConstraintSpec>(), 24);
        assert_eq!(core::mem::size_of::<GarryCustomSystemSpec>(), 784);
        assert_eq!(core::mem::size_of::<GarryProofArtifact>(), 8264);

        let base = garry_verify_taper_ratio(299.4, 100.0, 3, 1, 20);
        let art = garry_verify_taper_ratio_with_proof(299.4, 100.0, 3, 1, 20, ARTIFACT_KIND_SMT2);
        assert_eq!(art.artifact_status, ARTIFACT_STATUS_OK);
        assert!(art.artifact_len > 0);
        assert_eq!(art.verdict.checkpoint_crc32, base.checkpoint_crc32);
        assert_eq!(
            art.verdict.axiom_signature_crc32,
            base.axiom_signature_crc32
        );

        let payload = &art.bytes[..art.artifact_len as usize];
        assert_eq!(art.artifact_crc32, calculate_crc32(payload));
        let text = core::str::from_utf8(payload).unwrap();
        assert!(text.contains("expected=unsat"));
        assert!(text.contains("(assert (= lhs_scaled_nm 299400000))"));

        let gate_art =
            garry_verify_min_threshold_with_proof(520.0, f64::NAN, 0, 1, ARTIFACT_KIND_LEAN4);
        assert_eq!(gate_art.artifact_status, ARTIFACT_STATUS_PRE_SMT_GATE);
        assert_eq!(gate_art.artifact_len, 0);
    }

    #[test]
    fn test_custom_system_settlement_unsat_and_pass() {
        let mut bad = empty_custom_spec(1, VAR_NONE);
        bad.constraints[0] = GarryConstraintSpec {
            lhs_var: 0,
            rhs_var: VAR_NONE,
            rhs_offset: 1000,
            op: OP_EQ,
            reserved: [0u8; 7],
        };
        bad.constraints[1] = GarryConstraintSpec {
            lhs_var: 1,
            rhs_var: 0,
            rhs_offset: -1250,
            op: OP_EQ,
            reserved: [0u8; 7],
        };
        bad.constraints[2] = GarryConstraintSpec {
            lhs_var: 1,
            rhs_var: VAR_NONE,
            rhs_offset: 0,
            op: OP_GE,
            reserved: [0u8; 7],
        };
        bad.constraint_count = 3;

        let bad_art = garry_verify_custom_system_with_proof(bad, ARTIFACT_KIND_LEAN4);
        assert_eq!(bad_art.verdict.verdict_code, VERDICT_FAIL_CLOSED);
        assert_eq!(bad_art.verdict.reason_code, REASON_SMT_INVARIANT_VIOLATED);
        assert_eq!(bad_art.artifact_status, ARTIFACT_STATUS_OK);
        let bad_txt =
            core::str::from_utf8(&bad_art.bytes[..bad_art.artifact_len as usize]).unwrap();
        assert!(bad_txt.contains("theorem garry_custom_tier1_unsat_sound"));
        assert!(bad_txt.contains("#print axioms garry_custom_tier1_unsat_sound"));

        let mut ok = empty_custom_spec(1, 0);
        ok.constraints[0] = bad.constraints[0];
        ok.constraints[1] = GarryConstraintSpec {
            lhs_var: 1,
            rhs_var: 0,
            rhs_offset: -350,
            op: OP_EQ,
            reserved: [0u8; 7],
        };
        ok.constraints[2] = bad.constraints[2];
        ok.constraint_count = 3;

        let ok_art = garry_verify_custom_system_with_proof(ok, ARTIFACT_KIND_LEAN4);
        assert_eq!(ok_art.verdict.verdict_code, VERDICT_PASS);
        assert_eq!(ok_art.artifact_status, ARTIFACT_STATUS_OK);
        assert_ne!(
            bad_art.verdict.axiom_signature_crc32,
            ok_art.verdict.axiom_signature_crc32
        );
        let ok_txt = core::str::from_utf8(&ok_art.bytes[..ok_art.artifact_len as usize]).unwrap();
        assert!(ok_txt.contains("theorem garry_custom_tier1_pass_sat"));
        assert!(ok_txt.contains("theorem garry_custom_tier1_denom_safe"));
        assert!(ok_txt.contains("#print axioms garry_custom_tier1_denom_safe"));
    }

    #[test]
    fn test_custom_system_adversary_zero_divisor_self_refutation() {
        let mut spec = empty_custom_spec(2, 1);
        spec.constraints[0] = GarryConstraintSpec {
            lhs_var: 0,
            rhs_var: VAR_NONE,
            rhs_offset: 500,
            op: OP_GE,
            reserved: [0u8; 7],
        };
        spec.constraints[1] = GarryConstraintSpec {
            lhs_var: 1,
            rhs_var: VAR_NONE,
            rhs_offset: 100,
            op: OP_LE,
            reserved: [0u8; 7],
        };
        spec.constraint_count = 2;

        let art = garry_verify_custom_system_with_proof(spec, ARTIFACT_KIND_LEAN4);
        assert_eq!(art.verdict.verdict_code, VERDICT_FAIL_CLOSED);
        assert_eq!(art.verdict.reason_code, REASON_ADVERSARY_ZERO_DIVISOR);
        assert_eq!(art.artifact_status, ARTIFACT_STATUS_OK);
        let txt = core::str::from_utf8(&art.bytes[..art.artifact_len as usize]).unwrap();
        assert!(txt.contains("theorem garry_custom_tier1_zero_div_ce"));
        assert!(txt.contains("(v1 = 0)"));
        assert!(txt.contains("#print axioms garry_custom_tier1_zero_div_ce"));
    }

    #[test]
    fn test_patch_deadlock_sealed_bypassed_and_vacuous() {
        assert_eq!(core::mem::size_of::<GarryPatchDeadlockSpec>(), 792);

        let c_spec = |lhs_var, op, rhs_var, rhs_offset| GarryConstraintSpec {
            lhs_var,
            rhs_var,
            rhs_offset,
            op,
            reserved: [0u8; 7],
        };

        let mut base = [c_spec(0, OP_EQ, VAR_NONE, 0); MAX_CUSTOM_CONSTRAINTS];
        // Base: v0 in [100, 1000] (escrow), v1 >= 1 (payout), v2 = v0 - 50 (net available)
        base[0] = c_spec(0, OP_GE, VAR_NONE, 100);
        base[1] = c_spec(0, OP_LE, VAR_NONE, 1000);
        base[2] = c_spec(1, OP_GE, VAR_NONE, 1);
        base[3] = c_spec(2, OP_EQ, 0, -50);

        // Superficial patch: v1 <= v0 leaves 50-unit reserve unguarded.
        let mut bypassed = GarryPatchDeadlockSpec {
            rule_version: 1,
            base_count: 4,
            patch_count: 1,
            bad_state_count: 1,
            has_evidence_doc: 1,
            reserved: [0u8; 7],
            constraints: base,
        };
        bypassed.constraints[4] = c_spec(1, OP_LE, 0, 0);
        bypassed.constraints[5] = c_spec(1, OP_GT, 2, 0);

        let b_art = garry_verify_patch_deadlock_with_proof(bypassed, ARTIFACT_KIND_LEAN4);
        assert_eq!(b_art.verdict.verdict_code, VERDICT_FAIL_CLOSED);
        assert_eq!(b_art.verdict.reason_code, REASON_PATCH_DEADLOCK_BYPASSED);
        assert_eq!(b_art.artifact_status, ARTIFACT_STATUS_OK);
        let b_txt = core::str::from_utf8(&b_art.bytes[..b_art.artifact_len as usize]).unwrap();
        assert!(b_txt.contains("theorem garry_patch_deadlock_bypass_ce"));
        assert!(b_txt.contains("#print axioms garry_patch_deadlock_bypass_ce"));

        // Hardened patch: v1 <= v2 seals v1 > v2.
        let mut sealed = bypassed;
        sealed.constraints[4] = c_spec(1, OP_LE, 2, 0);

        let s_art = garry_verify_patch_deadlock_with_proof(sealed, ARTIFACT_KIND_LEAN4);
        assert_eq!(s_art.verdict.verdict_code, VERDICT_PASS);
        assert_eq!(s_art.verdict.reason_code, REASON_OK);
        assert_eq!(s_art.artifact_status, ARTIFACT_STATUS_OK);
        let s_txt = core::str::from_utf8(&s_art.bytes[..s_art.artifact_len as usize]).unwrap();
        assert!(s_txt.contains("theorem garry_patch_deadlock_liveness_sat"));
        assert!(s_txt.contains("theorem garry_patch_deadlock_sealed_unsat"));
        assert!(s_txt.contains("#print axioms garry_patch_deadlock_sealed_unsat"));

        // Vacuous patch: v0 <= 50 contradicts v0 >= 100.
        let mut vacuous = bypassed;
        vacuous.constraints[4] = c_spec(0, OP_LE, VAR_NONE, 50);

        let v_art = garry_verify_patch_deadlock_with_proof(vacuous, ARTIFACT_KIND_LEAN4);
        assert_eq!(v_art.verdict.verdict_code, VERDICT_FAIL_CLOSED);
        assert_eq!(v_art.verdict.reason_code, REASON_PATCH_VACUOUS_DEADLOCK);
        assert_eq!(v_art.artifact_status, ARTIFACT_STATUS_OK);
        let v_txt = core::str::from_utf8(&v_art.bytes[..v_art.artifact_len as usize]).unwrap();
        assert!(v_txt.contains("theorem garry_patch_deadlock_vacuous_unsat"));
        assert!(v_txt.contains("#print axioms garry_patch_deadlock_vacuous_unsat"));
    }

    #[test]
    fn test_swarm_system_filters_by_mask_and_enforces_axioms() {
        assert_eq!(core::mem::size_of::<GarrySwarmAxiomSpec>(), 72);
        assert_eq!(core::mem::size_of::<GarrySwarmVerifySpec>(), 992);

        let make_c = |lhs_var, op, rhs_var, rhs_offset| GarryConstraintSpec {
            lhs_var,
            rhs_var,
            rhs_offset,
            op,
            reserved: [0u8; 7],
        };
        let make_ax = |name: &[u8], mask: u64, c: GarryConstraintSpec| {
            let mut key = [0u8; 32];
            let len = name.len().min(32);
            key[..len].copy_from_slice(&name[..len]);
            GarrySwarmAxiomSpec {
                semantic_mask: mask,
                constraint: c,
                key,
                key_len: len as u8,
                reserved: [0u8; 7],
            }
        };

        let empty_c = make_c(0, OP_EQ, VAR_NONE, 0);
        let empty_ax = make_ax(b"unused", 0, empty_c);
        let mut spec = GarrySwarmVerifySpec {
            problem_mask: 1 << 0,
            rule_version: 1,
            axiom_count: 2,
            state_count: 2,
            denom_var: 0,
            has_evidence_doc: 1,
            reserved: [0u8; 7],
            axioms: [empty_ax; MAX_SWARM_AXIOMS],
            state_constraints: [empty_c; MAX_STATE_CONSTRAINTS],
        };

        // Resonating axiom (mask 1<<0): v0 >= v1 + 10
        spec.axioms[0] = make_ax(b"fin_reserve_buf", 1 << 0, make_c(0, OP_GE, 1, 10));
        // Off-domain axiom (mask 1<<4): v0 <= 50 (must be denied by funnel)
        spec.axioms[1] = make_ax(b"ind_unrelated_cap", 1 << 4, make_c(0, OP_LE, VAR_NONE, 50));

        // State: v0 = 500, v1 = 400 (passes fin_reserve_buf, violates off-domain ind_unrelated_cap)
        spec.state_constraints[0] = make_c(0, OP_EQ, VAR_NONE, 500);
        spec.state_constraints[1] = make_c(1, OP_EQ, VAR_NONE, 400);

        let pass_art = garry_verify_swarm_system_with_proof(spec, ARTIFACT_KIND_LEAN4);
        assert_eq!(pass_art.verdict.verdict_code, VERDICT_PASS);
        assert_eq!(pass_art.verdict.l1_promoted, 1);
        assert_eq!(pass_art.verdict.axiom_id, 1);
        let pass_txt =
            core::str::from_utf8(&pass_art.bytes[..pass_art.artifact_len as usize]).unwrap();
        assert!(pass_txt.contains("theorem garry_swarm_tier1_pass_sat"));
        assert!(pass_txt.contains("theorem garry_swarm_tier1_denom_safe"));

        // Violate resonating axiom: v1 = 495 => 500 >= 505 fails
        let mut bad = spec;
        bad.state_constraints[1] = make_c(1, OP_EQ, VAR_NONE, 495);
        let bad_art = garry_verify_swarm_system_with_proof(bad, ARTIFACT_KIND_LEAN4);
        assert_eq!(bad_art.verdict.verdict_code, VERDICT_FAIL_CLOSED);
        assert_eq!(bad_art.verdict.reason_code, REASON_SMT_INVARIANT_VIOLATED);
        let bad_txt =
            core::str::from_utf8(&bad_art.bytes[..bad_art.artifact_len as usize]).unwrap();
        assert!(bad_txt.contains("theorem garry_swarm_tier1_unsat_sound"));

        // Zero mask => fail-closed at funnel gate, zero vacuous proof
        let mut denied = spec;
        denied.problem_mask = 0;
        let denied_art = garry_verify_swarm_system_with_proof(denied, ARTIFACT_KIND_LEAN4);
        assert_eq!(denied_art.verdict.verdict_code, VERDICT_FAIL_CLOSED);
        assert_eq!(denied_art.verdict.reason_code, REASON_FUNNEL_DENIED);
        assert_eq!(denied_art.artifact_status, ARTIFACT_STATUS_PRE_SMT_GATE);
        assert_eq!(denied_art.artifact_len, 0);
    }
}
