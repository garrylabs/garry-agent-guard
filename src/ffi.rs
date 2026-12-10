//! C-ABI bridge for deterministic fail-closed verification.

use std::time::Instant;

use crate::ephemeral::{
    fnv1a_hash_ascii_lower, AcceptDenyFunnel, AxiomFastGateEntry, SEMANTIC_INVARIANT_CONSERVATION,
    SEMANTIC_PRECISION_DIV,
};
use crate::{
    ActionProposal, AxiomHyperGraphL2, BoundedStorage, CheckpointMetadata, DeterministicEngine,
    DeterministicSmtProver, EngineError, EngineState, MathematicalAdversaryEngine, NodeStatus,
    PlanGraph, RefutationVerdict, SmtConstraint, SmtRelationOp, CHECKPOINT_SIZE, MAX_VALUE_SIZE,
};

pub const VERDICT_FAIL_CLOSED: u8 = 0;
pub const VERDICT_PASS: u8 = 1;

pub const REASON_OK: u32 = 0;
pub const REASON_MISSING_EVIDENCE: u32 = 101;
pub const REASON_INVALID_NUMERIC: u32 = 102;
pub const REASON_SMT_INVARIANT_VIOLATED: u32 = 103;
pub const REASON_ARITHMETIC_OVERFLOW: u32 = 104;
pub const REASON_FUNNEL_DENIED: u32 = 105;

const HASH_LHS: u32 = fnv1a_hash_ascii_lower(b"lhs_scaled_nm");
const HASH_RHS: u32 = fnv1a_hash_ascii_lower(b"rhs_scaled_nm");
const HASH_DENOM: u32 = fnv1a_hash_ascii_lower(b"taper_height_nm");
const HASH_ACTUAL: u32 = fnv1a_hash_ascii_lower(b"actual_diameter_nm");
const HASH_REQUIRED: u32 = fnv1a_hash_ascii_lower(b"required_min_diameter_nm");

const RULE_SEMANTIC_MASK: u64 = SEMANTIC_INVARIANT_CONSERVATION | SEMANTIC_PRECISION_DIV;

/// 40-byte C-ABI verdict struct.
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
    pub verdict_code: u8,
    pub smt_sat: u8,
    pub fsm_state: u8,
    pub l1_promoted: u8,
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

fn run_l2_to_l1_and_funnel(
    engine: &mut DeterministicEngine,
    rule_key: &[u8],
    formula: &[u8],
    rule_mask: u64,
) -> (u8, bool) {
    let mut l2 = AxiomHyperGraphL2::new();
    let axiom_id = l2.upsert_axiom(rule_key, formula, rule_mask);
    let promoted = l2
        .promote_top_resonating_to_l1(rule_mask, 4, engine.storage_mut())
        .unwrap_or(0);

    let mut funnel = AcceptDenyFunnel::new();
    let entry = AxiomFastGateEntry::new(
        fnv1a_hash_ascii_lower(rule_key),
        rule_mask,
        rule_mask,
        axiom_id,
    );
    funnel.evaluate(rule_mask, entry);

    let gate_ok = promoted > 0 && funnel.accepted_count > 0;
    (promoted as u8, gate_ok)
}

fn seal_engine_checkpoint(
    engine: &mut DeterministicEngine,
    rule_key: &[u8],
    passed: bool,
    reason_code: u32,
    rule_version: u32,
) -> (u32, u8) {
    let verdict_bytes: &[u8] = match passed {
        true => b"PASS",
        false => b"FAIL_CLOSED",
    };
    let _ = engine.storage_mut().set(b"rule_key", rule_key);
    let _ = engine.storage_mut().set(b"verdict", verdict_bytes);
    let _ = engine
        .storage_mut()
        .set(b"reason_code", &reason_code.to_le_bytes());
    let _ = engine
        .storage_mut()
        .set(b"rule_version", &rule_version.to_le_bytes());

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

/// Checks length_mm / height_mm >= min_ratio_num / min_ratio_den in exact i128 nanometers.
#[no_mangle]
pub extern "C" fn garry_verify_taper_ratio(
    length_mm: f64,
    height_mm: f64,
    min_ratio_num: u32,
    min_ratio_den: u32,
    rule_version: u32,
) -> GarryGuardVerdict {
    let t0 = Instant::now();
    let rule_key = b"hull_bilge_taper";

    let mut engine = DeterministicEngine::new(1000);
    let _ = engine.register_action("VERIFY_RULE", store_verdict_handler);
    let _ = engine.trigger_planning();

    let (l1_promoted, gate_ok) = run_l2_to_l1_and_funnel(
        &mut engine,
        rule_key,
        b"L * den >= H * num",
        RULE_SEMANTIC_MASK,
    );

    let mut dag = build_verification_dag();

    match gate_ok {
        false => {
            let _ = dag.set_node_status(0, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            let (crc, fsm) = seal_engine_checkpoint(
                &mut engine,
                rule_key,
                false,
                REASON_FUNNEL_DENIED,
                rule_version,
            );
            return GarryGuardVerdict {
                margin_nm: 0,
                elapsed_ns: t0.elapsed().as_nanos() as u64,
                checkpoint_crc32: crc,
                checkpoint_bytes: CHECKPOINT_SIZE as u32,
                reason_code: REASON_FUNNEL_DENIED,
                rule_version,
                dag_nodes_verified: 0,
                verdict_code: VERDICT_FAIL_CLOSED,
                smt_sat: 0,
                fsm_state: fsm,
                l1_promoted,
            };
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
            );
            return GarryGuardVerdict {
                margin_nm: 0,
                elapsed_ns: t0.elapsed().as_nanos() as u64,
                checkpoint_crc32: crc,
                checkpoint_bytes: CHECKPOINT_SIZE as u32,
                reason_code: REASON_INVALID_NUMERIC,
                rule_version,
                dag_nodes_verified: 0,
                verdict_code: VERDICT_FAIL_CLOSED,
                smt_sat: 0,
                fsm_state: fsm,
                l1_promoted,
            };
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
            );
            return GarryGuardVerdict {
                margin_nm: 0,
                elapsed_ns: t0.elapsed().as_nanos() as u64,
                checkpoint_crc32: crc,
                checkpoint_bytes: CHECKPOINT_SIZE as u32,
                reason_code: REASON_ARITHMETIC_OVERFLOW,
                rule_version,
                dag_nodes_verified: 1,
                verdict_code: VERDICT_FAIL_CLOSED,
                smt_sat: 0,
                fsm_state: fsm,
                l1_promoted,
            };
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

    let smt_consistent = adversary_ok && prover.propagate_bounds();
    let margin_nm =
        clamp_i128_to_i64(lhs_scaled.saturating_sub(rhs_scaled) / (min_ratio_den as i128));

    let (reason_code, dag_verified, verdict_code, smt_sat) = match smt_consistent {
        true => {
            let _ = dag.set_node_status(1, NodeStatus::Succeeded);
            let _ = dag.resolve_readiness(engine.meter_mut());
            let _ = dag.set_node_status(2, NodeStatus::Succeeded);
            (REASON_OK, 3u32, VERDICT_PASS, 1u8)
        }
        false => {
            let _ = dag.set_node_status(1, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            (
                REASON_SMT_INVARIANT_VIOLATED,
                1u32,
                VERDICT_FAIL_CLOSED,
                0u8,
            )
        }
    };

    let (crc, fsm) = seal_engine_checkpoint(
        &mut engine,
        rule_key,
        smt_consistent,
        reason_code,
        rule_version,
    );

    GarryGuardVerdict {
        margin_nm,
        elapsed_ns: t0.elapsed().as_nanos() as u64,
        checkpoint_crc32: crc,
        checkpoint_bytes: CHECKPOINT_SIZE as u32,
        reason_code,
        rule_version,
        dag_nodes_verified: dag_verified,
        verdict_code,
        smt_sat,
        fsm_state: fsm,
        l1_promoted,
    }
}

/// Checks actual_mm >= required_min_mm; fails closed if evidence is missing or non-finite.
#[no_mangle]
pub extern "C" fn garry_verify_min_threshold(
    actual_mm: f64,
    required_min_mm: f64,
    has_evidence_doc: u8,
    rule_version: u32,
) -> GarryGuardVerdict {
    let t0 = Instant::now();
    let rule_key = b"shaft_strength";

    let mut engine = DeterministicEngine::new(1000);
    let _ = engine.register_action("VERIFY_RULE", store_verdict_handler);
    let _ = engine.trigger_planning();

    let (l1_promoted, gate_ok) = run_l2_to_l1_and_funnel(
        &mut engine,
        rule_key,
        b"D_actual >= D_calc_min",
        RULE_SEMANTIC_MASK,
    );

    let mut dag = build_verification_dag();

    match gate_ok {
        false => {
            let _ = dag.set_node_status(0, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            let (crc, fsm) = seal_engine_checkpoint(
                &mut engine,
                rule_key,
                false,
                REASON_FUNNEL_DENIED,
                rule_version,
            );
            return GarryGuardVerdict {
                margin_nm: 0,
                elapsed_ns: t0.elapsed().as_nanos() as u64,
                checkpoint_crc32: crc,
                checkpoint_bytes: CHECKPOINT_SIZE as u32,
                reason_code: REASON_FUNNEL_DENIED,
                rule_version,
                dag_nodes_verified: 0,
                verdict_code: VERDICT_FAIL_CLOSED,
                smt_sat: 0,
                fsm_state: fsm,
                l1_promoted,
            };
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
            );
            return GarryGuardVerdict {
                margin_nm: 0,
                elapsed_ns: t0.elapsed().as_nanos() as u64,
                checkpoint_crc32: crc,
                checkpoint_bytes: CHECKPOINT_SIZE as u32,
                reason_code: REASON_MISSING_EVIDENCE,
                rule_version,
                dag_nodes_verified: 0,
                verdict_code: VERDICT_FAIL_CLOSED,
                smt_sat: 0,
                fsm_state: fsm,
                l1_promoted,
            };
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
            );
            return GarryGuardVerdict {
                margin_nm: 0,
                elapsed_ns: t0.elapsed().as_nanos() as u64,
                checkpoint_crc32: crc,
                checkpoint_bytes: CHECKPOINT_SIZE as u32,
                reason_code: REASON_INVALID_NUMERIC,
                rule_version,
                dag_nodes_verified: 0,
                verdict_code: VERDICT_FAIL_CLOSED,
                smt_sat: 0,
                fsm_state: fsm,
                l1_promoted,
            };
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

    let smt_consistent = adversary_ok && prover.propagate_bounds();
    let margin_nm = clamp_i128_to_i64(actual_nm.saturating_sub(req_nm));

    let (reason_code, dag_verified, verdict_code, smt_sat) = match smt_consistent {
        true => {
            let _ = dag.set_node_status(1, NodeStatus::Succeeded);
            let _ = dag.resolve_readiness(engine.meter_mut());
            let _ = dag.set_node_status(2, NodeStatus::Succeeded);
            (REASON_OK, 3u32, VERDICT_PASS, 1u8)
        }
        false => {
            let _ = dag.set_node_status(1, NodeStatus::Failed);
            let _ = dag.resolve_readiness(engine.meter_mut());
            (
                REASON_SMT_INVARIANT_VIOLATED,
                1u32,
                VERDICT_FAIL_CLOSED,
                0u8,
            )
        }
    };

    let (crc, fsm) = seal_engine_checkpoint(
        &mut engine,
        rule_key,
        smt_consistent,
        reason_code,
        rule_version,
    );

    GarryGuardVerdict {
        margin_nm,
        elapsed_ns: t0.elapsed().as_nanos() as u64,
        checkpoint_crc32: crc,
        checkpoint_bytes: CHECKPOINT_SIZE as u32,
        reason_code,
        rule_version,
        dag_nodes_verified: dag_verified,
        verdict_code,
        smt_sat,
        fsm_state: fsm,
        l1_promoted,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_taper_ratio_catches_llm_rounding_drift() {
        let v = garry_verify_taper_ratio(299.4, 100.0, 3, 1, 20);
        assert_eq!(v.verdict_code, VERDICT_FAIL_CLOSED);
        assert_eq!(v.reason_code, REASON_SMT_INVARIANT_VIOLATED);
        assert_eq!(v.margin_nm, -600_000);
        assert_eq!(v.l1_promoted, 1);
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
        assert_eq!(v.l1_promoted, 1);
    }

    #[test]
    fn test_shaft_missing_calc_sheet_fails_closed() {
        let v = garry_verify_min_threshold(520.0, f64::NAN, 0, 1);
        assert_eq!(v.verdict_code, VERDICT_FAIL_CLOSED);
        assert_eq!(v.reason_code, REASON_MISSING_EVIDENCE);
        assert_eq!(v.dag_nodes_verified, 0);
        assert_eq!(v.fsm_state, EngineState::Failed.to_u8());
    }

    #[test]
    fn test_shaft_nan_extraction_fails_closed() {
        let v = garry_verify_min_threshold(f64::NAN, 480.0, 1, 1);
        assert_eq!(v.verdict_code, VERDICT_FAIL_CLOSED);
        assert_eq!(v.reason_code, REASON_INVALID_NUMERIC);
    }
}
