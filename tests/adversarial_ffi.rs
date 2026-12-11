use std::mem::{align_of, size_of};

use garry_drawing_guard::crc::calculate_crc32;
use garry_drawing_guard::ffi::{
    garry_verify_custom_system, garry_verify_custom_system_with_proof, garry_verify_min_threshold,
    garry_verify_min_threshold_with_proof, garry_verify_patch_deadlock,
    garry_verify_patch_deadlock_with_proof, garry_verify_swarm_system, garry_verify_taper_ratio,
    GarryConstraintSpec, GarryCustomSystemSpec, GarryGuardVerdict, GarryPatchDeadlockSpec,
    GarrySwarmAxiomSpec, GarrySwarmVerifySpec, MAX_CUSTOM_CONSTRAINTS, MAX_STATE_CONSTRAINTS,
    MAX_SWARM_AXIOMS, OP_EQ, OP_GE, OP_LE, REASON_ADVERSARY_ZERO_DIVISOR, REASON_INVALID_NUMERIC,
    REASON_MISSING_EVIDENCE, REASON_OK, REASON_PATCH_DEADLOCK_BYPASSED,
    REASON_PATCH_VACUOUS_DEADLOCK, REASON_SMT_INVARIANT_VIOLATED, VAR_NONE, VERDICT_FAIL_CLOSED,
    VERDICT_PASS,
};
use garry_drawing_guard::proof::{
    GarryProofArtifact, ARTIFACT_KIND_LEAN4, ARTIFACT_KIND_SMT2, ARTIFACT_STATUS_INVALID_KIND,
    ARTIFACT_STATUS_OK, ARTIFACT_STATUS_PRE_SMT_GATE,
};
use garry_drawing_guard::CHECKPOINT_SIZE;

fn zero_constraint() -> GarryConstraintSpec {
    GarryConstraintSpec {
        lhs_var: 0,
        rhs_var: VAR_NONE,
        rhs_offset: 0,
        op: OP_GE,
        reserved: [0; 7],
    }
}

fn empty_custom_spec() -> GarryCustomSystemSpec {
    GarryCustomSystemSpec {
        rule_version: 1,
        constraint_count: 0,
        denom_var: VAR_NONE,
        has_evidence_doc: 1,
        reserved: [0; 3],
        constraints: [zero_constraint(); MAX_CUSTOM_CONSTRAINTS],
    }
}

fn empty_patch_spec() -> GarryPatchDeadlockSpec {
    GarryPatchDeadlockSpec {
        rule_version: 1,
        base_count: 0,
        patch_count: 0,
        bad_state_count: 0,
        has_evidence_doc: 1,
        reserved: [0; 7],
        constraints: [zero_constraint(); MAX_CUSTOM_CONSTRAINTS],
    }
}

/// Self-contained deterministic xorshift64* for zero-dependency fuzzing.
fn next_u64(state: &mut u64) -> u64 {
    let mut x = *state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    *state = x;
    x.wrapping_mul(0x2545_F491_4F6C_DD1D)
}

#[test]
fn abi_struct_sizes_and_alignments_match_c_header() {
    assert_eq!(size_of::<GarryGuardVerdict>(), 56);
    assert_eq!(align_of::<GarryGuardVerdict>(), 8);

    assert_eq!(size_of::<GarryConstraintSpec>(), 24);
    assert_eq!(align_of::<GarryConstraintSpec>(), 8);

    assert_eq!(size_of::<GarryCustomSystemSpec>(), 784);
    assert_eq!(align_of::<GarryCustomSystemSpec>(), 8);

    assert_eq!(size_of::<GarryPatchDeadlockSpec>(), 792);
    assert_eq!(align_of::<GarryPatchDeadlockSpec>(), 8);

    assert_eq!(size_of::<GarrySwarmAxiomSpec>(), 72);
    assert_eq!(align_of::<GarrySwarmAxiomSpec>(), 8);

    assert_eq!(size_of::<GarrySwarmVerifySpec>(), 992);
    assert_eq!(align_of::<GarrySwarmVerifySpec>(), 8);

    assert_eq!(size_of::<GarryProofArtifact>(), 8264);
    assert_eq!(align_of::<GarryProofArtifact>(), 8);
}

#[test]
fn non_finite_and_zero_denominator_inputs_fail_closed() {
    let bad_floats = [f64::NAN, f64::INFINITY, f64::NEG_INFINITY, -1.0];

    for val in bad_floats {
        let v1 = garry_verify_min_threshold(val, 10.0, 1, 1);
        assert_eq!(v1.verdict_code, VERDICT_FAIL_CLOSED);
        assert_eq!(v1.checkpoint_bytes as usize, CHECKPOINT_SIZE);

        let v2 = garry_verify_taper_ratio(val, 100.0, 3, 1, 1);
        assert_eq!(v2.verdict_code, VERDICT_FAIL_CLOSED);
    }

    // Zero denominator in taper ratio must fail closed without panicking
    let v_div0 = garry_verify_taper_ratio(300.0, 0.0, 3, 1, 1);
    assert_eq!(v_div0.verdict_code, VERDICT_FAIL_CLOSED);
    assert_ne!(v_div0.reason_code, REASON_OK);

    // Zero ratio denominator
    let v_ratio0 = garry_verify_taper_ratio(300.0, 100.0, 3, 0, 1);
    assert_eq!(v_ratio0.verdict_code, VERDICT_FAIL_CLOSED);
    assert_eq!(v_ratio0.reason_code, REASON_INVALID_NUMERIC);
}

#[test]
fn invalid_counts_ops_and_artifact_kinds_never_panic() {
    // Out-of-range constraint_count
    let mut spec = empty_custom_spec();
    spec.constraint_count = u32::MAX;
    let v = garry_verify_custom_system(spec);
    assert_eq!(v.verdict_code, VERDICT_FAIL_CLOSED);

    // Unknown operator code (255)
    let mut bad_op = empty_custom_spec();
    bad_op.constraint_count = 1;
    bad_op.constraints[0].op = 255;
    let v_op = garry_verify_custom_system(bad_op);
    assert_eq!(v_op.verdict_code, VERDICT_FAIL_CLOSED);

    // Unknown artifact kind (99)
    let a = garry_verify_min_threshold_with_proof(15.0, 10.0, 1, 1, 99);
    assert_eq!(a.artifact_status, ARTIFACT_STATUS_INVALID_KIND);
    assert_eq!(a.artifact_len, 0);

    // Missing evidence must not emit vacuous 0=1 proof
    let gate = garry_verify_min_threshold_with_proof(15.0, 10.0, 0, 1, ARTIFACT_KIND_LEAN4);
    assert_eq!(gate.verdict.verdict_code, VERDICT_FAIL_CLOSED);
    assert_eq!(gate.verdict.reason_code, REASON_MISSING_EVIDENCE);
    assert_eq!(gate.artifact_status, ARTIFACT_STATUS_PRE_SMT_GATE);
    assert_eq!(gate.artifact_len, 0);
}

#[test]
fn custom_system_adversarial_zero_divisor_and_contradiction() {
    // Denominator can reach 0 -> ADVERSARY_ZERO_DIVISOR
    let mut zero_div = empty_custom_spec();
    zero_div.constraint_count = 2;
    zero_div.denom_var = 0;
    zero_div.constraints[0] = GarryConstraintSpec {
        lhs_var: 0,
        rhs_var: VAR_NONE,
        rhs_offset: 0,
        op: OP_GE,
        reserved: [0; 7],
    };
    zero_div.constraints[1] = GarryConstraintSpec {
        lhs_var: 0,
        rhs_var: VAR_NONE,
        rhs_offset: 10,
        op: OP_LE,
        reserved: [0; 7],
    };
    let v0 = garry_verify_custom_system(zero_div);
    assert_eq!(v0.verdict_code, VERDICT_FAIL_CLOSED);
    assert_eq!(v0.reason_code, REASON_ADVERSARY_ZERO_DIVISOR);

    // Negative cycle: v[0] <= v[1] - 1 and v[1] <= v[0] - 1
    let mut neg_cycle = empty_custom_spec();
    neg_cycle.constraint_count = 2;
    neg_cycle.constraints[0] = GarryConstraintSpec {
        lhs_var: 0,
        rhs_var: 1,
        rhs_offset: -1,
        op: OP_LE,
        reserved: [0; 7],
    };
    neg_cycle.constraints[1] = GarryConstraintSpec {
        lhs_var: 1,
        rhs_var: 0,
        rhs_offset: -1,
        op: OP_LE,
        reserved: [0; 7],
    };
    let vc = garry_verify_custom_system(neg_cycle);
    assert_eq!(vc.verdict_code, VERDICT_FAIL_CLOSED);
    assert_eq!(vc.reason_code, REASON_SMT_INVARIANT_VIOLATED);
}

#[test]
fn patch_deadlock_detects_leaky_and_vacuous_patches() {
    // Leaky patch: Base 0..=100, Patch v[0] <= 80, BadState v[0] <= 5 (still reachable!)
    let mut leaky = empty_patch_spec();
    leaky.base_count = 2;
    leaky.patch_count = 1;
    leaky.bad_state_count = 1;
    leaky.constraints[0] = GarryConstraintSpec {
        lhs_var: 0,
        rhs_var: VAR_NONE,
        rhs_offset: 0,
        op: OP_GE,
        reserved: [0; 7],
    };
    leaky.constraints[1] = GarryConstraintSpec {
        lhs_var: 0,
        rhs_var: VAR_NONE,
        rhs_offset: 100,
        op: OP_LE,
        reserved: [0; 7],
    };
    leaky.constraints[2] = GarryConstraintSpec {
        lhs_var: 0,
        rhs_var: VAR_NONE,
        rhs_offset: 80,
        op: OP_LE,
        reserved: [0; 7],
    };
    leaky.constraints[3] = GarryConstraintSpec {
        lhs_var: 0,
        rhs_var: VAR_NONE,
        rhs_offset: 5,
        op: OP_LE,
        reserved: [0; 7],
    };

    let v_leaky = garry_verify_patch_deadlock(leaky);
    assert_eq!(v_leaky.verdict_code, VERDICT_FAIL_CLOSED);
    assert_eq!(v_leaky.reason_code, REASON_PATCH_DEADLOCK_BYPASSED);

    // Vacuous deadlock patch: Base v[0] <= 50, Patch v[0] >= 60 (unsat!)
    let mut vacuous = empty_patch_spec();
    vacuous.base_count = 1;
    vacuous.patch_count = 1;
    vacuous.bad_state_count = 1;
    vacuous.constraints[0] = GarryConstraintSpec {
        lhs_var: 0,
        rhs_var: VAR_NONE,
        rhs_offset: 50,
        op: OP_LE,
        reserved: [0; 7],
    };
    vacuous.constraints[1] = GarryConstraintSpec {
        lhs_var: 0,
        rhs_var: VAR_NONE,
        rhs_offset: 60,
        op: OP_GE,
        reserved: [0; 7],
    };
    vacuous.constraints[2] = GarryConstraintSpec {
        lhs_var: 0,
        rhs_var: VAR_NONE,
        rhs_offset: 0,
        op: OP_EQ,
        reserved: [0; 7],
    };

    let v_vac = garry_verify_patch_deadlock(vacuous);
    assert_eq!(v_vac.verdict_code, VERDICT_FAIL_CLOSED);
    assert_eq!(v_vac.reason_code, REASON_PATCH_VACUOUS_DEADLOCK);
}

#[test]
fn proof_artifact_crc32_detects_single_bit_tamper() {
    let mut spec = empty_custom_spec();
    spec.constraint_count = 2;
    spec.constraints[0] = GarryConstraintSpec {
        lhs_var: 0,
        rhs_var: VAR_NONE,
        rhs_offset: 10,
        op: OP_GE,
        reserved: [0; 7],
    };
    spec.constraints[1] = GarryConstraintSpec {
        lhs_var: 0,
        rhs_var: VAR_NONE,
        rhs_offset: 25,
        op: OP_LE,
        reserved: [0; 7],
    };

    let mut art = garry_verify_custom_system_with_proof(spec, ARTIFACT_KIND_SMT2);
    assert_eq!(art.verdict.verdict_code, VERDICT_PASS);
    assert_eq!(art.artifact_status, ARTIFACT_STATUS_OK);
    let len = art.artifact_len as usize;
    assert!(len > 0);
    assert_eq!(calculate_crc32(&art.bytes[..len]), art.artifact_crc32);

    // Flip 1 bit in emitted proof bytes -> CRC-32 must mismatch
    art.bytes[len / 2] ^= 0x01;
    assert_ne!(calculate_crc32(&art.bytes[..len]), art.artifact_crc32);
}

#[test]
fn deterministic_ffi_fuzz_never_panics_and_is_reproducible() {
    let mut seed = 0x517C_C1B7_2722_0A95u64;

    for i in 0..500u32 {
        let mut spec = empty_custom_spec();
        spec.rule_version = i;
        spec.constraint_count = (next_u64(&mut seed) % 40) as u32; // intentionally exceeds 32 occasionally
        spec.denom_var = match next_u64(&mut seed) % 3 {
            0 => VAR_NONE,
            1 => (next_u64(&mut seed) % 16) as u32,
            _ => 999,
        };
        spec.has_evidence_doc = (next_u64(&mut seed) & 1) as u8;

        for slot in &mut spec.constraints {
            slot.lhs_var = (next_u64(&mut seed) % 20) as u32;
            slot.rhs_var = match next_u64(&mut seed) & 1 {
                0 => VAR_NONE,
                _ => (next_u64(&mut seed) % 20) as u32,
            };
            slot.rhs_offset = match next_u64(&mut seed) % 5 {
                0 => i64::MAX,
                1 => i64::MIN,
                2 => 0,
                _ => (next_u64(&mut seed) as i64) % 1_000_000,
            };
            slot.op = (next_u64(&mut seed) % 8) as u8; // includes invalid ops 6, 7
        }

        // Run twice to verify deterministic verdict & checkpoint CRC-32
        let v1 = garry_verify_custom_system(spec);
        let v2 = garry_verify_custom_system(spec);
        assert_eq!(v1.verdict_code, v2.verdict_code);
        assert_eq!(v1.reason_code, v2.reason_code);
        assert_eq!(v1.checkpoint_crc32, v2.checkpoint_crc32);
        assert_eq!(v1.checkpoint_bytes as usize, CHECKPOINT_SIZE);

        // Also exercise patch_deadlock + swarm entrypoints with extreme counts
        let mut p = empty_patch_spec();
        p.base_count = (next_u64(&mut seed) % 15) as u32;
        p.patch_count = (next_u64(&mut seed) % 15) as u32;
        p.bad_state_count = (next_u64(&mut seed) % 15) as u32;
        p.constraints = spec.constraints;
        let pv = garry_verify_patch_deadlock_with_proof(p, ARTIFACT_KIND_SMT2);
        assert_eq!(pv.verdict.checkpoint_bytes as usize, CHECKPOINT_SIZE);

        let swarm = GarrySwarmVerifySpec {
            problem_mask: next_u64(&mut seed),
            rule_version: i,
            axiom_count: (next_u64(&mut seed) % 12) as u32,
            state_count: (next_u64(&mut seed) % 20) as u32,
            denom_var: spec.denom_var,
            has_evidence_doc: spec.has_evidence_doc,
            reserved: [0; 7],
            axioms: [GarrySwarmAxiomSpec {
                semantic_mask: next_u64(&mut seed),
                constraint: spec.constraints[0],
                key: [b'a'; 32],
                key_len: (next_u64(&mut seed) % 40) as u8,
                reserved: [0; 7],
            }; MAX_SWARM_AXIOMS],
            state_constraints: [spec.constraints[1]; MAX_STATE_CONSTRAINTS],
        };
        let sv = garry_verify_swarm_system(swarm);
        assert_eq!(sv.checkpoint_bytes as usize, CHECKPOINT_SIZE);
    }
}
