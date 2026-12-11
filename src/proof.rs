//! Stack-bounded SMT-LIB2 and Lean 4 proof emitter.

use core::cmp::Ordering;
use core::fmt::Write;

use crate::crc::calculate_crc32;
use crate::ephemeral::fnv1a_hash_ascii_lower;
use crate::ffi::{GarryGuardVerdict, VERDICT_PASS};
use crate::{DeterministicSmtProver, SmtConstraint, SmtRelationOp, MAX_SMT_VARS};

pub const ARTIFACT_KIND_SMT2: u8 = 1;
pub const ARTIFACT_KIND_LEAN4: u8 = 2;

pub const ARTIFACT_STATUS_OK: u8 = 0;
pub const ARTIFACT_STATUS_PRE_SMT_GATE: u8 = 1;
pub const ARTIFACT_STATUS_TRUNCATED: u8 = 2;
pub const ARTIFACT_STATUS_INVALID_KIND: u8 = 3;
pub const ARTIFACT_STATUS_INCONCLUSIVE: u8 = 4;

pub const EXPECTED_SMT_UNSAT: u8 = 0;
pub const EXPECTED_SMT_SAT: u8 = 1;
pub const EXPECTED_SMT_SAT_AND_DENOM_UNSAT: u8 = 2;
pub const EXPECTED_SMT_NONE: u8 = 3;

pub const PROOF_ARTIFACT_CAP: usize = 8192;
pub const CUSTOM_VAR_TAG_BASE: u32 = 0xC000_0000;

const SMT_DOMAIN_UPPER_BOUND: i128 = i128::MAX / 2;

const HASH_LHS: u32 = fnv1a_hash_ascii_lower(b"lhs_scaled_nm");
const HASH_RHS: u32 = fnv1a_hash_ascii_lower(b"rhs_scaled_nm");
const HASH_DENOM: u32 = fnv1a_hash_ascii_lower(b"taper_height_nm");
const HASH_ACTUAL: u32 = fnv1a_hash_ascii_lower(b"actual_diameter_nm");
const HASH_REQUIRED: u32 = fnv1a_hash_ascii_lower(b"required_min_diameter_nm");

pub const fn custom_var_hash(idx: u32) -> u32 {
    CUSTOM_VAR_TAG_BASE | (idx & 0x0F)
}

/// 8264-byte C-ABI proof artifact.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GarryProofArtifact {
    pub verdict: GarryGuardVerdict,
    pub artifact_len: u32,
    pub artifact_crc32: u32,
    pub artifact_kind: u8,
    pub artifact_status: u8,
    pub expected_smt_sat: u8,
    pub reserved: [u8; 5],
    pub bytes: [u8; PROOF_ARTIFACT_CAP],
}

#[derive(Debug, Clone, Copy)]
pub struct TaperScaleTrace {
    pub length_nm: i128,
    pub min_ratio_num: u32,
    pub min_ratio_den: u32,
}

#[derive(Debug, Clone, Copy)]
pub enum ProofOutcome {
    PreSmtGate,
    Inconclusive,
    Pass {
        witness: [i128; MAX_SMT_VARS],
    },
    Unsat,
    ZeroDivisorCounterexample {
        denom_hash: u32,
        witness: [i128; MAX_SMT_VARS],
    },
    PatchSealed {
        live_constraint_count: usize,
        liveness_witness: [i128; MAX_SMT_VARS],
    },
    PatchBypassed {
        witness: [i128; MAX_SMT_VARS],
    },
    PatchVacuousUnsat,
}

#[derive(Debug, Clone, Copy)]
pub struct ProofTrace {
    pub rule_name: &'static str,
    pub prover: DeterministicSmtProver,
    pub adversary_denom_hash: Option<u32>,
    pub taper_scale: Option<TaperScaleTrace>,
    pub outcome: ProofOutcome,
}

struct FixedStackWriter<'a> {
    buf: &'a mut [u8],
    len: usize,
    truncated: bool,
}

impl<'a> FixedStackWriter<'a> {
    fn new(buf: &'a mut [u8]) -> Self {
        Self {
            buf,
            len: 0,
            truncated: false,
        }
    }

    fn push_bytes(&mut self, data: &[u8]) -> core::fmt::Result {
        match self.truncated {
            true => Err(core::fmt::Error),
            false => {
                let avail = self.buf.len().saturating_sub(self.len);
                match data.len() <= avail {
                    true => {
                        let end = self.len + data.len();
                        self.buf[self.len..end].copy_from_slice(data);
                        self.len = end;
                        Ok(())
                    }
                    false => {
                        self.truncated = true;
                        Err(core::fmt::Error)
                    }
                }
            }
        }
    }
}

impl<'a> core::fmt::Write for FixedStackWriter<'a> {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        self.push_bytes(s.as_bytes())
    }
}

fn write_var_name(w: &mut FixedStackWriter<'_>, hash: u32) {
    match hash {
        HASH_DENOM => {
            let _ = write!(w, "taper_height_nm");
        }
        HASH_LHS => {
            let _ = write!(w, "lhs_scaled_nm");
        }
        HASH_RHS => {
            let _ = write!(w, "rhs_scaled_nm");
        }
        HASH_ACTUAL => {
            let _ = write!(w, "actual_diameter_nm");
        }
        HASH_REQUIRED => {
            let _ = write!(w, "required_min_diameter_nm");
        }
        other => match (other & 0xFFFF_FFF0) == CUSTOM_VAR_TAG_BASE {
            true => {
                let _ = write!(w, "v{}", other & 0x0F);
            }
            false => {
                let _ = write!(w, "var_{:08x}", other);
            }
        },
    }
}

fn write_smt_i128(w: &mut FixedStackWriter<'_>, val: i128) {
    match val < 0 {
        true => {
            let _ = write!(w, "(- {})", val.unsigned_abs());
        }
        false => {
            let _ = write!(w, "{}", val);
        }
    }
}

fn write_lean_i128(w: &mut FixedStackWriter<'_>, val: i128) {
    match val < 0 {
        true => {
            let _ = write!(w, "(-{})", val.unsigned_abs());
        }
        false => {
            let _ = write!(w, "{}", val);
        }
    }
}

fn write_smt_rhs(w: &mut FixedStackWriter<'_>, c: &SmtConstraint) {
    match c.rhs_var_hash {
        None => write_smt_i128(w, c.rhs_constant),
        Some(rhs_h) => match c.rhs_constant.cmp(&0) {
            Ordering::Equal => write_var_name(w, rhs_h),
            Ordering::Greater => {
                let _ = write!(w, "(+ ");
                write_var_name(w, rhs_h);
                let _ = write!(w, " {})", c.rhs_constant);
            }
            Ordering::Less => {
                let _ = write!(w, "(- ");
                write_var_name(w, rhs_h);
                let _ = write!(w, " {})", c.rhs_constant.unsigned_abs());
            }
        },
    }
}

fn write_lean_rhs(w: &mut FixedStackWriter<'_>, c: &SmtConstraint) {
    match c.rhs_var_hash {
        None => write_lean_i128(w, c.rhs_constant),
        Some(rhs_h) => match c.rhs_constant.cmp(&0) {
            Ordering::Equal => write_var_name(w, rhs_h),
            Ordering::Greater => {
                let _ = write!(w, "(");
                write_var_name(w, rhs_h);
                let _ = write!(w, " + {})", c.rhs_constant);
            }
            Ordering::Less => {
                let _ = write!(w, "(");
                write_var_name(w, rhs_h);
                let _ = write!(w, " - {})", c.rhs_constant.unsigned_abs());
            }
        },
    }
}

fn write_smt_constraint(w: &mut FixedStackWriter<'_>, c: &SmtConstraint) {
    match c.op {
        SmtRelationOp::NotEqual => {
            let _ = write!(w, "(assert (not (= ");
            write_var_name(w, c.lhs_var_hash);
            let _ = write!(w, " ");
            write_smt_rhs(w, c);
            let _ = writeln!(w, ")))");
        }
        op => {
            let sym = match op {
                SmtRelationOp::GreaterThan => ">",
                SmtRelationOp::GreaterOrEqual => ">=",
                SmtRelationOp::LessThan => "<",
                SmtRelationOp::LessOrEqual => "<=",
                SmtRelationOp::Equal => "=",
                SmtRelationOp::NotEqual => "=",
            };
            let _ = write!(w, "(assert ({} ", sym);
            write_var_name(w, c.lhs_var_hash);
            let _ = write!(w, " ");
            write_smt_rhs(w, c);
            let _ = writeln!(w, "))");
        }
    }
}

fn write_lean_constraint(w: &mut FixedStackWriter<'_>, c: &SmtConstraint) {
    let sym = match c.op {
        SmtRelationOp::GreaterThan => ">",
        SmtRelationOp::GreaterOrEqual => "≥",
        SmtRelationOp::LessThan => "<",
        SmtRelationOp::LessOrEqual => "≤",
        SmtRelationOp::Equal => "=",
        SmtRelationOp::NotEqual => "≠",
    };
    let _ = write!(w, "(");
    write_var_name(w, c.lhs_var_hash);
    let _ = write!(w, " {} ", sym);
    write_lean_rhs(w, c);
    let _ = write!(w, ")");
}

fn emit_smt_declarations_and_constraints(
    w: &mut FixedStackWriter<'_>,
    trace: &ProofTrace,
    constraint_limit: usize,
) {
    let mut d_idx = 0usize;
    while d_idx < trace.prover.domain_count {
        match trace.prover.domains[d_idx] {
            Some(dom) => {
                let _ = write!(w, "(declare-const ");
                write_var_name(w, dom.var_hash);
                let _ = writeln!(w, " Int)");

                let _ = write!(w, "(assert (<= 0 ");
                write_var_name(w, dom.var_hash);
                let _ = writeln!(w, "))");

                let _ = write!(w, "(assert (<= ");
                write_var_name(w, dom.var_hash);
                let _ = writeln!(w, " {}))", SMT_DOMAIN_UPPER_BOUND);
            }
            None => {}
        }
        d_idx += 1;
    }

    match trace.taper_scale {
        Some(scale) => {
            let _ = writeln!(w, "(declare-const length_nm Int)");
            let _ = write!(w, "(assert (= length_nm ");
            write_smt_i128(w, scale.length_nm);
            let _ = writeln!(w, "))");
            let _ = writeln!(
                w,
                "(assert (= lhs_scaled_nm (* length_nm {})))",
                scale.min_ratio_den
            );
            let _ = writeln!(
                w,
                "(assert (= rhs_scaled_nm (* taper_height_nm {})))",
                scale.min_ratio_num
            );
        }
        None => {}
    }

    let limit = constraint_limit.min(trace.prover.constraint_count);
    let mut c_idx = 0usize;
    while c_idx < limit {
        match &trace.prover.constraints[c_idx] {
            Some(c) => write_smt_constraint(w, c),
            None => {}
        }
        c_idx += 1;
    }
}

fn emit_smt2_body(w: &mut FixedStackWriter<'_>, trace: &ProofTrace, verdict: &GarryGuardVerdict) {
    let verdict_str = match verdict.verdict_code == VERDICT_PASS {
        true => "PASS",
        false => "FAIL_CLOSED",
    };
    let expected_str = match (trace.outcome, trace.adversary_denom_hash) {
        (ProofOutcome::Pass { .. }, Some(_)) => "sat+unsat",
        (ProofOutcome::Pass { .. }, None) => "sat",
        (ProofOutcome::Unsat, _) => "unsat",
        (ProofOutcome::ZeroDivisorCounterexample { .. }, _) => "sat",
        (ProofOutcome::PatchSealed { .. }, _) => "sat+unsat",
        (ProofOutcome::PatchBypassed { .. }, _) => "sat",
        (ProofOutcome::PatchVacuousUnsat, _) => "unsat",
        _ => "none",
    };

    let _ = writeln!(
        w,
        "; {} v{} | {} (reason={}, expected={}, ax={}:0x{:08X}, crc32=0x{:08X})",
        trace.rule_name,
        verdict.rule_version,
        verdict_str,
        verdict.reason_code,
        expected_str,
        verdict.axiom_id,
        verdict.axiom_signature_crc32,
        verdict.checkpoint_crc32
    );
    let _ = writeln!(w, "(set-logic QF_LIA)");

    match trace.outcome {
        ProofOutcome::Pass { .. } => {
            emit_smt_declarations_and_constraints(w, trace, trace.prover.constraint_count);
            let _ = writeln!(w, "(check-sat)");
            match trace.adversary_denom_hash {
                Some(denom_h) => {
                    let _ = writeln!(w, "(push 1)");
                    let _ = write!(w, "(assert (= ");
                    write_var_name(w, denom_h);
                    let _ = writeln!(w, " 0))");
                    let _ = writeln!(w, "(check-sat)");
                    let _ = writeln!(w, "(pop 1)");
                }
                None => {}
            }
        }
        ProofOutcome::Unsat | ProofOutcome::PatchVacuousUnsat => {
            emit_smt_declarations_and_constraints(w, trace, trace.prover.constraint_count);
            let _ = writeln!(w, "(check-sat)");
        }
        ProofOutcome::ZeroDivisorCounterexample { denom_hash, .. } => {
            emit_smt_declarations_and_constraints(w, trace, trace.prover.constraint_count);
            let _ = write!(w, "(assert (= ");
            write_var_name(w, denom_hash);
            let _ = writeln!(w, " 0))");
            let _ = writeln!(w, "(check-sat)");
        }
        ProofOutcome::PatchSealed {
            live_constraint_count,
            ..
        } => {
            emit_smt_declarations_and_constraints(w, trace, live_constraint_count);
            let _ = writeln!(w, "(check-sat)");
            let _ = writeln!(w, "(push 1)");
            let mut c_idx = live_constraint_count;
            while c_idx < trace.prover.constraint_count {
                match &trace.prover.constraints[c_idx] {
                    Some(c) => write_smt_constraint(w, c),
                    None => {}
                }
                c_idx += 1;
            }
            let _ = writeln!(w, "(check-sat)");
            let _ = writeln!(w, "(pop 1)");
        }
        ProofOutcome::PatchBypassed { .. } => {
            emit_smt_declarations_and_constraints(w, trace, trace.prover.constraint_count);
            let _ = writeln!(w, "(check-sat)");
        }
        ProofOutcome::PreSmtGate | ProofOutcome::Inconclusive => {}
    }
}

fn write_lean_var_list(w: &mut FixedStackWriter<'_>, trace: &ProofTrace) {
    let mut d_idx = 0usize;
    let mut var_sep = false;
    while d_idx < trace.prover.domain_count {
        match trace.prover.domains[d_idx] {
            Some(dom) => {
                match var_sep {
                    true => {
                        let _ = write!(w, " ");
                    }
                    false => var_sep = true,
                }
                write_var_name(w, dom.var_hash);
            }
            None => {}
        }
        d_idx += 1;
    }

    match trace.taper_scale {
        Some(_) => {
            match var_sep {
                true => {
                    let _ = write!(w, " ");
                }
                false => {}
            }
            let _ = write!(w, "length_nm");
        }
        None => {}
    }
}

fn emit_lean4_exists_theorem(
    w: &mut FixedStackWriter<'_>,
    trace: &ProofTrace,
    theorem_suffix: &str,
    witness: &[i128; MAX_SMT_VARS],
    extra_denom_eq_zero: Option<u32>,
    constraint_limit: usize,
) {
    let _ = writeln!(w, "theorem garry_{}_{} :", trace.rule_name, theorem_suffix);
    let _ = write!(w, "    ∃ (");
    write_lean_var_list(w, trace);
    let _ = writeln!(w, " : Int),");

    let mut conjunct_count = 0usize;
    let emit_sep = |writer: &mut FixedStackWriter<'_>, count: &mut usize| {
        match *count > 0 {
            true => {
                let _ = writeln!(writer, " ∧");
            }
            false => {}
        }
        let _ = write!(writer, "      ");
        *count += 1;
    };

    let mut i = 0usize;
    while i < trace.prover.domain_count {
        match trace.prover.domains[i] {
            Some(dom) => {
                emit_sep(w, &mut conjunct_count);
                let _ = write!(w, "(0 ≤ ");
                write_var_name(w, dom.var_hash);
                let _ = write!(w, ")");

                emit_sep(w, &mut conjunct_count);
                let _ = write!(w, "(");
                write_var_name(w, dom.var_hash);
                let _ = write!(w, " ≤ {})", SMT_DOMAIN_UPPER_BOUND);
            }
            None => {}
        }
        i += 1;
    }

    match trace.taper_scale {
        Some(scale) => {
            emit_sep(w, &mut conjunct_count);
            let _ = write!(w, "(length_nm = ");
            write_lean_i128(w, scale.length_nm);
            let _ = write!(w, ")");

            emit_sep(w, &mut conjunct_count);
            let _ = write!(w, "(lhs_scaled_nm = length_nm * {})", scale.min_ratio_den);

            emit_sep(w, &mut conjunct_count);
            let _ = write!(
                w,
                "(rhs_scaled_nm = taper_height_nm * {})",
                scale.min_ratio_num
            );
        }
        None => {}
    }

    let limit = constraint_limit.min(trace.prover.constraint_count);
    let mut c_idx = 0usize;
    while c_idx < limit {
        match &trace.prover.constraints[c_idx] {
            Some(c) => {
                emit_sep(w, &mut conjunct_count);
                write_lean_constraint(w, c);
            }
            None => {}
        }
        c_idx += 1;
    }

    match extra_denom_eq_zero {
        Some(denom_h) => {
            emit_sep(w, &mut conjunct_count);
            let _ = write!(w, "(");
            write_var_name(w, denom_h);
            let _ = write!(w, " = 0)");
        }
        None => {}
    }

    let _ = writeln!(w, " := by");
    let _ = write!(w, "  exact ⟨");

    let mut w_idx = 0usize;
    let mut first_arg = true;
    while w_idx < trace.prover.domain_count {
        match first_arg {
            true => first_arg = false,
            false => {
                let _ = write!(w, ", ");
            }
        }
        write_lean_i128(w, witness[w_idx]);
        w_idx += 1;
    }

    match trace.taper_scale {
        Some(scale) => {
            match first_arg {
                true => first_arg = false,
                false => {
                    let _ = write!(w, ", ");
                }
            }
            write_lean_i128(w, scale.length_nm);
        }
        None => {}
    }

    let mut p_idx = 0usize;
    while p_idx < conjunct_count {
        match first_arg {
            true => first_arg = false,
            false => {
                let _ = write!(w, ", ");
            }
        }
        let _ = write!(w, "by omega");
        p_idx += 1;
    }

    let _ = writeln!(w, "⟩");
    let _ = writeln!(
        w,
        "#print axioms garry_{}_{}",
        trace.rule_name, theorem_suffix
    );
}

fn emit_lean4_forall_theorem(
    w: &mut FixedStackWriter<'_>,
    trace: &ProofTrace,
    theorem_suffix: &str,
    conclusion_denom_nonzero: Option<u32>,
) {
    let _ = writeln!(w, "theorem garry_{}_{} :", trace.rule_name, theorem_suffix);
    let _ = write!(w, "    ∀ (");
    write_lean_var_list(w, trace);
    let _ = writeln!(w, " : Int),");

    let mut i = 0usize;
    while i < trace.prover.domain_count {
        match trace.prover.domains[i] {
            Some(dom) => {
                let _ = write!(w, "      (0 ≤ ");
                write_var_name(w, dom.var_hash);
                let _ = writeln!(w, ") →");

                let _ = write!(w, "      (");
                write_var_name(w, dom.var_hash);
                let _ = writeln!(w, " ≤ {}) →", SMT_DOMAIN_UPPER_BOUND);
            }
            None => {}
        }
        i += 1;
    }

    match trace.taper_scale {
        Some(scale) => {
            let _ = write!(w, "      (length_nm = ");
            write_lean_i128(w, scale.length_nm);
            let _ = writeln!(w, ") →");
            let _ = writeln!(
                w,
                "      (lhs_scaled_nm = length_nm * {}) →",
                scale.min_ratio_den
            );
            let _ = writeln!(
                w,
                "      (rhs_scaled_nm = taper_height_nm * {}) →",
                scale.min_ratio_num
            );
        }
        None => {}
    }

    let mut c_idx = 0usize;
    while c_idx < trace.prover.constraint_count {
        match &trace.prover.constraints[c_idx] {
            Some(c) => {
                let _ = write!(w, "      ");
                write_lean_constraint(w, c);
                let _ = writeln!(w, " →");
            }
            None => {}
        }
        c_idx += 1;
    }

    match conclusion_denom_nonzero {
        Some(denom_h) => {
            let _ = write!(w, "      (");
            write_var_name(w, denom_h);
            let _ = writeln!(w, " ≠ 0) := by");
        }
        None => {
            let _ = writeln!(w, "      False := by");
        }
    }

    let _ = writeln!(w, "  intros");
    let _ = writeln!(w, "  omega");
    let _ = writeln!(
        w,
        "#print axioms garry_{}_{}",
        trace.rule_name, theorem_suffix
    );
}

fn emit_lean4_body(w: &mut FixedStackWriter<'_>, trace: &ProofTrace, verdict: &GarryGuardVerdict) {
    let verdict_str = match verdict.verdict_code == VERDICT_PASS {
        true => "PASS",
        false => "FAIL_CLOSED",
    };

    let _ = writeln!(
        w,
        "-- {} v{} | {} (reason={}, ax={}:0x{:08X}, crc32=0x{:08X})",
        trace.rule_name,
        verdict.rule_version,
        verdict_str,
        verdict.reason_code,
        verdict.axiom_id,
        verdict.axiom_signature_crc32,
        verdict.checkpoint_crc32
    );
    let _ = writeln!(w);

    match trace.outcome {
        ProofOutcome::Pass { witness } => {
            emit_lean4_exists_theorem(
                w,
                trace,
                "pass_sat",
                &witness,
                None,
                trace.prover.constraint_count,
            );
            match trace.adversary_denom_hash {
                Some(denom_h) => {
                    let _ = writeln!(w);
                    emit_lean4_forall_theorem(w, trace, "denom_safe", Some(denom_h));
                }
                None => {}
            }
        }
        ProofOutcome::Unsat => {
            emit_lean4_forall_theorem(w, trace, "unsat_sound", None);
        }
        ProofOutcome::ZeroDivisorCounterexample {
            denom_hash,
            witness,
        } => {
            emit_lean4_exists_theorem(
                w,
                trace,
                "zero_div_ce",
                &witness,
                Some(denom_hash),
                trace.prover.constraint_count,
            );
        }
        ProofOutcome::PatchSealed {
            live_constraint_count,
            liveness_witness,
        } => {
            emit_lean4_exists_theorem(
                w,
                trace,
                "liveness_sat",
                &liveness_witness,
                None,
                live_constraint_count,
            );
            let _ = writeln!(w);
            emit_lean4_forall_theorem(w, trace, "sealed_unsat", None);
        }
        ProofOutcome::PatchBypassed { witness } => {
            emit_lean4_exists_theorem(
                w,
                trace,
                "bypass_ce",
                &witness,
                None,
                trace.prover.constraint_count,
            );
        }
        ProofOutcome::PatchVacuousUnsat => {
            emit_lean4_forall_theorem(w, trace, "vacuous_unsat", None);
        }
        ProofOutcome::PreSmtGate | ProofOutcome::Inconclusive => {}
    }
}

pub fn emit_proof_artifact(
    trace: &ProofTrace,
    verdict: GarryGuardVerdict,
    artifact_kind: u8,
) -> GarryProofArtifact {
    let empty_bytes = [0u8; PROOF_ARTIFACT_CAP];

    match trace.outcome {
        ProofOutcome::PreSmtGate => {
            return GarryProofArtifact {
                verdict,
                artifact_len: 0,
                artifact_crc32: 0,
                artifact_kind,
                artifact_status: ARTIFACT_STATUS_PRE_SMT_GATE,
                expected_smt_sat: EXPECTED_SMT_NONE,
                reserved: [0u8; 5],
                bytes: empty_bytes,
            };
        }
        ProofOutcome::Inconclusive => {
            return GarryProofArtifact {
                verdict,
                artifact_len: 0,
                artifact_crc32: 0,
                artifact_kind,
                artifact_status: ARTIFACT_STATUS_INCONCLUSIVE,
                expected_smt_sat: EXPECTED_SMT_NONE,
                reserved: [0u8; 5],
                bytes: empty_bytes,
            };
        }
        _ => {}
    }

    let expected_smt_sat = match (trace.outcome, trace.adversary_denom_hash) {
        (ProofOutcome::Pass { .. }, Some(_)) => EXPECTED_SMT_SAT_AND_DENOM_UNSAT,
        (ProofOutcome::Pass { .. }, None) => EXPECTED_SMT_SAT,
        (ProofOutcome::Unsat, _) => EXPECTED_SMT_UNSAT,
        (ProofOutcome::ZeroDivisorCounterexample { .. }, _) => EXPECTED_SMT_SAT,
        (ProofOutcome::PatchSealed { .. }, _) => EXPECTED_SMT_SAT_AND_DENOM_UNSAT,
        (ProofOutcome::PatchBypassed { .. }, _) => EXPECTED_SMT_SAT,
        (ProofOutcome::PatchVacuousUnsat, _) => EXPECTED_SMT_UNSAT,
        _ => EXPECTED_SMT_NONE,
    };

    let mut bytes = [0u8; PROOF_ARTIFACT_CAP];
    let (written, status) = {
        let mut writer = FixedStackWriter::new(&mut bytes);
        match artifact_kind {
            ARTIFACT_KIND_SMT2 => {
                emit_smt2_body(&mut writer, trace, &verdict);
                let st = match writer.truncated || writer.len == 0 {
                    true => ARTIFACT_STATUS_TRUNCATED,
                    false => ARTIFACT_STATUS_OK,
                };
                (writer.len, st)
            }
            ARTIFACT_KIND_LEAN4 => {
                emit_lean4_body(&mut writer, trace, &verdict);
                let st = match writer.truncated || writer.len == 0 {
                    true => ARTIFACT_STATUS_TRUNCATED,
                    false => ARTIFACT_STATUS_OK,
                };
                (writer.len, st)
            }
            _ => (0usize, ARTIFACT_STATUS_INVALID_KIND),
        }
    };

    match status == ARTIFACT_STATUS_OK {
        true => {
            let artifact_crc32 = calculate_crc32(&bytes[..written]);
            GarryProofArtifact {
                verdict,
                artifact_len: written as u32,
                artifact_crc32,
                artifact_kind,
                artifact_status: ARTIFACT_STATUS_OK,
                expected_smt_sat,
                reserved: [0u8; 5],
                bytes,
            }
        }
        false => GarryProofArtifact {
            verdict,
            artifact_len: 0,
            artifact_crc32: 0,
            artifact_kind,
            artifact_status: status,
            expected_smt_sat: EXPECTED_SMT_NONE,
            reserved: [0u8; 5],
            bytes,
        },
    }
}
