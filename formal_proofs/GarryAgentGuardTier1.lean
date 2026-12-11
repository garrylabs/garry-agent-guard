-- Tier I kernel invariants and Tier II host boundary (Lean 4 core, zero external deps).

namespace GarryAgentGuardTier1

def I128_HALF_MAX : Int := 85070591730234615865843651857942052863

-- Section 1: Tier I Closed Invariants

structure IntervalDomain where
  minVal : Int
  maxVal : Int
  excludesZero : Bool

def IntervalDomain.isContradictory (d : IntervalDomain) : Prop :=
  d.minVal > d.maxVal ∨ (d.minVal = 0 ∧ d.maxVal = 0 ∧ d.excludesZero = true)

def IntervalDomain.canBeZero (d : IntervalDomain) : Prop :=
  d.minVal ≤ 0 ∧ d.maxVal ≥ 0 ∧ d.excludesZero = false

def IntervalDomain.contains (d : IntervalDomain) (v : Int) : Prop :=
  0 ≤ v ∧ v ≤ I128_HALF_MAX ∧ d.minVal ≤ v ∧ v ≤ d.maxVal ∧
    (d.excludesZero = true → v ≠ 0)

theorem interval_contradictory_empty (d : IntervalDomain) (v : Int)
    (h_contra : d.isContradictory) (h_in : d.contains v) : False := by
  have hmin := h_in.2.2.1
  have hmax := h_in.2.2.2.1
  have hnz := h_in.2.2.2.2
  cases h_contra with
  | inl hinv => omega
  | inr hzero =>
    have hne : v ≠ 0 := hnz hzero.2.2
    have h0 := hzero.1
    have h1 := hzero.2.1
    omega

theorem interval_cannot_be_zero_sound (d : IntervalDomain) (v : Int)
    (h_no_zero : ¬ d.canBeZero) (h_in : d.contains v) : v ≠ 0 := by
  intro hv0
  have hmin := h_in.2.2.1
  have hmax := h_in.2.2.2.1
  have hnz := h_in.2.2.2.2
  cases hex : d.excludesZero with
  | true => exact hnz hex hv0
  | false => exact h_no_zero ⟨by omega, by omega, hex⟩

theorem taper_cross_mul_exact_equivalence (length_nm height_nm num den : Int) :
    length_nm * den ≥ height_nm * num ↔ length_nm * den - height_nm * num ≥ 0 := by
  constructor <;> intro h <;> omega

theorem taper_cross_mul_monotone (l1 l2 den : Int)
    (hl : l1 ≤ l2) (hden : 0 ≤ den) : l1 * den ≤ l2 * den := by
  have hdiff : 0 ≤ l2 - l1 := by omega
  have hprod : 0 ≤ (l2 - l1) * den := Int.mul_nonneg hdiff hden
  rw [Int.sub_mul] at hprod
  omega

theorem taper_exact_boundary_zero_margin (length_nm height_nm num den : Int)
    (heq : length_nm * den = height_nm * num) :
    length_nm * den ≥ height_nm * num ∧ length_nm * den - height_nm * num = 0 := by
  constructor <;> omega

def DiffEdgeSatisfied (val : Nat → Int) (u v : Nat) (w : Int) : Prop :=
  val v ≤ val u + w

def DiffPathSatisfied (val : Nat → Int) : Nat → Nat → Int → List (Nat × Int) → Prop
  | start, target, accW, [] => start = target ∧ accW = 0
  | start, target, accW, (next, w) :: rest =>
      ∃ restW : Int,
        DiffEdgeSatisfied val start next w ∧
        accW = w + restW ∧
        DiffPathSatisfied val next target restW rest

theorem diff_path_telescoping (val : Nat → Int) :
    ∀ (steps : List (Nat × Int)) (start target : Nat) (totalW : Int),
      DiffPathSatisfied val start target totalW steps →
      val target ≤ val start + totalW
  | [], start, target, totalW, h => by
      have hst := h.1
      have hw := h.2
      rw [hst, hw]
      omega
  | (next, w) :: rest, start, target, totalW, h => by
      cases h with
      | intro restW hbody =>
        have hedge := hbody.1
        have hsum := hbody.2.1
        have htail := diff_path_telescoping val rest next target restW hbody.2.2
        unfold DiffEdgeSatisfied at hedge
        omega

theorem bellman_ford_negative_cycle_unsat (val : Nat → Int) (start : Nat)
    (totalW : Int) (steps : List (Nat × Int))
    (h_path : DiffPathSatisfied val start start totalW steps)
    (h_neg : totalW < 0) : False := by
  have htel := diff_path_telescoping val steps start start totalW h_path
  omega

inductive EngineState where
  | idle
  | planning
  | executing
  | verifying
  | completed
  | failed
  deriving DecidableEq

def EngineState.isTerminal : EngineState → Bool
  | .completed => true
  | .failed => true
  | _ => false

def ValidTransition : EngineState → EngineState → Prop
  | .idle, .planning => True
  | .planning, .executing => True
  | .planning, .failed => True
  | .executing, .verifying => True
  | .executing, .planning => True
  | .executing, .failed => True
  | .verifying, .completed => True
  | .verifying, .planning => True
  | .verifying, .failed => True
  | _, _ => False

theorem fsm_terminal_state_immutable (s next : EngineState)
    (h_term : s.isTerminal = true) (h_trans : ValidTransition s next) : False := by
  cases s with
  | completed => cases next <;> exact h_trans
  | failed => cases next <;> exact h_trans
  | idle => cases h_term
  | planning => cases h_term
  | executing => cases h_term
  | verifying => cases h_term

structure GateInputs where
  funnelAccepted : Bool
  evidencePresent : Bool
  numericFinite : Bool
  smtConsistent : Bool
  adversarySurvived : Bool

def kernelVerdictPass (g : GateInputs) : Bool :=
  g.funnelAccepted && g.evidencePresent && g.numericFinite &&
    g.smtConsistent && g.adversarySurvived

theorem fail_closed_requires_all_gates (g : GateInputs)
    (h_pass : kernelVerdictPass g = true) :
    g.funnelAccepted = true ∧
    g.evidencePresent = true ∧
    g.numericFinite = true ∧
    g.smtConsistent = true ∧
    g.adversarySurvived = true := by
  cases g with
  | mk f e n s a =>
    cases f <;> cases e <;> cases n <;> cases s <;> cases a <;>
      first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | cases h_pass

def PatchSealed {S : Type} (base patch bad : S → Prop) : Prop :=
  (∃ s : S, base s ∧ patch s) ∧ (∀ s : S, base s → patch s → bad s → False)

def PatchBypassed {S : Type} (base patch bad : S → Prop) : Prop :=
  ∃ s : S, base s ∧ patch s ∧ bad s

def PatchVacuous {S : Type} (base patch : S → Prop) : Prop :=
  ∀ s : S, base s → patch s → False

theorem patch_sealed_disjoint_from_bypassed {S : Type} (base patch bad : S → Prop)
    (h_sealed : PatchSealed base patch bad)
    (h_bypass : PatchBypassed base patch bad) : False := by
  cases h_bypass with
  | intro s hs => exact h_sealed.2 s hs.1 hs.2.1 hs.2.2

theorem patch_sealed_disjoint_from_vacuous {S : Type} (base patch bad : S → Prop)
    (h_sealed : PatchSealed base patch bad)
    (h_vac : PatchVacuous base patch) : False := by
  cases h_sealed.1 with
  | intro s hs => exact h_vac s hs.1 hs.2

theorem patch_bypassed_disjoint_from_vacuous {S : Type} (base patch bad : S → Prop)
    (h_bypass : PatchBypassed base patch bad)
    (h_vac : PatchVacuous base patch) : False := by
  cases h_bypass with
  | intro s hs => exact h_vac s hs.1 hs.2.1

def funnelAccepts (problemMask triggerMask semanticMask : Nat) : Bool :=
  (triggerMask != 0 && (problemMask &&& triggerMask) != 0) ||
  (semanticMask != 0 && (problemMask &&& semanticMask) != 0)

def SwarmSystemSatisfied {S : Type} (problemMask : Nat)
    (axioms : List (Nat × Nat × (S → Prop))) (s : S) : Prop :=
  ∀ entry ∈ axioms, funnelAccepts problemMask entry.1 entry.2.1 = true → entry.2.2 s

theorem funnel_denies_zero_mask (problemMask : Nat) :
    funnelAccepts problemMask 0 0 = false := by
  rfl

theorem swarm_accepted_axiom_enforced {S : Type} (problemMask : Nat)
    (axioms : List (Nat × Nat × (S → Prop)))
    (trig sem : Nat) (inv : S → Prop) (s : S)
    (h_mem : (trig, sem, inv) ∈ axioms)
    (h_acc : funnelAccepts problemMask trig sem = true)
    (h_sys : SwarmSystemSatisfied problemMask axioms s) : inv s :=
  h_sys (trig, sem, inv) h_mem h_acc

theorem swarm_contradictory_axiom_unsat {S : Type} (problemMask : Nat)
    (axioms : List (Nat × Nat × (S → Prop)))
    (trig sem : Nat) (inv : S → Prop) (stateProp : S → Prop)
    (h_mem : (trig, sem, inv) ∈ axioms)
    (h_acc : funnelAccepts problemMask trig sem = true)
    (h_contra : ∀ s : S, inv s → stateProp s → False) :
    ∀ s : S, SwarmSystemSatisfied problemMask axioms s → stateProp s → False := by
  intro s h_sys h_st
  exact h_contra s
    (swarm_accepted_axiom_enforced problemMask axioms trig sem inv s h_mem h_acc h_sys) h_st

-- Section 2: Tier II Open Host Boundary (SOW 5.2) & Non-Vacuity

structure Tier2HostBoundary (S : Type) (extract : S → GateInputs)
    (binaryDigestIntact hostOsAndHardwareSound : Prop)
    (hostSafe specSafe : S → Prop) : Prop where
  h_bin : binaryDigestIntact
  h_hw : hostOsAndHardwareSound
  extractionFidelity : ∀ s : S, kernelVerdictPass (extract s) = true → specSafe s
  boundarySufficiency : ∀ s : S, binaryDigestIntact → hostOsAndHardwareSound →
    specSafe s → hostSafe s

theorem tier2_conditional_end_to_end_safety {S : Type}
    (extract : S → GateInputs)
    (binaryDigestIntact hostOsAndHardwareSound : Prop)
    (hostSafe specSafe : S → Prop)
    (h_tier2 : Tier2HostBoundary S extract binaryDigestIntact hostOsAndHardwareSound hostSafe specSafe)
    (s : S) (h_kernel_pass : kernelVerdictPass (extract s) = true) :
    (extract s).funnelAccepted = true ∧
    (extract s).evidencePresent = true ∧
    (extract s).numericFinite = true ∧
    (extract s).smtConsistent = true ∧
    (extract s).adversarySurvived = true ∧
    hostSafe s := by
  have h_gates := fail_closed_requires_all_gates (extract s) h_kernel_pass
  have h_spec := h_tier2.extractionFidelity s h_kernel_pass
  have h_host := h_tier2.boundarySufficiency s h_tier2.h_bin h_tier2.h_hw h_spec
  exact ⟨h_gates.1, h_gates.2.1, h_gates.2.2.1, h_gates.2.2.2.1, h_gates.2.2.2.2, h_host⟩

theorem tier2_host_boundary_nonvacuous :
    ∃ (extract : Unit → GateInputs)
      (binaryDigestIntact hostOsAndHardwareSound : Prop)
      (hostSafe specSafe : Unit → Prop),
      Tier2HostBoundary Unit extract binaryDigestIntact hostOsAndHardwareSound hostSafe specSafe ∧
        kernelVerdictPass (extract ()) = true ∧ hostSafe () := by
  let okGates : GateInputs :=
    { funnelAccepted := true
      evidencePresent := true
      numericFinite := true
      smtConsistent := true
      adversarySurvived := true }
  have witness : Tier2HostBoundary Unit (fun _ => okGates) True True (fun _ => True) (fun _ => True) :=
    { h_bin := True.intro
      h_hw := True.intro
      extractionFidelity := fun _ _ => True.intro
      boundarySufficiency := fun _ _ _ _ => True.intro }
  exact ⟨fun _ => okGates, True, True, fun _ => True, fun _ => True, witness, rfl, True.intro⟩

#print axioms interval_contradictory_empty
#print axioms interval_cannot_be_zero_sound
#print axioms taper_cross_mul_exact_equivalence
#print axioms taper_cross_mul_monotone
#print axioms taper_exact_boundary_zero_margin
#print axioms diff_path_telescoping
#print axioms bellman_ford_negative_cycle_unsat
#print axioms fsm_terminal_state_immutable
#print axioms fail_closed_requires_all_gates
#print axioms patch_sealed_disjoint_from_bypassed
#print axioms patch_sealed_disjoint_from_vacuous
#print axioms patch_bypassed_disjoint_from_vacuous
#print axioms tier2_conditional_end_to_end_safety
#print axioms funnel_denies_zero_mask
#print axioms swarm_accepted_axiom_enforced
#print axioms swarm_contradictory_axiom_unsat
#print axioms tier2_host_boundary_nonvacuous

end GarryAgentGuardTier1