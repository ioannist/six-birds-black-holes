import SixBirdsBH.AllSixFinite.Schedule
import SixBirdsBH.AllSixFinite.RecoveryAndDepth
import SixBirdsBH.Closure.Exact
import SixBirdsBH.Closure.Translation
import SixBirdsBH.Closure.SourceIndependence
import SixBirdsBH.Prediction.OriginalSaturation

noncomputable section
open scoped ENNReal

namespace SixBirdsBH.AllSixFinite

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Closure SixBirdsBH.Closure.Exact SixBirdsBH.Instruments
open SixBirdsBH.Closure.Translation
open SixBirdsBH.Prediction.OriginalSaturation

def classicalPrior : FiniteLaw (EvaporationClock 5 × (Bool × FormationFlag)) :=
  FiniteLaw.uniform _

def quantumPrior : FiniteLaw (EvaporationClock 5 × FormationFlag) :=
  FiniteLaw.uniform _

theorem classical_prior_full_support (x : EvaporationClock 5 × (Bool × FormationFlag)) :
    0 < classicalPrior.mass x := by
  change 0 < (Fintype.card (EvaporationClock 5 × (Bool × FormationFlag)) : ℝ)⁻¹
  positivity

theorem quantum_prior_full_support (x : EvaporationClock 5 × FormationFlag) :
    0 < quantumPrior.mass x := by
  change 0 < (Fintype.card (EvaporationClock 5 × FormationFlag) : ℝ)⁻¹
  positivity

theorem classical_gamma : Law.Gamma sourceSchedule classicalSource classicalPrior 0 :=
  Law.gamma_of_entropy_path sourceSchedule classicalSource classicalPrior 0 classical_source_tropical

theorem quantum_gamma : Law.Gamma sourceSchedule quantumSource quantumPrior 1 :=
  Law.gamma_of_entropy_path sourceSchedule quantumSource quantumPrior 1 quantum_source_tropical

private theorem grid_hawking_mismatch {E L : Type} [Fintype E] [DecidableEq E]
    (rho : L → Density (Basis Physical × Basis E)) (m : ℕ) (hm : m = 0 ∨ m = 1)
    (path : ∀ (x : L) (t : EvaporationClock 5),
      sourceSchedule.entropy (rho x) t.val = (min t.val (5 - t.val + m) : ℕ))
    (x : EvaporationClock 5 × L) :
    hawkingNext (EntropyLaw.observation sourceSchedule rho x) ≠
      EntropyLaw.observation sourceSchedule rho (scheduleMicroNext x) ↔
      x.1.val ∈ (if m = 0 then {2,3,4} else {3,4} : Finset ℕ) := by
  have obs (t : EvaporationClock 5) (a : L) :
      EntropyLaw.observation sourceSchedule rho (t,a) =
        (t, ⟨min t.val (5 - t.val + m), by have := t.isLt; omega⟩) := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change (entropyIndex 5 (sourceSchedule.entropy (rho a) t.val)).val = _
      rw [path, entropyIndex_nat]
      have := t.isLt
      omega
  obtain ⟨t,a⟩ := x
  change hawkingNext (EntropyLaw.observation sourceSchedule rho (t,a)) ≠
      EntropyLaw.observation sourceSchedule rho (nextClock t,a) ↔ _
  rw [obs, obs]
  change _ ↔ t.val ∈ _
  rcases hm with rfl | rfl <;> fin_cases t <;> decide

theorem classical_hawking_mismatch (x : EvaporationClock 5 × (Bool × FormationFlag)) :
    hawkingNext (EntropyLaw.observation sourceSchedule classicalSource x) ≠
      EntropyLaw.observation sourceSchedule classicalSource (scheduleMicroNext x) ↔
      x.1.val ∈ ({2,3,4} : Finset ℕ) :=
  grid_hawking_mismatch classicalSource 0 (Or.inl rfl) classical_source_tropical x

theorem quantum_hawking_mismatch (x : EvaporationClock 5 × FormationFlag) :
    hawkingNext (EntropyLaw.observation sourceSchedule quantumSource x) ≠
      EntropyLaw.observation sourceSchedule quantumSource (scheduleMicroNext x) ↔
      x.1.val ∈ ({3,4} : Finset ℕ) :=
  grid_hawking_mismatch quantumSource 1 (Or.inr rfl) quantum_source_tropical x

theorem classical_first_saturation (x : Bool × FormationFlag) :
    classicalSaturationTime sourceSchedule (by decide)
      (diaryFlags x.1) (formationFlags x.2) = 2 := by
  let e := actual_classical_bounded_exists sourceSchedule (by decide)
    (diaryFlags x.1) (formationFlags x.2)
  change saturationTime 5 0 (sourceSchedule.entropy (classicalSource x)) e = 2
  have hs := saturationTime_spec _ _ _ e
  have lo : 2 ≤ saturationTime 5 0 (sourceSchedule.entropy (classicalSource x)) e :=
    (classical_source_saturated x ⟨_, Nat.lt_succ_of_le hs.1⟩).mp hs.2
  exact le_antisymm (saturationTime_le _ _ _ e 2 (by decide)
    ((classical_source_saturated x 2).mpr (by decide))) lo

theorem quantum_first_saturation (f : FormationFlag) :
    quantumSaturationTime sourceSchedule (formationFlags f) = 3 := by
  let e := actual_quantum_bounded_exists sourceSchedule (formationFlags f)
  change saturationTime 5 1 (sourceSchedule.entropy (quantumSource f)) e = 3
  have hs := saturationTime_spec _ _ _ e
  have lo : 3 ≤ saturationTime 5 1 (sourceSchedule.entropy (quantumSource f)) e :=
    (quantum_source_saturated f ⟨_, Nat.lt_succ_of_le hs.1⟩).mp hs.2
  exact le_antisymm (saturationTime_le _ _ _ e 3 (by decide)
    ((quantum_source_saturated f 3).mpr (by decide))) lo

private theorem early_born_ge {E : Type} [Fintype E] [DecidableEq E]
    (rho : Density (Basis Physical × Basis E))
    (h : Smoothness.fidelity sourceSchedule rho earlyClock sourceEarlyOutgoing
      sourceEarlyInterior = 1) :
    1 - (3/10 : ℝ) ≤
      ((luders SixBirdsBH.Access.binaryBellPOVM SixBirdsBH.Access.binary_bell_projective).withReference
        (Basis E)).probability true
          (Smoothness.retainedPair sourceSchedule rho earlyClock sourceEarlyOutgoing
            sourceEarlyInterior) := by
  rw [Smoothness.actual_bell_probability, h]
  norm_num

def dynamicsUnitary (t : EvaporationClock 5) (_ : Unit) :
    CMatrix (Basis Physical) (Basis Physical) :=
  sourceSchedule.cumulative t.val

theorem dynamics_unitary (t : EvaporationClock 5) (u : Unit) :
    IsEncoding (dynamicsUnitary t u) :=
  (sourceSchedule.cumulative_isClifford t.val).1

open SourceIndependence.DesignFailure in
theorem point_prior_design_error (t : EvaporationClock 5) (a b : Basis Physical) (hab : a ≠ b) :
    let v := populationTest a b
    ‖moment (FiniteLaw.point ()) (dynamicsUnitary t) (dynamics_unitary t) v - haarTwo v‖ /
        ‖v‖ = 1 ∧
    ∀ gamma : ℝ, gamma < 1 →
      ¬HSDesign (FiniteLaw.point ()) (dynamicsUnitary t) (dynamics_unitary t) gamma := by
  dsimp only
  constructor
  · rw [point_test_error, div_self (norm_ne_zero_iff.mpr (populationTest_ne_zero a b hab))]
  · exact point_not_HSDesign () (dynamicsUnitary t) (dynamics_unitary t) a b hab

open SourceIndependence.DesignFailure in
theorem point_prior_not_quarter_design (t : EvaporationClock 5) :
    ¬HSDesign (FiniteLaw.point ()) (dynamicsUnitary t) (dynamics_unitary t) (1/4) := by
  have h : (fun _ : Physical => (0 : Qubit)) ≠ (fun _ : Physical => (1 : Qubit)) := by
    intro he
    have := congrFun he sourceDiary
    norm_num at this
  exact (point_prior_design_error t _ _ h).2 _ (by norm_num)

private theorem conditioned_closure {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L]
    (rho : L → Density (Basis Physical × Basis E))
    (prior : FiniteLaw (EvaporationClock 5 × L)) (shift : ℕ)
    (gamma : Law.Gamma sourceSchedule rho prior shift) (x : L)
    (hf : Smoothness.fidelity sourceSchedule (rho x) earlyClock sourceEarlyOutgoing
      sourceEarlyInterior = 1)
    (hresource : ResourceReturn sourceSchedule 1)
    (hb : descriptiveBudget sourceSchedule earlyClock = 1 ∧
      operationalBudget sourceSchedule earlyClock = 1 ∧ coherentBudget sourceSchedule earlyClock = 1) :
    CoreTargets sourceSchedule rho prior (islandKernel shift) earlyClock 1 1 1
      x sourceEarlyOutgoing sourceEarlyInterior (3/10) ∧
    coreResidual sourceSchedule rho prior (islandKernel shift) earlyClock 1 1 1
      x sourceEarlyOutgoing sourceEarlyInterior (3/10) = (0,0,0,0,0,0) ∧
    ResourceReturn sourceSchedule 1 ∧
    (∀ candidate : GridState 5 → FiniteLaw (GridState 5),
      (∀ other, Law.loss sourceSchedule rho prior candidate ≤
        Law.loss sourceSchedule rho prior other) ↔
      ∀ y, 0 < (prior.push (EntropyLaw.observation sourceSchedule rho)).mass y →
        candidate y = islandKernel shift y) := by
  have hc := Exact.conditional_closure sourceSchedule rho prior shift gamma earlyClock x
    sourceEarlyOutgoing sourceEarlyInterior (3/10) (by norm_num) (early_born_ge _ hf) 1 (by decide)
  rw [hb.1, hb.2.1, hb.2.2] at hc
  exact ⟨hc.1, (core_translation sourceSchedule rho prior (islandKernel shift)
    earlyClock 1 1 1 x sourceEarlyOutgoing sourceEarlyInterior (3/10)
    (by norm_num) (by norm_num)).mpr hc.1, hresource, hc.2.2.2⟩

/-- The conditioned classical closure at the actual named clock-one pair. -/
theorem classical_core_closure (x : Bool × FormationFlag) :
    CoreTargets sourceSchedule classicalSource classicalPrior (islandKernel 0) earlyClock
      1 1 1 x sourceEarlyOutgoing sourceEarlyInterior (3/10) ∧
    coreResidual sourceSchedule classicalSource classicalPrior (islandKernel 0) earlyClock
      1 1 1 x sourceEarlyOutgoing sourceEarlyInterior (3/10) = (0,0,0,0,0,0) ∧
    ResourceReturn sourceSchedule 1 ∧
    (∀ candidate : GridState 5 → FiniteLaw (GridState 5),
      (∀ other, Law.loss sourceSchedule classicalSource classicalPrior candidate ≤
        Law.loss sourceSchedule classicalSource classicalPrior other) ↔
      ∀ y, 0 < (classicalPrior.push (EntropyLaw.observation sourceSchedule classicalSource)).mass y →
        candidate y = islandKernel 0 y) :=
  conditioned_closure classicalSource classicalPrior 0 classical_gamma x
    (source_early_bell_overlap_eq_one.1 x) source_resource_return (recovery_budgets earlyClock)

/-- The conditioned quantum closure on the same pair and legal schedule. -/
theorem quantum_core_closure (f : FormationFlag) :
    CoreTargets sourceSchedule quantumSource quantumPrior (islandKernel 1) earlyClock
      1 1 1 f sourceEarlyOutgoing sourceEarlyInterior (3/10) ∧
    coreResidual sourceSchedule quantumSource quantumPrior (islandKernel 1) earlyClock
      1 1 1 f sourceEarlyOutgoing sourceEarlyInterior (3/10) = (0,0,0,0,0,0) ∧
    ResourceReturn sourceSchedule 1 ∧
    (∀ candidate : GridState 5 → FiniteLaw (GridState 5),
      (∀ other, Law.loss sourceSchedule quantumSource quantumPrior candidate ≤
        Law.loss sourceSchedule quantumSource quantumPrior other) ↔
      ∀ y, 0 < (quantumPrior.push (EntropyLaw.observation sourceSchedule quantumSource)).mass y →
        candidate y = islandKernel 1 y) :=
  conditioned_closure quantumSource quantumPrior 1 quantum_gamma f
    (source_early_bell_overlap_eq_one.2 f) source_resource_return (recovery_budgets earlyClock)

end SixBirdsBH.AllSixFinite
