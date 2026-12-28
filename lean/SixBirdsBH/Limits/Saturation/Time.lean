import SixBirdsBH.Limits.Saturation.Estimates
import SixBirdsBH.Prediction.OriginalSaturation

/-! UNCHECKED until explicit compiler allocation and focused receipts. Uses the
ONE P153 original saturation minimum; named sources pay all applicability. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Limits.Saturation
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Limits.UniformPurity SixBirdsBH.Limits.PurityProfileBound
open SixBirdsBH.Prediction.OriginalSaturation
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource

variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {N : ℕ} {order : P ≃ Fin N}

/-- Genuine first-Saturated time, not a Page-jump definition. -/
theorem original_saturationTime_lower (S : LegalSchedule order)
    (ρ : Density (Basis P × Basis E))
    (hex : ∃t,t≤N ∧ Saturated N (Fintype.card E) (S.entropy ρ) t) :
    (N+Fintype.card E)/2≤saturationTime N (Fintype.card E) (S.entropy ρ) hex := by
  have hs := saturationTime_spec N (Fintype.card E) (S.entropy ρ) hex
  exact saturated_radiation_lower hs.2 (S.entropy_le_radiation ρ _ hs.1)

/-- At the terminal cut the genuine delayed-saturation event is empty. -/
theorem original_saturationTime_terminal (S : LegalSchedule order)
    (ρ : Density (Basis P × Basis E))
    (hex : ∃t,t≤N ∧ Saturated N (Fintype.card E) (S.entropy ρ) t) :
    ¬N<saturationTime N (Fintype.card E) (S.entropy ρ) hex :=
  Nat.not_lt_of_ge (saturationTime_spec _ _ _ hex).1

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {physicalOrder : ClassicalWires D F Z ≃ Fin (n+1)}

theorem classical_saturationTime_lower (S : LegalSchedule physicalOrder)
    (d : D→Bool) (f : F→Bool) :
    (n+1)/2≤classicalSaturationTime S (by omega) d f := by
  have h := original_saturationTime_lower S (classicalScheduleInitial (Z:=Z) d f)
    (actual_classical_bounded_exists S (by omega) d f)
  simpa [classicalSaturationTime] using h

theorem quantum_saturationTime_lower (S : LegalSchedule physicalOrder) (f : F→Bool) :
    (n+1+Fintype.card D)/2≤quantumSaturationTime S f :=
  original_saturationTime_lower S (quantumScheduleInitial f) (actual_quantum_bounded_exists S f)

/-- Classical original source, every diary and conditioned formation input. -/
theorem classical_saturationTime_tail_bound (d : D→Bool) (f : F→Bool)
    (t : Fin (n+2)) (hcenter : n+1≤2*t.val) :
    eventMass (scheduleLaw (order:=physicalOrder)) (fun x=>
      t.val<classicalSaturationTime (sampledSchedule x.1 x.2) (by omega) d f)≤
      (1/2 : ℝ)^Nat.dist (2*t.val) (n+1) := by
  have h := original_unsaturated_probability_bound (order:=physicalOrder)
    (classicalScheduleInitial (Z:=Z) d f) (classicalScheduleInitial_pure d f)
    (by simp) (by simpa using classical_original_physical_purity (Z:=Z) d f)
    t (by simpa using hcenter)
  apply le_trans (finite_event_mass_mono _ _ _ ?_) (by simpa using h)
  intro x hx
  exact classicalSaturationTime_minimal (sampledSchedule x.1 x.2) (by omega) d f t.val hx

/-- Conditioned quantum q=m source; SAME actual law, every formation input. -/
theorem quantum_saturationTime_tail_bound (f : F→Bool) (t : Fin (n+2))
    (hcenter : n+1+Fintype.card D≤2*t.val) :
    eventMass (scheduleLaw (order:=physicalOrder)) (fun x=>
      t.val<quantumSaturationTime (sampledSchedule x.1 x.2) f)≤
      (1/2 : ℝ)^Nat.dist (2*t.val) (n+1+Fintype.card D) := by
  have hcard : Fintype.card D≤n+1 := by
    have h : Fintype.card (ClassicalWires D F Z)=n+1 := by
      simpa using Fintype.card_congr physicalOrder
    simp only [ClassicalWires,Fintype.card_sum] at h
    omega
  have h := original_unsaturated_probability_bound (order:=physicalOrder)
    (quantumScheduleInitial f) (quantumScheduleInitial_pure (D:=D) (Z:=Z) f)
    hcard (by simpa [Basis,Qubit] using quantum_original_physical_purity (D:=D) (Z:=Z) f)
    t hcenter
  apply le_trans (finite_event_mass_mono _ _ _ ?_) h
  intro x hx
  exact saturationTime_minimal _ _ _ _ t.val hx

#print axioms original_saturationTime_lower
#print axioms original_saturationTime_terminal
#print axioms classical_saturationTime_lower
#print axioms quantum_saturationTime_lower
#print axioms classical_saturationTime_tail_bound
#print axioms quantum_saturationTime_tail_bound
end SixBirdsBH.Limits.Saturation
