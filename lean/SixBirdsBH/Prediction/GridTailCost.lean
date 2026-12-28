import SixBirdsBH.Prediction.GridSaturation

noncomputable section
namespace SixBirdsBH.Prediction
open SixBirdsBH.Evaporation SixBirdsBH.Information

variable {D F Z : Type*} {n : ℕ} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {order : ClassicalWires D F Z ≃ Fin n}

theorem classical_grid_tail_probability (S : LegalSchedule order)
    (μ : FiniteLaw ((D → Bool) × (F → Bool))) {start : ℕ}
    (hs : Saturated n 0 (S.entropy (classicalScheduleInitial (fun _ => false) (fun _ => false))) start)
    (c : EvaporationClock n) (hsc : start≤c.val) (hc : c.val<n) :
    mismatchProbability (μ.atClock c)
      (fun h => FiniteLaw.point (classicalGridObservation S (scheduleMicroNext h)))
      (hawkingNext ∘ classicalGridObservation S)=1 := by
  apply point_mismatch_one
  rintro ⟨c',d,f⟩ hh
  have he := μ.atClock_support c (c',(d,f)) hh
  dsimp only at he
  subst c'
  apply classical_grid_tail_wrong S d f _ c hsc hc
  unfold Saturated at *
  rw [classical_schedule_catalog_entropy S d (fun _ => false) f (fun _ => false) start]
  exact hs

theorem quantum_grid_tail_probability (S : LegalSchedule order)
    (μ : FiniteLaw (F → Bool)) {start : ℕ}
    (hs : Saturated n (Fintype.card D) (S.entropy (quantumScheduleInitial (fun _ => false))) start)
    (c : EvaporationClock n) (hsc : start≤c.val) (hc : c.val<n) :
    mismatchProbability (μ.atClock c)
      (fun h => FiniteLaw.point (quantumGridObservation S (scheduleMicroNext h)))
      (hawkingNext ∘ quantumGridObservation S)=1 := by
  apply point_mismatch_one
  rintro ⟨c',f⟩ hh
  have he := μ.atClock_support c (c',f) hh
  dsimp only at he
  subst c'
  apply quantum_grid_tail_wrong S f _ c hsc hc
  unfold Saturated at *
  rw [quantum_schedule_catalog_entropy S f (fun _ => false) start]
  exact hs

theorem classical_grid_tail_cost (S : LegalSchedule order)
    (μ : FiniteLaw ((D → Bool) × (F → Bool))) {start : ℕ}
    (hs : Saturated n 0 (S.entropy (classicalScheduleInitial (fun _ => false) (fun _ => false))) start)
    (c : EvaporationClock n) (hsc : start≤c.val) (hc : c.val<n)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (predictiveLoss (μ.atClock c) (classicalGridObservation S)
      (fun h => FiniteLaw.point (classicalGridObservation S (scheduleMicroNext h)))
      (regularizedHawkingKernel η hη hη1)).toReal=mismatchCost (n+1) η := by
  rw [classical_grid_regularized S μ c hc η hη hη1,
    classical_grid_tail_probability S μ hs c hsc hc]
  ring

theorem quantum_grid_tail_cost (S : LegalSchedule order)
    (μ : FiniteLaw (F → Bool)) {start : ℕ}
    (hs : Saturated n (Fintype.card D) (S.entropy (quantumScheduleInitial (fun _ => false))) start)
    (c : EvaporationClock n) (hsc : start≤c.val) (hc : c.val<n)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (predictiveLoss (μ.atClock c) (quantumGridObservation S)
      (fun h => FiniteLaw.point (quantumGridObservation S (scheduleMicroNext h)))
      (regularizedHawkingKernel η hη hη1)).toReal=mismatchCost (n+1) η := by
  rw [quantum_grid_regularized S μ c hc η hη hη1,
    quantum_grid_tail_probability S μ hs c hsc hc]
  ring

end SixBirdsBH.Prediction
