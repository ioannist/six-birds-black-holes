import SixBirdsBH.Evaporation.StabilizerReturn
import SixBirdsBH.Prediction.ScheduleCatalogs

noncomputable section
open scoped Matrix

namespace SixBirdsBH.Prediction
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {D F Z : Type*} {n : ℕ} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {order : ClassicalWires D F Z ≃ Fin n}

/-- The actual classical conditioned schedule now has an integer entropy
within the radiation grid. No stabilizer rank or spectrum is a supplied input. -/
theorem classical_schedule_entropy_integral (S : LegalSchedule order)
    (d : D → Bool) (f : F → Bool) (t : ℕ) :
    ∃ s : ℕ, s ≤ min t n ∧ S.entropy (classicalScheduleInitial d f) t = s := by
  let j := min t n
  have hfull : evolvedAtCut (physicalCut order j) (S.compiled j)
      (basisState (zeroWord (ClassicalWires D F Z))) =
      ((basisState (zeroWord (ClassicalWires D F Z))).encode (S.cumulative j)
        (S.cumulative_isClifford j).1).reindex (cutBasisEquiv (physicalCut order j)) := by
    apply density_ext
    change relocate (cutBasisEquiv (physicalCut order j))
      (cliffordCircuitMatrix (S.compiled j) * _ * (cliffordCircuitMatrix (S.compiled j))ᴴ) = _
    rw [S.compiled_matrix]
    rfl
  obtain ⟨s,hs,he⟩ := evolved_zero_entropy_integral (physicalCut order j) (S.compiled j)
  refine ⟨s,?_,?_⟩
  · rwa [radiation_card order j (Nat.min_le_right t n)] at hs
  · rw [classical_schedule_baseline]
    unfold LegalSchedule.entropy
    rw [S.product_radiation_marginal,← hfull]
    exact he

end SixBirdsBH.Prediction
