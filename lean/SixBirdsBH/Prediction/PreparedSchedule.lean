import SixBirdsBH.Evaporation.PreparedEntropy
import SixBirdsBH.Prediction.ScheduleCatalogs

noncomputable section
open scoped Matrix

namespace SixBirdsBH.Prediction
open SixBirdsQGGR SixBirdsBH.Evaporation

variable {P E : Type*} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E] {order : P ≃ Fin n}

theorem schedule_entropy_integral_of_prepared (S : LegalSchedule order)
    (ρ : Density (Basis P × Basis E))
    (hρ : HasCliffordPreparation (ρ.reindex (sumBasisEquiv P E).symm)) (t : ℕ) :
    ∃ s : ℕ,s ≤ min t n ∧ S.entropy ρ t=s := by
  obtain ⟨s,hs,he⟩ := hρ.entropy_integral (scheduleCut order (min t n)) (S.extendedWord E (min t n))
  refine ⟨s,?_,?_⟩
  · rwa [radiation_card order (min t n) (Nat.min_le_right t n)] at hs
  · rw [S.evolved_wire_entropy] at he
    exact he

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {physicalOrder : ClassicalWires D F Z ≃ Fin n}

/-- Every original conditioned quantum schedule has an actual integer
radiation readout. Its Bell preparation and compiler are constructed, and
all Ref coordinates remain in the complement at every clock. -/
theorem quantum_schedule_entropy_integral (S : LegalSchedule physicalOrder)
    (f : F → Bool) (t : ℕ) :
    ∃ s : ℕ,s ≤ min t n ∧ S.entropy (quantumScheduleInitial (D:=D) (Z:=Z) f) t=s := by
  apply schedule_entropy_integral_of_prepared
  unfold quantumScheduleInitial
  rw [quantum_source_wire]
  exact (quantumConditioned_prepared f).relabel quantumPhysicalSplit

end SixBirdsBH.Prediction
