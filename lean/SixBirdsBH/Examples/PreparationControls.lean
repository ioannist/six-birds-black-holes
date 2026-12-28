import SixBirdsBH.Evaporation.PreparedMarginals
import SixBirdsBH.Prediction.PreparedSchedule
import SixBirdsBH.Examples.ScheduleControls

noncomputable section
open scoped Matrix

namespace SixBirdsBH.Examples
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction

theorem two_diary_full_preparation (f : Fin 1 → Bool) :
    ∃ word : List (CliffordGate (QuantumWires (Fin 2) (Fin 1) (Fin 1))),
      circuitZeroDensity word=quantumConditioned f := quantumConditioned_prepared f

theorem two_diary_formation_purification_preparation :
    HasCliffordPreparation ((quantumFormationPurified (D:=Fin 2) (F:=Fin 1) (Z:=Fin 1)).reindex
      (sumBasisEquiv (QuantumWires (Fin 2) (Fin 1) (Fin 1)) (Fin 1)).symm) :=
  quantumFormationPurified_prepared

theorem empty_basis_preparation : HasCliffordPreparation (basisState (zeroWord (Fin 0))) :=
  basis_hasCliffordPreparation _

theorem empty_bell_preparation : HasCliffordPreparation (bellWireDensity (Fin 0)) :=
  bell_hasCliffordPreparation _

theorem one_diary_schedule_integer_grid (t : ℕ) :
    ∃ s : ℕ,s ≤ min t 1 ∧ oneDiaryScheduleEntropy t=s :=
  quantum_schedule_entropy_integral oneDiarySchedule (fun _ => false) t

/-- Formation averages can have integer entropy without being pure states
prepared from zero by a unitary word. This forces the purification/marginal
route instead of a false full-state preparation claim for the mixture. -/
theorem formation_average_not_zero_input_prepared :
    ¬HasCliffordPreparation (classicalFormationAverage (F:=Unit) (Z:=Fin 0)
      (fun _ : Unit => true)) := by
  intro h
  obtain ⟨word,hword⟩ := h
  have hp := circuitZeroDensity_pure word
  rw [hword] at hp
  have hz := hp.entropy_zero
  have hm := classicalFormationAverage_full_emission_entropy (F:=Unit) (Z:=Fin 0)
    (fun _ : Unit => true) (1 : CMatrix (Basis (ClassicalWires Unit Unit (Fin 0))) _)
      (by simp [IsEncoding])
  rw [density_encode_identity] at hm
  norm_num at hm
  linarith

end SixBirdsBH.Examples
