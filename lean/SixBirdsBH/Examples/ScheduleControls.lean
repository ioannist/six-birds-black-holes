import SixBirdsBH.Prediction.ScheduleSaturation
import SixBirdsBH.Evaporation.ScheduleClock

noncomputable section
open scoped Matrix Kronecker

namespace SixBirdsBH.Examples
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction

variable {P E : Type*} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E]

def idleSchedule (order : P ≃ Fin n) : LegalSchedule order := ⟨fun _ => []⟩

theorem idle_step (order : P ≃ Fin n) (t : Fin n) :
    (idleSchedule order).stepPhysical t = 1 := by
  apply relocate_injective (cutBasisEquiv (physicalCut order t.val))
  rw [LegalSchedule.stepPhysical_cut, relocate_one]
  exact Matrix.one_kronecker_one

theorem idle_cumulative (order : P ≃ Fin n) (t : ℕ) :
    (idleSchedule order).cumulative t = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [LegalSchedule.cumulative]
    split <;> simp only [idle_step,ih,Matrix.one_mul]

theorem idle_state (order : P ≃ Fin n) (ρ : Density (Basis P × Basis E)) (t : ℕ) :
    (idleSchedule order).state ρ t = ρ := by
  apply density_ext
  simp [LegalSchedule.state, idle_cumulative, Density.encode]

theorem idle_basis_entropy (order : P ≃ Fin n) (t : ℕ) :
    (idleSchedule order).entropy (basisState (zeroWord P,zeroWord E)) t = 0 := by
  unfold LegalSchedule.entropy LegalSchedule.atCut
  rw [idle_state, basisState_reindex]
  let b := LegalSchedule.chart (E:=E) order (min t n) (zeroWord P,zeroWord E)
  change renyiTwoBits (basisState (b.1,b.2)).marginalRight = 0
  rw [← basisState_tensor, density_tensor_marginal]
  exact (basisState_hasPureKet _).entropy_zero

def idleTwoEntropy : ℕ → ℝ := (idleSchedule (Equiv.refl (Fin 2))).entropy
  (basisState (zeroWord (Fin 2),zeroWord (Fin 0)))

/-- A genuine earlier Hawking mismatch does not locate the saturation time:
this two-physical-qubit schedule already disagrees before it saturates. -/
theorem idle_earlier_mismatch :
    ¬Saturated 2 0 idleTwoEntropy 0 ∧ Saturated 2 0 idleTwoEntropy 1 ∧
      idleTwoEntropy 1 ≠ min (idleTwoEntropy 0 + 1) (2 : ℝ) := by
  have h0 : idleTwoEntropy 0 = 0 := idle_basis_entropy _ _
  have h1 : idleTwoEntropy 1 = 0 := idle_basis_entropy _ _
  norm_num [Saturated,h0,h1]

def oneDiaryOrder : ClassicalWires Unit (Fin 0) (Fin 0) ≃ Fin 1 :=
  (Fintype.equivFin _).trans (finCongr (by simp [ClassicalWires]))

/-- A nonempty legal word on the single active diary wire. -/
def oneDiarySchedule : LegalSchedule oneDiaryOrder := ⟨fun t =>
  [.single .h ⟨Sum.inl (),by
    have ht := t.isLt
    have hp := (oneDiaryOrder (Sum.inl ())).isLt
    omega⟩]⟩

theorem oneDiarySchedule_word_nonempty (t : Fin 1) : (oneDiarySchedule.word t).length = 1 := rfl
def oneDiaryScheduleEntropy : ℕ → ℝ := oneDiarySchedule.entropy
  (quantumScheduleInitial (D:=Unit) (F:=Fin 0) (Z:=Fin 0) (fun _ => false))

/-- Actual n=m=1 schedule and density, including absorbing continuation. The
only emission agrees with Hawking; there is no post-saturation emission. -/
theorem one_diary_schedule_boundary :
    oneDiaryScheduleEntropy 0 = 0 ∧ oneDiaryScheduleEntropy 1 = 1 ∧
      oneDiaryScheduleEntropy 2 = 1 ∧
      ¬Saturated 1 1 oneDiaryScheduleEntropy 0 ∧
      Saturated 1 1 oneDiaryScheduleEntropy 1 ∧
      oneDiaryScheduleEntropy 1 = min (oneDiaryScheduleEntropy 0+1) 1 ∧
      ¬∃ t : ℕ, 1 ≤ t ∧ t < 1 := by
  have h0 : oneDiaryScheduleEntropy 0 = 0 := oneDiarySchedule.entropy_initial_zero _
  have h1 : oneDiaryScheduleEntropy 1 = 1 := by
    simpa only [Fintype.card_unique,Nat.cast_one] using
      quantum_schedule_terminal oneDiarySchedule (fun _ => false)
  have h2 : oneDiaryScheduleEntropy 2 = 1 :=
    (oneDiarySchedule.entropy_absorbing _ 2 (by omega)).trans h1
  norm_num [Saturated,h0,h1,h2]

theorem one_diary_clock_boundary :
    nextClock (0 : EvaporationClock 1) = terminalClock 1 ∧
      nextClock (terminalClock 1) = terminalClock 1 := by
  constructor <;> decide

end SixBirdsBH.Examples
