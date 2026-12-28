import SixBirdsBH.Prediction.PreparedSchedule
import SixBirdsBH.Prediction.StabilizerSchedule

noncomputable section
open scoped Matrix

namespace SixBirdsBH.Prediction
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Information

abbrev EntropyGrid (n : ℕ) := Fin (n+1)
abbrev GridState (n : ℕ) := EvaporationClock n × EntropyGrid n

/-- A total fixed-grid map. Its restriction to actual Clifford source values
is proved exact, rather than accepted as a rounding premise. -/
def entropyIndex (n : ℕ) (s : ℝ) : EntropyGrid n := ⟨min ⌊s⌋₊ n,by omega⟩

theorem entropyIndex_nat (n s : ℕ) (hs : s≤n) : (entropyIndex n (s : ℝ)).val=s := by
  simp [entropyIndex,Nat.min_eq_left hs]

variable {D F Z : Type*} {n : ℕ} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {order : ClassicalWires D F Z ≃ Fin n}

def classicalGridObservation (S : LegalSchedule order) :
    EvaporationClock n × ((D → Bool) × (F → Bool)) → GridState n :=
  classicalScheduleObservation S (entropyIndex n)

def quantumGridObservation (S : LegalSchedule order) :
    EvaporationClock n × (F → Bool) → GridState n :=
  quantumScheduleObservation S (entropyIndex n)

theorem classical_grid_exact (S : LegalSchedule order) (d : D → Bool) (f : F → Bool) (t : ℕ) :
    ((entropyIndex n (S.entropy (classicalScheduleInitial d f) t)).val : ℝ)=
      S.entropy (classicalScheduleInitial d f) t := by
  obtain ⟨s,hs,he⟩ := classical_schedule_entropy_integral S d f t
  rw [he,entropyIndex_nat n s (hs.trans (Nat.min_le_right t n))]

theorem quantum_grid_exact (S : LegalSchedule order) (f : F → Bool) (t : ℕ) :
    ((entropyIndex n (S.entropy (quantumScheduleInitial (D:=D) (Z:=Z) f) t)).val : ℝ)=
      S.entropy (quantumScheduleInitial f) t := by
  obtain ⟨s,hs,he⟩ := quantum_schedule_entropy_integral S f t
  rw [he,entropyIndex_nat n s (hs.trans (Nat.min_le_right t n))]

def classicalGridTrueKernel (S : LegalSchedule order) : GridState n → FiniteLaw (GridState n) :=
  classicalScheduleTrueKernel S (entropyIndex n)

def quantumGridTrueKernel (S : LegalSchedule order) : GridState n → FiniteLaw (GridState n) :=
  quantumScheduleTrueKernel S (entropyIndex n)

theorem classical_grid_true_row (S : LegalSchedule order)
    (h : EvaporationClock n × ((D → Bool) × (F → Bool))) :
    FiniteLaw.point (classicalGridObservation S (scheduleMicroNext h))=
      classicalGridTrueKernel S (classicalGridObservation S h) :=
  classical_schedule_true_row S (entropyIndex n) h

theorem quantum_grid_true_row (S : LegalSchedule order) (h : EvaporationClock n × (F → Bool)) :
    FiniteLaw.point (quantumGridObservation S (scheduleMicroNext h))=
      quantumGridTrueKernel S (quantumGridObservation S h) :=
  quantum_schedule_true_row S (entropyIndex n) h

theorem classical_grid_intrinsic_zero (S : LegalSchedule order)
    (μ : FiniteLaw (EvaporationClock n × ((D → Bool) × (F → Bool)))) :
    intrinsicDeficit μ (classicalGridObservation S)
      (fun h => FiniteLaw.point (classicalGridObservation S (scheduleMicroNext h)))=0 :=
  classical_schedule_intrinsic_zero S (entropyIndex n) μ

theorem quantum_grid_intrinsic_zero (S : LegalSchedule order)
    (μ : FiniteLaw (EvaporationClock n × (F → Bool))) :
    intrinsicDeficit μ (quantumGridObservation S)
      (fun h => FiniteLaw.point (quantumGridObservation S (scheduleMicroNext h)))=0 :=
  quantum_schedule_intrinsic_zero S (entropyIndex n) μ

end SixBirdsBH.Prediction
