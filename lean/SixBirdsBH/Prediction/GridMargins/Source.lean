import SixBirdsBH.Prediction.GridRegularization
import SixBirdsBH.Information.RegularizedMargins

noncomputable section
open scoped ENNReal
namespace SixBirdsBH.Prediction.GridMargins
open SixBirdsBH.Evaporation SixBirdsBH.Information SixBirdsBH.Prediction

abbrev Entropy (N r : ℕ) := Fin (r*N+1)
abbrev State (N r : ℕ) := EvaporationClock N × Entropy N r

def scaledIndex (N r : ℕ) (s : ℝ) : Entropy N r :=
  ⟨r*(entropyIndex N s).val, by
    have h := (entropyIndex N s).isLt
    nlinarith⟩

theorem scaledIndex_readout (N r : ℕ) (hr : 0<r) (s : ℝ)
    (hs : ((entropyIndex N s).val : ℝ)=s) :
    ((scaledIndex N r s).val : ℝ)/(r:ℝ)=s := by
  have hne : (r:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hr)
  simp only [scaledIndex, Nat.cast_mul]
  rw [hs]
  field_simp

def hawkEntropy {N r : ℕ} (s : Entropy N r) : Entropy N r :=
  ⟨min (s.val+r) (r*N), by omega⟩

def hawkNext {N r : ℕ} (y : State N r) : State N r :=
  if y.1=terminalClock N then y else (nextClock y.1,hawkEntropy y.2)

def kernel {N r : ℕ} (η : ℝ) (hη : 0<η) (hη1 : η<1)
    (y : State N r) : FiniteLaw (State N r) :=
  if y.1=terminalClock N then FiniteLaw.point y else
    clockRegularized (nextClock y.1) (hawkEntropy y.2) η hη hη1

theorem kernel_terminal {N r : ℕ} (s : Entropy N r)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    kernel η hη hη1 (terminalClock N,s)=FiniteLaw.point (terminalClock N,s) := by
  simp [kernel]

variable {D F Z : Type*} {N : ℕ} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {order : ClassicalWires D F Z ≃ Fin N}

def classical (S : LegalSchedule order) (r : ℕ) :
    EvaporationClock N × ((D→Bool)×(F→Bool)) → State N r :=
  classicalScheduleObservation S (scaledIndex N r)

def quantum (S : LegalSchedule order) (r : ℕ) :
    EvaporationClock N × (F→Bool) → State N r :=
  quantumScheduleObservation S (scaledIndex N r)

theorem classical_readout (S : LegalSchedule order) (r : ℕ) (hr : 0<r)
    (d : D→Bool) (f : F→Bool) (t : EvaporationClock N) :
    (((classical S r (t,(d,f))).2.val : ℝ)/(r:ℝ))=
      S.entropy (classicalScheduleInitial d f) t.val :=
  scaledIndex_readout N r hr _ (classical_grid_exact S d f t.val)

theorem quantum_readout (S : LegalSchedule order) (r : ℕ) (hr : 0<r)
    (f : F→Bool) (t : EvaporationClock N) :
    (((quantum S r (t,f)).2.val : ℝ)/(r:ℝ))=
      S.entropy (quantumScheduleInitial f) t.val :=
  scaledIndex_readout N r hr _ (quantum_grid_exact S f t.val)

theorem classical_intrinsic_zero (S : LegalSchedule order) (r : ℕ)
    (μ : FiniteLaw (EvaporationClock N × ((D→Bool)×(F→Bool)))) :
    intrinsicDeficit μ (classical S r)
      (fun h => FiniteLaw.point (classical S r (scheduleMicroNext h)))=0 :=
  classical_schedule_intrinsic_zero S (scaledIndex N r) μ

theorem quantum_intrinsic_zero (S : LegalSchedule order) (r : ℕ)
    (μ : FiniteLaw (EvaporationClock N × (F→Bool))) :
    intrinsicDeficit μ (quantum S r)
      (fun h => FiniteLaw.point (quantum S r (scheduleMicroNext h)))=0 :=
  quantum_schedule_intrinsic_zero S (scaledIndex N r) μ

#print axioms scaledIndex_readout
#print axioms kernel_terminal
#print axioms classical_readout
#print axioms quantum_readout
#print axioms classical_intrinsic_zero
#print axioms quantum_intrinsic_zero
end SixBirdsBH.Prediction.GridMargins
