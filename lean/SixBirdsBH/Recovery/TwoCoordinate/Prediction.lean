import SixBirdsBH.Prediction.ScheduleCatalogs
import SixBirdsBH.Foundation.ClockLaw

/-! Original B.4: law replacement changes no observation fibers. The chosen
memory register is literally Unit. Loss claims concern each declared prior;
recovery/nonfactorization claims in later leaves concern the full catalogue. -/
noncomputable section
open scoped BigOperators ENNReal Matrix
namespace SixBirdsBH.Recovery.TwoCoordinate
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Information

section Fibers
variable {X Y T : Type*}

def unitMemory (q : X → Y) (x : X) : Y × Unit := (q x,())

theorem unitMemory_fibers (q : X → Y) (x y : X) :
    unitMemory q x=unitMemory q y ↔ q x=q y := by
  simp [unitMemory]

def lawAdvice [Fintype Y] (q : X → Y) (K : Y → FiniteLaw Y) (x : X) :
    Y × FiniteLaw Y := (q x,K (q x))

theorem lawAdvice_fibers [Fintype Y] (q : X → Y) (K : Y → FiniteLaw Y) (x y : X) :
    lawAdvice q K x=lawAdvice q K y ↔ q x=q y := by
  constructor
  · exact congrArg Prod.fst
  · intro he
    simp [lawAdvice,he]

theorem lawAdvice_fiber_constancy [Fintype Y] (q : X → Y) (K : Y → FiniteLaw Y) (read : X → T) :
    (∀ x y,lawAdvice q K x=lawAdvice q K y → read x=read y) ↔
      (∀ x y,q x=q y → read x=read y) := by
  constructor
  · intro h x y he
    exact h x y ((lawAdvice_fibers q K x y).mpr he)
  · intro h x y he
    exact h x y ((lawAdvice_fibers q K x y).mp he)

theorem unitMemory_alphabet [Fintype Y] :
    Fintype.card Unit=1 ∧ Nat.log2 (Fintype.card Unit)=0 ∧
      Fintype.card (Y × Unit)=Fintype.card Y := by
  simp
  decide

end Fibers

section Loss
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

theorem unitMemory_loss (μ : FiniteLaw X) (q : X → Y) (P : X → FiniteLaw Y)
    (K : Y → FiniteLaw Y) :
    predictiveLoss μ (unitMemory q) P (fun y => K y.1)=predictiveLoss μ q P K := rfl

end Loss

variable {D F Z A : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

abbrev ClassicalLabel (D F : Type*) := (D → Bool) × (F → Bool)

def classicalObservationAt (S : LegalSchedule order) (rounding : ℝ → A)
    (c : EvaporationClock n) (l : ClassicalLabel D F) := classicalScheduleObservation S rounding (c,l)
def quantumObservationAt (S : LegalSchedule order) (rounding : ℝ → A)
    (c : EvaporationClock n) (f : F → Bool) := quantumScheduleObservation S rounding (c,f)

theorem classicalObservationAt_constant (S : LegalSchedule order) (rounding : ℝ → A)
    (c : EvaporationClock n) (l l' : ClassicalLabel D F) :
    classicalObservationAt S rounding c l=classicalObservationAt S rounding c l' := by
  apply Prod.ext
  · rfl
  · exact congrArg rounding (classical_schedule_catalog_entropy S l.1 l'.1 l.2 l'.2 c.val)

theorem quantumObservationAt_constant (S : LegalSchedule order) (rounding : ℝ → A)
    (c : EvaporationClock n) (f f' : F → Bool) :
    quantumObservationAt S rounding c f=quantumObservationAt S rounding c f' := by
  apply Prod.ext
  · rfl
  · exact congrArg rounding (quantum_schedule_catalog_entropy S f f' c.val)

def classicalAdvice (S : LegalSchedule order) (rounding : ℝ → A) (c : EvaporationClock n)
    (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A)) :=
  lawAdvice (classicalObservationAt S rounding c) K

def quantumAdvice (S : LegalSchedule order) (rounding : ℝ → A) (c : EvaporationClock n)
    (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A)) :=
  lawAdvice (quantumObservationAt S rounding c) K

theorem classicalAdvice_constant (S : LegalSchedule order) (rounding : ℝ → A)
    (c : EvaporationClock n) (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A))
    (l l' : ClassicalLabel D F) : classicalAdvice S rounding c K l=classicalAdvice S rounding c K l' :=
  (lawAdvice_fibers _ _ _ _).mpr (classicalObservationAt_constant S rounding c l l')

theorem quantumAdvice_constant (S : LegalSchedule order) (rounding : ℝ → A)
    (c : EvaporationClock n) (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A))
    (f f' : F → Bool) : quantumAdvice S rounding c K f=quantumAdvice S rounding c K f' :=
  (lawAdvice_fibers _ _ _ _).mpr (quantumObservationAt_constant S rounding c f f')

/-- The actual original microkernel and the unchanged clock/entropy lens.
A Unit observation memory attains the true-kernel lower bound, namely zero. -/
theorem classical_zero_memory_law_minimum (S : LegalSchedule order) (rounding : ℝ → A)
    (μ : FiniteLaw (EvaporationClock n × ClassicalLabel D F)) :
    let q := classicalScheduleObservation S rounding
    let P := fun h => (scheduleMicroKernel h).push q
    let Kstar := classicalScheduleTrueKernel S rounding
    predictiveLoss μ q P Kstar=0 ∧
      (∀ K,predictiveLoss μ q P Kstar≤predictiveLoss μ q P K) ∧
      predictiveLoss μ (unitMemory q) P (fun y => Kstar y.1)=0 ∧
      (∀ x y,unitMemory q x=unitMemory q y ↔ q x=q y) := by
  dsimp only
  have hz := classical_schedule_native_loss_zero S rounding μ
  refine ⟨hz,?_,?_,unitMemory_fibers _⟩
  · intro K
    rw [hz]
    exact zero_le _
  · rw [unitMemory_loss]
    exact hz

theorem quantum_zero_memory_law_minimum (S : LegalSchedule order) (rounding : ℝ → A)
    (μ : FiniteLaw (EvaporationClock n × (F → Bool))) :
    let q := quantumScheduleObservation S rounding
    let P := fun h => (scheduleMicroKernel h).push q
    let Kstar := quantumScheduleTrueKernel S rounding
    predictiveLoss μ q P Kstar=0 ∧
      (∀ K,predictiveLoss μ q P Kstar≤predictiveLoss μ q P K) ∧
      predictiveLoss μ (unitMemory q) P (fun y => Kstar y.1)=0 ∧
      (∀ x y,unitMemory q x=unitMemory q y ↔ q x=q y) := by
  dsimp only
  have hz := quantum_schedule_native_loss_zero S rounding μ
  refine ⟨hz,?_,?_,unitMemory_fibers _⟩
  · intro K
    rw [hz]
    exact zero_le _
  · rw [unitMemory_loss]
    exact hz

end SixBirdsBH.Recovery.TwoCoordinate
#print axioms SixBirdsBH.Recovery.TwoCoordinate.lawAdvice_fiber_constancy
#print axioms SixBirdsBH.Recovery.TwoCoordinate.unitMemory_alphabet
#print axioms SixBirdsBH.Recovery.TwoCoordinate.classicalAdvice_constant
#print axioms SixBirdsBH.Recovery.TwoCoordinate.quantumAdvice_constant
#print axioms SixBirdsBH.Recovery.TwoCoordinate.classical_zero_memory_law_minimum
#print axioms SixBirdsBH.Recovery.TwoCoordinate.quantum_zero_memory_law_minimum
