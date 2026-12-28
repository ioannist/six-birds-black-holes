import SixBirdsBH.Recovery.InputKernel.Return

/-! Finite coordinate checks for literal local proof exports. No held-out
member, comparison-family factory or reserved control is instantiated here.
The Boolean expressions are intended for kernel-checked finite certificates;
no compiled evaluator, matrix-field oracle or supplied success is assumed. -/
noncomputable section
namespace SixBirdsBH.Recovery.InputKernel.Decision
open SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Recovery.InputKernel SixBirdsBH.Decoding.PartialCut
set_option maxHeartbeats 1800000
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

/-- Bad input candidates preserve only original blank zeros and have ZERO
output coordinates ON the accessible subsystem. Formation Z is unrestricted. -/
def coordinateKernel (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z))
    (v : BinaryLabel (ClassicalWires D F Z)) : Prop :=
  (∀ z : Z, v.1 (.inr (.inr z))=0) ∧
    ∀ w∈A, (wordBinary word v).1 w=0 ∧ (wordBinary word v).2 w=0

instance coordinateKernelDecidable (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (v : BinaryLabel (ClassicalWires D F Z)) :
    Decidable (coordinateKernel word A v) := by
  unfold coordinateKernel
  infer_instance

theorem coordinateKernel_iff (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (v : BinaryLabel (ClassicalWires D F Z)) :
    coordinateKernel word A v ↔ v∈recoveryKernel word A := by
  constructor
  · rintro ⟨hb,ha⟩
    exact ⟨ha,(blank_orthogonal_iff v).mpr hb⟩
  · rintro ⟨ha,hb⟩
    exact ⟨(blank_orthogonal_iff v).mp hb,ha⟩

def checkNoBadC (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) : Bool :=
  decide (∀ v : BinaryLabel (ClassicalWires D F Z),
    coordinateKernel word A v → ∀ d : D,v.1 (.inl d)=0)

def checkNoBadQ (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) : Bool :=
  decide (∀ v : BinaryLabel (ClassicalWires D F Z),
    coordinateKernel word A v → ∀ d : D,v.1 (.inl d)=0 ∧ v.2 (.inl d)=0)

theorem checkNoBadC_true (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) : checkNoBadC word A=true ↔ NoBadC word A := by
  simp only [checkNoBadC,decide_eq_true_eq,NoBadC,← coordinateKernel_iff]

theorem checkNoBadQ_true (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) : checkNoBadQ word A=true ↔ NoBadQ word A := by
  simp only [checkNoBadQ,decide_eq_true_eq,NoBadQ,← coordinateKernel_iff]

theorem checkNoBadC_false (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) : checkNoBadC word A=false ↔ ¬NoBadC word A := by
  rw [← checkNoBadC_true word A]
  cases checkNoBadC word A <;> simp

theorem checkNoBadQ_false (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) : checkNoBadQ word A=false ↔ ¬NoBadQ word A := by
  rw [← checkNoBadQ_true word A]
  cases checkNoBadQ word A <;> simp

variable {n : ℕ} {order : ClassicalWires D F Z≃Fin n}

theorem original_classical_check_iff (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    checkNoBadC (S.compiled c.val) (accessSet (order:=order) c J)=true ↔ ClassicalSuccess S c J :=
  (checkNoBadC_true _ _).trans (noBadC_iff_classical_success S c J)

theorem original_coherent_check_iff (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    checkNoBadQ (S.compiled c.val) (accessSet (order:=order) c J)=true ↔ CoherentSuccess S c J :=
  (checkNoBadQ_true _ _).trans (noBadQ_iff_coherent_success S c J)

/-- A successful actual subset plus ALL smaller legal exclusions determines
the original semantic minimum. A printed number is not a premise. -/
theorem original_classical_minimum (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hJ : LegalInterior (order:=order) c J)
    (hyes : checkNoBadC (S.compiled c.val) (accessSet (order:=order) c J)=true)
    (hno : ∀ K : Finset (ClassicalWires D F Z), LegalInterior (order:=order) c K →
      K.card<J.card → checkNoBadC (S.compiled c.val) (accessSet (order:=order) c K)=false) :
    descriptiveBudget S c=J.card ∧ operationalBudget S c=J.card := by
  have hs := (original_classical_check_iff S c J).mp hyes
  have upper := descriptiveBudget_le S c ⟨J,hJ,rfl,hs⟩
  have lower : J.card≤descriptiveBudget S c := by
    by_contra h
    obtain ⟨K,hK,hcard,hgood⟩ := descriptiveBudget_spec S c
    have bad := hno K hK (by omega)
    have good := (original_classical_check_iff S c K).mpr hgood
    rw [good] at bad
    contradiction
  have eq := Nat.le_antisymm upper lower
  exact ⟨eq,(classical_budgets_equal S c).symm.trans eq⟩

theorem original_coherent_minimum (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hJ : LegalInterior (order:=order) c J)
    (hyes : checkNoBadQ (S.compiled c.val) (accessSet (order:=order) c J)=true)
    (hno : ∀ K : Finset (ClassicalWires D F Z), LegalInterior (order:=order) c K →
      K.card<J.card → checkNoBadQ (S.compiled c.val) (accessSet (order:=order) c K)=false) :
    coherentBudget S c=J.card := by
  have hs := (original_coherent_check_iff S c J).mp hyes
  have upper := coherentBudget_le S c ⟨J,hJ,rfl,hs⟩
  have lower : J.card≤coherentBudget S c := by
    by_contra h
    obtain ⟨K,hK,hcard,hgood⟩ := coherentBudget_spec S c
    have bad := hno K hK (by omega)
    have good := (original_coherent_check_iff S c K).mpr hgood
    rw [good] at bad
    contradiction
  exact Nat.le_antisymm upper lower

/-- Public one-wire kernel-reduction controls, outside reserved evaluation
families. These test the real finite decision expressions, not their labels. -/
theorem public_one_diary_full_check :
    checkNoBadC ([] : List (CliffordGate (ClassicalWires (Fin 1) (Fin 0) (Fin 0))))
      Finset.univ=true := by decide

theorem public_one_diary_empty_check :
    checkNoBadQ ([] : List (CliffordGate (ClassicalWires (Fin 1) (Fin 0) (Fin 0))))
      ∅=false := by decide

end SixBirdsBH.Recovery.InputKernel.Decision
#print axioms SixBirdsBH.Recovery.InputKernel.Decision.coordinateKernel_iff
#print axioms SixBirdsBH.Recovery.InputKernel.Decision.checkNoBadC_true
#print axioms SixBirdsBH.Recovery.InputKernel.Decision.checkNoBadQ_true
#print axioms SixBirdsBH.Recovery.InputKernel.Decision.checkNoBadC_false
#print axioms SixBirdsBH.Recovery.InputKernel.Decision.checkNoBadQ_false
#print axioms SixBirdsBH.Recovery.InputKernel.Decision.original_classical_check_iff
#print axioms SixBirdsBH.Recovery.InputKernel.Decision.original_coherent_check_iff
#print axioms SixBirdsBH.Recovery.InputKernel.Decision.original_classical_minimum
#print axioms SixBirdsBH.Recovery.InputKernel.Decision.original_coherent_minimum
#print axioms SixBirdsBH.Recovery.InputKernel.Decision.public_one_diary_full_check
#print axioms SixBirdsBH.Recovery.InputKernel.Decision.public_one_diary_empty_check
