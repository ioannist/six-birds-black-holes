import SixBirdsBH.Decoding.PartialCut.SignedFrame
import SixBirdsBH.Decoding.BellReturn

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.PartialCut
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery

theorem bitValue_injective : Function.Injective bitValue := by
  intro a b h
  cases a <;> cases b <;> simp_all [bitValue]

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

def registerAxis (b : Bool) (d : D) : BinaryLabel D := if b then zLabel d else xLabel d
def registerPauli (b : Bool) (d : D) : Pauli D := labelPauli (registerAxis b d)

variable {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem inputLogical_diary_return (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :
    inputDiaryPauli (inputLogical S c J hs b d) = registerPauli b d := by
  have hc := logicalCorrection_mem S c J hs b d
  apply Pauli.ext_labels
  · rfl
  · intro e
    apply bitValue_injective
    change (inputLogical S c J hs b d).binary.1 (.inl e) = (registerPauli b d).binary.1 e
    rw [inputLogical_binary, registerPauli, labelPauli_binary]
    cases b <;> simp [diaryAxis,registerAxis,xLabel,zLabel,hc.1,Pi.single_apply]
  · intro e
    apply bitValue_injective
    change (inputLogical S c J hs b d).binary.2 (.inl e) = (registerPauli b d).binary.2 e
    rw [inputLogical_binary, registerPauli, labelPauli_binary]
    cases b <;> simp [diaryAxis,registerAxis,xLabel,zLabel,hc.2.1,Pi.single_apply]

theorem inputLogical_formation_trivial (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :
    (inputFormationPauli (inputLogical S c J hs b d)).TrivialBits := by
  have hc := logicalCorrection_mem S c J hs b d
  constructor
  · intro f
    apply (bitValue_zero _).mp
    change (inputLogical S c J hs b d).binary.1 (.inr (.inl f)) = 0
    rw [inputLogical_binary]
    cases b <;> simp [diaryAxis,xLabel,zLabel,hc.1,Pi.single_apply]
  · intro f
    apply (bitValue_zero _).mp
    change (inputLogical S c J hs b d).binary.2 (.inr (.inl f)) = 0
    rw [inputLogical_binary]
    cases b <;> simp [diaryAxis,xLabel,zLabel,hc.2.2,Pi.single_apply]

theorem inputLogical_formation_matrix (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :
    (inputFormationPauli (inputLogical S c J hs b d)).matrix =
      (1 : CMatrix (Basis F) (Basis F)) := by
  rw [Pauli.matrix_of_trivial _ (inputLogical_formation_trivial S c J hs b d)]
  simp [inputFormationPauli,phase]

/-- The attached Ref operator is the original +axis Pauli and E_F is truly
untouched; the physical factor retains the whole evolved signed phase. -/
theorem logical_attached_matrix (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :
    relocate (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F))
      (evolvedAttached (S.compiled c.val) (inputLogical S c J hs b d)).matrix =
      (physicalLogical S c J hs b d).matrix ⊗ₖ
        tensorOnSum (registerPauli b d).matrix (1 : CMatrix (Basis F) (Basis F)) := by
  have hr : rawPauli (inputLogical S c J hs b d) = inputLogical S c J hs b d := by
    apply Pauli.ext_labels
    · exact (inputLogical_phase S c J hs b d).symm
    · intro w; rfl
    · intro w; rfl
  have he : ((inputDiaryPauli (inputLogical S c J hs b d)).join
      (inputFormationPauli (inputLogical S c J hs b d))).matrix =
      tensorOnSum (registerPauli b d).matrix (1 : CMatrix (Basis F) (Basis F)) := by
    apply relocate_injective (sumBasisEquiv D F)
    rw [Pauli.join_matrix, inputLogical_diary_return, inputLogical_formation_matrix]
    simp only [tensorOnSum,relocate_inverse]
  rw [evolvedAttached,hr,Pauli.join_matrix,he]
  rfl

theorem physicalLogical_source_axis_left_fixed (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :
    ((physicalLogical S c J hs b d).matrix ⊗ₖ
      tensorOnSum (registerPauli b d).matrix (1 : CMatrix (Basis F) (Basis F))) *
      (S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) c.val).matrix =
      (S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) c.val).matrix := by
  have h := logical_original_source_left_fixed S c J hs b d
  change relocate (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F))
    (evolvedAttached (S.compiled c.val) (inputLogical S c J hs b d)).matrix * _ = _ at h
  rwa [logical_attached_matrix] at h

local instance sourceComplementDecEq (A : Finset (ClassicalWires D F Z)) :
    DecidableEq (Basis (Unselected A) × Basis F) := Classical.decEq _

theorem physical_reference_access_matrix (A : Finset (ClassicalWires D F Z))
    (U : CMatrix (Basis (ClassicalWires D F Z)) (Basis (ClassicalWires D F Z)))
    (R : CMatrix (Basis D) (Basis D))
    (V : CMatrix (Basis (Selected A)) (Basis (Selected A)))
    (hU : relocate (physicalSelectionChart A) U =
      V ⊗ₖ (1 : CMatrix (Basis (Unselected A)) (Basis (Unselected A)))) :
    relocate (coherentChart A) (U ⊗ₖ tensorOnSum R (1 : CMatrix (Basis F) (Basis F))) =
      R ⊗ₖ (V ⊗ₖ (1 : CMatrix (Basis (Unselected A) × Basis F) (Basis (Unselected A) × Basis F))) := by
  classical
  ext ⟨r,a,b,f⟩ ⟨s,a',b',f'⟩
  have he := congrArg (fun M => M (a,b) (a',b')) hU
  change U ((physicalSelectionChart A).symm (a,b)) ((physicalSelectionChart A).symm (a',b')) =
    V a a' * (if b=b' then 1 else 0) at he
  have ht : tensorOnSum R (1 : CMatrix (Basis F) (Basis F)) (Sum.elim r f) (Sum.elim s f') =
      R r s * (if f=f' then 1 else 0) := by rfl
  change U ((physicalSelectionChart A).symm (a,b)) ((physicalSelectionChart A).symm (a',b')) *
    tensorOnSum R (1 : CMatrix (Basis F) (Basis F)) (Sum.elim r f) (Sum.elim s f') =
    R r s * (V a a' * (if (b,f)=(b',f') then 1 else 0))
  rw [he,ht]
  by_cases hb : b=b' <;> by_cases hf : f=f' <;> simp [hb,hf] <;> ring

section ReferenceTrace
variable {I A C : Type*} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

theorem reference_access_left_fixed (ρ : Density (I × (A × C)))
    (R : CMatrix I I) (V : CMatrix A A)
    (h : (R ⊗ₖ (V ⊗ₖ (1 : CMatrix C C))) * ρ.matrix = ρ.matrix) :
    (R ⊗ₖ V) * (referenceAccess ρ).matrix = (referenceAccess ρ).matrix := by
  have he : relocate (Equiv.prodAssoc I A C).symm (R ⊗ₖ (V ⊗ₖ (1 : CMatrix C C))) =
      (R ⊗ₖ V) ⊗ₖ (1 : CMatrix C C) := by
    ext ⟨⟨r,a⟩,c⟩ ⟨⟨s,b⟩,d⟩
    simp [relocate,Matrix.kronecker_apply,mul_assoc]
  have ht := congrArg (fun M => partialTraceRight (relocate (Equiv.prodAssoc I A C).symm M)) h
  change partialTraceRight (relocate (Equiv.prodAssoc I A C).symm
    ((R ⊗ₖ (V ⊗ₖ (1 : CMatrix C C))) * ρ.matrix)) =
      partialTraceRight (relocate (Equiv.prodAssoc I A C).symm ρ.matrix) at ht
  rw [relocate_mul,he,SixBirdsBH.Decoding.BellReturn.partialTrace_left_mul] at ht
  exact ht

end ReferenceTrace

/-- Exact original Ref/access +1 generator relation. This is the actual
source interface consumed by a paid-ancilla native Clifford decoder. -/
theorem radiationLogical_source_left_fixed (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :
    ((registerPauli b d).matrix ⊗ₖ (radiationLogical S c J hs b d).matrix) *
      (referenceAccess (coherentScheduleState S c J)).matrix =
        (referenceAccess (coherentScheduleState S c J)).matrix := by
  classical
  have hp := supported_pauli_matrix_return _ _ (physicalLogical_supported S c J hs b d)
  have h := congrArg (relocate (coherentChart (accessSet (order:=order) c J)))
    (physicalLogical_source_axis_left_fixed S c J hs b d)
  rw [relocate_mul,physical_reference_access_matrix _ _ _ _ hp] at h
  apply reference_access_left_fixed (coherentScheduleState S c J) _ _
  exact h

end SixBirdsBH.Decoding.PartialCut

#print axioms SixBirdsBH.Decoding.PartialCut.inputLogical_diary_return
#print axioms SixBirdsBH.Decoding.PartialCut.inputLogical_formation_matrix
#print axioms SixBirdsBH.Decoding.PartialCut.physicalLogical_source_axis_left_fixed
#print axioms SixBirdsBH.Decoding.PartialCut.radiationLogical_source_left_fixed
