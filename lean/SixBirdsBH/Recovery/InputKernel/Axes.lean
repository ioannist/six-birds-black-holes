import SixBirdsBH.Recovery.InputKernel.Criterion
import SixBirdsBH.Decoding.PartialCut.SourceFrameReturn

/-! UNCHECKED until focused receipt. Literal signed axes chosen from earned
cleanability, with ONLY blank-Z corrections and no success-indexed selector. -/
noncomputable section
open scoped BigOperators Matrix Kronecker CharTwo ComplexOrder
namespace SixBirdsBH.Recovery.InputKernel
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut
variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

def axisInput (b : Bool) (d : D) (s : BinaryLabel (ClassicalWires D F Z)) :=
  (labelPauli (diaryAxis (F:=F) (Z:=Z) b d)).multiply (blankPauli s)

theorem axisInput_binary (b : Bool) (d : D) (s : BinaryLabel (ClassicalWires D F Z))
    (hs:s∈blankLabels) : (axisInput b d s).binary=diaryAxis b d+s := by
  rw [axisInput,Pauli.binary_multiply,labelPauli_binary,blankPauli_binary s hs]

theorem axisInput_phase (b : Bool) (d : D) (s : BinaryLabel (ClassicalWires D F Z)) :
    (axisInput b d s).phaseIndex=0 := by
  apply Fin.ext
  simp [axisInput,labelPauli,blankPauli,zPauli,Pauli.multiply]

theorem axisInput_no_overlap (b : Bool) (d : D) (s : BinaryLabel (ClassicalWires D F Z))
    (hs:s∈blankLabels) : ∀w,((axisInput b d s).x w && (axisInput b d s).z w)=false := by
  intro w
  have hm : bitValue ((axisInput b d s).x w)*bitValue ((axisInput b d s).z w)=0 := by
    change (axisInput b d s).binary.1 w*(axisInput b d s).binary.2 w=0
    simp only [axisInput_binary b d s hs]
    rcases w with dw | fw | zw <;> cases b <;>
      simp [diaryAxis,xLabel,zLabel,hs.1,hs.2.1,hs.2.2,Pi.single_apply]
  cases hx:(axisInput b d s).x w <;> cases hz:(axisInput b d s).z w <;> simp_all [bitValue]

theorem axisInput_hermitian (b : Bool) (d : D) (s : BinaryLabel (ClassicalWires D F Z))
    (hs:s∈blankLabels) : (axisInput b d s).matrixᴴ=(axisInput b d s).matrix :=
  pauli_no_overlap_hermitian _ (axisInput_phase b d s) (axisInput_no_overlap b d s hs)

theorem axisInput_blankX (b : Bool) (d : D) (s : BinaryLabel (ClassicalWires D F Z))
    (hs:s∈blankLabels) : ∀z : Z,(axisInput b d s).x (.inr (.inr z))=false := by
  intro z
  apply (bitValue_zero _).mp
  change (axisInput b d s).binary.1 (.inr (.inr z))=0
  rw [axisInput_binary b d s hs]
  cases b <;> simp [diaryAxis,xLabel,zLabel,hs.1,Pi.single_apply]

/-- The attached original reference operator is the actual +diary axis. -/
theorem axisInput_diary_return (b : Bool) (d : D) (s : BinaryLabel (ClassicalWires D F Z))
    (hs:s∈blankLabels) : inputDiaryPauli (axisInput b d s)=registerPauli b d := by
  apply Pauli.ext_labels
  · rfl
  · intro e
    apply bitValue_injective
    change (axisInput b d s).binary.1 (.inl e)=(registerPauli b d).binary.1 e
    rw [axisInput_binary b d s hs,registerPauli,labelPauli_binary]
    cases b <;> simp [diaryAxis,registerAxis,xLabel,zLabel,hs.1,Pi.single_apply]
  · intro e
    apply bitValue_injective
    change (axisInput b d s).binary.2 (.inl e)=(registerPauli b d).binary.2 e
    rw [axisInput_binary b d s hs,registerPauli,labelPauli_binary]
    cases b <;> simp [diaryAxis,registerAxis,xLabel,zLabel,hs.2.1,Pi.single_apply]

theorem axisInput_formation_trivial (b : Bool) (d : D)
    (s : BinaryLabel (ClassicalWires D F Z)) (hs:s∈blankLabels) :
    (inputFormationPauli (axisInput b d s)).TrivialBits := by
  constructor
  · intro f
    apply (bitValue_zero _).mp
    change (axisInput b d s).binary.1 (.inr (.inl f))=0
    rw [axisInput_binary b d s hs]
    cases b <;> simp [diaryAxis,xLabel,zLabel,hs.1,Pi.single_apply]
  · intro f
    apply (bitValue_zero _).mp
    change (axisInput b d s).binary.2 (.inr (.inl f))=0
    rw [axisInput_binary b d s hs]
    cases b <;> simp [diaryAxis,xLabel,zLabel,hs.2.2,Pi.single_apply]

theorem axisInput_formation_matrix (b : Bool) (d : D)
    (s : BinaryLabel (ClassicalWires D F Z)) (hs:s∈blankLabels) :
    (inputFormationPauli (axisInput b d s)).matrix=(1 : CMatrix (Basis F) _) := by
  rw [Pauli.matrix_of_trivial _ (axisInput_formation_trivial b d s hs)]
  simp [inputFormationPauli,phase]

variable (word : List (CliffordGate (ClassicalWires D F Z)))
  (A : Finset (ClassicalWires D F Z))

def axisCorrection (b : Bool) (d : D)
    (hc:diaryAxis (F:=F) (Z:=Z) b d∈inputAccess word A ⊔ blankLabels) :=
  Classical.choose (signed_cleaning_witness word A _ hc)

theorem axisCorrection_mem (b : Bool) (d : D)
    (hc:diaryAxis (F:=F) (Z:=Z) b d∈inputAccess word A ⊔ blankLabels) :
    axisCorrection word A b d hc∈(blankLabels (D:=D) (F:=F) (Z:=Z)) :=
  (Classical.choose_spec (signed_cleaning_witness word A _ hc)).1

def axisPhysical (b : Bool) (d : D)
    (hc:diaryAxis (F:=F) (Z:=Z) b d∈inputAccess word A ⊔ blankLabels) :=
  pauliAfter word (axisInput b d (axisCorrection word A b d hc))

def axisAccess (b : Bool) (d : D)
    (hc:diaryAxis (F:=F) (Z:=Z) b d∈inputAccess word A ⊔ blankLabels) :=
  accessPauli A (axisPhysical word A b d hc)

theorem axisPhysical_supported (b : Bool) (d : D)
    (hc:diaryAxis (F:=F) (Z:=Z) b d∈inputAccess word A ⊔ blankLabels) :
    (axisPhysical word A b d hc).binary∈supportedOn A :=
  (Classical.choose_spec (signed_cleaning_witness word A _ hc)).2

theorem axisAccess_pairing (b b' : Bool) (d e : D)
    (hc:diaryAxis (F:=F) (Z:=Z) b d∈inputAccess word A ⊔ blankLabels)
    (hc':diaryAxis (F:=F) (Z:=Z) b' e∈inputAccess word A ⊔ blankLabels) :
    labelPairing (axisAccess word A b d hc).binary (axisAccess word A b' e hc').binary=
      labelPairing (diaryAxis (F:=F) (Z:=Z) b d) (diaryAxis b' e) := by
  rw [axisAccess,axisAccess,pairing_accessPauli _ _ _ (axisPhysical_supported word A b d hc)]
  unfold axisPhysical
  rw [←wordBinary_actual,←wordBinary_actual,wordBinary_pairing,
    axisInput_binary _ _ _ (axisCorrection_mem word A b d hc),
    axisInput_binary _ _ _ (axisCorrection_mem word A b' e hc')]
  exact corrected_pairing _ _ _ _ (diaryAxis_blank_orthogonal b d)
    (diaryAxis_blank_orthogonal b' e) (axisCorrection_mem word A b d hc)
    (axisCorrection_mem word A b' e hc')

theorem axisPhysical_hermitian (b : Bool) (d : D)
    (hc:diaryAxis (F:=F) (Z:=Z) b d∈inputAccess word A ⊔ blankLabels) :
    (axisPhysical word A b d hc).matrixᴴ=(axisPhysical word A b d hc).matrix := by
  unfold axisPhysical
  rw [←pauliAfter_matrix,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,axisInput_hermitian _ _ _ (axisCorrection_mem word A b d hc)]
  rw [Matrix.mul_assoc]

theorem axisAccess_hermitian (b : Bool) (d : D)
    (hc:diaryAxis (F:=F) (Z:=Z) b d∈inputAccess word A ⊔ blankLabels) :
    (axisAccess word A b d hc).matrixᴴ=(axisAccess word A b d hc).matrix := by
  have hp := supported_pauli_matrix_return A _ (axisPhysical_supported word A b d hc)
  have hh := congrArg (relocate (physicalSelectionChart A)) (axisPhysical_hermitian word A b d hc)
  rw [relocate_adjoint,hp,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one] at hh
  exact tensor_identity_injective _ _ hh

#print axioms axisInput_binary
#print axioms axisInput_phase
#print axioms axisInput_hermitian
#print axioms axisInput_blankX
#print axioms axisInput_diary_return
#print axioms axisInput_formation_matrix
#print axioms axisCorrection_mem
#print axioms axisPhysical_supported
#print axioms axisAccess_pairing
#print axioms axisAccess_hermitian
end SixBirdsBH.Recovery.InputKernel
