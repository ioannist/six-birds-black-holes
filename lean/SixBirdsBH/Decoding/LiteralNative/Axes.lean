import SixBirdsBH.Recovery.InputKernel.Source

noncomputable section
open scoped BigOperators Matrix Kronecker CharTwo ComplexOrder
namespace SixBirdsBH.Decoding.LiteralNative
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Recovery.InputKernel
variable {D F Z : Type} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

def suppliedPhysical (word : List (CliffordGate (ClassicalWires D F Z)))
    (b : Bool) (d : D) (s : BinaryLabel (ClassicalWires D F Z)) :=
  pauliAfter word (axisInput b d s)

def suppliedAccess (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (b : Bool) (d : D)
    (s : BinaryLabel (ClassicalWires D F Z)) := accessPauli A (suppliedPhysical word b d s)

theorem suppliedPhysical_hermitian (word : List (CliffordGate (ClassicalWires D F Z)))
    (b : Bool) (d : D) (s : BinaryLabel (ClassicalWires D F Z)) (hs:s∈blankLabels) :
    (suppliedPhysical word b d s).matrixᴴ=(suppliedPhysical word b d s).matrix := by
  unfold suppliedPhysical
  rw [←pauliAfter_matrix,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,axisInput_hermitian b d s hs]
  rw [Matrix.mul_assoc]

theorem suppliedAccess_hermitian (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (b : Bool) (d : D)
    (s : BinaryLabel (ClassicalWires D F Z)) (hs:s∈blankLabels)
    (hp:(suppliedPhysical word b d s).binary∈supportedOn A) :
    (suppliedAccess word A b d s).matrixᴴ=(suppliedAccess word A b d s).matrix := by
  have he := supported_pauli_matrix_return A _ hp
  have hh := congrArg (relocate (physicalSelectionChart A)) (suppliedPhysical_hermitian word b d s hs)
  rw [relocate_adjoint,he,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one] at hh
  exact tensor_identity_injective _ _ hh

theorem suppliedAccess_pairing (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (b b' : Bool) (d e : D)
    (s t : BinaryLabel (ClassicalWires D F Z)) (hs:s∈blankLabels) (ht:t∈blankLabels)
    (hp:(suppliedPhysical word b d s).binary∈supportedOn A) :
    labelPairing (suppliedAccess word A b d s).binary (suppliedAccess word A b' e t).binary=
      labelPairing (diaryAxis (F:=F) (Z:=Z) b d) (diaryAxis b' e) := by
  rw [suppliedAccess,suppliedAccess,pairing_accessPauli _ _ _ hp]
  unfold suppliedPhysical
  rw [←wordBinary_actual,←wordBinary_actual,wordBinary_pairing,
    axisInput_binary b d s hs,axisInput_binary b' e t ht]
  exact corrected_pairing _ _ _ _ (diaryAxis_blank_orthogonal b d)
    (diaryAxis_blank_orthogonal b' e) hs ht

theorem suppliedAccess_anticommute (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (d : D)
    (s t : BinaryLabel (ClassicalWires D F Z)) (hs:s∈blankLabels) (ht:t∈blankLabels)
    (hp:(suppliedPhysical word false d s).binary∈supportedOn A) :
    (suppliedAccess word A false d s).matrix*(suppliedAccess word A true d t).matrix=
      -((suppliedAccess word A true d t).matrix*(suppliedAccess word A false d s).matrix) := by
  apply pauli_pairing_one_anticommute
  rw [suppliedAccess_pairing word A false true d d s t hs ht hp]
  simp [diaryAxis,pairing_z_right,xLabel,Pi.single_apply]

variable {n : ℕ} {order : ClassicalWires D F Z≃Fin n}

theorem supplied_attached_matrix (S : LegalSchedule order) (c : EvaporationClock n)
    (b : Bool) (d : D) (s : BinaryLabel (ClassicalWires D F Z)) (hs:s∈blankLabels) :
    relocate (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F))
      (evolvedAttached (S.compiled c.val) (axisInput b d s)).matrix=
      (suppliedPhysical (S.compiled c.val) b d s).matrix ⊗ₖ
        tensorOnSum (registerPauli b d).matrix (1 : CMatrix (Basis F) _) := by
  have hr : rawPauli (axisInput b d s)=axisInput b d s := by
    apply Pauli.ext_labels
    · exact (axisInput_phase b d s).symm
    · intro w; rfl
    · intro w; rfl
  have he : ((inputDiaryPauli (axisInput b d s)).join
      (inputFormationPauli (axisInput b d s))).matrix=
      tensorOnSum (registerPauli b d).matrix (1 : CMatrix (Basis F) _) := by
    apply relocate_injective (sumBasisEquiv D F)
    rw [Pauli.join_matrix,axisInput_diary_return b d s hs,axisInput_formation_matrix b d s hs]
    simp only [tensorOnSum,relocate_inverse]
  rw [evolvedAttached,hr,Pauli.join_matrix,he]
  rfl

/-- Original full Ref/E_F relation from the actual supplied blank correction. -/
theorem supplied_full_source_left_fixed (S : LegalSchedule order) (c : EvaporationClock n)
    (b : Bool) (d : D) (s : BinaryLabel (ClassicalWires D F Z)) (hs:s∈blankLabels) :
    ((suppliedPhysical (S.compiled c.val) b d s).matrix ⊗ₖ
      tensorOnSum (registerPauli b d).matrix (1 : CMatrix (Basis F) _))*
      (S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) c.val).matrix=
      (S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) c.val).matrix := by
  have h := evolved_attached_source_left_fixed S c (axisInput b d s) (axisInput_blankX b d s hs)
  change relocate (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F))
    (evolvedAttached (S.compiled c.val) (axisInput b d s)).matrix*_=_ at h
  rwa [supplied_attached_matrix S c b d s hs] at h

theorem supplied_reference_access_left_fixed (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (b : Bool) (d : D)
    (s : BinaryLabel (ClassicalWires D F Z)) (hs:s∈blankLabels)
    (hp:(suppliedPhysical (S.compiled c.val) b d s).binary∈
      supportedOn (accessSet (order:=order) c J)) :
    ((registerPauli b d).matrix ⊗ₖ
      (suppliedAccess (S.compiled c.val) (accessSet (order:=order) c J) b d s).matrix)*
      (referenceAccess (coherentScheduleState S c J)).matrix=
      (referenceAccess (coherentScheduleState S c J)).matrix := by
  classical
  let A := accessSet (order:=order) c J
  have he := supported_pauli_matrix_return A _ hp
  have h := congrArg (relocate (coherentChart A)) (supplied_full_source_left_fixed S c b d s hs)
  rw [relocate_mul,physical_reference_access_matrix _ _ _ _ he] at h
  apply reference_access_left_fixed (coherentScheduleState S c J) _ _
  exact h

theorem supplied_classical_source_eigen (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (d : D)
    (s : BinaryLabel (ClassicalWires D F Z)) (hs:s∈blankLabels)
    (hp:(suppliedPhysical (S.compiled c.val) true d s).binary∈
      supportedOn (accessSet (order:=order) c J))
    (diary : D→Bool) (formation : F→Bool) :
    (suppliedAccess (S.compiled c.val) (accessSet (order:=order) c J) true d s).matrix*
      (classicalAccessDensity S c J diary formation).matrix=
      (if diary d then (-1 : ℂ) else 1) • (classicalAccessDensity S c J diary formation).matrix := by
  rw [classical_access_physical_return]
  exact access_pauli_left_eigen _ _ _ _ _ hp (axisInput_classical_eigen d s hs diary formation)

#print axioms suppliedPhysical_hermitian
#print axioms suppliedAccess_hermitian
#print axioms suppliedAccess_pairing
#print axioms suppliedAccess_anticommute
#print axioms supplied_attached_matrix
#print axioms supplied_full_source_left_fixed
#print axioms supplied_reference_access_left_fixed
#print axioms supplied_classical_source_eigen
end SixBirdsBH.Decoding.LiteralNative
