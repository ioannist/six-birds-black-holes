import SixBirdsBH.Recovery.InputKernel.Frame
import SixBirdsBH.Decoding.PartialCut.ClassicalFrame

/-! UNCHECKED until focused receipt. Actual +1 reference/source return with
E_F retained, and actual classical diary eigenvalues for EVERY unknown f. -/
noncomputable section
open scoped BigOperators Matrix Kronecker CharTwo ComplexOrder
namespace SixBirdsBH.Recovery.InputKernel
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z≃Fin n}

/-- Exact attached Ref is +X/+Z and E_F is IDENTITY, while the actual evolved
physical Pauli retains its signed phase. No recovery predicate is a premise. -/
theorem axis_attached_matrix (S : LegalSchedule order) (c : EvaporationClock n)
    (A : Finset (ClassicalWires D F Z)) (b : Bool) (d : D)
    (hc:diaryAxis (F:=F) (Z:=Z) b d∈inputAccess (S.compiled c.val) A ⊔ blankLabels) :
    relocate (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F))
      (evolvedAttached (S.compiled c.val)
        (axisInput b d (axisCorrection (S.compiled c.val) A b d hc))).matrix=
      (axisPhysical (S.compiled c.val) A b d hc).matrix ⊗ₖ
        tensorOnSum (registerPauli b d).matrix (1 : CMatrix (Basis F) _) := by
  let s := axisCorrection (S.compiled c.val) A b d hc
  have hs : s∈(blankLabels (D:=D) (F:=F) (Z:=Z)) := axisCorrection_mem _ _ _ _ hc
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
  change relocate (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F))
    (evolvedAttached (S.compiled c.val) (axisInput b d s)).matrix=_
  rw [evolvedAttached,hr,Pauli.join_matrix,he]
  rfl

theorem axis_full_source_left_fixed (S : LegalSchedule order) (c : EvaporationClock n)
    (A : Finset (ClassicalWires D F Z)) (b : Bool) (d : D)
    (hc:diaryAxis (F:=F) (Z:=Z) b d∈inputAccess (S.compiled c.val) A ⊔ blankLabels) :
    ((axisPhysical (S.compiled c.val) A b d hc).matrix ⊗ₖ
      tensorOnSum (registerPauli b d).matrix (1 : CMatrix (Basis F) _))*
      (S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) c.val).matrix=
      (S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) c.val).matrix := by
  have h := evolved_attached_source_left_fixed S c
    (axisInput b d (axisCorrection (S.compiled c.val) A b d hc))
    (axisInput_blankX b d _ (axisCorrection_mem _ _ _ _ hc))
  change relocate (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F))
    (evolvedAttached (S.compiled c.val)
      (axisInput b d (axisCorrection (S.compiled c.val) A b d hc))).matrix*_=_ at h
  rwa [axis_attached_matrix] at h

/-- The actual source frame +1 LEFT-FIXING, traced only after keeping the
whole Ref/E_F original formation-purified relation above. -/
theorem noBadQ_original_source_left_fixed (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hQ:NoBadQ (S.compiled c.val) (accessSet (order:=order) c J)) (b : Bool) (d : D) :
    ((registerPauli b d).matrix ⊗ₖ
      (quantumAxis (S.compiled c.val) (accessSet (order:=order) c J) hQ b d).matrix)*
      (referenceAccess (coherentScheduleState S c J)).matrix=
      (referenceAccess (coherentScheduleState S c J)).matrix := by
  classical
  let A := accessSet (order:=order) c J
  let hc := noBadQ_axis_cleanable (S.compiled c.val) A hQ b d
  have hp := supported_pauli_matrix_return A _ (axisPhysical_supported (S.compiled c.val) A b d hc)
  have h := congrArg (relocate (coherentChart A)) (axis_full_source_left_fixed S c A b d hc)
  rw [relocate_mul,physical_reference_access_matrix _ _ _ _ hp] at h
  apply reference_access_left_fixed (coherentScheduleState S c J) _ _
  exact h

/-- Classical initial corrected Z is a real physical all-Z product. -/
theorem axisInput_Z_x_zero (d : D) (s : BinaryLabel (ClassicalWires D F Z))
    (hs:s∈blankLabels) : ∀w,(axisInput true d s).x w=false := by
  intro w
  apply (bitValue_zero _).mp
  change (axisInput true d s).binary.1 w=0
  rw [axisInput_binary true d s hs]
  simp [diaryAxis,zLabel,hs.1]

theorem axisInput_Z_zero_left (d : D) (s : BinaryLabel (ClassicalWires D F Z))
    (hs:s∈blankLabels) :
    (axisInput true d s).matrix*(basisState (zeroWord (ClassicalWires D F Z))).matrix=
      (basisState (zeroWord (ClassicalWires D F Z))).matrix := by
  have he : axisInput true d s=zPauli (axisInput true d s).z := by
    apply Pauli.ext_labels
    · exact axisInput_phase true d s
    · exact axisInput_Z_x_zero d s hs
    · intro w; rfl
  rw [congrArg Pauli.matrix he]
  exact zPauli_zero_left _

theorem axisInput_Z_flip_pairing (d : D) (s : BinaryLabel (ClassicalWires D F Z))
    (hs:s∈blankLabels) (diary : D→Bool) (formation : F→Bool) :
    labelPairing (axisInput true d s).binary
      (flipPauli (classicalFlags (Z:=Z) diary formation)).binary=bitValue (diary d) := by
  have hf : (flipPauli (classicalFlags (Z:=Z) diary formation)).binary∈
      labelPairing.orthogonal (blankLabels (D:=D) (F:=F) (Z:=Z)) := by
    rw [blank_orthogonal_iff]
    intro z
    simp [flipPauli,Pauli.binary,classicalFlags,bitValue]
  have hz := hf s hs
  rw [axisInput_binary true d s hs,map_add,LinearMap.add_apply,hz,add_zero,pairing_symm,diaryAxis,if_pos rfl,pairing_z_right]
  rfl

theorem axisInput_classical_eigen (d : D) (s : BinaryLabel (ClassicalWires D F Z))
    (hs:s∈blankLabels) (diary : D→Bool) (formation : F→Bool) :
    (axisInput true d s).matrix*(classicalConditioned (Z:=Z) diary formation).matrix=
      (if diary d then (-1 : ℂ) else 1) • (classicalConditioned (Z:=Z) diary formation).matrix := by
  let Q := axisInput true d s
  let P := flipPauli (classicalFlags (Z:=Z) diary formation)
  let ρ := basisState (zeroWord (ClassicalWires D F Z))
  have hz : Q.matrix*ρ.matrix=ρ.matrix := axisInput_Z_zero_left d s hs
  have hρ : P.matrix*ρ.matrix*P.matrixᴴ=(classicalConditioned (Z:=Z) diary formation).matrix :=
    congrArg Density.matrix (classicalConditioned_frame diary formation)
  rw [←hρ]
  cases hd:diary d with
  | false =>
    have hc : Q.matrix*P.matrix=P.matrix*Q.matrix := pauli_pairing_zero_commute Q P (by
      change labelPairing (axisInput true d s).binary (flipPauli (classicalFlags diary formation)).binary=0
      rw [axisInput_Z_flip_pairing d s hs,hd]; rfl)
    simp only [Bool.false_eq_true,if_false,one_smul]
    calc
      _=(Q.matrix*P.matrix)*ρ.matrix*P.matrixᴴ := by simp only [Q,Matrix.mul_assoc]
      _=(P.matrix*Q.matrix)*ρ.matrix*P.matrixᴴ := by rw [hc]
      _=P.matrix*(Q.matrix*ρ.matrix)*P.matrixᴴ := by simp only [Matrix.mul_assoc]
      _=_ := by rw [hz]
  | true =>
    have hc : Q.matrix*P.matrix=-(P.matrix*Q.matrix) := pauli_pairing_one_anticommute Q P (by
      change labelPairing (axisInput true d s).binary (flipPauli (classicalFlags diary formation)).binary=1
      rw [axisInput_Z_flip_pairing d s hs,hd]; rfl)
    simp only [if_true,neg_one_smul]
    calc
      _=(Q.matrix*P.matrix)*ρ.matrix*P.matrixᴴ := by simp only [Q,Matrix.mul_assoc]
      _=-((P.matrix*Q.matrix)*ρ.matrix*P.matrixᴴ) := by rw [hc]; simp only [neg_mul]
      _=-(P.matrix*(Q.matrix*ρ.matrix)*P.matrixᴴ) := by simp only [Matrix.mul_assoc]
      _=_ := by rw [hz]

/-- ALL original diary/formation source rows, ONE actual static Z frame. -/
theorem noBadC_original_source_eigen (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hC:NoBadC (S.compiled c.val) (accessSet (order:=order) c J)) (d : D)
    (diary : D→Bool) (formation : F→Bool) :
    (classicalAxis (S.compiled c.val) (accessSet (order:=order) c J) hC d).matrix*
      (classicalAccessDensity S c J diary formation).matrix=
      (if diary d then (-1 : ℂ) else 1) • (classicalAccessDensity S c J diary formation).matrix := by
  rw [classical_access_physical_return]
  apply access_pauli_left_eigen
  · exact axisPhysical_supported _ _ true d _
  · exact axisInput_classical_eigen d _ (axisCorrection_mem _ _ _ _ _) diary formation

#print axioms axis_attached_matrix
#print axioms axis_full_source_left_fixed
#print axioms noBadQ_original_source_left_fixed
#print axioms axisInput_Z_flip_pairing
#print axioms axisInput_classical_eigen
#print axioms noBadC_original_source_eigen
end SixBirdsBH.Recovery.InputKernel
