import SixBirdsBH.Recovery.InputKernel.Source
import SixBirdsBH.Decoding.PartialCutCoherentCompiler
import SixBirdsBH.Recovery.MaximallyMixedFactor
import SixBirdsBH.Recovery.CoherentBudgets

/- Source-only generic-universe bridge. The actual original signed source
   relations earn whole-complement decoupling; no native code, desired output,
   supplied success, or same-universe identification is a premise. -/
noncomputable section
open scoped BigOperators Matrix Kronecker Classical ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Decoding.BellReturn
open SixBirdsBH.Decoding.PartialCutCoherentCompiler

namespace P2OriginalGenericNoBadQ

variable {W : Type*} [Fintype W] [DecidableEq W]

/- This coefficient uses the real signed XZ matrices, including their XZ sign.
   It follows from the existing exact binary entry contraction, not a guessed
   unsigned Y expansion. Empty W has the actual singleton basis. -/
theorem binary_matrix_reconstruction (P : CMatrix (Basis W) (Basis W)) :
    (∑ s : W → Bool × Bool,
      (∑ i,∑ j,binaryPauliMatrix s i j*P i j) • binaryPauliMatrix s)=
      (Fintype.card (Basis W) : ℂ) • P := by
  ext a b
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  calc
    _=∑ i,∑ j,(∑ s : W → Bool × Bool,
        binaryPauliMatrix s i j*binaryPauliMatrix s a b)*P i j := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro s _
      ring
    _=_ := by simp [binary_contraction,ite_and,ite_mul]

theorem axis_commute_of_generators (M : CMatrix (Basis W) (Basis W)) (b : Bool)
    (h : ∀ w : W,Commute (binaryPauliMatrix (axisLabels b {w})) M)
    (s : Finset W) : Commute (binaryPauliMatrix (axisLabels b s)) M := by
  induction s using Finset.induction_on with
  | empty =>
      have he : binaryPauliMatrix (axisLabels b (∅ : Finset W))=1 := by
        simp [binaryPauliMatrix,axisLabels,qubitPauli,FiniteTensor.matrix_one]
      rw [he]
      exact Commute.one_left M
  | @insert w s hw ih =>
      rw [axis_insert b s w hw]
      change (binaryPauliMatrix (axisLabels b {w})*binaryPauliMatrix (axisLabels b s))*M=
        M*(binaryPauliMatrix (axisLabels b {w})*binaryPauliMatrix (axisLabels b s))
      rw [Matrix.mul_assoc,ih.eq,←Matrix.mul_assoc,(h w).eq,Matrix.mul_assoc]

theorem binary_commute_of_generators (M : CMatrix (Basis W) (Basis W))
    (h : ∀ b : Bool,∀ w : W,Commute (binaryPauliMatrix (axisLabels b {w})) M)
    (s : W → Bool × Bool) : Commute (binaryPauliMatrix s) M := by
  have hx : Commute (binaryPauliMatrix (fun w => ((s w).1,false))) M := by
    let t := Finset.univ.filter (fun w => (s w).1=true)
    have he : axisLabels false t=fun w => ((s w).1,false) := by
      funext w
      cases hs : (s w).1 <;> simp [axisLabels,t,hs]
    simpa only [he] using axis_commute_of_generators M false (h false) t
  have hz : Commute (binaryPauliMatrix (fun w => (false,(s w).2))) M := by
    let t := Finset.univ.filter (fun w => (s w).2=true)
    have he : axisLabels true t=fun w => (false,(s w).2) := by
      funext w
      cases hs : (s w).2 <;> simp [axisLabels,t,hs]
    simpa only [he] using axis_commute_of_generators M true (h true) t
  rw [binaryPauliMatrix_split]
  change (_*_)*M=M*(_*_)
  rw [Matrix.mul_assoc,hz.eq,←Matrix.mul_assoc,hx.eq,Matrix.mul_assoc]

theorem all_matrix_commute_of_binary (M : CMatrix (Basis W) (Basis W))
    (h : ∀ s : W → Bool × Bool,Commute (binaryPauliMatrix s) M)
    (P : CMatrix (Basis W) (Basis W)) : Commute P M := by
  have he : (∑ s : W → Bool × Bool,
      (∑ i,∑ j,binaryPauliMatrix s i j*P i j) • binaryPauliMatrix s)*M=
      M*(∑ s : W → Bool × Bool,
        (∑ i,∑ j,binaryPauliMatrix s i j*P i j) • binaryPauliMatrix s) := by
    simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
    apply Finset.sum_congr rfl
    intro s _
    rw [(h s).eq]
  rw [binary_matrix_reconstruction] at he
  have hd : (Fintype.card (Basis W) : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  exact (smul_right_injective _ hd)
    (by simpa only [Matrix.smul_mul,Matrix.mul_smul] using he)

variable {I A C : Type*} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

theorem complement_local_operator (P : CMatrix I I) (V : CMatrix A A) :
    relocate (referenceComplement (R:=I) (A:=A) (C:=C))
      (P ⊗ₖ (V ⊗ₖ (1 : CMatrix C C)))=
      (P ⊗ₖ (1 : CMatrix C C)) ⊗ₖ V := by
  ext ⟨⟨r,c⟩,a⟩ ⟨⟨s,t⟩,b⟩
  simp only [relocate,referenceComplement,Matrix.submatrix_apply,
    Equiv.coe_fn_symm_mk,Matrix.kronecker_apply]
  ring

/- The ENTIRE original positive density is used. The only discarded system is
   Access; C remains arbitrary, so its off-diagonal entries remain present. -/
theorem complement_conjugation_of_left_fixed (ρ : Density (I × (A × C)))
    (P : CMatrix I I) (V : CMatrix A A) (hV : IsEncoding V)
    (h : (P ⊗ₖ (V ⊗ₖ (1 : CMatrix C C)))*ρ.matrix=ρ.matrix) :
    (P ⊗ₖ (1 : CMatrix C C))*(complementJoint ρ).matrix*
      (P ⊗ₖ (1 : CMatrix C C))ᴴ=(complementJoint ρ).matrix := by
  have hr : ρ.matrix*(P ⊗ₖ (V ⊗ₖ (1 : CMatrix C C)))ᴴ=ρ.matrix := by
    have hh := congrArg Matrix.conjTranspose h
    simpa only [Matrix.conjTranspose_mul,ρ.positive.isHermitian.eq] using hh
  have hc : (P ⊗ₖ (V ⊗ₖ (1 : CMatrix C C)))*ρ.matrix*
      (P ⊗ₖ (V ⊗ₖ (1 : CMatrix C C)))ᴴ=ρ.matrix := by
    rw [h,hr]
  have ht := congrArg (fun M => partialTraceRight (relocate
    (referenceComplement (R:=I) (A:=A) (C:=C)) M)) hc
  dsimp only at ht
  rw [relocate_mul,relocate_mul,relocate_adjoint,complement_local_operator,
    partialTraceRight_local_isometry _ _ hV] at ht
  exact ht

theorem complement_block_commute_of_conjugation (ρ : Density (I × C))
    (P : CMatrix I I) (hP : IsEncoding P)
    (h : (P ⊗ₖ (1 : CMatrix C C))*ρ.matrix*
      (P ⊗ₖ (1 : CMatrix C C))ᴴ=ρ.matrix) (c t : C) :
    Commute P (fun r s => ρ.matrix (r,c) (s,t)) := by
  have hu : (P ⊗ₖ (1 : CMatrix C C))ᴴ*(P ⊗ₖ (1 : CMatrix C C))=1 :=
    local_product_isometry P 1 hP (by simp [IsEncoding])
  have hh := congrArg (fun M => M*(P ⊗ₖ (1 : CMatrix C C))) h
  have hm : (P ⊗ₖ (1 : CMatrix C C))*ρ.matrix=
      ρ.matrix*(P ⊗ₖ (1 : CMatrix C C)) := by
    simpa only [Matrix.mul_assoc,hu,Matrix.mul_one] using hh
  let B : CMatrix I I := fun r s => ρ.matrix (r,c) (s,t)
  change P*B=B*P
  ext r s
  have he := congrArg (fun M => M (r,c) (s,t)) hm
  simpa only [B,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.one_apply,mul_ite,ite_mul,mul_one,one_mul,mul_zero,zero_mul,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true] using he

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/- Original unknown-formation purification, with BOTH Unselected and E_F kept.
   This is the generic Source.lean full relation before any marginal is taken. -/
theorem noBadQ_full_source_left_fixed (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hQ : InputKernel.NoBadQ (S.compiled c.val) (accessSet (order:=order) c J))
    (b : Bool) (d : D) :
    ((registerPauli b d).matrix ⊗ₖ
      ((InputKernel.quantumAxis (S.compiled c.val) (accessSet (order:=order) c J) hQ b d).matrix ⊗ₖ
        (1 : CMatrix (Basis (Unselected (accessSet (order:=order) c J)) × Basis F) _)))*
      (coherentScheduleState S c J).matrix=(coherentScheduleState S c J).matrix := by
  classical
  let A := accessSet (order:=order) c J
  let hc := InputKernel.noBadQ_axis_cleanable (S.compiled c.val) A hQ b d
  have hp := supported_pauli_matrix_return A _
    (InputKernel.axisPhysical_supported (S.compiled c.val) A b d hc)
  have h := congrArg (relocate (coherentChart A))
    (InputKernel.axis_full_source_left_fixed S c A b d hc)
  rw [relocate_mul,physical_reference_access_matrix _ _ _ _ hp] at h
  exact h

theorem noBadQ_complement_blocks_commute (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hQ : InputKernel.NoBadQ (S.compiled c.val) (accessSet (order:=order) c J))
    (b : Bool) (d : D)
    (t u : Basis (Unselected (accessSet (order:=order) c J)) × Basis F) :
    Commute (binaryPauliMatrix (axisLabels b {d}))
      (fun r s => (complementJoint (coherentScheduleState S c J)).matrix (r,t) (s,u)) := by
  have h := complement_conjugation_of_left_fixed (coherentScheduleState S c J)
    (registerPauli b d).matrix
    (InputKernel.quantumAxis (S.compiled c.val) (accessSet (order:=order) c J) hQ b d).matrix
    (InputKernel.quantumAxis (S.compiled c.val) (accessSet (order:=order) c J) hQ b d).isometry
    (noBadQ_full_source_left_fixed S c J hQ b d)
  have hh := complement_block_commute_of_conjugation
    (complementJoint (coherentScheduleState S c J)) (registerPauli b d).matrix
    (registerPauli b d).isometry h t u
  simpa only [registerPauli_bell_axis] using hh

/- This is the required ORIGINAL CoherentSuccess predicate, with independent
   universes for D,F,Z, not a replacement Bell/marginal-only success predicate. -/
theorem noBadQ_coherent_success (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hQ : InputKernel.NoBadQ (S.compiled c.val) (accessSet (order:=order) c J)) :
    CoherentSuccess S c J := by
  classical
  let ρ := complementJoint (coherentScheduleState S c J)
  have hs (t u : Basis (Unselected (accessSet (order:=order) c J)) × Basis F) :
      ∃ z : ℂ,Matrix.scalar (Basis D) z=(fun r s => ρ.matrix (r,t) (s,u)) := by
    apply Matrix.mem_range_scalar_iff_commute_single'.mpr
    intro r s
    apply all_matrix_commute_of_binary
    intro q
    apply binary_commute_of_generators
    intro b d
    exact noBadQ_complement_blocks_commute S c J hQ b d t u
  choose H hH using hs
  have he : ρ.matrix=(1 : CMatrix (Basis D) _) ⊗ₖ H := by
    ext ⟨r,t⟩ ⟨s,u⟩
    have hh := congrArg (fun M : CMatrix (Basis D) _ => M r s) (hH t u)
    by_cases hrs : r=s <;>
      simpa [Matrix.scalar_apply,Matrix.kronecker_apply,Matrix.one_apply,hrs] using hh.symm
  exact ⟨_,density_identity_tensor_factor ρ H he⟩

end P2OriginalGenericNoBadQ

#print axioms P2OriginalGenericNoBadQ.binary_matrix_reconstruction
#print axioms P2OriginalGenericNoBadQ.axis_commute_of_generators
#print axioms P2OriginalGenericNoBadQ.binary_commute_of_generators
#print axioms P2OriginalGenericNoBadQ.all_matrix_commute_of_binary
#print axioms P2OriginalGenericNoBadQ.complement_local_operator
#print axioms P2OriginalGenericNoBadQ.complement_conjugation_of_left_fixed
#print axioms P2OriginalGenericNoBadQ.complement_block_commute_of_conjugation
#print axioms P2OriginalGenericNoBadQ.noBadQ_full_source_left_fixed
#print axioms P2OriginalGenericNoBadQ.noBadQ_complement_blocks_commute
#print axioms P2OriginalGenericNoBadQ.noBadQ_coherent_success
