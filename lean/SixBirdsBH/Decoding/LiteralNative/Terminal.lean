import SixBirdsBH.Decoding.LiteralNative.Joint
import SixBirdsBH.Decoding.Status.Readout

noncomputable section
set_option maxHeartbeats 2600000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.LiteralNative
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Decoding.Status.Readout SixBirdsBH.Access
open SixBirdsBH.Decoding.NativeOutput SixBirdsBH.Decoding.NativeClassicalOutput
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Decoding.MultiAncilla
open SixBirdsBH.Decoding.PartialCutCoherentCompiler SixBirdsBH.Decoding.PartialCutClassicalCompiler

section Channel
variable {I O K R : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype K] [Fintype R] [DecidableEq R] [Nonempty R]

theorem reference_local_marginal (M : KrausFamily I O K) (ρ : Density (R×I)) :
    (((M.withReference R).apply ρ).reindex (Equiv.prodComm R O)).marginalRight=
      M.apply ((ρ.reindex (Equiv.prodComm R I)).marginalRight) := by
  apply density_ext
  ext o p
  change (∑r,((M.withReference R).apply ρ).matrix (r,o) (r,p))=_
  simp only [M.withReference_entry]
  have hM := (Instrument.ofChannel M).branch_entry ()
    ((ρ.reindex (Equiv.prodComm R I)).marginalRight).matrix o p
  change (M.apply ((ρ.reindex (Equiv.prodComm R I)).marginalRight)).matrix o p=_ at hM
  rw [hM]
  change (∑r,∑k,∑a,∑b,M.op k o a*ρ.matrix (r,a) (r,b)*star (M.op k p b))=
    ∑k,∑a,∑b,M.op k o a*((ρ.reindex (Equiv.prodComm R I)).marginalRight.matrix a b)*star (M.op k p b)
  simp only [Density.marginalRight,Density.reindex,partialTraceRight,Matrix.submatrix_apply,
    Equiv.prodComm_symm,Equiv.prodComm_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm

variable {B : Type} [Fintype B] [DecidableEq B]
/-- Positive cq blocks and an actual deterministic marginal force the entire
reference record. No diagonal reference-block-as-density shortcut. -/
theorem cq_point_product (ρ : Density (R×B)) (b0 : B)
    (hoff:∀r s b c,b≠c→ρ.matrix (r,b) (s,c)=0)
    (hp:∀b,(((ρ.reindex (Equiv.prodComm R B)).marginalRight).matrix b b).re=
      if b=b0 then 1 else 0) :
    ρ=ρ.marginalRight.tensor (basisState b0) := by
  have hz (b : B) (hb:b≠b0) : ∀r s,ρ.matrix (r,b) (s,b)=0 := by
    let T : CMatrix R R:=ρ.matrix.submatrix (fun r=>(r,b)) (fun s=>(s,b))
    have ht:T.PosSemidef:=ρ.positive.submatrix _
    have htrace:Matrix.trace T=0 := by
      apply Complex.ext
      · simpa only [T,Matrix.trace,Matrix.diag,Matrix.submatrix_apply,
          Density.marginalRight,Density.reindex,partialTraceRight,Equiv.prodComm_symm,
          Equiv.prodComm_apply,if_neg hb] using hp b
      · exact (Complex.le_def.mp ht.trace_nonneg).2.symm
    have hT:T=0:=(ht.trace_eq_zero_iff).mp htrace
    intro r s
    exact congrArg (fun M=>M r s) hT
  have ht (r s : R):ρ.marginalRight.matrix r s=ρ.matrix (r,b0) (s,b0) := by
    change (∑b,ρ.matrix (r,b) (s,b))=_
    apply Finset.sum_eq_single b0
    · intro b _ hb;exact hz b hb r s
    · simp
  apply density_ext
  ext ⟨r,b⟩ ⟨s,c⟩
  by_cases hbc:b=c
  · subst c
    by_cases hb:b=b0
    · subst b
      change _=ρ.marginalRight.matrix r s*(basisState b0).matrix b0 b0
      rw [ht]
      simp [basisState,Density.pure,Matrix.vecMulVec]
    · change _=ρ.marginalRight.matrix r s*(basisState b0).matrix b b
      rw [hz b hb r s]
      simp [basisState,Density.pure,Matrix.vecMulVec,hb]
  · change _=ρ.marginalRight.matrix r s*(basisState b0).matrix b c
    rw [hoff r s b c hbc]
    by_cases hb:b=b0
    · subst b
      simp [basisState,Density.pure,Matrix.vecMulVec,Ne.symm hbc]
    · simp [basisState,Density.pure,Matrix.vecMulVec,hb]

variable {Ω L : Type} [Fintype Ω] [DecidableEq Ω] [Fintype L]

theorem trace_basis_matrix {A : Type} [Fintype A] [DecidableEq A]
    (P : CMatrix A A) (a : A) : Matrix.trace ((basisState a).matrix*P)=P a a := by
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,basisState,Density.pure,Matrix.vecMulVec]

/-- Actual original instrument+history handler cq entries on arbitrary complex
reference blocks, after ALL quantum outputs are discarded. -/
theorem readout_reference_entry (M : Instrument I O Ω L) (decode : Ω→B)
    (ρ : Density (R×I)) (r s : R) (b c : B) :
    (((readoutFamily M decode).withReference R).apply ρ).matrix (r,b) (s,c)=
      if b=c then ∑ω,if decode ω=b then Matrix.trace (M.branch ω (referenceBlock ρ r s)) else 0 else 0 := by
  rw [readoutFamily,KrausFamily.comp_reference_apply]
  let N:=measurePrepareFamily (basisPOVM (Ω×O)) basis_povm_projective (fun p=>decode p.1)
  let σ:=((M.recorded.withReference R).apply ρ)
  have h:=N.referenceBlock_apply σ r s
  rw [measurePrepare_map] at h
  simp only [basisPOVM,trace_basis_matrix] at h
  have hσ (p : Ω×O):referenceBlock σ r s p p=M.branch p.1 (referenceBlock ρ r s) p.2 p.2 := by
    have h0:=M.recorded.referenceBlock_apply ρ r s
    have h1:=congrArg (fun P=>P (p.1,p.2) (p.1,p.2)) h0
    dsimp only at h1
    rw [Instrument.recorded_map_entry] at h1
    simpa only [if_pos rfl,referenceBlock] using h1.symm
  simp_rw [hσ] at h
  have he:=congrArg (fun P=>P b c) h
  simp only [Matrix.sum_apply,Matrix.smul_apply,referenceBlock] at he
  change _=_ at he
  rw [←he]
  by_cases hbc:b=c
  · subst c
    simp only [if_pos rfl,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hb:decode ω=b
    · simp [hb,basisState,Density.pure,Matrix.vecMulVec,Matrix.trace,Matrix.diag]
    · simp [hb,Ne.symm hb,basisState,Density.pure,Matrix.vecMulVec]
  · have hz (p : Ω×O):(basisState (decode p.1)).matrix b c=0 := by
      by_cases hb:b=decode p.1
      · subst b
        simp [basisState,Density.pure,Matrix.vecMulVec,Ne.symm hbc]
      · simp [basisState,Density.pure,Matrix.vecMulVec,hb]
    simp [hbc,hz]

theorem readout_reference_offdiagonal (M : Instrument I O Ω L) (decode : Ω→B)
    (ρ : Density (R×I)) (r s : R) (b c : B) (hbc:b≠c) :
    (((readoutFamily M decode).withReference R).apply ρ).matrix (r,b) (s,c)=0 := by
  rw [readout_reference_entry,if_neg hbc]

/-- Actual complete readout channel, with its whole history handler and every
quantum output discarded; arbitrary correlated references are retained. -/
theorem readout_reference_point (M : Instrument I O Ω L) (decode : Ω→B)
    (ρ : Density (R×I)) (b0 : B)
    (hp:((M.outcomeLaw ((ρ.reindex (Equiv.prodComm R I)).marginalRight)).push decode)=FiniteLaw.point b0) :
    (((readoutFamily M decode).withReference R).apply ρ)=ρ.marginalRight.tensor (basisState b0) := by
  have h:=cq_point_product (((readoutFamily M decode).withReference R).apply ρ) b0
    (readout_reference_offdiagonal M decode ρ)
    (by
      intro b
      rw [reference_local_marginal]
      have hh:=readout_probability M decode ((ρ.reindex (Equiv.prodComm R I)).marginalRight) b
      rw [hp] at hh
      simpa only [basis_probability,FiniteLaw.point] using hh)
  rw [quantum_reference_marginal] at h
  exact h
end Channel

section Native
variable {W R B : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]
  [Fintype B] [DecidableEq B] [Nonempty R]

def actualNativeClassicalRecord (word : List (CliffordGate (W⊕Fin 1)))
    (ρ : Density (R×Basis W)) : Density (R×(Fin 1→Bool)) := by
  classical
  let code:=nativeClassicalCode word
  letI : Fintype (MultiHistory code.2.1.val):=SixBirdsBH.Instruments.programHistoryFintype _
  letI : Fintype (Unselected code.2.2.1):=inferInstance
  letI : Fintype (Basis (Unselected code.2.2.1)):=inferInstance
  exact ((nativeReadoutFamily code).withReference R).apply ρ

theorem actualNativeClassicalRecord_point (word : List (CliffordGate (W⊕Fin 1)))
    (ρ : Density (R×Basis W)) (diary : Fin 1→Bool)
    (hp:codeReadout (nativeClassicalCode word)
      ((ρ.reindex (Equiv.prodComm R (Basis W))).marginalRight)=FiniteLaw.point diary) :
    actualNativeClassicalRecord word ρ=ρ.marginalRight.tensor (basisState diary) := by
  unfold actualNativeClassicalRecord
  apply readout_reference_point _ _ ρ diary
  exact hp

/-- The local density for a joint eigenstate retains the same eigenvalue. -/
theorem reference_eigen_local (ρ : Density (R×Basis W)) (P : CMatrix (Basis W) _) (ell : ℂ)
    (hp:((1 : CMatrix R R) ⊗ₖ P)*ρ.matrix=ell • ρ.matrix) :
    P*((ρ.reindex (Equiv.prodComm R (Basis W))).marginalRight.matrix)=
      ell • ((ρ.reindex (Equiv.prodComm R (Basis W))).marginalRight.matrix) := by
  have h:=congrArg (relocate (Equiv.prodComm R (Basis W))) hp
  have he:relocate (Equiv.prodComm R (Basis W)) ((1 : CMatrix R R) ⊗ₖ P)=P ⊗ₖ (1 : CMatrix R R) := by
    ext ⟨w,r⟩ ⟨v,s⟩
    simp [relocate,Matrix.kronecker_apply,mul_comm]
  rw [relocate_mul,he,relocate_smul] at h
  have ht:=congrArg partialTraceRight h
  rw [SixBirdsBH.Decoding.BellReturn.partialTrace_left_mul,partialTrace_smul] at ht
  exact ht
end Native

variable {F Z : Type} [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires (Fin 1) F Z≃Fin n}

/-- FINAL FULL-Z record of the SAME supplied-axis native code, with its actual
fresh-bit handler and quantum output discard. This retains original EF, and
uses no coherent success or X-frame assumption in the classical branch. -/
theorem original_classical_purified_record (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires (Fin 1) F Z)) (sZ : BinaryLabel (ClassicalWires (Fin 1) F Z))
    (hsZ:sZ∈blankLabels)
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈supportedOn (accessSet (order:=order) c J))
    (qs : List (Selected (accessSet (order:=order) c J))) (hn:qs.Nodup) (hall:qs.toFinset=Finset.univ)
    (diary : Fin 1→Bool) :
    actualNativeClassicalRecord (suppliedClassicalWord S c J sZ qs)
      (jointAccess (accessSet (order:=order) c J)
        (S.state (classicalFormationPurified (F:=F) (Z:=Z) diary) c.val))=
      ((S.state (classicalFormationPurified (F:=F) (Z:=Z) diary) c.val).reindex
        (Equiv.prodComm _ _)).marginalRight.tensor (basisState diary) := by
  classical
  let A:=accessSet (order:=order) c J
  let γ:=jointAccess A (S.state (classicalFormationPurified (F:=F) (Z:=Z) diary) c.val)
  let Q:=suppliedAccess (S.compiled c.val) A true 0 sZ
  let code:=nativeClassicalCode (suppliedClassicalWord S c J sZ qs)
  have he:=reference_eigen_local γ Q.matrix (if diary 0 then (-1 : ℂ) else 1)
    (supplied_joint_classical_purified_axis S c A 0 sZ hsZ hpZ diary)
  have hread:codeReadout code ((γ.reindex (Equiv.prodComm _ _)).marginalRight)=FiniteLaw.point diary := by
    apply native_classical_from_prepared_eigen (suppliedClassicalWord S c J sZ qs)
      ((γ.reindex (Equiv.prodComm _ _)).marginalRight) diary
      (fun d=>globalRadiation (D:=Fin 1) Q.matrix*globalAxis true d)
    · intro d;fin_cases d
      exact prepared_kickback_eigen _ _ 0 _ he
    · intro d;fin_cases d
      have h:=kickbackOnOne_Z Q qs hn hall (suppliedAccess_hermitian _ _ true 0 sZ hsZ hpZ)
      simpa only [globalAxis_register,registerPauli_single_matrix,axisGate,↓reduceIte] using h
  have h:=actualNativeClassicalRecord_point (suppliedClassicalWord S c J sZ qs) γ diary hread
  rw [jointAccess_environment] at h
  exact h

theorem record_flag_reindex (ρ : Density (Basis F)) (diary : Fin 1→Bool) :
    (ρ.tensor (basisState diary)).reindex
      (Equiv.prodCongr (Equiv.refl (Basis F)) (flagWordEquiv (Fin 1)))=
      ρ.tensor (basisState (flagWord diary)) := by
  have ht:(ρ.tensor (basisState diary)).reindex
      (Equiv.prodCongr (Equiv.refl (Basis F)) (flagWordEquiv (Fin 1)))=
      ρ.tensor ((basisState diary).reindex (flagWordEquiv (Fin 1))) := by
    apply density_ext
    rfl
  rw [ht,basisState_reindex,flagWordEquiv_apply]

theorem original_classical_purified_record_flag (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires (Fin 1) F Z)) (sZ : BinaryLabel (ClassicalWires (Fin 1) F Z))
    (hsZ:sZ∈blankLabels)
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈supportedOn (accessSet (order:=order) c J))
    (qs : List (Selected (accessSet (order:=order) c J))) (hn:qs.Nodup) (hall:qs.toFinset=Finset.univ)
    (diary : Fin 1→Bool) :
    (actualNativeClassicalRecord (suppliedClassicalWord S c J sZ qs)
      (jointAccess (accessSet (order:=order) c J)
        (S.state (classicalFormationPurified (F:=F) (Z:=Z) diary) c.val))).reindex
          (Equiv.prodCongr (Equiv.refl (Basis F)) (flagWordEquiv (Fin 1)))=
      ((S.state (classicalFormationPurified (F:=F) (Z:=Z) diary) c.val).reindex
        (Equiv.prodComm _ _)).marginalRight.tensor (basisState (flagWord diary)) := by
  rw [original_classical_purified_record S c J sZ hsZ hpZ qs hn hall diary]
  exact record_flag_reindex _ diary

#print axioms record_flag_reindex
#print axioms original_classical_purified_record_flag
#print axioms reference_local_marginal
#print axioms cq_point_product
#print axioms readout_reference_entry
#print axioms readout_reference_offdiagonal
#print axioms readout_reference_point
#print axioms actualNativeClassicalRecord_point
#print axioms reference_eigen_local
#print axioms original_classical_purified_record
end SixBirdsBH.Decoding.LiteralNative
