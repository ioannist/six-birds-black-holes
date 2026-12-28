import SixBirdsBH.Decoding.LiteralNative.Axes
import SixBirdsBH.Decoding.PartialCutCoherentCompiler
import SixBirdsBH.Decoding.NativeClassicalOutput.Return

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.LiteralNative
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Recovery.InputKernel
open SixBirdsBH.Decoding.PartialCutCoherentCompiler SixBirdsBH.Decoding.NativeClassicalOutput
variable {D F Z : Type} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

/-- Fixed original diary-Ref diagonal; EF entries remain arbitrary/off-diagonal. -/
theorem coherent_initial_diary_diagonal (diary : D→Bool)
    (p q : Basis (ClassicalWires D F Z)) (e f : Basis F) :
    (coherentInitial (D:=D) (F:=F) (Z:=Z)).matrix
      (p,Sum.elim (flagWord diary) e) (q,Sum.elim (flagWord diary) f)=
      (Fintype.card (Basis D) : ℂ)⁻¹*
        (classicalFormationPurified (F:=F) (Z:=Z) diary).matrix (p,e) (q,f) := by
  change (((bellDensity (Basis D)).matrix (diaryPart p,flagWord diary) (diaryPart q,flagWord diary)*
    (basisState (zeroWord Z)).matrix (fun z=>p (.inr (.inr z))) (fun z=>q (.inr (.inr z))))*
    (bellDensity (Basis F)).matrix ((fun x=>p (.inr (.inl x))),e) ((fun x=>q (.inr (.inl x))),f))=_
  rw [bell_density_entry]
  rw [show (classicalFormationPurified (F:=F) (Z:=Z) diary).matrix (p,e) (q,f)=
    (basisState (flagWord diary,zeroWord Z)).matrix
      (diaryPart p,fun z=>p (.inr (.inr z))) (diaryPart q,fun z=>q (.inr (.inr z)))*
      (bellDensity (Basis F)).matrix ((fun x=>p (.inr (.inl x))),e) ((fun x=>q (.inr (.inl x))),f) from rfl]
  simp only [basisState,Density.pure,Matrix.vecMulVec,Matrix.of_apply,Pi.star_apply,Prod.mk.injEq]
  split_ifs <;> simp_all [mul_comm,mul_left_comm,mul_assoc]

variable {n : ℕ} {order : ClassicalWires D F Z≃Fin n}
theorem coherent_state_diary_diagonal (S : LegalSchedule order) (t : ℕ)
    (diary : D→Bool) (p q : Basis (ClassicalWires D F Z)) (e f : Basis F) :
    (S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) t).matrix
      (p,Sum.elim (flagWord diary) e) (q,Sum.elim (flagWord diary) f)=
      (Fintype.card (Basis D) : ℂ)⁻¹*
        (S.state (classicalFormationPurified (F:=F) (Z:=Z) diary) t).matrix (p,e) (q,f) := by
  unfold LegalSchedule.state
  rw [physical_encode_entry _ _ (S.cumulative_isClifford t).1,
    physical_encode_entry _ _ (S.cumulative_isClifford t).1]
  simp only [coherent_initial_diary_diagonal,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

section Block
variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
theorem tensor_diagonal_left_entry (P : CMatrix I I) (z : R→ℂ)
    (ρ : CMatrix (I×R) (I×R)) (p q : I) (r s : R) :
    ((P ⊗ₖ Matrix.diagonal z)*ρ) (p,r) (q,s)=
      z r*(∑v,P p v*ρ (v,r) (q,s)) := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.diagonal_apply,mul_ite,mul_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring
end Block

theorem register_Z_environment_diagonal (d : D) :
    tensorOnSum (registerPauli true d).matrix (1 : CMatrix (Basis F) _)=
      Matrix.diagonal (fun r : Basis (D⊕F)=>qubitSign (r (.inl d))) := by
  rw [registerPauli_single_matrix]
  have h := cliffordWord_map_inl (V:=F) [CliffordGate.single .z d]
  simp only [List.map_cons,List.map_nil,CliffordGate.map,cliffordCircuitMatrix,Matrix.one_mul] at h
  change tensorOnSum (CliffordGate.single .z d).matrix 1=_
  rw [←h]
  exact singletonZ_diagonal _

/-- A true ORIGINAL formation-purified eigenrelation, not the averaged density.
The fixed-Ref source identity pays every off-diagonal EF matrix block. -/
theorem supplied_classical_purified_eigen (S : LegalSchedule order) (c : EvaporationClock n)
    (d : D) (s : BinaryLabel (ClassicalWires D F Z)) (hs:s∈blankLabels)
    (diary : D→Bool) :
    ((suppliedPhysical (S.compiled c.val) true d s).matrix ⊗ₖ (1 : CMatrix (Basis F) _))*
      (S.state (classicalFormationPurified (F:=F) (Z:=Z) diary) c.val).matrix=
      (if diary d then (-1 : ℂ) else 1) •
        (S.state (classicalFormationPurified (F:=F) (Z:=Z) diary) c.val).matrix := by
  have hh := supplied_full_source_left_fixed S c true d s hs
  rw [register_Z_environment_diagonal] at hh
  have hdim : (Fintype.card (Basis D) : ℂ)⁻¹≠0 := inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
  ext ⟨p,e⟩ ⟨q,f⟩
  have h := congrArg (fun M=>M (p,Sum.elim (flagWord diary) e) (q,Sum.elim (flagWord diary) f)) hh
  dsimp only at h
  rw [tensor_diagonal_left_entry] at h
  simp only [coherent_state_diary_diagonal] at h
  have hf : (∑v,(suppliedPhysical (S.compiled c.val) true d s).matrix p v*
      ((Fintype.card (Basis D) : ℂ)⁻¹*
        (S.state (classicalFormationPurified (F:=F) (Z:=Z) diary) c.val).matrix (v,e) (q,f)))=
      (Fintype.card (Basis D) : ℂ)⁻¹*(∑v,(suppliedPhysical (S.compiled c.val) true d s).matrix p v*
        (S.state (classicalFormationPurified (F:=F) (Z:=Z) diary) c.val).matrix (v,e) (q,f)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hf] at h
  change qubitSign (flagWord diary d)*_= _ at h
  have hsign : qubitSign (flagWord diary d)=(if diary d then (-1 : ℂ) else 1) := by
    cases hd:diary d <;> simp [flagWord,qubitSign,hd]
  rw [hsign] at h
  have hi : (1 : CMatrix (Basis F) _)=Matrix.diagonal (fun _=> (1 : ℂ)) := by ext a b; simp
  rw [hi,tensor_diagonal_left_entry,one_mul]
  simp only [Matrix.smul_apply,smul_eq_mul]
  apply (mul_left_cancel₀ hdim)
  cases hd:diary d with
  | false => simpa only [hd,Bool.false_eq_true,if_false,one_mul] using h
  | true =>
    simp only [hd,if_true,neg_one_mul] at h ⊢
    linear_combination -h

#print axioms coherent_initial_diary_diagonal
#print axioms coherent_state_diary_diagonal
#print axioms tensor_diagonal_left_entry
#print axioms register_Z_environment_diagonal
#print axioms supplied_classical_purified_eigen
end SixBirdsBH.Decoding.LiteralNative
