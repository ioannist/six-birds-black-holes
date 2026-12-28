import SixBirdsBH.Instruments.Finite

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Instruments
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
namespace Instrument
variable {I O Ω K : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype Ω] [DecidableEq Ω] [Fintype K]

/-- Complete physical recording, with the outcome retained as a classical
block index and the Kraus index hidden. No source-dependent postselection. -/
def recorded (M : Instrument I O Ω K) : KrausFamily I (Ω × O) (Ω × K) where
  op p r i := if r.1=p.1 then M.op p.1 p.2 r.2 i else 0
  complete := by
    ext i j
    have h := congrArg (fun P : CMatrix I I => P i j) M.complete
    simpa [Fintype.sum_prod_type,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      apply_ite,ite_mul,mul_ite] using h

theorem recorded_map_entry (M : Instrument I O Ω K) (P : CMatrix I I) (r s : Ω) (o p : O) :
    krausMap M.recorded.op P (r,o) (s,p)=if r=s then M.branch r P o p else 0 := by
  by_cases h : r=s
  · subst s
    simp [recorded,branch,krausMap,Fintype.sum_prod_type,Matrix.sum_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply,apply_ite,ite_mul,mul_ite,eq_comm,Finset.sum_mul]
  · simp [recorded,krausMap,Fintype.sum_prod_type,Matrix.sum_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply,apply_ite,ite_mul,mul_ite,h,Ne.symm h,eq_comm,Finset.sum_mul]

theorem recorded_entry (M : Instrument I O Ω K) (ρ : Density I) (r s : Ω) (o p : O) :
    (M.recorded.apply ρ).matrix (r,o) (s,p)=if r=s then M.branch r ρ.matrix o p else 0 :=
  M.recorded_map_entry ρ.matrix r s o p

theorem recorded_outcome_marginal (M : Instrument I O Ω K) (ρ : Density I) :
    (M.recorded.apply ρ).marginalRight.matrix=
      Matrix.diagonal (fun ω => Matrix.trace (M.branch ω ρ.matrix)) := by
  ext r s
  change (∑ o,(M.recorded.apply ρ).matrix (r,o) (s,o))=_
  simp_rw [M.recorded_entry]
  by_cases h : r=s <;> simp [h,Matrix.trace,Matrix.diag,Matrix.diagonal_apply]

theorem recorded_probability (M : Instrument I O Ω K) (ρ : Density I) (ω : Ω) :
    ((M.recorded.apply ρ).marginalRight.matrix ω ω).re=M.probability ω ρ := by
  rw [M.recorded_outcome_marginal]
  simp [probability]

theorem forget_record (M : Instrument I O Ω K) (ρ : Density I) :
    ((M.recorded.apply ρ).reindex (Equiv.prodComm Ω O)).marginalRight=M.forget.apply ρ := by
  apply density_ext
  ext o p
  change (∑ ω,(M.recorded.apply ρ).matrix (ω,o) (ω,p))=_
  simp only [M.recorded_entry,ite_true]
  simpa only [Matrix.sum_apply] using congrArg (fun P : CMatrix O O => P o p) (M.branch_sum ρ.matrix)

theorem recorded_reference_entry {R : Type*} [Fintype R] [DecidableEq R]
    (M : Instrument I O Ω K) (ρ : Density (R × I)) (r s : R) (ω ψ : Ω) (o p : O) :
    ((M.recorded.withReference R).apply ρ).matrix (r,(ω,o)) (s,(ψ,p))=
      if ω=ψ then ∑ k,∑ i,∑ j,M.op ω k o i*ρ.matrix (r,i) (s,j)*star (M.op ω k p j) else 0 := by
  rw [KrausFamily.withReference_entry]
  by_cases h : ω=ψ
  · subst ψ
    simp [recorded,Fintype.sum_prod_type,apply_ite,ite_mul,mul_ite,eq_comm,Finset.sum_mul]
  · simp [recorded,Fintype.sum_prod_type,apply_ite,ite_mul,mul_ite,h,Ne.symm h,eq_comm,Finset.sum_mul]

end Instrument
end SixBirdsBH.Instruments
