import SixBirdsBH.Instruments.Record

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Instruments
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
namespace Instrument
variable {I J O Ω Ψ K L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype O] [DecidableEq O] [Fintype Ω] [DecidableEq Ω] [Fintype Ψ] [DecidableEq Ψ]
  [Fintype K] [Fintype L]

def comp (M : Instrument I J Ω K) (N : Instrument J O Ψ L) : Instrument I O (Ω × Ψ) (K × L) where
  op p q := N.op p.2 q.2*M.op p.1 q.1
  complete := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ ω,∑ k,(M.op ω k)ᴴ*(∑ ψ,∑ l,(N.op ψ l)ᴴ*N.op ψ l)*M.op ω k := by
        apply Finset.sum_congr rfl
        intro ω _
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        simp only [Matrix.conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
      _ = 1 := by simp only [N.complete,Matrix.mul_one]; exact M.complete

theorem comp_branch (M : Instrument I J Ω K) (N : Instrument J O Ψ L)
    (ω : Ω) (ψ : Ψ) (P : CMatrix I I) :
    (M.comp N).branch (ω,ψ) P=N.branch ψ (M.branch ω P) := by
  simp only [branch,krausMap,comp,Fintype.sum_prod_type,Matrix.conjTranspose_mul,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  exact Finset.sum_comm

theorem comp_probability_first (M : Instrument I J Ω K) (N : Instrument J O Ψ L)
    (ρ : Density I) (ω : Ω) : ∑ ψ,(M.comp N).probability (ω,ψ) ρ=M.probability ω ρ := by
  simp only [probability,comp_branch]
  rw [← Complex.re_sum,← Matrix.trace_sum,N.branch_sum,trace_krausMap _ N.forget.complete]

theorem comp_assoc_branch {T Χ H : Type*} [Fintype T] [DecidableEq T]
    [Fintype Χ] [DecidableEq Χ] [Fintype H]
    (M : Instrument I J Ω K) (N : Instrument J O Ψ L) (P : Instrument O T Χ H)
    (ω : Ω) (ψ : Ψ) (χ : Χ) (Q : CMatrix I I) :
    ((M.comp N).comp P).branch ((ω,ψ),χ) Q=
      (M.comp (N.comp P)).branch (ω,(ψ,χ)) Q := by
  simp only [comp_branch]

/-- Physical continuation on the actual previously recorded density: N acts
on the quantum output while the first record is kept as an untouched factor. -/
def sequential (M : Instrument I J Ω K) (N : Instrument J O Ψ L) (ρ : Density I) :
    Density ((Ω × Ψ) × O) :=
  (((N.recorded.withReference Ω).apply (M.recorded.apply ρ)).reindex
    (Equiv.prodAssoc Ω Ψ O).symm)

theorem comp_recorded (M : Instrument I J Ω K) (N : Instrument J O Ψ L) (ρ : Density I) :
    (M.comp N).recorded.apply ρ=M.sequential N ρ := by
  apply density_ext
  ext ⟨⟨ω,ψ⟩,o⟩ ⟨⟨ω',ψ'⟩,p⟩
  change ((M.comp N).recorded.apply ρ).matrix ((ω,ψ),o) ((ω',ψ'),p)=
    ((N.recorded.withReference Ω).apply (M.recorded.apply ρ)).matrix (ω,(ψ,o)) (ω',(ψ',p))
  rw [recorded_entry,recorded_reference_entry]
  simp_rw [M.recorded_entry]
  by_cases hω : ω=ω' <;> by_cases hψ : ψ=ψ'
  · subst ω'; subst ψ'
    simp only [if_pos rfl]
    rw [M.comp_branch]
    exact N.branch_entry ψ (M.branch ω ρ.matrix) o p
  · simp [hω,hψ]
  · simp [hω,hψ]
  · simp [hω,hψ]

theorem comp_forget (M : Instrument I J Ω K) (N : Instrument J O Ψ L) (ρ : Density I) :
    (M.comp N).forget.apply ρ=N.forget.apply (M.forget.apply ρ) := by
  apply density_ext
  change krausMap (M.comp N).forget.op ρ.matrix=krausMap N.forget.op (krausMap M.forget.op ρ.matrix)
  rw [← branch_sum,← branch_sum,Fintype.sum_prod_type]
  simp_rw [M.comp_branch]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ψ _
  simp only [branch,krausMap_sum]
  rw [← krausMap_sum]
  exact congrArg (krausMap (N.op ψ)) (M.branch_sum ρ.matrix)

def withReference (M : Instrument I O Ω K) (R : Type*) [Fintype R] [DecidableEq R] :
    Instrument (R × I) (R × O) Ω K where
  op ω k := (1 : CMatrix R R) ⊗ₖ M.op ω k
  complete := by
    simpa only [Fintype.sum_prod_type] using (M.forget.withReference R).complete

theorem withReference_recorded_entry {R : Type*} [Fintype R] [DecidableEq R]
    (M : Instrument I O Ω K) (ρ : Density (R × I)) (ω ψ : Ω) (r s : R) (o p : O) :
    ((M.withReference R).recorded.apply ρ).matrix (ω,(r,o)) (ψ,(s,p))=
      ((M.recorded.withReference R).apply ρ).matrix (r,(ω,o)) (s,(ψ,p)) := by
  rw [recorded_entry,recorded_reference_entry]
  by_cases h : ω=ψ
  · subst ψ
    simp only [if_pos rfl]
    change krausMap ((M.forget.withReference R).op ∘ fun k => (ω,k)) ρ.matrix (r,o) (s,p)=_
    simp [krausMap,withReference,KrausFamily.withReference,forget,Matrix.sum_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.one_apply,Fintype.sum_prod_type,
      apply_ite,ite_mul,mul_ite,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    exact Finset.sum_comm
  · simp [h]

end Instrument
end SixBirdsBH.Instruments
