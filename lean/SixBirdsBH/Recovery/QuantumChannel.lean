import SixBirdsBH.Recovery.Measurements

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation

structure KrausFamily (I O K : Type*) [Fintype I] [Fintype O] [Fintype K] [DecidableEq I] where
  op : K → CMatrix O I
  complete : ∑ k,(op k)ᴴ*op k=1

namespace KrausFamily
variable {I O K : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]

def apply (M : KrausFamily I O K) (ρ : Density I) : Density O where
  matrix := krausMap M.op ρ.matrix
  positive := krausMap_positive M.op ρ.matrix ρ.positive
  trace_one := (trace_krausMap M.op M.complete ρ.matrix).trans ρ.trace_one

def toFin (M : KrausFamily I O K) : KrausFamily I O (Fin (Fintype.card K)) where
  op k := M.op ((Fintype.equivFin K).symm k)
  complete := by
    exact ((Fintype.equivFin K).symm.sum_comp (fun k => (M.op k)ᴴ*M.op k)).trans M.complete

theorem toFin_apply (M : KrausFamily I O K) (ρ : Density I) : M.toFin.apply ρ=M.apply ρ := by
  apply density_ext
  exact (Fintype.equivFin K).symm.sum_comp (fun k => M.op k*ρ.matrix*(M.op k)ᴴ)

def withReference (R : Type*) [Fintype R] [DecidableEq R] (M : KrausFamily I O K) :
    KrausFamily (R × I) (R × O) K where
  op k := (1 : CMatrix R R) ⊗ₖ M.op k
  complete := by
    simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul]
    ext ⟨r,a⟩ ⟨s,b⟩
    have hc := congrArg (fun N : CMatrix I I => N a b) M.complete
    simp only [Matrix.sum_apply,Matrix.kronecker_apply] at *
    rw [← Finset.mul_sum,hc]
    by_cases h : r=s <;> simp [Matrix.one_apply,Prod.mk.injEq,h]

theorem withReference_toFin (R : Type*) [Fintype R] [DecidableEq R]
    (M : KrausFamily I O K) (ρ : Density (R × I)) :
    (M.toFin.withReference R).apply ρ=(M.withReference R).apply ρ := by
  apply density_ext
  exact (Fintype.equivFin K).symm.sum_comp
    (fun k => ((1 : CMatrix R R) ⊗ₖ M.op k)*ρ.matrix*((1 : CMatrix R R) ⊗ₖ M.op k)ᴴ)

theorem withReference_entry {R : Type*} [Fintype R] [DecidableEq R]
    (M : KrausFamily I O K) (ρ : Density (R × I)) (r s : R) (o p : O) :
    ((M.withReference R).apply ρ).matrix (r,o) (s,p)=
      ∑ k,∑ a,∑ b,M.op k o a*ρ.matrix (r,a) (s,b)*star (M.op k p b) := by
  change (∑ k,(((1 : CMatrix R R) ⊗ₖ M.op k)*ρ.matrix*
    ((1 : CMatrix R R) ⊗ₖ M.op k)ᴴ)) (r,o) (s,p)= _
  simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  simp [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.kronecker_apply,Matrix.one_apply,Fintype.sum_prod_type,ite_mul,mul_ite]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  exact Finset.sum_comm

end KrausFamily

def CoherentRecovery {R A : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype A] [DecidableEq A] (ρ : Density (R × A)) : Prop :=
  ∃ k : ℕ,∃ M : KrausFamily A R (Fin k),(M.withReference R).apply ρ=bellDensity R

theorem coherent_of_family {R A K : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype A] [DecidableEq A] [Fintype K] (ρ : Density (R × A))
    (M : KrausFamily A R K) (hM : (M.withReference R).apply ρ=bellDensity R) :
    CoherentRecovery ρ := by
  refine ⟨Fintype.card K,M.toFin,?_⟩
  rw [KrausFamily.withReference_toFin,hM]

end SixBirdsBH.Recovery
