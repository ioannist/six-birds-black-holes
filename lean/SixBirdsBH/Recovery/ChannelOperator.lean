import SixBirdsBH.Recovery.PhysicalChannels

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation

variable {I J O K L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype O] [DecidableEq O] [Fintype K] [Fintype L]

theorem KrausFamily.comp_map (M : KrausFamily I J K) (N : KrausFamily J O L) (P : CMatrix I I) :
    krausMap (M.comp N).op P=krausMap N.op (krausMap M.op P) := by
  simp only [krausMap,KrausFamily.comp,Fintype.sum_prod_type,Matrix.conjTranspose_mul,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  exact Finset.sum_comm

variable {T : Type*} [Fintype T] [DecidableEq T]

theorem appendBasisFamily_map (e : I ≃ (O × T)) (t : T) (P : CMatrix O O) :
    krausMap (appendBasisFamily e t).op P=
      (P ⊗ₖ (basisState t).matrix).submatrix e e := by
  ext i j
  obtain ⟨⟨o,u⟩,rfl⟩ := e.symm.surjective i
  obtain ⟨⟨p,v⟩,rfl⟩ := e.symm.surjective j
  by_cases hu : u=t <;> by_cases hv : v=t <;>
    simp [krausMap,appendBasisFamily,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.kronecker_apply,basisState,Density.pure,Matrix.vecMulVec,Prod.mk.injEq,
      hu,hv,apply_ite,ite_mul,mul_ite,eq_comm,Finset.sum_mul] <;> simp_all [eq_comm]

theorem traceFamily_map (e : I ≃ (O × T)) (P : CMatrix I I) :
    krausMap (traceFamily e).op P=partialTraceRight (P.submatrix e.symm e.symm) := by
  ext o p
  simp [krausMap,traceFamily,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,partialTraceRight,
    Equiv.apply_eq_iff_eq_symm_apply,apply_ite,ite_mul,mul_ite,Finset.sum_mul]

end SixBirdsBH.Recovery
