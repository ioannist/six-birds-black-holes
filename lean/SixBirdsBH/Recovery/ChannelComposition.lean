import SixBirdsBH.Recovery.QuantumChannel

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation
namespace KrausFamily
variable {I J O K L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype O] [DecidableEq O] [Fintype K] [Fintype L]

def comp (M : KrausFamily I J K) (N : KrausFamily J O L) : KrausFamily I O (K × L) where
  op p := N.op p.2*M.op p.1
  complete := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ k,(M.op k)ᴴ*(∑ l,(N.op l)ᴴ*N.op l)*M.op k := by
        simp only [Matrix.conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
      _ = 1 := by simp only [N.complete,Matrix.mul_one]; exact M.complete

theorem comp_apply (M : KrausFamily I J K) (N : KrausFamily J O L) (ρ : Density I) :
    (M.comp N).apply ρ=N.apply (M.apply ρ) := by
  apply density_ext
  simp only [apply,krausMap,comp,Fintype.sum_prod_type,Matrix.conjTranspose_mul,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  exact Finset.sum_comm

theorem comp_reference_apply {R : Type*} [Fintype R] [DecidableEq R]
    (M : KrausFamily I J K) (N : KrausFamily J O L) (ρ : Density (R × I)) :
    ((M.comp N).withReference R).apply ρ=(N.withReference R).apply ((M.withReference R).apply ρ) := by
  have he : ((M.comp N).withReference R).op=((M.withReference R).comp (N.withReference R)).op := by
    funext p
    change (1 : CMatrix R R) ⊗ₖ (N.op p.2*M.op p.1)=
      ((1 : CMatrix R R) ⊗ₖ N.op p.2)*((1 : CMatrix R R) ⊗ₖ M.op p.1)
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  apply density_ext
  change krausMap _ ρ.matrix= _
  rw [he]
  exact congrArg Density.matrix ((M.withReference R).comp_apply (N.withReference R) ρ)

end KrausFamily

variable {I O T : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype T] [DecidableEq T]

/-- Actual rectangular Kraus operators for reindexing and tracing one factor. -/
def traceFamily (e : I ≃ (O × T)) : KrausFamily I O T where
  op t o i := if e i=(o,t) then 1 else 0
  complete := by
    ext i j
    have hd : (∑ p : O × T,(if e i=p then (1 : ℂ) else 0)*(if e j=p then 1 else 0))=
        if i=j then 1 else 0 := by
      by_cases hij : i=j
      · subst j
        simp [ite_mul,mul_ite]
      · have he : e i≠e j := fun h => hij (e.injective h)
        simp [ite_mul,mul_ite,he,Ne.symm he,hij]
    simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      apply_ite,star_one,star_zero,Matrix.one_apply]
    rw [Finset.sum_comm]
    simpa only [Fintype.sum_prod_type,mul_ite,mul_one,mul_zero,apply_ite] using hd


def referenceTraceChart (R : Type*) (e : I ≃ (O × T)) : (R × I) ≃ ((R × O) × T) :=
  (Equiv.prodCongr (Equiv.refl R) e).trans (Equiv.prodAssoc R O T).symm

theorem traceFamily_reference {R : Type*} [Fintype R] [DecidableEq R]
    (e : I ≃ (O × T)) (ρ : Density (R × I)) :
    ((traceFamily e).withReference R).apply ρ=(ρ.reindex (referenceTraceChart R e)).marginalRight := by
  apply density_ext
  ext ⟨r,o⟩ ⟨s,p⟩
  rw [(traceFamily e).withReference_entry]
  simp [traceFamily,Equiv.apply_eq_iff_eq_symm_apply,ite_mul,mul_ite,apply_ite,
    Density.marginalRight,Density.reindex,partialTraceRight,referenceTraceChart]

end SixBirdsBH.Recovery
