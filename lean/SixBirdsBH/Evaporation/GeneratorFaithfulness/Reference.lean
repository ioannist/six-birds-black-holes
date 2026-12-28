import SixBirdsBH.Evaporation.GeneratorFaithfulness.Channel

/-! Complete reference return via arbitrary OFF-DIAGONAL complex blocks. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
variable {W : Type*} [Fintype W] [DecidableEq W]
variable {R : Type*} [Fintype R] [DecidableEq R]

def operatorReferenceBlock (P : CMatrix (R × Basis W) (R × Basis W)) (r s : R) :
    CMatrix (Basis W) (Basis W) := fun i j=>P (r,i) (s,j)

theorem reference_conjugation_entry (U : CMatrix (Basis W) (Basis W))
    (P : CMatrix (R × Basis W) (R × Basis W)) (r s : R) (a b : Basis W) :
    (((1 : CMatrix R R) ⊗ₖ U)*P*((1 : CMatrix R R) ⊗ₖ U)ᴴ) (r,a) (s,b)=
      (U*operatorReferenceBlock P r s*Uᴴ) a b := by
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply,
    Matrix.one_apply,Fintype.sum_prod_type,ite_mul,mul_ite,apply_ite,operatorReferenceBlock]

theorem generator_eq_all_reference_complex (U V : CMatrix (Basis W) (Basis W))
    (hU : IsEncoding U) (hV : IsEncoding V) (hg : GeneratorImageEq U V)
    (P : CMatrix (R × Basis W) (R × Basis W)) :
    ((1 : CMatrix R R) ⊗ₖ U)*P*((1 : CMatrix R R) ⊗ₖ U)ᴴ=
      ((1 : CMatrix R R) ⊗ₖ V)*P*((1 : CMatrix R R) ⊗ₖ V)ᴴ := by
  ext ⟨r,a⟩ ⟨s,b⟩
  rw [reference_conjugation_entry,reference_conjugation_entry]
  exact congrArg (fun M : CMatrix (Basis W) (Basis W)=>M a b)
    (generator_eq_all_complex U V hU hV hg (operatorReferenceBlock P r s))

/-- Actual complete channels agree on every joint correlated density. No
product-state, pure-state, diagonal-block or accessible-reference restriction. -/
theorem generator_eq_reference_density (U V : CMatrix (Basis W) (Basis W))
    (hU : IsEncoding U) (hV : IsEncoding V) (hg : GeneratorImageEq U V)
    (ρ : Density (R × Basis W)) :
    ((isometryFamily U hU).withReference R).apply ρ=
      ((isometryFamily V hV).withReference R).apply ρ := by
  rw [isometryFamily_reference,isometryFamily_reference]
  apply density_ext
  exact generator_eq_all_reference_complex U V hU hV hg ρ.matrix

/-- Every physical continuation inherits the complete state equality. -/
theorem generator_eq_reference_continuation {O K : Type*} [Fintype O] [DecidableEq O] [Fintype K]
    (U V : CMatrix (Basis W) (Basis W)) (hU : IsEncoding U) (hV : IsEncoding V)
    (hg : GeneratorImageEq U V) (ρ : Density (R × Basis W))
    (M : KrausFamily (R × Basis W) O K) :
    M.apply (((isometryFamily U hU).withReference R).apply ρ)=
      M.apply (((isometryFamily V hV).withReference R).apply ρ) :=
  congrArg M.apply (generator_eq_reference_density U V hU hV hg ρ)

#print axioms reference_conjugation_entry
#print axioms generator_eq_all_reference_complex
#print axioms generator_eq_reference_density
#print axioms generator_eq_reference_continuation
end SixBirdsBH.Evaporation.GeneratorFaithfulness
