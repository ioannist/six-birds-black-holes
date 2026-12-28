import SixBirdsBH.Recovery.CoherentCarrier

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {R C : Type*} [Fintype R] [DecidableEq R] [Nonempty R] [Fintype C] [DecidableEq C]

/-- Operator locality on the complement returns an actual positive normalized
product state by taking its actual C marginal. -/
theorem density_identity_tensor_factor (ρ : Density (R × C)) (H : CMatrix C C)
    (hρ : ρ.matrix=(1 : CMatrix R R) ⊗ₖ H) :
    ρ=(maximallyMixed R).tensor ((ρ.reindex (Equiv.prodComm R C)).marginalRight) := by
  let σ := (ρ.reindex (Equiv.prodComm R C)).marginalRight
  have hs : σ.matrix=(Fintype.card R : ℂ) • H := by
    ext c d
    change (∑ r,ρ.matrix (r,c) (r,d))=_
    simp [hρ,Matrix.kronecker_apply,Matrix.one_apply,Matrix.smul_apply,nsmul_eq_mul]
  have hm : (maximallyMixed R).matrix=(Fintype.card R : ℂ)⁻¹ • (1 : CMatrix R R) := by
    ext i j
    by_cases h : i=j <;> simp [maximallyMixed,Matrix.diagonal_apply,Matrix.one_apply,Matrix.smul_apply,h]
  have hd : (Fintype.card R : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  apply density_ext
  change ρ.matrix=(maximallyMixed R).matrix ⊗ₖ σ.matrix
  rw [hρ,hm,hs,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,inv_mul_cancel₀ hd,one_smul]

end SixBirdsBH.Recovery
