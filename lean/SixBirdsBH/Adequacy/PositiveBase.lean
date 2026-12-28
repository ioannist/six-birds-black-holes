import SixBirdsBH.Adequacy.QuantumLinear

noncomputable section
set_option maxHeartbeats 600000
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace SixBirdsBH.Adequacy
open SixBirdsQGGR
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

local instance positiveBaseMatrixCStar : CStarAlgebra (CMatrix I I) where

theorem hermitian_norm_lower (H : CMatrix I I) (hH : Hᴴ=H) :
    -(algebraMap ℝ (CMatrix I I) ‖H‖)≤H := by
  exact IsSelfAdjoint.neg_algebraMap_norm_le_self (A:=CMatrix I I) (a:=H) (show IsSelfAdjoint H from hH)

/-- Every positive-definite logical density has a strictly positive physical
spectral margin. It need not be maximally mixed or a stabilizer state. -/
theorem positive_base_margin (τ : Density I) (hτ : τ.matrix.PosDef) :
    ∃ δ : ℝ,0<δ ∧ (algebraMap ℝ (CMatrix I I) δ)≤τ.matrix := by
  have hh : IsSelfAdjoint τ.matrix := Matrix.isHermitian_iff_isSelfAdjoint.mp hτ.isHermitian
  apply (CFC.exists_pos_algebraMap_le_iff hh).mpr
  exact (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos (R:=ℝ) τ.matrix hh).mp hτ.isStrictlyPositive

/-- A whole two-sided interval of genuine density perturbations is available
in every traceless Hermitian direction at every positive-definite base. -/
theorem positive_base_perturbation (τ : Density I) (hτ : τ.matrix.PosDef) (v : HS.TracelessSpace I) :
    ∃ ε : ℝ,0<ε ∧ ∀ s : ℝ,|s|<ε → (τ.matrix+s • HS.toMatrix v.val).PosSemidef ∧
      Matrix.trace (τ.matrix+s • HS.toMatrix v.val)=1 := by
  obtain ⟨δ,hδ,hδτ⟩ := positive_base_margin τ hτ
  let H := HS.toMatrix v.val
  have hh : IsSelfAdjoint H := Matrix.isHermitian_iff_isSelfAdjoint.mpr (HS.toMatrix_hermitian v.val)
  refine ⟨δ/(‖H‖+1),div_pos hδ (by positivity),?_⟩
  intro s hs
  have hb : ‖s • H‖≤δ := by
    rw [norm_smul,Real.norm_eq_abs]
    have hm := (lt_div_iff₀ (show 0<‖H‖+1 by positivity)).mp hs
    nlinarith [norm_nonneg H,abs_nonneg s]
  have hscalar : algebraMap ℝ (CMatrix I I) ‖s • H‖≤algebraMap ℝ (CMatrix I I) δ := by
    rw [Matrix.le_iff,← map_sub]
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hb) : ((δ-‖s • H‖) • (1 : CMatrix I I)).PosSemidef)
  have hscaled : (s • H)ᴴ=s • H := by
    rw [Matrix.conjTranspose_smul]
    change s • Hᴴ=s • H
    rw [HS.toMatrix_hermitian]
  have hlow : -(algebraMap ℝ (CMatrix I I) ‖s • H‖)≤s • H :=
    hermitian_norm_lower (s • H) hscaled
  have hp : 0≤τ.matrix+s • H := by
    have hc := add_le_add (hscalar.trans hδτ) hlow
    simpa only [add_neg_cancel] using hc
  refine ⟨Matrix.nonneg_iff_posSemidef.mp hp,?_⟩
  rw [Matrix.trace_add,Matrix.trace_smul,HS.traceless_trace,smul_zero,add_zero,τ.trace_one]

end SixBirdsBH.Adequacy
