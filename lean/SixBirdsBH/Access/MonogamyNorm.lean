import SixBirdsBH.Access.MonogamyMatrix
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

noncomputable section
set_option maxHeartbeats 1000000
open scoped Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation

theorem bell_sum_positive : bellSum.PosSemidef := by
  apply Matrix.PosSemidef.add
  · exact ((bellDensity Qubit).positive.kronecker Matrix.PosSemidef.one).submatrix
      ((Equiv.prodAssoc Qubit Qubit Qubit).trans tripleIndex).symm
  · exact (Matrix.PosSemidef.one.kronecker (bellDensity Qubit).positive).submatrix tripleIndex.symm

theorem bell_sum_spectrum : spectrum ℂ bellSum = {(3/2 : ℂ),1/2,0} := by
  ext z
  simp [Matrix.mem_spectrum_iff_isRoot_charpoly,Polynomial.IsRoot,bell_sum_charpoly,
    sub_eq_zero,or_assoc]

/-- The genuine Euclidean operator norm, not the entrywise or row-sum norm. -/
theorem bell_sum_operator_norm :
    ‖Matrix.toEuclideanCLM (n:=Fin 8) (𝕜:=ℂ) bellSum‖=3/2 := by
  let e := Matrix.toEuclideanCLM (n:=Fin 8) (𝕜:=ℂ)
  have hm : IsSelfAdjoint bellSum := bell_sum_positive.isHermitian
  have hs : IsSelfAdjoint (e bellSum) := hm.map e
  calc
    ‖e bellSum‖=(spectralRadius ℂ (e bellSum)).toReal := hs.toReal_spectralRadius_complex_eq_norm.symm
    _=3/2 := by
      norm_num [spectralRadius,e,AlgEquiv.spectrum_eq,bell_sum_spectrum,iSup_or,iSup_sup_eq]
      rw [ENNReal.toReal_max (ENNReal.div_ne_top (by norm_num) (by norm_num)) (by norm_num)]
      norm_num

/-- Without a nonzero hypothesis the two-projection norm equality fails,
already on a one-dimensional complex Hilbert space. -/
theorem two_projection_norm_formula_counterexample :
    ∃ P Q : Matrix (Fin 1) (Fin 1) ℂ,
      IsSelfAdjoint P ∧ IsSelfAdjoint Q ∧ P * P = P ∧ Q * Q = Q ∧
      ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ) (P + Q)‖ ≠
        1 + ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ) (P * Q)‖ := by
  refine ⟨0, 0, IsSelfAdjoint.zero _, IsSelfAdjoint.zero _, ?_, ?_, ?_⟩ <;> simp

#print axioms bell_sum_operator_norm
#print axioms two_projection_norm_formula_counterexample

end SixBirdsBH.Access
