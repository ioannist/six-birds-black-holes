import SixBirdsBH.Replica.Gravitational.EowGaussianSymmetry
import Mathlib.MeasureTheory.Integral.Pi

/-! Laplace transform of the Gaussian Gram law on Hermitian probes and its
identification with the normalized fixed-sector topology coefficients. -/
noncomputable section
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator Kronecker
open MeasureTheory ProbabilityTheory

namespace SixBirdsBH.Replica.Gravitational

private theorem gaussian_half_square_transform (t : ℝ) :
    (∫ x, Real.exp (t * x ^ 2) ∂gaussianReal 0 (1 / 2)) = (Real.sqrt (1 - t))⁻¹ := by
  rw [gaussianReal_of_var_ne_zero _ (by norm_num),
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hpdf (x : ℝ) : (gaussianPDF 0 (1 / 2) x).toReal =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-(x ^ 2)) := by
    rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal]
    rw [show 2 * Real.pi * ((↑(1 / 2 : ℝ≥0)) : ℝ) = Real.pi by push_cast; ring]
    norm_num [div_eq_mul_inv]
  simp_rw [hpdf, smul_eq_mul, mul_assoc, ← Real.exp_add, show ∀ x : ℝ,
    -(x ^ 2) + t * x ^ 2 = -(1 - t) * x ^ 2 from fun x => by ring]
  rw [integral_const_mul, integral_gaussian, Real.sqrt_div Real.pi_nonneg]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]

private theorem standard_eow_square_transform (t : ℝ) (ht : t < 1) :
    (∫ z, Real.exp (t * Complex.normSq z) ∂standardEowEntry) = (1 - t)⁻¹ := by
  rw [standardEowEntry, integral_map (by fun_prop) (by fun_prop)]
  have hp (p : ℝ × ℝ) : Real.exp (t * Complex.normSq ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) =
      Real.exp (t * p.1 ^ 2) * Real.exp (t * p.2 ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    simp [Complex.normSq_apply, pow_two]
    ring
  simp_rw [hp]
  rw [integral_prod_mul (fun x : ℝ => Real.exp (t * x ^ 2)) (fun x : ℝ => Real.exp (t * x ^ 2)),
    gaussian_half_square_transform t, ← mul_inv,
    Real.mul_self_sqrt (sub_nonneg.mpr ht.le)]

variable {I : Type*} [Fintype I] [DecidableEq I]

local instance transformMatrixMeasurable : MeasurableSpace (Matrix I I ℂ) :=
  inferInstanceAs (MeasurableSpace (I → I → ℂ))

omit [Fintype I] in
private theorem eow_measurable_matrix_entry (i j : I) : Measurable (fun M : Matrix I I ℂ => M i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private theorem eow_trace_exponent_measurable (T : Matrix I I ℂ) :
    Measurable (fun M : Matrix I I ℂ => Real.exp ((T * M).trace.re)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Measurable.exp
  apply Complex.measurable_re.comp
  apply Finset.measurable_sum
  intro i _
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul (eow_measurable_matrix_entry j i)

private theorem gram_diagonal_pair (d : ℕ) (t : I → ℝ) (X : Fin d × I → ℂ) :
    ((Matrix.diagonal (fun i => (t i : ℂ)) * eowFullGram d X).trace).re =
      ∑ p : Fin d × I, t p.2 * Complex.normSq (X p) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, eowFullGram,
    Complex.re_sum, Finset.mul_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [Complex.mul_conj, Complex.mul_re]

/-- The diagonal full-Gram probe gives the inverse determinant at its exact
order `d`. The proof integrates the independent entry law, with no numerical sampling. -/
theorem wishart_diagonal_transform (d : ℕ) (t : I → ℝ) (ht : ∀ i, t i < 1) :
    (∫ M, Real.exp ((Matrix.diagonal (fun i => (t i : ℂ)) * M).trace.re) ∂eowWishart d) =
      ∏ i, (1 - t i)⁻¹ ^ d := by
  classical
  rw [eowWishart, integral_map (eowFullGram_measurable d).aemeasurable
    (eow_trace_exponent_measurable _).aestronglyMeasurable]
  simp_rw [gram_diagonal_pair, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (f := fun p : Fin d × I =>
    fun z : ℂ => Real.exp (t p.2 * Complex.normSq z))]
  simp_rw [standard_eow_square_transform _ (ht _), Fintype.prod_prod_type]
  rw [Finset.prod_comm]
  simp

private def eowColumnMix (d : ℕ) (U : Matrix.unitaryGroup I ℂ) : Matrix.unitaryGroup (Fin d × I) ℂ :=
  ⟨(1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ U.val, Matrix.mem_unitaryGroup_iff'.mpr (by
    change ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ U.val)ᴴ * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ U.val) = 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
      Matrix.one_mul, show U.valᴴ * U.val = 1 from U.property.1, Matrix.one_kronecker_one])⟩

private theorem eowColumnMix_apply (d : ℕ) (U : Matrix.unitaryGroup I ℂ) (X : Fin d × I → ℂ)
    (a : Fin d) (i : I) :
    ((eowColumnMix d U).val *ᵥ X) (a, i) = (U.val *ᵥ (fun j => X (a, j))) i := by
  simp [eowColumnMix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]

private theorem eowGram_rotate (d : ℕ) (U : Matrix.unitaryGroup I ℂ) (X : Fin d × I → ℂ) :
    eowFullGram d ((eowColumnMix d U).val *ᵥ X) = U.val * eowFullGram d X * U.valᴴ := by
  have hg (Y : Fin d × I → ℂ) : eowFullGram d Y =
      ∑ a : Fin d, Matrix.vecMulVec (fun i => Y (a, i)) (star (fun i => Y (a, i))) := by
    ext i j
    simp [eowFullGram, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [hg, hg, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  simp only [eowColumnMix_apply]

private theorem conjugate_eow_measurable (U : Matrix.unitaryGroup I ℂ) :
    Measurable (fun M : Matrix I I ℂ => U.val * M * U.valᴴ) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  simp only [Matrix.mul_apply]
  apply Finset.measurable_sum
  intro k _
  exact (Finset.measurable_sum _ fun a _ => measurable_const.mul (eow_measurable_matrix_entry a k)).mul
    measurable_const

theorem wishart_unitary_conjugation (d : ℕ) (U : Matrix.unitaryGroup I ℂ) :
    (eowWishart d).map (fun M => U.val * M * U.valᴴ) = eowWishart d := by
  have hmix : Measurable (fun X : Fin d × I → ℂ => (eowColumnMix d U).val *ᵥ X) := by
    apply measurable_pi_lambda
    intro p
    exact Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)
  unfold eowWishart
  rw [Measure.map_map (conjugate_eow_measurable U) (eowFullGram_measurable d)]
  have he : (fun M : Matrix I I ℂ => U.val * M * U.valᴴ) ∘ eowFullGram d =
      eowFullGram d ∘ (fun X => (eowColumnMix d U).val *ᵥ X) := by
    funext X
    exact (eowGram_rotate d U X).symm
  rw [he, ← Measure.map_map (eowFullGram_measurable d) hmix, eow_coordinates_unitary_map]

/-- Full matrix Laplace transform for the actual fixed-sector source. Hermitian
probes include every real linear test of its Hermitian Gram matrix. -/
theorem wishart_full_transform [Nonempty I] (d : ℕ) (T : Matrix I I ℂ)
    (hT : T.IsHermitian) (hn : ‖T‖ < 1) :
    (∫ M, Real.exp ((T * M).trace.re) ∂eowWishart d) = ((1 - T).det.re)⁻¹ ^ d := by
  classical
  let t (i : I) := hT.eigenvalues i
  let D := Matrix.diagonal (fun i => (t i : ℂ))
  let U := hT.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U
  have hφ : T = φ D := hT.spectral_theorem
  have ht (i : I) : t i < 1 := by
    have h : (t i : ℂ) ∈ spectrum ℂ T := by
      rw [hT.spectrum_eq_image_range]
      exact ⟨_, ⟨i, rfl⟩, rfl⟩
    have hnorm := (spectrum.norm_le_norm_of_mem h).trans_lt hn
    exact (le_abs_self (t i)).trans_lt (by simpa using hnorm)
  have htrace (M : Matrix I I ℂ) : (T * (U.val * M * U.valᴴ)).trace.re = (D * M).trace.re := by
    change (T * φ M).trace.re = _
    rw [hφ, ← map_mul φ, show φ (D * M) = U.val * (D * M) * U.valᴴ from rfl, Matrix.trace_mul_cycle,
      show U.valᴴ * U.val = 1 from U.property.1, Matrix.one_mul]
  have hd : (1 - T).det = (↑(∏ i, (1 - t i)) : ℂ) := by
    have h : (1 : Matrix I I ℂ) - T = φ (1 - D) := by simp [hφ]
    rw [h, show φ (1 - D) = U.val * (1 - D) * U.valᴴ from rfl, Matrix.det_mul, Matrix.det_mul,
      mul_comm (Matrix.det U.val), mul_assoc, ← Matrix.det_mul,
      show U.val * U.valᴴ = 1 from U.property.2, Matrix.det_one, mul_one,
      show (1 : Matrix I I ℂ) - D = Matrix.diagonal (fun i => (↑(1 - t i) : ℂ)) by
        ext i j
        by_cases hij : i = j <;> simp [D, hij],
      Matrix.det_diagonal, Complex.ofReal_prod]
  calc
    _ = ∫ M, Real.exp ((T * M).trace.re) ∂(eowWishart d).map (fun M => U.val * M * U.valᴴ) := by
      rw [wishart_unitary_conjugation]
    _ = ∫ M, Real.exp ((D * M).trace.re) ∂eowWishart d := by
      rw [integral_map (conjugate_eow_measurable U).aemeasurable
        (eow_trace_exponent_measurable T).aestronglyMeasurable]
      simp_rw [htrace]
    _ = _ := by
      rw [wishart_diagonal_transform d t ht, hd, Complex.ofReal_re, ← Finset.prod_inv_distrib,
        Finset.prod_pow]

/-- Coefficient of the sector tag to order `d` in the vacuum-normalized
topology generating series, retaining its boundary probe. -/
def mmSectorCoefficient (rate : ℝ≥0) (boundary : ℂ) (d : ℕ) : ℂ :=
  ((rate * boundary) ^ d / (d.factorial : ℂ)) / Complex.exp rate

/-- The determinant transform of the actual conditioned Gram draw is exactly
the ratio of topology coefficients in the same sector, for all Hermitian probes. -/
theorem mm_fixed_sector_transform [Nonempty I] (G d : ℕ) (S₀ : ℝ) (T : Matrix I I ℂ)
    (hT : T.IsHermitian) (hn : ‖T‖ < 1) :
    let rate := mmCutoffRate (Fintype.card I) S₀ G
    let law := (ProbabilityTheory.cond (mmTopologyLaw (I := I) rate)
      ({d} ×ˢ Set.univ)).map Prod.snd
    ((∫ M, Real.exp ((T * M).trace.re) ∂law : ℝ) : ℂ) =
      mmSectorCoefficient rate (Complex.exp (∑' n : ℕ, (T ^ n).trace / (n : ℂ))) d /
        mmSectorCoefficient rate 1 d := by
  dsimp only
  have hr := mmCutoffRate_pos (Fintype.card I) S₀ G
  rw [mm_conditioned_wishart hr, wishart_full_transform d T hT hn, mm_boundary_chain_sum T hT hn]
  have hdet : (((1 - T).det.re : ℝ) : ℂ) = (1 - T).det := by
    apply Complex.conj_eq_iff_re.mp
    have h := Matrix.det_conjTranspose ((1 : Matrix I I ℂ) - T)
    rw [((Matrix.isHermitian_one (α := ℂ) (n := I)).sub hT).eq] at h
    exact h.symm
  push_cast
  rw [hdet]
  let r : ℂ := mmCutoffRate (Fintype.card I) S₀ G
  have hrR : (0 : ℝ) < (mmCutoffRate (Fintype.card I) S₀ G : ℝ) := by exact_mod_cast hr
  have hr0 : r ≠ 0 := Complex.ofReal_ne_zero.mpr hrR.ne'
  have hn0 : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  change ((1 - T).det)⁻¹ ^ d = mmSectorCoefficient _ _ _ / mmSectorCoefficient _ _ _
  simp only [mmSectorCoefficient, mul_one, mul_pow]
  change ((1 - T).det)⁻¹ ^ d =
    ((r ^ d * ((1 - T).det)⁻¹ ^ d / (d.factorial : ℂ)) / Complex.exp r) /
      ((r ^ d / (d.factorial : ℂ)) / Complex.exp r)
  field_simp [hr0, hn0, Complex.exp_ne_zero]

#print axioms wishart_diagonal_transform
#print axioms wishart_unitary_conjugation
#print axioms wishart_full_transform
#print axioms mm_fixed_sector_transform

end SixBirdsBH.Replica.Gravitational
