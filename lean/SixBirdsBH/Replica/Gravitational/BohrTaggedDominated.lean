import SixBirdsBH.Replica.Gravitational.BohrTaggedInstrument
import SixBirdsBH.Replica.Gravitational.BohrDecoderNorm
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-! A clock-independent rate-moment bound for averaging the tagged
records over the actual finite-dimensional source ensemble. -/
noncomputable section
open Matrix Finset SixBirdsQGGR SixBirdsBH.Replica.Scrambling
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem bohr_kick_ratio_mem {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    emissionTickFactor δ r / δ ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hr : 0 < r
  · rw [emissionTickFactor, if_pos hr]
    have h₀ : Real.exp (-δ * r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [mul_pos hδ hr])
    have h₁ : 1 - Real.exp (-δ * r) ≤ δ * r := by
      linarith [Real.add_one_le_exp (-δ * r)]
    refine ⟨div_nonneg (div_nonneg (sub_nonneg.mpr h₀) hr.le) hδ.le, ?_⟩
    rw [div_le_one hδ, div_le_iff₀ hr]
    exact h₁
  · simp [emissionTickFactor, hr, hδ.ne']

private theorem bohr_scaled_kick_norm (R : Matrix I I ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ‖cfc (fun x => Real.sqrt (emissionTickFactor δ x / δ)) R‖ ≤ 1 := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  apply norm_cfc_le (by norm_num)
  intro x _
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by norm_num), one_pow]
  exact (bohr_kick_ratio_mem hδ x).2

private theorem bohr_weighted_gram_le {K : Type*} [Fintype K]
    (A : K → Matrix I I ℂ) (tag : K → ℝ) (htag : ∀ k, tag k ≤ 1) :
    (∑ k, tag k • ((A k)ᴴ * A k)) ≤ ∑ k, (A k)ᴴ * A k := by
  apply Matrix.le_iff.mpr
  rw [← Finset.sum_sub_distrib]
  apply Matrix.posSemidef_sum
  intro k _
  simpa only [sub_smul, one_smul] using
    (Matrix.posSemidef_conjTranspose_mul_self (A k)).smul (sub_nonneg.mpr (htag k))

/-- At any positive physical tick the normalized tagged CP map has
trace norm bounded by the original emission operator rate. -/
theorem bohr_scaled_tag_map_rate_bound (E : I → ℝ) (O : Matrix I I ℂ)
    (g Ω : ℝ) {δ : ℝ} (hδ : 0 < δ) (tag : EmissionFrequency E → ℝ)
    (htag : ∀ k, tag k ∈ Set.Icc (0 : ℝ) 1) (X : Matrix I I ℂ) :
    traceNorm (bohrTagMap (bohrScaledTaggedOperation E O g Ω δ) tag X) ≤
      ‖bohrEmissionRate E O g Ω‖ * traceNorm X := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  let L := bohrEmissionOperator E O g Ω
  let R := bohrEmissionRate E O g Ω
  let U := emissionFreePhase E δ
  let K := cfc (fun x => Real.sqrt (emissionTickFactor δ x / δ)) R
  let A (k : EmissionFrequency E) : Matrix I I ℂ :=
    (Real.sqrt (tag k) : ℂ) • (U * L k * K)
  let S := ∑ k, tag k • ((L k)ᴴ * L k)
  have hU : Uᴴ * U = 1 := emission_free_phase_unitary E δ
  have hK : ‖K‖ ≤ 1 := bohr_scaled_kick_norm R hδ
  have hS : S ≤ R := bohr_weighted_gram_le L tag (fun k => (htag k).2)
  have hR : R ≤ ‖R‖ • (1 : Matrix I I ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (CStarAlgebra.norm_le_iff_le_algebraMap R (norm_nonneg _)
      (bohr_emission_rate_positive E O g Ω).nonneg).mp le_rfl
  have hKK : Kᴴ * K ≤ (1 : Matrix I I ℂ) := by
    have hn : ‖Kᴴ * K‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose_mul_self]
      exact mul_le_one₀ hK (norm_nonneg _) hK
    simpa only [map_one] using (CStarAlgebra.norm_le_iff_le_algebraMap _ zero_le_one
      (Matrix.posSemidef_conjTranspose_mul_self K).nonneg).mp hn
  have hsum : (∑ k, (A k)ᴴ * A k) = Kᴴ * S * K := by
    dsimp only [S]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    have hs : (Real.sqrt (tag k) : ℂ) * (Real.sqrt (tag k) : ℂ) = (tag k : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (htag k).1
    simp only [A, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hs, Matrix.conjTranspose_mul]
    have he : Kᴴ * ((L k)ᴴ * Uᴴ) * (U * L k * K) = Kᴴ * ((L k)ᴴ * L k) * K := by
      calc
        _ = Kᴴ * (L k)ᴴ * (Uᴴ * U) * L k * K := by noncomm_ring
        _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc Kᴴ (L k)ᴴ (L k)]
    rw [he]
    rfl
  have hGram : (∑ k, (A k)ᴴ * A k) ≤ ‖R‖ • (1 : Matrix I I ℂ) := by
    rw [hsum]
    calc
      _ ≤ Kᴴ * (‖R‖ • (1 : Matrix I I ℂ)) * K := by
        have h := Matrix.le_iff.mp (hS.trans hR)
        apply Matrix.le_iff.mpr
        simpa only [Matrix.mul_sub, Matrix.sub_mul] using h.conjTranspose_mul_mul_same K
      _ = ‖R‖ • (Kᴴ * K) := by simp
      _ ≤ _ := smul_le_smul_of_nonneg_left hKK (norm_nonneg _)
  have hmap : krausMap A X = bohrTagMap (bohrScaledTaggedOperation E O g Ω δ) tag X := by
    unfold krausMap bohrTagMap
    apply Finset.sum_congr rfl
    intro k _
    have hs : (Real.sqrt (tag k) : ℂ) * (Real.sqrt (tag k) : ℂ) = (tag k : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (htag k).1
    simp only [A, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hs, bohrScaledTaggedOperation, U, L, K, R]
  rw [← hmap]
  exact bohr_kraus_trace_norm_bound A (norm_nonneg _) hGram X

#print axioms bohr_scaled_tag_map_rate_bound

end SixBirdsBH.Replica.Gravitational
