import SixBirdsBH.Replica.Gravitational.BohrSoftClock
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The exact norm of the soft source's common matrix direction is
bounded by one. The old source's second moment can then set a deterministic
norm ceiling for the perturbed source. -/
noncomputable section
open Matrix Finset MeasureTheory
open scoped Matrix BigOperators NNReal ENNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

def softBohrDirection (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  fun j i => if j = i then 0 else (((D : ℝ)⁻¹ : ℝ) : ℂ)

theorem soft_bohr_direction_norm {D : ℕ} (hD : 0 < D) : ‖softBohrDirection D‖ ≤ 1 := by
  let d : ℝ := (D : ℝ)⁻¹
  let P : Matrix (Fin D) (Fin D) ℂ := fun _ _ => (d : ℂ)
  let Q : Matrix (Fin D) (Fin D) ℂ := 1 - P
  let T := softBohrDirection D
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hD'₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hd : 0 ≤ d := inv_nonneg.mpr hD'.le
  have hd₁ : d ≤ 1 := inv_le_one_of_one_le₀ hD'₁
  have hPstar : Pᴴ = P := by ext i j; simp [P, Matrix.conjTranspose_apply]
  have hP : P * P = P := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ _k : Fin D, (d : ℂ) * (d : ℂ)) = (d : ℂ)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    dsimp [d]
    field_simp [hD'.ne']
  have hQstar : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_sub, hPstar]
  have hQ : Q * Q = Q := by
    dsimp [Q]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP, sub_self, sub_zero]
  have hPQ : P * Q = 0 := by simp [Q, Matrix.mul_sub, hP]
  have hQP : Q * P = 0 := by simp [Q, Matrix.sub_mul, hP]
  have hT₀ : T = P - d • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    ext i j
    by_cases h : i = j <;>
      simp [T, softBohrDirection, P, d, Matrix.one_apply, Matrix.smul_apply, Complex.real_smul, h]
  have hT : T = (1 - d) • P - d • Q := by
    rw [hT₀]
    change P - d • 1 = (1 - d) • P - d • (1 - P)
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hTstar : Tᴴ = T := by
    rw [hT, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      star_trivial, star_trivial, hPstar, hQstar]
  have hGram : Tᴴ * T = (1 - d) ^ 2 • P + d ^ 2 • Q := by
    rw [hTstar, hT]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hP, hQ, hPQ, hQP,
      smul_zero, sub_zero, zero_sub, smul_neg, sub_neg_eq_add, smul_smul, pow_two]
  have hPpos : P.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self P
    rwa [hPstar, hP] at h
  have hQpos : Q.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self Q
    rwa [hQstar, hQ] at h
  have h₁ : 0 ≤ 1 - (1 - d) ^ 2 := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hd₁)]
  have h₂ : 0 ≤ 1 - d ^ 2 := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hd₁)]
  have hdefect : (1 - Tᴴ * T).PosSemidef := by
    have h := (hPpos.smul h₁).add (hQpos.smul h₂)
    rw [hGram]
    convert h using 1
    rw [sub_smul, sub_smul, one_smul, one_smul]
    have hsum : P + Q = 1 := by dsimp [Q]; abel
    rw [← hsum]
    abel
  letI : CStarAlgebra (Matrix (Fin D) (Fin D) ℂ) := {}
  have hnorm := (CStarAlgebra.norm_le_iff_le_algebraMap (Tᴴ * T) zero_le_one
    (Matrix.posSemidef_conjTranspose_mul_self T).nonneg).mpr (by
      rw [map_one]
      exact Matrix.le_iff.mpr hdefect)
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hnorm
  exact le_of_not_gt fun h => by nlinarith [mul_pos (sub_pos.mpr h) (by linarith : 0 < ‖T‖ + 1)]

theorem soft_bohr_perturbation_norm {D : ℕ} (hD : 0 < D) (B : Matrix (Fin D) (Fin D) ℂ)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc 1 2) :
    ‖softBohrCoupling B ξ‖ ≤ ‖B‖ + 2 * plusBohrEpsilon D := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hε : 0 ≤ plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
  have hξ₀ : 0 ≤ ξ := zero_le_one.trans hξ.1
  have he : softBohrCoupling B ξ = B + (plusBohrEpsilon D * ξ) • softBohrDirection D := by
    ext j i
    simp only [softBohrCoupling, Matrix.add_apply, Matrix.smul_apply, softBohrDirection]
    by_cases h : j = i
    · simp [h]
    · simp only [if_neg h, Complex.real_smul, ← Complex.ofReal_mul]
      congr 2
      ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hε hξ₀)]
  exact (mul_le_of_le_one_right (mul_nonneg hε hξ₀) (soft_bohr_direction_norm hD)).trans
    (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hξ.2 hε)

theorem soft_bohr_norm_tail {W : Type*} [MeasurableSpace W] (μ : Measure W) {D : ℕ} (hD : 0 < D)
    (B : W → Matrix (Fin D) (Fin D) ℂ) (hB : Measurable fun x => ‖B x‖) {M : ℝ}
    (hM : 0 < M) (hMoment : (∫⁻ x, ENNReal.ofReal (‖B x‖ ^ 2) ∂μ) ≤ ENNReal.ofReal (M ^ 2)) :
    μ {x | M * Real.sqrt (D : ℝ) < ‖B x‖} ≤ ENNReal.ofReal (1 / (D : ℝ)) := by
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  let b := M ^ 2 * (D : ℝ)
  have hb : 0 < b := mul_pos (sq_pos_of_pos hM) hD'
  have hs : (M * Real.sqrt (D : ℝ)) ^ 2 = b := by
    rw [mul_pow, Real.sq_sqrt hD'.le]
  have hsub : {x | M * Real.sqrt (D : ℝ) < ‖B x‖} ⊆
      {x | ENNReal.ofReal b ≤ ENNReal.ofReal (‖B x‖ ^ 2)} := by
    intro x h
    apply ENNReal.ofReal_le_ofReal
    rw [← hs]
    exact pow_le_pow_left₀ (by positivity) h.le 2
  refine (measure_mono hsub).trans ?_
  have hY : AEMeasurable (fun x => ENNReal.ofReal (‖B x‖ ^ 2)) μ :=
    (ENNReal.measurable_ofReal.comp (hB.pow_const 2)).aemeasurable
  calc
    _ ≤ (∫⁻ x, ENNReal.ofReal (‖B x‖ ^ 2) ∂μ) / ENNReal.ofReal b :=
      meas_ge_le_lintegral_div hY (ENNReal.ofReal_pos.mpr hb).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (M ^ 2) / ENNReal.ofReal b := ENNReal.div_le_div_right hMoment _
    _ = _ := by
      rw [← ENNReal.ofReal_div_of_pos hb]
      congr 1
      dsimp [b]
      field_simp [hM.ne', hD'.ne']

#print axioms soft_bohr_direction_norm
#print axioms soft_bohr_perturbation_norm
#print axioms soft_bohr_norm_tail

end SixBirdsBH.Replica.Gravitational
