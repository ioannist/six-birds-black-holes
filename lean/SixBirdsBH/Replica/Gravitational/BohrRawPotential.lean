import SixBirdsBH.Replica.Gravitational.BohrRawSpacing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecificLimits.Normed

/-! The exact old-source wall and Chebyshev potential used in the soft
clock's raw spacing calculation. -/
noncomputable section
open Polynomial Polynomial.Chebyshev Filter MeasureTheory Set
open scoped ENNReal

namespace SixBirdsBH.Replica.Gravitational

def bohrRawWallScale (q : ℝ) : ℝ := 2 / Real.sqrt (1 - q)

def bohrRawWallFactor (q : ℝ) : ℝ :=
  let lambdaQ := -Real.log q
  1 + min ((Real.cosh (lambdaQ / 2) - 1) / 4) (lambdaQ ^ 2 / 32)

def bohrRawPotentialTerm (q x : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * q ^ Nat.choose (n + 1) 2 *
    ((1 + q ^ (n + 1)) / ((n : ℝ) + 1)) *
    (T ℝ (2 * ((n : ℤ) + 1))).eval (x / bohrRawWallScale q)

def bohrRawPotential (q x : ℝ) : ℝ := - ∑' n, bohrRawPotentialTerm q x n

def bohrRawPotentialMajorantTerm (q : ℝ) (n : ℕ) : ℝ :=
  q ^ Nat.choose (n + 1) 2 * ((1 + q ^ (n + 1)) / ((n : ℝ) + 1)) *
    Real.cosh (2 * ((n : ℝ) + 1) * Real.arcosh (bohrRawWallFactor q))

def bohrRawPotentialMajorant (q : ℝ) : ℝ := ∑' n, bohrRawPotentialMajorantTerm q n

theorem bohr_raw_wall_factor_ge_one (q : ℝ) : 1 ≤ bohrRawWallFactor q := by
  unfold bohrRawWallFactor
  dsimp only
  exact le_add_of_nonneg_right (le_min
    (div_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)) (by norm_num)) (by positivity))

private theorem bohr_chebyshev_even_envelope (j : ℕ) {y L : ℝ} (hL : 1 ≤ L) (hy : |y| ≤ L) :
    |(T ℝ (2 * (j : ℤ))).eval y| ≤ Real.cosh (2 * (j : ℝ) * Real.arcosh L) := by
  by_cases hh : |y| ≤ 1
  · exact (abs_eval_T_real_le_one _ hh).trans (Real.one_le_cosh _)
  have hl : 1 ≤ |y| := le_of_lt (not_le.mp hh)
  have he : (T ℝ (2 * (j : ℤ))).eval y = (T ℝ (2 * (j : ℤ))).eval |y| := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, T_eval_neg, Int.negOnePow_even _ ⟨j, by ring⟩]
      simp
  rw [he, ← Real.cosh_arcosh hl, T_real_cosh, abs_of_nonneg (zero_le_one.trans (Real.one_le_cosh _))]
  apply Real.cosh_le_cosh.mpr
  have h₀ : 0 ≤ Real.arcosh |y| := Real.arcosh_nonneg hl
  have h₁ : 0 ≤ Real.arcosh L := Real.arcosh_nonneg hL
  have hArc : Real.arcosh |y| ≤ Real.arcosh L := by
    exact Real.strictMonoOn_arcosh.monotoneOn
      (zero_lt_one.trans_le hl) (zero_lt_one.trans_le hL) hy
  push_cast
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * (j : ℝ) * Real.arcosh |y|),
    abs_of_nonneg (by positivity : 0 ≤ 2 * (j : ℝ) * Real.arcosh L)]
  exact mul_le_mul_of_nonneg_left hArc (by positivity)

private theorem bohr_cosh_shift_le (u : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    Real.cosh (u + v) ≤ Real.cosh u * Real.exp v := by
  have h := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (show -v ≤ v by linarith)) (Real.exp_pos (-u)).le
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_add, neg_add, Real.exp_add]
  nlinarith only [h]

/-- Every fixed (q\in(0,1)) has a convergent majorant on the actual
wall. Its successive ratio is controlled by a geometric tail. -/
theorem bohr_raw_potential_majorant_summable {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    Summable (bohrRawPotentialMajorantTerm q) := by
  let a := Real.arcosh (bohrRawWallFactor q)
  let C := Real.exp (2 * a)
  let w := bohrRawPotentialMajorantTerm q
  have ha : 0 ≤ a := Real.arcosh_nonneg (bohr_raw_wall_factor_ge_one q)
  have hC : 0 < C := Real.exp_pos _
  have hnon (n : ℕ) : 0 ≤ w n := by unfold w bohrRawPotentialMajorantTerm; positivity
  have hratio (n : ℕ) : w (n + 1) ≤ q ^ (n + 1) * C * w n := by
    have hChoose : (n + 1 + 1).choose 2 = (n + 1).choose 2 + (n + 1) := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    have hqPower : q ^ (n + 1 + 1) ≤ q ^ (n + 1) := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) hq₁.le
    have hDiv : (1 + q ^ (n + 1 + 1)) / ((n : ℝ) + 1 + 1) ≤
        (1 + q ^ (n + 1)) / ((n : ℝ) + 1) :=
      div_le_div₀ (by positivity) (add_le_add_right hqPower 1) (by positivity) (by linarith)
    have hCos : Real.cosh (2 * ((n : ℝ) + 1 + 1) * a) ≤ Real.cosh (2 * ((n : ℝ) + 1) * a) * C := by
      rw [show 2 * ((n : ℝ) + 1 + 1) * a = 2 * ((n : ℝ) + 1) * a + 2 * a by ring]
      exact bohr_cosh_shift_le _ (by positivity)
    unfold w bohrRawPotentialMajorantTerm
    rw [hChoose, pow_add, Nat.cast_add, Nat.cast_one]
    have hf := mul_le_mul hDiv hCos (by positivity) (by positivity)
    have hg := mul_le_mul_of_nonneg_left hf (show 0 ≤ q ^ (n + 1).choose 2 * q ^ (n + 1) by positivity)
    convert hg using 1 <;> ring
  have hlim : Tendsto (fun n : ℕ => q ^ (n + 1) * C) atTop (nhds 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁
    simpa [pow_succ, mul_assoc] using ht.mul_const (q * C)
  have hev : ∀ᶠ n : ℕ in atTop, q ^ (n + 1) * C < 1 / 2 :=
    (tendsto_order.mp hlim).2 _ (by norm_num)
  apply summable_of_ratio_norm_eventually_le (show (1 / 2 : ℝ) < 1 by norm_num)
  filter_upwards [hev] with n hn
  rw [Real.norm_of_nonneg (hnon _), Real.norm_of_nonneg (hnon _)]
  exact (hratio n).trans (mul_le_mul_of_nonneg_right hn.le (hnon n))

theorem bohr_raw_potential_wall_bound {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {x : ℝ}
    (hx : |x| ≤ bohrRawWallScale q * bohrRawWallFactor q) :
    |bohrRawPotential q x| ≤ bohrRawPotentialMajorant q := by
  have hs : 0 < bohrRawWallScale q :=
    div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hq₁))
  have hy : |x / bohrRawWallScale q| ≤ bohrRawWallFactor q := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, mul_comm]
    exact hx
  have hb (n : ℕ) : |bohrRawPotentialTerm q x n| ≤ bohrRawPotentialMajorantTerm q n := by
    unfold bohrRawPotentialTerm bohrRawPotentialMajorantTerm
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hq₀]
    rw [abs_of_nonneg (by positivity : 0 ≤ (1 + q ^ (n + 1)) / ((n : ℝ) + 1))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using bohr_chebyshev_even_envelope (n + 1) (bohr_raw_wall_factor_ge_one q) hy
  have hsum := bohr_raw_potential_majorant_summable hq₀ hq₁
  have hsumterms : Summable (bohrRawPotentialTerm q x) := Summable.of_norm_bounded hsum
    (fun n => by simpa [Real.norm_eq_abs] using hb n)
  rw [bohrRawPotential, abs_neg]
  exact (by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsumterms.norm :
      |∑' n, bohrRawPotentialTerm q x n| ≤ ∑' n, |bohrRawPotentialTerm q x n|).trans
    (hsumterms.abs.tsum_le_tsum hb hsum)

/-- The exact ordered marginal's specified spacing threshold, with the
finite wall and the actual Chebyshev potential included. -/
theorem bohr_soft_actual_raw_spacing {D : ℕ} (hD : 2 ≤ D) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let s := bohrRawSafeSpacing D (2 * b) (bohrRawPotentialMajorant q)
    (∫⁻ x in bohrOrderedSpectrum D (-b) b ∩ bohrRawAdjacentGaps D s,
      ENNReal.ofReal (bohrRawDensityWeight (bohrRawPotential q) x)) /
        bohrRawPartition D (bohrRawPotential q) (-b) b ≤ ENNReal.ofReal (1 / (D : ℝ)) := by
  let b := bohrRawWallScale q * bohrRawWallFactor q
  have hb : 0 < b := mul_pos (div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hq₁)))
    (zero_lt_one.trans_le (bohr_raw_wall_factor_ge_one q))
  have hseg : -b < b := by linarith
  have hV (x : ℝ) (hx : x ∈ Set.Icc (-b) b) : |bohrRawPotential q x| ≤ bohrRawPotentialMajorant q :=
    bohr_raw_potential_wall_bound hq₀ hq₁ (abs_le.mpr hx)
  have h := bohr_raw_safe_spacing_probability hD (bohrRawPotential q) hseg hV
  simpa only [sub_neg_eq_add, ← two_mul] using h

theorem bohr_soft_actual_raw_spacing_normalized {D : ℕ} (hD : 2 ≤ D)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let s := bohrRawSafeSpacing D (2 * b) (bohrRawPotentialMajorant q)
    let law := bohrRawSpectrumLaw D (bohrRawPotential q) (-b) b
    IsProbabilityMeasure law ∧ law (bohrRawAdjacentGaps D s) ≤ ENNReal.ofReal (1 / (D : ℝ)) := by
  let b := bohrRawWallScale q * bohrRawWallFactor q
  let s := bohrRawSafeSpacing D (2 * b) (bohrRawPotentialMajorant q)
  have hb : 0 < b := mul_pos (div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hq₁)))
    (zero_lt_one.trans_le (bohr_raw_wall_factor_ge_one q))
  have hseg : -b < b := by linarith
  have hV (x : ℝ) (hx : x ∈ Set.Icc (-b) b) : |bohrRawPotential q x| ≤ bohrRawPotentialMajorant q :=
    bohr_raw_potential_wall_bound hq₀ hq₁ (abs_le.mpr hx)
  change IsProbabilityMeasure (bohrRawSpectrumLaw D (bohrRawPotential q) (-b) b) ∧ _
  refine ⟨bohr_raw_spectrum_probability (by omega) (bohrRawPotential q) hseg hV, ?_⟩
  change bohrRawSpectrumLaw D (bohrRawPotential q) (-b) b (bohrRawAdjacentGaps D s) ≤ _
  rw [bohr_raw_spectrum_law_apply _ _ _ (bohrRawAdjacentGaps_measurable D s)]
  exact bohr_soft_actual_raw_spacing hD hq₀ hq₁

#print axioms bohr_raw_wall_factor_ge_one
#print axioms bohr_raw_potential_majorant_summable
#print axioms bohr_raw_potential_wall_bound
#print axioms bohr_soft_actual_raw_spacing
#print axioms bohr_soft_actual_raw_spacing_normalized

end SixBirdsBH.Replica.Gravitational
