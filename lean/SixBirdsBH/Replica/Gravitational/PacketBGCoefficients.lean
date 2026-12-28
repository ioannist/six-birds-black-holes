import SixBirdsBH.Replica.Gravitational.PacketBGExpansion
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Fixed-`ℓ` Asymptotic Coefficient Uniqueness and Weighted RH–BG Comparison

Establishes the fixed-`ℓ` coefficient identification and parity cancellation bridge between
the Borot–Guionnet Proposition 1.1 expansion (`PacketBGExpansion.BGProp11Input`) and an
oracle-free weighted contour expansion interface (`WeightedRHFixedEllExpansion`) on the
identical finite-`M` hard-wall law `nativeWallLaw (canonicalHeatQ lam) M`:

1. Elementary asymptotic coefficient uniqueness (`asymptotic_coeff_unique_one_point` through
   `M^{-2}`, `asymptotic_coeff_unique_two_point` through `M^{-1}`) by successive subtraction
   and power scaling.
2. Weighted edge polynomials `W_p(x) = (a^2 - x^2)^10000 p(x)`, their entire complex
   extensions `W_p^ℂ`, and exact identification of real and complex linear statistics on
   `nativeWallLaw`.
3. The weighted `C^{24}([-b, b])` norm `c24Norm` on the hard wall `[-b, b]` and the
   oracle-free fixed-`ℓ` contour expansion record `WeightedRHFixedEllExpansion` (encoding
   only the finite-`M` expansion on weighted polynomials and `c24Norm`-continuity of its
   coefficient functionals, with zero assumed parity cancellations or evaluated values).
4. Exact BG–RH coefficient identity and parity vanishing on all weighted polynomials:
   `rh.meanCoeff 0 (W_p) = 0`, `rh.meanCoeff 2 (W_p) = 0`, and `rh.covCoeff 1 (W_p) (W_r) = 0`,
   together with equality of the surviving `M, M^{-1}` mean and `M^0` covariance coefficients.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.PacketBG

open MeasureTheory Set Filter Real Complex Polynomial
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.CanonicalPacketTilt
open SixBirdsBH.Replica.Gravitational.BohrSpectralQuantiles
open SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn
open scoped ENNReal Topology BigOperators Real

set_option maxHeartbeats 1000000

/-! ### Section 1: Elementary Asymptotic Coefficient Uniqueness -/

section CoefficientUniqueness

private theorem tendsto_natCast_inv_zero : Tendsto (fun M : ℕ => ((M : ℝ)⁻¹)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private theorem tendsto_complex_natCast_inv_zero :
    Tendsto (fun M : ℕ => ((M : ℂ)⁻¹)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [norm_inv, Complex.norm_natCast] using tendsto_natCast_inv_zero

private theorem eq_zero_of_norm_tendsto_zero {c : ℂ}
    (h : Tendsto (fun _ : ℕ => c) atTop (𝓝 0)) : c = 0 :=
  tendsto_nhds_unique tendsto_const_nhds h

/-- Uniqueness of asymptotic coefficients `(M, 1, M^{-1}, M^{-2})` for a complex sequence
with `o(M^{-2})` remainder. -/
theorem asymptotic_coeff_unique_one_point {u : ℕ → ℂ} {a₁ a₀ a_1 a_2 b₁ b₀ b_1 b_2 : ℂ}
    (ha : Tendsto (fun M : ℕ => ((M : ℝ) ^ (2 : ℕ)) *
      ‖u M - ((M : ℂ) * a₁ + a₀ + (M : ℂ)⁻¹ * a_1 + ((M : ℂ) ^ (2 : ℕ))⁻¹ * a_2)‖) atTop (𝓝 0))
    (hb : Tendsto (fun M : ℕ => ((M : ℝ) ^ (2 : ℕ)) *
      ‖u M - ((M : ℂ) * b₁ + b₀ + (M : ℂ)⁻¹ * b_1 + ((M : ℂ) ^ (2 : ℕ))⁻¹ * b_2)‖) atTop (𝓝 0)) :
    a₁ = b₁ ∧ a₀ = b₀ ∧ a_1 = b_1 ∧ a_2 = b_2 := by
  let d₁ := a₁ - b₁
  let d₀ := a₀ - b₀
  let d_1 := a_1 - b_1
  let d_2 := a_2 - b_2
  let rem : ℕ → ℂ := fun M =>
    (M : ℂ) * d₁ + d₀ + (M : ℂ)⁻¹ * d_1 + ((M : ℂ) ^ (2 : ℕ))⁻¹ * d_2
  have hrem : Tendsto (fun M : ℕ => ((M : ℝ) ^ (2 : ℕ)) * ‖rem M‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun M => mul_nonneg (by positivity) (norm_nonneg _)) (fun M => ?_)
      (by simpa [add_zero] using ha.add hb)
    let A : ℂ := (M : ℂ) * a₁ + a₀ + (M : ℂ)⁻¹ * a_1 + ((M : ℂ) ^ (2 : ℕ))⁻¹ * a_2
    let B : ℂ := (M : ℂ) * b₁ + b₀ + (M : ℂ)⁻¹ * b_1 + ((M : ℂ) ^ (2 : ℕ))⁻¹ * b_2
    have hsplit : rem M = (u M - B) - (u M - A) := by
      dsimp only [rem, d₁, d₀, d_1, d_2, A, B]; ring
    rw [hsplit]
    calc ((M : ℝ) ^ (2 : ℕ)) * ‖(u M - B) - (u M - A)‖
        ≤ ((M : ℝ) ^ (2 : ℕ)) * (‖u M - B‖ + ‖u M - A‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ = ((M : ℝ) ^ (2 : ℕ)) * ‖u M - A‖ + ((M : ℝ) ^ (2 : ℕ)) * ‖u M - B‖ := by ring
  have hinv := tendsto_natCast_inv_zero
  have hcinv := tendsto_complex_natCast_inv_zero
  -- Step 1: `a₁ = b₁` via dividing by `M^3`
  have hd1 : d₁ = 0 := by
    have h1 : Tendsto (fun M : ℕ => ((M : ℝ) ^ (3 : ℕ))⁻¹ * (((M : ℝ) ^ (2 : ℕ)) * ‖rem M‖)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun M : ℕ => ((M : ℝ) ^ (3 : ℕ))⁻¹) atTop (𝓝 0) := by
        simpa [inv_pow] using hinv.pow 3
      simpa [mul_zero] using h3.mul hrem
    have h1' : Tendsto (fun M : ℕ => ‖(M : ℂ)⁻¹ * rem M‖) atTop (𝓝 0) := by
      refine h1.congr' ((eventually_ge_atTop 1).mono fun M hM => ?_)
      have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      dsimp only
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      field_simp [hMp.ne']
    have h1c : Tendsto (fun M : ℕ => (M : ℂ)⁻¹ * rem M) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr h1'
    have h1_rhs : Tendsto (fun M : ℕ => (M : ℂ)⁻¹ * rem M) atTop (𝓝 d₁) := by
      have hlim : Tendsto (fun M : ℕ =>
          d₁ + (M : ℂ)⁻¹ * d₀ + ((M : ℂ)⁻¹ ^ 2) * d_1 + ((M : ℂ)⁻¹ ^ 3) * d_2) atTop (𝓝 d₁) := by
        have h0 : Tendsto (fun M : ℕ => (M : ℂ)⁻¹ * d₀) atTop (𝓝 0) := by
          simpa [zero_mul] using hcinv.mul_const d₀
        have h2 : Tendsto (fun M : ℕ => ((M : ℂ)⁻¹ ^ 2) * d_1) atTop (𝓝 0) := by
          simpa [zero_pow, zero_mul] using (hcinv.pow 2).mul_const d_1
        have h3 : Tendsto (fun M : ℕ => ((M : ℂ)⁻¹ ^ 3) * d_2) atTop (𝓝 0) := by
          simpa [zero_pow, zero_mul] using (hcinv.pow 3).mul_const d_2
        simpa [add_zero] using ((tendsto_const_nhds.add h0).add h2).add h3
      refine hlim.congr' ((eventually_ge_atTop 1).mono fun M hM => ?_)
      have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
      dsimp only [rem]
      field_simp [hMc]
    exact tendsto_nhds_unique h1_rhs h1c
  -- Step 2: `a₀ = b₀` via dividing by `M^2`
  have hd0 : d₀ = 0 := by
    have h2 : Tendsto (fun M : ℕ => ((M : ℝ) ^ (2 : ℕ))⁻¹ * (((M : ℝ) ^ (2 : ℕ)) * ‖rem M‖)) atTop (𝓝 0) := by
      have hinv2 : Tendsto (fun M : ℕ => ((M : ℝ) ^ (2 : ℕ))⁻¹) atTop (𝓝 0) := by
        simpa [inv_pow] using hinv.pow 2
      simpa [mul_zero] using hinv2.mul hrem
    have h2' : Tendsto (fun M : ℕ => ‖rem M‖) atTop (𝓝 0) := by
      refine h2.congr' ((eventually_ge_atTop 1).mono fun M hM => ?_)
      have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      field_simp [hMp.ne']
    have h2c : Tendsto (fun M : ℕ => rem M) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr h2'
    have h2_rhs : Tendsto (fun M : ℕ => rem M) atTop (𝓝 d₀) := by
      have hlim : Tendsto (fun M : ℕ => d₀ + (M : ℂ)⁻¹ * d_1 + ((M : ℂ)⁻¹ ^ 2) * d_2) atTop (𝓝 d₀) := by
        have h1 : Tendsto (fun M : ℕ => (M : ℂ)⁻¹ * d_1) atTop (𝓝 0) := by
          simpa [zero_mul] using hcinv.mul_const d_1
        have h2 : Tendsto (fun M : ℕ => ((M : ℂ)⁻¹ ^ 2) * d_2) atTop (𝓝 0) := by
          simpa [zero_pow, zero_mul] using (hcinv.pow 2).mul_const d_2
        simpa [add_zero] using (tendsto_const_nhds.add h1).add h2
      refine hlim.congr fun M => ?_
      dsimp only [rem]
      rw [hd1, mul_zero, zero_add, inv_pow]
    exact tendsto_nhds_unique h2_rhs h2c
  -- Step 3: `a_1 = b_1` via dividing by `M`
  have hd_1 : d_1 = 0 := by
    have h3 : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * (((M : ℝ) ^ (2 : ℕ)) * ‖rem M‖)) atTop (𝓝 0) := by
      simpa [mul_zero] using hinv.mul hrem
    have h3' : Tendsto (fun M : ℕ => ‖(M : ℂ) * rem M‖) atTop (𝓝 0) := by
      refine h3.congr' ((eventually_ge_atTop 1).mono fun M hM => ?_)
      have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      dsimp only
      rw [norm_mul, Complex.norm_natCast]
      field_simp [hMp.ne']
    have h3c : Tendsto (fun M : ℕ => (M : ℂ) * rem M) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr h3'
    have h3_rhs : Tendsto (fun M : ℕ => (M : ℂ) * rem M) atTop (𝓝 d_1) := by
      have hlim : Tendsto (fun M : ℕ => d_1 + (M : ℂ)⁻¹ * d_2) atTop (𝓝 d_1) := by
        have h1 : Tendsto (fun M : ℕ => (M : ℂ)⁻¹ * d_2) atTop (𝓝 0) := by
          simpa [zero_mul] using hcinv.mul_const d_2
        simpa [add_zero] using tendsto_const_nhds.add h1
      refine hlim.congr' ((eventually_ge_atTop 1).mono fun M hM => ?_)
      have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
      dsimp only [rem]
      rw [hd1, hd0, mul_zero, add_zero, zero_add]
      field_simp [hMc]
    exact tendsto_nhds_unique h3_rhs h3c
  -- Step 4: `a_2 = b_2` directly from `M^2 * ‖rem M‖ → 0`
  have hd_2 : d_2 = 0 := by
    have h4 : Tendsto (fun _ : ℕ => ‖d_2‖) atTop (𝓝 0) := by
      refine hrem.congr' ((eventually_ge_atTop 1).mono fun M hM => ?_)
      have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      dsimp only [rem]
      rw [hd1, hd0, hd_1, mul_zero, mul_zero, add_zero, zero_add, zero_add,
        norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      field_simp [hMp.ne']
    exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h4)
  exact ⟨sub_eq_zero.mp hd1, sub_eq_zero.mp hd0, sub_eq_zero.mp hd_1, sub_eq_zero.mp hd_2⟩

/-- Uniqueness of asymptotic coefficients `(1, M^{-1})` for a complex sequence with `o(M^{-1})`
remainder. -/
theorem asymptotic_coeff_unique_two_point {v : ℕ → ℂ} {a₀ a₁ b₀ b₁ : ℂ}
    (ha : Tendsto (fun M : ℕ => (M : ℝ) * ‖v M - (a₀ + (M : ℂ)⁻¹ * a₁)‖) atTop (𝓝 0))
    (hb : Tendsto (fun M : ℕ => (M : ℝ) * ‖v M - (b₀ + (M : ℂ)⁻¹ * b₁)‖) atTop (𝓝 0)) :
    a₀ = b₀ ∧ a₁ = b₁ := by
  let d₀ := a₀ - b₀
  let d₁ := a₁ - b₁
  let rem : ℕ → ℂ := fun M => d₀ + (M : ℂ)⁻¹ * d₁
  have hrem : Tendsto (fun M : ℕ => (M : ℝ) * ‖rem M‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun M => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (fun M => ?_)
      (by simpa [add_zero] using ha.add hb)
    have hsplit : rem M = (v M - (b₀ + (M : ℂ)⁻¹ * b₁)) - (v M - (a₀ + (M : ℂ)⁻¹ * a₁)) := by
      dsimp only [rem, d₀, d₁]; ring
    rw [hsplit]
    calc (M : ℝ) * ‖(v M - _) - (v M - _)‖
        ≤ (M : ℝ) * (‖v M - _‖ + ‖v M - _‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Nat.cast_nonneg _)
      _ = (M : ℝ) * ‖v M - (a₀ + (M : ℂ)⁻¹ * a₁)‖ + (M : ℝ) * ‖v M - (b₀ + (M : ℂ)⁻¹ * b₁)‖ := by ring
  have hd0 : d₀ = 0 := by
    have h1 : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ((M : ℝ) * ‖rem M‖)) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_natCast_inv_zero.mul hrem
    have h1' : Tendsto (fun M : ℕ => ‖rem M‖) atTop (𝓝 0) := by
      refine h1.congr' ((eventually_ge_atTop 1).mono fun M hM => ?_)
      have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      field_simp [hMp.ne']
    have h1c : Tendsto (fun M : ℕ => rem M) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr h1'
    have h1_rhs : Tendsto (fun M : ℕ => rem M) atTop (𝓝 d₀) := by
      have h1 : Tendsto (fun M : ℕ => (M : ℂ)⁻¹ * d₁) atTop (𝓝 0) := by
        simpa [zero_mul] using tendsto_complex_natCast_inv_zero.mul_const d₁
      simpa [rem, add_zero] using tendsto_const_nhds.add h1
    exact tendsto_nhds_unique h1_rhs h1c
  have hd1 : d₁ = 0 := by
    have h2 : Tendsto (fun _ : ℕ => ‖d₁‖) atTop (𝓝 0) := by
      refine hrem.congr' ((eventually_ge_atTop 1).mono fun M hM => ?_)
      have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      dsimp only [rem]
      rw [hd0, zero_add, norm_mul, norm_inv, Complex.norm_natCast]
      field_simp [hMp.ne']
    exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h2)
  exact ⟨sub_eq_zero.mp hd0, sub_eq_zero.mp hd1⟩

end CoefficientUniqueness

/-! ### Section 2: Weighted Edge Polynomials and Real/Complex Linear Statistics -/

section WeightedTests

/-- Edge-vanishing exponent `10000` for the weighted test space `W_h(x) = (a^2 - x^2)^10000 h(x)`. -/
def edgeWeightExponent : ℕ := 10000

/-- Weighted test function `W_h(x) = (a^2 - x^2)^10000 h(x)`. -/
def weightedEdge (a : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (a ^ 2 - x ^ 2) ^ edgeWeightExponent * h x

/-- Weighted edge polynomial `W_p(x) = (a^2 - x^2)^10000 p(x)`. -/
def weightedEdgePoly (a : ℝ) (p : Polynomial ℝ) (x : ℝ) : ℝ :=
  weightedEdge a (fun t => p.eval t) x

/-- Entire complexification `W_p^ℂ(z) = (a^2 - z^2)^10000 p(z)` of `weightedEdgePoly`. -/
def weightedEdgePolyComplex (a : ℝ) (p : Polynomial ℝ) (z : ℂ) : ℂ :=
  ((a : ℂ) ^ 2 - z ^ 2) ^ edgeWeightExponent * (p.map Complex.ofRealHom).eval z

theorem weightedEdgePolyComplex_differentiable (a : ℝ) (p : Polynomial ℝ) :
    Differentiable ℂ (weightedEdgePolyComplex a p) := by
  unfold weightedEdgePolyComplex
  have h1 : Differentiable ℂ (fun z : ℂ => ((a : ℂ) ^ 2 - z ^ 2) ^ edgeWeightExponent) := by
    fun_prop
  have h2 : Differentiable ℂ (fun z : ℂ => (p.map Complex.ofRealHom).eval z) :=
    (p.map Complex.ofRealHom).differentiable
  exact h1.mul h2

theorem weightedEdgePolyComplex_ofReal (a : ℝ) (p : Polynomial ℝ) (x : ℝ) :
    weightedEdgePolyComplex a p (x : ℂ) = (weightedEdgePoly a p x : ℂ) := by
  unfold weightedEdgePolyComplex weightedEdgePoly weightedEdge
  rw [show (x : ℂ) = Complex.ofRealHom x from rfl, Polynomial.eval_map_apply]
  push_cast
  rfl

/-- Real-valued empirical linear statistic `∑_{i=1}^M f(x_i)`. -/
def realLinearStat {M : ℕ} (f : ℝ → ℝ) (x : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, f (x i)

/-- Real-valued finite-`M` covariance of two linear statistics on `nativeWallLaw`. -/
def nativeWallRealCov (lam : ℝ) (M : ℕ) (f g : ℝ → ℝ) : ℝ :=
  (∫ x, realLinearStat f x * realLinearStat g x ∂(nativeWallLaw (canonicalHeatQ lam) M)) -
    (∫ x, realLinearStat f x ∂(nativeWallLaw (canonicalHeatQ lam) M)) *
    (∫ x, realLinearStat g x ∂(nativeWallLaw (canonicalHeatQ lam) M))

theorem linearStat_ofReal_eq {M : ℕ} {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hFf : ∀ x : ℝ, F (x : ℂ) = (f x : ℂ)) (x : Fin M → ℝ) :
    linearStat F x = (realLinearStat f x : ℂ) := by
  unfold linearStat realLinearStat
  simp_rw [hFf]
  push_cast
  rfl

theorem integral_linearStat_ofReal {M : ℕ} {μ : Measure (Fin M → ℝ)} {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hFf : ∀ x : ℝ, F (x : ℂ) = (f x : ℂ)) :
    (∫ x, linearStat F x ∂μ) = ((∫ x, realLinearStat f x ∂μ : ℝ) : ℂ) := by
  simp_rw [linearStat_ofReal_eq hFf]
  exact integral_ofReal

theorem cov_linearStat_ofReal (lam : ℝ) (M : ℕ) {F G : ℂ → ℂ} {f g : ℝ → ℝ}
    (hFf : ∀ x : ℝ, F (x : ℂ) = (f x : ℂ))
    (hGg : ∀ x : ℝ, G (x : ℂ) = (g x : ℂ)) :
    ((∫ x, linearStat F x * linearStat G x ∂(nativeWallLaw (canonicalHeatQ lam) M)) -
      (∫ x, linearStat F x ∂(nativeWallLaw (canonicalHeatQ lam) M)) *
      (∫ x, linearStat G x ∂(nativeWallLaw (canonicalHeatQ lam) M))) =
    (nativeWallRealCov lam M f g : ℂ) := by
  unfold nativeWallRealCov
  rw [integral_linearStat_ofReal hFf, integral_linearStat_ofReal hGg]
  have hprod : (∫ x, linearStat F x * linearStat G x ∂(nativeWallLaw (canonicalHeatQ lam) M)) =
      ((∫ x, realLinearStat f x * realLinearStat g x ∂(nativeWallLaw (canonicalHeatQ lam) M) : ℝ) : ℂ) := by
    simp_rw [linearStat_ofReal_eq hFf, linearStat_ofReal_eq hGg, ← Complex.ofReal_mul]
    exact integral_ofReal
  rw [hprod]
  push_cast
  rfl

end WeightedTests

/-! ### Section 3: Weighted `C^{24}([-b, b])` Norm and Oracle-Free Fixed-`ℓ` RH Interface -/

section WeightedRHComparison

/-- The `C^{24}([-b, b])` norm `∑_{k=0}^{24} sup_{x ∈ [-b, b]} |h^{(k)}(x)|`. -/
def c24Norm (b : ℝ) (h : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range 25, sSup ((fun x => |iteratedDeriv k h x|) '' Icc (-b) b)

theorem c24Norm_nonneg (b : ℝ) (h : ℝ → ℝ) : 0 ≤ c24Norm b h := by
  refine Finset.sum_nonneg fun k _ => Real.sSup_nonneg ?_
  rintro y ⟨x, _, rfl⟩
  exact abs_nonneg _

theorem c24Norm_le_of_forall {b C : ℝ} (hb : 0 ≤ b) {h : ℝ → ℝ}
    (hbd : ∀ k < 25, ∀ x ∈ Icc (-b) b, |iteratedDeriv k h x| ≤ C) :
    c24Norm b h ≤ 25 * C := by
  unfold c24Norm
  calc ∑ k ∈ Finset.range 25, sSup ((fun x => |iteratedDeriv k h x|) '' Icc (-b) b)
      ≤ ∑ _k ∈ Finset.range 25, C := Finset.sum_le_sum fun k hk => by
        refine csSup_le ⟨|iteratedDeriv k h 0|, 0, ⟨by linarith, hb⟩, rfl⟩ ?_
        rintro y ⟨x, hx, rfl⟩
        exact hbd k (Finset.mem_range.mp hk) x hx
    _ = 25 * C := by simp

/-- **Oracle-Free Fixed-`ℓ` Weighted RH Contour Expansion Interface.**
Records the contour-defined coefficient functionals `meanCoeff` and `covCoeff`, their
fixed-`ℓ` asymptotic expansions on the identical finite-`M` native wall law for weighted
polynomials `W_p(x) = (a^2 - x^2)^10000 p(x)`, and their continuity in the weighted
`C^{24}([-b, b])` norm `‖(a^2 - x^2)^10000 h‖_{X_ℓ} = ‖h‖_{C^{24}([-b, b])}`.
Assumes ZERO parity cancellations and ZERO evaluated physical coefficients. -/
structure WeightedRHFixedEllExpansion (lam : ℝ) (hl : 0 < lam) where
  meanCoeff : ℤ → (ℝ → ℝ) → ℝ
  covCoeff : ℤ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ
  hMean_asymp : ∀ p : Polynomial ℝ,
    let f := weightedEdgePoly (bohrRawRadius lam) p
    Tendsto (fun M : ℕ => ((M : ℝ) ^ (2 : ℕ)) *
      |(∫ x, realLinearStat f x ∂(nativeWallLaw (canonicalHeatQ lam) M)) -
        ((M : ℝ) * meanCoeff (-1) f + meanCoeff 0 f +
          (M : ℝ)⁻¹ * meanCoeff 1 f + ((M : ℝ) ^ (2 : ℕ))⁻¹ * meanCoeff 2 f)|)
      atTop (𝓝 0)
  hCov_asymp : ∀ p r : Polynomial ℝ,
    let f := weightedEdgePoly (bohrRawRadius lam) p
    let g := weightedEdgePoly (bohrRawRadius lam) r
    Tendsto (fun M : ℕ => (M : ℝ) *
      |nativeWallRealCov lam M f g - (covCoeff 0 f g + (M : ℝ)⁻¹ * covCoeff 1 f g)|)
      atTop (𝓝 0)
  hMean_cont : ∀ k : ℤ, ∀ h : ℝ → ℝ, ContDiff ℝ 24 h → ∀ ε > 0, ∃ δ > 0,
    ∀ h' : ℝ → ℝ, ContDiff ℝ 24 h' → c24Norm (WallInverse.wall lam) (h' - h) < δ →
      |meanCoeff k (weightedEdge (bohrRawRadius lam) h') -
        meanCoeff k (weightedEdge (bohrRawRadius lam) h)| < ε
  hCov_cont : ∀ k : ℤ, ∀ h₁ h₂ : ℝ → ℝ, ContDiff ℝ 24 h₁ → ContDiff ℝ 24 h₂ → ∀ ε > 0, ∃ δ > 0,
    ∀ h₁' h₂' : ℝ → ℝ, ContDiff ℝ 24 h₁' → ContDiff ℝ 24 h₂' →
      c24Norm (WallInverse.wall lam) (h₁' - h₁) < δ →
      c24Norm (WallInverse.wall lam) (h₂' - h₂) < δ →
      |covCoeff k (weightedEdge (bohrRawRadius lam) h₁') (weightedEdge (bohrRawRadius lam) h₂') -
        covCoeff k (weightedEdge (bohrRawRadius lam) h₁) (weightedEdge (bohrRawRadius lam) h₂)| < ε

/-- **One-Point BG–RH Identification & Parity Cancellation on Weighted Polynomials.**
Comparing the BG expansion (`BGProp11Input`) and the RH contour expansion
(`WeightedRHFixedEllExpansion`) on the identical finite-`M` native wall law forces exact
agreement of all four coefficients `(M, 1, M^{-1}, M^{-2})` and in particular proves
`rh.meanCoeff 0 (W_p) = 0` and `rh.meanCoeff 2 (W_p) = 0` for every polynomial `p`. -/
theorem rh_mean_coeffs_eq_bg_on_weightedPoly {lam : ℝ} {hl : 0 < lam}
    (bg : BGProp11Input lam hl) (rh : WeightedRHFixedEllExpansion lam hl)
    (p : Polynomial ℝ) :
    let a := bohrRawRadius lam
    let f := weightedEdgePoly a p
    let F := weightedEdgePolyComplex a p
    (rh.meanCoeff (-1) f : ℂ) = bgContourMeanCoeff bg (-1) F ∧
    rh.meanCoeff 0 f = 0 ∧
    (rh.meanCoeff 1 f : ℂ) = bgContourMeanCoeff bg 1 F ∧
    rh.meanCoeff 2 f = 0 := by
  intro a f F
  have hF : Differentiable ℂ F := weightedEdgePolyComplex_differentiable a p
  have hFf : ∀ x : ℝ, F (x : ℂ) = (f x : ℂ) := weightedEdgePolyComplex_ofReal a p
  have hbg : Tendsto (fun M : ℕ => ((M : ℝ) ^ (2 : ℕ)) *
      ‖(∫ x, linearStat F x ∂(nativeWallLaw (canonicalHeatQ lam) M)) -
        ((M : ℂ) * bgContourMeanCoeff bg (-1) F + (0 : ℂ) +
          (M : ℂ)⁻¹ * bgContourMeanCoeff bg 1 F + ((M : ℂ) ^ (2 : ℕ))⁻¹ * (0 : ℂ))‖)
      atTop (𝓝 0) := by
    simpa [add_zero, mul_zero] using bg_linearStat_mean_expansion bg hF
  have hrh : Tendsto (fun M : ℕ => ((M : ℝ) ^ (2 : ℕ)) *
      ‖(∫ x, linearStat F x ∂(nativeWallLaw (canonicalHeatQ lam) M)) -
        ((M : ℂ) * (rh.meanCoeff (-1) f : ℂ) + (rh.meanCoeff 0 f : ℂ) +
          (M : ℂ)⁻¹ * (rh.meanCoeff 1 f : ℂ) + ((M : ℂ) ^ (2 : ℕ))⁻¹ * (rh.meanCoeff 2 f : ℂ))‖)
      atTop (𝓝 0) := by
    refine (rh.hMean_asymp p).congr fun M => ?_
    rw [integral_linearStat_ofReal hFf]
    have hcast : ((∫ x, realLinearStat f x ∂(nativeWallLaw (canonicalHeatQ lam) M) : ℝ) : ℂ) -
        ((M : ℂ) * (rh.meanCoeff (-1) f : ℂ) + (rh.meanCoeff 0 f : ℂ) +
          (M : ℂ)⁻¹ * (rh.meanCoeff 1 f : ℂ) + ((M : ℂ) ^ (2 : ℕ))⁻¹ * (rh.meanCoeff 2 f : ℂ)) =
        (((∫ x, realLinearStat f x ∂(nativeWallLaw (canonicalHeatQ lam) M)) -
          ((M : ℝ) * rh.meanCoeff (-1) f + rh.meanCoeff 0 f +
            (M : ℝ)⁻¹ * rh.meanCoeff 1 f + ((M : ℝ) ^ (2 : ℕ))⁻¹ * rh.meanCoeff 2 f) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨h_m1, h_0, h_1, h_2⟩ := asymptotic_coeff_unique_one_point hrh hbg
  exact ⟨h_m1, Complex.ofReal_eq_zero.mp h_0, h_1, Complex.ofReal_eq_zero.mp h_2⟩

/-- **Two-Point BG–RH Covariance Identification & Parity Cancellation on Weighted Polynomials.**
Comparing the BG two-point expansion and the RH covariance expansion on the identical
finite-`M` native wall law forces exact agreement at `M^0` and proves
`rh.covCoeff 1 (W_p) (W_r) = 0` for all polynomials `p, r`. -/
theorem rh_cov_coeffs_eq_bg_on_weightedPoly {lam : ℝ} {hl : 0 < lam}
    (bg : BGProp11Input lam hl) (rh : WeightedRHFixedEllExpansion lam hl)
    (p r : Polynomial ℝ) :
    let a := bohrRawRadius lam
    let f := weightedEdgePoly a p
    let g := weightedEdgePoly a r
    let F := weightedEdgePolyComplex a p
    let G := weightedEdgePolyComplex a r
    (rh.covCoeff 0 f g : ℂ) = bgContourCovCoeff bg 0 F G ∧
    rh.covCoeff 1 f g = 0 := by
  intro a f g F G
  have hF : Differentiable ℂ F := weightedEdgePolyComplex_differentiable a p
  have hG : Differentiable ℂ G := weightedEdgePolyComplex_differentiable a r
  have hFf : ∀ x : ℝ, F (x : ℂ) = (f x : ℂ) := weightedEdgePolyComplex_ofReal a p
  have hGg : ∀ x : ℝ, G (x : ℂ) = (g x : ℂ) := weightedEdgePolyComplex_ofReal a r
  have hbg : Tendsto (fun M : ℕ => (M : ℝ) *
      ‖((∫ x, linearStat F x * linearStat G x ∂(nativeWallLaw (canonicalHeatQ lam) M)) -
        (∫ x, linearStat F x ∂(nativeWallLaw (canonicalHeatQ lam) M)) *
        (∫ x, linearStat G x ∂(nativeWallLaw (canonicalHeatQ lam) M))) -
        (bgContourCovCoeff bg 0 F G + (M : ℂ)⁻¹ * (0 : ℂ))‖)
      atTop (𝓝 0) := by
    simpa [mul_zero, add_zero] using bg_linearStat_cov_expansion bg hF hG
  have hrh : Tendsto (fun M : ℕ => (M : ℝ) *
      ‖((∫ x, linearStat F x * linearStat G x ∂(nativeWallLaw (canonicalHeatQ lam) M)) -
        (∫ x, linearStat F x ∂(nativeWallLaw (canonicalHeatQ lam) M)) *
        (∫ x, linearStat G x ∂(nativeWallLaw (canonicalHeatQ lam) M))) -
        ((rh.covCoeff 0 f g : ℂ) + (M : ℂ)⁻¹ * (rh.covCoeff 1 f g : ℂ))‖)
      atTop (𝓝 0) := by
    refine (rh.hCov_asymp p r).congr fun M => ?_
    rw [cov_linearStat_ofReal lam M hFf hGg]
    have hcast : (nativeWallRealCov lam M f g : ℂ) -
        ((rh.covCoeff 0 f g : ℂ) + (M : ℂ)⁻¹ * (rh.covCoeff 1 f g : ℂ)) =
        ((nativeWallRealCov lam M f g - (rh.covCoeff 0 f g + (M : ℝ)⁻¹ * rh.covCoeff 1 f g) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨h_0, h_1⟩ := asymptotic_coeff_unique_two_point hrh hbg
  exact ⟨h_0, Complex.ofReal_eq_zero.mp h_1⟩

end WeightedRHComparison

end SixBirdsBH.Replica.Gravitational.PacketBG
