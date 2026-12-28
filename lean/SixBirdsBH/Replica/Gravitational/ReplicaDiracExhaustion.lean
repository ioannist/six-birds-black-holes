import SixBirdsBH.Replica.Gravitational.ReplicaDiracQuotient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Cubic-Gaussian Exhaustion on the Full `b₀`-Regulated Handle Domain

Proves the public scalar Gaussian tail bounds and `R → ∞` exhaustion theorems on the full
`b₀`-regulated handle domain `[b₀, ∞)`, keeping the unmarked partition tail and marked physical
minor tail strictly separate:

1. `cubicGaussianAntideriv`, `hasDerivAt_cubicGaussianAntideriv`, `cubicGaussianTailBound`,
   `cubic_gaussian_tail_tendsto_zero`, `cubic_gaussian_tail_bound`, and
   `integrableOn_cubicGaussian_Ioi`: proves for every `a > 0`, `d ≥ 0`, `R ≥ max 1 (2 d / a)` that
   `∫ L in Ioi R, (1 + L)³ exp(-a L² + d L) ≤ 8 (R²/a + 2/a²) exp(-a R²/2) → 0`.
2. `jtTrumpet`, `wpVolume11`, `unmarkedGaussianRate` (`C / (2 β_max)`), `markedGaussianRate`
   (`C / (4 τ_*)`), `markedLinearPrice` (`η + 1/2`), `two_sinh_half_le_exp_half`,
   `unmarked_handle_integrand_le`, and `marked_handle_integrand_le`.
3. `handle_integral_exhaustion_tendsto`, `doubleCap_handle_exhaustion_tendsto`, and
   `ownReceivingQuotient_exhaustion_tendsto`: lifts the explicit Gaussian tails to full-`b₀`-domain
   convergence of finite-`R` handle means, marked double-cap integrals, and own-receiving quotients.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.ReplicaDirac

open Finset Filter Topology MeasureTheory Set
open scoped BigOperators

/-! ### Section 1: Cubic-Gaussian Antiderivative & Explicit Tail Bound -/

section CubicGaussianTail

/-- Elementary antiderivative `F(L) = -(L²/a + 2/a²) exp(-a L² / 2)` of `L³ exp(-a L² / 2)`. -/
def cubicGaussianAntideriv (a L : ℝ) : ℝ :=
  -(L ^ 2 / a + 2 / a ^ 2) * Real.exp (-a * L ^ 2 / 2)

/-- Explicit Gaussian tail majorant `8 (R²/a + 2/a²) exp(-a R² / 2)`. -/
def cubicGaussianTailBound (a R : ℝ) : ℝ :=
  8 * (R ^ 2 / a + 2 / a ^ 2) * Real.exp (-a * R ^ 2 / 2)

/-- Exact derivative `d/dL [-(L²/a + 2/a²) exp(-a L²/2)] = L³ exp(-a L²/2)` for `a ≠ 0`. -/
theorem hasDerivAt_cubicGaussianAntideriv {a : ℝ} (ha : a ≠ 0) (L : ℝ) :
    HasDerivAt (cubicGaussianAntideriv a) (L ^ 3 * Real.exp (-a * L ^ 2 / 2)) L := by
  unfold cubicGaussianAntideriv
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / a + 2 / a ^ 2)) (-(2 * L / a)) L := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * L ^ (2 - 1)) L := hasDerivAt_pow 2 L
    have h' := ((hp.div_const a).add_const (2 / a ^ 2)).neg
    convert h' using 1; ring
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-a * x ^ 2 / 2)) (Real.exp (-a * L ^ 2 / 2) * (-a * L)) L := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * L ^ (2 - 1)) L := hasDerivAt_pow 2 L
    have he : HasDerivAt (fun x : ℝ => -a * x ^ 2 / 2) (-a * L) L := by
      have h' := (hp.const_mul (-a)).div_const 2
      convert h' using 1; ring
    exact he.exp
  convert h1.mul h2 using 1
  field_simp [ha]; ring

/-- Elementary decay `(L²/a + 2/a²) exp(-a L²/2) → 0` as `L → ∞` for `a > 0`. -/
theorem cubicGaussianAntideriv_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (cubicGaussianAntideriv a) atTop (𝓝 0) := by
  have habs : Tendsto (fun L : ℝ => (L ^ 2 / a + 2 / a ^ 2) * Real.exp (-a * L ^ 2 / 2)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun L : ℝ => (8 / a ^ 3 + 16 / a ^ 4) / L ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    refine squeeze_zero' (Eventually.of_forall fun L => by positivity) ?_ hupper
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    have hu : 0 ≤ a * L ^ 2 / 2 := by positivity
    have hexp_lb : (a * L ^ 2 / 2) ^ 2 / 2 ≤ Real.exp (a * L ^ 2 / 2) := by
      have hsum := Real.sum_le_exp_of_nonneg hu 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
      nlinarith
    have hpos_lb : 0 < (a * L ^ 2 / 2) ^ 2 / 2 := by positivity
    have hinv : Real.exp (-a * L ^ 2 / 2) ≤ ((a * L ^ 2 / 2) ^ 2 / 2)⁻¹ := by
      rw [show -a * L ^ 2 / 2 = -(a * L ^ 2 / 2) by ring, Real.exp_neg]
      exact inv_anti₀ hpos_lb hexp_lb
    have hmul : (L ^ 2 / a + 2 / a ^ 2) * Real.exp (-a * L ^ 2 / 2) ≤
        (L ^ 2 / a + 2 / a ^ 2) * ((a * L ^ 2 / 2) ^ 2 / 2)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
    have halg : (L ^ 2 / a + 2 / a ^ 2) * ((a * L ^ 2 / 2) ^ 2 / 2)⁻¹ =
        (8 / a ^ 3) / L ^ 2 + (16 / a ^ 4) / L ^ 4 := by
      have hL0 : L ≠ 0 := by linarith
      field_simp [ha.ne', hL0]; ring
    have hL4 : (16 / a ^ 4) / L ^ 4 ≤ (16 / a ^ 4) / L ^ 2 := by
      have hL2_pos : 0 < L ^ 2 := by positivity
      have hle : L ^ 2 ≤ L ^ 4 := by nlinarith
      exact div_le_div_of_nonneg_left (by positivity) hL2_pos hle
    calc (L ^ 2 / a + 2 / a ^ 2) * Real.exp (-a * L ^ 2 / 2)
        ≤ (8 / a ^ 3) / L ^ 2 + (16 / a ^ 4) / L ^ 4 := hmul.trans_eq halg
      _ ≤ (8 / a ^ 3 + 16 / a ^ 4) / L ^ 2 := by linarith [hL4, show (8 / a ^ 3 + 16 / a ^ 4) / L ^ 2 = (8 / a ^ 3) / L ^ 2 + (16 / a ^ 4) / L ^ 2 by ring]
  have hneg := habs.neg
  simpa only [neg_zero] using hneg.congr fun L => by unfold cubicGaussianAntideriv; ring

/-- The explicit tail majorant `8 (R²/a + 2/a²) exp(-a R²/2)` tends to `0` as `R → ∞`. -/
theorem cubic_gaussian_tail_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (cubicGaussianTailBound a) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (-8 : ℝ))).mul (cubicGaussianAntideriv_tendsto_zero ha)
  simpa only [mul_zero] using h.congr fun R => by unfold cubicGaussianTailBound cubicGaussianAntideriv; ring

/-- Exact integrability and closed value of `∫_{R}^∞ L³ exp(-a L²/2) dL` for `a > 0`, `R ≥ 0`. -/
theorem integral_Ioi_cubicGaussian_exact {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    IntegrableOn (fun L : ℝ => L ^ 3 * Real.exp (-a * L ^ 2 / 2)) (Ioi R) volume ∧
    ∫ L in Ioi R, L ^ 3 * Real.exp (-a * L ^ 2 / 2) = (R ^ 2 / a + 2 / a ^ 2) * Real.exp (-a * R ^ 2 / 2) := by
  have hderiv : ∀ L ∈ Ici R, HasDerivAt (cubicGaussianAntideriv a) (L ^ 3 * Real.exp (-a * L ^ 2 / 2)) L :=
    fun L _ => hasDerivAt_cubicGaussianAntideriv ha.ne' L
  have hnn : ∀ L ∈ Ioi R, 0 ≤ L ^ 3 * Real.exp (-a * L ^ 2 / 2) := fun L hL => by
    have hL0 : 0 ≤ L := hR.trans (le_of_lt hL)
    positivity
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv hnn (cubicGaussianAntideriv_tendsto_zero ha)
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn (cubicGaussianAntideriv_tendsto_zero ha)
  refine ⟨hint, ?_⟩
  rw [hval]; unfold cubicGaussianAntideriv; ring

/-- Pointwise cubic-Gaussian domination `(1 + L)³ exp(-a L² + d L) ≤ 8 L³ exp(-a L² / 2)`
for `a > 0`, `d ≥ 0`, `L ≥ max 1 (2 d / a)`. -/
theorem cubic_gaussian_pointwise_le {a d L : ℝ} (ha : 0 < a)
    (hL1 : 1 ≤ L) (hLd : 2 * d / a ≤ L) :
    (1 + L) ^ 3 * Real.exp (-a * L ^ 2 + d * L) ≤ 8 * (L ^ 3 * Real.exp (-a * L ^ 2 / 2)) := by
  have hL0 : 0 ≤ L := by linarith
  have hpoly : (1 + L) ^ 3 ≤ 8 * L ^ 3 := by nlinarith [sq_nonneg (L - 1), sq_nonneg L]
  have hlin : d ≤ a * L / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hLd ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at h1; linarith
  have hexp_arg : -a * L ^ 2 + d * L ≤ -a * L ^ 2 / 2 := by
    have h1 : d * L ≤ (a * L / 2) * L := mul_le_mul_of_nonneg_right hlin hL0
    linarith
  have hexp : Real.exp (-a * L ^ 2 + d * L) ≤ Real.exp (-a * L ^ 2 / 2) := Real.exp_le_exp.mpr hexp_arg
  calc (1 + L) ^ 3 * Real.exp (-a * L ^ 2 + d * L)
      ≤ (8 * L ^ 3) * Real.exp (-a * L ^ 2 / 2) := mul_le_mul hpoly hexp (Real.exp_pos _).le (by positivity)
    _ = 8 * (L ^ 3 * Real.exp (-a * L ^ 2 / 2)) := by ring

/-- **Explicit Cubic-Gaussian Tail Bound:**
for `a > 0`, `d ≥ 0`, and `R ≥ max 1 (2 d / a)`, `(1 + L)³ exp(-a L² + d L)` is integrable on
`Ioi R` and its tail integral is at most `8 (R²/a + 2/a²) exp(-a R²/2)`. -/
theorem cubic_gaussian_tail_bound {a d R : ℝ} (ha : 0 < a) (_hd : 0 ≤ d)
    (hR : max 1 (2 * d / a) ≤ R) :
    IntegrableOn (fun L : ℝ => (1 + L) ^ 3 * Real.exp (-a * L ^ 2 + d * L)) (Ioi R) volume ∧
    ∫ L in Ioi R, (1 + L) ^ 3 * Real.exp (-a * L ^ 2 + d * L) ≤ cubicGaussianTailBound a R := by
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRd : 2 * d / a ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 ≤ R := by linarith
  have ⟨hmaj_int, hmaj_val⟩ := integral_Ioi_cubicGaussian_exact ha hR0
  have hcont : Continuous (fun L : ℝ => (1 + L) ^ 3 * Real.exp (-a * L ^ 2 + d * L)) := by fun_prop
  have hpt : ∀ L ∈ Ioi R, ‖(1 + L) ^ 3 * Real.exp (-a * L ^ 2 + d * L)‖ ≤
      8 * (L ^ 3 * Real.exp (-a * L ^ 2 / 2)) := fun L hL => by
    have hL1 : 1 ≤ L := hR1.trans (le_of_lt hL)
    have hLd : 2 * d / a ≤ L := hRd.trans (le_of_lt hL)
    rw [Real.norm_of_nonneg (by positivity)]
    exact cubic_gaussian_pointwise_le ha hL1 hLd
  have hint : IntegrableOn (fun L : ℝ => (1 + L) ^ 3 * Real.exp (-a * L ^ 2 + d * L)) (Ioi R) volume :=
    (hmaj_int.const_mul 8).mono' hcont.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt))
  refine ⟨hint, ?_⟩
  have hle : ∫ L in Ioi R, (1 + L) ^ 3 * Real.exp (-a * L ^ 2 + d * L) ≤
      ∫ L in Ioi R, 8 * (L ^ 3 * Real.exp (-a * L ^ 2 / 2)) :=
    setIntegral_mono_on hint (hmaj_int.const_mul 8) measurableSet_Ioi fun L hL => by
      have h1 := hpt L hL; rw [Real.norm_of_nonneg (by have : 1 ≤ L := hR1.trans (le_of_lt hL); positivity)] at h1; exact h1
  rw [integral_const_mul, hmaj_val] at hle
  simpa only [cubicGaussianTailBound, mul_assoc] using hle

/-- Global integrability of `(1 + L)³ exp(-a L² + d L)` on `Ioi b₀` for every `b₀ ≥ 0`, `a > 0`, `d ≥ 0`. -/
theorem integrableOn_cubicGaussian_Ioi {b₀ a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) :
    IntegrableOn (fun L : ℝ => (1 + L) ^ 3 * Real.exp (-a * L ^ 2 + d * L)) (Ioi b₀) volume := by
  let R₀ : ℝ := max (max b₀ 1) (2 * d / a)
  have hb₀R : b₀ ≤ R₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hR₀ : max 1 (2 * d / a) ≤ R₀ := max_le ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)
  have htail := (cubic_gaussian_tail_bound ha hd hR₀).1
  have hcont : Continuous (fun L : ℝ => (1 + L) ^ 3 * Real.exp (-a * L ^ 2 + d * L)) := by fun_prop
  have hhead : IntegrableOn (fun L : ℝ => (1 + L) ^ 3 * Real.exp (-a * L ^ 2 + d * L)) (Ioc b₀ R₀) volume :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hunion : Ioi b₀ = Ioc b₀ R₀ ∪ Ioi R₀ := (Ioc_union_Ioi_eq_Ioi hb₀R).symm
  rw [hunion]; exact hhead.union htail

end CubicGaussianTail

/-! ### Section 2: Separate Physical Unmarked & Marked Handle Tail Rates -/

section PhysicalTailRates

/-- JT trumpet kernel `T_C(β, L) = √(C / (2 π β)) * exp(-C L² / (2 β))`. -/
def jtTrumpet (C β L : ℝ) : ℝ :=
  Real.sqrt (C / (2 * Real.pi * β)) * Real.exp (-C * L ^ 2 / (2 * β))

/-- Weil–Petersson orbifold volume `V_{1,1}(L) = (L² + 4 π²) / 48` (with universal elliptic factor). -/
def wpVolume11 (L : ℝ) : ℝ :=
  (L ^ 2 + 4 * Real.pi ^ 2) / 48

/-- Unmarked partition Gaussian decay coefficient `a₀ = C / (2 β_max)`. -/
def unmarkedGaussianRate (C β_max : ℝ) : ℝ := C / (2 * β_max)

/-- Marked physical-minor Gaussian decay coefficient `a₁ = C / (4 τ_*)` at same-coordinate auxiliary heat `τ_*`. -/
def markedGaussianRate (C τ_star : ℝ) : ℝ := C / (4 * τ_star)

/-- Marked physical-minor linear exponential price `d₁ = η + 1/2` (combining `e^{η L}` and `2 sinh(L/2) ≤ e^{L/2}`). -/
def markedLinearPrice (η : ℝ) : ℝ := η + 1 / 2

/-- Elementary hyperbolic bound `2 sinh(L / 2) ≤ exp(L / 2)` for all `L : ℝ`. -/
theorem two_sinh_half_le_exp_half (L : ℝ) :
    2 * Real.sinh (L / 2) ≤ Real.exp (L / 2) := by
  rw [Real.sinh_eq]
  have hpos := Real.exp_pos (-(L / 2))
  linarith

/-- **Unmarked Partition Handle Integrand Majorant (`a₀ = C / (2 β_max)`, `d₀ = η`):**
for `0 < β ≤ β_max`, `C > 0`, `K ≥ 0`, `η ≥ 0`, `L ≥ 0`. -/
theorem unmarked_handle_integrand_le {C β β_max K η L : ℝ}
    (hC : 0 < C) (hβ : 0 < β) (hβmax : β ≤ β_max) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    L * jtTrumpet C β L * (K * (1 + L) ^ 2 * Real.exp (η * L)) ≤
      (K * Real.sqrt (C / (2 * Real.pi * β))) *
        ((1 + L) ^ 3 * Real.exp (-(unmarkedGaussianRate C β_max) * L ^ 2 + η * L)) := by
  unfold jtTrumpet unmarkedGaussianRate
  have hL_le : L * (1 + L) ^ 2 ≤ (1 + L) ^ 3 := by nlinarith [sq_nonneg (1 + L)]
  have hexp_le : Real.exp (-C * L ^ 2 / (2 * β)) ≤ Real.exp (-(C / (2 * β_max)) * L ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hβ_pos : 0 < 2 * β := by linarith
    have hdiv : C / (2 * β_max) ≤ C / (2 * β) :=
      div_le_div_of_nonneg_left hC.le hβ_pos (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hdiv (sq_nonneg L)
    calc -C * L ^ 2 / (2 * β) = -(C / (2 * β) * L ^ 2) := by ring
      _ ≤ -(C / (2 * β_max) * L ^ 2) := neg_le_neg hmul
      _ = -(C / (2 * β_max)) * L ^ 2 := by ring
  have hsq_nn : 0 ≤ Real.sqrt (C / (2 * Real.pi * β)) := Real.sqrt_nonneg _
  calc L * (Real.sqrt (C / (2 * Real.pi * β)) * Real.exp (-C * L ^ 2 / (2 * β))) *
        (K * (1 + L) ^ 2 * Real.exp (η * L))
      = (K * Real.sqrt (C / (2 * Real.pi * β))) *
        ((L * (1 + L) ^ 2) * (Real.exp (-C * L ^ 2 / (2 * β)) * Real.exp (η * L))) := by ring
    _ ≤ (K * Real.sqrt (C / (2 * Real.pi * β))) *
        ((1 + L) ^ 3 * (Real.exp (-(C / (2 * β_max)) * L ^ 2) * Real.exp (η * L))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hL_le (mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le) (by positivity) (by positivity)
    _ = (K * Real.sqrt (C / (2 * Real.pi * β))) *
        ((1 + L) ^ 3 * Real.exp (-(C / (2 * β_max)) * L ^ 2 + η * L)) := by
        rw [← Real.exp_add]

/-- **Marked Physical-Minor Handle Integrand Majorant (`a₁ = C / (4 τ_*)`, `d₁ = η + 1/2`):**
combines `P₀(L) + P₁(L) ≤ K (1 + L)² e^{η L}`, `2 sinh(L/2) ≤ e^{L/2}`, and the same-coordinate
auxiliary positive heat `τ_* > 0` for `L ≥ 0`. -/
theorem marked_handle_integrand_le {C τ_star K η M_aux L : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M_aux) (hL : 0 ≤ L) :
    L * (M_aux * (2 * Real.sinh (L / 2)) * Real.exp (-C * L ^ 2 / (4 * τ_star))) *
        (K * (1 + L) ^ 2 * Real.exp (η * L)) ≤
      (K * M_aux) *
        ((1 + L) ^ 3 * Real.exp (-(markedGaussianRate C τ_star) * L ^ 2 + markedLinearPrice η * L)) := by
  unfold markedGaussianRate markedLinearPrice
  have hL_le : L * (1 + L) ^ 2 ≤ (1 + L) ^ 3 := by nlinarith [sq_nonneg (1 + L)]
  have hsinh_nn : 0 ≤ 2 * Real.sinh (L / 2) := by
    rw [Real.sinh_eq]
    have hle : Real.exp (-(L / 2)) ≤ Real.exp (L / 2) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hsinh_le := two_sinh_half_le_exp_half L
  calc L * (M_aux * (2 * Real.sinh (L / 2)) * Real.exp (-C * L ^ 2 / (4 * τ_star))) *
        (K * (1 + L) ^ 2 * Real.exp (η * L))
      = (K * M_aux) * ((L * (1 + L) ^ 2) * ((2 * Real.sinh (L / 2)) *
          (Real.exp (-C * L ^ 2 / (4 * τ_star)) * Real.exp (η * L)))) := by ring
    _ ≤ (K * M_aux) * ((1 + L) ^ 3 * (Real.exp (L / 2) *
          (Real.exp (-C * L ^ 2 / (4 * τ_star)) * Real.exp (η * L)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hL_le (mul_le_mul_of_nonneg_right hsinh_le (by positivity)) (by positivity) (by positivity)
    _ = (K * M_aux) * ((1 + L) ^ 3 * Real.exp (-(C / (4 * τ_star)) * L ^ 2 + (η + 1 / 2) * L)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 3; ring

end PhysicalTailRates

/-! ### Section 3: Full-`b₀`-Domain `R → ∞` Exhaustion & Double-Cap / Quotient Convergence -/

section FullDomainExhaustion

/-- **Full-`b₀`-Domain Handle Integral Exhaustion:**
any measurable integrand `f : ℝ → ℂ` dominated on `Ioi b₀` by `M * (1 + L)³ exp(-a L² + d L)`
(`M ≥ 0, a > 0, d ≥ 0`) is integrable on `Ioi b₀`, has explicit Gaussian tail error
`≤ M * cubicGaussianTailBound a R` for all `R ≥ max (max b₀ 1) (2 d / a)`, and satisfies
`∫ L in b₀..R, f L → ∫ L in Ioi b₀, f L` as `R → ∞`. -/
theorem handle_integral_exhaustion_tendsto {b₀ M a d : ℝ} {f : ℝ → ℂ}
    (hM : 0 ≤ M) (ha : 0 < a) (hd : 0 ≤ d)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi b₀)))
    (hf_bd : ∀ L ∈ Ioi b₀, ‖f L‖ ≤ M * ((1 + L) ^ 3 * Real.exp (-a * L ^ 2 + d * L))) :
    IntegrableOn f (Ioi b₀) volume ∧
    (∀ R : ℝ, max (max b₀ 1) (2 * d / a) ≤ R →
      ‖(∫ L in Ioi b₀, f L) - (∫ L in b₀..R, f L)‖ ≤ M * cubicGaussianTailBound a R) ∧
    Tendsto (fun R : ℝ => ∫ L in b₀..R, f L) atTop (𝓝 (∫ L in Ioi b₀, f L)) := by
  have hmaj : IntegrableOn (fun L : ℝ => M * ((1 + L) ^ 3 * Real.exp (-a * L ^ 2 + d * L))) (Ioi b₀) volume :=
    (integrableOn_cubicGaussian_Ioi ha hd).const_mul M
  have hint : IntegrableOn f (Ioi b₀) volume :=
    hmaj.mono' hf_meas ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hf_bd))
  refine ⟨hint, fun R hR => ?_, intervalIntegral_tendsto_integral_Ioi b₀ hint tendsto_id⟩
  have hb₀R : b₀ ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hR_tail : max 1 (2 * d / a) ≤ R :=
    (max_le ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)).trans hR
  have hsplit : ∫ L in Ioi b₀, f L = (∫ L in Ioc b₀ R, f L) + ∫ L in Ioi R, f L := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hb₀R)),
      Ioc_union_Ioi_eq_Ioi hb₀R]
  have hsub : (∫ L in Ioi b₀, f L) - (∫ L in b₀..R, f L) = ∫ L in Ioi R, f L := by
    rw [intervalIntegral.integral_of_le hb₀R, hsplit]; ring
  rw [hsub]
  have ⟨ht_int, ht_le⟩ := cubic_gaussian_tail_bound ha hd hR_tail
  have hnorm_le : ‖∫ L in Ioi R, f L‖ ≤ ∫ L in Ioi R, M * ((1 + L) ^ 3 * Real.exp (-a * L ^ 2 + d * L)) :=
    (norm_integral_le_integral_norm _).trans <|
      setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi hb₀R)).norm (ht_int.const_mul M)
        measurableSet_Ioi fun L hL => hf_bd L (lt_of_le_of_lt hb₀R hL)
  rw [integral_const_mul] at hnorm_le
  exact hnorm_le.trans (mul_le_mul_of_nonneg_left ht_le hM)

private lemma continuousOn_intervalIntegral_box {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ → ℝ → ℂ}
    (hf : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2.1 p.2.2)
      (Icc a b ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) :
    ContinuousOn (fun q : ℝ × ℝ => ∫ L in a..b, f L q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hunif : UniformContinuousOn (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2.1 p.2.2)
      (Icc a b ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [Metric.continuousOn_iff]
  intro q hq ε hε
  have hba_pos : 0 < (b - a) + 1 := by linarith
  obtain ⟨δ, hδ, hδ_prop⟩ := hunif (ε / ((b - a) + 1)) (div_pos hε hba_pos)
  refine ⟨δ, hδ, fun q' hq' hdist => ?_⟩
  have hi : ∀ r ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IntervalIntegrable (fun L => f L r.1 r.2) volume a b := fun r hr =>
    (hf.comp (continuousOn_id.prodMk (continuousOn_const : ContinuousOn (fun _ : ℝ => r) (Icc a b)))
      fun L hL => ⟨hL, hr⟩).intervalIntegrable_of_Icc hab
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hi q' hq') (hi q hq)]
  have hle : ‖∫ L in a..b, (f L q'.1 q'.2 - f L q.1 q.2)‖ ≤ (ε / ((b - a) + 1)) * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun L => f L q'.1 q'.2 - f L q.1 q.2) (C := ε / ((b - a) + 1)) fun L hL => ?_
    have hL' : L ∈ Icc a b := by rw [Set.uIoc_of_le hab] at hL; exact Ioc_subset_Icc_self hL
    have hlt := hδ_prop (L, q') ⟨hL', hq'⟩ (L, q) ⟨hL', hq⟩ (by rw [Prod.dist_eq, dist_self]; exact max_lt hδ hdist)
    rw [dist_eq_norm] at hlt; exact hlt.le
  have habs : |b - a| = b - a := abs_of_nonneg (by linarith)
  rw [habs] at hle
  have hlt : (ε / ((b - a) + 1)) * (b - a) < ε := by
    have h1 : (b - a) / ((b - a) + 1) < 1 := (div_lt_one hba_pos).mpr (by linarith)
    calc (ε / ((b - a) + 1)) * (b - a) = ε * ((b - a) / ((b - a) + 1)) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left h1 hε
      _ = ε := mul_one ε
  exact hle.trans_lt hlt

private lemma doubleIntegral_tendsto_of_uniform_bound
    (g_R : ℝ → ℝ → ℝ → ℂ) (g_inf : ℝ → ℝ → ℂ) (err : ℝ → ℝ) (R₀ : ℝ)
    (hgR_cont : ∀ R : ℝ, R₀ ≤ R → ContinuousOn (fun q : ℝ × ℝ => g_R R q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (herr_zero : Tendsto err atTop (𝓝 0))
    (htail : ∀ R : ℝ, R₀ ≤ R → ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ‖g_R R u v - g_inf u v‖ ≤ err R) :
    ContinuousOn (fun q : ℝ × ℝ => g_inf q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
    Tendsto (fun R : ℝ => ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g_R R u v)
      atTop (𝓝 (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g_inf u v)) := by
  have hint_R_v : ∀ (R : ℝ), R₀ ≤ R → ∀ u ∈ Icc (0 : ℝ) 1, IntervalIntegrable (g_R R u) volume 0 1 := fun R hR u hu =>
    ((hgR_cont R hR).comp ((continuousOn_const : ContinuousOn (fun _ : ℝ => u) (Icc 0 1)).prodMk continuousOn_id)
      fun v hv => ⟨hu, hv⟩).intervalIntegrable_of_Icc zero_le_one
  have herr_nat : Tendsto (fun n : ℕ => err (n : ℝ)) atTop (𝓝 0) :=
    herr_zero.comp tendsto_natCast_atTop_atTop
  have hginf_cont : ContinuousOn (fun q : ℝ × ℝ => g_inf q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    have hunif : TendstoUniformlyOn (fun n : ℕ => fun q : ℝ × ℝ => g_R (n : ℝ) q.1 q.2)
        (fun q : ℝ × ℝ => g_inf q.1 q.2) atTop (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R₀),
        herr_nat.eventually (gt_mem_nhds hε)] with n hn1 hn2 q hq
      rw [dist_comm, dist_eq_norm]
      exact (htail (n : ℝ) hn1 q.1 hq.1 q.2 hq.2).trans_lt hn2
    exact hunif.continuousOn ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R₀)).mono
      fun n hn => hgR_cont (n : ℝ) hn).frequently
  refine ⟨hginf_cont, ?_⟩
  have hcont_inner_Icc : ∀ {f : ℝ → ℝ → ℂ},
      ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) →
      ContinuousOn (fun u : ℝ => ∫ v in (0 : ℝ)..1, f u v) (Icc (0 : ℝ) 1) := by
    intro f hf
    have hmap : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => (p.2.1, p.1))
        (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
      ((continuous_fst.comp continuous_snd).prodMk continuous_fst).continuousOn
    have h1 := continuousOn_intervalIntegral_box (a := (0 : ℝ)) (b := 1) zero_le_one
      (f := fun v u _ => f u v) (hf.comp hmap fun p hp => ⟨hp.2.1, hp.1⟩)
    exact h1.comp (continuousOn_id.prodMk (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 1)))
      fun u hu => ⟨hu, by norm_num, by norm_num⟩
  have hint_inf_v : ∀ u ∈ Icc (0 : ℝ) 1, IntervalIntegrable (g_inf u) volume 0 1 := fun u hu =>
    (hginf_cont.comp ((continuousOn_const : ContinuousOn (fun _ : ℝ => u) (Icc 0 1)).prodMk continuousOn_id)
      fun v hv => ⟨hu, hv⟩).intervalIntegrable_of_Icc zero_le_one
  have hint_inf_u : IntervalIntegrable (fun u => ∫ v in (0 : ℝ)..1, g_inf u v) volume 0 1 :=
    (hcont_inner_Icc hginf_cont).intervalIntegrable_of_Icc zero_le_one
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ herr_zero
  filter_upwards [eventually_ge_atTop R₀] with R hR
  have hint_R_u : IntervalIntegrable (fun u => ∫ v in (0 : ℝ)..1, g_R R u v) volume 0 1 :=
    (hcont_inner_Icc (hgR_cont R hR)).intervalIntegrable_of_Icc zero_le_one
  rw [← intervalIntegral.integral_sub hint_R_u hint_inf_u]
  have hbd_u := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun u => (∫ v in (0 : ℝ)..1, g_R R u v) - (∫ v in (0 : ℝ)..1, g_inf u v))
    (C := err R) fun u hu => by
      have hu' : u ∈ Icc (0 : ℝ) 1 := by rw [Set.uIoc_of_le zero_le_one] at hu; exact Ioc_subset_Icc_self hu
      dsimp only
      rw [← intervalIntegral.integral_sub (hint_R_v R hR u hu') (hint_inf_v u hu')]
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun v => g_R R u v - g_inf u v) (C := err R) fun v hv =>
          htail R hR u hu' v (by rw [Set.uIoc_of_le zero_le_one] at hv; exact Ioc_subset_Icc_self hv)
  simpa using hbd_u

/-- **Full-`b₀`-Domain Marked Double-Cap Exhaustion (Measurable in `L`, Continuous on `[0, 1]²`):**
under separated outer-length measurability (`h_meas`), almost-everywhere cap-square continuity
(`h_cont`, allowing discontinuous sheet switching in `L`), and a cap-uniform cubic-Gaussian
majorant (`h_bd`), proves via dominated parameter integration (`continuousOn_of_dominated`):
(i) continuity of `(∫_{b₀}^∞ h(L, 2a₁ + α, 2a₁ + α') dL) * F₂(2a₂ + α, 2a₂ + α')` on `[0, 1]²`,
and (ii) convergence of `doubleCapIntegral z β a₁ a₂ (fun S T => ∫ L in b₀..R, h L S T) F₂`
to `doubleCapIntegral z β a₁ a₂ (fun S T => ∫ L in Ioi b₀, h L S T) F₂` as `R → ∞`. -/
theorem doubleCap_handle_exhaustion_tendsto
    {b₀ M a₁ d₁ : ℝ} (hM : 0 ≤ M) (ha₁ : 0 < a₁) (hd₁ : 0 ≤ d₁)
    (z β a_col₁ a_col₂ : ℂ) (h : ℝ → ℂ → ℂ → ℂ) (F₂ : ℂ → ℂ → ℂ)
    (h_meas : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      AEStronglyMeasurable (fun L : ℝ =>
        h L (2 * a_col₁ + capAlpha z β q.1 q.2) (2 * a_col₁ + capAlphaPrime z β q.1 q.2))
        (volume.restrict (Ioi b₀)))
    (h_cont : ∀ᵐ L ∂(volume.restrict (Ioi b₀)),
      ContinuousOn (fun q : ℝ × ℝ =>
        h L (2 * a_col₁ + capAlpha z β q.1 q.2) (2 * a_col₁ + capAlphaPrime z β q.1 q.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hF₂_cont : ContinuousOn (fun q : ℝ × ℝ =>
      F₂ (2 * a_col₂ + capAlpha z β q.1 q.2) (2 * a_col₂ + capAlphaPrime z β q.1 q.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (h_bd : ∀ (L : ℝ), L ∈ Ioi b₀ → ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ‖h L (2 * a_col₁ + capAlpha z β u v) (2 * a_col₁ + capAlphaPrime z β u v)‖ ≤
        M * ((1 + L) ^ 3 * Real.exp (-a₁ * L ^ 2 + d₁ * L))) :
    ContinuousOn (fun q : ℝ × ℝ =>
      (∫ L in Ioi b₀, h L (2 * a_col₁ + capAlpha z β q.1 q.2) (2 * a_col₁ + capAlphaPrime z β q.1 q.2)) *
        F₂ (2 * a_col₂ + capAlpha z β q.1 q.2) (2 * a_col₂ + capAlphaPrime z β q.1 q.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
    Tendsto (fun R : ℝ =>
        doubleCapIntegral z β a_col₁ a_col₂ (fun S T => ∫ L in b₀..R, h L S T) F₂)
      atTop
      (𝓝 (doubleCapIntegral z β a_col₁ a_col₂ (fun S T => ∫ L in Ioi b₀, h L S T) F₂)) := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨CF, hCF⟩ := hcomp.exists_bound_of_continuousOn hF₂_cont
  set CF_nn : ℝ := max CF 0
  have hF₂_le : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ‖F₂ (2 * a_col₂ + capAlpha z β u v) (2 * a_col₂ + capAlphaPrime z β u v)‖ ≤ CF_nn := fun u hu v hv =>
    (hCF (u, v) ⟨hu, hv⟩).trans (le_max_left _ _)
  have hmaj_int : IntegrableOn (fun L : ℝ => M * ((1 + L) ^ 3 * Real.exp (-a₁ * L ^ 2 + d₁ * L)))
      (Ioi b₀) volume := (integrableOn_cubicGaussian_Ioi ha₁ hd₁).const_mul M
  let R₀ : ℝ := max (max b₀ 1) (2 * d₁ / a₁)
  have hres := doubleIntegral_tendsto_of_uniform_bound
    (fun R u v => (∫ L in b₀..R, h L (2 * a_col₁ + capAlpha z β u v) (2 * a_col₁ + capAlphaPrime z β u v)) *
      F₂ (2 * a_col₂ + capAlpha z β u v) (2 * a_col₂ + capAlphaPrime z β u v))
    (fun u v => (∫ L in Ioi b₀, h L (2 * a_col₁ + capAlpha z β u v) (2 * a_col₁ + capAlphaPrime z β u v)) *
      F₂ (2 * a_col₂ + capAlpha z β u v) (2 * a_col₂ + capAlphaPrime z β u v))
    (fun R => (M * CF_nn) * cubicGaussianTailBound a₁ R)
    R₀
    (fun R hR => by
      have hb₀R : b₀ ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
      have h1 : ContinuousOn (fun q : ℝ × ℝ => ∫ L in Ioc b₀ R,
          h L (2 * a_col₁ + capAlpha z β q.1 q.2) (2 * a_col₁ + capAlphaPrime z β q.1 q.2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
        MeasureTheory.continuousOn_of_dominated
          (bound := fun L : ℝ => M * ((1 + L) ^ 3 * Real.exp (-a₁ * L ^ 2 + d₁ * L)))
          (fun q hq => (h_meas q hq).mono_set Ioc_subset_Ioi_self)
          (fun q hq => (ae_restrict_iff' measurableSet_Ioc).mpr
            (Eventually.of_forall fun L hL => h_bd L hL.1 q.1 hq.1 q.2 hq.2))
          (hmaj_int.mono_set Ioc_subset_Ioi_self)
          (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self h_cont)
      have h1' : ContinuousOn (fun q : ℝ × ℝ => ∫ L in b₀..R,
          h L (2 * a_col₁ + capAlpha z β q.1 q.2) (2 * a_col₁ + capAlphaPrime z β q.1 q.2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
        h1.congr fun q _ => intervalIntegral.integral_of_le hb₀R
      exact h1'.mul hF₂_cont)
    (by simpa only [mul_zero] using (tendsto_const_nhds (x := M * CF_nn)).mul (cubic_gaussian_tail_tendsto_zero ha₁))
    (fun R hR u hu v hv => by
      have herr := (handle_integral_exhaustion_tendsto hM ha₁ hd₁
        (h_meas (u, v) ⟨hu, hv⟩) (fun L hL => h_bd L hL u hu v hv)).2.1 R hR
      rw [← sub_mul, norm_mul, norm_sub_rev]
      calc _ ≤ (M * cubicGaussianTailBound a₁ R) * CF_nn :=
            mul_le_mul herr (hF₂_le u hu v hv) (norm_nonneg _)
              (mul_nonneg hM (by unfold cubicGaussianTailBound; positivity))
        _ = (M * CF_nn) * cubicGaussianTailBound a₁ R := by ring)
  refine ⟨hres.1, ?_⟩
  unfold doubleCapIntegral
  exact (tendsto_const_nhds (x := doubleCapPrefactor z β)).mul hres.2

/-- **Discontinuous Sheet-Switching Control:**
verifies explicitly that a step-function spin-sheet switch `if L ≤ L_sw then h₁ else h₂`
(discontinuous across the outer-length threshold `L_sw`) satisfies `doubleCap_handle_exhaustion_tendsto`
without requiring global continuity in `L`. -/
theorem doubleCap_sheet_switch_exhaustion_control
    {b₀ L_sw M a₁ d₁ : ℝ} (hM : 0 ≤ M) (ha₁ : 0 < a₁) (hd₁ : 0 ≤ d₁)
    (z β a_col₁ a_col₂ : ℂ) (h₁ h₂ : ℝ → ℂ → ℂ → ℂ) (F₂ : ℂ → ℂ → ℂ)
    (h₁_meas : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      AEStronglyMeasurable (fun L : ℝ =>
        h₁ L (2 * a_col₁ + capAlpha z β q.1 q.2) (2 * a_col₁ + capAlphaPrime z β q.1 q.2))
        (volume.restrict (Ioi b₀)))
    (h₂_meas : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      AEStronglyMeasurable (fun L : ℝ =>
        h₂ L (2 * a_col₁ + capAlpha z β q.1 q.2) (2 * a_col₁ + capAlphaPrime z β q.1 q.2))
        (volume.restrict (Ioi b₀)))
    (h₁_cont : ∀ᵐ L ∂(volume.restrict (Ioi b₀)),
      ContinuousOn (fun q : ℝ × ℝ =>
        h₁ L (2 * a_col₁ + capAlpha z β q.1 q.2) (2 * a_col₁ + capAlphaPrime z β q.1 q.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (h₂_cont : ∀ᵐ L ∂(volume.restrict (Ioi b₀)),
      ContinuousOn (fun q : ℝ × ℝ =>
        h₂ L (2 * a_col₁ + capAlpha z β q.1 q.2) (2 * a_col₁ + capAlphaPrime z β q.1 q.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hF₂_cont : ContinuousOn (fun q : ℝ × ℝ =>
      F₂ (2 * a_col₂ + capAlpha z β q.1 q.2) (2 * a_col₂ + capAlphaPrime z β q.1 q.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (h₁_bd : ∀ L ∈ Ioi b₀, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ‖h₁ L (2 * a_col₁ + capAlpha z β u v) (2 * a_col₁ + capAlphaPrime z β u v)‖ ≤
        M * ((1 + L) ^ 3 * Real.exp (-a₁ * L ^ 2 + d₁ * L)))
    (h₂_bd : ∀ L ∈ Ioi b₀, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ‖h₂ L (2 * a_col₁ + capAlpha z β u v) (2 * a_col₁ + capAlphaPrime z β u v)‖ ≤
        M * ((1 + L) ^ 3 * Real.exp (-a₁ * L ^ 2 + d₁ * L))) :
    let h_sw : ℝ → ℂ → ℂ → ℂ := fun L S T => if L ≤ L_sw then h₁ L S T else h₂ L S T
    ContinuousOn (fun q : ℝ × ℝ =>
      (∫ L in Ioi b₀, h_sw L (2 * a_col₁ + capAlpha z β q.1 q.2) (2 * a_col₁ + capAlphaPrime z β q.1 q.2)) *
        F₂ (2 * a_col₂ + capAlpha z β q.1 q.2) (2 * a_col₂ + capAlphaPrime z β q.1 q.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
    Tendsto (fun R : ℝ =>
        doubleCapIntegral z β a_col₁ a_col₂ (fun S T => ∫ L in b₀..R, h_sw L S T) F₂)
      atTop
      (𝓝 (doubleCapIntegral z β a_col₁ a_col₂ (fun S T => ∫ L in Ioi b₀, h_sw L S T) F₂)) := by
  intro h_sw
  refine doubleCap_handle_exhaustion_tendsto hM ha₁ hd₁ z β a_col₁ a_col₂ h_sw F₂ ?_ ?_ hF₂_cont ?_
  · intro q hq
    have hpiece : (fun L : ℝ => h_sw L (2 * a_col₁ + capAlpha z β q.1 q.2) (2 * a_col₁ + capAlphaPrime z β q.1 q.2)) =
        Set.piecewise (Iic L_sw)
          (fun L : ℝ => h₁ L (2 * a_col₁ + capAlpha z β q.1 q.2) (2 * a_col₁ + capAlphaPrime z β q.1 q.2))
          (fun L : ℝ => h₂ L (2 * a_col₁ + capAlpha z β q.1 q.2) (2 * a_col₁ + capAlphaPrime z β q.1 q.2)) := by
      ext L; simp [h_sw, Set.piecewise, Set.mem_Iic]
    rw [hpiece]
    exact AEStronglyMeasurable.piecewise measurableSet_Iic (h₁_meas q hq).restrict (h₂_meas q hq).restrict
  · filter_upwards [h₁_cont, h₂_cont] with L hL₁ hL₂
    by_cases hL : L ≤ L_sw
    · simpa only [h_sw, if_pos hL] using hL₁
    · simpa only [h_sw, if_neg hL] using hL₂
  · intro L hL u hu v hv
    dsimp only [h_sw]; split_ifs
    · exact h₁_bd L hL u hu v hv
    · exact h₂_bd L hL u hu v hv

/-- **Own-Receiving Quotient Convergence under `R → ∞` Exhaustion:**
lifts `g_A^R → g_A` and `g_Z^R → g_Z` (with fixed `A, C_AZ, C_ZZ, Z`) to convergence of
`ownReceivingQuotient` and `factorOneGravReceivingB2` on the full `b₀`-regulated domain. -/
theorem ownReceivingQuotient_exhaustion_tendsto
    (F₀ C_FZ C_ZZ Z : ℂ) (gF_R gZ_R : ℝ → ℂ) (gF gZ : ℂ)
    (hgF : Tendsto gF_R atTop (𝓝 gF)) (hgZ : Tendsto gZ_R atTop (𝓝 gZ)) :
    Tendsto (fun R : ℝ => ownReceivingQuotient F₀ (gF_R R) (gZ_R R) C_FZ C_ZZ Z)
      atTop (𝓝 (ownReceivingQuotient F₀ gF gZ C_FZ C_ZZ Z)) := by
  unfold ownReceivingQuotient
  exact (((hgF.div_const Z).sub (((tendsto_const_nhds (x := F₀)).mul hgZ).div_const (Z ^ 2))).sub
    (tendsto_const_nhds (x := C_FZ / Z ^ 2))).add (tendsto_const_nhds (x := F₀ * C_ZZ / Z ^ 3))

end FullDomainExhaustion

end SixBirdsBH.Replica.Gravitational.ReplicaDirac
