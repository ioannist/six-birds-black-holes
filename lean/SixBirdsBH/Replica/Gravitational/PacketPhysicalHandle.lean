import SixBirdsBH.Replica.Gravitational.PacketWardHandle
import SixBirdsBH.Replica.Gravitational.PacketBGReturn
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Profile Edge Derivative, Weighted Fixed-`ℓ` Handle Formula, and Physical Handle Limit

Completes the handle branch of the fixed-`ℓ` to physical-scaling bridge:
1. Computes the exact endpoint logarithmic derivative of `bohrRawQProfile lam` at `±a`:
   `deriv (bohrRawQProfile lam) a = -(8 * bohrEdgeZeta lam / a) * bohrRawQProfile lam a`,
   where `bohrEdgeZeta lam = ∑' n : ℕ, q^(n+1) / (1 - q^(n+1))^2`.
2. Evaluates `endpointContraction a (arcs lam f / bohrRawQProfile lam)` on weighted `C^{24}`
   functions as an explicit arcsine integral retaining both endpoints `±a`, and transfers
   `rh.meanCoeff 1` from weighted polynomials to all weighted `C^{24}` tests and all compactly
   supported `C^{24}` tests inside `(-a, a)`.
3. Proves `lam^2 * bohrEdgeZeta lam → π^2 / 6` as `lam ↓ 0`, performs the positive arcsine
   change of variables `x = a (1 - lam^2 E)`, and proves
   `physicalHandleScale lam * rh_lam.meanCoeff 1 (w ∘ physicalEnergy q) → ∫_{E > 0} w(E) * (3 - 4 π^2 E) / (96 √2 π E^(5/2)) dE`
   for arbitrary compactly supported `C^{24}` test functions `w` on `(0, ∞)`, instantiated in
   particular on the canonical squared packet amplitudes.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.PacketWard

open MeasureTheory MeasureTheory.Measure Set Filter Real Polynomial
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.PacketBG
open SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame
open SixBirdsBH.Replica.Gravitational.CanonicalPacketTilt
open SixBirdsBH.Replica.Gravitational.BohrBeyRigidity
open SixBirdsBH.Replica.Gravitational.BohrSpectralQuantiles
open SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn
open scoped ENNReal Topology BigOperators Interval

set_option maxHeartbeats 1500000

/-! ### Section 1: Endpoint Logarithmic Derivative of `bohrRawQProfile` -/

section ProfileEdgeDerivative

/-- Edge zeta sum `Z_q = ∑_{n ≥ 1} q^n / (1 - q^n)^2` at `q = e^{-lam}`. -/
def bohrEdgeZeta (lam : ℝ) : ℝ :=
  ∑' n : ℕ, (canonicalHeatQ lam) ^ (n + 1) / (1 - (canonicalHeatQ lam) ^ (n + 1)) ^ 2

private def rawFactorR (q x : ℝ) (n : ℕ) : ℝ :=
  (1 + q ^ (n + 1)) ^ 2 - (1 - q) * q ^ (n + 1) * x ^ 2

private theorem q_pos {lam : ℝ} : 0 < canonicalHeatQ lam := Real.exp_pos _

private theorem q_lt_one {lam : ℝ} (hl : 0 < lam) : canonicalHeatQ lam < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)

private theorem a_pos {lam : ℝ} (hl : 0 < lam) : 0 < bohrRawRadius lam :=
  div_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr (q_lt_one hl)))

private theorem a_sq {lam : ℝ} (hl : 0 < lam) :
    (bohrRawRadius lam) ^ 2 = 4 / (1 - canonicalHeatQ lam) := by
  rw [bohrRawRadius, div_pow, Real.sq_sqrt (sub_nonneg.mpr (q_lt_one hl).le)]; norm_num

/-- `bohrRawQProfile lam` is an even function of `x`. -/
theorem bohrRawQProfile_even (lam x : ℝ) :
    bohrRawQProfile lam (-x) = bohrRawQProfile lam x := by
  unfold bohrRawQProfile
  congr 1
  refine tprod_congr fun n => ?_
  show (1 + canonicalHeatQ lam ^ (n + 1)) ^ 2 -
      (1 - canonicalHeatQ lam) * canonicalHeatQ lam ^ (n + 1) * (-x) ^ 2 =
    (1 + canonicalHeatQ lam ^ (n + 1)) ^ 2 -
      (1 - canonicalHeatQ lam) * canonicalHeatQ lam ^ (n + 1) * x ^ 2
  ring

/-- The derivative of `bohrRawQProfile lam` is odd. -/
theorem deriv_bohrRawQProfile_neg {lam : ℝ} (hl : 0 < lam) (x : ℝ) :
    deriv (bohrRawQProfile lam) (-x) = -deriv (bohrRawQProfile lam) x := by
  have hd : HasDerivAt (fun t => bohrRawQProfile lam (-t)) (-deriv (bohrRawQProfile lam) (-x)) x := by
    have h1 := ((bohr_raw_q_profile_differentiable hl (-x)).hasDerivAt).comp x (hasDerivAt_neg x)
    simpa [mul_neg_one] using h1
  have hd2 : HasDerivAt (fun t => bohrRawQProfile lam (-t)) (deriv (bohrRawQProfile lam) x) x := by
    simpa only [bohrRawQProfile_even] using (bohr_raw_q_profile_differentiable hl x).hasDerivAt
  linarith [hd.unique hd2]

private theorem rawFactorR_lower {lam x R₀ : ℝ} (hl : 0 < lam)
    (hR₀ : R₀ < bohrRawRadius lam * Real.cosh (lam / 2)) (hR₀_nn : 0 ≤ R₀)
    (hx : |x| ≤ R₀) (n : ℕ) :
    (1 - (R₀ / (bohrRawRadius lam * Real.cosh (lam / 2))) ^ 2) ≤
      rawFactorR (canonicalHeatQ lam) x n := by
  let q := canonicalHeatQ lam
  let a := bohrRawRadius lam
  have hq0 : 0 < q := q_pos
  have hq1 : q < 1 := q_lt_one hl
  have ha : 0 < a := a_pos hl
  have hch : 0 < Real.cosh (lam / 2) := lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _)
  have hroot_pos : 0 < a * Real.cosh (lam / 2) := mul_pos ha hch
  set ρ := (R₀ / (a * Real.cosh (lam / 2))) ^ 2
  have hρ_lt : ρ < 1 := by
    rw [show (1 : ℝ) = 1 ^ 2 by norm_num]
    exact sq_lt_sq' (by linarith [div_nonneg hR₀_nn hroot_pos.le]) ((div_lt_one hroot_pos).mpr hR₀)
  have hρ_nn : 0 ≤ ρ := sq_nonneg _
  have hcosh_sq : (1 - q) * (a * Real.cosh (lam / 2)) ^ 2 = q⁻¹ * (1 + q) ^ 2 := by
    have h1 : (1 - q) * a ^ 2 = 4 := by
      have h1q : 1 - canonicalHeatQ lam ≠ 0 := (sub_pos.mpr hq1).ne'
      dsimp only [a, q]; rw [a_sq hl]; field_simp [h1q]
    have h2 : 4 * (Real.cosh (lam / 2)) ^ 2 = q⁻¹ * (1 + q) ^ 2 := by
      rw [Real.cosh_eq]
      have he : Real.exp (lam / 2) ^ 2 = q⁻¹ := by
        rw [← Real.exp_nat_mul]; simp only [q, canonicalHeatQ, ← Real.exp_neg]; congr 1; ring
      have he' : Real.exp (-(lam / 2)) ^ 2 = q := by
        rw [← Real.exp_nat_mul]; simp only [q, canonicalHeatQ]; congr 1; ring
      have hprod : Real.exp (lam / 2) * Real.exp (-(lam / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      calc 4 * ((Real.exp (lam / 2) + Real.exp (-(lam / 2))) / 2) ^ 2
          = Real.exp (lam / 2) ^ 2 + 2 * (Real.exp (lam / 2) * Real.exp (-(lam / 2))) +
              Real.exp (-(lam / 2)) ^ 2 := by ring
        _ = q⁻¹ + 2 + q := by rw [he, he', hprod]; ring
        _ = q⁻¹ * (1 + q) ^ 2 := by field_simp [hq0.ne']; ring
    calc (1 - q) * (a * Real.cosh (lam / 2)) ^ 2
        = ((1 - q) * a ^ 2) * (Real.cosh (lam / 2)) ^ 2 := by ring
      _ = 4 * (Real.cosh (lam / 2)) ^ 2 := by rw [h1]
      _ = q⁻¹ * (1 + q) ^ 2 := h2
  have hterm : (1 - q) * q ^ (n + 1) * x ^ 2 ≤ ρ * (1 + q ^ (n + 1)) ^ 2 := by
    have hxsq : x ^ 2 ≤ R₀ ^ 2 := sq_le_sq.mpr (hx.trans (le_abs_self _))
    have hRsq : R₀ ^ 2 = ρ * (a * Real.cosh (lam / 2)) ^ 2 := by
      dsimp only [ρ]; rw [div_pow]; field_simp [hroot_pos.ne']
    have hstep1 : (1 - q) * q ^ (n + 1) * x ^ 2 ≤ ρ * (q ^ n * (1 + q) ^ 2) := by
      calc (1 - q) * q ^ (n + 1) * x ^ 2
          ≤ (1 - q) * q ^ (n + 1) * R₀ ^ 2 := by
            gcongr; exact mul_nonneg (sub_nonneg.mpr hq1.le) (pow_nonneg hq0.le _)
        _ = ρ * (q ^ (n + 1) * ((1 - q) * (a * Real.cosh (lam / 2)) ^ 2)) := by rw [hRsq]; ring
        _ = ρ * (q ^ (n + 1) * (q⁻¹ * (1 + q) ^ 2)) := by rw [hcosh_sq]
        _ = ρ * (q ^ n * (1 + q) ^ 2) := by
            rw [pow_succ]; field_simp [hq0.ne']
    have hstep2 : q ^ n * (1 + q) ^ 2 ≤ (1 + q ^ (n + 1)) ^ 2 := by
      have hid : (1 + q ^ (n + 1)) ^ 2 - q ^ n * (1 + q) ^ 2 =
          (1 - q ^ n) * (1 - q ^ (n + 2)) := by
        have h1 : q ^ (n + 1) = q ^ n * q := pow_succ q n
        have h2 : q ^ (n + 2) = q ^ n * q ^ 2 := by rw [pow_add]
        rw [h1, h2]; ring
      have hnn : 0 ≤ (1 - q ^ n) * (1 - q ^ (n + 2)) :=
        mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le))
          (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le))
      linarith
    exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hρ_nn)
  have hone : (1 : ℝ) ≤ (1 + q ^ (n + 1)) ^ 2 := by
    nlinarith [pow_nonneg hq0.le (n + 1)]
  unfold rawFactorR
  nlinarith

private theorem exp_tsum_log_eq_tprod {f : ℕ → ℝ} (hpos : ∀ n, 0 < f n)
    (hsum : Summable (fun n => Real.log (f n))) :
    Real.exp (∑' n, Real.log (f n)) = ∏' n, f n := by
  have hp : HasProd f (Real.exp (∑' n, Real.log (f n))) := by
    have h1 := (Real.continuous_exp.tendsto (∑' n, Real.log (f n))).comp hsum.hasSum
    refine h1.congr fun s => ?_
    dsimp only [Function.comp_apply]
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun n _ => Real.exp_log (hpos n)
  exact hp.tprod_eq.symm

/-- **Exact Endpoint Logarithmic Derivative of `bohrRawQProfile`:**
`deriv (bohrRawQProfile lam) a = -(8 * bohrEdgeZeta lam / a) * bohrRawQProfile lam a`. -/
theorem deriv_bohrRawQProfile_edge {lam : ℝ} (hl : 0 < lam) :
    deriv (bohrRawQProfile lam) (bohrRawRadius lam) =
      -(8 * bohrEdgeZeta lam / bohrRawRadius lam) * bohrRawQProfile lam (bohrRawRadius lam) := by
  let q := canonicalHeatQ lam
  let a := bohrRawRadius lam
  let Q := canonicalHeatPochhammer lam
  have hq0 : 0 < q := q_pos
  have hq1 : q < 1 := q_lt_one hl
  have ha : 0 < a := a_pos hl
  have hch_gt : 1 < Real.cosh (lam / 2) := Real.one_lt_cosh.mpr (by positivity)
  let R₀ : ℝ := a * (1 + Real.cosh (lam / 2)) / 2
  have haR₀ : a < R₀ := by dsimp only [R₀]; nlinarith
  have hR₀root : R₀ < a * Real.cosh (lam / 2) := by dsimp only [R₀]; nlinarith
  have hR₀_pos : 0 < R₀ := lt_trans ha haR₀
  let c : ℝ := 1 - (R₀ / (a * Real.cosh (lam / 2))) ^ 2
  have hc_pos : 0 < c := by
    have hroot_pos : 0 < a * Real.cosh (lam / 2) := mul_pos ha (lt_trans zero_lt_one hch_gt)
    dsimp only [c]
    have hlt : (R₀ / (a * Real.cosh (lam / 2))) ^ 2 < 1 := by
      rw [show (1 : ℝ) = 1 ^ 2 by norm_num]
      exact sq_lt_sq' (by linarith [div_pos hR₀_pos hroot_pos]) ((div_lt_one hroot_pos).mpr hR₀root)
    linarith
  have hc_le_one : c ≤ 1 := by dsimp only [c]; linarith [sq_nonneg (R₀ / (a * Real.cosh (lam / 2)))]
  have hlow : ∀ x ∈ Ioo (-R₀) R₀, ∀ n : ℕ, c ≤ rawFactorR q x n := fun x hx n =>
    rawFactorR_lower hl hR₀root hR₀_pos.le (abs_le.mpr ⟨hx.1.le, hx.2.le⟩) n
  have hgeom : Summable (fun n : ℕ => q ^ (n + 1)) := by
    simpa only [pow_succ] using (summable_geometric_of_lt_one hq0.le hq1).mul_right q
  let g : ℕ → ℝ → ℝ := fun n x => Real.log (rawFactorR q x n)
  let g' : ℕ → ℝ → ℝ := fun n x => -(2 * (1 - q) * q ^ (n + 1) * x) / rawFactorR q x n
  have hg_sum : ∀ x ∈ Ioo (-R₀) R₀, Summable (fun n => g n x) := fun x hx => by
    let B : ℝ := (3 + (1 - q) * R₀ ^ 2) / c
    refine Summable.of_norm_bounded (hgeom.mul_left B) fun n => ?_
    have hf_pos : 0 < rawFactorR q x n := lt_of_lt_of_le hc_pos (hlow x hx n)
    have hdev : rawFactorR q x n - 1 = q ^ (n + 1) * (2 + q ^ (n + 1) - (1 - q) * x ^ 2) := by
      unfold rawFactorR; ring
    have hdev_abs : |rawFactorR q x n - 1| ≤ (3 + (1 - q) * R₀ ^ 2) * q ^ (n + 1) := by
      rw [hdev, abs_mul, abs_of_pos (pow_pos hq0 _), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0.le _)
      have hx2 : x ^ 2 ≤ R₀ ^ 2 := sq_le_sq.mpr ((abs_le.mpr ⟨hx.1.le, hx.2.le⟩).trans (le_abs_self _))
      have hqpow : q ^ (n + 1) ≤ 1 := pow_le_one₀ hq0.le hq1.le
      rw [abs_le]
      constructor <;> nlinarith [pow_nonneg hq0.le (n + 1), sq_nonneg x]
    have hlog_upper : g n x ≤ B * q ^ (n + 1) := by
      have h1 : g n x ≤ rawFactorR q x n - 1 := Real.log_le_sub_one_of_pos hf_pos
      have h2 : rawFactorR q x n - 1 ≤ |rawFactorR q x n - 1| := le_abs_self _
      have h3 : (3 + (1 - q) * R₀ ^ 2) ≤ B := by
        dsimp only [B]; rw [le_div_iff₀ hc_pos]
        have hnn : 0 ≤ 3 + (1 - q) * R₀ ^ 2 := by nlinarith [sub_pos.mpr hq1, sq_nonneg R₀]
        nlinarith [hc_le_one]
      exact (h1.trans h2).trans (hdev_abs.trans (mul_le_mul_of_nonneg_right h3 (pow_nonneg hq0.le _)))
    have hlog_lower : -(B * q ^ (n + 1)) ≤ g n x := by
      have h1 : -g n x = Real.log ((rawFactorR q x n)⁻¹) := (Real.log_inv _).symm
      have h2 : Real.log ((rawFactorR q x n)⁻¹) ≤ (rawFactorR q x n)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hf_pos)
      have h3 : (rawFactorR q x n)⁻¹ - 1 = -(rawFactorR q x n - 1) / rawFactorR q x n := by
        field_simp [hf_pos.ne']; ring
      have h4 : -(rawFactorR q x n - 1) / rawFactorR q x n ≤ |rawFactorR q x n - 1| / c := by
        calc -(rawFactorR q x n - 1) / rawFactorR q x n
            ≤ |rawFactorR q x n - 1| / rawFactorR q x n :=
              div_le_div_of_nonneg_right (neg_le_abs _) hf_pos.le
          _ ≤ |rawFactorR q x n - 1| / c :=
              div_le_div_of_nonneg_left (abs_nonneg _) hc_pos (hlow x hx n)
      have h5 : |rawFactorR q x n - 1| / c ≤ B * q ^ (n + 1) := by
        dsimp only [B]; rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hdev_abs hc_pos.le
      linarith
    rw [Real.norm_eq_abs, abs_le]; exact ⟨hlog_lower, hlog_upper⟩
  have hg_deriv : ∀ n : ℕ, ∀ x ∈ Ioo (-R₀) R₀, HasDerivAt (g n) (g' n x) x := fun n x hx => by
    have hf_pos : 0 < rawFactorR q x n := lt_of_lt_of_le hc_pos (hlow x hx n)
    have hpoly : HasDerivAt (fun t => rawFactorR q t n) (-(2 * (1 - q) * q ^ (n + 1) * x)) x := by
      unfold rawFactorR
      have h1 : HasDerivAt (fun t : ℝ => (1 - q) * q ^ (n + 1) * t ^ 2)
          ((1 - q) * q ^ (n + 1) * (2 * x)) x := by
        simpa [pow_one] using (hasDerivAt_pow 2 x).const_mul ((1 - q) * q ^ (n + 1))
      convert (hasDerivAt_const x ((1 + q ^ (n + 1)) ^ 2)).sub h1 using 1; ring
    exact hpoly.log hf_pos.ne'
  have hg'_bound : ∀ n : ℕ, ∀ x ∈ Ioo (-R₀) R₀, ‖g' n x‖ ≤ (2 * (1 - q) * R₀ / c) * q ^ (n + 1) :=
    fun n x hx => by
      have hf_pos : 0 < rawFactorR q x n := lt_of_lt_of_le hc_pos (hlow x hx n)
      have hxabs : |x| ≤ R₀ := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
      dsimp only [g']
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_mul, abs_mul,
        abs_of_pos two_pos, abs_of_pos (sub_pos.mpr hq1), abs_of_pos (pow_pos hq0 _),
        abs_of_pos hf_pos]
      have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
      calc 2 * (1 - q) * q ^ (n + 1) * |x| / rawFactorR q x n
          ≤ 2 * (1 - q) * q ^ (n + 1) * R₀ / c := by
            refine (div_le_div_of_nonneg_right ?_ hf_pos.le).trans
              (div_le_div_of_nonneg_left (by positivity) hc_pos (hlow x hx n))
            exact mul_le_mul_of_nonneg_left hxabs (by positivity)
        _ = (2 * (1 - q) * R₀ / c) * q ^ (n + 1) := by ring
  have htsum_deriv : HasDerivAt (fun z => ∑' n, g n z) (∑' n, g' n a) a :=
    hasDerivAt_tsum_of_isPreconnected (hgeom.mul_left _) isOpen_Ioo isPreconnected_Ioo
      hg_deriv hg'_bound ⟨by linarith, hR₀_pos⟩ (hg_sum 0 ⟨by linarith, hR₀_pos⟩)
      ⟨by linarith, haR₀⟩
  have hprof_eq : bohrRawQProfile lam =ᶠ[𝓝 a] fun z => (1 - q) * Q * Real.exp (∑' n, g n z) := by
    have ha_mem : a ∈ Ioo (-R₀) R₀ := ⟨by linarith, haR₀⟩
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ha_mem) fun z hz => ?_
    dsimp only [g]
    rw [exp_tsum_log_eq_tprod (fun n => lt_of_lt_of_le hc_pos (hlow z hz n)) (hg_sum z hz)]
    rfl
  have hprof_deriv : HasDerivAt (bohrRawQProfile lam)
      ((1 - q) * Q * (Real.exp (∑' n, g n a) * ∑' n, g' n a)) a :=
    ((htsum_deriv.exp).const_mul ((1 - q) * Q)).congr_of_eventuallyEq hprof_eq
  rw [hprof_deriv.deriv]
  have hHa : (1 - q) * Q * Real.exp (∑' n, g n a) = bohrRawQProfile lam a :=
    (hprof_eq.self_of_nhds).symm
  have hg'_a : ∀ n : ℕ, g' n a = -(8 / a) * (q ^ (n + 1) / (1 - q ^ (n + 1)) ^ 2) := fun n => by
    have h1q_ne : 1 - canonicalHeatQ lam ≠ 0 := (sub_pos.mpr hq1).ne'
    have hrf : rawFactorR q a n = (1 - q ^ (n + 1)) ^ 2 := by
      unfold rawFactorR; dsimp only [a, q]; rw [a_sq hl]; field_simp [h1q_ne]; ring
    have h1q : 2 * (1 - q) * a = 8 / a := by
      have ha2 : (1 - q) * a ^ 2 = 4 := by
        dsimp only [a, q]; rw [a_sq hl]; field_simp [h1q_ne]
      field_simp [ha.ne']; linarith
    dsimp only [g']; rw [hrf]
    calc -(2 * (1 - q) * q ^ (n + 1) * a) / (1 - q ^ (n + 1)) ^ 2
        = -((2 * (1 - q) * a) * q ^ (n + 1)) / (1 - q ^ (n + 1)) ^ 2 := by ring
      _ = -(8 / a) * (q ^ (n + 1) / (1 - q ^ (n + 1)) ^ 2) := by rw [h1q]; ring
  have hsum_eq : (∑' n, g' n a) = -(8 * bohrEdgeZeta lam / a) := by
    simp_rw [hg'_a, tsum_mul_left]; unfold bohrEdgeZeta; ring
  calc (1 - q) * Q * (Real.exp (∑' n, g n a) * ∑' n, g' n a)
      = (∑' n, g' n a) * ((1 - q) * Q * Real.exp (∑' n, g n a)) := by ring
    _ = -(8 * bohrEdgeZeta lam / a) * bohrRawQProfile lam a := by rw [hHa, hsum_eq]

end ProfileEdgeDerivative

/-! ### Section 2: Fixed-`ℓ` Handle Kernel and Weighted `C^{24}` Transfer -/

section FixedEllHandleKernel

/-- Fixed-`ℓ` handle kernel on `(-a, a)`, retaining both endpoints `±a`. -/
def fixedEllHandleKernel (lam y : ℝ) : ℝ :=
  let a := bohrRawRadius lam
  1 / (a - y) ^ 2 + 1 / (a + y) ^ 2 +
    ((1 - 8 * bohrEdgeZeta lam) / a) * (1 / (a - y) + 1 / (a + y))

/-- Fixed-`ℓ` handle functional evaluated as an arcsine integral on `[-a, a]`. -/
def fixedEllHandleIntegral (lam : ℝ) (f : ℝ → ℝ) : ℝ :=
  (1 / (16 * bohrRawQProfile lam (bohrRawRadius lam))) *
    ∫ y, f y * fixedEllHandleKernel lam y ∂WallInverse.arc (bohrRawRadius lam)

private theorem arc_ae_ne_endpoints {a : ℝ} (ha : 0 < a) :
    ∀ᵐ y ∂WallInverse.arc a, y ≠ a ∧ y ≠ -a := by
  unfold WallInverse.arc
  apply ae_smul_measure
  have hmeas : MeasurableSet {y : ℝ | y ≠ a ∧ y ≠ -a} :=
    (isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl).measurableSet
  rw [ae_map_iff (by fun_prop) hmeas]
  have hsub : {θ : ℝ | θ ∈ Ioc (0 : ℝ) π ∧ ¬(a * cos θ ≠ a ∧ a * cos θ ≠ -a)} ⊆ {π} := by
    intro θ ⟨⟨h0, hπ⟩, hnot⟩
    by_contra hne
    have hlt : θ < π := lt_of_le_of_ne hπ hne
    have h1 : cos θ < 1 := by
      have := Real.strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le) ⟨h0.le, hπ⟩ h0
      rwa [cos_zero] at this
    have h2 : -1 < cos θ := by
      have := Real.strictAntiOn_cos ⟨h0.le, hπ⟩ (right_mem_Icc.mpr pi_pos.le) hlt
      rwa [cos_pi] at this
    exact hnot ⟨by nlinarith, by nlinarith⟩
  rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
  exact measure_mono_null (fun θ hθ => hsub (Classical.not_imp.mp hθ)) (measure_singleton π)

private theorem chord_deriv_at_zero_jet {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x y : ℝ}
    (hxy : x ≠ y) (hfx : f x = 0) (hdfx : deriv f x = 0) :
    WallInverse.mean (fun t => 1 * (1 - t)) (deriv (deriv f)) x y = f y / (x - y) ^ 2 := by
  have hd1 : HasDerivAt (fun z => WallInverse.chord f z y)
      (WallInverse.mean (fun t => 1 * (1 - t)) (deriv (deriv f)) x y) x := by
    have h := WallInverse.mean_diff (p := fun _ => 1) continuous_const
      ((contDiff_succ_iff_deriv.mp hf).2.2) x y
    simpa [WallInverse.chord, WallInverse.mean] using h
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hd2 : HasDerivAt (fun z => (f z - f y) / (z - y))
      ((deriv f x * (x - y) - (f x - f y) * 1) / (x - y) ^ 2) x :=
    (((hf1.differentiable one_ne_zero x).hasDerivAt).sub_const (f y)).div
      ((hasDerivAt_id x).sub_const y) hsub_ne
  have hev : (fun z => WallInverse.chord f z y) =ᶠ[𝓝 x] fun z => (f z - f y) / (z - y) := by
    refine Filter.eventually_of_mem (isOpen_ne.mem_nhds hxy) fun z hz => ?_
    have hz' : z - y ≠ 0 := sub_ne_zero.mpr hz
    exact eq_div_of_mul_eq hz' (by rw [mul_comm]; exact WallInverse.chord_mul hf1 z y)
  have hd2' := hd2.congr_of_eventuallyEq hev
  rw [hd1.unique hd2', hfx, hdfx]; ring

private theorem weightedEdge_endpoint_jets {a : ℝ} {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) :
    let f := weightedEdge a h
    f a = 0 ∧ f (-a) = 0 ∧ deriv f a = 0 ∧ deriv f (-a) = 0 := by
  intro f
  have hfa : f a = 0 := by simp [f, weightedEdge, edgeWeightExponent]
  have hfna : f (-a) = 0 := by simp [f, weightedEdge, edgeWeightExponent]
  have hd : ∀ x, HasDerivAt f
      (((edgeWeightExponent : ℕ) : ℝ) * (a ^ 2 - x ^ 2) ^ (edgeWeightExponent - 1) * (-2 * x) * h x +
        (a ^ 2 - x ^ 2) ^ edgeWeightExponent * deriv h x) x := fun x => by
    have hw : HasDerivAt (fun t : ℝ => (a ^ 2 - t ^ 2) ^ edgeWeightExponent)
        (((edgeWeightExponent : ℕ) : ℝ) * (a ^ 2 - x ^ 2) ^ (edgeWeightExponent - 1) * (-2 * x)) x := by
      have h1 : HasDerivAt (fun t : ℝ => a ^ 2 - t ^ 2) (-2 * x) x := by
        simpa [pow_one] using (hasDerivAt_const x (a ^ 2)).sub (hasDerivAt_pow 2 x)
      simpa [mul_assoc] using (hasDerivAt_pow edgeWeightExponent (a ^ 2 - x ^ 2)).comp x h1
    exact hw.mul ((hh.of_le (by norm_num)).differentiable one_ne_zero x).hasDerivAt
  refine ⟨hfa, hfna, ?_, ?_⟩
  · rw [(hd a).deriv]; simp [edgeWeightExponent]
  · rw [(hd (-a)).deriv]; simp [edgeWeightExponent]

/-- Exact evaluation of `endpointContraction a (arcs lam f / bohrRawQProfile lam)` as
`fixedEllHandleIntegral lam f` on every weighted `C^{24}` test function `f = weightedEdge a h`. -/
theorem endpointContraction_arcs_div_profile_eq_integral {lam : ℝ} (hl : 0 < lam)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 24 h) :
    let a := bohrRawRadius lam
    let f := weightedEdge a h
    endpointContraction a (fun t => WallInverse.arcs lam f t / bohrRawQProfile lam t) =
      fixedEllHandleIntegral lam f := by
  intro a f
  have ha : 0 < a := a_pos hl
  have hH_pos : 0 < bohrRawQProfile lam a := bohr_raw_q_profile_positive hl (by rw [abs_of_pos ha])
  have hH_neg : bohrRawQProfile lam (-a) = bohrRawQProfile lam a := bohrRawQProfile_even lam a
  have hf_cd : ContDiff ℝ 24 f :=
    ((contDiff_const.sub (contDiff_id.pow 2)).pow edgeWeightExponent).mul hh
  have hf2 : ContDiff ℝ 2 f := hf_cd.of_le (by norm_num)
  have hf1 : ContDiff ℝ 1 f := hf_cd.of_le (by norm_num)
  obtain ⟨hfa, hfna, hdfa, hdfna⟩ := weightedEdge_endpoint_jets (a := a) (hh.of_le (by norm_num))
  have hu_cd : ContDiff ℝ 1 (WallInverse.arcs lam f) :=
    WallInverse.A_smooth (n := 1) (by simpa using hf2) a
  have hu_deriv : ∀ x, HasDerivAt (WallInverse.arcs lam f)
      (∫ y, WallInverse.mean (fun t => 1 * (1 - t)) (deriv (deriv f)) x y ∂WallInverse.arc a) x :=
    fun x => by
      have hd1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf2).2.2
      have h := (WallInverse.on_arc a).diff
        (WallInverse.mean_cont (p := fun _ => 1) continuous_const (hf1.continuous_deriv le_rfl))
        (WallInverse.mean_cont (p := fun t => 1 * (1 - t)) (by fun_prop) (hd1.continuous_deriv le_rfl))
        (WallInverse.mean_diff (p := fun _ => 1) continuous_const hd1) x
      simpa [WallInverse.arcs, WallInverse.A, WallInverse.chord, WallInverse.mean] using h
  have hv_deriv : ∀ x, bohrRawQProfile lam x ≠ 0 →
      HasDerivAt (fun t => WallInverse.arcs lam f t / bohrRawQProfile lam t)
        ((deriv (WallInverse.arcs lam f) x * bohrRawQProfile lam x -
          WallInverse.arcs lam f x * deriv (bohrRawQProfile lam) x) / (bohrRawQProfile lam x) ^ 2) x :=
    fun x hne =>
      ((hu_cd.differentiable one_ne_zero x).hasDerivAt).div
        ((bohr_raw_q_profile_differentiable hl x).hasDerivAt) hne
  have hda := (hv_deriv a hH_pos.ne').deriv
  have hdna := (hv_deriv (-a) (by rw [hH_neg]; exact hH_pos.ne')).deriv
  have hH'_neg := deriv_bohrRawQProfile_neg hl a
  have hH'_a : deriv (bohrRawQProfile lam) a = -(8 * bohrEdgeZeta lam / a) * bohrRawQProfile lam a :=
    deriv_bohrRawQProfile_edge hl
  have hcomb : endpointContraction a (fun t => WallInverse.arcs lam f t / bohrRawQProfile lam t) =
      (1 / (16 * bohrRawQProfile lam a)) *
        ((deriv (WallInverse.arcs lam f) a + deriv (WallInverse.arcs lam f) (-a)) -
          ((1 - 8 * bohrEdgeZeta lam) / a) *
            (WallInverse.arcs lam f a - WallInverse.arcs lam f (-a))) := by
    unfold endpointContraction
    rw [hda, hdna, hH_neg, hH'_neg, hH'_a]
    simp only [hH_neg]
    field_simp [hH_pos.ne', ha.ne']
    ring
  rw [hcomb, fixedEllHandleIntegral]
  congr 1
  have hae := arc_ae_ne_endpoints ha
  have hi_u : ∀ x, Integrable (fun y => WallInverse.chord f x y) (WallInverse.arc a) := fun x =>
    (WallInverse.on_arc a).int (WallInverse.left (WallInverse.chord_cont hf1) x)
  have hi_du : ∀ x, Integrable (fun y => WallInverse.mean (fun t => 1 * (1 - t)) (deriv (deriv f)) x y)
      (WallInverse.arc a) := fun x =>
    (WallInverse.on_arc a).int (WallInverse.left
      (WallInverse.mean_cont (p := fun t => 1 * (1 - t)) (by fun_prop)
        ((contDiff_succ_iff_deriv.mp hf2).2.2.continuous_deriv le_rfl)) x)
  rw [(hu_deriv a).deriv, (hu_deriv (-a)).deriv]
  change (∫ y, _ ∂WallInverse.arc a) + (∫ y, _ ∂WallInverse.arc a) -
      ((1 - 8 * bohrEdgeZeta lam) / a) *
        ((∫ y, WallInverse.chord f a y ∂WallInverse.arc a) -
          (∫ y, WallInverse.chord f (-a) y ∂WallInverse.arc a)) = _
  rw [← integral_add (hi_du a) (hi_du (-a)), ← integral_sub (hi_u a) (hi_u (-a)),
    ← integral_const_mul]
  have hi_lhs : Integrable (fun y => WallInverse.mean (fun t => 1 * (1 - t)) (deriv (deriv f)) a y +
      WallInverse.mean (fun t => 1 * (1 - t)) (deriv (deriv f)) (-a) y) (WallInverse.arc a) :=
    (hi_du a).add (hi_du (-a))
  have hi_rhs : Integrable (fun y => (1 - 8 * bohrEdgeZeta lam) / a *
      (WallInverse.chord f a y - WallInverse.chord f (-a) y)) (WallInverse.arc a) :=
    ((hi_u a).sub (hi_u (-a))).const_mul _
  rw [← integral_sub hi_lhs hi_rhs]
  refine integral_congr_ae (hae.mono fun y ⟨hya, hyna⟩ => ?_)
  change f a = 0 at hfa
  change f (-a) = 0 at hfna
  have h1 := chord_deriv_at_zero_jet hf2 hya.symm hfa hdfa
  have h2 := chord_deriv_at_zero_jet hf2 hyna.symm hfna hdfna
  have h3 : WallInverse.chord f a y = -f y / (a - y) := by
    have hne : a - y ≠ 0 := sub_ne_zero.mpr hya.symm
    have hmul := WallInverse.chord_mul hf1 a y
    rw [hfa] at hmul
    exact eq_div_of_mul_eq hne (by linarith)
  have h4 : WallInverse.chord f (-a) y = f y / (a + y) := by
    have hne : a + y ≠ 0 := by intro h0; exact hyna (by linarith)
    have hmul := WallInverse.chord_mul hf1 (-a) y
    rw [hfna] at hmul
    exact eq_div_of_mul_eq hne (by linarith)
  dsimp only
  rw [h1, h2, h3, h4]
  change f y / (a - y) ^ 2 + f y / (-a - y) ^ 2 -
      (1 - 8 * bohrEdgeZeta lam) / a * (-f y / (a - y) - f y / (a + y)) =
    f y * (1 / (a - y) ^ 2 + 1 / (a + y) ^ 2 +
      ((1 - 8 * bohrEdgeZeta lam) / a) * (1 / (a - y) + 1 / (a + y)))
  have hne1 : a - y ≠ 0 := sub_ne_zero.mpr hya.symm
  have hne2 : a + y ≠ 0 := by intro h0; exact hyna (by linarith)
  have hne3 : -a - y ≠ 0 := by intro h0; exact hyna (by linarith)
  field_simp [hne1, hne2, hne3, ha.ne']
  ring

private def weightedHandleKernelPoly (lam y : ℝ) : ℝ :=
  let a := bohrRawRadius lam
  (a - y) ^ (edgeWeightExponent - 2) * (a + y) ^ edgeWeightExponent +
    (a - y) ^ edgeWeightExponent * (a + y) ^ (edgeWeightExponent - 2) +
    ((1 - 8 * bohrEdgeZeta lam) / a) *
      ((a - y) ^ (edgeWeightExponent - 1) * (a + y) ^ edgeWeightExponent +
        (a - y) ^ edgeWeightExponent * (a + y) ^ (edgeWeightExponent - 1))

private theorem weightedEdge_handle_integrand_ae {lam : ℝ} (hl : 0 < lam) (h : ℝ → ℝ) :
    ∀ᵐ y ∂WallInverse.arc (bohrRawRadius lam),
      weightedEdge (bohrRawRadius lam) h y * fixedEllHandleKernel lam y =
        h y * weightedHandleKernelPoly lam y := by
  let a := bohrRawRadius lam
  have ha : 0 < a := a_pos hl
  filter_upwards [arc_ae_ne_endpoints ha] with y ⟨hya, hyna⟩
  have hne1 : a - y ≠ 0 := sub_ne_zero.mpr hya.symm
  have hne2 : a + y ≠ 0 := by intro h0; exact hyna (by linarith)
  have hfac : (a ^ 2 - y ^ 2) ^ edgeWeightExponent =
      (a - y) ^ edgeWeightExponent * (a + y) ^ edgeWeightExponent := by
    rw [← mul_pow]; congr 1; ring
  have he1 : (a - y) ^ edgeWeightExponent = (a - y) ^ (edgeWeightExponent - 2) * (a - y) ^ 2 := by
    rw [← pow_add]; congr 1
  have he2 : (a + y) ^ edgeWeightExponent = (a + y) ^ (edgeWeightExponent - 2) * (a + y) ^ 2 := by
    rw [← pow_add]; congr 1
  have he3 : (a - y) ^ (edgeWeightExponent - 1) = (a - y) ^ (edgeWeightExponent - 2) * (a - y) := by
    rw [← pow_succ]; congr 1
  have he4 : (a + y) ^ (edgeWeightExponent - 1) = (a + y) ^ (edgeWeightExponent - 2) * (a + y) := by
    rw [← pow_succ]; congr 1
  change (a ^ 2 - y ^ 2) ^ edgeWeightExponent * h y *
      (1 / (a - y) ^ 2 + 1 / (a + y) ^ 2 + ((1 - 8 * bohrEdgeZeta lam) / a) * (1 / (a - y) + 1 / (a + y))) =
    h y * ((a - y) ^ (edgeWeightExponent - 2) * (a + y) ^ edgeWeightExponent +
      (a - y) ^ edgeWeightExponent * (a + y) ^ (edgeWeightExponent - 2) +
      ((1 - 8 * bohrEdgeZeta lam) / a) *
        ((a - y) ^ (edgeWeightExponent - 1) * (a + y) ^ edgeWeightExponent +
          (a - y) ^ edgeWeightExponent * (a + y) ^ (edgeWeightExponent - 1)))
  rw [hfac]
  field_simp [hne1, hne2, ha.ne']
  rw [he1, he2, he3, he4]
  ring

private theorem abs_le_c24Norm_of_continuous {b y : ℝ} {h : ℝ → ℝ} (hh : Continuous h)
    (hy : y ∈ Icc (-b) b) : |h y| ≤ c24Norm b h := by
  have hbdd : BddAbove ((fun x => |iteratedDeriv 0 h x|) '' Icc (-b) b) := by
    have hc : Continuous (fun x => |iteratedDeriv 0 h x|) := by
      simpa only [iteratedDeriv_zero] using hh.abs
    exact (isCompact_Icc.image hc).bddAbove
  calc |h y| = |iteratedDeriv 0 h y| := by rw [iteratedDeriv_zero]
    _ ≤ sSup ((fun x => |iteratedDeriv 0 h x|) '' Icc (-b) b) := le_csSup hbdd ⟨y, hy, rfl⟩
    _ ≤ c24Norm b h := by
        unfold c24Norm
        refine Finset.single_le_sum (f := fun k => sSup ((fun x => |iteratedDeriv k h x|) '' Icc (-b) b))
          (fun k _ => Real.sSup_nonneg ?_) (Finset.mem_range.mpr (by norm_num))
        rintro z ⟨x, _, rfl⟩; exact abs_nonneg _

private theorem weightedEdge_handle_lip {lam : ℝ} (hl : 0 < lam) :
    ∃ K : ℝ, 0 < K ∧ ∀ (h₁ h₂ : ℝ → ℝ), Continuous h₁ → Continuous h₂ →
      |fixedEllHandleIntegral lam (weightedEdge (bohrRawRadius lam) h₁) -
        fixedEllHandleIntegral lam (weightedEdge (bohrRawRadius lam) h₂)| ≤
        K * c24Norm (WallInverse.wall lam) (fun t => h₁ t - h₂ t) := by
  let a := bohrRawRadius lam
  let b := WallInverse.wall lam
  have ha : 0 < a := a_pos hl
  have hab : a < b := WallInverse.band_inside hl
  have hH_pos : 0 < bohrRawQProfile lam a := bohr_raw_q_profile_positive hl (by rw [abs_of_pos ha])
  have hker_cont : Continuous (weightedHandleKernelPoly lam) := by
    unfold weightedHandleKernelPoly; fun_prop
  obtain ⟨Bker, hBker⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn hker_cont.continuousOn
  let K : ℝ := (max Bker 0 + 1) / (16 * bohrRawQProfile lam a)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK_pos, fun h₁ h₂ hh₁ hh₂ => ?_⟩
  let M : ℝ := c24Norm b (fun t => h₁ t - h₂ t)
  have hi1 : Integrable (fun y => h₁ y * weightedHandleKernelPoly lam y) (WallInverse.arc a) :=
    (WallInverse.on_arc a).int (hh₁.mul hker_cont)
  have hi2 : Integrable (fun y => h₂ y * weightedHandleKernelPoly lam y) (WallInverse.arc a) :=
    (WallInverse.on_arc a).int (hh₂.mul hker_cont)
  have heq : fixedEllHandleIntegral lam (weightedEdge a h₁) -
      fixedEllHandleIntegral lam (weightedEdge a h₂) =
      (1 / (16 * bohrRawQProfile lam a)) *
        ∫ y, (h₁ y - h₂ y) * weightedHandleKernelPoly lam y ∂WallInverse.arc a := by
    unfold fixedEllHandleIntegral
    rw [integral_congr_ae (weightedEdge_handle_integrand_ae hl h₁),
      integral_congr_ae (weightedEdge_handle_integrand_ae hl h₂),
      ← mul_sub, ← integral_sub hi1 hi2]
    congr 1; refine integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [heq, abs_mul, abs_of_pos (show 0 < 1 / (16 * bohrRawQProfile lam a) by positivity)]
  have hbd : ∀ᵐ y ∂WallInverse.arc a,
      ‖(h₁ y - h₂ y) * weightedHandleKernelPoly lam y‖ ≤ (max Bker 0 + 1) * M := by
    filter_upwards [WallInverse.arc_ae a] with y hy
    rw [abs_of_pos ha] at hy
    have hyIcc : y ∈ Icc (-a) a := abs_le.mp hy
    have hyb : y ∈ Icc (-b) b := abs_le.mp (hy.trans hab.le)
    have hdiff_le : |h₁ y - h₂ y| ≤ M := abs_le_c24Norm_of_continuous (hh₁.sub hh₂) hyb
    have hk_le : ‖weightedHandleKernelPoly lam y‖ ≤ max Bker 0 + 1 :=
      (hBker y hyIcc).trans (by linarith [le_max_left Bker 0])
    rw [norm_mul, Real.norm_eq_abs]
    exact (mul_le_mul hdiff_le hk_le (norm_nonneg _) (c24Norm_nonneg b _)).trans_eq (mul_comm _ _)
  have hint_le : |∫ y, (h₁ y - h₂ y) * weightedHandleKernelPoly lam y ∂WallInverse.arc a| ≤
      (max Bker 0 + 1) * M := by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hbd
  calc 1 / (16 * bohrRawQProfile lam a) *
        |∫ y, (h₁ y - h₂ y) * weightedHandleKernelPoly lam y ∂WallInverse.arc a|
      ≤ 1 / (16 * bohrRawQProfile lam a) * ((max Bker 0 + 1) * M) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = K * M := by dsimp only [K]; ring

private theorem poly_contDiff24 (p : Polynomial ℝ) : ContDiff ℝ 24 (fun t => p.eval t) := by
  have heq : (fun t => p.eval t) = fun t => ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * t ^ k :=
    funext fun t => p.eval_eq_sum_range t
  rw [heq]; exact ContDiff.sum fun k _ => contDiff_const.mul (contDiff_id.pow k)

/-- **Fixed-`ℓ` Handle Identity on All Weighted `C^{24}` Tests (`h ↦ (a^2 - x^2)^10000 h`).** -/
theorem rh_meanCoeff_one_eq_integral_weighted_c24 (bey : BeyTheorem24) {lam : ℝ} {hl : 0 < lam}
    (bg : BGProp11Input lam hl) (rh : WeightedRHFixedEllExpansion lam hl)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 24 h) :
    let a := bohrRawRadius lam
    rh.meanCoeff 1 (weightedEdge a h) = fixedEllHandleIntegral lam (weightedEdge a h) := by
  intro a
  have hb : 0 < WallInverse.wall lam := WallInverse.wall_pos hl
  obtain ⟨K, hK_pos, hlip⟩ := weightedEdge_handle_lip hl
  by_contra hne
  have hε : 0 < |rh.meanCoeff 1 (weightedEdge a h) - fixedEllHandleIntegral lam (weightedEdge a h)| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ₁, hδ₁, hcont⟩ := rh.hMean_cont 1 h hh (|rh.meanCoeff 1 (weightedEdge a h) -
    fixedEllHandleIntegral lam (weightedEdge a h)| / 2) (half_pos hε)
  let δ : ℝ := min δ₁ (|rh.meanCoeff 1 (weightedEdge a h) -
    fixedEllHandleIntegral lam (weightedEdge a h)| / (2 * K))
  have hδ_pos : 0 < δ := lt_min hδ₁ (div_pos hε (by positivity))
  obtain ⟨p, hp⟩ := exists_poly_c24_near hb hh hδ_pos
  have h1 := hcont (fun t => p.eval t) (poly_contDiff24 p) (hp.trans_le (min_le_left _ _))
  have h2 : |fixedEllHandleIntegral lam (weightedEdge a (fun t => p.eval t)) -
      fixedEllHandleIntegral lam (weightedEdge a h)| <
      |rh.meanCoeff 1 (weightedEdge a h) - fixedEllHandleIntegral lam (weightedEdge a h)| / 2 := by
    calc |fixedEllHandleIntegral lam (weightedEdge a (fun t => p.eval t)) -
            fixedEllHandleIntegral lam (weightedEdge a h)|
        ≤ K * c24Norm (WallInverse.wall lam) (fun t => p.eval t - h t) :=
          hlip (fun t => p.eval t) h p.continuous hh.continuous
      _ < K * (|rh.meanCoeff 1 (weightedEdge a h) - fixedEllHandleIntegral lam (weightedEdge a h)| / (2 * K)) :=
          mul_lt_mul_of_pos_left (hp.trans_le (min_le_right _ _)) hK_pos
      _ = |rh.meanCoeff 1 (weightedEdge a h) - fixedEllHandleIntegral lam (weightedEdge a h)| / 2 := by
          field_simp [hK_pos.ne']
  have hpoly : rh.meanCoeff 1 (weightedEdge a (fun t => p.eval t)) =
      fixedEllHandleIntegral lam (weightedEdge a (fun t => p.eval t)) := by
    rw [show weightedEdge a (fun t => p.eval t) = weightedEdgePoly a p from rfl,
      rh_meanCoeff_one_eq_endpointContraction bey bg rh p]
    exact endpointContraction_arcs_div_profile_eq_integral hl (poly_contDiff24 p)
  have htri : |rh.meanCoeff 1 (weightedEdge a h) - fixedEllHandleIntegral lam (weightedEdge a h)| ≤
      |rh.meanCoeff 1 (weightedEdge a (fun t => p.eval t)) - rh.meanCoeff 1 (weightedEdge a h)| +
      |fixedEllHandleIntegral lam (weightedEdge a (fun t => p.eval t)) -
        fixedEllHandleIntegral lam (weightedEdge a h)| := by
    rw [← abs_neg (rh.meanCoeff 1 (weightedEdge a (fun t => p.eval t)) - _)]
    calc |rh.meanCoeff 1 (weightedEdge a h) - fixedEllHandleIntegral lam (weightedEdge a h)|
        = |-(rh.meanCoeff 1 (weightedEdge a (fun t => p.eval t)) - rh.meanCoeff 1 (weightedEdge a h)) +
            (fixedEllHandleIntegral lam (weightedEdge a (fun t => p.eval t)) -
              fixedEllHandleIntegral lam (weightedEdge a h))| := by rw [hpoly]; ring_nf
      _ ≤ _ := abs_add_le _ _
  linarith

/-- **Fixed-`ℓ` Handle Identity on All Compactly Supported `C^{24}` Tests Strictly Inside `(-a, a)`.** -/
theorem rh_meanCoeff_one_eq_integral_compact_c24 (bey : BeyTheorem24) {lam : ℝ} {hl : 0 < lam}
    (bg : BGProp11Input lam hl) (rh : WeightedRHFixedEllExpansion lam hl)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 24 F) {a₀ : ℝ} (ha₀ : a₀ < bohrRawRadius lam)
    (hsupp : ∀ x : ℝ, a₀ ≤ |x| → F x = 0) :
    rh.meanCoeff 1 F = fixedEllHandleIntegral lam F := by
  let a := bohrRawRadius lam
  have hdiv : ContDiff ℝ 24 (divWeightedEdge a F) := divWeightedEdge_contDiff ha₀ hF hsupp
  have hres := rh_meanCoeff_one_eq_integral_weighted_c24 bey bg rh hdiv
  dsimp only at hres
  rwa [weightedEdge_divWeightedEdge ha₀ hsupp] at hres

end FixedEllHandleKernel

/-! ### Section 3: Physical Handle Scaling Limit (`lam ↓ 0`) -/

section PhysicalHandleLimit

/-- Physical handle prefactor `b_ℓ = 2 ℓ (q; q)_∞^3 (1 - q)^2`. -/
def physicalHandleScale (lam : ℝ) : ℝ :=
  2 * lam * (canonicalHeatPochhammer lam) ^ 3 * (1 - canonicalHeatQ lam) ^ 2

/-- Limiting physical handle density `(3 - 4 π^2 E) / (96 √2 π E^{5/2})` on `E > 0`. -/
def physicalHandleDensity (E : ℝ) : ℝ :=
  (3 - 4 * Real.pi ^ 2 * E) / (96 * √2 * Real.pi * E ^ ((5 : ℝ) / 2))

/-- Limiting physical handle functional `∫_{E > 0} w(E) * physicalHandleDensity E dE`. -/
def physicalHandleCoeff (w : ℝ → ℝ) : ℝ :=
  ∫ E in Ioi (0 : ℝ), w E * physicalHandleDensity E

private theorem two_mul_le_exp_sub_exp_neg {t : ℝ} (ht : 0 ≤ t) :
    2 * t ≤ Real.exp t - Real.exp (-t) := by
  let h : ℝ → ℝ := fun u => Real.exp u - Real.exp (-u) - 2 * u
  have hd : ∀ u, HasDerivAt h (Real.exp u + Real.exp (-u) - 2) u := fun u => by
    have h1 := (Real.hasDerivAt_exp u).sub ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))
    have h2 := (hasDerivAt_id u).const_mul (2 : ℝ)
    convert h1.sub h2 using 1; ring
  have hmono : Monotone h := monotone_of_deriv_nonneg (fun u => (hd u).differentiableAt) fun u => by
    rw [(hd u).deriv]
    have hsq : Real.exp u + Real.exp (-u) - 2 = (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 := by
      have h1 : Real.exp (u / 2) ^ 2 = Real.exp u := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h2 : Real.exp (-(u / 2)) ^ 2 = Real.exp (-u) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h3 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by rw [← Real.exp_add]; simp
      linarith [sq_sub_sq (Real.exp (u / 2)) (Real.exp (-(u / 2))),
        show (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 =
          Real.exp (u / 2) ^ 2 - 2 * (Real.exp (u / 2) * Real.exp (-(u / 2))) + Real.exp (-(u / 2)) ^ 2 by ring]
    rw [hsq]; exact sq_nonneg _
  have h0 : h 0 ≤ h t := hmono ht
  simp only [h, neg_zero, Real.exp_zero, mul_zero] at h0
  linarith

private theorem tendsto_one_sub_exp_neg_div :
    Tendsto (fun t : ℝ => (1 - Real.exp (-t)) / t) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
    have h1 := (Real.hasDerivAt_exp (-(0 : ℝ))).comp 0 (hasDerivAt_neg 0)
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1 using 1; simp
  have hlim := hd.tendsto_slope_zero_right
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
  simp [smul_eq_mul, div_eq_inv_mul]

/-- **Exact Edge Zeta Limit:** `lam^2 * bohrEdgeZeta lam → π^2 / 6` as `lam ↓ 0`. -/
theorem tendsto_sq_mul_bohrEdgeZeta :
    Tendsto (fun lam : ℝ => lam ^ 2 * bohrEdgeZeta lam) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
  have hbound_sum : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have h0 := hasSum_zeta_two.summable
    exact (summable_nat_add_iff 1).mpr h0
  have hsum_val : (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) = Real.pi ^ 2 / 6 := by
    have h0 := hasSum_zeta_two.tsum_eq
    rw [hasSum_zeta_two.summable.tsum_eq_zero_add] at h0
    simpa using h0
  have hterm_lim : ∀ n : ℕ,
      Tendsto (fun lam : ℝ => lam ^ 2 * ((canonicalHeatQ lam) ^ (n + 1) / (1 - (canonicalHeatQ lam) ^ (n + 1)) ^ 2))
        (𝓝[>] 0) (𝓝 (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) := fun n => by
    let c : ℝ := ((n + 1 : ℕ) : ℝ)
    have hc : 0 < c := by positivity
    have hmul : Tendsto (fun lam : ℝ => c * lam) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun lam : ℝ => c * lam) (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa [mul_zero] using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul c
        exact h0.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun lam hl => mul_pos hc hl
    have hq : Tendsto (fun lam : ℝ => Real.exp (-(c * lam))) (𝓝[>] 0) (𝓝 1) := by
      have hneg : Tendsto (fun lam : ℝ => -(c * lam)) (𝓝[>] 0) (𝓝 0) := by
        simpa [neg_zero] using (hmul.mono_right nhdsWithin_le_nhds).neg
      simpa using (Real.continuous_exp.tendsto 0).comp hneg
    have hrat : Tendsto (fun lam : ℝ => (1 - Real.exp (-(c * lam))) / (c * lam)) (𝓝[>] 0) (𝓝 1) :=
      tendsto_one_sub_exp_neg_div.comp hmul
    have hlim : Tendsto (fun lam : ℝ => (1 / c ^ 2) * (Real.exp (-(c * lam)) / ((1 - Real.exp (-(c * lam))) / (c * lam)) ^ 2))
        (𝓝[>] 0) (𝓝 ((1 / c ^ 2) * (1 / 1 ^ 2))) :=
      (hq.div (hrat.pow 2) (by norm_num)).const_mul (1 / c ^ 2)
    rw [one_pow, div_one, mul_one] at hlim
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun lam hl => ?_)
    have hl' : 0 < lam := hl
    have hcl : 0 < c * lam := mul_pos hc hl'
    have hpow : (canonicalHeatQ lam) ^ (n + 1) = Real.exp (-(c * lam)) := by
      unfold canonicalHeatQ; rw [← Real.exp_nat_mul]; congr 1; dsimp only [c]; ring
    have hden : 1 - Real.exp (-(c * lam)) ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
    dsimp only; rw [hpow]; field_simp [hc.ne', hl'.ne', hden]
  have hdom : ∀ᶠ lam : ℝ in 𝓝[>] 0, ∀ n : ℕ,
      ‖lam ^ 2 * ((canonicalHeatQ lam) ^ (n + 1) / (1 - (canonicalHeatQ lam) ^ (n + 1)) ^ 2)‖ ≤
        1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    refine eventually_nhdsWithin_of_forall fun lam hl n => ?_
    let c : ℝ := ((n + 1 : ℕ) : ℝ)
    have hc : 0 < c := by positivity
    let x : ℝ := c * lam
    have hx : 0 < x := mul_pos hc hl
    have hpow : (canonicalHeatQ lam) ^ (n + 1) = Real.exp (-x) := by
      unfold canonicalHeatQ; rw [← Real.exp_nat_mul]; congr 1; dsimp only [x, c]; ring
    have h1e : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hsinh : x ≤ Real.exp (x / 2) - Real.exp (-(x / 2)) := by
      have := two_mul_le_exp_sub_exp_neg (show 0 ≤ x / 2 by positivity)
      linarith
    have hsq : x ^ 2 ≤ Real.exp x * (1 - Real.exp (-x)) ^ 2 := by
      have hid : (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 = Real.exp x * (1 - Real.exp (-x)) ^ 2 := by
        have h1 : Real.exp (x / 2) ^ 2 = Real.exp x := by rw [← Real.exp_nat_mul]; congr 1; ring
        have h2 : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by rw [← Real.exp_nat_mul]; congr 1; ring
        have h3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by rw [← Real.exp_add]; simp
        have h4 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
        have h5 : Real.exp x * Real.exp (-x) ^ 2 = Real.exp (-x) := by
          calc Real.exp x * Real.exp (-x) ^ 2 = (Real.exp x * Real.exp (-x)) * Real.exp (-x) := by ring
            _ = Real.exp (-x) := by rw [h4, one_mul]
        calc (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2
            = Real.exp (x / 2) ^ 2 - 2 * (Real.exp (x / 2) * Real.exp (-(x / 2))) + Real.exp (-(x / 2)) ^ 2 := by ring
          _ = Real.exp x - 2 + Real.exp (-x) := by rw [h1, h2, h3]; ring
          _ = Real.exp x - 2 * (Real.exp x * Real.exp (-x)) + Real.exp x * Real.exp (-x) ^ 2 := by rw [h4, h5]; ring
          _ = Real.exp x * (1 - Real.exp (-x)) ^ 2 := by ring
      rw [← hid]; exact sq_le_sq.mpr (by rw [abs_of_pos hx, abs_of_pos (lt_of_lt_of_le hx hsinh)]; exact hsinh)
    have hnn : 0 ≤ lam ^ 2 * (Real.exp (-x) / (1 - Real.exp (-x)) ^ 2) := by positivity
    rw [hpow, Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [mul_div_assoc', div_le_div_iff₀ (pow_pos h1e 2) (pow_pos hc 2)]
    have hxe : lam ^ 2 * Real.exp (-x) * c ^ 2 = x ^ 2 * Real.exp (-x) := by dsimp only [x]; ring
    rw [hxe, one_mul]
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-x)).le
    have hcancel : Real.exp x * (1 - Real.exp (-x)) ^ 2 * Real.exp (-x) = (1 - Real.exp (-x)) ^ 2 := by
      have h4 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      calc Real.exp x * (1 - Real.exp (-x)) ^ 2 * Real.exp (-x)
          = (Real.exp x * Real.exp (-x)) * (1 - Real.exp (-x)) ^ 2 := by ring
        _ = (1 - Real.exp (-x)) ^ 2 := by rw [h4, one_mul]
    linarith
  have hmain := tendsto_tsum_of_dominated_convergence hbound_sum hterm_lim hdom
  rw [hsum_val] at hmain
  refine hmain.congr' (eventually_nhdsWithin_of_forall fun lam _ => ?_)
  unfold bohrEdgeZeta; rw [tsum_mul_left]

private theorem fixedEllHandleIntegral_physical_eq {lam E₁ E₂ : ℝ} (hl : 0 < lam)
    (hE₁ : 0 < E₁) (hE₁₂ : E₁ ≤ E₂) (hsmall : lam ^ 2 * E₂ < 1)
    {w : ℝ → ℝ} (hw : Continuous w) (hsupp : ∀ E : ℝ, E ∉ Icc E₁ E₂ → w E = 0) :
    let q := canonicalHeatQ lam
    physicalHandleScale lam * fixedEllHandleIntegral lam (fun x => w (physicalEnergy q x)) =
      ∫ E in E₁..E₂, w E *
        ((1 - q) ^ 2 / (32 * Real.pi * lam ^ 2 * √(E * (2 - lam ^ 2 * E)))) *
        (1 / E ^ 2 + lam ^ 4 / (2 - lam ^ 2 * E) ^ 2 +
          (1 - 8 * bohrEdgeZeta lam) * (lam ^ 2 / E + lam ^ 4 / (2 - lam ^ 2 * E))) := by
  intro q
  let a := bohrRawRadius lam
  let Q := canonicalHeatPochhammer lam
  have hq0 : 0 < q := q_pos
  have hq1 : q < 1 := q_lt_one hl
  have ha : 0 < a := a_pos hl
  have hQ : 0 < Q := (canonical_heat_pochhammer_range lam hl).1
  have hpe_eq : ∀ x : ℝ, physicalEnergy q x = (a - x) / (a * lam ^ 2) := fun x => by
    have hlog : -Real.log (canonicalHeatQ lam) = lam := by
      unfold canonicalHeatQ; rw [Real.log_exp, neg_neg]
    unfold physicalEnergy bohrRawWallScale q a bohrRawRadius
    rw [hlog]
  have hpe_cos : ∀ θ : ℝ, physicalEnergy q (a * cos θ) = (1 - cos θ) / lam ^ 2 := fun θ => by
    rw [hpe_eq]; field_simp [ha.ne', hl.ne']
  -- Define smooth compactly supported integrand `G : ℝ → ℝ` agreeing with `w(pe x) * kernel x` on `(-a, a)`
  let G : ℝ → ℝ := fun x =>
    if |x| < a then w (physicalEnergy q x) * fixedEllHandleKernel lam x else 0
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : |x| < a
    · have hopen : IsOpen {t : ℝ | |t| < a} := isOpen_lt continuous_abs continuous_const
      have hev : G =ᶠ[𝓝 x] fun t => w (physicalEnergy q t) * fixedEllHandleKernel lam t :=
        Filter.eventually_of_mem (hopen.mem_nhds hx) fun t ht => if_pos ht
      refine ContinuousAt.congr ?_ hev.symm
      have h1 : a - x ≠ 0 := by linarith [abs_lt.mp hx]
      have h2 : a + x ≠ 0 := by linarith [abs_lt.mp hx]
      have hw_at : ContinuousAt (fun t => w (physicalEnergy q t)) x := by
        simp_rw [hpe_eq]; exact hw.continuousAt.comp (by fun_prop)
      have hk_at : ContinuousAt (fixedEllHandleKernel lam) x := by
        unfold fixedEllHandleKernel
        exact (((continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2) (pow_ne_zero 2 h1)).add
          (continuousAt_const.div ((continuousAt_const.add continuousAt_id).pow 2) (pow_ne_zero 2 h2))).add
          (continuousAt_const.mul ((continuousAt_const.div (continuousAt_const.sub continuousAt_id) h1).add
            (continuousAt_const.div (continuousAt_const.add continuousAt_id) h2))))
      exact hw_at.mul hk_at
    · let a₀ : ℝ := a * (1 - lam ^ 2 * E₁ / 2)
      have ha₀ : a₀ < a := by
        have hpos : 0 < lam ^ 2 * E₁ / 2 := by positivity
        dsimp only [a₀]; nlinarith
      have hgt : a₀ < |x| := lt_of_lt_of_le ha₀ (not_lt.mp hx)
      have hopen : IsOpen {t : ℝ | a₀ < |t|} := isOpen_lt continuous_const continuous_abs
      have hev : G =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        refine Filter.eventually_of_mem (hopen.mem_nhds hgt) fun t ht => ?_
        have ht' : a₀ < |t| := ht
        dsimp only [G]
        split_ifs with hlt
        · have hnot : physicalEnergy q t ∉ Icc E₁ E₂ := by
            rw [hpe_eq]; intro ⟨hlo, hhi⟩
            rcases lt_or_ge t 0 with htneg | htpos
            · have hle : a₀ < -t := by rwa [abs_of_neg htneg] at ht'
              have hpe_gt : E₂ < (a - t) / (a * lam ^ 2) := by
                rw [lt_div_iff₀ (by positivity)]
                have : a * lam ^ 2 * E₂ < a := by nlinarith
                linarith
              linarith
            · have hle : a₀ < t := by rwa [abs_of_nonneg htpos] at ht'
              have hpe_lt : (a - t) / (a * lam ^ 2) < E₁ := by
                rw [div_lt_iff₀ (by positivity)]
                have hpos : 0 < a * lam ^ 2 * E₁ := by positivity
                dsimp only [a₀] at hle; nlinarith
              linarith
          rw [hsupp _ hnot, zero_mul]
        · rfl
      exact continuousAt_const.congr hev.symm
  have hae_G : ∀ᵐ x ∂WallInverse.arc a, w (physicalEnergy q x) * fixedEllHandleKernel lam x = G x := by
    filter_upwards [WallInverse.arc_ae a, arc_ae_ne_endpoints ha] with x hx ⟨hxa, hxna⟩
    rw [abs_of_pos ha] at hx
    have hlt : |x| < a := lt_of_le_of_ne hx fun heq => by
      rcases abs_eq ha.le |>.mp heq with rfl | rfl
      · exact hxa rfl
      · exact hxna rfl
    exact (if_pos hlt).symm
  -- Rewrite arcsine integral as `π⁻¹ * ∫ θ in 0..π, G (a * cos θ)`
  have harc : (∫ y, w (physicalEnergy q y) * fixedEllHandleKernel lam y ∂WallInverse.arc a) =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, G (a * cos θ) := by
    rw [integral_congr_ae hae_G, WallInverse.arc_eval a hG_cont]
  -- Change of variables `φ(E) = arccos(1 - lam^2 E)` on `[E₁, E₂]`
  let φ : ℝ → ℝ := fun E => Real.arccos (1 - lam ^ 2 * E)
  let φ' : ℝ → ℝ := fun E => lam / √(E * (2 - lam ^ 2 * E))
  have hφ_mem : ∀ E ∈ Icc E₁ E₂, 0 < 1 - lam ^ 2 * E ∧ 1 - lam ^ 2 * E < 1 := fun E hE =>
    ⟨by nlinarith [hE.2, sq_nonneg lam],
     by have : 0 < lam ^ 2 * E := mul_pos (sq_pos_of_pos hl) (lt_of_lt_of_le hE₁ hE.1); linarith⟩
  have hφ_bounds : 0 < φ E₁ ∧ φ E₁ ≤ φ E₂ ∧ φ E₂ < Real.pi := by
    have h1 := hφ_mem E₁ ⟨le_rfl, hE₁₂⟩
    have h2 := hφ_mem E₂ ⟨hE₁₂, le_rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · exact Real.arccos_pos.mpr h1.2
    · exact Real.arccos_le_arccos (by nlinarith)
    · exact Real.arccos_lt_pi.mpr (by linarith [h2.1] : (-1 : ℝ) < 1 - lam ^ 2 * E₂)
  have hG_cos_zero : ∀ θ ∈ Icc (0 : ℝ) Real.pi, θ ∉ Icc (φ E₁) (φ E₂) → G (a * cos θ) = 0 := by
    intro θ hθ hnot
    dsimp only [G]
    split_ifs with hlt
    · have hnotE : physicalEnergy q (a * cos θ) ∉ Icc E₁ E₂ := by
        rw [hpe_cos]; intro ⟨hlo, hhi⟩
        have hcos1 : cos (φ E₁) = 1 - lam ^ 2 * E₁ :=
          Real.cos_arccos (by linarith [(hφ_mem E₁ ⟨le_rfl, hE₁₂⟩).1]) (hφ_mem E₁ ⟨le_rfl, hE₁₂⟩).2.le
        have hcos2 : cos (φ E₂) = 1 - lam ^ 2 * E₂ :=
          Real.cos_arccos (by linarith [(hφ_mem E₂ ⟨hE₁₂, le_rfl⟩).1]) (hφ_mem E₂ ⟨hE₁₂, le_rfl⟩).2.le
        have hcle1 : cos θ ≤ cos (φ E₁) := by rw [hcos1]; nlinarith [(le_div_iff₀ (sq_pos_of_pos hl)).mp hlo]
        have hcle2 : cos (φ E₂) ≤ cos θ := by rw [hcos2]; nlinarith [(div_le_iff₀ (sq_pos_of_pos hl)).mp hhi]
        have hθ1 : φ E₁ ≤ θ := by
          by_contra hlt1
          have := Real.strictAntiOn_cos hθ ⟨hφ_bounds.1.le, hφ_bounds.2.1.trans hφ_bounds.2.2.le⟩ (not_le.mp hlt1)
          linarith
        have hθ2 : θ ≤ φ E₂ := by
          by_contra hlt2
          have := Real.strictAntiOn_cos ⟨hφ_bounds.1.le.trans hφ_bounds.2.1, hφ_bounds.2.2.le⟩ hθ (not_le.mp hlt2)
          linarith
        exact hnot ⟨hθ1, hθ2⟩
      rw [hsupp _ hnotE, zero_mul]
    · rfl
  have hint_restrict : (∫ θ in (0 : ℝ)..Real.pi, G (a * cos θ)) =
      ∫ θ in φ E₁..φ E₂, G (a * cos θ) := by
    have hcont_θ : Continuous (fun θ => G (a * cos θ)) := hG_cont.comp (continuous_const.mul continuous_cos)
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont_θ.intervalIntegrable (μ := volume) 0 (φ E₁))
      (hcont_θ.intervalIntegrable (μ := volume) (φ E₁) Real.pi)).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont_θ.intervalIntegrable (μ := volume) (φ E₁) (φ E₂))
      (hcont_θ.intervalIntegrable (μ := volume) (φ E₂) Real.pi)).symm
    have hleft0 : (∫ θ in (0 : ℝ)..φ E₁, G (a * cos θ)) = 0 := by
      rw [intervalIntegral.integral_of_le hφ_bounds.1.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ =>
        hG_cos_zero θ ⟨hθ.1.le, hθ.2.le.trans (hφ_bounds.2.1.trans hφ_bounds.2.2.le)⟩
          (fun hmem => absurd hθ.2 (not_lt.mpr hmem.1))
    have hright0 : (∫ θ in φ E₂..Real.pi, G (a * cos θ)) = 0 := by
      rw [intervalIntegral.integral_of_le hφ_bounds.2.2.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ =>
        hG_cos_zero θ ⟨hφ_bounds.1.le.trans (hφ_bounds.2.1.trans hθ.1.le), hθ.2.le⟩
          (fun hmem => absurd hθ.1 (not_lt.mpr hmem.2))
    rw [hsplit1, hleft0, zero_add, hsplit2, hright0, add_zero]
  have hφ_deriv : ∀ E ∈ Set.uIcc E₁ E₂, HasDerivAt φ (φ' E) E := fun E hE => by
    rw [Set.uIcc_of_le hE₁₂] at hE
    have hm := hφ_mem E hE
    have hEpos : 0 < E := lt_of_lt_of_le hE₁ hE.1
    have h2pos : 0 < 2 - lam ^ 2 * E := by linarith [hm.1]
    have hlin : HasDerivAt (fun t : ℝ => 1 - lam ^ 2 * t) (-(lam ^ 2)) E := by
      have := (hasDerivAt_id E).const_mul (lam ^ 2)
      convert (hasDerivAt_const E (1 : ℝ)).sub this using 1; ring
    have harc_d := (Real.hasDerivAt_arccos (by linarith [hm.1]) hm.2.ne).comp E hlin
    convert harc_d using 1
    have hsq : 1 - (1 - lam ^ 2 * E) ^ 2 = lam ^ 2 * (E * (2 - lam ^ 2 * E)) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hl.le]
    dsimp only [φ']
    have hrt : √(E * (2 - lam ^ 2 * E)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hEpos h2pos)).ne'
    field_simp [hl.ne', hrt]
  have hφ'_cont : ContinuousOn φ' (Set.uIcc E₁ E₂) := by
    rw [Set.uIcc_of_le hE₁₂]
    refine ContinuousOn.div continuousOn_const
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_id.mul (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))) ?_
    intro E hE
    exact (Real.sqrt_pos.mpr (mul_pos (lt_of_lt_of_le hE₁ hE.1) (by linarith [(hφ_mem E hE).1]))).ne'
  have hcov : (∫ θ in φ E₁..φ E₂, G (a * cos θ)) =
      ∫ E in E₁..E₂, G (a * cos (φ E)) * φ' E :=
    (intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont
      (hG_cont.comp (continuous_const.mul continuous_cos)).continuousOn).symm
  rw [fixedEllHandleIntegral, harc, hint_restrict, hcov]
  rw [← mul_assoc, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun E hE => ?_
  rw [Set.uIcc_of_le hE₁₂] at hE
  have hm := hφ_mem E hE
  have hEpos : 0 < E := lt_of_lt_of_le hE₁ hE.1
  have h2pos : 0 < 2 - lam ^ 2 * E := by linarith [hm.1]
  have hcosφ : cos (φ E) = 1 - lam ^ 2 * E := Real.cos_arccos (by linarith [hm.1]) hm.2.le
  have hlt_a : |a * (1 - lam ^ 2 * E)| < a := by
    rw [abs_of_pos (mul_pos ha hm.1)]; nlinarith [hm.2]
  have hG_eval : G (a * cos (φ E)) = w E * fixedEllHandleKernel lam (a * (1 - lam ^ 2 * E)) := by
    rw [hcosφ]; dsimp only [G]; rw [if_pos hlt_a]
    congr 1; congr 1; rw [hpe_eq]; field_simp [ha.ne', hl.ne']; ring
  rw [hG_eval]
  have hHa : bohrRawQProfile lam a = (1 - q) * Q ^ 3 := bohr_raw_q_profile_edge hl
  have hasq : a ^ 2 = 4 / (1 - q) := a_sq hl
  have hsub_ne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have hrt_ne : √(E * (2 - lam ^ 2 * E)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hEpos h2pos)).ne'
  have hpre : physicalHandleScale lam * (1 / (16 * bohrRawQProfile lam a)) * Real.pi⁻¹ *
      (1 / (a ^ 2 * lam ^ 4)) * lam = (1 - q) ^ 2 / (32 * Real.pi * lam ^ 2) := by
    unfold physicalHandleScale; rw [hHa]
    have h4 : a ^ 2 * (1 - q) = 4 := by rw [hasq]; field_simp [hsub_ne]
    dsimp only [q, Q] at h4 hsub_ne hQ ⊢
    field_simp [hsub_ne, hQ.ne', Real.pi_ne_zero, ha.ne', hl.ne']
    nlinarith [h4]
  have hker_eval : fixedEllHandleKernel lam (a * (1 - lam ^ 2 * E)) =
      (1 / (a ^ 2 * lam ^ 4)) *
        (1 / E ^ 2 + lam ^ 4 / (2 - lam ^ 2 * E) ^ 2 +
          (1 - 8 * bohrEdgeZeta lam) * (lam ^ 2 / E + lam ^ 4 / (2 - lam ^ 2 * E))) := by
    unfold fixedEllHandleKernel
    have h1 : a - a * (1 - lam ^ 2 * E) = a * lam ^ 2 * E := by ring
    have h2 : a + a * (1 - lam ^ 2 * E) = a * (2 - lam ^ 2 * E) := by ring
    change 1 / (a - a * (1 - lam ^ 2 * E)) ^ 2 + 1 / (a + a * (1 - lam ^ 2 * E)) ^ 2 +
      ((1 - 8 * bohrEdgeZeta lam) / a) *
        (1 / (a - a * (1 - lam ^ 2 * E)) + 1 / (a + a * (1 - lam ^ 2 * E))) = _
    rw [h1, h2]
    field_simp [ha.ne', hl.ne', hEpos.ne', h2pos.ne']
  rw [hker_eval]
  dsimp only [φ']
  calc physicalHandleScale lam * (1 / (16 * bohrRawQProfile lam a)) * Real.pi⁻¹ *
        (w E * ((1 / (a ^ 2 * lam ^ 4)) *
          (1 / E ^ 2 + lam ^ 4 / (2 - lam ^ 2 * E) ^ 2 +
            (1 - 8 * bohrEdgeZeta lam) * (lam ^ 2 / E + lam ^ 4 / (2 - lam ^ 2 * E)))) *
          (lam / √(E * (2 - lam ^ 2 * E))))
      = w E * ((physicalHandleScale lam * (1 / (16 * bohrRawQProfile lam a)) * Real.pi⁻¹ *
            (1 / (a ^ 2 * lam ^ 4)) * lam) / √(E * (2 - lam ^ 2 * E))) *
          (1 / E ^ 2 + lam ^ 4 / (2 - lam ^ 2 * E) ^ 2 +
            (1 - 8 * bohrEdgeZeta lam) * (lam ^ 2 / E + lam ^ 4 / (2 - lam ^ 2 * E))) := by ring
    _ = w E * ((1 - q) ^ 2 / (32 * Real.pi * lam ^ 2 * √(E * (2 - lam ^ 2 * E)))) *
          (1 / E ^ 2 + lam ^ 4 / (2 - lam ^ 2 * E) ^ 2 +
            (1 - 8 * bohrEdgeZeta lam) * (lam ^ 2 / E + lam ^ 4 / (2 - lam ^ 2 * E))) := by
        rw [hpre]; field_simp [Real.pi_ne_zero, hl.ne', hrt_ne]

private theorem physicalHandleCoeff_eq_interval {E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hE₁₂ : E₁ ≤ E₂)
    {w : ℝ → ℝ} (hsupp : ∀ E : ℝ, E ∉ Icc E₁ E₂ → w E = 0) :
    physicalHandleCoeff w = ∫ E in E₁..E₂, w E * physicalHandleDensity E := by
  unfold physicalHandleCoeff
  rw [intervalIntegral.integral_of_le hE₁₂, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
  congr 1; funext E
  have hsub : Icc E₁ E₂ ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le hE₁ ht.1
  by_cases h1 : E ∈ Icc E₁ E₂
  · simp [Set.indicator_of_mem h1, Set.indicator_of_mem (hsub h1)]
  · by_cases h2 : E ∈ Ioi (0 : ℝ)
    · simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, hsupp E h1]
    · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

/-- **Physical Handle Limit of `fixedEllHandleIntegral` (`lam ↓ 0`):**
For every continuous compactly supported test `w` supported in `[E₁, E₂] ⊂ (0, ∞)`,
`physicalHandleScale lam * fixedEllHandleIntegral lam (w ∘ physicalEnergy q) → physicalHandleCoeff w`. -/
theorem tendsto_physicalHandleScale_mul_fixedEllHandleIntegral {E₁ E₂ : ℝ} (hE₁ : 0 < E₁)
    (hE₁₂ : E₁ ≤ E₂) {w : ℝ → ℝ} (hw : Continuous w)
    (hsupp : ∀ E : ℝ, E ∉ Icc E₁ E₂ → w E = 0) :
    Tendsto (fun lam : ℝ =>
        physicalHandleScale lam *
          fixedEllHandleIntegral lam (fun x => w (physicalEnergy (canonicalHeatQ lam) x)))
      (𝓝[>] 0) (𝓝 (physicalHandleCoeff w)) := by
  have hE₂ : 0 < E₂ := lt_of_lt_of_le hE₁ hE₁₂
  let δ₀ : ℝ := 1 / √(2 * E₂)
  have hδ₀ : 0 < δ₀ := by positivity
  let F : ℝ → ℝ → ℝ := fun lam E =>
    w E * ((1 - canonicalHeatQ lam) ^ 2 / (32 * Real.pi * lam ^ 2 * √(E * (2 - lam ^ 2 * E)))) *
      (1 / E ^ 2 + lam ^ 4 / (2 - lam ^ 2 * E) ^ 2 +
        (1 - 8 * bohrEdgeZeta lam) * (lam ^ 2 / E + lam ^ 4 / (2 - lam ^ 2 * E)))
  have hev_small : ∀ᶠ lam : ℝ in 𝓝[>] 0, lam < δ₀ :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hδ₀)
  have hev_lam2 : ∀ᶠ lam : ℝ in 𝓝[>] 0, 0 < lam ∧ lam ^ 2 * E₂ < 1 / 2 := by
    filter_upwards [self_mem_nhdsWithin, hev_small] with lam hl hlt
    have hl' : 0 < lam := hl
    refine ⟨hl', ?_⟩
    have h1 : lam ^ 2 < δ₀ ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hl', abs_of_pos hδ₀]; exact hlt)
    have h2 : δ₀ ^ 2 = 1 / (2 * E₂) := by
      dsimp only [δ₀]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    rw [h2] at h1
    have := mul_lt_mul_of_pos_right h1 hE₂
    have hcancel : 1 / (2 * E₂) * E₂ = 1 / 2 := by field_simp [hE₂.ne']
    linarith
  have hev_eq : ∀ᶠ lam : ℝ in 𝓝[>] 0,
      physicalHandleScale lam *
        fixedEllHandleIntegral lam (fun x => w (physicalEnergy (canonicalHeatQ lam) x)) =
      ∫ E in E₁..E₂, F lam E := by
    filter_upwards [hev_lam2] with lam ⟨hl, hhalf⟩
    exact fixedEllHandleIntegral_physical_eq hl hE₁ hE₁₂ (by linarith) hw hsupp
  rw [tendsto_congr' hev_eq, physicalHandleCoeff_eq_interval hE₁ hE₁₂ hsupp]
  obtain ⟨Bw, hBw⟩ := (isCompact_Icc (a := E₁) (b := E₂)).exists_bound_of_continuousOn hw.continuousOn
  have hBw_nn : 0 ≤ max Bw 0 := le_max_right _ _
  have hZ_lim := tendsto_sq_mul_bohrEdgeZeta
  have hZ_bd : ∀ᶠ lam : ℝ in 𝓝[>] 0, |lam ^ 2 * bohrEdgeZeta lam| ≤ Real.pi ^ 2 / 6 + 1 := by
    filter_upwards [hZ_lim.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with lam hlam
    rw [Real.dist_eq] at hlam
    have := abs_sub_abs_le_abs_sub (lam ^ 2 * bohrEdgeZeta lam) (Real.pi ^ 2 / 6)
    rw [abs_of_pos (show 0 < Real.pi ^ 2 / 6 by positivity)] at this
    linarith
  have hratio_bd : ∀ᶠ lam : ℝ in 𝓝[>] 0, |(1 - canonicalHeatQ lam) / lam| ≤ 2 := by
    have hr : Tendsto (fun lam : ℝ => (1 - canonicalHeatQ lam) / lam) (𝓝[>] 0) (𝓝 1) :=
      tendsto_one_sub_exp_neg_div
    filter_upwards [hr.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with lam hlam
    rw [Real.dist_eq] at hlam
    have := abs_sub_abs_le_abs_sub ((1 - canonicalHeatQ lam) / lam) 1
    rw [abs_one] at this; linarith
  let Bdom : ℝ := (max Bw 0) * (4 / (32 * Real.pi * √E₁)) *
    (1 / E₁ ^ 2 + 1 + (1 + 8 * (Real.pi ^ 2 / 6 + 1)) * (1 / E₁ + 1))
  have hpt_lim : ∀ E ∈ Ioc E₁ E₂,
      Tendsto (fun lam : ℝ => F lam E) (𝓝[>] 0) (𝓝 (w E * physicalHandleDensity E)) := by
    intro E hE
    have hEpos : 0 < E := lt_trans hE₁ hE.1
    have hlam0 : Tendsto (fun lam : ℝ => lam) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hrat : Tendsto (fun lam : ℝ => ((1 - canonicalHeatQ lam) / lam) ^ 2) (𝓝[>] 0) (𝓝 1) := by
      simpa [one_pow] using tendsto_one_sub_exp_neg_div.pow 2
    have hsqrt : Tendsto (fun lam : ℝ => √(E * (2 - lam ^ 2 * E))) (𝓝[>] 0) (𝓝 (√(E * 2))) := by
      have h1 : Tendsto (fun lam : ℝ => E * (2 - lam ^ 2 * E)) (𝓝[>] 0) (𝓝 (E * (2 - 0 ^ 2 * E))) :=
        ((hlam0.pow 2).mul_const E).const_sub 2 |>.const_mul E
      simpa [zero_pow, zero_mul, sub_zero] using (Real.continuous_sqrt.tendsto _).comp h1
    have hpre_lim : Tendsto (fun lam : ℝ => (1 - canonicalHeatQ lam) ^ 2 / (32 * Real.pi * lam ^ 2 * √(E * (2 - lam ^ 2 * E))))
        (𝓝[>] 0) (𝓝 (1 / (32 * Real.pi * √(E * 2)))) := by
      have h1 : Tendsto (fun lam : ℝ => ((1 - canonicalHeatQ lam) / lam) ^ 2 / (32 * Real.pi * √(E * (2 - lam ^ 2 * E))))
          (𝓝[>] 0) (𝓝 (1 / (32 * Real.pi * √(E * 2)))) :=
        hrat.div (hsqrt.const_mul (32 * Real.pi)) (by positivity)
      refine h1.congr' (eventually_nhdsWithin_of_forall fun lam hl => ?_)
      have hl' : 0 < lam := hl
      rw [div_pow]; field_simp [hl'.ne', Real.pi_ne_zero]
    have hterm2 : Tendsto (fun lam : ℝ => lam ^ 4 / (2 - lam ^ 2 * E) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hden : Tendsto (fun lam : ℝ => (2 - lam ^ 2 * E) ^ 2) (𝓝[>] 0) (𝓝 4) := by
        have h := (((hlam0.pow 2).mul_const E).const_sub 2).pow 2
        have hval : (2 - (0 : ℝ) ^ 2 * E) ^ 2 = 4 := by norm_num
        rwa [hval] at h
      simpa [zero_pow, zero_div] using (hlam0.pow 4).div hden (by norm_num)
    have hterm3 : Tendsto (fun lam : ℝ => (1 - 8 * bohrEdgeZeta lam) * (lam ^ 2 / E))
        (𝓝[>] 0) (𝓝 (-(8 * (Real.pi ^ 2 / 6)) / E)) := by
      have h1 : Tendsto (fun lam : ℝ => (lam ^ 2 - 8 * (lam ^ 2 * bohrEdgeZeta lam)) / E)
          (𝓝[>] 0) (𝓝 (-(8 * (Real.pi ^ 2 / 6)) / E)) := by
        have h := ((hlam0.pow 2).sub (hZ_lim.const_mul 8)).div_const E
        simpa [show ((0 : ℝ) ^ 2 - 8 * (Real.pi ^ 2 / 6)) / E = -(8 * (Real.pi ^ 2 / 6)) / E by ring] using h
      refine h1.congr' (eventually_nhdsWithin_of_forall fun lam _ => by ring)
    have hterm4 : Tendsto (fun lam : ℝ => (1 - 8 * bohrEdgeZeta lam) * (lam ^ 4 / (2 - lam ^ 2 * E)))
        (𝓝[>] 0) (𝓝 0) := by
      have hden : Tendsto (fun lam : ℝ => 2 - lam ^ 2 * E) (𝓝[>] 0) (𝓝 2) := by
        simpa using ((hlam0.pow 2).mul_const E).const_sub 2
      have hnum : Tendsto (fun lam : ℝ => lam ^ 2 * (lam ^ 2 - 8 * (lam ^ 2 * bohrEdgeZeta lam)))
          (𝓝[>] 0) (𝓝 0) := by
        have h := (hlam0.pow 2).mul ((hlam0.pow 2).sub (hZ_lim.const_mul 8))
        simpa [show (0 : ℝ) ^ 2 * ((0 : ℝ) ^ 2 - 8 * (Real.pi ^ 2 / 6)) = 0 by ring] using h
      have hdiv : Tendsto (fun lam : ℝ => lam ^ 2 * (lam ^ 2 - 8 * (lam ^ 2 * bohrEdgeZeta lam)) / (2 - lam ^ 2 * E))
          (𝓝[>] 0) (𝓝 0) := by
        simpa [zero_div] using hnum.div hden (by norm_num)
      refine hdiv.congr' (eventually_nhdsWithin_of_forall fun lam _ => by ring)
    have hbrack : Tendsto (fun lam : ℝ =>
        1 / E ^ 2 + lam ^ 4 / (2 - lam ^ 2 * E) ^ 2 +
          (1 - 8 * bohrEdgeZeta lam) * (lam ^ 2 / E + lam ^ 4 / (2 - lam ^ 2 * E)))
        (𝓝[>] 0) (𝓝 (1 / E ^ 2 + 0 + (-(8 * (Real.pi ^ 2 / 6)) / E + 0))) := by
      have h := ((tendsto_const_nhds (x := 1 / E ^ 2)).add hterm2).add (hterm3.add hterm4)
      refine h.congr' (eventually_nhdsWithin_of_forall fun lam _ => by ring)
    have hprod := (hpre_lim.const_mul (w E)).mul hbrack
    have hval : w E * (1 / (32 * Real.pi * √(E * 2))) * (1 / E ^ 2 + 0 + (-(8 * (Real.pi ^ 2 / 6)) / E + 0)) =
        w E * physicalHandleDensity E := by
      unfold physicalHandleDensity
      have hrpow : E ^ ((5 : ℝ) / 2) = E ^ 2 * √E := by
        rw [show (5 : ℝ) / 2 = (2 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hEpos,
          Real.rpow_two, ← Real.sqrt_eq_rpow]
      rw [hrpow, Real.sqrt_mul hEpos.le]
      have hsq2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hsqE : √E ≠ 0 := (Real.sqrt_pos.mpr hEpos).ne'
      field_simp [Real.pi_ne_zero, hsq2, hsqE, hEpos.ne']
      ring
    rw [hval] at hprod
    exact hprod
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => Bdom) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hev_lam2] with lam ⟨hl, hhalf⟩
    have hcont_F : ContinuousOn (F lam) (uIcc E₁ E₂) := by
      rw [uIcc_of_le hE₁₂]
      refine ((hw.continuousOn.mul ?_).mul ?_)
      · refine ContinuousOn.div continuousOn_const
          (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
            (continuousOn_id.mul (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))))) ?_
        intro E hE
        have hEpos : 0 < E := lt_of_lt_of_le hE₁ hE.1
        have h2pos : 0 < 2 - lam ^ 2 * E := by nlinarith [hE.2]
        positivity
      · refine ((continuousOn_const.div (continuousOn_id.pow 2) (fun E hE => pow_ne_zero 2 (lt_of_lt_of_le hE₁ hE.1).ne')).add
          (continuousOn_const.div ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2)
            (fun E hE => pow_ne_zero 2 (show 2 - lam ^ 2 * E ≠ 0 by nlinarith [hE.2])))).add
          (continuousOn_const.mul ((continuousOn_const.div continuousOn_id (fun E hE => (lt_of_lt_of_le hE₁ hE.1).ne')).add
            (continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
              (fun E hE => show 2 - lam ^ 2 * E ≠ 0 by nlinarith [hE.2]))))
    exact (hcont_F.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [hev_lam2, hZ_bd, hratio_bd,
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with
      lam ⟨hl, hhalf⟩ hZ hrat hlam1
    refine ae_of_all _ fun E hE => ?_
    rw [uIoc_of_le hE₁₂] at hE
    have hEIcc : E ∈ Icc E₁ E₂ := ⟨hE.1.le, hE.2⟩
    have hEpos : 0 < E := lt_trans hE₁ hE.1
    have h2ge : (1 : ℝ) ≤ 2 - lam ^ 2 * E := by nlinarith [hE.2]
    have hsq_ge : √E₁ ≤ √(E * (2 - lam ^ 2 * E)) := Real.sqrt_le_sqrt (by nlinarith [hE.1])
    have hw_le : |w E| ≤ max Bw 0 := (hBw E hEIcc).trans (le_max_left _ _)
    have hpre_le : |(1 - canonicalHeatQ lam) ^ 2 / (32 * Real.pi * lam ^ 2 * √(E * (2 - lam ^ 2 * E)))| ≤
        4 / (32 * Real.pi * √E₁) := by
      have heq : (1 - canonicalHeatQ lam) ^ 2 / (32 * Real.pi * lam ^ 2 * √(E * (2 - lam ^ 2 * E))) =
          ((1 - canonicalHeatQ lam) / lam) ^ 2 / (32 * Real.pi * √(E * (2 - lam ^ 2 * E))) := by
        rw [div_pow]; field_simp [hl.ne', Real.pi_ne_zero]
      rw [heq, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity)]
      have hsq4 : ((1 - canonicalHeatQ lam) / lam) ^ 2 ≤ 4 := by nlinarith [abs_le.mp hrat]
      calc ((1 - canonicalHeatQ lam) / lam) ^ 2 / (32 * Real.pi * √(E * (2 - lam ^ 2 * E)))
          ≤ 4 / (32 * Real.pi * √(E * (2 - lam ^ 2 * E))) := div_le_div_of_nonneg_right hsq4 (by positivity)
        _ ≤ 4 / (32 * Real.pi * √E₁) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hsq_ge (by positivity))
    have hbr_le : |1 / E ^ 2 + lam ^ 4 / (2 - lam ^ 2 * E) ^ 2 +
        (1 - 8 * bohrEdgeZeta lam) * (lam ^ 2 / E + lam ^ 4 / (2 - lam ^ 2 * E))| ≤
        1 / E₁ ^ 2 + 1 + (1 + 8 * (Real.pi ^ 2 / 6 + 1)) * (1 / E₁ + 1) := by
      have hlam2_le1 : lam ^ 2 ≤ 1 := by nlinarith [hlam1]
      have hlam4_le1 : lam ^ 4 ≤ 1 := by nlinarith
      have h1 : |1 / E ^ 2| ≤ 1 / E₁ ^ 2 := by
        rw [abs_of_pos (by positivity)]; exact one_div_le_one_div_of_le (sq_pos_of_pos hE₁) (sq_le_sq' (by linarith) hE.1.le)
      have h2 : |lam ^ 4 / (2 - lam ^ 2 * E) ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; nlinarith
      have h3 : |(1 - 8 * bohrEdgeZeta lam) * (lam ^ 2 / E + lam ^ 4 / (2 - lam ^ 2 * E))| ≤
          (1 + 8 * (Real.pi ^ 2 / 6 + 1)) * (1 / E₁ + 1) := by
        have heq3 : (1 - 8 * bohrEdgeZeta lam) * (lam ^ 2 / E + lam ^ 4 / (2 - lam ^ 2 * E)) =
            (lam ^ 2 - 8 * (lam ^ 2 * bohrEdgeZeta lam)) * (1 / E + lam ^ 2 / (2 - lam ^ 2 * E)) := by ring
        rw [heq3, abs_mul]
        have ha : |lam ^ 2 - 8 * (lam ^ 2 * bohrEdgeZeta lam)| ≤ 1 + 8 * (Real.pi ^ 2 / 6 + 1) := by
          calc |lam ^ 2 - 8 * (lam ^ 2 * bohrEdgeZeta lam)|
              ≤ |lam ^ 2| + |8 * (lam ^ 2 * bohrEdgeZeta lam)| := abs_sub _ _
            _ = lam ^ 2 + 8 * |lam ^ 2 * bohrEdgeZeta lam| := by rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos (by norm_num)]
            _ ≤ 1 + 8 * (Real.pi ^ 2 / 6 + 1) := by linarith
        have hb : |1 / E + lam ^ 2 / (2 - lam ^ 2 * E)| ≤ 1 / E₁ + 1 := by
          rw [abs_of_pos (by positivity)]
          have hb1 : 1 / E ≤ 1 / E₁ := one_div_le_one_div_of_le hE₁ hE.1.le
          have hb2 : lam ^ 2 / (2 - lam ^ 2 * E) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          linarith
        exact mul_le_mul ha hb (abs_nonneg _) (by positivity)
      calc |1 / E ^ 2 + lam ^ 4 / (2 - lam ^ 2 * E) ^ 2 +
              (1 - 8 * bohrEdgeZeta lam) * (lam ^ 2 / E + lam ^ 4 / (2 - lam ^ 2 * E))|
          ≤ |1 / E ^ 2 + lam ^ 4 / (2 - lam ^ 2 * E) ^ 2| +
              |(1 - 8 * bohrEdgeZeta lam) * (lam ^ 2 / E + lam ^ 4 / (2 - lam ^ 2 * E))| := abs_add_le _ _
        _ ≤ |1 / E ^ 2| + |lam ^ 4 / (2 - lam ^ 2 * E) ^ 2| +
              |(1 - 8 * bohrEdgeZeta lam) * (lam ^ 2 / E + lam ^ 4 / (2 - lam ^ 2 * E))| := by
              linarith [abs_add_le (1 / E ^ 2) (lam ^ 4 / (2 - lam ^ 2 * E) ^ 2)]
        _ ≤ _ := by linarith
    dsimp only [F, Bdom]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hw_le hpre_le (abs_nonneg _) hBw_nn) hbr_le (abs_nonneg _) (by positivity)
  · refine ae_of_all _ fun E hE => ?_
    rw [uIoc_of_le hE₁₂] at hE
    exact hpt_lim E hE

/-- **Physical Handle Limit for Arbitrary Compact `C^{24}` Test Families on `(0, ∞)`:**
Connects the fixed-`ℓ` coefficient `rh_lam.meanCoeff 1 (w ∘ physicalEnergy q)` directly to
`physicalHandleCoeff w = ∫_{E > 0} w(E) * (3 - 4 π^2 E) / (96 √2 π E^{5/2}) dE`. -/
theorem tendsto_physicalHandleScale_mul_meanCoeff_one (bey : BeyTheorem24)
    (bg : ∀ {lam : ℝ} (hl : 0 < lam), BGProp11Input lam hl)
    (rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl)
    {E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hE₁₂ : E₁ ≤ E₂)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 24 w) (hsupp : ∀ E : ℝ, E ∉ Icc E₁ E₂ → w E = 0) :
    Tendsto (fun lam : ℝ =>
        if hl : 0 < lam then
          physicalHandleScale lam *
            (rh hl).meanCoeff 1 (fun x => w (physicalEnergy (canonicalHeatQ lam) x))
        else 0)
      (𝓝[>] 0) (𝓝 (physicalHandleCoeff w)) := by
  have hE₂ : 0 < E₂ := lt_of_lt_of_le hE₁ hE₁₂
  have hlim := tendsto_physicalHandleScale_mul_fixedEllHandleIntegral hE₁ hE₁₂ hw.continuous hsupp
  let δ₀ : ℝ := 1 / √(2 * E₂)
  have hδ₀ : 0 < δ₀ := by positivity
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hδ₀)] with lam hl hlt
  have hl' : 0 < lam := hl
  rw [dif_pos hl']
  congr 1
  have hlam2 : lam ^ 2 * E₂ < 1 / 2 := by
    have h1 : lam ^ 2 < δ₀ ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hl', abs_of_pos hδ₀]; exact hlt)
    have h2 : δ₀ ^ 2 = 1 / (2 * E₂) := by
      dsimp only [δ₀]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    rw [h2] at h1
    have := mul_lt_mul_of_pos_right h1 hE₂
    have hc : 1 / (2 * E₂) * E₂ = 1 / 2 := by field_simp [hE₂.ne']
    linarith
  let a := bohrRawRadius lam
  have ha : 0 < a := a_pos hl'
  let a₀ : ℝ := a * (1 - lam ^ 2 * E₁ / 2)
  have ha₀ : a₀ < a := by
    have hpos : 0 < lam ^ 2 * E₁ / 2 := by positivity
    dsimp only [a₀]; nlinarith
  have hpe_eq : ∀ x : ℝ, physicalEnergy (canonicalHeatQ lam) x = (a - x) / (a * lam ^ 2) := fun x => by
    have hlog : -Real.log (canonicalHeatQ lam) = lam := by
      unfold canonicalHeatQ; rw [Real.log_exp, neg_neg]
    unfold physicalEnergy bohrRawWallScale a bohrRawRadius
    rw [hlog]
  have hF_cd : ContDiff ℝ 24 (fun x => w (physicalEnergy (canonicalHeatQ lam) x)) := by
    simp_rw [hpe_eq]
    exact hw.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hF_supp : ∀ x : ℝ, a₀ ≤ |x| → w (physicalEnergy (canonicalHeatQ lam) x) = 0 := fun x hx => by
    apply hsupp
    rw [hpe_eq]; intro ⟨hlo, hhi⟩
    rcases lt_or_ge x 0 with hxneg | hxpos
    · have hpe_gt : E₂ < (a - x) / (a * lam ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]
        have : a * lam ^ 2 * E₂ < a / 2 := by nlinarith
        linarith
      linarith
    · have hle : a₀ ≤ x := by rwa [abs_of_nonneg hxpos] at hx
      have hpe_lt : (a - x) / (a * lam ^ 2) < E₁ := by
        rw [div_lt_iff₀ (by positivity)]
        have hpos : 0 < a * lam ^ 2 * E₁ := by positivity
        dsimp only [a₀] at hle; nlinarith
      linarith
  exact (rh_meanCoeff_one_eq_integral_compact_c24 bey (bg hl') (rh hl') hF_cd ha₀ hF_supp).symm

/-- **Physical Handle Limit Instantiated on the Canonical `N`-Packet Squared-Amplitude Family.** -/
theorem tendsto_physicalHandleScale_mul_meanCoeff_one_canonicalPacket (bey : BeyTheorem24)
    (bg : ∀ {lam : ℝ} (hl : 0 < lam), BGProp11Input lam hl)
    (rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl)
    {N : ℕ} (j : Fin N) :
    Tendsto (fun lam : ℝ =>
        if hl : 0 < lam then
          physicalHandleScale lam * (rh hl).meanCoeff 1 (nativePacketRawTest lam N j)
        else 0)
      (𝓝[>] 0) (𝓝 (physicalHandleCoeff (fun E => (amplitude j E) ^ 2))) := by
  have hw : ContDiff ℝ 24 (fun E => (amplitude j E) ^ 2) := by
    unfold amplitude bump scaled
    have hsc : ContDiff ℝ 24 (fun E : ℝ =>
        1 - (2 * ((N : ℝ) * (E - 1) - ((j.val : ℝ) + 1 / 2))) ^ 2) := by fun_prop
    exact (((expNegInvGlue.contDiff (n := 24)).comp hsc).div_const _).pow 2
  have hsupp : ∀ E : ℝ, E ∉ Icc (1 : ℝ) 2 → (amplitude j E) ^ 2 = 0 := fun E hE => by
    by_contra hne
    have hamp : amplitude j E ≠ 0 := by intro h0; exact hne (by simp [h0])
    have hbump : bump j E ≠ 0 := by intro h0; exact hamp (by simp [amplitude, h0])
    have hpos : 0 < 1 - (scaled j E) ^ 2 :=
      lt_of_not_ge (hbump ∘ expNegInvGlue.zero_of_nonpos)
    have hsc1 : -1 < scaled j E := by nlinarith [sq_nonneg (scaled j E + 1)]
    have hsc2 : scaled j E < 1 := by nlinarith [sq_nonneg (scaled j E - 1)]
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
    have hj : (j.val : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
    unfold scaled at hsc1 hsc2
    apply hE
    refine ⟨?_, ?_⟩
    · by_contra hlt; push_neg at hlt
      nlinarith [mul_neg_of_pos_of_neg hN (sub_neg.mpr hlt), Nat.cast_nonneg (α := ℝ) j.val]
    · by_contra hgt; push_neg at hgt
      nlinarith [mul_pos hN (sub_pos.mpr hgt)]
  exact tendsto_physicalHandleScale_mul_meanCoeff_one bey bg rh zero_lt_one (by norm_num) hw hsupp

end PhysicalHandleLimit

end SixBirdsBH.Replica.Gravitational.PacketWard

