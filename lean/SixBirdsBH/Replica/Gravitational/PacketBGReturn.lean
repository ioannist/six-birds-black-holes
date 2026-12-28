import SixBirdsBH.Replica.Gravitational.PacketBGCoefficients
import SixBirdsBH.Replica.Gravitational.PacketNativePath
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted `C^{24}` Polynomial Density and Parity-Cancellation Return to Compact Tests

Establishes the genuine `C^{24}([-b, b])` polynomial approximation theorem and transfers the
fixed-`ℓ` Borot–Guionnet parity cancellations (`rh.meanCoeff 0 = 0`, `rh.meanCoeff 2 = 0`,
`rh.covCoeff 1 = 0`) from weighted polynomials `W_p(x) = (a^2 - x^2)^10000 p(x)` to:
1. Arbitrary weighted `ContDiff ℝ 24` functions on the hard wall `[-b, b]`.
2. Arbitrary compactly supported `ContDiff ℝ 24` tests supported strictly inside `(-a, a)`
   (keeping all packet families parameterized and strictly separate).
3. The canonical `N`-packet squared-amplitude family (`CanonicalPacketFrame.amplitude j ∘ physicalEnergy`,
   including the eight-packet family `N = 8`) for every `0 < lam < 1`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.PacketBG

open MeasureTheory Set Filter Real Polynomial
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame
open SixBirdsBH.Replica.Gravitational.CanonicalPacketTilt
open SixBirdsBH.Replica.Gravitational.BohrSpectralQuantiles
open SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn
open SixBirdsBH.Replica.Gravitational.PacketNative
open scoped ENNReal Topology BigOperators

set_option maxHeartbeats 1500000

/-! ### Section 1: Genuine `C^m([-b, b])` Polynomial Density -/

section CmPolynomialDensity

/-- Explicit polynomial antiderivative `P(x) = c + ∑_{k=0}^{deg q} (q_k / (k+1)) x^{k+1}`
with `P(0) = c` and `P'(x) = q(x)`. -/
def polyAntideriv (q : Polynomial ℝ) (c : ℝ) : Polynomial ℝ :=
  Polynomial.C c +
    ∑ k ∈ Finset.range (q.natDegree + 1),
      Polynomial.C (q.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)

theorem polyAntideriv_eval_zero (q : Polynomial ℝ) (c : ℝ) :
    (polyAntideriv q c).eval 0 = c := by
  unfold polyAntideriv
  simp [eval_finset_sum]

theorem polyAntideriv_hasDerivAt (q : Polynomial ℝ) (c x : ℝ) :
    HasDerivAt (fun t => (polyAntideriv q c).eval t) (q.eval x) x := by
  have heval : (fun t => (polyAntideriv q c).eval t) =
      fun t => c + ∑ k ∈ Finset.range (q.natDegree + 1),
        (q.coeff k / ((k : ℝ) + 1)) * t ^ (k + 1) := by
    funext t
    unfold polyAntideriv
    simp [eval_finset_sum]
  rw [heval]
  have hsum : HasDerivAt
      (fun t => ∑ k ∈ Finset.range (q.natDegree + 1), (q.coeff k / ((k : ℝ) + 1)) * t ^ (k + 1))
      (∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * x ^ k) x := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hpow : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x :=
      hasDerivAt_pow (k + 1) x
    have hmul := hpow.const_mul (q.coeff k / ((k : ℝ) + 1))
    convert hmul using 1
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  have hadd := (hasDerivAt_const x c).add hsum
  rw [zero_add, ← Polynomial.eval_eq_sum_range] at hadd
  exact hadd

theorem polyAntideriv_deriv (q : Polynomial ℝ) (c : ℝ) :
    deriv (fun t => (polyAntideriv q c).eval t) = fun t => q.eval t :=
  funext fun x => (polyAntideriv_hasDerivAt q c x).deriv

/-- **Inductive `C^m([-b, b])` Polynomial Approximation.**
Approximates the `m`-th derivative uniformly on `[-b, b]` via Weierstrass and integrates
back `m` times with the original lower-order values at `0`. -/
theorem exists_poly_cm_near (m : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ {h : ℝ → ℝ}, ContDiff ℝ m h → ∀ {ε : ℝ}, 0 < ε →
      ∃ p : Polynomial ℝ, ∀ k ≤ m, ∀ x ∈ Icc (-b) b,
        |iteratedDeriv k (fun t => p.eval t - h t) x| < ε := by
  induction m with
  | zero =>
    intro h hh ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-b) b h
      hh.continuous.continuousOn ε hε
    refine ⟨p, fun k hk x hx => ?_⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simpa [iteratedDeriv_zero] using hp x hx
  | succ m ih =>
    intro h hh ε hε
    have hh1 : ContDiff ℝ 1 h := hh.of_le (by exact_mod_cast Nat.succ_pos m)
    have hdh : ContDiff ℝ m (deriv h) := (contDiff_succ_iff_deriv.mp hh).2.2
    let δ : ℝ := min ε (ε / (2 * b))
    have hδ : 0 < δ := lt_min hε (div_pos hε (by positivity))
    obtain ⟨q, hq⟩ := ih hdh hδ
    let p : Polynomial ℝ := polyAntideriv q (h 0)
    let g : ℝ → ℝ := fun t => p.eval t - h t
    have hg0 : g 0 = 0 := by
      dsimp only [g, p]
      rw [polyAntideriv_eval_zero, sub_self]
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (q.eval t - deriv h t) t := fun t =>
      (polyAntideriv_hasDerivAt q (h 0) t).sub (hh1.differentiable one_ne_zero t).hasDerivAt
    have hderiv_g : deriv g = fun t => q.eval t - deriv h t :=
      funext fun t => (hg_deriv t).deriv
    refine ⟨p, fun k hk x hx => ?_⟩
    cases k with
    | zero =>
      rw [iteratedDeriv_zero]
      change |g x| < ε
      have hcont : Continuous (fun t => q.eval t - deriv h t) :=
        q.continuous.sub hdh.continuous
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (0 : ℝ)) (b := x) (f := g) (f' := fun t => q.eval t - deriv h t)
        (fun t _ => hg_deriv t) (hcont.intervalIntegrable 0 x)
      rw [hg0, sub_zero] at hftc
      have hbd : ∀ t ∈ uIoc (0 : ℝ) x, ‖q.eval t - deriv h t‖ ≤ δ := fun t ht => by
        have ht_mem : t ∈ Icc (-b) b := by
          rcases Set.mem_uIoc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hlt := hq 0 (Nat.zero_le m) t ht_mem
        rw [iteratedDeriv_zero] at hlt
        exact hlt.le
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [hftc, Real.norm_eq_abs, sub_zero] at hint
      have hx_abs : |x| ≤ b := abs_le.mpr hx
      have hδ_le : δ ≤ ε / (2 * b) := min_le_right _ _
      calc |g x| ≤ δ * |x| := hint
        _ ≤ (ε / (2 * b)) * b := mul_le_mul hδ_le hx_abs (abs_nonneg _) (by positivity)
        _ = ε / 2 := by field_simp [hb.ne']
        _ < ε := half_lt_self hε
    | succ j =>
      have hj : j ≤ m := Nat.le_of_succ_le_succ hk
      change |iteratedDeriv (j + 1) g x| < ε
      rw [iteratedDeriv_succ', hderiv_g]
      exact (hq j hj x hx).trans_le (min_le_left _ _)

/-- **Genuine `C^{24}([-b, b])` Polynomial Density (`c24Norm`).** -/
theorem exists_poly_c24_near {b : ℝ} (hb : 0 < b) {h : ℝ → ℝ} (hh : ContDiff ℝ 24 h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, c24Norm b (fun t => p.eval t - h t) < ε := by
  have hε50 : 0 < ε / 50 := by positivity
  obtain ⟨p, hp⟩ := exists_poly_cm_near 24 hb hh hε50
  refine ⟨p, ?_⟩
  have hle := c24Norm_le_of_forall hb.le (C := ε / 50) (h := fun t => p.eval t - h t)
    (fun k hk x hx => (hp k (Nat.le_of_lt_succ hk) x hx).le)
  linarith

end CmPolynomialDensity

/-! ### Section 2: Smooth Division by `(a^2 - x^2)^10000` for Compact Tests Inside `(-a, a)` -/

section SmoothDivision

/-- Quotient `F(x) / (a^2 - x^2)^10000` on `(-a, a)`, extended by `0` outside. -/
def divWeightedEdge (a : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  if |x| < a then F x / (a ^ 2 - x ^ 2) ^ edgeWeightExponent else 0

theorem weightedEdge_divWeightedEdge {a a₀ : ℝ} (ha₀ : a₀ < a) {F : ℝ → ℝ}
    (hsupp : ∀ x : ℝ, a₀ ≤ |x| → F x = 0) :
    weightedEdge a (divWeightedEdge a F) = F := by
  funext x
  unfold weightedEdge divWeightedEdge
  by_cases hx : |x| < a
  · rw [if_pos hx]
    have hpos : 0 < a ^ 2 - x ^ 2 := by
      have hsq : x ^ 2 < a ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos (lt_of_le_of_lt (abs_nonneg x) hx)]; exact hx)
      linarith
    have hne : ((a ^ 2 - x ^ 2) ^ edgeWeightExponent) ≠ 0 := (pow_pos hpos _).ne'
    field_simp [hne]
  · rw [if_neg hx, mul_zero]
    have hge : a₀ ≤ |x| := by linarith [not_lt.mp hx]
    exact (hsupp x hge).symm

theorem divWeightedEdge_contDiff {a a₀ : ℝ} (ha₀ : a₀ < a) {F : ℝ → ℝ}
    (hF : ContDiff ℝ 24 F) (hsupp : ∀ x : ℝ, a₀ ≤ |x| → F x = 0) :
    ContDiff ℝ 24 (divWeightedEdge a F) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : |x| < a
  · have hopen : IsOpen {t : ℝ | |t| < a} := isOpen_lt continuous_abs continuous_const
    have hmem : {t : ℝ | |t| < a} ∈ 𝓝 x := hopen.mem_nhds hx
    have heq : divWeightedEdge a F =ᶠ[𝓝 x] fun t => F t / (a ^ 2 - t ^ 2) ^ edgeWeightExponent :=
      Filter.eventually_of_mem hmem fun t ht => if_pos ht
    refine ContDiffAt.congr_of_eventuallyEq ?_ heq
    have hpos : 0 < a ^ 2 - x ^ 2 := by
      have hsq : x ^ 2 < a ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos (lt_of_le_of_lt (abs_nonneg x) hx)]; exact hx)
      linarith
    have hden : ContDiffAt ℝ 24 (fun t : ℝ => (a ^ 2 - t ^ 2) ^ edgeWeightExponent) x := by
      fun_prop
    exact (hF.contDiffAt).div hden (pow_pos hpos _).ne'
  · have hgt : a₀ < |x| := lt_of_lt_of_le ha₀ (not_lt.mp hx)
    have hopen : IsOpen {t : ℝ | a₀ < |t|} := isOpen_lt continuous_const continuous_abs
    have hmem : {t : ℝ | a₀ < |t|} ∈ 𝓝 x := hopen.mem_nhds hgt
    have heq : divWeightedEdge a F =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      refine Filter.eventually_of_mem hmem fun t ht => ?_
      unfold divWeightedEdge
      split_ifs
      · rw [hsupp t ht.le, zero_div]
      · rfl
    exact contDiffAt_const.congr_of_eventuallyEq heq

end SmoothDivision

/-! ### Section 3: Parity-Cancellation Return to Weighted `C^{24}`, Compact Tests, and Packets -/

section ParityReturn

private theorem poly_contDiff (p : Polynomial ℝ) : ContDiff ℝ 24 (fun t => p.eval t) := by
  have heq : (fun t => p.eval t) = fun t => ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * t ^ k :=
    funext fun t => p.eval_eq_sum_range t
  rw [heq]
  exact ContDiff.sum fun k _ => contDiff_const.mul (contDiff_id.pow k)

/-- **Parity Cancellation on All Weighted `C^{24}` Tests (`h ↦ (a^2 - x^2)^10000 h`).** -/
theorem rh_parity_vanish_on_weighted_c24 {lam : ℝ} {hl : 0 < lam}
    (bg : BGProp11Input lam hl) (rh : WeightedRHFixedEllExpansion lam hl)
    {h h₁ h₂ : ℝ → ℝ} (hh : ContDiff ℝ 24 h) (hh₁ : ContDiff ℝ 24 h₁) (hh₂ : ContDiff ℝ 24 h₂) :
    let a := bohrRawRadius lam
    rh.meanCoeff 0 (weightedEdge a h) = 0 ∧
    rh.meanCoeff 2 (weightedEdge a h) = 0 ∧
    rh.covCoeff 1 (weightedEdge a h₁) (weightedEdge a h₂) = 0 := by
  intro a
  have hb : 0 < WallInverse.wall lam := WallInverse.wall_pos hl
  have hmean_zero : ∀ k : ℤ,
      (∀ p : Polynomial ℝ, rh.meanCoeff k (weightedEdgePoly a p) = 0) →
      rh.meanCoeff k (weightedEdge a h) = 0 := fun k hpoly => by
    by_contra hne
    have hε : 0 < |rh.meanCoeff k (weightedEdge a h)| := abs_pos.mpr hne
    obtain ⟨δ, hδ, hcont⟩ := rh.hMean_cont k h hh _ hε
    obtain ⟨p, hp⟩ := exists_poly_c24_near hb hh hδ
    have hlt := hcont (fun t => p.eval t) (poly_contDiff p) hp
    have hp0 : rh.meanCoeff k (weightedEdge a (fun t => p.eval t)) = 0 := hpoly p
    rw [hp0, zero_sub, abs_neg] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hmean_zero 0 (fun p => (rh_mean_coeffs_eq_bg_on_weightedPoly bg rh p).2.1),
    hmean_zero 2 (fun p => (rh_mean_coeffs_eq_bg_on_weightedPoly bg rh p).2.2.2), ?_⟩
  by_contra hne
  have hε : 0 < |rh.covCoeff 1 (weightedEdge a h₁) (weightedEdge a h₂)| := abs_pos.mpr hne
  obtain ⟨δ, hδ, hcont⟩ := rh.hCov_cont 1 h₁ h₂ hh₁ hh₂ _ hε
  obtain ⟨p₁, hp₁⟩ := exists_poly_c24_near hb hh₁ hδ
  obtain ⟨p₂, hp₂⟩ := exists_poly_c24_near hb hh₂ hδ
  have hlt := hcont (fun t => p₁.eval t) (fun t => p₂.eval t) (poly_contDiff p₁) (poly_contDiff p₂) hp₁ hp₂
  have hp0 : rh.covCoeff 1 (weightedEdge a (fun t => p₁.eval t))
      (weightedEdge a (fun t => p₂.eval t)) = 0 :=
    (rh_cov_coeffs_eq_bg_on_weightedPoly bg rh p₁ p₂).2
  rw [hp0, zero_sub, abs_neg] at hlt
  exact lt_irrefl _ hlt

/-- **Main Parity-Cancellation Return (Arbitrary Compact `C^{24}` Tests Supported Strictly Inside `(-a, a)`).**
Applies to any compactly supported smooth packet family — keeping the `1/(2N)` eight-packet
family and the `1/(4N)` operational family strictly separate. -/
theorem rh_parity_vanish_on_compact_c24 {lam : ℝ} {hl : 0 < lam}
    (bg : BGProp11Input lam hl) (rh : WeightedRHFixedEllExpansion lam hl)
    {F G : ℝ → ℝ} (hF : ContDiff ℝ 24 F) (hG : ContDiff ℝ 24 G)
    {a₁ a₂ : ℝ} (ha₁ : a₁ < bohrRawRadius lam) (ha₂ : a₂ < bohrRawRadius lam)
    (hsuppF : ∀ x : ℝ, a₁ ≤ |x| → F x = 0) (hsuppG : ∀ x : ℝ, a₂ ≤ |x| → G x = 0) :
    rh.meanCoeff 0 F = 0 ∧
    rh.meanCoeff 2 F = 0 ∧
    rh.covCoeff 1 F G = 0 := by
  let a := bohrRawRadius lam
  have hF_div : ContDiff ℝ 24 (divWeightedEdge a F) := divWeightedEdge_contDiff ha₁ hF hsuppF
  have hG_div : ContDiff ℝ 24 (divWeightedEdge a G) := divWeightedEdge_contDiff ha₂ hG hsuppG
  have hres := rh_parity_vanish_on_weighted_c24 bg rh hF_div hF_div hG_div
  dsimp only at hres
  rw [weightedEdge_divWeightedEdge ha₁ hsuppF, weightedEdge_divWeightedEdge ha₂ hsuppG] at hres
  exact hres

/-- Squared packet amplitude in raw native-wall coordinates `x ↦ (amplitude j (physicalEnergy q x))^2`. -/
def nativePacketRawTest (lam : ℝ) (N : ℕ) (j : Fin N) (x : ℝ) : ℝ :=
  (amplitude j (physicalEnergy (canonicalHeatQ lam) x)) ^ 2

theorem nativePacketRawTest_contDiff (lam : ℝ) {N : ℕ} (j : Fin N) :
    ContDiff ℝ 24 (nativePacketRawTest lam N j) := by
  unfold nativePacketRawTest amplitude bump scaled physicalEnergy
  have hpe : ContDiff ℝ 24 (fun x : ℝ =>
      (bohrRawWallScale (canonicalHeatQ lam) - x) /
        (bohrRawWallScale (canonicalHeatQ lam) * (-Real.log (canonicalHeatQ lam)) ^ 2)) := by
    fun_prop
  have hsc : ContDiff ℝ 24 (fun x : ℝ =>
      1 - (2 * ((N : ℝ) * ((bohrRawWallScale (canonicalHeatQ lam) - x) /
        (bohrRawWallScale (canonicalHeatQ lam) * (-Real.log (canonicalHeatQ lam)) ^ 2) - 1) -
        ((j.val : ℝ) + 1 / 2))) ^ 2) := by
    fun_prop
  have hglue : ContDiff ℝ 24 (fun x : ℝ =>
      expNegInvGlue (1 - (2 * ((N : ℝ) * ((bohrRawWallScale (canonicalHeatQ lam) - x) /
        (bohrRawWallScale (canonicalHeatQ lam) * (-Real.log (canonicalHeatQ lam)) ^ 2) - 1) -
        ((j.val : ℝ) + 1 / 2))) ^ 2)) :=
    (expNegInvGlue.contDiff (n := 24)).comp hsc
  exact (hglue.div_const _).pow 2

/-- For `0 < lam < 1`, the physical energy band `[1, 2]` maps strictly inside `(-a, a)`,
with explicit interior radius `a₀ = a * max (1 - lam^2) (2 * lam^2 - 1) < a`. -/
theorem nativePacketRawTest_support_strict {lam : ℝ} (hl : 0 < lam) (hl1 : lam < 1)
    {N : ℕ} (j : Fin N) :
    ∃ a₀ : ℝ, a₀ < bohrRawRadius lam ∧ ∀ x : ℝ, a₀ ≤ |x| → nativePacketRawTest lam N j x = 0 := by
  let q := canonicalHeatQ lam
  let a := bohrRawRadius lam
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have ha_eq : bohrRawWallScale q = a := by
    unfold a bohrRawRadius bohrRawWallScale q canonicalHeatQ
    rfl
  have ha_pos : 0 < a := by rw [← ha_eq]; exact physicalScale_pos hq1
  have hlog : -Real.log q = lam := by
    unfold q canonicalHeatQ; rw [Real.log_exp, neg_neg]
  let r : ℝ := max (1 - lam ^ 2) (2 * lam ^ 2 - 1)
  have hr_lt : r < 1 := by
    refine max_lt ?_ ?_
    · nlinarith
    · nlinarith
  refine ⟨a * r, by nlinarith, fun x hx => ?_⟩
  -- If `nativePacketRawTest lam N j x ≠ 0`, then `E := physicalEnergy q x ∈ (1, 2)`, contradicting `a * r ≤ |x|`.
  by_contra hne
  have hamp : amplitude j (physicalEnergy q x) ≠ 0 := by
    intro h0; exact hne (by dsimp [nativePacketRawTest]; change (amplitude j (physicalEnergy q x)) ^ 2 = 0; simp [h0])
  have hbump : bump j (physicalEnergy q x) ≠ 0 := by
    intro h0; exact hamp (by simp [amplitude, h0])
  have hpos_arg : 0 < 1 - (scaled j (physicalEnergy q x)) ^ 2 :=
    lt_of_not_ge (hbump ∘ expNegInvGlue.zero_of_nonpos)
  have hsc_lt : -1 < scaled j (physicalEnergy q x) ∧ scaled j (physicalEnergy q x) < 1 := by
    constructor <;> nlinarith [sq_nonneg (scaled j (physicalEnergy q x) + 1),
      sq_nonneg (scaled j (physicalEnergy q x) - 1)]
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hj_le : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.isLt
  have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
  let E := physicalEnergy q x
  have hE1 : 1 < E := by
    unfold scaled at hsc_lt
    by_contra! hle
    have hmul : (N : ℝ) * (E - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN.le (by linarith)
    linarith [hsc_lt.1]
  have hE2 : E < 2 := by
    unfold scaled at hsc_lt
    by_contra! hge
    have hmul : (N : ℝ) ≤ (N : ℝ) * (E - 1) := by nlinarith
    linarith [hsc_lt.2]
  have hx_eq : x = a * (1 - lam ^ 2 * E) := by
    have h1 := physicalCoord_physicalEnergy hq0 hq1 x
    unfold physicalCoord at h1
    rw [ha_eq, hlog] at h1
    exact h1.symm
  have h1_bound : |1 - lam ^ 2 * E| < r := by
    rw [abs_lt]
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hl
    constructor
    · have hlt : -(2 * lam ^ 2 - 1) < 1 - lam ^ 2 * E := by nlinarith
      linarith [le_max_right (1 - lam ^ 2) (2 * lam ^ 2 - 1)]
    · have hlt : 1 - lam ^ 2 * E < 1 - lam ^ 2 := by nlinarith
      linarith [le_max_left (1 - lam ^ 2) (2 * lam ^ 2 - 1)]
  have hx_lt : |x| < a * r := by
    rw [hx_eq, abs_mul, abs_of_pos ha_pos]
    exact mul_lt_mul_of_pos_left h1_bound ha_pos
  linarith

/-- **Canonical Packet Family Parity-Cancellation Return (in particular `N = 8`).**
For every `0 < lam < 1` and every pair `i, j : Fin N` in the canonical `1/(2N)` disk-normalized
packet family, the fixed-`ℓ` RH contour coefficients satisfy:
`rh.meanCoeff 0 = 0`, `rh.meanCoeff 2 = 0`, and `rh.covCoeff 1 = 0`. -/
theorem rh_parity_vanish_on_canonical_packet_family {lam : ℝ} (hl : 0 < lam) (hl1 : lam < 1)
    (bg : BGProp11Input lam hl) (rh : WeightedRHFixedEllExpansion lam hl)
    {N : ℕ} (i j : Fin N) :
    rh.meanCoeff 0 (nativePacketRawTest lam N i) = 0 ∧
    rh.meanCoeff 2 (nativePacketRawTest lam N i) = 0 ∧
    rh.covCoeff 1 (nativePacketRawTest lam N i) (nativePacketRawTest lam N j) = 0 := by
  obtain ⟨a₁, ha₁, hsupp₁⟩ := nativePacketRawTest_support_strict hl hl1 i
  obtain ⟨a₂, ha₂, hsupp₂⟩ := nativePacketRawTest_support_strict hl hl1 j
  exact rh_parity_vanish_on_compact_c24 bg rh
    (nativePacketRawTest_contDiff lam i) (nativePacketRawTest_contDiff lam j)
    ha₁ ha₂ hsupp₁ hsupp₂

end ParityReturn

end SixBirdsBH.Replica.Gravitational.PacketBG
