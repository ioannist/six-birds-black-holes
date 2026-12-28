import SixBirdsBH.Replica.Gravitational.ReplicaDiracReturn
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Convex-Strip Holomorphic Primitives and Literal Double-Cap Curvature

Constructs holomorphic primitives on the convex vertical strip `arcStrip a β = {α | -2a < Re α < β + 2a}`,
applies the complex fundamental theorem of calculus twice to the literal `ReplicaDirac.doubleCapIntegral`
preserving the holomorphic prefactor `z (β - z)`, and proves the exact curvature identity:

1. `arcStrip`, `timeStrip`, and geometric containment lemmas: verifies openness, convexity,
   `0 ∈ arcStrip`, `β ∈ arcStrip`, and that for `t ∈ timeStrip a β`, `z = β/2 + I t`, `β - z`,
   and the entire cap square `capAlpha z β u v` (`(u, v) ∈ [0, 1]²`) remain inside `arcStrip a β`.
2. `stripPrimitive`, `hasDerivAt_stripPrimitive`, and `stripSecondPrimitive`:
   constructs `P_h(w) = w ∫₀¹ h(u w) du` directly on `arcStrip a β`, proving `P_h'(w) = h(w)` by
   dominated differentiation under the integral sign and real-parameter FTC, and iterates once
   to obtain `Φ'' = h`.
3. `doubleCapIntegral_eq_secondPrimitive_eval`, `hasDerivAt_doubleCap_second`, and
   `real_second_deriv_doubleCap_eq`: proves the literal double-cap evaluation
   `doubleCapIntegral z β a₁ a₂ K₁ F₂ = Φ(β) - Φ(z) - Φ(β - z) + Φ(0)`, the complex second derivative
   `L''(t) = H(β/2 + I t) + H(β/2 - I t)` (with exact sign and `I² = -1` cancellation), and
   vanishing of `H(β/2 + I t) + H(β/2 - I t)` on any open real interval where `L(t) + c = 0`.
4. `analytic_vanish_on_timeStrip_of_real_interval`: applies the identity principle on the
   connected open strip `timeStrip a β` to extend vanishing from any nonempty open real interval
   `Ioo u v` to the entire strip `|Im t| < β/2 + 2a`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.ReplicaDirac

open Filter Topology MeasureTheory Set Metric

section StripGeometry

/-- Open convex vertical strip `U = {α ∈ ℂ | -2a < Re α < β + 2a}` on which both
`Re(2a + α) > 0` and `Re(2a + β - α) > 0`. -/
def arcStrip (a β : ℝ) : Set ℂ := {α : ℂ | -2 * a < α.re ∧ α.re < β + 2 * a}

/-- Open connected horizontal time strip `{t ∈ ℂ | |Im t| < β/2 + 2a}`. -/
def timeStrip (a β : ℝ) : Set ℂ := {t : ℂ | |t.im| < β / 2 + 2 * a}

/-- Complex time continuation `z(t) = β/2 + I * t`. -/
def complexTimeZ (β : ℝ) (t : ℂ) : ℂ := ((β / 2 : ℝ) : ℂ) + Complex.I * t

lemma complexTimeZ_ofReal (β t : ℝ) : complexTimeZ β (t : ℂ) = realTimeZ β t := rfl

lemma isOpen_arcStrip (a β : ℝ) : IsOpen (arcStrip a β) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)

lemma convex_arcStrip (a β : ℝ) : Convex ℝ (arcStrip a β) := by
  intro x hx y hy u v hu hv huv
  simp only [arcStrip, mem_setOf_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
  rcases eq_or_lt_of_le hu with hu0 | hu_pos
  · have hv1 : v = 1 := by linarith
    rw [← hu0, hv1]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · constructor
    · have h1 : u * (-2 * a) < u * x.re := mul_lt_mul_of_pos_left hx.1 hu_pos
      have h2 : v * (-2 * a) ≤ v * y.re := mul_le_mul_of_nonneg_left hy.1.le hv
      linarith [show (u + v) * (-2 * a) = -2 * a by rw [huv, one_mul]]
    · have h1 : u * x.re < u * (β + 2 * a) := mul_lt_mul_of_pos_left hx.2 hu_pos
      have h2 : v * y.re ≤ v * (β + 2 * a) := mul_le_mul_of_nonneg_left hy.2.le hv
      linarith [show (u + v) * (β + 2 * a) = β + 2 * a by rw [huv, one_mul]]

lemma zero_mem_arcStrip {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) : (0 : ℂ) ∈ arcStrip a β := by
  simp only [arcStrip, mem_setOf_eq, Complex.zero_re]; exact ⟨by linarith, by linarith⟩

lemma beta_mem_arcStrip {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) : (β : ℂ) ∈ arcStrip a β := by
  simp only [arcStrip, mem_setOf_eq, Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩

lemma isOpen_timeStrip (a β : ℝ) : IsOpen (timeStrip a β) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

lemma convex_timeStrip (a β : ℝ) : Convex ℝ (timeStrip a β) := by
  intro x hx y hy u v hu hv huv
  simp only [timeStrip, mem_setOf_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
  rw [abs_lt] at hx hy ⊢
  rcases eq_or_lt_of_le hu with hu0 | hu_pos
  · have hv1 : v = 1 := by linarith
    rw [← hu0, hv1]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · constructor
    · have h1 : u * -(β / 2 + 2 * a) < u * x.im := mul_lt_mul_of_pos_left hx.1 hu_pos
      have h2 : v * -(β / 2 + 2 * a) ≤ v * y.im := mul_le_mul_of_nonneg_left hy.1.le hv
      linarith [show (u + v) * -(β / 2 + 2 * a) = -(β / 2 + 2 * a) by rw [huv, one_mul]]
    · have h1 : u * x.im < u * (β / 2 + 2 * a) := mul_lt_mul_of_pos_left hx.2 hu_pos
      have h2 : v * y.im ≤ v * (β / 2 + 2 * a) := mul_le_mul_of_nonneg_left hy.2.le hv
      linarith [show (u + v) * (β / 2 + 2 * a) = β / 2 + 2 * a by rw [huv, one_mul]]

lemma isPreconnected_timeStrip (a β : ℝ) : IsPreconnected (timeStrip a β) :=
  (convex_timeStrip a β).isPreconnected

lemma complexTimeZ_mem_arcStrip {a β : ℝ} {t : ℂ} (ht : t ∈ timeStrip a β) :
    complexTimeZ β t ∈ arcStrip a β ∧ (β : ℂ) - complexTimeZ β t ∈ arcStrip a β := by
  simp only [timeStrip, mem_setOf_eq, abs_lt] at ht
  simp only [arcStrip, mem_setOf_eq, complexTimeZ, Complex.add_re, Complex.sub_re,
    Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma capAlpha_mem_arcStrip {a β : ℝ} {z : ℂ} {u v : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hz : z ∈ arcStrip a β) (hz' : (β : ℂ) - z ∈ arcStrip a β)
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    capAlpha z (β : ℂ) u v ∈ arcStrip a β := by
  have hconv := convex_arcStrip a β
  have h0 := zero_mem_arcStrip ha hβ
  have hβm := beta_mem_arcStrip ha hβ
  have hc1 : v • (0 : ℂ) + (1 - v) • ((β : ℂ) - z) ∈ arcStrip a β :=
    hconv h0 hz' hv.1 (by linarith [hv.2]) (by ring)
  have hc2 : v • z + (1 - v) • (β : ℂ) ∈ arcStrip a β :=
    hconv hz hβm hv.1 (by linarith [hv.2]) (by ring)
  have hc : u • (v • (0 : ℂ) + (1 - v) • ((β : ℂ) - z)) +
      (1 - u) • (v • z + (1 - v) • (β : ℂ)) ∈ arcStrip a β :=
    hconv hc1 hc2 hu.1 (by linarith [hu.2]) (by ring)
  convert hc using 1
  unfold capAlpha
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, mul_zero, zero_add]
  ring

lemma arc_re_pos_of_mem_arcStrip {a β : ℝ} {α : ℂ} (hα : α ∈ arcStrip a β) :
    0 < (2 * (a : ℂ) + α).re ∧ 0 < (2 * (a : ℂ) + (β : ℂ) - α).re := by
  simp only [arcStrip, mem_setOf_eq] at hα
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero]
  exact ⟨by linarith, by linarith⟩

end StripGeometry

section ConvexStripPrimitives

/-- Explicit radial primitive `P_h(w) = w ∫₀¹ h(u w) du` on any convex open set containing `0`. -/
def stripPrimitive (h : ℂ → ℂ) (w : ℂ) : ℂ :=
  w * ∫ u in (0 : ℝ)..1, h ((u : ℂ) * w)

/-- Iterated second primitive `Φ(w) = P_{P_h}(w)` satisfying `Φ'' = h` on `arcStrip a β`. -/
def stripSecondPrimitive (h : ℂ → ℂ) (w : ℂ) : ℂ :=
  stripPrimitive (stripPrimitive h) w

/-- **Holomorphic Primitive on `arcStrip a β`:**
if `h` is complex-differentiable on `arcStrip a β`, then `stripPrimitive h` has complex derivative
`h w` at every `w ∈ arcStrip a β`. -/
theorem hasDerivAt_stripPrimitive {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (arcStrip a β))
    {w : ℂ} (hw : w ∈ arcStrip a β) :
    HasDerivAt (stripPrimitive h) (h w) w := by
  have hopen := isOpen_arcStrip a β
  have hconv := convex_arcStrip a β
  have h0 := zero_mem_arcStrip ha hβ
  have hana : AnalyticOnNhd ℂ h (arcStrip a β) := hh.analyticOnNhd hopen
  have hh_cont : ContinuousOn h (arcStrip a β) := hh.continuousOn
  have hh'_cont : ContinuousOn (deriv h) (arcStrip a β) := (hana.deriv).continuousOn
  rcases Metric.isOpen_iff.mp hopen w hw with ⟨ε, hε, hball⟩
  set r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hcb_sub : closedBall w r ⊆ arcStrip a β := fun z hz => hball (lt_of_le_of_lt (mem_closedBall.mp hz) (by dsimp only [r]; linarith))
  have hseg_sub : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall w r, (p.1 : ℂ) * p.2 ∈ arcStrip a β := fun p hp => by
    have hz : p.2 ∈ arcStrip a β := hcb_sub hp.2
    have hsmul : (p.1 : ℂ) * p.2 = (1 - p.1) • (0 : ℂ) + p.1 • p.2 := by
      simp [Complex.real_smul]
    rw [hsmul]
    exact hconv h0 hz (by linarith [hp.1.2]) hp.1.1 (by ring)
  let G : ℂ → ℝ → ℂ := fun z u => z * h ((u : ℂ) * z)
  let G' : ℂ → ℝ → ℂ := fun z u => h ((u : ℂ) * z) + z * (deriv h ((u : ℂ) * z) * (u : ℂ))
  have hG'_cont : ContinuousOn (fun p : ℝ × ℂ => G' p.2 p.1) (Icc (0 : ℝ) 1 ×ˢ closedBall w r) := by
    have hmul_c : ContinuousOn (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) (Icc (0 : ℝ) 1 ×ˢ closedBall w r) :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul continuousOn_snd
    exact (hh_cont.comp hmul_c hseg_sub).add
      (continuousOn_snd.mul ((hh'_cont.comp hmul_c hseg_sub).mul (Complex.continuous_ofReal.comp continuous_fst).continuousOn))
  rcases (isCompact_Icc.prod (isCompact_closedBall w r)).exists_bound_of_continuousOn hG'_cont with ⟨M, hM⟩
  have hG_meas : ∀ z ∈ ball w r, AEStronglyMeasurable (G z) (volume.restrict (Ioc (0 : ℝ) 1)) := fun z hz => by
    have hc : ContinuousOn (G z) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul (hh_cont.comp ((Complex.continuous_ofReal.continuousOn).mul continuousOn_const)
        fun u hu => hseg_sub (u, z) ⟨hu, ball_subset_closedBall hz⟩)
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hG_int : Integrable (G w) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    have hc : ContinuousOn (G w) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul (hh_cont.comp ((Complex.continuous_ofReal.continuousOn).mul continuousOn_const)
        fun u hu => hseg_sub (u, w) ⟨hu, mem_closedBall_self hr.le⟩)
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hG'_meas : AEStronglyMeasurable (G' w) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    have hc : ContinuousOn (G' w) (Icc (0 : ℝ) 1) :=
      hG'_cont.comp (continuousOn_id.prodMk continuousOn_const) fun u hu => ⟨hu, mem_closedBall_self hr.le⟩
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hG_deriv : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ z ∈ ball w r, HasDerivAt (fun ζ => G ζ u) (G' z u) z := fun u hu z hz => by
    have huz : (u : ℂ) * z ∈ arcStrip a β := hseg_sub (u, z) ⟨Ioc_subset_Icc_self hu, ball_subset_closedBall hz⟩
    have hhd : HasDerivAt h (deriv h ((u : ℂ) * z)) ((u : ℂ) * z) :=
      (hh.differentiableAt (hopen.mem_nhds huz)).hasDerivAt
    have hcomp : HasDerivAt (fun ζ : ℂ => h ((u : ℂ) * ζ)) (deriv h ((u : ℂ) * z) * (u : ℂ)) z :=
      hhd.comp z (by simpa using (hasDerivAt_id z).const_mul (u : ℂ))
    simpa [G, G', one_mul] using (hasDerivAt_id z).mul hcomp
  have hdiff_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (F := G) (F' := G') (bound := fun _ => M) (ball_mem_nhds w hr)
    (eventually_of_mem (ball_mem_nhds w hr) hG_meas) hG_int hG'_meas
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu z hz =>
      hM (u, z) ⟨Ioc_subset_Icc_self hu, ball_subset_closedBall hz⟩))
    (integrable_const M)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hG_deriv))).2
  have hEq : (fun z => ∫ u in Ioc (0 : ℝ) 1, G z u) = stripPrimitive h := by
    ext z; unfold stripPrimitive; rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  rw [hEq] at hdiff_int
  have hftc : ∫ u in Ioc (0 : ℝ) 1, G' w u = h w := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hud : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => (t : ℂ) * h ((t : ℂ) * w)) (G' w u) u := fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      have huw : (u : ℂ) * w ∈ arcStrip a β := hseg_sub (u, w) ⟨hu, mem_closedBall_self hr.le⟩
      have hhd : HasDerivAt h (deriv h ((u : ℂ) * w)) ((u : ℂ) * w) :=
        (hh.differentiableAt (hopen.mem_nhds huw)).hasDerivAt
      have hofR : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) u := Complex.ofRealCLM.hasDerivAt
      have hcomp : HasDerivAt (fun t : ℝ => h ((t : ℂ) * w)) (deriv h ((u : ℂ) * w) * w) u := by
        have h1 : HasDerivAt (fun ζ : ℂ => ζ * w) w (u : ℂ) := by simpa using (hasDerivAt_id (u : ℂ)).mul_const w
        exact (hhd.comp (u : ℂ) h1).comp_ofReal
      have hm := hofR.mul hcomp
      convert hm using 1; dsimp only [G']; ring
    have hint_G' : IntervalIntegrable (G' w) volume 0 1 :=
      (hG'_cont.comp (continuousOn_id.prodMk continuousOn_const) fun u hu => ⟨hu, mem_closedBall_self hr.le⟩).intervalIntegrable_of_Icc zero_le_one
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hud hint_G'
    simpa using hval
  rwa [hftc] at hdiff_int

lemma differentiableOn_stripPrimitive {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (arcStrip a β)) :
    DifferentiableOn ℂ (stripPrimitive h) (arcStrip a β) := fun _ hw =>
  (hasDerivAt_stripPrimitive ha hβ hh hw).differentiableAt.differentiableWithinAt

theorem hasDerivAt_stripSecondPrimitive {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (arcStrip a β))
    {w : ℂ} (hw : w ∈ arcStrip a β) :
    HasDerivAt (stripSecondPrimitive h) (stripPrimitive h w) w ∧
    HasDerivAt (stripPrimitive h) (h w) w :=
  ⟨hasDerivAt_stripPrimitive ha hβ (differentiableOn_stripPrimitive ha hβ hh) hw,
   hasDerivAt_stripPrimitive ha hβ hh hw⟩

end ConvexStripPrimitives

section DoubleCapFTC

/-- **Literal Double-Cap Evaluation via Second Primitive:**
for `H(α) = K₁(2a₁ + α, 2a₁ + β - α) * F₂(2a₂ + α, 2a₂ + β - α)` holomorphic on `arcStrip a β`,
and any `z ∈ arcStrip a β` with `β - z ∈ arcStrip a β`,
`doubleCapIntegral z β a₁ a₂ K₁ F₂ = Φ(β) - Φ(z) - Φ(β - z) + Φ(0)` where `Φ = stripSecondPrimitive H`. -/
theorem doubleCapIntegral_eq_secondPrimitive_eval {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (a₁ a₂ : ℂ) (K₁ F₂ : ℂ → ℂ → ℂ)
    (hH : DifferentiableOn ℂ (fun α => K₁ (2 * a₁ + α) (2 * a₁ + (β : ℂ) - α) * F₂ (2 * a₂ + α) (2 * a₂ + (β : ℂ) - α)) (arcStrip a β))
    {z : ℂ} (hz : z ∈ arcStrip a β) (hz' : (β : ℂ) - z ∈ arcStrip a β) :
    let H : ℂ → ℂ := fun α => K₁ (2 * a₁ + α) (2 * a₁ + (β : ℂ) - α) * F₂ (2 * a₂ + α) (2 * a₂ + (β : ℂ) - α)
    let Φ : ℂ → ℂ := stripSecondPrimitive H
    doubleCapIntegral z (β : ℂ) a₁ a₂ K₁ F₂ = Φ (β : ℂ) - Φ z - Φ ((β : ℂ) - z) + Φ 0 := by
  intro H Φ
  set Ψ : ℂ → ℂ := stripPrimitive H
  have hΨ_d : ∀ w ∈ arcStrip a β, HasDerivAt Ψ (H w) w := fun w hw => hasDerivAt_stripPrimitive ha hβ hH hw
  have hΦ_d : ∀ w ∈ arcStrip a β, HasDerivAt Φ (Ψ w) w := fun w hw => (hasDerivAt_stripSecondPrimitive ha hβ hH hw).1
  have hH_c : ContinuousOn H (arcStrip a β) := hH.continuousOn
  have hΨ_c : ContinuousOn Ψ (arcStrip a β) := (differentiableOn_stripPrimitive ha hβ hH).continuousOn
  have hcap_eq : ∀ u v : ℝ, K₁ (2 * a₁ + capAlpha z (β : ℂ) u v) (2 * a₁ + capAlphaPrime z (β : ℂ) u v) *
      F₂ (2 * a₂ + capAlpha z (β : ℂ) u v) (2 * a₂ + capAlphaPrime z (β : ℂ) u v) = H (capAlpha z (β : ℂ) u v) := fun u v => by
    have hprime : capAlphaPrime z (β : ℂ) u v = (β : ℂ) - capAlpha z (β : ℂ) u v := rfl
    dsimp only [H]
    rw [hprime, show 2 * a₁ + ((β : ℂ) - capAlpha z (β : ℂ) u v) = 2 * a₁ + (β : ℂ) - capAlpha z (β : ℂ) u v by ring,
      show 2 * a₂ + ((β : ℂ) - capAlpha z (β : ℂ) u v) = 2 * a₂ + (β : ℂ) - capAlpha z (β : ℂ) u v by ring]
  have hinner : ∀ u ∈ Icc (0 : ℝ) 1,
      ((β : ℂ) - z) * ∫ v in (0 : ℝ)..1, H (capAlpha z (β : ℂ) u v) =
        Ψ ((1 - (u : ℂ)) * z + ((β : ℂ) - z)) - Ψ ((1 - (u : ℂ)) * z) := fun u hu => by
    rw [← intervalIntegral.integral_const_mul]
    have hvd : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => -Ψ (capAlpha z (β : ℂ) u t))
        (((β : ℂ) - z) * H (capAlpha z (β : ℂ) u v)) v := fun v hv => by
      rw [uIcc_of_le zero_le_one] at hv
      have hmem := capAlpha_mem_arcStrip ha hβ hz hz' hu hv
      have hmem' : (1 - (u : ℂ)) * z + (1 - (v : ℂ)) * ((β : ℂ) - z) = capAlpha z (β : ℂ) u v := by
        unfold capAlpha; simp only [Complex.ofReal_sub, Complex.ofReal_one]
      have hline : HasDerivAt (fun ζ : ℂ => (1 - (u : ℂ)) * z + (1 - ζ) * ((β : ℂ) - z)) (-((β : ℂ) - z)) (v : ℂ) := by
        convert (((((hasDerivAt_id (v : ℂ)).const_sub 1).mul_const ((β : ℂ) - z)).const_add ((1 - (u : ℂ)) * z))) using 1; ring
      have hΨ' : HasDerivAt Ψ (H ((1 - (u : ℂ)) * z + (1 - (v : ℂ)) * ((β : ℂ) - z)))
          ((1 - (u : ℂ)) * z + (1 - (v : ℂ)) * ((β : ℂ) - z)) := hmem' ▸ hΨ_d _ hmem
      have hc := ((hΨ'.comp (v : ℂ) hline).comp_ofReal).neg
      have hfn : (fun t : ℝ => -Ψ (capAlpha z (β : ℂ) u t)) =
          fun t : ℝ => -Ψ ((1 - (u : ℂ)) * z + (1 - (t : ℂ)) * ((β : ℂ) - z)) := by
        ext t; unfold capAlpha; simp only [Complex.ofReal_sub, Complex.ofReal_one]
      rw [hfn]
      convert hc using 1
      rw [hmem']; ring
    have hint_v : IntervalIntegrable (fun v => ((β : ℂ) - z) * H (capAlpha z (β : ℂ) u v)) volume 0 1 := by
      have hc : ContinuousOn (fun v : ℝ => ((β : ℂ) - z) * H (capAlpha z (β : ℂ) u v)) (Icc 0 1) :=
        continuousOn_const.mul (hH_c.comp (by unfold capAlpha; fun_prop : Continuous fun v : ℝ => capAlpha z (β : ℂ) u v).continuousOn
          fun v hv => capAlpha_mem_arcStrip ha hβ hz hz' hu hv)
      exact hc.intervalIntegrable_of_Icc zero_le_one
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hvd hint_v
    rw [hval]; unfold capAlpha
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_zero, sub_self, zero_mul, add_zero, sub_zero, one_mul]
    ring
  unfold doubleCapIntegral doubleCapPrefactor
  simp_rw [hcap_eq]
  rw [mul_assoc, ← intervalIntegral.integral_const_mul]
  have hcongr : ∫ u in (0 : ℝ)..1, ((β : ℂ) - z) * ∫ v in (0 : ℝ)..1, H (capAlpha z (β : ℂ) u v) =
      ∫ u in (0 : ℝ)..1, (Ψ ((1 - (u : ℂ)) * z + ((β : ℂ) - z)) - Ψ ((1 - (u : ℂ)) * z)) :=
    intervalIntegral.integral_congr fun u hu => hinner u (by rwa [uIcc_of_le zero_le_one] at hu)
  rw [hcongr, ← intervalIntegral.integral_const_mul]
  have hud : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => -(Φ ((1 - (t : ℂ)) * z + ((β : ℂ) - z)) - Φ ((1 - (t : ℂ)) * z)))
        (z * (Ψ ((1 - (u : ℂ)) * z + ((β : ℂ) - z)) - Ψ ((1 - (u : ℂ)) * z))) u := fun u hu => by
    rw [uIcc_of_le zero_le_one] at hu
    have hm1 : (1 - (u : ℂ)) * z + ((β : ℂ) - z) ∈ arcStrip a β := by
      have := capAlpha_mem_arcStrip ha hβ hz hz' hu ⟨le_rfl, zero_le_one⟩
      unfold capAlpha at this; simpa using this
    have hm2 : (1 - (u : ℂ)) * z ∈ arcStrip a β := by
      have := capAlpha_mem_arcStrip ha hβ hz hz' hu ⟨zero_le_one, le_rfl⟩
      unfold capAlpha at this; simpa using this
    have hl2 : HasDerivAt (fun ζ : ℂ => (1 - ζ) * z) (-z) (u : ℂ) := by
      convert ((hasDerivAt_id (u : ℂ)).const_sub 1).mul_const z using 1; ring
    have hl1 : HasDerivAt (fun ζ : ℂ => (1 - ζ) * z + ((β : ℂ) - z)) (-z) (u : ℂ) := hl2.add_const _
    have hd := ((((hΦ_d _ hm1).comp (u : ℂ) hl1).comp_ofReal).sub (((hΦ_d _ hm2).comp (u : ℂ) hl2).comp_ofReal)).neg
    convert hd using 1; ring
  have hint_u : IntervalIntegrable (fun u : ℝ => z * (Ψ ((1 - (u : ℂ)) * z + ((β : ℂ) - z)) - Ψ ((1 - (u : ℂ)) * z))) volume 0 1 := by
    have hc1 : ContinuousOn (fun u : ℝ => Ψ ((1 - (u : ℂ)) * z + ((β : ℂ) - z))) (Icc 0 1) :=
      hΨ_c.comp (by fun_prop : Continuous _).continuousOn fun u hu => by
        have := capAlpha_mem_arcStrip ha hβ hz hz' hu ⟨le_rfl, zero_le_one⟩; unfold capAlpha at this; simpa using this
    have hc2 : ContinuousOn (fun u : ℝ => Ψ ((1 - (u : ℂ)) * z)) (Icc 0 1) :=
      hΨ_c.comp (by fun_prop : Continuous _).continuousOn fun u hu => by
        have := capAlpha_mem_arcStrip ha hβ hz hz' hu ⟨zero_le_one, le_rfl⟩; unfold capAlpha at this; simpa using this
    exact (continuousOn_const.mul (hc1.sub hc2)).intervalIntegrable_of_Icc zero_le_one
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hud hint_u
  rw [hval]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_self, zero_mul, zero_add, sub_zero, one_mul,
    show z + ((β : ℂ) - z) = (β : ℂ) by ring]
  ring

/-- **Exact Real-Time Second Derivative of the Literal Double-Cap Integral:**
for `H(α) = K₁(2a₁ + α, 2a₁ + β - α) * F₂(2a₂ + α, 2a₂ + β - α)` holomorphic on `arcStrip a β`,
the real-time function `t ↦ doubleCapIntegral (realTimeZ β t) β a₁ a₂ K₁ F₂` has exact second
real derivative `H (realTimeZ β t) + H (β - realTimeZ β t)` at every `t : ℝ`. -/
theorem real_second_deriv_doubleCap_eq {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (a₁ a₂ : ℂ) (K₁ F₂ : ℂ → ℂ → ℂ)
    (hH : DifferentiableOn ℂ (fun α => K₁ (2 * a₁ + α) (2 * a₁ + (β : ℂ) - α) * F₂ (2 * a₂ + α) (2 * a₂ + (β : ℂ) - α)) (arcStrip a β))
    (t : ℝ) :
    let H : ℂ → ℂ := fun α => K₁ (2 * a₁ + α) (2 * a₁ + (β : ℂ) - α) * F₂ (2 * a₂ + α) (2 * a₂ + (β : ℂ) - α)
    deriv (deriv (fun s : ℝ => doubleCapIntegral (realTimeZ β s) (β : ℂ) a₁ a₂ K₁ F₂)) t =
      H (realTimeZ β t) + H ((β : ℂ) - realTimeZ β t) := by
  intro H
  set Ψ : ℂ → ℂ := stripPrimitive H
  set Φ : ℂ → ℂ := stripSecondPrimitive H
  have hmem : ∀ s : ℝ, realTimeZ β s ∈ arcStrip a β ∧ (β : ℂ) - realTimeZ β s ∈ arcStrip a β := fun s =>
    complexTimeZ_mem_arcStrip (show (s : ℂ) ∈ timeStrip a β by
      simp only [timeStrip, mem_setOf_eq, Complex.ofReal_im, abs_zero]; positivity)
  have hrew : (fun s : ℝ => doubleCapIntegral (realTimeZ β s) (β : ℂ) a₁ a₂ K₁ F₂) =
      fun s : ℝ => Φ (β : ℂ) - Φ (realTimeZ β s) - Φ ((β : ℂ) - realTimeZ β s) + Φ 0 := funext fun s =>
    doubleCapIntegral_eq_secondPrimitive_eval ha hβ a₁ a₂ K₁ F₂ hH (hmem s).1 (hmem s).2
  have hd1 : ∀ s : ℝ, HasDerivAt (fun u : ℝ => Φ (β : ℂ) - Φ (realTimeZ β u) - Φ ((β : ℂ) - realTimeZ β u) + Φ 0)
      (-Complex.I * Ψ (realTimeZ β s) + Complex.I * Ψ ((β : ℂ) - realTimeZ β s)) s := fun s => by
    have hz1 : HasDerivAt (fun ζ : ℂ => ((β / 2 : ℝ) : ℂ) + Complex.I * ζ) Complex.I (s : ℂ) := by
      convert ((hasDerivAt_id (s : ℂ)).const_mul Complex.I).const_add ((β / 2 : ℝ) : ℂ) using 1; ring
    have hz2 : HasDerivAt (fun ζ : ℂ => (β : ℂ) - (((β / 2 : ℝ) : ℂ) + Complex.I * ζ)) (-Complex.I) (s : ℂ) := hz1.const_sub (β : ℂ)
    have h1 := ((hasDerivAt_stripSecondPrimitive ha hβ hH (hmem s).1).1.comp (s : ℂ) hz1).comp_ofReal
    have h2 := ((hasDerivAt_stripSecondPrimitive ha hβ hH (hmem s).2).1.comp (s : ℂ) hz2).comp_ofReal
    convert ((((hasDerivAt_const s (Φ (β : ℂ))).sub h1).sub h2).add_const (Φ 0)) using 1; ring
  have hd2 : HasDerivAt (fun u : ℝ => -Complex.I * Ψ (realTimeZ β u) + Complex.I * Ψ ((β : ℂ) - realTimeZ β u))
      (H (realTimeZ β t) + H ((β : ℂ) - realTimeZ β t)) t := by
    have hz1 : HasDerivAt (fun ζ : ℂ => ((β / 2 : ℝ) : ℂ) + Complex.I * ζ) Complex.I (t : ℂ) := by
      convert ((hasDerivAt_id (t : ℂ)).const_mul Complex.I).const_add ((β / 2 : ℝ) : ℂ) using 1; ring
    have hz2 : HasDerivAt (fun ζ : ℂ => (β : ℂ) - (((β / 2 : ℝ) : ℂ) + Complex.I * ζ)) (-Complex.I) (t : ℂ) := hz1.const_sub (β : ℂ)
    have h1 := (((hasDerivAt_stripPrimitive ha hβ hH (hmem t).1).comp (t : ℂ) hz1).comp_ofReal).const_mul (-Complex.I)
    have h2 := (((hasDerivAt_stripPrimitive ha hβ hH (hmem t).2).comp (t : ℂ) hz2).comp_ofReal).const_mul Complex.I
    have hsum := h1.add h2
    convert hsum using 1
    have hval : -Complex.I * (H (realTimeZ β t) * Complex.I) +
        Complex.I * (H ((β : ℂ) - realTimeZ β t) * -Complex.I) =
        -(Complex.I ^ 2) * (H (realTimeZ β t) + H ((β : ℂ) - realTimeZ β t)) := by ring
    dsimp only [H] at hval ⊢
    rw [hval, Complex.I_sq]; ring
  rw [hrew, show deriv (fun u : ℝ => Φ (β : ℂ) - Φ (realTimeZ β u) - Φ ((β : ℂ) - realTimeZ β u) + Φ 0) =
    fun u : ℝ => -Complex.I * Ψ (realTimeZ β u) + Complex.I * Ψ ((β : ℂ) - realTimeZ β u) from funext fun s => (hd1 s).deriv]
  exact hd2.deriv

/-- **Analytic Identity Principle on `timeStrip a β`:**
a holomorphic function `K` on `timeStrip a β` that vanishes on a nonempty open real interval
`Ioo t₀ t₁` (`t₀ < t₁`) vanishes identically on the entire connected strip `timeStrip a β`. -/
theorem analytic_vanish_on_timeStrip_of_real_interval {a β t₀ t₁ : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (ht : t₀ < t₁) {K : ℂ → ℂ} (hK : DifferentiableOn ℂ K (timeStrip a β))
    (hzero : ∀ t ∈ Ioo t₀ t₁, K (t : ℂ) = 0) :
    ∀ t ∈ timeStrip a β, K t = 0 := by
  have hana : AnalyticOnNhd ℂ K (timeStrip a β) := hK.analyticOnNhd (isOpen_timeStrip a β)
  set m : ℝ := (t₀ + t₁) / 2
  have hm_mem : (m : ℂ) ∈ timeStrip a β := by
    simp only [timeStrip, mem_setOf_eq, Complex.ofReal_im, abs_zero]; positivity
  have hfreq : ∃ᶠ z in 𝓝[≠] (m : ℂ), K z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    rcases hU with ⟨V, hV_open, hmV, hVU⟩
    rcases Metric.isOpen_iff.mp hV_open (m : ℂ) hmV with ⟨δ, hδ, hball⟩
    set r : ℝ := min (δ / 2) ((t₁ - t₀) / 4)
    have hr : 0 < r := lt_min (half_pos hδ) (by linarith)
    refine ⟨((m + r : ℝ) : ℂ), hVU ⟨hball ?_, ?_⟩, hzero (m + r) ⟨?_, ?_⟩⟩
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show m + r - m = r by ring, abs_of_pos hr]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]; linarith
    · dsimp only [m]; linarith
    · have : r ≤ (t₁ - t₀) / 4 := min_le_right _ _
      dsimp only [m]; linarith
  exact hana.eqOn_zero_of_preconnected_of_frequently_eq_zero (isPreconnected_timeStrip a β) hm_mem hfreq

end DoubleCapFTC

section CauchyAndVitali

/-- Cauchy-integral Lipschitz bound on `ball c (r / 2)` for a function holomorphic on an open
set `U ⊇ closedBall c r` and bounded by `M` on `closedBall c r`. -/
lemma cauchy_lipschitz_on_halfBall {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {c : ℂ} {r M : ℝ} (hr : 0 < r) (_hM : 0 ≤ M)
    (hsub : closedBall c r ⊆ U) (hbd : ∀ z ∈ closedBall c r, ‖f z‖ ≤ M)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ ball c (r / 2)) (hz₂ : z₂ ∈ ball c (r / 2)) :
    ‖f z₁ - f z₂‖ ≤ (4 * M / r) * ‖z₁ - z₂‖ := by
  have hc_cont : ContinuousOn f (closedBall c r) := hf.continuousOn.mono hsub
  have hd_ball : ∀ x ∈ ball c r \ (∅ : Set ℂ), DifferentiableAt ℂ f x := fun x hx =>
    hf.differentiableAt (hU.mem_nhds (hsub (ball_subset_closedBall hx.1)))
  have hz₁' : z₁ ∈ ball c r := ball_subset_ball (by linarith) hz₁
  have hz₂' : z₂ ∈ ball c r := ball_subset_ball (by linarith) hz₂
  have hc1 := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    countable_empty hz₁' hc_cont hd_ball
  have hc2 := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    countable_empty hz₂' hc_cont hd_ball
  have hdiff_eq : (2 * (Real.pi : ℂ) * Complex.I) * (f z₁ - f z₂) =
      ∮ ζ in C(c, r), ((ζ - z₁)⁻¹ - (ζ - z₂)⁻¹) * f ζ := by
    simp only [smul_eq_mul] at hc1 hc2
    rw [mul_sub, ← hc1, ← hc2]
    have hint : ∀ z ∈ ball c r, CircleIntegrable (fun ζ => (ζ - z)⁻¹ * f ζ) c r := fun z hz => by
      have hcont : ContinuousOn (fun ζ => (ζ - z)⁻¹ * f ζ) (sphere c r) := by
        refine (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun ζ hζ => ?_).mul
          (hc_cont.mono sphere_subset_closedBall)
        intro h0
        have h1 : ‖ζ - c‖ = r := by simpa [Complex.dist_eq] using mem_sphere.mp hζ
        have h2 : ‖z - c‖ < r := by simpa [Complex.dist_eq] using mem_ball.mp hz
        have hζz : ζ = z := sub_eq_zero.mp h0
        rw [hζz] at h1; linarith
      exact hcont.circleIntegrable hr.le
    rw [← circleIntegral.integral_sub (hint z₁ hz₁') (hint z₂ hz₂')]
    exact circleIntegral.integral_congr hr.le fun ζ _ => by ring
  have hnorm_ci : ‖∮ ζ in C(c, r), ((ζ - z₁)⁻¹ - (ζ - z₂)⁻¹) * f ζ‖ ≤
      2 * Real.pi * r * (4 * M * ‖z₁ - z₂‖ / r ^ 2) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun ζ hζ => ?_
    have hζc : ‖ζ - c‖ = r := by simpa [Complex.dist_eq] using mem_sphere.mp hζ
    have hζz1 : r / 2 ≤ ‖ζ - z₁‖ := by
      have h1 : ‖z₁ - c‖ < r / 2 := by simpa [Complex.dist_eq] using mem_ball.mp hz₁
      have htri : ‖ζ - c‖ ≤ ‖ζ - z₁‖ + ‖z₁ - c‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (ζ - z₁) (z₁ - c)
      linarith
    have hζz2 : r / 2 ≤ ‖ζ - z₂‖ := by
      have h2 : ‖z₂ - c‖ < r / 2 := by simpa [Complex.dist_eq] using mem_ball.mp hz₂
      have htri : ‖ζ - c‖ ≤ ‖ζ - z₂‖ + ‖z₂ - c‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (ζ - z₂) (z₂ - c)
      linarith
    have hne1 : ζ - z₁ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hr) hζz1)
    have hne2 : ζ - z₂ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hr) hζz2)
    have hid : (ζ - z₁)⁻¹ - (ζ - z₂)⁻¹ = (z₁ - z₂) / ((ζ - z₁) * (ζ - z₂)) := by
      field_simp [hne1, hne2]; ring
    rw [hid, norm_mul, norm_div, norm_mul]
    have hden : r ^ 2 / 4 ≤ ‖ζ - z₁‖ * ‖ζ - z₂‖ := by nlinarith
    have hfrac : ‖z₁ - z₂‖ / (‖ζ - z₁‖ * ‖ζ - z₂‖) ≤ 4 * ‖z₁ - z₂‖ / r ^ 2 := by
      have h1 := div_le_div_of_nonneg_left (norm_nonneg (z₁ - z₂)) (by positivity : 0 < r ^ 2 / 4) hden
      exact h1.trans_eq (by field_simp [hr.ne'])
    exact (mul_le_mul hfrac (hbd ζ (sphere_subset_closedBall hζ)) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hnorm_lhs : ‖(2 * (Real.pi : ℂ) * Complex.I) * (f z₁ - f z₂)‖ = (2 * Real.pi) * ‖f z₁ - f z₂‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [hdiff_eq] at hnorm_lhs
  have hbound : (2 * Real.pi) * ‖f z₁ - f z₂‖ ≤ (2 * Real.pi) * ((4 * M / r) * ‖z₁ - z₂‖) := by
    rw [← hnorm_lhs]
    exact hnorm_ci.trans_eq (by field_simp [hr.ne', Real.pi_pos.ne'])
  exact le_of_mul_le_mul_left hbound (by positivity)

/-- Cauchy derivative bound `‖deriv f z‖ ≤ 4 M / r` on `ball c (r / 2)`. -/
lemma cauchy_deriv_bound_on_halfBall {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {c : ℂ} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hsub : closedBall c r ⊆ U) (hbd : ∀ z ∈ closedBall c r, ‖f z‖ ≤ M)
    {z : ℂ} (hz : z ∈ ball c (r / 2)) :
    ‖deriv f z‖ ≤ 4 * M / r := by
  have hd : HasDerivAt f (deriv f z) z :=
    (hf.differentiableAt (hU.mem_nhds (hsub (ball_subset_closedBall (ball_subset_ball (by linarith) hz))))).hasDerivAt
  have hseq : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have h0 := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_one_div_add_atTop_nhds_zero_nat
        rw [Complex.ofReal_zero] at h0; exact h0)
      (Eventually.of_forall fun n => Complex.ofReal_ne_zero.mpr (by positivity))
  have hlim : Tendsto (fun n : ℕ => ‖(f (z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) - f z) / ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)‖)
      atTop (𝓝 ‖deriv f z‖) := by
    refine ((hd.tendsto_slope_zero.comp hseq).norm).congr fun n => ?_
    simp only [Function.comp_apply, smul_eq_mul, div_eq_inv_mul]
  refine le_of_tendsto hlim ?_
  rcases Metric.isOpen_iff.mp isOpen_ball z hz with ⟨δ, hδ, hδball⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hδ)] with n hn
  have hstep_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hnorm_step : ‖((1 / ((n : ℝ) + 1) : ℝ) : ℂ)‖ = 1 / ((n : ℝ) + 1) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hstep_pos.le]
  have hmem : z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) ∈ ball c (r / 2) := by
    refine hδball ?_
    rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, hnorm_step]; exact hn
  have hlip := cauchy_lipschitz_on_halfBall hU hf hr hM hsub hbd hmem hz
  rw [add_sub_cancel_left] at hlip
  rw [norm_div, div_le_iff₀ (by rw [hnorm_step]; exact hstep_pos)]
  exact hlip

/-- **Dominated Holomorphic Integration:**
if `z ↦ F z ω` is holomorphic on open `U ⊆ ℂ` for every `ω`, `ω ↦ F z ω` is
`AEStronglyMeasurable` for `z ∈ U`, and on every closed disc `closedBall c r ⊆ U` there is
an integrable majorant `B` with `‖F z ω‖ ≤ B ω`, then `z ↦ ∫ ω, F z ω ∂μ` is holomorphic on `U`. -/
theorem differentiableOn_integral_of_hol_dominated {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Set ℂ} (hU : IsOpen U) {F : ℂ → Ω → ℂ}
    (hF_hol : ∀ᵐ ω ∂μ, DifferentiableOn ℂ (fun z => F z ω) U)
    (hF_meas : ∀ z ∈ U, AEStronglyMeasurable (F z) μ)
    (hF_bd : ∀ c ∈ U, ∀ r > 0, closedBall c r ⊆ U →
      ∃ B : Ω → ℝ, Integrable B μ ∧ ∀ᵐ ω ∂μ, 0 ≤ B ω ∧ ∀ z ∈ closedBall c r, ‖F z ω‖ ≤ B ω) :
    DifferentiableOn ℂ (fun z => ∫ ω, F z ω ∂μ) U := by
  intro c hc
  rcases Metric.isOpen_iff.mp hU c hc with ⟨ε, hε, hball⟩
  set r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hcb_sub : closedBall c r ⊆ U := fun z hz =>
    hball (lt_of_le_of_lt (mem_closedBall.mp hz) (by dsimp only [r]; linarith))
  rcases hF_bd c hc r hr hcb_sub with ⟨B, hB_int, hB_le⟩
  have hF_int : Integrable (F c) μ :=
    hB_int.mono' (hF_meas c hc) (hB_le.mono fun ω hω => hω.2 c (mem_closedBall_self hr.le))
  have hF'_meas : AEStronglyMeasurable (fun ω => deriv (fun z => F z ω) c) μ := by
    rcases exists_nat_one_div_lt hr with ⟨N₀, hN₀⟩
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n ω => ((1 / (((n + N₀ : ℕ) : ℝ) + 1) : ℝ) : ℂ)⁻¹ *
        (F (c + ((1 / (((n + N₀ : ℕ) : ℝ) + 1) : ℝ) : ℂ)) ω - F c ω)) ?_ ?_
    · intro n
      have hmem : c + ((1 / (((n + N₀ : ℕ) : ℝ) + 1) : ℝ) : ℂ) ∈ U := by
        refine hcb_sub (mem_closedBall.mpr ?_)
        rw [Complex.dist_eq, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hle : (1 : ℝ) / (((n + N₀ : ℕ) : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) := by
          gcongr; exact_mod_cast Nat.le_add_left N₀ n
        exact hle.trans hN₀.le
      exact ((hF_meas _ hmem).sub (hF_meas c hc)).const_mul _
    · filter_upwards [hF_hol] with ω hω
      have hd := (hω.differentiableAt (hU.mem_nhds hc)).hasDerivAt.tendsto_slope_zero
      have hsub_seq : Tendsto (fun n : ℕ => ((1 / (((n + N₀ : ℕ) : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by
            have h0 : Tendsto (fun n : ℕ => (1 / (((n + N₀ : ℕ) : ℝ) + 1) : ℝ)) atTop (𝓝 (0 : ℝ)) :=
              tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat N₀)
            have h1 := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h0
            rw [Complex.ofReal_zero] at h1; exact h1)
          (Eventually.of_forall fun n => Complex.ofReal_ne_zero.mpr (by positivity))
      exact (hd.comp hsub_seq).congr fun n => by simp only [Function.comp_apply, smul_eq_mul]
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := fun z ω => deriv (fun ζ => F ζ ω) z) (bound := fun ω => (4 / r) * B ω)
    (ball_mem_nhds c (half_pos hr))
    (eventually_of_mem (ball_mem_nhds c (half_pos hr)) fun z hz =>
      hF_meas z (hcb_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hz))))
    hF_int hF'_meas
    (by
      filter_upwards [hF_hol, hB_le] with ω hω hB z hz
      exact (cauchy_deriv_bound_on_halfBall hU hω hr hB.1 hcb_sub hB.2 hz).trans_eq (by ring))
    (hB_int.const_mul (4 / r))
    (by
      filter_upwards [hF_hol] with ω hω z hz
      exact (hω.differentiableAt (hU.mem_nhds (hcb_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hz))))).hasDerivAt)).2
  exact hdiff.differentiableAt.differentiableWithinAt

/-- Compact rectangle exhaustion `stripBox a β m ⊆ arcStrip a β` containing `[0, β]` for all `m`. -/
def stripBox (a β : ℝ) (m : ℕ) : Set ℂ :=
  {z : ℂ | -2 * a + a / ((m : ℝ) + 1) ≤ z.re ∧ z.re ≤ β + 2 * a - a / ((m : ℝ) + 1) ∧ |z.im| ≤ (m : ℝ) + 1}

lemma stripBox_props {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (m : ℕ) :
    IsCompact (stripBox a β m) ∧ stripBox a β m ⊆ arcStrip a β ∧
    Convex ℝ (stripBox a β m) ∧
    (∀ x ∈ Ioo (0 : ℝ) β, (x : ℂ) ∈ interior (stripBox a β m)) := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have ham : 0 < a / ((m : ℝ) + 1) := div_pos ha hm1
  have ham_le : a / ((m : ℝ) + 1) ≤ a := div_le_self ha.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hclosed : IsClosed (stripBox a β m) := by
    unfold stripBox
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
  have hbdd : Bornology.IsBounded (stripBox a β m) :=
    Metric.isBounded_iff_subset_closedBall 0 |>.mpr
      ⟨max (2 * a) (β + 2 * a) + ((m : ℝ) + 1), fun z hz => by
        rw [mem_closedBall, dist_zero_right]
        have hre : |z.re| ≤ max (2 * a) (β + 2 * a) := by
          rw [abs_le]; constructor <;> linarith [hz.1, hz.2.1, le_max_left (2 * a) (β + 2 * a), le_max_right (2 * a) (β + 2 * a)]
        exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hre hz.2.2)⟩
  have hsub : stripBox a β m ⊆ arcStrip a β := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
  have hconv : Convex ℝ (stripBox a β m) := by
    intro x hx y hy u v hu hv huv
    simp only [stripBox, mem_setOf_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hx hy ⊢
    refine ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1], ?_⟩
    rw [abs_le] at hx hy ⊢; constructor <;> nlinarith [hx.2.2.1, hx.2.2.2, hy.2.2.1, hy.2.2.2]
  have hint : ∀ x ∈ Ioo (0 : ℝ) β, (x : ℂ) ∈ interior (stripBox a β m) := fun x hx => by
    let O : Set ℂ := {z : ℂ | -2 * a + a / ((m : ℝ) + 1) < z.re ∧ z.re < β + 2 * a - a / ((m : ℝ) + 1) ∧ |z.im| < (m : ℝ) + 1}
    have hO_open : IsOpen O := (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
    refine interior_maximal (t := O) (s := stripBox a β m) (fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) hO_open ?_
    simp only [O, mem_setOf_eq, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
    exact ⟨by linarith [hx.1], by linarith [hx.2], hm1⟩
  exact ⟨Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩, hsub, hconv, hint⟩

/-- **Vitali Normal Convergence on `arcStrip a β`:**
a sequence of holomorphic functions `f k` on `arcStrip a β` that is uniformly bounded on every
compact subset of `arcStrip a β` and converges pointwise on `(0, β)` converges locally uniformly
on `arcStrip a β` to a holomorphic function agreeing with the real-axis limit on `(0, β)`. -/
theorem vitali_on_arcStrip {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    {f : ℕ → ℂ → ℂ} {g_real : ℝ → ℂ}
    (hf_hol : ∀ k, DifferentiableOn ℂ (f k) (arcStrip a β))
    (hf_bd : ∀ K, IsCompact K → K ⊆ arcStrip a β → ∃ M : ℝ, ∀ k, ∀ z ∈ K, ‖f k z‖ ≤ M)
    (hf_real : ∀ x ∈ Ioo (-2 * a) (β + 2 * a), Tendsto (fun k => f k (x : ℂ)) atTop (𝓝 (g_real x))) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (arcStrip a β) ∧
      TendstoLocallyUniformlyOn f F atTop (arcStrip a β) ∧
      (∀ x ∈ Ioo (-2 * a) (β + 2 * a), F (x : ℂ) = g_real x) := by
  classical
  have hU_open := isOpen_arcStrip a β
  have hbox_conv : ∀ m : ℕ, ∃ h : ℂ → ℂ, TendstoUniformlyOn f h atTop (stripBox a β m) := by
    intro m
    let K := stripBox a β m
    have ⟨hK_comp, hK_sub, hK_conv, hK_int⟩ := stripBox_props ha hβ m
    haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
    set r : ℝ := a / (2 * ((m : ℝ) + 1))
    have hr : 0 < r := by positivity
    let Kplus : Set ℂ := {w : ℂ | -2 * a + r ≤ w.re ∧ w.re ≤ β + 2 * a - r ∧ |w.im| ≤ (m : ℝ) + 1 + r}
    have hKp_comp : IsCompact Kplus := Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨(isClosed_le continuous_const Complex.continuous_re).inter
          ((isClosed_le Complex.continuous_re continuous_const).inter
            (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)),
       Metric.isBounded_iff_subset_closedBall 0 |>.mpr
        ⟨max (2 * a) (β + 2 * a) + ((m : ℝ) + 1 + r), fun w hw => by
          rw [mem_closedBall, dist_zero_right]
          have hre : |w.re| ≤ max (2 * a) (β + 2 * a) := by
            rw [abs_le]; constructor <;> linarith [hw.1, hw.2.1, le_max_left (2 * a) (β + 2 * a), le_max_right (2 * a) (β + 2 * a)]
          exact (Complex.norm_le_abs_re_add_abs_im w).trans (add_le_add hre hw.2.2)⟩⟩
    have hKp_sub : Kplus ⊆ arcStrip a β := fun w hw => ⟨by linarith [hw.1], by linarith [hw.2.1]⟩
    have hball_sub : ∀ z ∈ K, closedBall z r ⊆ Kplus := fun z hz w hw => by
      have hdist : ‖w - z‖ ≤ r := by simpa [Complex.dist_eq] using mem_closedBall.mp hw
      have hre_d : |w.re - z.re| ≤ r := (Complex.abs_re_le_norm (w - z)).trans hdist
      have him_d : |w.im - z.im| ≤ r := (Complex.abs_im_le_norm (w - z)).trans hdist
      rw [abs_le] at hre_d him_d
      have hr2 : a / ((m : ℝ) + 1) = 2 * r := by dsimp only [r]; field_simp [(show (m : ℝ) + 1 ≠ 0 by positivity)]
      have hzim : |z.im| ≤ (m : ℝ) + 1 := hz.2.2
      rw [abs_le] at hzim
      refine ⟨by linarith [hz.1, hre_d.1], by linarith [hz.2.1, hre_d.2], ?_⟩
      rw [abs_le]; constructor <;> linarith [hzim.1, hzim.2, him_d.1, him_d.2]
    rcases hf_bd Kplus hKp_comp hKp_sub with ⟨M₀, hM₀⟩
    set M : ℝ := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hM_bd : ∀ k, ∀ w ∈ Kplus, ‖f k w‖ ≤ M := fun k w hw => (hM₀ k w hw).trans (le_max_left _ _)
    let g : ℕ → BoundedContinuousFunction K ℂ := fun k =>
      BoundedContinuousFunction.mkOfCompact ⟨fun z => f k z.1,
        (hf_hol k).continuousOn.comp_continuous continuous_subtype_val fun z => hK_sub z.2⟩
    have hA_comp : IsCompact (closure (Set.range g)) := by
      refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) M) (isCompact_closedBall 0 M) (Set.range g) ?_ ?_
      · rintro _ z ⟨k, rfl⟩
        rw [mem_closedBall, dist_zero_right]
        exact hM_bd k z.1 (hball_sub z.1 z.2 (mem_closedBall_self hr.le))
      · intro x₀
        rw [Metric.equicontinuousAt_iff]
        intro ε hε
        refine ⟨min (r / 2) (ε * r / (4 * M + 1)), lt_min (half_pos hr) (by positivity), ?_⟩
        rintro y hy ⟨_, ⟨k, rfl⟩⟩
        have hlt1 : dist y.1 x₀.1 < r / 2 := lt_of_lt_of_le hy (min_le_left _ _)
        have hlt2 : dist y.1 x₀.1 < ε * r / (4 * M + 1) := lt_of_lt_of_le hy (min_le_right _ _)
        have hlip := cauchy_lipschitz_on_halfBall hU_open (hf_hol k) hr hM_nn
          ((hball_sub x₀.1 x₀.2).trans hKp_sub) (fun w hw => hM_bd k w (hball_sub x₀.1 x₀.2 hw))
          (mem_ball.mpr hlt1) (mem_ball_self (half_pos hr))
        change dist (f k x₀.1) (f k y.1) < ε
        rw [dist_comm, Complex.dist_eq]
        have h1 : (4 * M / r) * ‖y.1 - x₀.1‖ ≤ ((4 * M + 1) / r) * ‖y.1 - x₀.1‖ := by gcongr; linarith
        have h2 : ((4 * M + 1) / r) * ‖y.1 - x₀.1‖ < ε := by
          rw [← Complex.dist_eq]
          calc ((4 * M + 1) / r) * dist y.1 x₀.1
              < ((4 * M + 1) / r) * (ε * r / (4 * M + 1)) := mul_lt_mul_of_pos_left hlt2 (by positivity)
            _ = ε := by field_simp [hr.ne', (show 4 * M + 1 ≠ 0 by positivity)]
        exact (hlip.trans h1).trans_lt h2
    have hcluster_uniq : ∀ {φ₁ φ₂ : ℕ → ℕ} {L₁ L₂ : BoundedContinuousFunction K ℂ},
        StrictMono φ₁ → StrictMono φ₂ →
        Tendsto (g ∘ φ₁) atTop (𝓝 L₁) → Tendsto (g ∘ φ₂) atTop (𝓝 L₂) → L₁ = L₂ := by
      intro φ₁ φ₂ L₁ L₂ hφ₁ hφ₂ hL₁ hL₂
      let extL : BoundedContinuousFunction K ℂ → ℂ → ℂ := fun L z => if hz : z ∈ K then L ⟨z, hz⟩ else 0
      have hhol_L : ∀ {φ : ℕ → ℕ} {L : BoundedContinuousFunction K ℂ},
          Tendsto (g ∘ φ) atTop (𝓝 L) → DifferentiableOn ℂ (extL L) (interior K) := by
        intro φ L hL
        have hunif : TendstoUniformlyOn (f ∘ φ) (extL L) atTop K := by
          rw [Metric.tendstoUniformlyOn_iff]
          intro ε hε
          filter_upwards [hL.eventually (Metric.ball_mem_nhds L hε)] with n hn z hz
          have hdist : dist (g (φ n) ⟨z, hz⟩) (L ⟨z, hz⟩) < ε :=
            lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (f := g (φ n)) (g := L) ⟨z, hz⟩) (Metric.mem_ball.mp hn)
          simpa [extL, hz, g, dist_comm] using hdist
        exact (hunif.mono interior_subset).tendstoLocallyUniformlyOn.differentiableOn
          (Eventually.of_forall fun n => (hf_hol (φ n)).mono (interior_subset.trans hK_sub)) isOpen_interior
      have heq_real : ∀ x ∈ Ioo (0 : ℝ) β, extL L₁ (x : ℂ) = extL L₂ (x : ℂ) := fun x hx => by
        have hmem : (x : ℂ) ∈ K := interior_subset (hK_int x hx)
        have h1 : Tendsto (fun n => f (φ₁ n) (x : ℂ)) atTop (𝓝 (L₁ ⟨(x : ℂ), hmem⟩)) :=
          ((continuous_eval_const (⟨(x : ℂ), hmem⟩ : K)).tendsto L₁).comp hL₁
        have h2 : Tendsto (fun n => f (φ₂ n) (x : ℂ)) atTop (𝓝 (L₂ ⟨(x : ℂ), hmem⟩)) :=
          ((continuous_eval_const (⟨(x : ℂ), hmem⟩ : K)).tendsto L₂).comp hL₂
        have hx_strip : x ∈ Ioo (-2 * a) (β + 2 * a) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have h1' : L₁ ⟨(x : ℂ), hmem⟩ = g_real x := tendsto_nhds_unique h1 ((hf_real x hx_strip).comp hφ₁.tendsto_atTop)
        have h2' : L₂ ⟨(x : ℂ), hmem⟩ = g_real x := tendsto_nhds_unique h2 ((hf_real x hx_strip).comp hφ₂.tendsto_atTop)
        simp only [extL, dif_pos hmem]; rw [h1', h2']
      have hana_diff : AnalyticOnNhd ℂ (fun z => extL L₁ z - extL L₂ z) (interior K) :=
        ((hhol_L hL₁).sub (hhol_L hL₂)).analyticOnNhd isOpen_interior
      set mid : ℝ := β / 2
      have hmid_mem : (mid : ℂ) ∈ interior K := hK_int mid ⟨half_pos hβ, half_lt_self hβ⟩
      have hfreq : ∃ᶠ z in 𝓝[≠] (mid : ℂ), extL L₁ z - extL L₂ z = 0 := by
        rw [Filter.frequently_iff]
        intro V hV
        rcases mem_nhdsWithin.mp hV with ⟨W, hW_open, hmidW, hWV⟩
        rcases Metric.isOpen_iff.mp hW_open (mid : ℂ) hmidW with ⟨δ, hδ, hδball⟩
        set s : ℝ := min (δ / 2) (β / 4)
        have hs : 0 < s := lt_min (half_pos hδ) (by positivity)
        refine ⟨((mid + s : ℝ) : ℂ), hWV ⟨hδball ?_, ?_⟩, ?_⟩
        · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_of_nonneg (show 0 ≤ mid + s - mid by linarith), show mid + s - mid = s by ring]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ)
        · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]; linarith
        · exact sub_eq_zero.mpr (heq_real (mid + s) ⟨by dsimp only [mid]; linarith, by
            have : s ≤ β / 4 := min_le_right _ _; dsimp only [mid]; linarith⟩)
      have hzero_int : ∀ z ∈ interior K, extL L₁ z = extL L₂ z := fun z hz =>
        sub_eq_zero.mp (hana_diff.eqOn_zero_of_preconnected_of_frequently_eq_zero
          (hK_conv.interior).isPreconnected hmid_mem hfreq hz)
      have hK_cl : K ⊆ closure (interior K) := by
        intro z hz
        rw [Metric.mem_closure_iff]
        intro ε hε
        let O : Set ℂ := {w : ℂ | -2 * a + a / ((m : ℝ) + 1) < w.re ∧ w.re < β + 2 * a - a / ((m : ℝ) + 1) ∧ |w.im| < (m : ℝ) + 1}
        have hO_open : IsOpen O := (isOpen_lt continuous_const Complex.continuous_re).inter
          ((isOpen_lt Complex.continuous_re continuous_const).inter
            (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
        have hO_sub : O ⊆ interior K := interior_maximal (fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩) hO_open
        set t : ℝ := min (1 / 2) (ε / (2 * (‖z - (mid : ℂ)‖ + 1)))
        have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
        have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have ham_le : a / ((m : ℝ) + 1) ≤ a := div_le_self ha.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
        refine ⟨(1 - t) • z + t • (mid : ℂ), hO_sub ?_, ?_⟩
        · simp only [O, mem_setOf_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, mul_zero]
          have h1t : 0 < 1 - t := by linarith
          have hz1 : -2 * a + a / ((m : ℝ) + 1) ≤ z.re := hz.1
          have hz2 : z.re ≤ β + 2 * a - a / ((m : ℝ) + 1) := hz.2.1
          have hzim : |z.im| ≤ (m : ℝ) + 1 := hz.2.2
          have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hmid1 : -2 * a + a / ((m : ℝ) + 1) < mid := by dsimp only [mid]; linarith
          have hmid2 : mid < β + 2 * a - a / ((m : ℝ) + 1) := by dsimp only [mid]; linarith
          refine ⟨by nlinarith, by nlinarith, ?_⟩
          rw [abs_mul, abs_of_pos h1t]
          nlinarith
        · rw [Complex.dist_eq, show z - ((1 - t) • z + t • (mid : ℂ)) = t • (z - (mid : ℂ)) by
            simp [Complex.real_smul]; ring, norm_smul, Real.norm_of_nonneg ht0.le]
          calc t * ‖z - (mid : ℂ)‖ ≤ (ε / (2 * (‖z - (mid : ℂ)‖ + 1))) * ‖z - (mid : ℂ)‖ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
            _ < ε := by
                have hpos : 0 < ‖z - (mid : ℂ)‖ + 1 := by positivity
                rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖z - (mid : ℂ)‖ + 1))]
                nlinarith [norm_nonneg (z - (mid : ℂ))]
      ext ⟨z, hz⟩
      have hcont_diff : ContinuousOn (fun w => extL L₁ w - extL L₂ w) K := by
        have hc1 : ContinuousOn (extL L₁) K := by
          rw [continuousOn_iff_continuous_restrict]
          exact L₁.continuous.congr fun w => by simp [extL]
        have hc2 : ContinuousOn (extL L₂) K := by
          rw [continuousOn_iff_continuous_restrict]
          exact L₂.continuous.congr fun w => by simp [extL]
        exact hc1.sub hc2
      have h0 : extL L₁ z - extL L₂ z = 0 := by
        by_contra hne
        rcases mem_closure_iff_seq_limit.mp (hK_cl hz) with ⟨u, hu_int, hu_lim⟩
        have hlim0 : Tendsto (fun n => extL L₁ (u n) - extL L₂ (u n)) atTop (𝓝 (extL L₁ z - extL L₂ z)) :=
          (hcont_diff z hz).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            hu_lim (Eventually.of_forall fun n => interior_subset (hu_int n)))
        have hlim0' : Tendsto (fun n => extL L₁ (u n) - extL L₂ (u n)) atTop (𝓝 0) :=
          tendsto_const_nhds.congr fun n => (sub_eq_zero.mpr (hzero_int (u n) (hu_int n))).symm
        exact hne (tendsto_nhds_unique hlim0 hlim0')
      have h0' := sub_eq_zero.mp h0
      simp only [extL, dif_pos hz] at h0'
      exact h0'
    rcases hA_comp.tendsto_subseq (x := g) (fun k => subset_closure ⟨k, rfl⟩) with ⟨L, _, φ₀, hφ₀, hL₀⟩
    have hg_tendsto : Tendsto g atTop (𝓝 L) := by
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push_neg at hnot
      rcases hnot with ⟨ε, hε, hbad⟩
      have hex : ∀ n : ℕ, ∃ k ≥ n, ε ≤ dist (g k) L := hbad
      let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0)) fun _ prev => Classical.choose (hex (prev + 1))
      have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n =>
        Nat.lt_of_succ_le (Classical.choose_spec (hex (ψ n + 1))).1
      have hψ_far : ∀ n : ℕ, ε ≤ dist (g (ψ n)) L := fun n => by
        cases n with
        | zero => exact (Classical.choose_spec (hex 0)).2
        | succ n => exact (Classical.choose_spec (hex (ψ n + 1))).2
      rcases hA_comp.tendsto_subseq (x := g ∘ ψ) (fun n => subset_closure ⟨ψ n, rfl⟩) with ⟨L', _, τ, hτ, hL'⟩
      have hEq : L' = L := hcluster_uniq (hψ_mono.comp hτ) hφ₀ hL' hL₀
      subst hEq
      have hle : ε ≤ dist L' L' :=
        le_of_tendsto_of_tendsto' tendsto_const_nhds (hL'.dist tendsto_const_nhds) (fun n => hψ_far (τ n))
      rw [dist_self] at hle; linarith
    refine ⟨fun z => if hz : z ∈ K then L ⟨z, hz⟩ else 0, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hg_tendsto.eventually (Metric.ball_mem_nhds L hε)] with k hk z hz
    have hdist : dist (g k ⟨z, hz⟩) (L ⟨z, hz⟩) < ε :=
      lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (f := g k) (g := L) ⟨z, hz⟩) (Metric.mem_ball.mp hk)
    rw [dif_pos hz, dist_comm]; exact hdist
  have hmem_box : ∀ z ∈ arcStrip a β, ∃ m : ℕ, z ∈ interior (stripBox a β m) := by
    intro z hz
    simp only [arcStrip, mem_setOf_eq] at hz
    have hd1 : 0 < z.re + 2 * a := by linarith [hz.1]
    have hd2 : 0 < β + 2 * a - z.re := by linarith [hz.2]
    set δ : ℝ := min (z.re + 2 * a) (β + 2 * a - z.re)
    have hδ : 0 < δ := lt_min hd1 hd2
    rcases exists_nat_gt (max (a / δ) |z.im|) with ⟨m, hm⟩
    have hm1 : a / δ < (m : ℝ) + 1 := lt_of_le_of_lt (le_max_left _ _) (by linarith)
    have hm2 : |z.im| < (m : ℝ) + 1 := lt_of_le_of_lt (le_max_right _ _) (by linarith)
    have ham : a / ((m : ℝ) + 1) < δ := (div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr
      (by rwa [div_lt_iff₀ hδ, mul_comm] at hm1)
    let O : Set ℂ := {w : ℂ | -2 * a + a / ((m : ℝ) + 1) < w.re ∧ w.re < β + 2 * a - a / ((m : ℝ) + 1) ∧ |w.im| < (m : ℝ) + 1}
    have hO_open : IsOpen O := (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
    refine ⟨m, interior_maximal (t := O) (s := stripBox a β m) (fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩) hO_open ?_⟩
    exact ⟨by linarith [min_le_left (z.re + 2 * a) (β + 2 * a - z.re)],
           by linarith [min_le_right (z.re + 2 * a) (β + 2 * a - z.re)], hm2⟩
  let F : ℂ → ℂ := fun z => limUnder atTop (fun k => f k z)
  have hloc : TendstoLocallyUniformlyOn f F atTop (arcStrip a β) := by
    intro u hu x hx
    rcases hmem_box x hx with ⟨m, hxm⟩
    rcases hbox_conv m with ⟨h, hh⟩
    have hF_eq : ∀ y ∈ stripBox a β m, F y = h y := fun y hy => (hh.tendsto_at hy).limUnder_eq
    refine ⟨interior (stripBox a β m), nhdsWithin_le_nhds (isOpen_interior.mem_nhds hxm), ?_⟩
    filter_upwards [hh u hu] with k hk y hy
    rw [hF_eq y (interior_subset hy)]
    exact hk y (interior_subset hy)
  refine ⟨F, hloc.differentiableOn (Eventually.of_forall hf_hol) hU_open, hloc, fun x hx => ?_⟩
  have hx_mem : (x : ℂ) ∈ arcStrip a β := by
    simp only [arcStrip, mem_setOf_eq, Complex.ofReal_re]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact tendsto_nhds_unique (hloc.tendsto_at hx_mem) (hf_real x hx)

/-- First shifted complex arc `S(α) = 2 a + α` on `arcStrip a β`. -/
def arcS (a : ℝ) (α : ℂ) : ℂ := 2 * (a : ℂ) + α

/-- Complementary shifted complex arc `T(α) = 2 a + β - α` on `arcStrip a β`. -/
def arcT (a β : ℝ) (α : ℂ) : ℂ := 2 * (a : ℂ) + (β : ℂ) - α

lemma arcS_re (a : ℝ) (α : ℂ) : (arcS a α).re = 2 * a + α.re := by unfold arcS; simp
lemma arcT_re (a β : ℝ) (α : ℂ) : (arcT a β α).re = 2 * a + β - α.re := by unfold arcT; simp

lemma compact_arcStrip_bounds {a β : ℝ} {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ arcStrip a β) :
    ∃ p M : ℝ, 0 < p ∧ p ≤ M ∧
      ∀ α ∈ K, p ≤ (arcS a α).re ∧ p ≤ (arcT a β α).re ∧ ‖arcS a α‖ ≤ M ∧ ‖arcT a β α‖ ≤ M := by
  by_cases hne : K.Nonempty
  · have hcont_m : ContinuousOn (fun α : ℂ => min (arcS a α).re (arcT a β α).re) K :=
      ((Complex.continuous_re.comp (continuous_const.add continuous_id)).min
        (Complex.continuous_re.comp (continuous_const.sub continuous_id))).continuousOn
    obtain ⟨α₀, hα₀, hmin⟩ := hK.exists_isMinOn hne hcont_m
    set p : ℝ := min (arcS a α₀).re (arcT a β α₀).re
    have hp : 0 < p := by
      have hα := hK_sub hα₀; simp only [arcStrip, mem_setOf_eq] at hα
      exact lt_min (by rw [arcS_re]; linarith [hα.1]) (by rw [arcT_re]; linarith [hα.2])
    have hcont_n : ContinuousOn (fun α : ℂ => max ‖arcS a α‖ ‖arcT a β α‖) K :=
      (((continuous_const.add continuous_id).norm).max ((continuous_const.sub continuous_id).norm)).continuousOn
    obtain ⟨α₁, hα₁, hmax⟩ := hK.exists_isMaxOn hne hcont_n
    set M : ℝ := max p (max ‖arcS a α₁‖ ‖arcT a β α₁‖)
    refine ⟨p, M, hp, le_max_left _ _, fun α hα => ?_⟩
    have hm1 : p ≤ min (arcS a α).re (arcT a β α).re := isMinOn_iff.mp hmin α hα
    have hm2 : max ‖arcS a α‖ ‖arcT a β α‖ ≤ M := (isMaxOn_iff.mp hmax α hα).trans (le_max_right _ _)
    exact ⟨hm1.trans (min_le_left _ _), hm1.trans (min_le_right _ _), (le_max_left _ _).trans hm2, (le_max_right _ _).trans hm2⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
    exact ⟨1, 1, zero_lt_one, le_rfl, fun _ h => False.elim h⟩

lemma norm_cexp_neg_le {z : ℂ} {p E : ℝ} (hz : p ≤ z.re) (hE : 0 ≤ E) :
    ‖Complex.exp (-z * (E : ℂ))‖ ≤ Real.exp (-p * E) := by
  rw [Complex.norm_exp, show (-z * (E : ℂ)).re = -z.re * E by simp]; exact Real.exp_le_exp.mpr (by nlinarith)

lemma exists_upper_bound_of_tendsto {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, u k ≤ M := by
  obtain ⟨B, hB⟩ := hu.isBoundedUnder_le; rw [eventually_map, eventually_atTop] at hB; obtain ⟨N, hN⟩ := hB
  let S_fin := (Finset.range (N + 1)).image u ∪ {max B 0}
  have hne : S_fin.Nonempty := ⟨max B 0, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  refine ⟨S_fin.max' hne, (le_max_right B 0).trans (Finset.le_max' _ _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))), fun k => ?_⟩
  by_cases hk : k ≤ N
  · exact Finset.le_max' _ _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩))
  · exact ((hN k (le_of_not_ge hk)).trans (le_max_left _ _)).trans (Finset.le_max' _ _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))

lemma tendstoUniformlyOn_mul_compact {K : Set ℂ} (hK : IsCompact K)
    {f g : ℕ → ℂ → ℂ} {F G : ℂ → ℂ} (hF : ContinuousOn F K) (hG : ContinuousOn G K)
    (hf : TendstoUniformlyOn f F atTop K) (hg : TendstoUniformlyOn g G atTop K) :
    TendstoUniformlyOn (fun k α => f k α * g k α) (fun α => F α * G α) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at hf hg ⊢
  obtain ⟨MF, hMF⟩ := hK.exists_bound_of_continuousOn hF; obtain ⟨MG, hMG⟩ := hK.exists_bound_of_continuousOn hG
  intro ε hε; set δ₁ := ε / (2 * (max MG (0 : ℝ) + 2)); set δ₂ := ε / (2 * (max MF (0 : ℝ) + 1))
  filter_upwards [hf δ₁ (by positivity), hg δ₂ (by positivity), hg 1 zero_lt_one] with k hkf hkg hkg1 α hα
  rw [dist_eq_norm, show F α * G α - f k α * g k α = F α * (G α - g k α) + (F α - f k α) * g k α by ring]
  have hdf : ‖F α - f k α‖ < δ₁ := by simpa [dist_eq_norm] using hkf α hα
  have hdg : ‖G α - g k α‖ < δ₂ := by simpa [dist_eq_norm] using hkg α hα
  have hgk_le : ‖g k α‖ ≤ max MG (0 : ℝ) + 1 := by
    have h1 := hkg1 α hα; rw [dist_eq_norm, norm_sub_rev] at h1
    linarith [norm_sub_norm_le (g k α) (G α), (hMG α hα).trans (le_max_left MG (0 : ℝ))]
  have ht1 : ‖F α * (G α - g k α)‖ < ε / 2 := by
    rw [norm_mul]
    calc ‖F α‖ * ‖G α - g k α‖ ≤ max MF (0 : ℝ) * ‖G α - g k α‖ :=
          mul_le_mul_of_nonneg_right ((hMF α hα).trans (le_max_left MF (0 : ℝ))) (norm_nonneg _)
      _ < (max MF (0 : ℝ) + 1) * δ₂ := by nlinarith [show 0 < δ₂ by positivity, le_max_right MF (0 : ℝ)]
      _ = ε / 2 := by dsimp only [δ₂]; field_simp [show (max MF (0 : ℝ) + 1) ≠ 0 by positivity]
  have ht2 : ‖(F α - f k α) * g k α‖ < ε / 2 := by
    rw [norm_mul]
    calc ‖F α - f k α‖ * ‖g k α‖ ≤ ‖F α - f k α‖ * (max MG (0 : ℝ) + 2) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < δ₁ * (max MG (0 : ℝ) + 2) := mul_lt_mul_of_pos_right hdf (by linarith [le_max_right MG (0 : ℝ)])
      _ = ε / 2 := by dsimp only [δ₁]; field_simp [show (max MG (0 : ℝ) + 2) ≠ 0 by linarith [le_max_right MG (0 : ℝ)]]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Passes locally uniform convergence on `arcStrip a β` through the literal `doubleCapIntegral`. -/
theorem doubleCapIntegral_tendsto_of_tendstoLocallyUniformlyOn {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (t : ℝ)
    {J_k F_k : ℕ → ℂ → ℂ → ℂ} {J_lim F_lim : ℂ → ℂ}
    (hJ_cont : ∀ k, ContinuousOn (fun α => J_k k (arcS a α) (arcT a β α)) (arcStrip a β))
    (hF_cont : ∀ k, ContinuousOn (fun α => F_k k (arcS a α) (arcT a β α)) (arcStrip a β))
    (hJ_lim_c : ContinuousOn J_lim (arcStrip a β)) (hF_lim_c : ContinuousOn F_lim (arcStrip a β))
    (hJ_loc : TendstoLocallyUniformlyOn (fun k α => J_k k (arcS a α) (arcT a β α)) J_lim atTop (arcStrip a β))
    (hF_loc : TendstoLocallyUniformlyOn (fun k α => F_k k (arcS a α) (arcT a β α)) F_lim atTop (arcStrip a β)) :
    Tendsto (fun k => doubleCapIntegral (realTimeZ β t) (β : ℂ) (a : ℂ) (a : ℂ) (J_k k) (F_k k)) atTop
      (𝓝 (doubleCapIntegral (realTimeZ β t) (β : ℂ) (a : ℂ) (a : ℂ)
        (fun S _ => J_lim (S - 2 * (a : ℂ))) (fun S _ => F_lim (S - 2 * (a : ℂ))))) := by
  set z : ℂ := realTimeZ β t
  have hz_mem : z ∈ arcStrip a β ∧ (β : ℂ) - z ∈ arcStrip a β := by
    have ht_mem : (t : ℂ) ∈ timeStrip a β := by simp [timeStrip]; positivity
    simpa [z, complexTimeZ_ofReal] using complexTimeZ_mem_arcStrip ht_mem
  let φ : ℝ × ℝ → ℂ := fun p => capAlpha z (β : ℂ) p.1 p.2
  have hφ_cont : Continuous φ := ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul continuous_const).add
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).mul continuous_const)
  have hφ_mem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, φ p ∈ arcStrip a β := fun p hp =>
    capAlpha_mem_arcStrip ha hβ hz_mem.1 hz_mem.2 hp.1 hp.2
  set K_cap : Set ℂ := φ '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K_cap := (isCompact_Icc.prod isCompact_Icc).image hφ_cont
  have hK_sub : K_cap ⊆ arcStrip a β := by rintro _ ⟨p, hp, rfl⟩; exact hφ_mem p hp
  have hprod_unif := tendstoUniformlyOn_mul_compact hK_comp (hJ_lim_c.mono hK_sub) (hF_lim_c.mono hK_sub)
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK_comp).mp (hJ_loc.mono hK_sub))
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK_comp).mp (hF_loc.mono hK_sub))
  unfold doubleCapIntegral; refine Tendsto.const_mul _ ?_
  rw [Metric.tendsto_atTop]; rw [Metric.tendstoUniformlyOn_iff] at hprod_unif
  intro ε hε; obtain ⟨N, hN⟩ := eventually_atTop.mp (hprod_unif (ε / 2) (half_pos hε))
  refine ⟨N, fun k hk => ?_⟩; rw [dist_eq_norm]
  have hpt : ∀ u v : ℝ, 2 * (a : ℂ) + capAlpha z (β : ℂ) u v = arcS a (φ (u, v)) ∧
      2 * (a : ℂ) + capAlphaPrime z (β : ℂ) u v = arcT a β (φ (u, v)) ∧
      arcS a (φ (u, v)) - 2 * (a : ℂ) = φ (u, v) := fun u v =>
    ⟨rfl, by unfold arcT φ capAlphaPrime; ring, by unfold arcS; ring⟩
  have hint_out : ∀ {g : ℝ × ℝ → ℂ}, ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) →
      IntervalIntegrable (fun u => ∫ v in (0 : ℝ)..1, g (u, v)) volume 0 1 := fun {g} hg => by
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
    exact ((continuousOn_of_dominated (μ := volume.restrict (Ioc 0 1)) (bound := fun _ => B)
      (fun u hu => ((hg.comp (continuousOn_const.prodMk continuousOn_id) fun v hv => ⟨hu, hv⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (fun u hu => (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv => hB (u, v) ⟨hu, Ioc_subset_Icc_self hv⟩))
      (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv =>
        hg.comp (continuousOn_id.prodMk continuousOn_const) fun u hu => ⟨hu, Ioc_subset_Icc_self hv⟩))).congr
      fun _ _ => intervalIntegral.integral_of_le zero_le_one).intervalIntegrable_of_Icc zero_le_one
  have hcA : ContinuousOn (fun p : ℝ × ℝ => J_k k (arcS a (φ p)) (arcT a β (φ p)) * F_k k (arcS a (φ p)) (arcT a β (φ p))) (Icc 0 1 ×ˢ Icc 0 1) :=
    ((hJ_cont k).mul (hF_cont k)).comp hφ_cont.continuousOn hφ_mem
  have hcB : ContinuousOn (fun p : ℝ × ℝ => J_lim (φ p) * F_lim (φ p)) (Icc 0 1 ×ˢ Icc 0 1) :=
    (hJ_lim_c.mul hF_lim_c).comp hφ_cont.continuousOn hφ_mem
  simp_rw [fun u v => (hpt u v).1, fun u v => (hpt u v).2.1, fun u v => (hpt u v).2.2]
  rw [← intervalIntegral.integral_sub (hint_out hcA) (hint_out hcB)]
  have hrew : (∫ u in (0 : ℝ)..1, (∫ v in (0 : ℝ)..1, J_k k (arcS a (φ (u, v))) (arcT a β (φ (u, v))) * F_k k (arcS a (φ (u, v))) (arcT a β (φ (u, v)))) -
      ∫ v in (0 : ℝ)..1, J_lim (φ (u, v)) * F_lim (φ (u, v))) =
    ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (J_k k (arcS a (φ (u, v))) (arcT a β (φ (u, v))) * F_k k (arcS a (φ (u, v))) (arcT a β (φ (u, v))) -
      J_lim (φ (u, v)) * F_lim (φ (u, v))) :=
    intervalIntegral.integral_congr fun u hu => by
      rw [Set.uIcc_of_le zero_le_one] at hu
      exact (intervalIntegral.integral_sub ((hcA.comp (continuousOn_const.prodMk continuousOn_id) fun v hv => ⟨hu, hv⟩).intervalIntegrable_of_Icc zero_le_one)
        ((hcB.comp (continuousOn_const.prodMk continuousOn_id) fun v hv => ⟨hu, hv⟩).intervalIntegrable_of_Icc zero_le_one)).symm
  rw [hrew]
  have hle_out := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := ε / 2) fun u hu => by
    rw [Set.uIoc_of_le zero_le_one] at hu
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := ε / 2) fun v hv => by
      rw [Set.uIoc_of_le zero_le_one] at hv
      have hd := hN k hk (φ (u, v)) ⟨(u, v), ⟨Ioc_subset_Icc_self hu, Ioc_subset_Icc_self hv⟩, rfl⟩
      rw [dist_eq_norm, norm_sub_rev] at hd; exact hd.le
  have hle_out' : ‖∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      (J_k k (arcS a (φ (u, v))) (arcT a β (φ (u, v))) * F_k k (arcS a (φ (u, v))) (arcT a β (φ (u, v))) -
       J_lim (φ (u, v)) * F_lim (φ (u, v)))‖ ≤ ε / 2 := by simpa using hle_out
  linarith

end CauchyAndVitali

end SixBirdsBH.Replica.Gravitational.ReplicaDirac
