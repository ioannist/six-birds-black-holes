import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The slow and fast comparison for the selected forming ray. Both
trials retain one source clock and lapse. The radial delay estimate
uses the original linear-mass annulus. -/

open Set
open scoped NNReal

namespace SixBirdsBH.Singularity

/-- A monotone ray cannot cross the full linear annulus when its
maximum displacement during the available advance is too small. -/
theorem forming_slow_trial_before_annulus_exit {initial mark inner outer speed : ℝ}
    (ht : initial ≤ mark) (hSpeed : 0 ≤ speed)
    {ray : ℝ → ℝ} (hCont : ContinuousOn ray (Icc initial mark))
    (hDiff : Differentiable ℝ ray) (hMono : MonotoneOn ray (Icc initial mark))
    (hStart : ray initial ≤ inner) (hDelay : speed*(mark-initial) < outer-inner)
    (hAnnulus : ∀ v ∈ Icc initial mark, ray v ∈ Icc inner outer → deriv ray v ≤ speed) :
    ray mark < outer := by
  by_contra! hOuter
  have hr : inner < outer := by nlinarith only [hDelay, mul_nonneg hSpeed (sub_nonneg.mpr ht)]
  obtain ⟨v₁, hv₁, hr₁⟩ := intermediate_value_Icc ht hCont ⟨hStart, hr.le.trans hOuter⟩
  obtain ⟨v₂, hv₂, hr₂⟩ := intermediate_value_Icc ht hCont ⟨hStart.trans hr.le, hOuter⟩
  have hv : v₁ ≤ v₂ := by
    by_contra! h
    have hm := hMono hv₂ hv₁ h.le
    rw [hr₁, hr₂] at hm
    exact hr.not_ge hm
  have hs : Icc v₁ v₂ ⊆ Icc initial mark := Icc_subset_Icc hv₁.1 hv₂.2
  have hf : ray v₂ - ray v₁ ≤ speed*(v₂-v₁) := by
    apply (convex_Icc v₁ v₂).image_sub_le_mul_sub_of_deriv_le
      hDiff.continuous.continuousOn hDiff.differentiableOn _ v₁ ⟨le_rfl, hv⟩ v₂ ⟨hv, le_rfl⟩ hv
    intro v h
    have hvMem : v ∈ Icc v₁ v₂ := interior_subset h
    apply hAnnulus v (hs hvMem)
    exact ⟨hr₁ ▸ hMono hv₁ (hs hvMem) hvMem.1, hr₂ ▸ hMono (hs hvMem) hv₂ hvMem.2⟩
  rw [hr₁, hr₂] at hf
  exact (not_le_of_gt hDelay) (hf.trans (mul_le_mul_of_nonneg_left (by linarith [hv₁.1, hv₂.2]) hSpeed))

private theorem forming_reaches_cut {initial stop cut speed : ℝ} (ht : initial ≤ stop)
    {ray : ℝ → ℝ} (hDiff : Differentiable ℝ ray) (hMono : MonotoneOn ray (Icc initial stop))
    (hStart : ray initial ≤ cut) (hBudget : cut-ray initial ≤ speed*(stop-initial))
    (hBefore : ∀ v ∈ Icc initial stop, ray v < cut → speed ≤ deriv ray v) :
    ∃ v ∈ Icc initial stop, ray v = cut := by
  have hend : cut ≤ ray stop := by
    by_contra! h
    have hTravel : speed*(stop-initial) ≤ ray stop-ray initial := by
      apply (convex_Icc initial stop).mul_sub_le_image_sub_of_le_deriv
        hDiff.continuous.continuousOn hDiff.differentiableOn _ initial ⟨le_rfl, ht⟩ stop ⟨ht, le_rfl⟩ ht
      intro v hv
      have hv' : v ∈ Icc initial stop := interior_subset hv
      exact hBefore v hv' ((hMono hv' ⟨ht, le_rfl⟩ hv'.2).trans_lt h)
    linarith only [hTravel, hBudget, h]
  exact intermediate_value_Icc ht hDiff.continuous.continuousOn ⟨hStart, hend⟩

/-- The fast ray reaches the edge of the repaired core and then the
outer comparison radius. The two travel costs are charged separately
to the same ray. -/
theorem forming_fast_trial_reaches_comparison {initial mark inner outer innerSpeed outerSpeed : ℝ}
    (hInnerSpeed : 0 < innerSpeed) (hOuterSpeed : 0 < outerSpeed) (hRadii : 0 ≤ inner ∧ inner ≤ outer)
    {ray : ℝ → ℝ} (hDiff : Differentiable ℝ ray) (hMono : MonotoneOn ray (Icc initial mark))
    (hStart : ray initial = 0)
    (hBudget : initial + inner/innerSpeed + (outer-inner)/outerSpeed ≤ mark)
    (hInner : ∀ v ∈ Icc initial mark, ray v < inner → innerSpeed ≤ deriv ray v)
    (hOuter : ∀ v ∈ Icc initial mark, ray v ∈ Ico inner outer → outerSpeed ≤ deriv ray v) :
    ∃ v ∈ Icc initial mark, ray v = outer ∧ v ≤ initial+inner/innerSpeed+(outer-inner)/outerSpeed := by
  let t₁ := initial + inner/innerSpeed
  let t₂ := t₁ + (outer-inner)/outerSpeed
  have h₀₁ : initial ≤ t₁ := le_add_of_nonneg_right (div_nonneg hRadii.1 hInnerSpeed.le)
  have h₁₂ : t₁ ≤ t₂ := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hRadii.2) hOuterSpeed.le)
  have h₂ : t₂ ≤ mark := hBudget
  have hs₁ : Icc initial t₁ ⊆ Icc initial mark := Icc_subset_Icc_right (h₁₂.trans h₂)
  have hBudget₁ : inner-ray initial ≤ innerSpeed*(t₁-initial) := by
    rw [hStart, sub_zero, show t₁-initial = inner/innerSpeed by dsimp [t₁]; ring]
    rw [mul_div_cancel₀ _ hInnerSpeed.ne']
  obtain ⟨v₁, hv₁, hr₁⟩ := forming_reaches_cut h₀₁ hDiff (hMono.mono hs₁)
    (hStart ▸ hRadii.1) hBudget₁ (fun v hv => hInner v (hs₁ hv))
  have hs₂ : Icc v₁ t₂ ⊆ Icc initial mark := Icc_subset_Icc hv₁.1 h₂
  have hBudget₂ : outer-ray v₁ ≤ outerSpeed*(t₂-v₁) := by
    rw [hr₁, mul_comm outerSpeed]
    apply (div_le_iff₀ hOuterSpeed).1
    dsimp only [t₂]
    linarith only [hv₁.2]
  obtain ⟨v₂, hv₂, hr₂⟩ := forming_reaches_cut (hv₁.2.trans h₁₂) hDiff (hMono.mono hs₂)
    (hr₁ ▸ hRadii.2) hBudget₂ (fun v hv h => hOuter v (hs₂ hv) ⟨by
      rw [← hr₁]
      exact hMono (hs₁ hv₁) (hs₂ hv) hv.1, h⟩)
  exact ⟨v₂, hs₂ hv₂, hr₂, hv₂.2⟩

/-- The outer fast comparison is stable under the exact vector-field
perturbation from moving the fixed compact mass into the core. A
strict baseline overshoot is preserved if it exceeds the bound. -/
theorem forming_fast_trial_preserves_overshoot {a b initialError velocityError : ℝ} {K : ℝ≥0}
    {ray baseline velocity : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {domain : ℝ → Set ℝ}
    (hab : a ≤ b) (hRay : ContinuousOn ray (Icc a b))
    (hBaseline : ContinuousOn baseline (Icc a b))
    (hRayDeriv : ∀ t ∈ Ico a b, HasDerivAt ray (velocity t) t)
    (hBaselineDeriv : ∀ t ∈ Ico a b, HasDerivAt baseline (G t (baseline t)) t)
    (hLipschitz : ∀ t ∈ Ico a b, LipschitzOnWith K (G t) (domain t))
    (hDomain : ∀ t ∈ Ico a b, ray t ∈ domain t ∧ baseline t ∈ domain t)
    (hInitial : dist (ray a) (baseline a) ≤ initialError)
    (hVelocity : ∀ t ∈ Ico a b, dist (velocity t) (G t (ray t)) ≤ velocityError)
    (hBaselineMargin : 2 + gronwallBound initialError K velocityError (b-a) < baseline b) :
    2 < ray b := by
  have hCompare := dist_le_of_approx_trajectories_ODE_of_mem hLipschitz hRay
    (fun t ht => (hRayDeriv t ht).hasDerivWithinAt) hVelocity (fun t ht => (hDomain t ht).1)
    hBaseline (fun t ht => (hBaselineDeriv t ht).hasDerivWithinAt)
    (εg := 0) (fun _ _ => by simp) (fun t ht => (hDomain t ht).2) hInitial b ⟨hab, le_rfl⟩
  rw [add_zero, Real.dist_eq] at hCompare
  linarith only [(abs_le.mp hCompare).1, hBaselineMargin]

/-- The diffuse-only ray overshoots the total-mass radius if its
pre-front landing is close enough to two. The initial pulse window
uses only the actual mass cap, not a change to the forming law. -/
theorem forming_diffuse_baseline_overshoot {start width mark Bmin stock : ℝ}
    (hWidth : 0 < width) (hAfter : start+width ≤ mark) (hBmin : 0 < Bmin)
    {ray : ℝ → ℝ} {B mass : ℝ → ℝ → ℝ} (hDiff : Differentiable ℝ ray)
    (hMono : MonotoneOn ray (Icc start mark)) (hStart : 3/2 ≤ ray start)
    (hMargin : 2*(1+stock) < ray start+Bmin*width/8)
    (hLapse : ∀ v ∈ Icc start (start+width), Bmin ≤ B v (ray v))
    (hMass : ∀ v ∈ Icc start (start+width), mass v (ray v) ≤ 9/16)
    (hRay : ∀ v ∈ Icc start (start+width),
        deriv ray v = B v (ray v)/2*(1-2*mass v (ray v)/ray v)) :
    2*(1+stock) < ray mark := by
  have hStartEnd : start ≤ start+width := by linarith
  have hStartMark := hStartEnd.trans hAfter
  have hSpeed (v : ℝ) (hv : v ∈ Icc start (start+width)) : Bmin/8 ≤ deriv ray v := by
    have hr : 3/2 ≤ ray v := hStart.trans
      (hMono ⟨le_rfl, hStartMark⟩ ⟨hv.1, hv.2.trans hAfter⟩ hv.1)
    have hrPos : 0 < ray v := by linarith
    have hC : 1/4 ≤ 1-2*mass v (ray v)/ray v := by
      have h := (div_le_iff₀ hrPos).2 (show 2*mass v (ray v) ≤ (3/4)*ray v by
        linarith only [hMass v hv, hr])
      linarith only [h]
    rw [hRay v hv]
    have hB := hLapse v hv
    have hPrice : Bmin/2*(1/4) ≤ B v (ray v)/2*(1-2*mass v (ray v)/ray v) :=
      mul_le_mul (by linarith only [hB]) hC (by norm_num) (by linarith only [hB, hBmin])
    linarith only [hPrice]
  have hTravel : (Bmin/8)*((start+width)-start) ≤ ray (start+width)-ray start :=
    (convex_Icc start (start+width)).mul_sub_le_image_sub_of_le_deriv
      hDiff.continuous.continuousOn hDiff.differentiableOn (fun v hv => hSpeed v (interior_subset hv))
      start ⟨le_rfl,hStartEnd⟩ (start+width) ⟨hStartEnd,le_rfl⟩ hStartEnd
  have hLate := hMono ⟨hStartEnd,hAfter⟩ ⟨hStartMark,le_rfl⟩ hAfter
  linarith only [hTravel, hLate, hMargin]

/-- On the fixed finite launch chart, the endpoint of the forming ray
depends continuously on its core tuning. The spatial Lipschitz bound
and the tuning perturbation are charged on the same radial tube. -/
theorem forming_ray_arrival_continuous {start mark parameterRate : ℝ} {K : ℝ≥0}
    {parameters : Set ℝ} {ray : ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    {tube : ℝ → Set ℝ} (ht : start ≤ mark)
    (hRay : ∀ d ∈ parameters, ContinuousOn (ray d) (Icc start mark))
    (hDerivative : ∀ d ∈ parameters, ∀ t ∈ Ico start mark, HasDerivAt (ray d) (G d t (ray d t)) t)
    (hLipschitz : ∀ d ∈ parameters, ∀ t ∈ Ico start mark, LipschitzOnWith K (G d t) (tube t))
    (hTube : ∀ d ∈ parameters, ∀ t ∈ Ico start mark, ray d t ∈ tube t)
    (hInitial : ∀ d ∈ parameters, ray d start = 0)
    (hParameter : ∀ d₁ ∈ parameters, ∀ d₂ ∈ parameters, ∀ t ∈ Ico start mark, ∀ r ∈ tube t,
      dist (G d₁ t r) (G d₂ t r) ≤ parameterRate*dist d₁ d₂) :
    ContinuousOn (fun d => ray d mark) parameters := by
  let bound := gronwallBound 0 K parameterRate (mark-start)
  have hLip : LipschitzOnWith (Real.toNNReal bound) (fun d => ray d mark) parameters := by
    apply LipschitzOnWith.of_dist_le_mul
    intro d₁ hd₁ d₂ hd₂
    have h := dist_le_of_approx_trajectories_ODE_of_mem
      (hLipschitz d₂ hd₂) (hRay d₁ hd₁)
      (fun t ht => (hDerivative d₁ hd₁ t ht).hasDerivWithinAt)
      (fun t ht => hParameter d₁ hd₁ d₂ hd₂ t ht _ (hTube d₁ hd₁ t ht))
      (hTube d₁ hd₁) (hRay d₂ hd₂)
      (fun t ht => (hDerivative d₂ hd₂ t ht).hasDerivWithinAt)
      (εg := 0) (fun _ _ => by simp) (hTube d₂ hd₂)
      (δ := 0) (by rw [hInitial d₁ hd₁, hInitial d₂ hd₂, dist_self]) mark ⟨ht, le_rfl⟩
    rw [add_zero] at h
    have hScaled :
        gronwallBound 0 K (parameterRate*dist d₁ d₂) (mark-start) = bound*dist d₁ d₂ := by
      dsimp only [bound]
      unfold gronwallBound
      split_ifs <;> ring
    rw [hScaled] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal bound) dist_nonneg)
  exact hLip.continuousOn

/-- The two strict arrival bounds select one interior parameter
on the original launch clock. The same lapse is evaluated at the
actual end radius for every trial. -/
theorem forming_tuned_anchor_exists {slow fast : ℝ} (hOrder : slow ≤ fast)
    {arrival lapse : ℝ → ℝ} (hArrival : ContinuousOn arrival (Icc slow fast))
    (hLapse : Continuous lapse)
    (hSlow : arrival slow < 2*lapse (arrival slow)) (hFast : 2 < arrival fast)
    (hFastLapse : lapse (arrival fast) ≤ 1) :
    ∃ delta ∈ Ioo slow fast, arrival delta = 2*lapse (arrival delta) := by
  let residual := fun delta => arrival delta - 2*lapse (arrival delta)
  have hCont : ContinuousOn residual (Icc slow fast) :=
    hArrival.sub (continuousOn_const.mul (hLapse.comp_continuousOn hArrival))
  have hs : residual slow < 0 := by dsimp [residual]; linarith only [hSlow]
  have hf : 0 < residual fast := by dsimp [residual]; linarith only [hFast, hFastLapse]
  obtain ⟨d, hd, he⟩ := intermediate_value_Icc hOrder hCont ⟨hs.le, hf.le⟩
  refine ⟨d, ⟨?_, ?_⟩, ?_⟩
  · exact lt_of_le_of_ne hd.1 (fun h => by subst d; linarith only [he, hs])
  · exact lt_of_le_of_ne hd.2 (fun h => by subst d; linarith only [he, hf])
  · dsimp [residual] at he
    linarith only [he]

#print axioms forming_slow_trial_before_annulus_exit
#print axioms forming_fast_trial_reaches_comparison
#print axioms forming_fast_trial_preserves_overshoot
#print axioms forming_diffuse_baseline_overshoot
#print axioms forming_ray_arrival_continuous
#print axioms forming_tuned_anchor_exists

end SixBirdsBH.Singularity
