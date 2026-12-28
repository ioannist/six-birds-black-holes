import Mathlib.Analysis.ODE.PicardLindelof
import SixBirdsBH.Singularity.FormingRayBracket

/-! The finite forming chart needs every trial of the held launch,
not only its slow and fast members. A bounded extension of the radial
velocity lets the existing ODE library construct the trajectories
together. The extent estimate puts them back in the original chart. -/

open Set Metric Topology
open scoped NNReal

namespace SixBirdsBH.Singularity

private theorem bounded_radial_launch {start mark : ℝ} {speed K : ℝ≥0}
    (ht : start ≤ mark) {G : ℝ → ℝ → ℝ}
    (hCont : ContinuousOn (Function.uncurry G) (Icc start mark ×ˢ Icc 0 (speed*(mark-start))))
    (hLip : ∀ t ∈ Icc start mark, LipschitzOnWith K (G t) (Icc 0 (speed*(mark-start))))
    (hRange : ∀ t ∈ Icc start mark, ∀ r ∈ Icc 0 (speed*(mark-start)), G t r ∈ Icc 0 (speed : ℝ)) :
    ∃ ray : ℝ → ℝ, ray start = 0 ∧ MonotoneOn ray (Icc start mark) ∧
      ∀ t ∈ Icc start mark, ray t ∈ Icc 0 (speed*(t-start)) ∧ HasDerivAt ray (G t (ray t)) t := by
  let radius : ℝ := speed*(mark-start)
  have hr : 0 ≤ radius := mul_nonneg speed.coe_nonneg (sub_nonneg.mpr ht)
  let ct (t : ℝ) : ℝ := projIcc start mark ht t
  let cr (r : ℝ) : ℝ := projIcc 0 radius hr r
  let bounded := fun t r => G (ct t) (cr r)
  have hCt (t : ℝ) : ct t ∈ Icc start mark := (projIcc start mark ht t).property
  have hCr (r : ℝ) : cr r ∈ Icc 0 radius := (projIcc 0 radius hr r).property
  have hBound (t r : ℝ) : bounded t r ∈ Icc 0 (speed : ℝ) := hRange _ (hCt t) _ (hCr r)
  let launch : Icc (start-1) (mark+1) := ⟨start, by constructor <;> linarith⟩
  let ballRadius : ℝ≥0 := speed * ⟨mark-start+1, by linarith⟩
  have hp : IsPicardLindelof bounded launch (0 : ℝ) ballRadius 0 speed K := by
    constructor
    · intro t _
      apply LipschitzOnWith.of_dist_le_mul
      intro r _ s _
      calc dist (bounded t r) (bounded t s) ≤ K * dist (cr r) (cr s) :=
          (hLip _ (hCt t)).dist_le_mul _ (hCr r) _ (hCr s)
        _ ≤ K * dist r s := mul_le_mul_of_nonneg_left
          (by simpa only [NNReal.coe_one, one_mul] using
            (LipschitzWith.projIcc hr).dist_le_mul r s) K.coe_nonneg
    · intro r _
      have hSlice : ContinuousOn (fun t => G t (cr r)) (Icc start mark) :=
        hCont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun t ht => ⟨ht, hCr r⟩)
      exact hSlice.comp continuous_projIcc.subtype_val.continuousOn (fun t _ => hCt t)
    · intro t _ r _
      rw [Real.norm_eq_abs, abs_of_nonneg (hBound t r).1]
      exact (hBound t r).2
    · change speed * max (mark+1-start) (start-(start-1)) ≤
        (speed : ℝ)*(mark-start+1) - 0
      rw [sub_zero, max_eq_left (by linarith)]
      ring_nf
      exact le_rfl
  obtain ⟨ray, hzero, hDerivOn⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hd (t : ℝ) (hs : t ∈ Icc start mark) : HasDerivAt ray (bounded t (ray t)) t := by
    have hInner : t ∈ Ioo (start-1) (mark+1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact (hDerivOn t (Ioo_subset_Icc_self hInner)).hasDerivAt (Icc_mem_nhds hInner.1 hInner.2)
  have hRC : ContinuousOn ray (Icc start mark) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hRD : DifferentiableOn ℝ ray (interior (Icc start mark)) := fun t ht =>
    (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hMono : MonotoneOn ray (Icc start mark) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hRC
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t _ => (hBound t (ray t)).1)
  refine ⟨ray, hzero, hMono, fun t ht => ?_⟩
  have hstart : start ∈ Icc start mark := ⟨le_rfl, ‹start ≤ mark›⟩
  have h0 : 0 ≤ ray t := hzero ▸ hMono hstart ht ht.1
  have hUpper := (convex_Icc start mark).image_sub_le_mul_sub_of_deriv_le hRC hRD
    (C := (speed : ℝ)) (fun s hs => by
      rw [(hd s (interior_subset hs)).deriv]
      exact (hBound s (ray s)).2) start hstart t ht ht.1
  rw [hzero, sub_zero] at hUpper
  have hRayMem : ray t ∈ Icc 0 radius := ⟨h0,
    hUpper.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) speed.coe_nonneg)⟩
  have hActual := hd t ht
  change HasDerivAt ray (G (ct t) (cr (ray t))) t at hActual
  have hIdT : ct t = t := congrArg Subtype.val (projIcc_of_mem ‹start ≤ mark› ht)
  have hIdR : cr (ray t) = ray t := congrArg Subtype.val (projIcc_of_mem hr hRayMem)
  rw [hIdT, hIdR] at hActual
  exact ⟨⟨h0,hUpper⟩, hActual⟩

/-- Every trial of the forming-core tuning uses the same finite
advance and radial chart. Its held-clock arrival depends continuously
on the tuning parameter on the whole interval of trials. -/
theorem forming_joint_ray_family {start mark parameterRate : ℝ} {speed K : ℝ≥0}
    {parameters : Set ℝ} {G : ℝ → ℝ → ℝ → ℝ} (ht : start ≤ mark)
    (hCont : ∀ d ∈ parameters,
      ContinuousOn (Function.uncurry (G d)) (Icc start mark ×ˢ Icc 0 (speed*(mark-start))))
    (hLip : ∀ d ∈ parameters, ∀ t ∈ Icc start mark,
      LipschitzOnWith K (G d t) (Icc 0 (speed*(mark-start))))
    (hRange : ∀ d ∈ parameters, ∀ t ∈ Icc start mark, ∀ r ∈ Icc 0 (speed*(mark-start)),
      G d t r ∈ Icc 0 (speed : ℝ))
    (hParameter : ∀ d₁ ∈ parameters, ∀ d₂ ∈ parameters, ∀ t ∈ Icc start mark,
      ∀ r ∈ Icc 0 (speed*(mark-start)), dist (G d₁ t r) (G d₂ t r) ≤ parameterRate*dist d₁ d₂) :
    ∃ ray : ℝ → ℝ → ℝ,
      (∀ d ∈ parameters, ray d start = 0 ∧ MonotoneOn (ray d) (Icc start mark) ∧
        ∀ t ∈ Icc start mark, ray d t ∈ Icc 0 (speed*(t-start)) ∧
          HasDerivAt (ray d) (G d t (ray d t)) t) ∧
      ContinuousOn (fun d => ray d mark) parameters := by
  classical
  have hSome (d : ℝ) (hd : d ∈ parameters) :=
    bounded_radial_launch ht (hCont d hd) (hLip d hd) (hRange d hd)
  let ray := fun d => if hd : d ∈ parameters then (hSome d hd).choose else fun _ => 0
  have hActual (d : ℝ) (hd : d ∈ parameters) :
      ray d start = 0 ∧ MonotoneOn (ray d) (Icc start mark) ∧
        ∀ t ∈ Icc start mark, ray d t ∈ Icc 0 (speed*(t-start)) ∧
          HasDerivAt (ray d) (G d t (ray d t)) t := by
    have hEq : ray d = (hSome d hd).choose := dif_pos hd
    rw [hEq]
    exact (hSome d hd).choose_spec
  refine ⟨ray, hActual, forming_ray_arrival_continuous (K := K) (tube := fun _ => Icc 0 (speed*(mark-start)))
    ht ?_ ?_ ?_ ?_ ?_ (fun d hd e he t ht' => hParameter d hd e he t (Ico_subset_Icc_self ht'))⟩
  · intro d hd t ht'
    exact ((hActual d hd).2.2 t ht').2.continuousAt.continuousWithinAt
  · intro d hd t ht'
    exact ((hActual d hd).2.2 t (Ico_subset_Icc_self ht')).2
  · exact fun d hd t ht' => hLip d hd t (Ico_subset_Icc_self ht')
  · intro d hd t ht'
    have hs := ((hActual d hd).2.2 t (Ico_subset_Icc_self ht')).1
    exact ⟨hs.1, hs.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht'.2.le _) speed.coe_nonneg)⟩
  · exact fun d hd => (hActual d hd).1

/-- The BA.2 family is affine in the core parameter. Continuity of
its slope and of its radial derivative on the held chart supplies
both uniform constants needed by the ray construction. -/
theorem forming_affine_ray_family {start mark slow fast : ℝ} {speed : ℝ≥0}
    {G radial : ℝ → ℝ → ℝ → ℝ} {base slope : ℝ × ℝ → ℝ}
    (ht : start ≤ mark)
    (hBase : ContinuousOn base (Icc start mark ×ˢ Icc 0 (speed * (mark - start))))
    (hSlope : ContinuousOn slope (Icc start mark ×ˢ Icc 0 (speed * (mark - start))))
    (hRadial : ContinuousOn (fun p : ℝ × ℝ × ℝ => radial p.1 p.2.1 p.2.2)
      (Icc slow fast ×ˢ (Icc start mark ×ˢ Icc 0 (speed * (mark - start)))))
    (hDeriv : ∀ d ∈ Icc slow fast, ∀ t ∈ Icc start mark,
      ∀ r ∈ Icc 0 (speed * (mark - start)),
        HasDerivWithinAt (G d t) (radial d t r) (Icc 0 (speed * (mark - start))) r)
    (hAffine : ∀ d ∈ Icc slow fast, ∀ t ∈ Icc start mark,
      ∀ r ∈ Icc 0 (speed * (mark - start)), G d t r = base (t,r) + d * slope (t,r))
    (hRange : ∀ d ∈ Icc slow fast, ∀ t ∈ Icc start mark,
      ∀ r ∈ Icc 0 (speed * (mark - start)), G d t r ∈ Icc 0 (speed : ℝ)) :
    ∃ ray : ℝ → ℝ → ℝ,
      (∀ d ∈ Icc slow fast, ray d start = 0 ∧ MonotoneOn (ray d) (Icc start mark) ∧
        ∀ t ∈ Icc start mark, ray d t ∈ Icc 0 (speed * (t - start)) ∧
          HasDerivAt (ray d) (G d t (ray d t)) t) ∧
      ContinuousOn (fun d => ray d mark) (Icc slow fast) := by
  let chart := Icc start mark ×ˢ Icc 0 (speed * (mark - start))
  have hChart : IsCompact chart := isCompact_Icc.prod isCompact_Icc
  have hTrial : IsCompact (Icc slow fast ×ˢ chart) := isCompact_Icc.prod hChart
  have hRadialNorm : ContinuousOn (fun p : ℝ × ℝ × ℝ => ‖radial p.1 p.2.1 p.2.2‖₊)
      (Icc slow fast ×ˢ chart) := hRadial.nnnorm
  obtain ⟨K, hK⟩ := hTrial.bddAbove_image hRadialNorm
  obtain ⟨J, hJ⟩ := hChart.bddAbove_image hSlope.norm
  refine forming_joint_ray_family (K := K) (parameterRate := J) ht ?_ ?_ hRange ?_
  · intro d hd
    exact (hBase.add (continuousOn_const.mul hSlope)).congr
      (fun p hp => hAffine d hd p.1 hp.1 p.2 hp.2)
  · intro d hd t ht'
    refine (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (hDeriv d hd t ht') ?_
    intro r hr
    exact hK (mem_image_of_mem _ (show (d,t,r) ∈ Icc slow fast ×ˢ chart from ⟨hd,ht',hr⟩))
  · intro d hd e he t ht' r hr
    rw [hAffine d hd t ht' r hr, hAffine e he t ht' r hr, Real.dist_eq, Real.dist_eq]
    rw [show base (t,r) + d*slope (t,r) - (base (t,r) + e*slope (t,r)) =
      (d-e)*slope (t,r) by ring, abs_mul, mul_comm |d-e|]
    exact mul_le_mul_of_nonneg_right
      (hJ (mem_image_of_mem _ (show (t,r) ∈ chart from ⟨ht',hr⟩))) (abs_nonneg _)

/-- In the common pre-front clock the core-free launch travels
four advance units. Its radius deficit is at most four times the
uniform optical speed deficit of the weak diffuse precursor. -/
theorem forming_weak_precursor_radius {S ε : ℝ} {ray speed : ℝ → ℝ}
    (hLaunch : ray (S - 4) = 0)
    (hDeriv : ∀ t ∈ Icc (S - 4) S, HasDerivAt ray (speed t) t)
    (hSpeed : ∀ t ∈ Icc (S - 4) S, 1/2 - ε ≤ speed t) :
    2 - 4*ε ≤ ray S := by
  have hLower := (convex_Icc (S - 4) S).mul_sub_le_image_sub_of_le_deriv
    (fun t ht => (hDeriv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (C := 1/2 - ε) (fun t ht => by rw [(hDeriv t (interior_subset ht)).deriv]
                                   exact hSpeed t (interior_subset ht))
    (S - 4) ⟨le_rfl, by linarith⟩ S ⟨by linarith, le_rfl⟩ (by linarith)
  rw [hLaunch] at hLower
  linarith

/-- The held-clock root selects a ray solving the original equation
throughout the forming chart. The strict endpoint comparisons may
be supplied by the slow and fast travel estimates on that chart. -/
theorem forming_chart_anchor {start mark slow fast : ℝ} {speed : ℝ≥0}
    {G : ℝ → ℝ → ℝ → ℝ} {lapse : ℝ → ℝ}
    (hOrder : slow ≤ fast) (hLapse : Continuous lapse)
    (hFamily : ∃ ray : ℝ → ℝ → ℝ,
      (∀ d ∈ Icc slow fast, ray d start = 0 ∧ MonotoneOn (ray d) (Icc start mark) ∧
        ∀ t ∈ Icc start mark, ray d t ∈ Icc 0 (speed * (t - start)) ∧
          HasDerivAt (ray d) (G d t (ray d t)) t) ∧
      ContinuousOn (fun d => ray d mark) (Icc slow fast))
    (hSlow : ∀ ray : ℝ → ℝ, ray start = 0 → MonotoneOn ray (Icc start mark) →
      (∀ t ∈ Icc start mark, ray t ∈ Icc 0 (speed * (t - start)) ∧
        HasDerivAt ray (G slow t (ray t)) t) → ray mark < 2 * lapse (ray mark))
    (hFast : ∀ ray : ℝ → ℝ, ray start = 0 → MonotoneOn ray (Icc start mark) →
      (∀ t ∈ Icc start mark, ray t ∈ Icc 0 (speed * (t - start)) ∧
        HasDerivAt ray (G fast t (ray t)) t) → 2 < ray mark ∧ lapse (ray mark) ≤ 1) :
    ∃ delta ∈ Ioo slow fast, ∃ ray : ℝ → ℝ,
      ray start = 0 ∧ MonotoneOn ray (Icc start mark) ∧ ray mark = 2 * lapse (ray mark) ∧
        ∀ t ∈ Icc start mark, ray t ∈ Icc 0 (speed * (t - start)) ∧
          HasDerivAt ray (G delta t (ray t)) t := by
  obtain ⟨ray, hRay, hArrival⟩ := hFamily
  obtain ⟨hs₀, hsMono, hsODE⟩ := hRay slow ⟨le_rfl, hOrder⟩
  obtain ⟨hf₀, hfMono, hfODE⟩ := hRay fast ⟨hOrder, le_rfl⟩
  obtain ⟨hAbove, hAtMost⟩ := hFast (ray fast) hf₀ hfMono hfODE
  obtain ⟨delta, hDelta, hAnchor⟩ :=
    forming_tuned_anchor_exists hOrder hArrival hLapse
      (hSlow (ray slow) hs₀ hsMono hsODE) hAbove hAtMost
  obtain ⟨hInitial, hMonotone, hODE⟩ := hRay delta (Ioo_subset_Icc_self hDelta)
  exact ⟨delta, hDelta, ray delta, hInitial, hMonotone, hAnchor, hODE⟩

#print axioms forming_joint_ray_family
#print axioms forming_affine_ray_family
#print axioms forming_weak_precursor_radius
#print axioms forming_chart_anchor

end SixBirdsBH.Singularity
