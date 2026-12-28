import SixBirdsBH.Replica.Gravitational.BohrEdgeMass
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Transfer from the classical-location-centered edge variable to the
observable in the clipping proof. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.BohrEdgeCentering
open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Manifold NNReal Topology

/-- A smooth compactly supported comparison of probability laws suffices
for weak convergence when the comparison sequence has a probability limit. -/
theorem tendsto_of_smooth_comparison {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μs νs : ℕ → ProbabilityMeasure E}
    {ν : ProbabilityMeasure E} (hν : Tendsto νs atTop (𝓝 ν))
    (hcomp : ∀ f : E → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      Tendsto (fun n => (∫ x, f x ∂(μs n : Measure E)) - ∫ x, f x ∂(νs n : Measure E))
        atTop (𝓝 0)) : Tendsto μs atTop (𝓝 ν) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro G hG
  rw [hG.measurableSet.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top (ν : Measure E) G)]
  refine iSup_le (fun K => iSup_le (fun hKG => iSup_le (fun hK => ?_)))
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_ball 0).1 hK.isBounded
  let U := G ∩ Metric.ball 0 R
  have hU : IsOpen U := hG.inter Metric.isOpen_ball
  have hKU : K ⊆ U := fun _ hx => ⟨hKG hx,hR hx⟩
  obtain ⟨f,hfs,hfrange,hfSupport,hfOne⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (𝓘(ℝ, E)) (n:=1) hU hK.isClosed hKU
  have hfd : ContDiff ℝ 1 f := hfs.contDiff
  have hfc : HasCompactSupport f := by
    apply HasCompactSupport.intro' (isCompact_closedBall (0:E) R) Metric.isClosed_closedBall
    intro x hx
    apply notMem_support.mp
    rw [hfSupport]
    exact fun h => hx (Metric.ball_subset_closedBall h.2)
  have hfn (x : E) := hfrange (mem_range_self x)
  have htest := (hcomp f hfd hfc).add
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν
      (⟨⟨f,hfd.continuous⟩,⟨1,fun x y => by
        rw [Real.dist_eq]
        exact abs_le.mpr ⟨by linarith [(hfn x).1,(hfn y).2],by linarith [(hfn x).2,(hfn y).1]⟩⟩⟩ : E →ᵇ ℝ))
  have htest' : Tendsto (fun n => ENNReal.ofReal (∫ x, f x ∂(μs n : Measure E))) atTop
      (𝓝 (ENNReal.ofReal (∫ x, f x ∂(ν : Measure E)))) := by
    apply ENNReal.tendsto_ofReal
    simpa only [BoundedContinuousFunction.coe_mk,sub_add_cancel,zero_add] using htest
  have hLow : (ν : Measure E) K ≤ ENNReal.ofReal (∫ x, f x ∂(ν : Measure E)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hfd.continuous.integrable_of_hasCompactSupport hfc)
      (Eventually.of_forall fun x => (hfn x).1), ← lintegral_indicator_one hK.isClosed.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      change 1 ≤ ENNReal.ofReal (f x)
      rw [(hfOne x).mp hx,ENNReal.ofReal_one]
    · rw [indicator_of_notMem hx]
      exact zero_le _
  have hHigh (n : ℕ) : ENNReal.ofReal (∫ x, f x ∂(μs n : Measure E)) ≤ (μs n : Measure E) G := by
    rw [ofReal_integral_eq_lintegral_ofReal (hfd.continuous.integrable_of_hasCompactSupport hfc)
      (Eventually.of_forall fun x => (hfn x).1), ← lintegral_indicator_one hG.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ G
    · rw [indicator_of_mem hx]
      change ENNReal.ofReal (f x) ≤ 1
      exact (ENNReal.ofReal_le_ofReal (hfn x).2).trans_eq ENNReal.ofReal_one
    · have hnot : x ∉ support f := by
        rw [hfSupport]
        exact fun h => hx h.1
      rw [indicator_of_notMem hx]
      change ENNReal.ofReal (f x) ≤ 0
      rw [notMem_support.mp hnot,ENNReal.ofReal_zero]
  refine hLow.trans ?_
  rw [← htest'.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hHigh)

def translate {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : ProbabilityMeasure E) (c : E) : ProbabilityMeasure E :=
  μ.map ((measurable_id.add_const c).aemeasurable)

/-- Weak limits are preserved by translations with convergent shifts. -/
theorem translation_limit {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μs : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (hμ : Tendsto μs atTop (𝓝 μ)) {c : ℕ → E} {c₀ : E} (hc : Tendsto c atTop (𝓝 c₀)) :
    Tendsto (fun n => translate (μs n) (c n)) atTop (𝓝 (translate μ c₀)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hbound hlip
  obtain ⟨κ,hκ⟩ := hlip
  have int_shift (ν : ProbabilityMeasure E) (r : E) :
      ∫ x, f x ∂(translate ν r : Measure E) = ∫ x, f (x+r) ∂(ν : Measure E) := by
    exact integral_map (measurable_id.add_const r).aemeasurable hκ.continuous.aestronglyMeasurable
  simp_rw [int_shift]
  have hbase := tendsto_iff_forall_lipschitz_integral_tendsto.mp hμ (fun x => f (x+c₀))
    (by obtain ⟨C,hC⟩ := hbound; exact ⟨C,fun x y => hC (x+c₀) (y+c₀)⟩)
    ⟨κ,LipschitzWith.of_dist_le_mul fun x y => by
      simpa only [dist_eq_norm,add_sub_add_right_eq_sub] using hκ.dist_le_mul (x+c₀) (y+c₀)⟩
  let F (n : ℕ) := ∫ x, f (x+c n) ∂(μs n : Measure E)
  let G (n : ℕ) := ∫ x, f (x+c₀) ∂(μs n : Measure E)
  have bd (n : ℕ) : ‖F n-G n‖ ≤ (κ:ℝ)*‖c n-c₀‖ := by
    have hi (r : E) : Integrable (fun x => f (x+r)) (μs n : Measure E) := by
      obtain ⟨C,hC⟩ := hbound
      have hf : Continuous (fun x : E => f (x+r)) :=
        hκ.continuous.comp (continuous_id.add continuous_const)
      apply Integrable.of_bound hf.aestronglyMeasurable (C+‖f 0‖)
      refine .of_forall fun x => ?_
      calc _ = ‖(f (x+r)-f 0)+f 0‖ := by rw [sub_add_cancel]
           _ ≤ ‖f (x+r)-f 0‖+‖f 0‖ := norm_add_le _ _
           _ ≤ _ := by have H := hC (x+r) 0; rw [dist_eq_norm] at H; linarith
    have H (x : E) : ‖f (x+c n)-f (x+c₀)‖ ≤ (κ:ℝ)*‖c n-c₀‖ := by
      have hh := hκ.dist_le_mul (x+c n) (x+c₀)
      simp only [dist_eq_norm] at hh
      rwa [show x+c n-(x+c₀) = c n-c₀ by abel] at hh
    dsimp [F,G]
    rw [← integral_sub (hi _) (hi _)]
    simpa only [probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ:=(μs n : Measure E)) (Eventually.of_forall H))
  have h0 : Tendsto (fun n => (κ:ℝ)*‖c n-c₀‖) atTop (𝓝 0) := by
    simpa using ((hc.sub (tendsto_const_nhds (x:=c₀))).norm.const_mul (κ:ℝ))
  have hd := squeeze_zero_norm (fun n => bd n) h0
  simpa only [sub_add_cancel,zero_add,F,G] using hd.add hbase

theorem cancel_shift {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : ProbabilityMeasure E) (r : E) :
    translate (translate μ (-r)) r = μ := by
  apply Subtype.ext
  change Measure.map (fun x : E => x+r) (Measure.map (fun x : E => x + -r) (μ:Measure E)) = _
  rw [Measure.map_map (show Measurable (fun x : E => x+r) by fun_prop)
    (show Measurable (fun x : E => x + -r) by fun_prop)]
  have eqn : (fun x : E => x+r) ∘ (fun x : E => x + -r) = id := by
    funext x
    dsimp
    abel
  rw [eqn,Measure.map_id]
  rfl

private theorem edge_measurable (lam k : ℝ) {D : ℕ} (hD : 2 ≤ D) :
    Measurable (bohrRawSecondEdge lam k hD) :=
  measurable_const.mul (measurable_const.sub (measurable_pi_apply _))

def secondRankShift (lam : ℝ) (hl : 0 < lam) (D : ℕ) : ℝ :=
  Real.pi^(2/3:ℝ) * ((D:ℝ)^(2/3:ℝ) * BohrEdgeMass.reflectedLocation hl 2 D two_pos)

def centeredSecond (lam : ℝ) (hl : 0 < lam) {D : ℕ} (hD : 2 ≤ D)
    (μ : ProbabilityMeasure (Fin D → ℝ)) : ProbabilityMeasure ℝ :=
  μ.map (((edge_measurable lam (Real.pi^(2/3:ℝ)) hD).sub_const
    (secondRankShift lam hl D)).aemeasurable)

/-- Restore the actual second classical location in the original hard-clip
observable. The centered-law premise still needs the BEY and Gaussian
comparison on this same ensemble. -/
theorem second_edge_return {lam : ℝ} (hl : 0 < lam)
    {D : ℕ → ℕ} (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop)
    (μ : ∀ n, ProbabilityMeasure (Fin (D n) → ℝ)) (ν : ProbabilityMeasure ℝ)
    (hcenter : Tendsto (fun n => centeredSecond lam hl (hD n) (μ n)) atTop
      (𝓝 (translate ν (-(Real.pi^(2/3:ℝ) * 3^(2/3:ℝ)))))) :
    Tendsto (fun n => (μ n).map ((edge_measurable lam (Real.pi^(2/3:ℝ)) (hD n)).aemeasurable))
      atTop (𝓝 ν) := by
  let c₀ : ℝ := Real.pi^(2/3:ℝ)*3^(2/3:ℝ)
  have hc : Tendsto (fun n => secondRankShift lam hl (D n)) atTop (𝓝 c₀) := by
    have H := (BohrEdgeMass.selected_fixed_rank_center hl (k:=2) two_pos D hDlim).const_mul
      (Real.pi^(2/3:ℝ))
    norm_num [c₀,secondRankShift] at H ⊢
    exact H
  have H := translation_limit hcenter hc
  change Tendsto _ atTop (𝓝 (translate (translate ν (-c₀)) c₀)) at H
  rw [cancel_shift] at H
  apply H.congr'
  apply Eventually.of_forall
  intro n
  apply Subtype.ext
  let b := secondRankShift lam hl (D n)
  let f := bohrRawSecondEdge lam (Real.pi^(2/3:ℝ)) (hD n)
  change Measure.map (fun x : ℝ => x+b) (Measure.map (fun x => f x-b) (μ n : Measure _)) =
    Measure.map f (μ n : Measure _)
  have hf : Measurable f := edge_measurable _ _ _
  rw [Measure.map_map (show Measurable (fun x : ℝ => x+b) by fun_prop) (hf.sub_const b)]
  simp only [Function.comp_def,sub_add_cancel]

#print axioms tendsto_of_smooth_comparison
#print axioms second_edge_return

end SixBirdsBH.Replica.Gravitational.BohrEdgeCentering
