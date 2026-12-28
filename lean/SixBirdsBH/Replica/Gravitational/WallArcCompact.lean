import SixBirdsBH.Replica.Gravitational.WallArcLaw

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {a x y t : ℝ} {f f' g : ℝ → ℝ}

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def seg : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
instance : IsProbabilityMeasure seg := by
  constructor
  simp [seg]

def confined (μ : Measure ℝ) := ∃ s, IsCompact s ∧ ∀ᵐ x ∂μ, x ∈ s

theorem on_arc (a : ℝ) : confined (arc a) :=
  ⟨Icc (-|a|) |a|, isCompact_Icc,(arc_ae a).mono fun _ h => abs_le.mp h⟩

theorem on_seg : confined seg :=
  ⟨Icc 0 1,isCompact_Icc,(ae_restrict_mem measurableSet_Ioc).mono
    fun _ h => Ioc_subset_Icc_self h⟩

namespace confined
theorem int (h : confined μ) (hc : Continuous f) : Integrable f μ := by
  obtain ⟨s,hs,hm⟩ := h
  have hh : Integrable f (μ.restrict s) :=
    ContinuousOn.integrableOn_compact hs hc.continuousOn
  rwa [restrict_eq_self_of_ae_mem hm] at hh

theorem swap (h : confined μ) (k : confined ν) {F : ℝ → ℝ → ℝ}
    (hc : Continuous (Function.uncurry F)) :
    (∫ x, ∫ y, F x y ∂ν ∂μ) = ∫ y, ∫ x, F x y ∂μ ∂ν := by
  obtain ⟨s,hs,hm⟩ := h
  obtain ⟨t,ht,hn⟩ := k
  apply integral_integral_swap
  have hh : Integrable (Function.uncurry F) ((μ.prod ν).restrict (s ×ˢ t)) :=
    ContinuousOn.integrableOn_compact (hs.prod ht) hc.continuousOn
  rwa [←Measure.prod_restrict,restrict_eq_self_of_ae_mem hm,restrict_eq_self_of_ae_mem hn] at hh

theorem bound {X : Type*} [MetricSpace X] [ProperSpace X] (h : confined μ)
    {F : X → ℝ → ℝ} (hc : Continuous (Function.uncurry F)) (z : X) :
    ∃ B, ∀ᶠ x in 𝓝 z, ∀ᵐ y ∂μ, ‖F x y‖ ≤ B := by
  obtain ⟨s,hs,hm⟩ := h
  obtain ⟨B,hb⟩ := ((isCompact_closedBall z 1).prod hs).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨B,(eventually_mem_set.mpr (Metric.closedBall_mem_nhds z zero_lt_one)).mono
    fun x hx => hm.mono fun y hy => hb (x,y) ⟨hx,hy⟩⟩

theorem cont {X : Type*} [MetricSpace X] [ProperSpace X] (h : confined μ)
    {F : X → ℝ → ℝ} (hc : Continuous (Function.uncurry F)) :
    Continuous (fun x => ∫ y, F x y ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨B,hb⟩ := h.bound hc z
  exact continuousAt_of_dominated
    (Eventually.of_forall fun x => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    hb (integrable_const B) (ae_of_all _ fun y =>
      (hc.comp (continuous_id.prodMk continuous_const)).continuousAt)
end confined

#print axioms seg
#print axioms confined
#print axioms on_arc
#print axioms on_seg
#print axioms confined.int
#print axioms confined.swap
#print axioms confined.bound
#print axioms confined.cont
end SixBirdsBH.Replica.Gravitational.WallInverse
