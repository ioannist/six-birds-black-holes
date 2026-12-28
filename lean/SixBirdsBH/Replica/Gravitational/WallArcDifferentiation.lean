import SixBirdsBH.Replica.Gravitational.WallArcCancellation

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {a x y t : ℝ} {f f' g : ℝ → ℝ}

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem left {F : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry F)) (x : ℝ) :
    Continuous (F x) := hc.comp (continuous_const.prodMk continuous_id)

theorem right {F : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry F)) (y : ℝ) :
    Continuous (fun x => F x y) := hc.comp (continuous_id.prodMk continuous_const)

theorem confined.diff (h : confined μ) {F G : ℝ → ℝ → ℝ}
    (hc : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G))
    (hd : ∀ x y, HasDerivAt (fun z => F z y) (G x y) x) (x : ℝ) :
    HasDerivAt (fun z => ∫ y, F z y ∂μ) (∫ y, G x y ∂μ) x := by
  obtain ⟨s,hs,hm⟩ := h
  obtain ⟨B,hb⟩ := ((isCompact_closedBall x 1).prod hs).exists_bound_of_continuousOn hg.continuousOn
  have hi : Integrable (F x) μ := confined.int ⟨s,hs,hm⟩ (left hc _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => B) (Metric.closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun z => (left hc z).aestronglyMeasurable) hi
    (left hg x).aestronglyMeasurable
    (hm.mono fun y hy z hz => hb (z,y) ⟨hz,hy⟩) (integrable_const B)
    (ae_of_all _ fun y z _ => hd z y)).2

def mean (p : ℝ → ℝ) (f : ℝ → ℝ) (x y : ℝ) :=
  ∫ t, p t * f (line x y t) ∂seg

theorem mean_cont {p : ℝ → ℝ} (hp : Continuous p) (hf : Continuous f) :
    Continuous (Function.uncurry (mean p f)) :=
  on_seg.cont (F := fun u : ℝ × ℝ => fun t => p t * f (line u.1 u.2 t))
    (by unfold Function.uncurry line;fun_prop)

theorem mean_diff {p : ℝ → ℝ} (hp : Continuous p) (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    HasDerivAt (fun z => mean p f z y)
      (mean (fun t => p t * (1-t)) (deriv f) x y) x := by
  have hc := hf.continuous
  have he := hf.continuous_deriv le_rfl
  refine on_seg.diff (F := fun z t => p t*f (line z y t))
    (G := fun z t => p t*(1-t)*deriv f (line z y t))
    (by unfold Function.uncurry line;fun_prop)
    (by unfold Function.uncurry line;fun_prop) ?_ x
  intro z t
  have hl : HasDerivAt (fun w => line w y t) (1-t) z := by
    simpa [line] using (((hasDerivAt_id' z).const_mul (1-t)).add_const (t*y))
  convert (((hf.differentiable one_ne_zero _).hasDerivAt).comp z hl).const_mul (p t) using 1
  ring

#print axioms left
#print axioms right
#print axioms confined.diff
#print axioms mean
#print axioms mean_cont
#print axioms mean_diff
end SixBirdsBH.Replica.Gravitational.WallInverse
