import SixBirdsBH.Replica.Gravitational.WallArcPolarize

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {a x y t : ℝ} {f f' g : ℝ → ℝ}

variable (hf : ContDiff ℝ 2 f)

include hf

theorem weighted (a : ℝ) : ContDiff ℝ 1 (fun t => W a t*A a f t) :=
  ContDiff.mul (by unfold W;fun_prop)
    (show ContDiff ℝ 1 (A a f) from A_smooth (n := 1) (by simpa using hf) a)

theorem chord_weighted (a x y : ℝ) :
    chord (fun t => W a t*A a f t) x y =
      A a (edge a f x) y + ((∫ z, f z ∂arc a) - f x) := by
  refine extend (f := chord (fun t => W a t*A a f t) x)
    (g := fun w => A a (edge a f x) w + ((∫ z, f z ∂arc a) - f x)) x
    (left (chord_cont (weighted hf a)) _)
    ((A_cont (edge_smooth hf a x) a).add continuous_const) ?_ y
  intro b hb
  dsimp only
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hb))
  rw [chord_mul (weighted hf a)]
  have he := integral_congr_ae (μ := arc a) (ae_of_all _ (chord_affine hf a x b))
  have hc := chord_cont (first hf)
  have hh := chord_cont (edge_smooth hf a x)
  have hs : Integrable (fun z => f z - f x) (arc a) :=
    (on_arc a).int (hf.continuous.sub continuous_const)
  have hp (u : ℝ) : Integrable (fun z => W a u * chord f u z) (arc a) :=
    (on_arc a).int (continuous_const.mul (left hc u))
  rw [integral_sub (hp x) (hp b),integral_const_mul,
    integral_const_mul,integral_const_mul,
    integral_add ((on_arc a).int (left hh b)) hs,
    integral_sub ((on_arc a).int hf.continuous) (integrable_const _),
    integral_const,probReal_univ,one_smul] at he
  exact he

/-- Arcsine inversion on the whole real axis, including repeated
arguments and endpoints. No analytic continuation or principal value. -/
theorem inverse (a x : ℝ) :
    A a (fun t => W a t*A a f t) x = (∫ z, f z ∂arc a) - f x := by
  change (∫ y, chord (fun t => W a t*A a f t) x y ∂arc a) = _
  simp_rw [chord_weighted hf a x]
  rw [integral_add ((on_arc a).int (A_cont (edge_smooth hf a x) a)) (integrable_const _)]
  have hh : ContDiff ℝ 1 (fun t => chord f t x) :=
    chord_smooth (n := 1) (by simpa using hf) x
  have he : (∫ y, A a (edge a f x) y ∂arc a) = 0 := cancellation hh a
  rw [he,zero_add,integral_const,probReal_univ,one_smul]

#print axioms weighted
#print axioms chord_weighted
#print axioms inverse
end SixBirdsBH.Replica.Gravitational.WallInverse
