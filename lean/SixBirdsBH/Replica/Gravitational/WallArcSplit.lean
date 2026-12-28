import SixBirdsBH.Replica.Gravitational.WallArcVariation

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {a x y t : ℝ} {f f' g : ℝ → ℝ}

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable (hf : ContDiff ℝ 1 f)

include hf

theorem split (a x y : ℝ) :
    chord (fun z => W a z * f z) x y =
      (∫ t, L a f x y t ∂seg) + ∫ t, R a f x y t ∂seg := by
  have hc := hf.continuous_deriv le_rfl
  have he := hf.continuous
  have hL : Continuous (L a f x y) := by unfold L line;fun_prop
  have hR : Continuous (R a f x y) := by unfold R line;fun_prop
  have hg : Continuous (fun t => deriv (fun z => W a z*f z) (line x y t)) := by
    simp_rw [product_rule hf]
    unfold W line
    fun_prop
  have hh := fundamental (direction hf a x y) (hg.sub (hL.add hR))
  rw [integral_sub (on_seg.int hg) (on_seg.int (f := fun t => L a f x y t + R a f x y t) (hL.add hR)),
    integral_add (on_seg.int hL) (on_seg.int hR)] at hh
  exact sub_eq_zero.mp (by simpa [chord] using hh)

theorem L_average (a y : ℝ) :
    (∫ x, ∫ t, L a f x y t ∂seg ∂arc a) = 0 := by
  have hc := hf.continuous_deriv le_rfl
  have he := hf.continuous
  rw [(on_arc a).swap on_seg (F := fun x => L a f x y)
    (by unfold Function.uncurry L W line;fun_prop)]
  simp_rw [L_zero hf]
  simp

theorem R_average (a x : ℝ) :
    (∫ y, ∫ t, R a f x y t ∂seg ∂arc a) = 0 := by
  have hc := hf.continuous_deriv le_rfl
  have he := hf.continuous
  rw [(on_arc a).swap on_seg (F := R a f x)
    (by unfold Function.uncurry R W line;fun_prop)]
  simp_rw [R_zero hf]
  simp

#print axioms split
#print axioms L_average
#print axioms R_average
end SixBirdsBH.Replica.Gravitational.WallInverse
