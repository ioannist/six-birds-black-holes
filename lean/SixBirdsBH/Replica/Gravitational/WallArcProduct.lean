import SixBirdsBH.Replica.Gravitational.WallArcCenter

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {a x y t : ℝ} {f f' g : ℝ → ℝ}

theorem chord_product (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x y : ℝ) :
    chord (fun z => f z * g z) x y =
      f x * chord g x y + g y * chord f x y := by
  by_cases he : x=y
  · subst y
    rw [chord_diag,chord_diag,chord_diag]
    exact ((hf.differentiable one_ne_zero x).hasDerivAt.mul
      (hg.differentiable one_ne_zero x).hasDerivAt).deriv.trans (by ring)
  apply mul_left_cancel₀ (sub_ne_zero.mpr he)
  rw [chord_mul (show ContDiff ℝ 1 (fun z => f z*g z) from hf.mul hg)]
  linear_combination -(f x)*chord_mul hg x y - (g y)*chord_mul hf x y

theorem A_product (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (a x : ℝ) :
    A a (fun z => f z*g z) x = f x*A a g x +
      ∫ y, g y * chord f x y ∂arc a := by
  have hi : Continuous (fun y => f x * chord g x y) :=
    continuous_const.mul (left (chord_cont hg) x)
  have hj : Continuous (fun y => g y * chord f x y) :=
    hg.continuous.mul (left (chord_cont hf) x)
  unfold A
  simp_rw [chord_product hf hg]
  rw [integral_add ((on_arc a).int hi) ((on_arc a).int hj),integral_const_mul]

theorem A_symmetric (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (a : ℝ) :
    (∫ x, A a (fun z => f z*g z) x ∂arc a) =
      (∫ x, f x*A a g x ∂arc a) + ∫ y, g y*A a f y ∂arc a := by
  let G (x y : ℝ) := g y * chord f x y
  have hG : Continuous (Function.uncurry G) :=
    (hg.continuous.comp continuous_snd).mul (chord_cont hf)
  have hi : Continuous (fun x => f x*A a g x) := hf.continuous.mul (A_cont hg _)
  have hj : Continuous (fun x => ∫ y, G x y ∂arc a) := (on_arc a).cont hG
  simp_rw [A_product hf hg]
  rw [integral_add ((on_arc a).int hi) ((on_arc a).int hj),
    (on_arc a).swap (on_arc a) hG]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [G]
  rw [integral_const_mul,A]
  exact congrArg (g y * ·) (integral_congr_ae (ae_of_all _ fun x => chord_symm hf x y))

#print axioms chord_product
#print axioms A_product
#print axioms A_symmetric
end SixBirdsBH.Replica.Gravitational.WallInverse
