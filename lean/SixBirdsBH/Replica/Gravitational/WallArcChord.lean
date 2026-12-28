import SixBirdsBH.Replica.Gravitational.WallArcCompact

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {a x y t : ℝ} {f f' g : ℝ → ℝ}

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable (hf : ContDiff ℝ 1 f)

def line (x y t : ℝ) := (1-t)*x + t*y

def chord (f : ℝ → ℝ) (x y : ℝ) :=
  ∫ t, deriv f (line x y t) ∂seg

theorem fundamental (hd : ∀ t, HasDerivAt g (f t) t) (hc : Continuous f) :
    (∫ t, f t ∂seg) = g 1 - g 0 := by
  rw [seg,←intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)

include hf

theorem chord_cont : Continuous (Function.uncurry (chord f)) := by
  have hc := hf.continuous_deriv le_rfl
  exact on_seg.cont (F := fun p : ℝ × ℝ => fun t => deriv f (line p.1 p.2 t))
    (by unfold Function.uncurry line;fun_prop)

theorem chord_mul (x y : ℝ) : (x-y)*chord f x y = f x - f y := by
  have hc := hf.continuous_deriv le_rfl
  have hp (t : ℝ) : HasDerivAt (line x y) (y-x) t := by
    unfold line; convert (((hasDerivAt_id' t).const_sub 1).mul_const x).add
      ((hasDerivAt_id' t).mul_const y) using 1
    ring
  have h := fundamental (g := fun t => f (line x y t))
    (f := fun t => deriv f (line x y t)*(y-x))
    (fun t => ((hf.differentiable one_ne_zero _).hasDerivAt).comp t (hp t))
    (by unfold line;fun_prop)
  rw [integral_mul_const] at h
  change chord f x y * (y-x) = f (line x y 1) - f (line x y 0) at h
  norm_num [line] at h
  linarith

omit hf in
theorem chord_diag (x : ℝ) : chord f x x = deriv f x := by
  have hi (t : ℝ) : line x x t = x := by unfold line;ring
  simp [chord,hi]

theorem chord_symm (x y : ℝ) : chord f x y = chord f y x := by
  by_cases he : x=y
  · rw [he]
  apply mul_left_cancel₀ (sub_ne_zero.mpr he)
  linarith [chord_mul hf x y,chord_mul hf y x]

#print axioms line
#print axioms chord
#print axioms fundamental
#print axioms chord_cont
#print axioms chord_mul
#print axioms chord_diag
#print axioms chord_symm
end SixBirdsBH.Replica.Gravitational.WallInverse
