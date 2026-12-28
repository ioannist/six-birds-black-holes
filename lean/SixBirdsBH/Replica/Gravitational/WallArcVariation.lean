import SixBirdsBH.Replica.Gravitational.WallArcChord

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {a x y t : ℝ} {f f' g : ℝ → ℝ}

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable (hf : ContDiff ℝ 1 f)

def L (a : ℝ) (f : ℝ → ℝ) (x y t : ℝ) :=
  W a x * (deriv f (line x y t)*(1-t)) - x*f (line x y t)

def R (a : ℝ) (f : ℝ → ℝ) (x y t : ℝ) :=
  W a y * (deriv f (line x y t)*t) - y*f (line x y t)

include hf

theorem L_zero (a y t : ℝ) : ∫ x, L a f x y t ∂arc a = 0 := by
  have hc := hf.continuous_deriv le_rfl
  refine arc_stein (f := fun x => f (line x y t))
    (f' := fun x => deriv f (line x y t)*(1-t)) a (fun x => ?_) (by unfold line;fun_prop)
  have he : HasDerivAt (fun z => line z y t) (1-t) x := by
    simpa [line] using (((hasDerivAt_id' x).const_mul (1-t)).add_const (t*y))
  exact ((hf.differentiable one_ne_zero _).hasDerivAt).comp x he

theorem R_zero (a x t : ℝ) : ∫ y, R a f x y t ∂arc a = 0 := by
  have hc := hf.continuous_deriv le_rfl
  refine arc_stein (f := fun y => f (line x y t))
    (f' := fun y => deriv f (line x y t)*t) a (fun y => ?_) (by unfold line;fun_prop)
  have he : HasDerivAt (fun z => line x z t) t y := by
    simpa [line] using (((hasDerivAt_id' y).const_mul t).const_add ((1-t)*x))
  exact ((hf.differentiable one_ne_zero _).hasDerivAt).comp y he

theorem product_rule (a z : ℝ) : deriv (fun u => W a u * f u) z =
    W a z * deriv f z - 2*z*f z := by
  have h := (((hasDerivAt_id' z).pow 2).const_sub (a^2)).mul
    (hf.differentiable one_ne_zero z).hasDerivAt
  change deriv (fun u => (a^2-u^2) * f u) z = _
  refine h.deriv.trans ?_
  simp [W];ring

/-- Subtracting both angular scores leaves one exact derivative. -/
theorem direction (a x y t : ℝ) :
    HasDerivAt (fun s => s*(1-s)*(y-x)*f (line x y s))
      (deriv (fun u => W a u * f u) (line x y t) -
        (L a f x y t + R a f x y t)) t := by
  have ht := hasDerivAt_id' t
  have hs : HasDerivAt (line x y) (y-x) t := by
    convert ((ht.const_sub 1).mul_const x).add (ht.mul_const y) using 1
    ring
  rw [product_rule hf]
  convert (((ht.mul (ht.const_sub 1)).mul_const (y-x)).mul
    (((hf.differentiable one_ne_zero _).hasDerivAt).comp t hs)) using 1
  simp only [Function.comp_apply,Pi.mul_apply,W,L,R,line]
  ring

#print axioms L
#print axioms R
#print axioms L_zero
#print axioms R_zero
#print axioms product_rule
#print axioms direction
end SixBirdsBH.Replica.Gravitational.WallInverse
