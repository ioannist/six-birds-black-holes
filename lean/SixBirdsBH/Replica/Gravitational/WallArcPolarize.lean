import SixBirdsBH.Replica.Gravitational.WallArcSmooth

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {a x y t : ℝ} {f f' g : ℝ → ℝ}

variable (hf : ContDiff ℝ 2 f)

theorem extend (a : ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z, z ≠ a → f z = g z) (z : ℝ) : f z = g z := by
  by_cases he : z = a
  · subst z
    have hi : f =ᶠ[𝓝[≠] a] g :=
      (eventually_mem_nhdsWithin).mono fun u hu => h u hu
    exact tendsto_nhds_unique
      (tendsto_nhdsWithin_of_tendsto_nhds hf.continuousAt)
      ((tendsto_nhdsWithin_of_tendsto_nhds hg.continuousAt).congr' hi.symm)
  exact h z he

theorem affine (x y z a b c r s : ℝ)
    (h : (x-y)*r = (x-z)*b - (y-z)*c)
    (hs : (y-z)*s = W a y*r - W a z*b)
    (hne : z ≠ y) :
    W a x*b - W a y*c = (x-y)*(s - (x-z)*b) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  unfold W at *
  linear_combination (a^2-y^2) * h + (x-y)*hs

def edge (a : ℝ) (f : ℝ → ℝ) (x y : ℝ) := W a y * chord f y x

include hf

theorem first : ContDiff ℝ 1 f := hf.of_le (by norm_num)

theorem edge_smooth (a x : ℝ) : ContDiff ℝ 1 (edge a f x) := by
  have hc : ContDiff ℝ 1 (fun t => chord f t x) :=
    chord_smooth (n := 1) (by simpa using hf) x
  exact ContDiff.mul (by unfold W;fun_prop) hc

theorem chord_affine (a x y z : ℝ) :
    W a x * chord f x z - W a y * chord f y z =
      (x-y)*(chord (edge a f x) y z + (f z - f x)) := by
  have hc := chord_cont (first hf)
  have he := chord_cont (edge_smooth hf a x)
  refine extend (f := fun u => W a x*chord f x u - W a y*chord f y u)
    (g := fun u => (x-y)*(chord (edge a f x) y u + (f u-f x))) y
    ((continuous_const.mul (left hc _)).sub (continuous_const.mul (left hc _)))
    (continuous_const.mul ((left he _).add (hf.continuous.sub continuous_const))) ?_ z
  intro u hu
  dsimp only
  have hs := chord_mul (edge_smooth hf a x) y u
  unfold edge at hs
  rw [chord_symm (first hf) y x,chord_symm (first hf) u x] at hs
  rw [show f u - f x = -((x-u)*chord f x u) by rw [chord_mul (first hf)];ring,
    ← sub_eq_add_neg]
  exact affine x y u a _ _ (chord f x y) _
    (by rw [chord_mul (first hf),chord_mul (first hf),chord_mul (first hf)];ring)
    hs hu

#print axioms extend
#print axioms affine
#print axioms edge
#print axioms first
#print axioms edge_smooth
#print axioms chord_affine
end SixBirdsBH.Replica.Gravitational.WallInverse
