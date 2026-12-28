import SixBirdsBH.Replica.Gravitational.WallRankPrimitive

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)

variable {P Q : ℝ → ℝ → ℝ} {n : ℕ}

variable {s : ℝ} (hf : ContDiff ℝ 2 f) (hs : 0 < s) (hu : s ≤ 1) (hk : 0 ≤ K)
  (hp : Lip (b+2) K (deriv f))

def twice (f : ℝ → ℝ) := primitive (primitive f)
def mismatch (s : ℝ) (f : ℝ → ℝ) (x : ℝ) := step s (step s (twice f)) x - s^2 * f x

include hf

theorem primitive_one : ContDiff ℝ 3 (primitive f) := by
  simpa using primitive_regular (n := 2) (f := f) (by simpa using hf)

theorem twice_reg : ContDiff ℝ 4 (twice f) := by
  simpa [twice] using primitive_regular (n := 3) (f := primitive f)
    (by simpa using primitive_one hf)

theorem mismatch_diff (s x : ℝ) : HasDerivAt (mismatch s f)
    (step s (step s (primitive f)) x - s^2*deriv f x) x :=
  (step_diff (step_diff (primitive_diff (primitive_one hf).continuous) s) s x).sub
    (((first hf).differentiable one_ne_zero x).hasDerivAt.const_mul _)

include hs hu hk hp

theorem step_price_lip : Lip b (2*K*s^3) (mismatch s f) := by
  refine lip_diff (mismatch_diff hf s) ?_
  intro x hx
  obtain ⟨y,hy,he⟩ := increment (x := x) hs (step_diff (primitive_diff hf.continuous) s)
  obtain ⟨z,hz,hz'⟩ := increment (x := y) hs
    (fun z => ((first hf).differentiable one_ne_zero z).hasDerivAt)
  have ht : |z-x| ≤ 2*s := abs_le.mpr (by constructor <;> linarith [hy.1,hy.2,hz.1,hz.2])
  have hm : |z| ≤ b+2 := by
    have hb := abs_add_le (z-x) x
    rw [sub_add_cancel] at hb
    linarith
  have hr := (hp z hm x (hx.trans (by linarith))).trans (mul_le_mul_of_nonneg_left ht hk)
  rw [step,he,step,hz',show s*(s*deriv f z) - s^2*deriv f x =
    s^2*(deriv f z - deriv f x) by ring,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans_eq (by ring)

#print axioms twice
#print axioms mismatch
#print axioms primitive_one
#print axioms twice_reg
#print axioms mismatch_diff
#print axioms step_price_lip
end SixBirdsBH.Replica.Gravitational.WallInverse
