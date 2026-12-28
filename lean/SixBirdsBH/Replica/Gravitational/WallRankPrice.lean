import SixBirdsBH.Replica.Gravitational.WallRankTwice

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

theorem bias_scale (D : ℕ) (c : ℝ) :
    bias hl D (fun x => c * f x) = c * bias hl D f := by
  rw [bias,bias,←integral_const_mul]
  congr 1
  funext X
  rw [delta,delta,sample,sample,←Finset.mul_sum,integral_const_mul]
  ring

theorem shift_cont (hc : Continuous f) (s : ℝ) : Continuous (shift f s) :=
  hc.comp (continuous_id.add continuous_const)

theorem step_cont (hc : Continuous f) (s : ℝ) : Continuous (step s f) :=
  (shift_cont hc s).sub hc

theorem two_bias (hD : 2 ≤ D) (hc : Continuous f) (s : ℝ) :
    bias hl D (step s (step s f)) =
      (bias hl D (shift f (2*s)) - bias hl D (shift f s)) -
      (bias hl D (shift f s) - bias hl D (shift f 0)) := by
  rw [show step s (step s f) = fun x => (shift f (2*s) x - shift f s x) -
      (shift f s x - shift f 0 x) by
        funext x;unfold step shift;rw [show x+s+s = x+2*s by ring,add_zero] ]
  rw [bias_sub hl hD (f := fun x => shift f (2*s) x - shift f s x)
    (g := fun x => shift f s x - shift f 0 x) ((shift_cont hc _).sub (shift_cont hc _))
    ((shift_cont hc _).sub (shift_cont hc _)),bias_sub hl hD (shift_cont hc _) (shift_cont hc _),
    bias_sub hl hD (shift_cont hc _) (shift_cont hc _)]

theorem mismatch_bias (hD : 2 ≤ D) (hf : ContDiff ℝ 2 f) (s : ℝ) :
    s^2*bias hl D f = ((bias hl D (shift (twice f) (2*s)) - bias hl D (shift (twice f) s)) -
      (bias hl D (shift (twice f) s) - bias hl D (shift (twice f) 0))) -
        bias hl D (mismatch s f) := by
  have hc := (twice_reg hf).continuous
  unfold mismatch
  rw [←two_bias hl hD hc,bias_sub hl hD (g := fun x => s^2 * f x) (step_cont (step_cont hc s) s)
    (continuous_const.mul hf.continuous),bias_scale]
  ring

#print axioms bias_scale
#print axioms shift_cont
#print axioms step_cont
#print axioms two_bias
#print axioms mismatch_bias
end SixBirdsBH.Replica.Gravitational.WallInverse
