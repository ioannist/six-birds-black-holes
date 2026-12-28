import SixBirdsBH.Replica.Gravitational.WallRankScale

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

include bey

theorem mismatch_price (hf : ContDiff ℝ 2 f) :
    Tendsto (fun d : ℕ => (d:ℝ)^(3/2:ℝ) * bias hl d (mismatch (scale d) f))
      atTop (𝓝 0) := by
  have hd : ContDiff ℝ (1+1) f := by simpa using hf
  obtain ⟨K,hk,hp⟩ := lip_of_smooth (wall lam+2) hd.deriv'
  have hm := (stronger_first hl bey).const_mul (2*K)
  rw [mul_zero] at hm
  refine squeeze_zero_norm' ?_ hm
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hD
  have hd' : 0 < d := by omega
  have hs := scale_pos hd'
  have hu := scale_small hd'
  have hc : Continuous (mismatch (scale d) f) :=
    continuous_iff_continuousAt.mpr fun x => (mismatch_diff hf _ x).continuousAt
  have he := bias_le hl hD hc (K := 2*K*scale d^3) (by positivity) (step_price_lip hf hs hu hk hp)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)^(3/2:ℝ))]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  rw [←scale_three hd']
  ring

/-- Raw mean bias with just two continuous derivatives. A single scale pays
the two competing prices, without requiring a third derivative of the test. -/
theorem raw_two (hf : ContDiff ℝ 2 f) :
    Tendsto (fun d : ℕ => (d:ℝ)*bias hl d f) atTop (𝓝 0) := by
  have h₂ := shift_price hl bey hf (t := fun d => 2*scale d)
    (fun d hd => ⟨by linarith [scale_pos hd],by linarith [scale_small hd]⟩)
  have h₁ := shift_price hl bey hf (t := scale) (fun d hd =>
    ⟨(scale_pos hd).le,by linarith [scale_small hd]⟩)
  have h₀ := shift_price hl bey hf (t := fun _ => 0) (fun _ _ => by simp)
  have ht := ((h₂.sub h₁).sub (h₁.sub h₀)).sub (mismatch_price hl bey hf)
  simp only [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hD
  change _ = (d:ℝ)*bias hl d f
  conv_rhs =>
    lhs
    rw [←scale_two (show 0 < d by omega)]
  rw [mul_assoc,mismatch_bias hl hD hf]
  ring

#print axioms mismatch_price
#print axioms raw_two
end SixBirdsBH.Replica.Gravitational.WallInverse
