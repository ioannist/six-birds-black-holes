import SixBirdsBH.Replica.Gravitational.WallRankPrice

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

def scale (d : ℕ) := (d:ℝ)^(-(1/4):ℝ)

theorem scale_pos (hd : 0 < D) : 0 < scale D := by unfold scale;positivity
theorem scale_small (hd : 0 < D) : scale D ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd) (by norm_num)

theorem scale_two (hd : 0 < D) : (D:ℝ)^(3/2:ℝ) * (scale D)^2 = D := by
  rw [scale,←rpow_mul_natCast (Nat.cast_nonneg _),←rpow_add (by positivity)]
  norm_num

theorem scale_three (hd : 0 < D) :
    (D:ℝ)^(3/2:ℝ) * (scale D)^3 = (D:ℝ)^(3/4:ℝ) := by
  rw [scale,←rpow_mul_natCast (Nat.cast_nonneg _),←rpow_add (by positivity)]
  norm_num

include bey

theorem shift_price (hf : ContDiff ℝ 2 f) {t : ℕ → ℝ}
    (ht : ∀ d, 0 < d → t d ∈ Icc (0:ℝ) 2) :
    Tendsto (fun d : ℕ => (d:ℝ)^(3/2:ℝ) * bias hl d (shift (twice f) (t d)))
      atTop (𝓝 0) := by
  have hh := Family.shifted (n := 4) (f := twice f) (by simpa using twice_reg hf)
  obtain ⟨B,C,hbc⟩ := uniform_bias hl bey hh
  have hm := ((stronger hl bey).const_mul B).add ((distance_decay hl bey).const_mul C)
  rw [mul_zero,mul_zero,add_zero] at hm
  refine squeeze_zero_norm' ?_ hm
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hD
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)^(3/2:ℝ))]
  refine (mul_le_mul_of_nonneg_left (hbc _ (ht d (by omega)) d hD)
    (by positivity)).trans_eq ?_
  ring

#print axioms scale
#print axioms scale_pos
#print axioms scale_small
#print axioms scale_two
#print axioms scale_three
#print axioms shift_price
end SixBirdsBH.Replica.Gravitational.WallInverse
