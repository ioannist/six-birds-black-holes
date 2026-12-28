import SixBirdsBH.Replica.Gravitational.WallOrbitMark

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


variable {b₀ : ℝ} (hb₀ : 0 < b₀) (m : ℕ)

variable {P Q : ℕ → ℝ} {R T : ℝ}

open Metric
variable {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L) {e : ℕ → ℝ}


open ProbabilityTheory
variable (κ : Kernel ℝ (ℕ → ℝ)) [IsMarkovKernel κ]


theorem volume_charge (hL : 0 ≤ L) :
    L * wpVolume L ≤ ((1+4*π^2)/48) * exp (3*L) := by
  have hh : L ≤ exp L := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have he : 1 ≤ exp L := one_le_exp hL
  have hu : 1 ≤ exp L ^ 2 := one_le_pow₀ he
  have hv : wpVolume L ≤ (1+4*π^2)/48 * exp L ^ 2 := by
    unfold wpVolume
    nlinarith [pow_le_pow_left₀ hL hh 2,mul_le_mul_of_nonneg_left hu (sq_nonneg π)]
  refine (mul_le_mul hh hv (by unfold wpVolume;positivity) (exp_pos _).le).trans_eq ?_
  rw [show (3:ℝ)*L = (3:ℕ)*L by norm_num,Real.exp_nat_mul]
  ring

def profilePrice (B : ℝ) := ((1+4*π^2)/48)*exp (packingConstant B)

variable (hk : geometric κ B)

include hB hk

theorem profile_integrable (h : B ≤ L) : Integrable (contribution B) (κ L) :=
  (integrable_const _).mono' (contribution_meas B).aestronglyMeasurable
    (contribution_bound hB κ hk h)

theorem profile_bound (L : ℝ) (hL : 0 ≤ L) :
    |lengthProfile κ B L| ≤ profilePrice B * exp ((packingConstant B+3)*L) := by
  unfold lengthProfile
  by_cases hu : L ∈ Ici B
  · have hb := norm_integral_le_of_norm_le_const (contribution_bound hB κ hk hu)
    rw [probReal_univ,mul_one,Real.norm_eq_abs] at hb
    rw [indicator_of_mem hu,←mul_assoc,abs_mul,abs_of_nonneg
      (by unfold wpVolume;positivity : 0 ≤ L * wpVolume L)]
    refine (mul_le_mul (volume_charge hL) hb (abs_nonneg _) (by positivity)).trans_eq ?_
    unfold profilePrice
    rw [mul_add,mul_one,add_mul,exp_add,exp_add]
    ring
  rw [indicator_of_notMem hu,abs_zero]
  unfold profilePrice;positivity

#print axioms volume_charge
#print axioms profilePrice
#print axioms profile_integrable
#print axioms profile_bound
end SixBirdsBH.Replica.Gravitational.WallInverse
