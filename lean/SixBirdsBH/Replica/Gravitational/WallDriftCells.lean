import SixBirdsBH.Replica.Gravitational.WallDriftOld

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

variable {P Q : ℕ → ℝ} {R : ℝ}

open Polynomial.Chebyshev


def diskScale (lam : ℝ) :=
  lam * (canonicalHeatPochhammer lam)^3 * (1-canonicalHeatQ lam)^2

def cellLength (lam : ℝ) (m : ℕ) (s : ℝ) := (m+s)*lam

def binAverage (lam : ℝ) (h : ℝ → ℝ) (m : ℕ) :=
  ∫ s, h (cellLength lam m s) ∂seg

def torusCoeff (b₀ : ℝ) (h : ℝ → ℝ) (m : ℕ) :=
  binAverage lam h m / (4*diskScale lam) - oldCoeff hl b₀ m

include hl

theorem disk_pos : 0 < diskScale lam := by
  have hp := (canonical_heat_pochhammer_range lam hl).1
  have hq : 0 < 1 - canonicalHeatQ lam := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))
  unfold diskScale
  positivity

theorem bin_eq (h : ℝ → ℝ) (m : ℕ) :
    binAverage lam h m =
      lam⁻¹ * ∫ L in (m:ℝ)*lam..(m+1:ℝ)*lam, h L := by
  unfold binAverage cellLength seg
  rw [←intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_comp_add_left (fun s => h (s*lam)) (m:ℝ),
    intervalIntegral.integral_comp_mul_right h hl.ne',add_zero]
  rfl

theorem bin_growth {h : ℝ → ℝ} (hh : Measurable h) {B : ℝ} (hk : 0 ≤ K)
    (hp : ∀ L, 0 ≤ L → |h L| ≤ B * exp (K*L)) :
    safeGrowth (binAverage lam h) ∧ ∀ m,
      Integrable (fun s => h (cellLength lam m s)) seg := by
  have hw (m : ℕ) : ∀ᵐ s ∂seg, ‖h (cellLength lam m s)‖ ≤ |B| * exp ((K*lam)*(m+1:ℝ)) := by
    filter_upwards [show ∀ᵐ s ∂seg, s ∈ Ioc 0 1 from ae_restrict_mem measurableSet_Ioc] with s hs
    have hu := hs.1
    rw [Real.norm_eq_abs]
    refine (hp _ (by unfold cellLength;positivity)).trans
      (mul_le_mul (le_abs_self _) (exp_le_exp.mpr ?_) (exp_pos _).le (abs_nonneg _))
    rw [cellLength,show K*lam*(m+1:ℝ) = K*((m+1:ℝ)*lam) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (add_le_add_right hs.2 _) hl.le) hk
  refine ⟨((growth_const |B|).mul (growth_exp (K*lam))).dominate ?_,?_⟩
  · intro j
    rw [binAverage,←Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (hw j)).trans
      (by rw [probReal_univ,mul_one];exact le_abs_self _)
  · intro j
    exact (integrable_const _).mono'
      (hh.comp (show Measurable (cellLength lam j) by unfold cellLength;fun_prop)).aestronglyMeasurable
      (hw j)

#print axioms diskScale
#print axioms cellLength
#print axioms binAverage
#print axioms torusCoeff
#print axioms disk_pos
#print axioms bin_eq
#print axioms bin_growth
end SixBirdsBH.Replica.Gravitational.WallInverse
