import SixBirdsBH.Replica.Gravitational.SoftClockQuantiles
import SixBirdsBH.Replica.Gravitational.SoftClockBand

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open Real SixBirdsBH.Replica BohrThermalEmissionContinuumReturn

variable {l : ℝ} {D : ℕ}

def xAt (l u : ℝ) := bohrRawRadius l * cos (l*u)
def sigma (l u : ℝ) :=
  bohrMehlerRatio l (xAt l u) (xAt l u) 0 0 * √(bohrMehlerKernel l 0 0)
def sigmaCap (l : ℝ) := exp (bohrMehlerLogPrice l) * √(bohrMehlerKernel l 0 0)

theorem x_unit (h : 0 < l) (u : ℝ) : |xAt l u / bohrRawRadius l| ≤ 1 := by
  rw [xAt,mul_div_cancel_left₀ _ (radius_pos h).ne']
  exact abs_cos_le_one _

theorem sigma_eq (h : 0 < l) (u : ℝ) :
    sigma l u = √(bohrMehlerKernel l (xAt l u) (xAt l u)) := by
  have ht := bohr_mehler_kernel_pos h (x_unit h u) (x_unit h u)
  have he := bohr_mehler_kernel_pos h (at_zero l) (at_zero l)
  rw [sigma,bohrMehlerRatio,sqrt_div ht.le,div_mul_cancel₀ _ (sqrt_pos.mpr he).ne']

theorem sigma_cont (h : 0 < l) : Continuous (sigma l) := by
  have hu (x) : xAt l x ∈ Icc (-bohrRawRadius l) (bohrRawRadius l) := by
    have hh := x_unit h x
    rwa [abs_div,abs_of_pos (radius_pos h),div_le_one (radius_pos h),abs_le] at hh
  have hm := (bohr_mehler_ratio_continuousOn h (at_zero _) (at_zero _)).comp_continuous
    (show Continuous (fun x => (xAt l x,xAt l x)) by unfold xAt; fun_prop)
    (fun x => ⟨hu x,hu x⟩)
  exact hm.mul continuous_const

theorem sigma_le (h : 0 < l) (u : ℝ) : |sigma l u| ≤ sigmaCap l := by
  rw [sigma,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    (bohr_mehler_diagonal_ratio_bound h (x_unit h u) (at_zero _)) (sqrt_nonneg _)

def profile (l : ℝ) (D : ℕ) (u : ℝ) :=
  √(D:ℝ) * √(canonicalQEdgeProbabilityDensity l u) * sigma l u

def chartCell (h : 0 < l) (hd : 0 < D) (i : Fin D) :=
  (cell h hd i).indicator (profile l D)

theorem profile_cont (h : 0 < l) (D : ℕ) : Continuous (profile l D) :=
  (continuous_const.mul (chart_cont h).sqrt).mul (sigma_cont h)

theorem cell_int (h : 0 < l) (hd : 0 < D) (i : Fin D) :
    Integrable (chartCell h hd i) := by
  rw [chartCell,cell,integrable_indicator_iff measurableSet_Ioc]
  exact ((profile_cont h D).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem cell_sq (h : 0 < l) (hd : 0 < D) (i : Fin D) :
    MemLp (chartCell h hd i) 2 ∧
    (∫ u, chartCell h hd i u ^ 2) ≤ sigmaCap l ^ 2 := by
  let I := cell h hd i
  have hm : MeasurableSet I := measurableSet_Ioc
  have he : (fun u => chartCell h hd i u ^ 2) = I.indicator (fun u => profile l D u ^ 2) := by
    funext u
    change (I.indicator (profile l D) u)^2 = _
    by_cases hu : u ∈ I <;> simp [hu]
  have hi : IntegrableOn (fun u => profile l D u ^ 2) I :=
    (((profile_cont h D).pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  rw [memLp_two_iff_integrable_sq (cell_int h hd i).aestronglyMeasurable,he,
    integrable_indicator_iff hm,integral_indicator hm]
  refine ⟨hi,?_⟩
  have hx : IntegrableOn (canonicalQEdgeProbabilityDensity l) I :=
    ((chart_cont h).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have ht (u : ℝ) : profile l D u ^ 2 ≤
      D * canonicalQEdgeProbabilityDensity l u * (sigmaCap l)^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (sigma_le h u) 2
    rw [sq_abs] at hh
    rw [profile,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (chart_nn h _)]
    exact mul_le_mul_of_nonneg_left hh (mul_nonneg (Nat.cast_nonneg _) (chart_nn h _))
  refine (integral_mono hi ((hx.const_mul _).mul_const _) ht).trans_eq ?_
  rw [integral_mul_const,integral_const_mul,show (∫ u in I, canonicalQEdgeProbabilityDensity l u) =
    (D:ℝ)⁻¹ from (mass h hd i).2,mul_inv_cancel₀ (by positivity),one_mul]

#print axioms x_unit
#print axioms sigma_eq
#print axioms sigma_cont
#print axioms sigma_le
#print axioms profile_cont
#print axioms cell_int
#print axioms cell_sq
end SixBirdsBH.Replica.Gravitational.SoftClock
