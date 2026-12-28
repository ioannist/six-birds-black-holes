import SixBirdsBH.Replica.Gravitational.SoftClockWinding
import Mathlib.Analysis.SpecialFunctions.Log.Summable

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open Real

theorem det_meas {a : ℝ} (ha : 0 < a) :
    Measurable fun x : ℝ => bohrEmptyScalarPartition (max a x) := by
  let f (n : ℕ) (x : ℝ) := 1 - (canonicalHeatQ (max a x))^(n+2)
  have he (x : ℝ) : Multipliable (fun n => f n x) := by
    let q := canonicalHeatQ (max a x)
    have hq : 0 < q := exp_pos _
    have hu : q < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (ha.trans_le (le_max_left _ _)))
    have hh : Summable (fun n : ℕ => -(q^(n+2))) :=
      ((summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one hq.le hu)).neg
    simpa only [f,q,sub_eq_add_neg] using Real.multipliable_one_add_of_summable hh
  have hm (n : ℕ) : Measurable (fun x => ∏ i ∈ Finset.range n, f i x) := by
    apply Finset.measurable_prod
    intro i _
    unfold f canonicalHeatQ
    fun_prop
  unfold bohrEmptyScalarPartition
  apply Measurable.inv
  exact measurable_of_tendsto_metrizable hm
    (tendsto_pi_nhds.mpr fun x => (he x).hasProd.tendsto_prod_nat)

def lengthCap (l a : ℝ) := a + 1 + max (log (1/l)) 0 / 4

theorem cap_ge (l a : ℝ) : a ≤ lengthCap l a := by
  unfold lengthCap
  linarith [le_max_right (log (1/l)) 0]

def fourier (b : ℝ) (n : ℕ) (k l : ℝ) :=
  kernel b (fun d => cos (2 * π * n * d / b)) k l

theorem fourier_le {b : ℝ} (hb : 0 ≤ b) (n : ℕ) (k l : ℝ) :
    |fourier b n k l| ≤ b := by
  simpa only [one_mul] using kernel_le (C := 1) hb (F := fun d => cos (2 * π * n * d / b))
    (fun d _ => abs_cos_le_one _) k l

theorem fourier_meas {W : Type*} [MeasurableSpace W] {k l b : W → ℝ} {n : W → ℕ}
    (hb : Measurable b) (hn : Measurable n) (hk : Measurable k) (hl : Measurable l) :
    Measurable fun w => fourier (b w) (n w) (k w) (l w) :=
  kernel_meas (F := fun w d => cos (2 * π * n w * d / b w)) hb hk hl (by fun_prop)

#print axioms det_meas
#print axioms cap_ge
#print axioms fourier_le
#print axioms fourier_meas
end SixBirdsBH.Replica.Gravitational.SoftClock
