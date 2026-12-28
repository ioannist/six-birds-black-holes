import SixBirdsBH.Replica.Gravitational.BohrMehlerSchur
import SixBirdsBH.Replica.Gravitational.BohrClockCoupling

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open Real

def scale (l : ℝ) :=
  l * (canonicalHeatPochhammer l)^3 * (1-canonicalHeatQ l)^2

def unit (l : ℝ) := scale l * (selectedBohrCouplingScale (canonicalHeatQ l))^2

def reciprocal (l x y : ℝ) := (unit l * bohrMehlerKernel l x y)⁻¹

def opCost (l : ℝ) := exp (2 * bohrMehlerLogPrice l)
def inverseCost (l : ℝ) := |reciprocal l 0 0| * (opCost l)^2

theorem inverse_nn (l : ℝ) : 0 ≤ inverseCost l := by unfold inverseCost; positivity

variable {l : ℝ}

theorem scale_pos (h : 0 < l) : 0 < scale l := by
  have hh := (canonical_heat_pochhammer_range l h).1
  have he : 0 < 1-canonicalHeatQ l := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr h))
  unfold scale
  positivity

theorem unit_pos (h : 0 < l) : 0 < unit l := by
  have hq : canonicalHeatQ l < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
  have he := neg_pos.mpr (Real.log_neg (show 0 < canonicalHeatQ l from exp_pos _) hq)
  have hi := sub_pos.mpr hq
  have := scale_pos h
  unfold unit selectedBohrCouplingScale
  positivity

theorem at_zero (l : ℝ) : |0 / bohrRawRadius l| ≤ 1 := by simp

theorem atom {x y : ℝ} (h : 0 < l)
    (hx : |x / bohrRawRadius l| ≤ 1) (hy : |y / bohrRawRadius l| ≤ 1) :
    reciprocal l x y =
      reciprocal l 0 0 * bohrMehlerRatio l 0 0 x y * bohrMehlerRatio l 0 0 x y := by
  have hk := bohr_mehler_kernel_pos h (at_zero l) (at_zero l)
  have hj := bohr_mehler_kernel_pos h hx hy
  rw [mul_assoc, ← sq,bohrMehlerRatio,Real.sq_sqrt (div_pos hk hj).le]
  unfold reciprocal
  have := unit_pos h
  field_simp

theorem inverse_schur {D : ℕ} (h : 0 < l) (z : Fin D → ℝ)
    (hz : ∀ i, |z i / bohrRawRadius l| ≤ 1) (A : Matrix (Fin D) (Fin D) ℂ) :
    ‖bohrWindingSchur (fun i j => reciprocal l (z i) (z j)) A‖ ≤ inverseCost l * ‖A‖ := by
  let G := bohrMehlerBaseMatrix l (fun _ => 0) z
  have hg (C) : ‖G C‖ ≤ opCost l * ‖C‖ :=
    bohr_mehler_base_schur_bound h _ z (fun _ => at_zero l) hz _
  have hid : bohrWindingSchur (fun i j => reciprocal l (z i) (z j)) A =
      (reciprocal l 0 0 : ℂ) • G (G A) := by
    ext i j
    simp only [G,bohrMehlerBaseMatrix,bohrWindingSchur,smul_apply,smul_eq_mul,
      atom h (hz i) (hz j),Complex.ofReal_mul,mul_assoc]
  rw [hid,norm_smul,Complex.norm_real,Real.norm_eq_abs,inverseCost,mul_assoc,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hg _).trans (mul_le_mul_of_nonneg_left (hg _)
    (exp_pos _).le)) (abs_nonneg _)

#print axioms inverse_nn
#print axioms scale_pos
#print axioms unit_pos
#print axioms at_zero
#print axioms atom
#print axioms inverse_schur
end SixBirdsBH.Replica.Gravitational.SoftClock
