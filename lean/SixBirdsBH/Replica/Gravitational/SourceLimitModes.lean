import SixBirdsBH.Replica.Gravitational.RecordKernelFullBand

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open Polynomial Polynomial.Chebyshev
def UnitBand (l : ℝ) (x : ListOf D) : Prop := ∀ i, |x i / bohrRawRadius l| ≤ 1

theorem coeff_nn (h : 0 < l) (k : ℕ) : 0 ≤ bohrMehlerLogCoeff l k := by
    have hq₀ : 0 ≤ canonicalHeatQ l := (Real.exp_pos _).le
    have hq₁ : canonicalHeatQ l < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
    have hqk : canonicalHeatQ l ^ (k + 1) < 1 := pow_lt_one₀ hq₀ hq₁ (Nat.succ_ne_zero k)
    have hden : 0 < 1 - canonicalHeatQ l ^ (k + 1) := sub_pos.mpr hqk
    unfold bohrMehlerLogCoeff
    positivity

theorem diag_le {x : ListOf D} (hx : UnitBand l x) (m : ℕ) :
    ‖bohrChebyshevDiag (bohrRawRadius l) x m‖ ≤ 1 := by
  rw [bohrChebyshevDiag, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  simpa only [Complex.norm_real,Real.norm_eq_abs] using abs_eval_T_real_le_one (m : ℤ) (hx i)

def changeAt (l : ℝ) (x y : ListOf D) (k : ℕ) :=
  ‖bohrChebyshevDiag (bohrRawRadius l) x (k+1) -
    bohrChebyshevDiag (bohrRawRadius l) y (k+1)‖

def costOf (l : ℝ) (x y : ListOf D) (k : ℕ) :=
  (2 * bohrMehlerLogCoeff l k) * changeAt l x y k

theorem cost_nn (h : 0 < l) (x y : ListOf D) (k : ℕ) : 0 ≤ costOf l x y k :=
  mul_nonneg (mul_nonneg zero_le_two (coeff_nn h k)) (norm_nonneg _)

theorem cost_bound (h : 0 < l) {x y : ListOf D} (hx : UnitBand l x) (hy : UnitBand l y)
    (k : ℕ) : costOf l x y k ≤ 4 * bohrMehlerLogCoeff l k := by
  have hc : changeAt l x y k ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (diag_le hx _) (diag_le hy _)).trans_eq (by norm_num))
  exact (mul_le_mul_of_nonneg_left hc (mul_nonneg zero_le_two (coeff_nn h k))).trans_eq (by ring)

theorem sum_cost (h : 0 < l) {x y : ListOf D} (hx : UnitBand l x) (hy : UnitBand l y) :
    Summable (costOf l x y) :=
  ((bohr_mehler_log_price_summable h).mul_left 4).of_nonneg_of_le
    (cost_nn h x y) (cost_bound h hx hy)

theorem both_sides {X Y : Coupling D} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (B : Coupling D) :
    ‖X * B * X - Y * B * Y‖ ≤ 2 * ‖X - Y‖ * ‖B‖ := by
  rw [show X * B * X - Y * B * Y = (X-Y) * B * X + Y * B * (X-Y) by noncomm_ring]
  have h₁ := (Matrix.l2_opNorm_mul ((X-Y)*B) X).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hx).trans (Matrix.l2_opNorm_mul _ _))
  have h₂ := (Matrix.l2_opNorm_mul (Y*B) (X-Y)).trans (mul_le_mul_of_nonneg_right
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hy)) (norm_nonneg _))
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

#print axioms coeff_nn
#print axioms cost_bound
#print axioms sum_cost
#print axioms both_sides
end SixBirdsBH.Replica.Gravitational.SourceLimit
