import SixBirdsBH.Replica.Gravitational.SoftClockMatrixSquare
import SixBirdsBH.Replica.Gravitational.SoftClockWindSeries

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open Real

-- Two local scalar estimates from BohrPairSourceNorm.
theorem diagonal_bound {Ω : Type*} {D : ℕ} (η : Fin D → Ω → ℝ)
    (x : Ω) (ratio : Fin D → ℝ) (R : ℝ) (hR : 0 ≤ R) (h : ∀ i, |ratio i| ≤ R) :
    ‖bohrPairDiagonal (fun i => η i x) ratio‖ ≤ R * bohrGaussianDiagonalPrice η x := by
  have hprice : 0 ≤ bohrGaussianDiagonalPrice η x := by unfold bohrGaussianDiagonalPrice; positivity
  rw [bohrPairDiagonal, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (mul_nonneg hR hprice)]
  intro i
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  change |η i x| * |ratio i| / Real.sqrt (D : ℝ) ≤ R * (‖(fun j => η j x)‖ / Real.sqrt (D : ℝ))
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [mul_comm R]
  exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (fun j : Fin D => η j x) i)
    (h i) (abs_nonneg _) (norm_nonneg _)

theorem scale_square {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (hf : Measurable f) (s b : ℝ)
    (h : (∫⁻ x, ENNReal.ofReal ((f x)^2) ∂μ) ≤ ENNReal.ofReal (b^2)) :
    (∫⁻ x, ENNReal.ofReal ((s*f x)^2) ∂μ) ≤ ENNReal.ofReal ((s*b)^2) := by
  have hm : Measurable fun x => ENNReal.ofReal ((f x)^2) := ENNReal.measurable_ofReal.comp (hf.pow_const 2)
  simp_rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg s)]
  rw [lintegral_const_mul _ hm]
  exact mul_le_mul' le_rfl h

variable {D : ℕ} {l a c : ℝ} (μ : Measure Sample) (s : ListOf D) (A : Coupling D)

def basePrice (l c : ℝ) := opCost l * c
def fixedPrice (l a c : ℝ) := basePrice l c * (1 + windSum l a)
def diagPrice (l : ℝ) := exp (bohrMehlerLogPrice l)

theorem base_nn (l : ℝ) (hc : 0 ≤ c) : 0 ≤ basePrice l c := mul_nonneg (exp_pos _).le hc

theorem base_price (h : 0 < l) (hs : ∀ i, |s i / bohrRawRadius l| ≤ 1) (hc : ‖A‖ ≤ c)
    (w : Sample) : ‖originalBase μ s A l a w‖ ≤ basePrice l c :=
  (bohr_mehler_base_schur_bound h _ _ (frozen_unit μ h w) hs A).trans
    (mul_le_mul_of_nonneg_left hc (exp_pos _).le)

theorem fixed_price (h : 0 < l) (ha : 0 < a) (hd : 0 < D)
    (hs : ∀ i, |s i / bohrRawRadius l| ≤ 1) (hc : ‖A‖ ≤ c) (w : Sample) :
    ‖oldB μ s A l a w‖ ≤ fixedPrice l a c +
      diagPrice l * bohrGaussianDiagonalPrice (ηAt (D := D)) w := by
  let z := frozen μ l a D w
  let B := originalBase μ s A l a w
  let X := bohrNativeAnnularModes μ (readRaw D) l w
  let W := bohrWindingIncrement X (bohrWardModeClipPrice l) (fun n => winding l a n z) B
  let R (i) := bohrMehlerRatio l (z i) (z i) (s i) (s i)
  have hz : ∀ i, |z i / bohrRawRadius l| ≤ 1 := frozen_unit μ h w
  have hw : ‖W‖ ≤ ‖B‖ * windSum l a := uniform h ha hd X z hz B
  have hb : ‖B‖ ≤ basePrice l c := base_price μ s A h hs hc w
  have ht := diagonal_bound ηAt w R (diagPrice l) (exp_pos _).le
    (fun i => bohr_mehler_diagonal_ratio_bound h (hz i) (hs i))
  have he : oldB μ s A l a w =
      B + W + bohrPairDiagonal (fun i => ηAt i w) R := by
    simp only [oldB,bohrNativePairCoupling,bohrPairCoupling,bohrPairSchurIncrement,
      Complex.ofReal_zero,zero_smul,tsum_zero,smul_zero,add_zero]
    rfl
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hb (hw.trans (mul_le_mul_of_nonneg_right hb
      (show 0 ≤ windSum l a from tsum_nonneg (weight_nn h ha)))))) ht |>.trans_eq ?_)
  rw [fixedPrice,mul_add,mul_one]

#print axioms diagonal_bound
#print axioms scale_square
#print axioms base_nn
#print axioms base_price
#print axioms fixed_price
end SixBirdsBH.Replica.Gravitational.SoftClock
