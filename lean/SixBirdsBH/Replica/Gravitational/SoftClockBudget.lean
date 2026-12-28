import SixBirdsBH.Replica.Gravitational.SoftClockSamples
import SixBirdsBH.Replica.Gravitational.SoftClockPairMoment

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open ProbabilityTheory
variable {l a : ℝ} {D : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Real

/-- A fixed second-moment constant. The diagonal price Λ comes from
the compression to the original cells and c bounds the old off-diagonal
reference operator. -/
def budget (l a c Λ : ℝ) :=
  max 1 (fixedPrice l a c + diagPrice l * √Λ + basePrice l c * √(pairVariance l a))

theorem budget_pos (l a c Λ : ℝ) : 0 < budget l a c Λ :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem moment (h : 0 < l) (ha : 0 < a) (hd : 2 ≤ D)
    (v : Fin D → E) (s : ListOf D) (A : Coupling D) {Λ c : ℝ}
    (hΛ : 0 ≤ Λ) (hv : ∀ i, ‖v i‖ ^ 2 ≤ Λ)
    (hs : ∀ i, |s i / bohrRawRadius l| ≤ 1) (hc : ‖A‖ ≤ c) :
    let μ := selected h ha v
    (∫⁻ w, ENNReal.ofReal (‖byValues μ s A l a w‖^2) ∂μ) ≤
      ENNReal.ofReal (budget l a c Λ ^ 2) := by
  intro μ
  haveI : IsProbabilityMeasure μ := (measured_source h ha hd v).1
  let Z := bohrGaussianDiagonalPrice (ηAt (D := D))
  let B := originalBase μ s A l a
  let G (w : Sample) := ‖extra (B w) w‖
  have hD : 0 < D := by omega
  have hZ : Measurable Z := by
    change Measurable (fun x : Sample => ‖(fun i : Fin D => ηAt i x)‖ / Real.sqrt (D : ℝ))
    exact ((measurable_pi_lambda _ η_meas).norm).div_const _
  have hG : Measurable G := by
    apply measured_norm (fun w => extra (B w) w)
    intro i j
    have ht : Measurable (fun w : Sample => (field w i j : ℂ)) :=
      Complex.measurable_ofReal.comp (coeff_meas (i.val,j.val))
    exact (ht.mul (base_meas (b₀ := a) μ s A h hs i j)).const_mul (Complex.ofReal ((D:ℝ)⁻¹))
  let vη (i) : ℝ≥0 := ⟨‖v i‖^2,sq_nonneg _⟩
  let L : ℝ≥0 := ⟨Λ,hΛ⟩
  have hF : (∫⁻ w, ENNReal.ofReal ((Z w)^2) ∂μ) ≤ ENNReal.ofReal ((√Λ)^2) := by
    rw [sq_sqrt hΛ]
    have hu := bohr_gaussian_diagonal_max_moment μ hD ηAt η_meas vη L
      (fun i => show (vη i : ℝ) ≤ (L : ℝ) from hv i) (diag_law h ha hd v)
    exact hu.trans_eq (by change (L:ℝ≥0∞) = ENNReal.ofReal (L:ℝ); rw [ENNReal.ofReal_coe_nnreal])
  have hg := matrixMoment μ B hD (pair_variance_nn ha)
    (base_price μ s A h hs hc) (pair_moment h ha hd v)
  have hc' := base_nn l ((norm_nonneg A).trans hc)
  have hw : 0 ≤ windSum l a := tsum_nonneg (weight_nn h ha)
  have hr : 0 ≤ fixedPrice l a c := mul_nonneg hc' (by positivity)
  have hb : 0 ≤ diagPrice l * √Λ := mul_nonneg (exp_pos _).le (sqrt_nonneg _)
  have hu : 0 ≤ basePrice l c * √(pairVariance l a) := mul_nonneg hc' (sqrt_nonneg _)
  have hm := bohr_joint_norm_price μ (fun w => ‖byValues μ s A l a w‖)
    (fun w => diagPrice l * Z w) G (hZ.const_mul _) hG _ _ _ hr hb hu
    (ae_of_all _ fun w => ⟨norm_nonneg _, (norm_add_le _ _).trans
      (add_le_add_left (fixed_price μ s A h ha hD hs hc w) _)⟩)
    (scale_square μ Z hZ _ _ hF) hg
  exact hm.trans (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (add_nonneg (add_nonneg hr hb) hu) (le_max_right _ _) _))

#print axioms budget_pos
#print axioms moment
end SixBirdsBH.Replica.Gravitational.SoftClock
