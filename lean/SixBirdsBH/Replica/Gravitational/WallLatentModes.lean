import SixBirdsBH.Replica.Gravitational.WallLatentEnvelope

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

variable {U : ℕ → ℝ} (hU : control lam b₀ U) {x : ℝ} (hx : |x| ≤ wall lam)


include hl hU in
theorem control.nn : 0 ≤ U m :=
  (mul_nonneg (abs_nonneg _) (level_pos m hl).le).trans
    (hU.2 m 0 (by rw [abs_zero];exact (wall_pos hl).le))

include hl hU hx

theorem mode_cost (X : Fin D → ℝ) :
    ‖modeValue lam b₀ x m X‖ ≤ (D:ℝ)^(1/8:ℝ)*U m := by
  rw [Real.norm_eq_abs,modeValue,abs_mul]
  refine (mul_le_mul_of_nonneg_left (clip_bound hl m) (abs_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hU.2 m x hx) (by positivity))
  unfold threshold level
  exact le_of_eq (by ring)

theorem mode_mean (hD : 2 ≤ D) :
    ‖∫ X, modeValue lam b₀ x m X ∂law lam D‖ ≤ latentBill hl D*U m := by
  unfold modeValue
  rw [integral_const_mul,Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul_of_nonneg_left (clip_mean hl m hD) (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hU.2 m x hx) (latent_nn hl)

theorem mode_series (hD : 2 ≤ D) :
    HasSum (fun m => ∫ X, modeValue lam b₀ x m X ∂law lam D)
      (∫ X, ∑' m, modeValue lam b₀ x m X ∂law lam D) := by
  haveI := probability hl hD
  have hu := hU.1.mul_left ((D:ℝ)^(1/8:ℝ))
  exact hasSum_integral_of_dominated_convergence (fun m (_ : Fin D → ℝ) => (D:ℝ)^(1/8:ℝ)*U m)
    (fun m => (continuous_const.mul (clip_cont m lam D)).aestronglyMeasurable)
    (fun m => Eventually.of_forall (mode_cost hl m hU hx))
    (Eventually.of_forall fun _ => hu) (integrable_const _) (Eventually.of_forall fun X =>
      (Summable.of_norm_bounded hu (fun m => mode_cost hl m hU hx X)).hasSum)

theorem field_mean (hD : 2 ≤ D) :
    |∫ X, shiftField lam b₀ X x ∂law lam D| ≤ (D:ℝ)⁻¹ * (latentBill hl D * ∑' m, U m) := by
  simp_rw [field_eq]
  rw [integral_const_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (D:ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he := mode_series hl hU hx hD
  rw [←he.tsum_eq,←Real.norm_eq_abs,←tsum_mul_left]
  exact (norm_tsum_le_tsum_norm he.summable.norm).trans
    (he.summable.norm.tsum_le_tsum (fun m => mode_mean hl m hU hx hD)
      (hU.1.mul_left _))

#print axioms control.nn
#print axioms mode_cost
#print axioms mode_mean
#print axioms mode_series
#print axioms field_mean
end SixBirdsBH.Replica.Gravitational.WallInverse
