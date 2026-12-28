import SixBirdsBH.Replica.Gravitational.RecordKernelFullBand

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open Real

theorem col (A : Coupling D) (j : Fin D) :
    ∑ i, ‖A i j‖^2 ≤ ‖A‖^2 := by
  have he : (Aᴴ * A) j j = (↑(∑ i, ‖A i j‖^2) : ℂ) := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have h := entry_le (Aᴴ * A) j j
  rw [he,Complex.norm_real,Real.norm_of_nonneg (by positivity),Matrix.l2_opNorm_conjTranspose_mul_self,
    ← sq] at h
  exact h

def pairMax (d : ℕ) (w : Sample) :=
  ‖(fun k : Pair d => field w k.1 k.2)‖ / √(d:ℝ)

/-- The squared column sum uses the base operator bound only once
per column. The field need not have independent coordinates. -/
theorem extra_max (hd : 0 < D) (B : Coupling D) (w : Sample) :
    ‖extra B w‖ ≤ ‖B‖ * pairMax D w := by
  let Z := (fun k : Pair D => field w k.1 k.2)
  have he (j i : Fin D) :
      ‖extra B w i j‖ ^ 2 ≤ (((D:ℝ)⁻¹ * ‖Z‖)^2) * ‖B i j‖^2 := by
    rw [extra,Matrix.smul_apply,smul_eq_mul,bohrWindingSchur,norm_mul,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ (D:ℝ)⁻¹),Complex.norm_real,
      ← mul_assoc, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm Z (i,j)) (by positivity)) 2) (sq_nonneg _)
  have hu (j : Fin D) : (∑ i, ‖extra B w i j‖ ^ 2) ≤ ((D:ℝ)⁻¹ * ‖Z‖)^2 * ‖B‖^2 := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => he j i).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (col B j) (sq_nonneg _)
  have h₂ : ‖extra B w‖^2 ≤ (‖B‖ * pairMax D w)^2 := by
    refine (by_squares _).trans ((Finset.sum_le_sum (fun j _ => hu j)).trans_eq ?_)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    change _ = (‖B‖ * (‖Z‖ / √(D:ℝ)))^2
    rw [mul_pow ‖B‖,div_pow,sq_sqrt (by positivity)]
    have hx : (0:ℝ) < D := by positivity
    field_simp
  exact le_of_sq_le_sq h₂ (by unfold pairMax; positivity)

#print axioms col
#print axioms extra_max
end SixBirdsBH.Replica.Gravitational.SourceLimit
