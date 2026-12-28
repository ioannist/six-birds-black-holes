import SixBirdsBH.Replica.Gravitational.WallLatentRank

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

variable {vD : ℕ → ℝ → ℝ} {S : ℝ} {x y z : ℝ}

variable (hf : ContDiff ℝ 2 f) (hr : Row b K (deriv f))


variable {U : ℕ → ℝ} (hU : control lam b₀ U)

include hU

theorem rank_cont (f : ℝ → ℝ) (i : Fin D) : Continuous (rankTerm hl b₀ f i) := by
  have hx := (raw_locations hl i).1.trans (band_inside hl).le
  unfold rankTerm
  simp_rw [field_eq]
  exact continuous_const.mul (continuous_const.mul
    (continuous_tsum (fun m => continuous_const.mul (clip_cont m lam D))
      (hU.1.mul_left ((D:ℝ)^(1/8:ℝ))) (fun m => mode_cost hl m hU hx)))

theorem frozen_cont (f : ℝ → ℝ) (D : ℕ) : Continuous (frozen hl b₀ f (D := D)) :=
  continuous_const.mul (continuous_finset_sum _ (fun i _ => rank_cont hl hU f i))

include hr in
theorem frozen_mean (hD : 2 ≤ D) (hw : wall lam ≤ b) :
    |∫ X, frozen hl b₀ f X ∂law lam D| ≤ K*((D:ℝ)⁻¹*(latentBill hl D*∑' m, U m)) := by
  have hp : (D:ℝ) ≠ 0 := by
    have : 0 < D := by omega
    positivity
  have hi (i : Fin D) :
      |∫ X, rankTerm hl b₀ f i X ∂law lam D| ≤ K*((D:ℝ)⁻¹*(latentBill hl D*∑' m, U m)) := by
    have hx := (raw_locations hl i).1.trans (band_inside hl).le
    unfold rankTerm
    rw [integral_const_mul,abs_mul]
    exact mul_le_mul (hr.size _ (hx.trans hw)) (field_mean hl hU hx hD) (abs_nonneg _) hr.nn
  unfold frozen
  rw [integral_const_mul,integral_finset_sum _ (f := fun i => rankTerm hl b₀ f i)
    (fun i _ => wall_int hl hD (rank_cont hl hU f i)),abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (D:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i _ => hi i))) (by positivity)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,
    inv_mul_cancel₀ hp,one_mul]

#print axioms rank_cont
#print axioms frozen_cont
#print axioms frozen_mean
end SixBirdsBH.Replica.Gravitational.WallInverse
