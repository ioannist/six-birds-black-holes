import SixBirdsBH.Replica.Gravitational.SourceLimitMaximum
import SixBirdsBH.Replica.Gravitational.SourceLimitMatrix

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open Real

theorem latent_cost (h : 0 < l) (ha : 0 < a) :
    Small (law h ha) (fun d _ => bohrLatentScale d) := by
  refine Small.deterministic (fun d => by unfold bohrLatentScale; positivity) ?_
  have h₀ : Tendsto (fun d : ℕ => (d : ℝ)^(-7/8 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_div] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 7/8)).comp tendsto_natCast_atTop_atTop)
  exact h₀.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun _ hd => (bohr_latent_scale_exact hd).symm)

theorem gaussian_cost (h : 0 < l) (ha : 0 < a) :
    Small (law h ha) (fun d => bohrGaussianDiagonalPrice (ηAt (D := d))) ∧
    Small (law h ha) pairMax := by
  constructor
  · exact maximum_cost (I := Fin) (fun d w i => ηAt i w)
      (fun _ i => η_meas i) (fun d hd => by rw [Fintype.card_fin]; nlinarith)
      (price (diagCap l a)) (fun d hd i p => diagonal_moment h ha hd i p)
  · exact maximum_cost (I := Pair) (fun _ w k => field w k.1 k.2)
      (fun _ k => coeff_meas (k.1.val,k.2.val)) (fun d _ => by simp [Pair,sq])
      (price (pairVariance l a)) (fun _ hd k p => pair_all h ha hd k.1 k.2 p)

def limitPrice (l : ℝ) := basePrice l (offPrice l)

theorem limit_nn (l : ℝ) : 0 ≤ limitPrice l :=
  base_nn l (by unfold offPrice nativeB; positivity)

def noisePrice (l a : ℝ) (d : ℕ) (w : Sample) :=
  limitPrice l * windSum l a * bohrLatentScale d +
    diagPrice l * bohrGaussianDiagonalPrice (ηAt (D := d)) w + limitPrice l * pairMax d w

theorem noise_small (h : 0 < l) (ha : 0 < a) : Small (law h ha) (noisePrice l a) := by
  obtain ⟨hd,hp⟩ := gaussian_cost h ha
  have hw : 0 ≤ windSum l a := tsum_nonneg (weight_nn h ha)
  exact (((latent_cost h ha).scale (mul_nonneg (limit_nn l) hw)).add
    (hd.scale (show 0 ≤ diagPrice l from (exp_pos _).le))).add (hp.scale (limit_nn l))

def base (h : 0 < l) (ha : 0 < a) (R : Reference D) :=
  originalBase (law h ha D) (oldLevel l R.r) (off l R.e R.W) l a

theorem noise (h : 0 < l) (ha : 0 < a) (hd : 2 ≤ D) (R : Reference D) (w : Sample) :
    ‖Bp h ha R w - base h ha R w‖ ≤ noisePrice l a D w := by
  let μ := law h ha D
  let z := frozen μ l a D w
  let B := base h ha R w
  let X := bohrNativeAnnularModes μ (readRaw D) l w
  let Y := bohrWindingIncrement X (bohrWardModeClipPrice l) (fun n => winding l a n z) B
  let r (i) := bohrMehlerRatio l (z i) (z i) (oldLevel l R.r i) (oldLevel l R.r i)
  let A := bohrPairDiagonal (fun i => ηAt i w) r
  have hD := Nat.zero_lt_two.trans_le hd
  have hz : ∀ i, |z i / bohrRawRadius l| ≤ 1 := frozen_unit μ h w
  have hb : ‖B‖ ≤ limitPrice l :=
    base_price μ _ _ h (reference_unit h R.r) (off_le l R.e R.W) w
  have hy : ‖Y‖ ≤ limitPrice l * windSum l a * bohrLatentScale D := by
    have hu := bohr_winding_matrix_norm hD X (bohrWardModeClipPrice l) (rate l a)
      (fun n => winding l a n z) B (clip_price h)
      (fun n => winding_price h ha n z hz B) (weight_sum h ha)
    exact hu.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by unfold bohrLatentScale; positivity))
      (show 0 ≤ windSum l a from tsum_nonneg (weight_nn h ha))).trans_eq (by ring))
  have ht := diagonal_bound ηAt w r (diagPrice l) (exp_pos _).le
    (fun i => bohr_mehler_diagonal_ratio_bound h (hz i) (reference_unit h R.r i))
  have he : Bp h ha R w - base h ha R w = Y + A + extra B w := by
    have hu : Bp h ha R w = B + Y + A + extra B w := by
      simp only [Bp,byValues,oldB,bohrNativePairCoupling,bohrPairCoupling,bohrPairSchurIncrement,
        Complex.ofReal_zero,zero_smul,tsum_zero,smul_zero,add_zero]
      rfl
    rw [hu]
    change B + Y + A + extra B w - B = _
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hy ht)) ((extra_max hD B w).trans
      (mul_le_mul_of_nonneg_right hb (by unfold pairMax; positivity))))

#print axioms latent_cost
#print axioms gaussian_cost
#print axioms noise_small
#print axioms noise
end SixBirdsBH.Replica.Gravitational.SourceLimit
