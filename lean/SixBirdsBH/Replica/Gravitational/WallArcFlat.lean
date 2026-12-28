import SixBirdsBH.Replica.Gravitational.WallArcFee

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

include hd in
theorem sample_price {C : ℝ} (h : ∀ i, |f (X i)| ≤ C) : |sample X f| ≤ C := by
  rw [sample,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i))
    (inv_nonneg.mpr (Nat.cast_nonneg D))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity)]

include hd in
theorem flat_sample (hx : order lam X) (hg : ContDiff ℝ 1 g)
    (hz : EqOn g (fun _ => 0) (band (bohrRawRadius lam)))
    (hk : 0 ≤ K) (hp : Lip (wall lam) K (deriv g)) :
    |delta hl X g| ≤ K * fee hl X := by
  have he : (∫ x, g x ∂prob hl) = 0 := by
    refine integral_eq_zero_of_ae ?_
    exact (q_band hl).mono (fun _ h => hz h)
  rw [delta,he,sub_zero]
  refine sample_price hd fun i => ?_
  exact (flat_bound (radius_pos hl) (band_inside hl).le hg hz hk hp
    (hx i) (raw_locations hl i).1).trans
    (mul_le_mul_of_nonneg_left (fee_rank hl hx i) hk)

include bey in
theorem flat_bias (hg : ContDiff ℝ 2 g)
    (hz : EqOn g (fun _ => 0) (band (bohrRawRadius lam))) :
    Tendsto (fun d : ℕ => (d:ℝ)*bias hl d g) atTop (𝓝 0) := by
  have hd : ContDiff ℝ (1+1) g := by simpa using hg
  obtain ⟨K,hk,hp⟩ := lip_of_smooth (wall lam) hd.deriv'
  have ht := (fee_decay hl bey).const_mul K
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hh
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_left_comm K]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [bias,meanFee,←integral_const_mul,←Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le ((fee_int hl hh).const_mul K)
    ((inside lam d).mono fun _ hx =>
      flat_sample hl (by omega) hx (first hg) hz hk hp)

#print axioms sample_price
#print axioms flat_sample
#print axioms flat_bias
end SixBirdsBH.Replica.Gravitational.WallInverse
