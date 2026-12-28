import SixBirdsBH.Replica.Gravitational.WallRankLift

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

variable {P Q : ℝ → ℝ → ℝ} {n : ℕ}

theorem flat_rank (hx : order lam X) (hg : ContDiff ℝ 1 g)
    (hz : EqOn g (fun _ => 0) (band (bohrRawRadius lam)))
    (hk : 0 ≤ K) (hp : Lip (wall lam) K (deriv g)) :
    |delta hl X g| ≤ K * distance2 hl X := by
  have he : (∫ x, g x ∂prob hl) = 0 := by
    refine integral_eq_zero_of_ae ?_
    exact (q_band hl).mono (fun _ h => hz h)
  rw [delta,he,sub_zero,sample,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      flat_bound (radius_pos hl) (band_inside hl).le hg hz hk hp
        (hx i) (raw_locations hl i).1))
    (inv_nonneg.mpr (Nat.cast_nonneg D))).trans_eq ?_
  rw [←Finset.mul_sum,distance2]
  ring

theorem rank_bias (hD : 2 ≤ D) (hg : ContDiff ℝ 1 g)
    (hz : EqOn g (fun _ => 0) (band (bohrRawRadius lam)))
    (hk : 0 ≤ K) (hp : Lip (wall lam) K (deriv g)) :
    |bias hl D g| ≤ K * meanDistance hl D := by
  rw [bias,meanDistance,←integral_const_mul,←Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le ((wall_int hl hD (distance_cont hl)).const_mul K)
    ((inside lam D).mono fun _ hx =>
      flat_rank hl hx hg hz hk hp)

include bey

theorem uniform_bias (h : Family 4 P) :
    ∃ B C : ℝ, ∀ t ∈ Icc (0:ℝ) 2, ∀ d : ℕ, 2 ≤ d →
      |bias hl d (P t)| ≤ B*secondCost hl d + C*meanDistance hl d := by
  obtain ⟨B,hb,hv⟩ := (h.lifts hl).slope.slope.lip (wall lam)
  obtain ⟨C,hc,hu⟩ := (h.defects hl).slope.lip (wall lam)
  refine ⟨B,C,fun t ht d hD => ?_⟩
  have hf : ContDiff ℝ 4 (P t) := by simpa using h.fiber t
  have hw := lifted hl hf
  have hm := lift_reg hl hf
  have he := price_balance hl hD hw (hm.of_le (by norm_num))
  rw [zero_base hl bey hw hm] at he
  have hr := bias_balance hl hf hD
  have hj := rank_bias hl hD (first (defect_reg hl hf)) (solves hl bey hf) hc (hu t ht)
  have hk := error_le hl hD hw.regular hb
    (square_chord (hm.of_le (by norm_num)) hb (hv t ht))
  have ha : bias hl d (P t) = error hl d (lift lam (P t)) - bias hl d (defect hl (P t)) := by
    linarith
  rw [ha]
  exact (abs_sub _ _).trans (add_le_add hk hj)

#print axioms flat_rank
#print axioms rank_bias
#print axioms uniform_bias
end SixBirdsBH.Replica.Gravitational.WallInverse
