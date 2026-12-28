import SixBirdsBH.Replica.Gravitational.WallRankAverage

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

include bey in
theorem distance_decay_seq (n : ℕ → ℕ) (hn : ∀ i, 2 ≤ n i)
    (ht : Tendsto n atTop atTop) :
    Tendsto (fun i => (n i:ℝ)^(3/2:ℝ)*meanDistance hl (n i)) atTop (𝓝 0) := by
  obtain ⟨c,hc,he⟩ := ranked_tail bey hl n hn ht
  have h₁ := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 5/12)).comp
    (tendsto_natCast_atTop_atTop.comp ht)).const_mul 6
  have h₂ := (ward_rank_exponential_tail_tendsto hc (5/2) ht).const_mul (2*(2*wall lam)^2)
  have h₃ := h₁.add h₂
  rw [mul_zero,mul_zero,add_zero] at h₃
  refine squeeze_zero' (Eventually.of_forall fun i =>
    mul_nonneg (by positivity) (meanDistance_nn hl)) ?_ h₃
  filter_upwards [he] with i h
  have h' : (law lam (n i)).real (rare hl (n i)) ≤
      2 * ((n i : ℝ) * exp (-(n i:ℝ)^c)) := h
  refine (mul_le_mul_of_nonneg_left ((meanDistance_le hl (hn i)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h' (sq_nonneg _))))
    (by positivity)).trans_eq ?_
  have hp : 0 < (n i:ℝ) := by
    have : 0 < n i := by have := hn i;omega
    positivity
  simp only [Function.comp_apply]
  rw [show -(5/12:ℝ) = 3/2 + -(23/12) by norm_num,
    show (5/2:ℝ) = 3/2+1 by norm_num,rpow_add hp,rpow_add hp,rpow_one]
  ring

include bey in
theorem distance_decay :
    Tendsto (fun d : ℕ => (d:ℝ)^(3/2:ℝ)*meanDistance hl d) atTop (𝓝 0) := by
  let n (i : ℕ) := max 2 i
  have he : n =ᶠ[atTop] id := (eventually_ge_atTop (2:ℕ)).mono fun i hi => max_eq_right hi
  exact (distance_decay_seq hl bey n (fun i => le_max_left _ _)
    (tendsto_id.congr' he.symm)).congr' (he.mono fun i h => by change n i = i at h; rw [h])

#print axioms distance_decay_seq
#print axioms distance_decay
end SixBirdsBH.Replica.Gravitational.WallInverse
