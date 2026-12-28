import SixBirdsBH.Replica.Gravitational.WallMehlerRaw
import SixBirdsBH.Replica.Gravitational.BohrNativeCouplingMoment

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
theorem clip_distance_seq (n : ℕ → ℕ) (hn : ∀ i, 2 ≤ n i)
    (ht : Tendsto n atTop atTop) :
    Tendsto (fun i => (n i:ℝ)^(15/8:ℝ)*meanDistance hl (n i)) atTop (𝓝 0) := by
  obtain ⟨c,hc,he⟩ := ranked_tail bey hl n hn ht
  have h₁ := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/24)).comp
    (tendsto_natCast_atTop_atTop.comp ht)).const_mul 6
  have h₂ := (ward_rank_exponential_tail_tendsto hc (23/8) ht).const_mul (2*(2*wall lam)^2)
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
  rw [show -(1/24:ℝ) = 15/8 + -(23/12) by norm_num,
    show (23/8:ℝ) = 15/8+1 by norm_num,rpow_add hp,rpow_add hp,rpow_one]
  ring

include bey in
theorem clip_distance :
    Tendsto (fun d : ℕ => (d:ℝ)^(15/8:ℝ)*meanDistance hl d) atTop (𝓝 0) := by
  let n (i : ℕ) := max 2 i
  have he : n =ᶠ[atTop] id := (eventually_ge_atTop (2:ℕ)).mono fun i hi => max_eq_right hi
  exact (clip_distance_seq hl bey n (fun i => le_max_left _ _)
    (tendsto_id.congr' he.symm)).congr' (he.mono fun i h => by change n i = i at h; rw [h])

include bey

theorem clip_budget :
    Tendsto (fun d : ℕ => (d:ℝ)^(15/8:ℝ)*secondCost hl d) atTop (𝓝 0) := by
  have ht := ((clip_distance hl bey).const_mul 2).add
    (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp
      tendsto_natCast_atTop_atTop).const_mul (8*(bohrRawRadius lam)^2))
  rw [mul_zero,mul_zero,add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    mul_nonneg (by positivity) (cost_nn hl)) ?_ ht
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hD
  have hp : (0:ℝ) < d := by
    have : 0 < d := by omega
    positivity
  refine (mul_le_mul_of_nonneg_left (cost_mean hl hD) (by positivity)).trans_eq ?_
  simp only [Function.comp_apply]
  rw [show -(1/8:ℝ) = 15/8 + (-1)*(2:ℕ) by norm_num,rpow_add hp,
    rpow_mul_natCast hp.le,rpow_neg_one]
  ring

#print axioms clip_distance_seq
#print axioms clip_distance
#print axioms clip_budget
end SixBirdsBH.Replica.Gravitational.WallInverse
