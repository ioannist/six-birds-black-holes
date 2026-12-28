import SixBirdsBH.Replica.Gravitational.WallArcConfinement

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

theorem price_id (hD : 0 < D) :
    (D:ℝ) * (bound lam D)^2 =
      (1+2*bohrRawRadius lam)^2 * (D:ℝ)^(-(1/4:ℝ)) := by
  have hp : 0 < (D:ℝ) := by positivity
  rw [bound,mul_pow,←Real.rpow_mul_natCast hp.le,
    show -(1/4:ℝ) = 1 + (-5/8:ℝ)*(2:ℕ) by norm_num,
    Real.rpow_add hp,Real.rpow_one]
  ring

theorem cost_nn : 0 ≤ secondCost hl D := integral_nonneg fun _ => sq_nonneg _

include bey in
theorem cost_decay_seq (n : ℕ → ℕ) (hn : ∀ i, 2 ≤ n i)
    (ht : Tendsto n atTop atTop) :
    Tendsto (fun i => (n i:ℝ)*secondCost hl (n i)) atTop (𝓝 0) := by
  obtain ⟨c,hc,he⟩ := ward_uniform_rank_rigidity_tail bey hl n hn ht
  have h₁ := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop.comp ht)).const_mul ((1+2*bohrRawRadius lam)^2)
  have h₂ := (ward_rank_exponential_tail_tendsto hc 2 ht).const_mul (2*(4*wall lam)^2)
  have h₃ := h₁.add h₂
  rw [mul_zero,mul_zero,add_zero] at h₃
  refine squeeze_zero' (Eventually.of_forall fun i =>
    mul_nonneg (Nat.cast_nonneg _) (cost_nn hl)) ?_ h₃
  filter_upwards [he] with i h
  have h' : (law lam (n i)).real (bad hl (n i)) ≤
      2 * ((n i : ℝ) * exp (-(n i:ℝ)^c)) := h
  refine (mul_le_mul_of_nonneg_left ((cost_estimate hl (hn i)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h' (sq_nonneg _))))
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [mul_add,price_id (by have := hn i;omega)]
  simp only [Function.comp_apply,Real.rpow_two]
  ring

include bey in
theorem cost_decay :
    Tendsto (fun d : ℕ => (d:ℝ)*secondCost hl d) atTop (𝓝 0) := by
  let n (i : ℕ) := max 2 i
  have he : n =ᶠ[atTop] id := (eventually_ge_atTop (2:ℕ)).mono fun i hi => max_eq_right hi
  exact (cost_decay_seq hl bey n (fun i => le_max_left _ _)
    (tendsto_id.congr' he.symm)).congr' (he.mono fun i h => by change n i = i at h; rw [h])

#print axioms price_id
#print axioms cost_nn
#print axioms cost_decay_seq
#print axioms cost_decay
end SixBirdsBH.Replica.Gravitational.WallInverse
