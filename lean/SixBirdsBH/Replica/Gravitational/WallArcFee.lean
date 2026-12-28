import SixBirdsBH.Replica.Gravitational.WallArcJet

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

def fee (X : Fin D → ℝ) :=
  (bound lam D)^2 + (bad hl D).indicator (fun _ => (4*wall lam)^2) X

theorem fee_int (hD : 2 ≤ D) : Integrable (fee hl (D := D)) (law lam D) := by
  haveI := probability hl hD
  exact (integrable_const _).add ((integrable_const _).indicator (measurable_bad hl))

theorem fee_nn (X : Fin D → ℝ) : 0 ≤ fee hl X :=
  add_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => sq_nonneg _) _)

theorem fee_rank (hx : order lam X) (i : Fin D) :
    |X i - classicalLocation hl i|^2 ≤ fee hl X := by
  have ha := radius_pos hl
  have hw := band_inside hl
  unfold fee
  by_cases hb : X ∈ bad hl D
  · rw [indicator_of_mem hb]
    have hm := (abs_sub (X i) (classicalLocation hl i)).trans
      (add_le_add (hx i) (raw_locations hl i).1)
    exact le_add_of_nonneg_of_le (sq_nonneg _)
      (pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2)
  · rw [indicator_of_notMem hb,add_zero]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    exact (le_of_not_gt fun h => hb ⟨i,h⟩).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))

def meanFee (D : ℕ) := ∫ X, fee hl X ∂law lam D

theorem fee_estimate (hD : 2 ≤ D) :
    meanFee hl D ≤ (bound lam D)^2 + (4*wall lam)^2 * (law lam D).real (bad hl D) := by
  haveI := probability hl hD
  have hm := measurable_bad hl (D := D)
  unfold meanFee fee
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hm),
    integral_indicator hm,setIntegral_const,integral_const,probReal_univ,one_smul,
    smul_eq_mul,mul_comm]

include bey in
theorem fee_decay_seq (n : ℕ → ℕ) (hn : ∀ i, 2 ≤ n i)
    (ht : Tendsto n atTop atTop) :
    Tendsto (fun i => (n i:ℝ)*meanFee hl (n i)) atTop (𝓝 0) := by
  obtain ⟨c,hc,he⟩ := ward_uniform_rank_rigidity_tail bey hl n hn ht
  have h₁ := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop.comp ht)).const_mul ((1+2*bohrRawRadius lam)^2)
  have h₂ := (ward_rank_exponential_tail_tendsto hc 2 ht).const_mul (2*(4*wall lam)^2)
  have h₃ := h₁.add h₂
  rw [mul_zero,mul_zero,add_zero] at h₃
  refine squeeze_zero' (Eventually.of_forall fun i =>
    mul_nonneg (Nat.cast_nonneg _) (integral_nonneg (μ := law lam _) (fee_nn hl))) ?_ h₃
  filter_upwards [he] with i h
  have h' : (law lam (n i)).real (bad hl (n i)) ≤
      2 * ((n i : ℝ) * exp (-(n i:ℝ)^c)) := h
  refine (mul_le_mul_of_nonneg_left ((fee_estimate hl (hn i)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h' (sq_nonneg _))))
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [mul_add,price_id (by have := hn i;omega)]
  simp only [Function.comp_apply,Real.rpow_two]
  ring

include bey in
theorem fee_decay :
    Tendsto (fun d : ℕ => (d:ℝ)*meanFee hl d) atTop (𝓝 0) := by
  let n (i : ℕ) := max 2 i
  have he : n =ᶠ[atTop] id := (eventually_ge_atTop (2:ℕ)).mono fun i hi => max_eq_right hi
  exact (fee_decay_seq hl bey n (fun i => le_max_left _ _)
    (tendsto_id.congr' he.symm)).congr' (he.mono fun i h => by change n i = i at h; rw [h])

#print axioms fee
#print axioms fee_int
#print axioms fee_nn
#print axioms fee_rank
#print axioms meanFee
#print axioms fee_estimate
#print axioms fee_decay_seq
#print axioms fee_decay
end SixBirdsBH.Replica.Gravitational.WallInverse
