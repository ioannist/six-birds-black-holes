import SixBirdsBH.Replica.Gravitational.SourceLimitHighPowers
import SixBirdsBH.Replica.Gravitational.SourceLimitPair

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open Real

theorem sup_power {I : Type*} [Fintype I] (v : I → ℝ) (p : ℕ) (hp : 0 < p) :
    ‖v‖^p ≤ ∑ i, ‖v i‖^p := by
  cases isEmpty_or_nonempty I with
  | inl he =>
    have hv : v = 0 := Subsingleton.elim _ _
    simp [hv,hp.ne']
  | inr he =>
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖)
      Finset.univ_nonempty
    have hu := (pi_norm_le_iff_of_nonneg (norm_nonneg (v j))).mpr
      (fun i => hmax i (Finset.mem_univ _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hu p).trans
      (Finset.single_le_sum (f := fun i => ‖v i‖^p) (fun _ _ => by positivity) hj)

variable {μ : ℕ → Measure W} [∀ d, IsProbabilityMeasure (μ d)]

theorem maximum_cost {I : ℕ → Type*} [∀ d, Fintype (I d)]
    (v : ∀ d, W → I d → ℝ)
    (hv : ∀ d i, Measurable (fun w => v d w i))
    (hcard : ∀ d, 2 ≤ d → Fintype.card (I d) ≤ d^2)
    (B : ℕ → ℝ) (hb : ∀ d, 2 ≤ d → ∀ i p,
      Integrable (fun w => ‖v d w i‖^p) (μ d) ∧ (∫ w, ‖v d w i‖^p ∂μ d) ≤ B p) :
    Small μ (fun d w => ‖v d w‖ / √(d:ℝ)) := by
  have hm (d) : Measurable (fun w => ‖v d w‖ / √(d:ℝ)) :=
    (measurable_pi_lambda _ (hv d)).norm.div_const _
  let Y (d p : ℕ) (w : W) := (‖v d w‖ / √(d:ℝ)) ^ (p*6)
  have he (d) (hd : 2 ≤ d) (p : ℕ) (hp : 0 < p) :
      Integrable (Y d p) (μ d) ∧ (∫ w, Y d p w ∂μ d) ≤ |B (p*6)| / d := by
    let m := p*6
    let g (w : W) := ∑ i, ‖v d w i‖^m
    have hg : Integrable g (μ d) := integrable_finset_sum _ fun i _ => (hb d hd i m).1
    have hh (w) : Y d p w ≤ g w / (√(d:ℝ)) ^ m := by
      dsimp only [Y,g,m]
      rw [div_pow]
      exact div_le_div_of_nonneg_right (sup_power _ _ (by omega)) (by positivity)
    have hi : Integrable (Y d p) (μ d) :=
      under ((hm d).pow_const _) (fun w => by unfold Y; positivity) hh (hg.div_const _)
    refine ⟨hi,(integral_mono hi (hg.div_const _) hh).trans ?_⟩
    rw [integral_div]
    have hc : (∫ w, g w ∂μ d) ≤ (d:ℝ)^2 * |B m| := by
      unfold g
      rw [integral_finset_sum _ (fun i _ => (hb d hd i m).1)]
      refine (Finset.sum_le_sum (fun i _ => (hb d hd i m).2.trans (le_abs_self _))).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard d hd) (abs_nonneg _)
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have h₀ : (0:ℝ) < d := lt_of_lt_of_le one_pos hd'
    have hpow : (d:ℝ)^3 ≤ (√(d:ℝ))^m := by
      have hh := pow_le_pow_right₀ (Real.one_le_sqrt.mpr hd') (show 2*3 ≤ m by omega)
      rwa [pow_mul,sq_sqrt h₀.le] at hh
    refine (div_le_div_of_nonneg_right hc (by positivity)).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow).trans_eq ?_
    change _ = |B m| / d
    field_simp
  refine by_sixth hm (fun d w => by positivity) (fun d hd p hp => (he d hd p hp).1) ?_
  intro p hp
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := |B (p*6)|)).div_atTop
    tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => by positivity))]
  exact (he d hd p hp).2

#print axioms sup_power
#print axioms maximum_cost
end SixBirdsBH.Replica.Gravitational.SourceLimit
