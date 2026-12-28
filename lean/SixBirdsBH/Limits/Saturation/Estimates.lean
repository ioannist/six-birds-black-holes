import SixBirdsBH.Limits.UniformPurity.Profile
import SixBirdsBH.Prediction.ScheduleSaturation

/-! UNCHECKED P160 draft. Actual original-law nonsaturation estimate; the single
least-time definition belongs to P153_CLASSICAL_TIME and is not duplicated. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Limits.Saturation
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Limits.UniformPurity SixBirdsBH.Limits.PurityProfileBound
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource

/-- Natural division is exactly ceil((N+q-1)/2). Entropy need not be integral. -/
theorem saturated_radiation_lower {N q t : ℕ} {s : ℕ → ℝ}
    (hs : Saturated N q s t) (hrad : s t ≤ (t : ℝ)) :
    (N+q)/2 ≤ t := by
  have hreal : (N : ℝ)+(q : ℝ) ≤ 2*(t : ℝ)+1 := by
    unfold Saturated at hs
    linarith
  have hnat : N+q ≤ 2*t+1 := by exact_mod_cast hreal
  omega

/-- Single-event finite Markov at threshold one, using actual mass weights. -/
theorem event_mass_le_mean {A : Type*} [Fintype A] (μ : FiniteLaw A)
    (X : A → ℝ) (event : A → Prop)
    (hX : ∀ a,0≤X a) (hevent : ∀ a,event a → 1≤X a) :
    eventMass μ event ≤ ∑ a,μ.mass a*X a := by
  classical
  unfold eventMass
  apply Finset.sum_le_sum
  intro a _
  by_cases he : event a
  · rw [if_pos he]
    have hm := μ.nonneg a
    have hx := hevent a he
    nlinarith
  · rw [if_neg he]
    exact mul_nonneg (μ.nonneg a) (hX a)

variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {n : ℕ} {order : P ≃ Fin (n+1)}

/-- Strict one-bit gap in the actual logarithmic entropy gives excess >1. -/
theorem strict_entropy_gap_excess (S : LegalSchedule order)
    (ρ : Density (Basis P × Basis E)) (t : Fin (n+2)) (T : ℕ)
    (hgap : 1 < (T : ℝ)-S.entropy ρ t.val) :
    1 < (2 : ℝ)^T*originalPurityAt S ρ t-1 := by
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0<originalPurityAt S ρ t := purity_pos _
  rw [original_entropy_purity] at hgap
  simp only [neg_div] at hgap
  have hquot : 1-(T : ℝ)<Real.log (originalPurityAt S ρ t)/Real.log 2 := by
    linarith
  have hprod := (lt_div_iff₀ hlog2).mp hquot
  have hlog : Real.log 2<Real.log ((2 : ℝ)^T*originalPurityAt S ρ t) := by
    rw [Real.log_mul (pow_ne_zero T (by norm_num : (2 : ℝ)≠0)) (ne_of_gt hp),Real.log_pow]
    nlinarith
  have hexp := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log (by norm_num : (0 : ℝ)<2),
    Real.exp_log (mul_pos (pow_pos (by norm_num) T) hp)] at hexp
  linarith

/-- Late nonsaturation is an actual excess event, with strict threshold. -/
theorem unsaturated_excess_gt_one (S : LegalSchedule order)
    (ρ : Density (Basis P × Basis E)) (t : Fin (n+2))
    (hcenter : n+1+Fintype.card E≤2*t.val)
    (hns : ¬Saturated (n+1) (Fintype.card E) (S.entropy ρ) t.val) :
    1<originalExcess S ρ t := by
  have ht : t.val≤n+1 := by have := t.isLt; omega
  have hcap : min t.val (n+1-t.val+Fintype.card E)=n+1-t.val+Fintype.card E :=
    Nat.min_eq_right (by omega)
  have hs : S.entropy ρ t.val<(n+1 : ℕ)- (t.val : ℝ)+Fintype.card E-1 :=
    lt_of_not_ge hns
  unfold originalExcess
  rw [hcap]
  apply strict_entropy_gap_excess
  push_cast
  rw [Nat.cast_sub ht]
  push_cast at *
  linarith

/-- Actual original sampled-once law, not a law on independently redrawn cuts. -/
theorem original_unsaturated_probability_bound
    (ρ : Density (Basis P × Basis E)) (hρ : HasPureKet ρ)
    (hq : Fintype.card E≤n+1)
    (hp : purity ρ.marginalRight=((2 : ℝ)^Fintype.card E)⁻¹)
    (t : Fin (n+2)) (hcenter : n+1+Fintype.card E≤2*t.val) :
    eventMass (scheduleLaw (order:=order)) (fun x=>
      ¬Saturated (n+1) (Fintype.card E)
        ((sampledSchedule x.1 x.2).entropy ρ) t.val)≤
      (1/2 : ℝ)^Nat.dist (2*t.val) (n+1+Fintype.card E) := by
  calc
    _≤∑ x,(scheduleLaw (order:=order)).mass x*
        originalExcess (sampledSchedule x.1 x.2) ρ t := by
      apply event_mass_le_mean
      · intro x
        exact original_excess_nonneg _ ρ hρ t
      · intro x hx
        exact le_of_lt (unsaturated_excess_gt_one _ ρ t hcenter hx)
    _≤_ := original_mean_excess_bound (order:=order) ρ hq hp t

#print axioms saturated_radiation_lower
#print axioms event_mass_le_mean
#print axioms strict_entropy_gap_excess
#print axioms unsaturated_excess_gt_one
#print axioms original_unsaturated_probability_bound
end SixBirdsBH.Limits.Saturation
