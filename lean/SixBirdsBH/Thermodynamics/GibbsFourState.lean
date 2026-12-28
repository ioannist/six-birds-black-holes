import SixBirdsBH.Thermodynamics.GibbsShadow

/-! Original one-row horizon catalog, with one ground microstate and three
excited microstates. All probabilities below are derived from the actual
exp-normalized law, for an arbitrary active budget. No thermal calibration. -/
noncomputable section
open scoped BigOperators Topology
namespace SixBirdsBH.Thermodynamics.GibbsFourState
open SixBirdsBH.Thermodynamics.GibbsCore
open SixBirdsBH.Thermodynamics.GibbsLimits
open SixBirdsBH.Thermodynamics.GibbsDifferential
open SixBirdsBH.Thermodynamics.GibbsEndpoints
open SixBirdsBH.Thermodynamics.GibbsPrice
open SixBirdsBH.Thermodynamics.GibbsRegimes
open SixBirdsBH.Thermodynamics.GibbsShadow

def cost (h : Fin 4) : ℝ := if h=0 then 0 else 1
def budgetRatio (b : ℝ) : ℝ := 3*(1-b)/b
def activeLambda (b : ℝ) : ℝ := Real.log (budgetRatio b)

theorem cost_nonconstant : ∃ i j,cost i≠cost j := by
  refine ⟨0,1,?_⟩
  norm_num [cost]

theorem actual_partition (lam : ℝ) : partition cost lam=1+3*Real.exp (-lam) := by
  norm_num [partition,cost,Fin.sum_univ_succ] <;> ring

theorem actual_uniform_cost : uniformCost cost=3/4 := by
  norm_num [uniformCost,meanCost,FiniteLaw.uniform,cost,Fin.sum_univ_succ]

theorem actual_ground_energy : groundEnergy cost=0 := by
  apply ground_energy_eq_of_le
  · intro h
    by_cases hh : h=0 <;> simp [cost,hh]
  · exact ⟨0,by simp [cost]⟩

theorem actual_minimizers : minimizers cost 0={0} := by
  ext h
  by_cases hh : h=0 <;> simp [minimizers,cost,hh]

theorem actual_ground_count : groundCount cost 0=1 := by
  rw [groundCount,actual_minimizers,Finset.card_singleton]

theorem active_budget (b : ℝ) (hb : 0<b) (ht : b<3/4) : b∈activeBudgets cost := by
  change groundEnergy cost<b ∧ b<uniformCost cost
  rw [actual_ground_energy,actual_uniform_cost]
  exact ⟨hb,ht⟩

theorem budget_ratio_positive (b : ℝ) (hb : 0<b) (ht : b<3/4) : 0<budgetRatio b := by
  have h1 : b<1 := lt_trans ht (by norm_num)
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr h1)) hb

theorem budget_ratio_gt_one (b : ℝ) (hb : 0<b) (ht : b<3/4) : 1<budgetRatio b := by
  apply (one_lt_div hb).mpr
  linarith

theorem active_lambda_positive (b : ℝ) (hb : 0<b) (ht : b<3/4) : 0<activeLambda b :=
  Real.log_pos (budget_ratio_gt_one b hb ht)

theorem actual_excited_weight (b : ℝ) (hb : 0<b) (ht : b<3/4) :
    Real.exp (-activeLambda b)=b/(3*(1-b)) := by
  unfold activeLambda
  rw [Real.exp_neg,Real.exp_log (budget_ratio_positive b hb ht)]
  exact inv_div _ _

theorem actual_partition_at_budget (b : ℝ) (hb : 0<b) (ht : b<3/4) :
    partition cost (activeLambda b)=1/(1-b) := by
  rw [actual_partition,actual_excited_weight b hb ht]
  have h1 : 1-b≠0 := ne_of_gt (sub_pos.mpr (lt_trans ht (by norm_num)))
  field_simp [h1]
  ring

/-- Arbitrary active budget: the ground mass is 1-b and each of the three
excited masses is b/3, as a theorem of the actual exponential law. -/
theorem actual_mass_at_budget (b : ℝ) (hb : 0<b) (ht : b<3/4) (h : Fin 4) :
    (gibbs cost (activeLambda b)).mass h = if h=0 then 1-b else b/3 := by
  change Real.exp (-activeLambda b*cost h)/partition cost (activeLambda b)=_
  rw [actual_partition_at_budget b hb ht]
  by_cases hh : h=0
  · simp [cost,hh]
  · simp only [cost,if_neg hh,mul_one]
    rw [actual_excited_weight b hb ht]
    have h1 : 1-b≠0 := ne_of_gt (sub_pos.mpr (lt_trans ht (by norm_num)))
    field_simp [h1] <;> ring

theorem actual_mass_positive (b : ℝ) (h : Fin 4) :
    0<(gibbs cost (activeLambda b)).mass h := gibbs_positive cost _ h

theorem actual_mean_at_budget (b : ℝ) (hb : 0<b) (ht : b<3/4) :
    meanCost (gibbs cost (activeLambda b)) cost=b := by
  unfold meanCost
  simp_rw [actual_mass_at_budget b hb ht]
  norm_num [cost,Fin.sum_univ_succ] <;> ring

/-- The unrestricted inverse is used only at this proved active mean. -/
theorem actual_price_at_budget (b : ℝ) (hb : 0<b) (ht : b<3/4) :
    inverseMean cost b=activeLambda b := by
  have h := price_at_mean cost cost_nonconstant (activeLambda b)
  rw [actual_mean_at_budget b hb ht] at h
  exact h

theorem actual_shadow_at_budget (b : ℝ) (hb : 0<b) (ht : b<3/4) :
    finiteShadowPrice cost cost_nonconstant b=some (activeLambda b) := by
  rw [finite_shadow_active cost cost_nonconstant b (active_budget b hb ht),
    actual_price_at_budget b hb ht]

theorem actual_unique_optimizer (b : ℝ) (hb : 0<b) (ht : b<3/4)
    (p : FiniteLaw (Fin 4)) (hp : meanCost p cost≤b) :
    p.entropy≤(gibbs cost (activeLambda b)).entropy ∧
      (p.entropy=(gibbs cost (activeLambda b)).entropy ↔ p=gibbs cost (activeLambda b)) :=
  actual_gibbs_budget_unique cost _ b (active_lambda_positive b hb ht).le
    (actual_mean_at_budget b hb ht) p hp

theorem actual_supremum_at_budget (b : ℝ) (hb : 0<b) (ht : b<3/4) :
    maxEntropy cost b=(gibbs cost (activeLambda b)).entropy := by
  apply maxEntropy_of_optimizer cost b _ (actual_mean_at_budget b hb ht).le
  exact fun p hp => (actual_unique_optimizer b hb ht p hp).1

theorem actual_value_at_budget (b : ℝ) (hb : 0<b) (ht : b<3/4) :
    maxEntropy cost b=activeLambda b*b-Real.log (1-b) := by
  rw [actual_supremum_at_budget b hb ht,actual_gibbs_entropy,
    actual_mean_at_budget b hb ht,actual_partition_at_budget b hb ht]
  simp [one_div,Real.log_inv,sub_eq_add_neg]

theorem actual_value_derivative (b : ℝ) (hb : 0<b) (ht : b<3/4) :
    HasDerivAt (maxEntropy cost) (activeLambda b) b := by
  have h := maxEntropy_hasDerivAt_active cost cost_nonconstant b (active_budget b hb ht)
  rw [actual_price_at_budget b hb ht] at h
  exact h

theorem actual_variance_at_budget (b : ℝ) (hb : 0<b) (ht : b<3/4) :
    variance (gibbs cost (activeLambda b)) cost=b*(1-b) := by
  have hsq (h : Fin 4) : (cost h)^2=cost h := by
    by_cases hh : h=0 <;> simp [cost,hh]
  rw [variance_second_moment]
  simp_rw [hsq]
  change meanCost (gibbs cost (activeLambda b)) cost-
    (meanCost (gibbs cost (activeLambda b)) cost)^2=_
  rw [actual_mean_at_budget b hb ht]
  ring

theorem actual_inverse_derivative (b : ℝ) (hb : 0<b) (ht : b<3/4) :
    HasDerivAt (inverseMean cost) (-(b*(1-b))⁻¹) b := by
  have h := price_hasDerivAt_active cost cost_nonconstant b (active_budget b hb ht)
  rw [actual_price_at_budget b hb ht,actual_variance_at_budget b hb ht] at h
  exact h

end SixBirdsBH.Thermodynamics.GibbsFourState
