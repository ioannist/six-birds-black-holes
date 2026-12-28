import SixBirdsBH.Information.RegularizedLaw

noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Information
variable {Y Z : Type*} [Fintype Y] [Fintype Z] [DecidableEq Z] [Nonempty Z]

def mismatchProbability (μ : FiniteLaw Y) (P : Y → FiniteLaw Z) (a : Y → Z) : ℝ :=
  ∑ y,μ.mass y*(1-(P y).mass (a y))

def averageEntropy (μ : FiniteLaw Y) (P : Y → FiniteLaw Z) : ℝ :=
  ∑ y,μ.mass y*(P y).entropy

theorem mismatchProbability_hit (μ : FiniteLaw Y) (P : Y → FiniteLaw Z) (a : Y → Z) :
    mismatchProbability μ P a = 1-∑ y,μ.mass y*(P y).mass (a y) := by
  simp only [mismatchProbability,mul_sub,mul_one,Finset.sum_sub_distrib,μ.total]

theorem mismatchProbability_bounds (μ : FiniteLaw Y) (P : Y → FiniteLaw Z) (a : Y → Z) :
    0 ≤ mismatchProbability μ P a ∧ mismatchProbability μ P a ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun y _ => mul_nonneg (μ.nonneg y) (sub_nonneg.mpr ((P y).mass_le_one _)))
  · rw [mismatchProbability_hit]
    have h : 0 ≤ ∑ y,μ.mass y*(P y).mass (a y) :=
      Finset.sum_nonneg (fun y _ => mul_nonneg (μ.nonneg y) ((P y).nonneg _))
    linarith

/-- General two-level cross-entropy calculation, including stochastic source
rows and zero-weight current rows. The kernel values are checked only where
both current and future source mass matter. -/
theorem weightedLog_two_level (μ : FiniteLaw Y) (P Q : Y → FiniteLaw Z)
    (a : Y → Z) (low high : ℝ) (hlow : 0<low) (hhigh : 0<high)
    (hrow : ∀ y,0<μ.mass y → ∀ z,(P y).mass z≠0 →
      (Q y).mass z=if z=a y then high else low) :
    weightedLog μ P Q = mismatchProbability μ P a*(-Real.log low) +
      (1-mismatchProbability μ P a)*(-Real.log high)-averageEntropy μ P := by
  have he (y : Y) : μ.mass y*logSum (P y) (Q y) =
      μ.mass y*((1-(P y).mass (a y))*(-Real.log low) +
        (P y).mass (a y)*(-Real.log high)-(P y).entropy) := by
    by_cases hy : μ.mass y=0
    · simp [hy]
    · rw [logSum_two_level _ _ _ _ _ hlow hhigh
        (hrow y (lt_of_le_of_ne (μ.nonneg y) (Ne.symm hy)))]
  unfold weightedLog
  simp_rw [he,mul_sub,mul_add]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [← mul_assoc,← Finset.sum_mul]
  change mismatchProbability μ P a*(-Real.log low) +
    (∑ y,μ.mass y*(P y).mass (a y))*(-Real.log high)-averageEntropy μ P = _
  rw [mismatchProbability_hit]
  ring

theorem weightedKL_two_level (μ : FiniteLaw Y) (P Q : Y → FiniteLaw Z)
    (a : Y → Z) (low high : ℝ) (hlow : 0<low) (hhigh : 0<high)
    (hrow : ∀ y,0<μ.mass y → ∀ z,(P y).mass z≠0 →
      (Q y).mass z=if z=a y then high else low) :
    weightedKL μ P Q = ENNReal.ofReal (mismatchProbability μ P a*(-Real.log low) +
      (1-mismatchProbability μ P a)*(-Real.log high)-averageEntropy μ P) := by
  have hs : ∀ y,0<μ.mass y → SupportedBy (P y) (Q y) := by
    intro y hy z hz
    by_contra hp
    have h := hrow y hy z hp
    rw [hz] at h
    split_ifs at h <;> linarith
  rw [weightedKL_eq_ofReal μ P Q hs,weightedLog_two_level μ P Q a low high hlow hhigh hrow]

theorem weightedKL_two_level_toReal (μ : FiniteLaw Y) (P Q : Y → FiniteLaw Z)
    (a : Y → Z) (low high : ℝ) (hlow : 0<low) (hhigh : 0<high)
    (hrow : ∀ y,0<μ.mass y → ∀ z,(P y).mass z≠0 →
      (Q y).mass z=if z=a y then high else low) :
    (weightedKL μ P Q).toReal = mismatchProbability μ P a*(-Real.log low) +
      (1-mismatchProbability μ P a)*(-Real.log high)-averageEntropy μ P := by
  have hs : ∀ y,0<μ.mass y → SupportedBy (P y) (Q y) := by
    intro y hy z hz
    by_contra hp
    have h := hrow y hy z hp
    rw [hz] at h
    split_ifs at h <;> linarith
  rw [weightedKL_two_level μ P Q a low high hlow hhigh hrow]
  apply ENNReal.toReal_ofReal
  rw [← weightedLog_two_level μ P Q a low high hlow hhigh hrow]
  exact weightedLog_nonneg μ P Q hs

theorem weighted_regularized_formula (μ : FiniteLaw Y) (P : Y → FiniteLaw Z) (a : Y → Z)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (weightedKL μ P (fun y => regularizedPoint (a y) η hη hη1)).toReal =
      mismatchProbability μ P a*mismatchCost (Fintype.card Z) η +
        (1-mismatchProbability μ P a)*matchCost (Fintype.card Z) η-averageEntropy μ P := by
  have hn : (0 : ℝ)<Fintype.card Z := by exact_mod_cast Fintype.card_pos
  rw [weightedKL_two_level_toReal μ P _ a (η/Fintype.card Z) (1-η+η/Fintype.card Z)
    (div_pos hη hn) (add_pos (sub_pos.mpr hη1) (div_pos hη hn))]
  · rw [mismatchCost_eq_neg_log _ Fintype.card_pos _ hη]
    rfl
  · intro y _ z _
    by_cases hz : z=a y <;> simp [regularizedPoint,hz]

variable {X : Type*} [Fintype X] [DecidableEq Y]

theorem conditional_mismatchProbability (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) (a : Y → Z) :
    mismatchProbability (μ.push q) (μ.conditional q P) a =
      mismatchProbability μ P (a ∘ q) := by
  rw [mismatchProbability_hit,mismatchProbability_hit]
  congr 1
  have h := conditional_expectation μ q P (fun y z => if z=a y then 1 else 0)
  simpa only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,Function.comp_apply] using h.symm

/-- A.2's full stochastic finite-law formula, including its conditional
Shannon entropy subtraction and the positive matching-row baseline. -/
theorem regularized_misspecification_formula (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) (a : Y → Z) (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (misspecification μ q P (fun y => regularizedPoint (a y) η hη hη1)).toReal =
      mismatchProbability μ P (a ∘ q)*mismatchCost (Fintype.card Z) η +
        (1-mismatchProbability μ P (a ∘ q))*matchCost (Fintype.card Z) η-conditionalEntropy μ q P := by
  rw [misspecification,weighted_regularized_formula,conditional_mismatchProbability]
  rfl

end SixBirdsBH.Information
