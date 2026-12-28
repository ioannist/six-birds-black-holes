import SixBirdsBH.Prediction.GridMargins.Source

noncomputable section
namespace SixBirdsBH.Prediction.GridMargins
open SixBirdsBH.Information

theorem baseline_bounds (M : ℕ) (hM : 2≤M) (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    η/2 ≤ matchCost M η ∧ matchCost M η ≤ -Real.log (1-η) := by
  have hm : (2:ℝ)≤M := by exact_mod_cast hM
  have hpos : (0:ℝ)<M := by linarith
  have hdiv : η/(M:ℝ)≤η/2 := div_le_div_of_nonneg_left (le_of_lt hη) (by norm_num) hm
  have hp : 0<1-η+η/M := add_pos (sub_pos.mpr hη1) (div_pos hη hpos)
  have hl := (neg_log_enclosure hp).1
  constructor
  · unfold matchCost
    linarith
  · unfold matchCost
    exact neg_le_neg (Real.log_le_log (sub_pos.mpr hη1) (le_add_of_nonneg_right (div_nonneg (le_of_lt hη) (le_of_lt hpos))))

theorem informative_gap_lower (M : ℕ) (hM : 0<M) (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    Real.log (1/η) ≤ mismatchCost M η-matchCost M η ∧ 0<Real.log (1/η) := by
  have hm : (1:ℝ)≤M := by exact_mod_cast hM
  have hpos : (0:ℝ)<M := by linarith
  have hd : 0<η/(M:ℝ) := div_pos hη hpos
  have hr : 1/η ≤ (1-η+η/M)/(η/M) := by
    apply (div_le_div_iff₀ hη hd).mpr
    have hdle : η/(M:ℝ)≤η := (div_le_iff₀ hpos).mpr (by nlinarith)
    have hh := mul_nonneg (le_of_lt (sub_pos.mpr hη1)) (sub_nonneg.mpr hdle)
    nlinarith
  constructor
  · rw [regularization_gap M hM η hη hη1]
    exact Real.log_le_log (by positivity) hr
  · apply Real.log_pos
    exact (one_lt_div hη).mpr hη1

theorem one_letter_baseline (η : ℝ) : matchCost 1 η=0 := by
  simp [matchCost]

theorem mismatch_cost_unbounded (η : ℝ) (hη : 0<η) (B : ℝ) :
    ∃ M : ℕ, 2≤M ∧ B < mismatchCost M η := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max 2 (η*Real.exp B))
  have hm : (2:ℝ)<M := lt_of_le_of_lt (le_max_left _ _) hM
  have he : η*Real.exp B < (M:ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
  refine ⟨M,by exact_mod_cast (le_of_lt hm),?_⟩
  unfold mismatchCost
  rw [← Real.log_exp B]
  exact Real.log_lt_log (Real.exp_pos B) ((lt_div_iff₀ hη).mpr (by nlinarith))

#print axioms baseline_bounds
#print axioms informative_gap_lower
#print axioms one_letter_baseline
#print axioms mismatch_cost_unbounded
end SixBirdsBH.Prediction.GridMargins
