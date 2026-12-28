import SixBirdsBH.Information.RegularizedLoss

noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Information

theorem neg_log_enclosure {x : ℝ} (hx : 0<x) : 1-x ≤ -Real.log x ∧ -Real.log x ≤ x⁻¹-1 := by
  have hu := Real.log_le_sub_one_of_pos hx
  have hl := Real.one_sub_inv_le_log_of_pos hx
  constructor <;> linarith

theorem regularization_cost_bounds (N : ℕ) (hN : 0<N) (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (1-η/N ≤ mismatchCost N η ∧ mismatchCost N η ≤ (η/N)⁻¹-1) ∧
    (1-(1-η+η/N) ≤ matchCost N η ∧ matchCost N η ≤ (1-η+η/N)⁻¹-1) := by
  have hn : (0 : ℝ)<N := by exact_mod_cast hN
  have hl : 0<η/N := div_pos hη hn
  have hm : 0<1-η+η/N := add_pos (sub_pos.mpr hη1) hl
  rw [mismatchCost_eq_neg_log N hN η hη,matchCost]
  exact ⟨neg_log_enclosure hl,neg_log_enclosure hm⟩

theorem regularization_baseline_pos (N : ℕ) (hN : 1<N) (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    0<matchCost N η := by
  have hn : (1 : ℝ)<N := by exact_mod_cast hN
  have hl : 0<η/N := div_pos hη (by linarith)
  have hm : 0<1-η+η/N := add_pos (sub_pos.mpr hη1) hl
  have hd : η/N<η := div_lt_self hη hn
  exact neg_pos.mpr (Real.log_neg hm (by linarith))

theorem regularization_gap (N : ℕ) (hN : 0<N) (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    mismatchCost N η-matchCost N η=Real.log ((1-η+η/N)/(η/N)) := by
  have hn : (0 : ℝ)<N := by exact_mod_cast hN
  have hl : 0<η/N := div_pos hη hn
  have hm : 0<1-η+η/N := add_pos (sub_pos.mpr hη1) hl
  rw [mismatchCost_eq_neg_log N hN η hη,matchCost,Real.log_div (ne_of_gt hm) (ne_of_gt hl)]
  ring

theorem regularization_gap_pos (N : ℕ) (hN : 0<N) (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    0<mismatchCost N η-matchCost N η := by
  have hn : (0 : ℝ)<N := by exact_mod_cast hN
  have hl : 0<η/N := div_pos hη hn
  have ht : η/N<1-η+η/N := by linarith
  have hg := Real.log_lt_log hl ht
  rw [mismatchCost_eq_neg_log N hN η hη,matchCost]
  linarith

theorem regularization_gap_bounds (N : ℕ) (hN : 0<N) (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    1-(η/N)/(1-η+η/N) ≤ mismatchCost N η-matchCost N η ∧
      mismatchCost N η-matchCost N η ≤ (1-η+η/N)/(η/N)-1 := by
  have hn : (0 : ℝ)<N := by exact_mod_cast hN
  have hl : 0<η/N := div_pos hη hn
  have hm : 0<1-η+η/N := add_pos (sub_pos.mpr hη1) hl
  rw [regularization_gap N hN η hη hη1]
  have hr : 0<(1-η+η/N)/(η/N) := div_pos hm hl
  exact ⟨by simpa only [inv_div] using Real.one_sub_inv_le_log_of_pos hr,
    Real.log_le_sub_one_of_pos hr⟩

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

theorem finiteLaw_entropy_nonneg (p : FiniteLaw Z) : 0≤p.entropy := by
  apply neg_nonneg.mpr
  exact Finset.sum_nonpos (fun z _ => mul_nonpos_of_nonneg_of_nonpos (p.nonneg z)
    (Real.log_nonpos (p.nonneg z) (p.mass_le_one z)))

theorem conditionalEntropy_nonneg (μ : FiniteLaw X) (q : X → Y) (P : X → FiniteLaw Z) :
    0≤conditionalEntropy μ q P :=
  Finset.sum_nonneg (fun y _ => mul_nonneg ((μ.push q).nonneg y) (finiteLaw_entropy_nonneg _))

theorem conditionalEntropy_zero_of_intrinsic_zero (μ : FiniteLaw X) (q : X → Y) (next : X → Z)
    (h : intrinsicDeficit μ q (fun x => FiniteLaw.point (next x))=0) :
    conditionalEntropy μ q (fun x => FiniteLaw.point (next x))=0 := by
  rw [deterministic_deficit_eq_entropy,ENNReal.ofReal_eq_zero] at h
  exact le_antisymm h (conditionalEntropy_nonneg _ _ _)

end SixBirdsBH.Information
