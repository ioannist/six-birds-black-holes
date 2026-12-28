import SixBirdsBH.Singularity.NativeWedgeReturn

/-! Uniformity at the cap needs only a lower comparison for k.
The constants below are fixed before the mean or endpoint ray. -/
noncomputable section
open MeasureTheory Set
namespace SixBirdsBH.Singularity.NativeWedge
set_option maxHeartbeats 1300000

open SixBirdsBH.Closure.Smoothness.UnifiedFourD

def start (c B D I : ℝ) := max 1 (threshold c B D I (1/4))

theorem small {c B D I m C κ : ℝ} (hi : 0 < I) (hk : 0 < κ) :
    ∃ η : ℝ, 0 < η ∧ ∀ ℓ k : ℝ, 0 < ℓ → ℓ < η → κ * ℓ⁻¹ ≤ k →
      ℓ ≤ 1 ∧ ℓ ≤ typeASmallEllMax I (start c B D I) ∧
      threshold c B D I (1/4) ≤ start c B D I ∧
      start c B D I ≤ k ∧ typeADomConst c C * m ≤ k := by
  let s := start c B D I
  have hs : 1 ≤ s := le_max_left _ _
  have hs' : 0 < s := by linarith
  let R := max s (typeADomConst c C * m)
  have hr : 0 < R := hs'.trans_le (le_max_left _ _)
  have ht : 0 < typeASmallEllMax I s := by unfold typeASmallEllMax; positivity
  refine ⟨min 1 (min (typeASmallEllMax I s) (κ/R)),by positivity,?_⟩
  intro ℓ k hp hu hc
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  have h : R ≤ k := by
    refine le_trans ?_ hc
    rw [← div_eq_mul_inv, le_div_iff₀ hp]
    linarith [(lt_div_iff₀ hr).mp h₄]
  exact ⟨h₁.le,h₃.le,le_max_right _ _,(le_max_left _ _).trans h,(le_max_right _ _).trans h⟩

theorem lower (ℓ k κ C u v m : ℝ) (hp : 0 < ℓ) (hc : 0 < C) (hκ : 0 < κ)
    (hk : κ*ℓ⁻¹ ≤ k) (hm : v = u + 2)
    (h : m ≤ -C * k^2 * ℓ ^ (-u)) :
    m ≤ -(C*κ^2) * ℓ ^ (-v) := by
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ κ*ℓ⁻¹) hk 2
  have hb : (κ*ℓ⁻¹)^2 * ℓ^(-u) = κ^2 * ℓ^(-v) := by
    rw [mul_pow,mul_assoc,inv_pow,← Real.rpow_natCast ℓ 2,← Real.rpow_neg hp.le,
      ← Real.rpow_add hp]
    congr 2
    push_cast
    linarith
  have hh := mul_le_mul_of_nonneg_right hs (Real.rpow_pos_of_pos hp (-u)).le
  rw [hb] at hh
  linarith [mul_le_mul_of_nonneg_left hh hc.le]

theorem same {ℓ k κ C E : ℝ} (hp : 0 < ℓ) (hc : 0 < C) (he : 0 < E) (hκ : 0 < κ)
    (hk : κ*ℓ⁻¹ ≤ k) (s j : Fin 2 → ℝ)
    (h : ∃ i, s i ≤ -C * k^2 * ℓ ^ (-(11/2) : ℝ) ∧ j i ≤ -E * k^2 * ℓ ^ (-(17/2) : ℝ)) :
    0 < C*κ^2 ∧ 0 < E*κ^2 ∧
    ∃ i, s i ≤ -(C*κ^2) * ℓ ^ (-(15/2) : ℝ) ∧ j i ≤ -(E*κ^2) * ℓ ^ (-(21/2) : ℝ) := by
  obtain ⟨i,hs,hj⟩ := h
  exact ⟨by positivity,by positivity,i,
    lower _ _ _ _ _ _ _ hp hc hκ hk (by norm_num) hs,
    lower _ _ _ _ _ _ _ hp he hκ hk (by norm_num) hj⟩

#print axioms small
#print axioms lower
#print axioms same
end SixBirdsBH.Singularity.NativeWedge
