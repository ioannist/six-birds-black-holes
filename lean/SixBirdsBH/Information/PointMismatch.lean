import SixBirdsBH.Information.RegularizedMargins

noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsBH.Information
variable {X Z Y : Type*} [Fintype X] [Fintype Z] [DecidableEq Z]
  [Fintype Y] [DecidableEq Y]

theorem point_supported_iff (a b : Z) : SupportedBy (FiniteLaw.point a) (FiniteLaw.point b) ↔ a=b := by
  constructor
  · intro h
    by_contra hn
    have hc := h a (by simp [FiniteLaw.point,hn])
    simp [FiniteLaw.point] at hc
  · rintro rfl z hz
    exact hz

theorem point_mismatch_sum (μ : FiniteLaw X) (next a : X → Z) :
    mismatchProbability μ (fun x => FiniteLaw.point (next x)) a=
      ∑ x,if next x=a x then 0 else μ.mass x := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : next x=a x <;> simp [FiniteLaw.point,h,Ne.symm]

theorem point_mismatch_pos_iff (μ : FiniteLaw X) (next a : X → Z) :
    0<mismatchProbability μ (fun x => FiniteLaw.point (next x)) a ↔
      ∃ x,0<μ.mass x ∧ next x≠a x := by
  rw [point_mismatch_sum,Finset.sum_pos_iff_of_nonneg]
  · simp only [Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,hx⟩
      by_cases he : next x=a x
      · simp [he] at hx
      · exact ⟨x,by simpa [he] using hx,he⟩
    · rintro ⟨x,hx,he⟩
      exact ⟨x,by simpa [he] using hx⟩
  · intro x _
    split_ifs
    · exact le_rfl
    · exact μ.nonneg x

theorem point_mismatch_one (μ : FiniteLaw X) (next a : X → Z)
    (h : ∀ x,0<μ.mass x → next x≠a x) :
    mismatchProbability μ (fun x => FiniteLaw.point (next x)) a=1 := by
  rw [point_mismatch_sum,← μ.total]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : μ.mass x=0
  · simp [hx]
  · simp [h x (lt_of_le_of_ne (μ.nonneg x) (Ne.symm hx))]

theorem point_prediction_top_iff (μ : FiniteLaw X) (q : X → Y) (next : X → Z) (a : Y → Z) :
    predictiveLoss μ q (fun x => FiniteLaw.point (next x)) (fun y => FiniteLaw.point (a y))=∞ ↔
      0<mismatchProbability μ (fun x => FiniteLaw.point (next x)) (a ∘ q) := by
  simp only [predictiveLoss,weightedKL_top_iff,point_supported_iff,point_mismatch_pos_iff,
    Function.comp_apply]

theorem point_prediction_zero_iff (μ : FiniteLaw X) (q : X → Y) (next : X → Z) (a : Y → Z) :
    predictiveLoss μ q (fun x => FiniteLaw.point (next x)) (fun y => FiniteLaw.point (a y))=0 ↔
      mismatchProbability μ (fun x => FiniteLaw.point (next x)) (a ∘ q)=0 := by
  rw [predictiveLoss,weightedKL_eq_zero_iff]
  have hp := point_mismatch_pos_iff μ next (a ∘ q)
  have hn : 0≤mismatchProbability μ (fun x => FiniteLaw.point (next x)) (a ∘ q) := by
    rw [point_mismatch_sum]
    exact Finset.sum_nonneg (fun x _ => by split_ifs; exact le_rfl; exact μ.nonneg x)
  simp only [point_laws_equal_iff] at *
  constructor
  · intro h
    apply le_antisymm _ hn
    by_contra ht
    obtain ⟨x,hx,he⟩ := hp.mp (lt_of_not_ge ht)
    exact he (h x hx)
  · intro h x hx
    by_contra he
    have ht := hp.mpr ⟨x,hx,he⟩
    rw [h] at ht
    exact (lt_irrefl 0) ht

end SixBirdsBH.Information
