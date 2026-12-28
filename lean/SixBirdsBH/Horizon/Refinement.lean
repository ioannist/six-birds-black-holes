import SixBirdsBH.Horizon.FiberEntropy

noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Horizon
variable {H Q R : Type*} [Fintype H] [Nonempty H]
  [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]

theorem fiber_card_le_of_refinement (fine : H → Q) (coarse : H → R)
    (href : ∀ h j,fine h=fine j → coarse h=coarse j) (h : H) :
    fiberCard fine (fine h)≤fiberCard coarse (coarse h) := by
  classical
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
  exact href j h hj

/-- F39's direction: coarsening increases the hidden fiber-volume functional.
This is opposite to the direction of the pushed Shannon entropy. -/
theorem fiber_volume_le_of_refinement (fine : H → Q) (coarse : H → R)
    (href : ∀ h j,fine h=fine j → coarse h=coarse j) :
    fiberVolume fine≤fiberVolume coarse := by
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply Finset.sum_le_sum
  intro h _
  apply Real.log_le_log
  · exact_mod_cast fiber_card_positive fine h
  · exact_mod_cast fiber_card_le_of_refinement fine coarse href h

def fiberMixing (fine : H → Q) (coarse : H → R) : ℝ :=
  fiberVolume coarse-fiberVolume fine

theorem fiber_mixing_nonnegative (fine : H → Q) (coarse : H → R)
    (href : ∀ h j,fine h=fine j → coarse h=coarse j) :
    0≤fiberMixing fine coarse := sub_nonneg.mpr (fiber_volume_le_of_refinement fine coarse href)

theorem fiber_volume_strict_of_witness (fine : H → Q) (coarse : H → R)
    (href : ∀ h j,fine h=fine j → coarse h=coarse j)
    (h j : H) (hc : coarse h=coarse j) (hf : fine h≠fine j) :
    fiberVolume fine<fiberVolume coarse := by
  classical
  have hsub : (Finset.univ.filter (fun k => fine k=fine h)) ⊆
      Finset.univ.filter (fun k => coarse k=coarse h) := by
    intro k hk
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
    exact href k h hk
  have hne : (Finset.univ.filter (fun k => fine k=fine h)) ≠
      Finset.univ.filter (fun k => coarse k=coarse h) := by
    intro he
    have hj : j ∈ Finset.univ.filter (fun k => coarse k=coarse h) := by simp [hc]
    rw [← he] at hj
    exact hf (Finset.mem_filter.mp hj).2.symm
  have hcard : fiberCard fine (fine h)<fiberCard coarse (coarse h) :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)
  have hs : (∑ k,Real.log (fiberCard fine (fine k)))<
      ∑ k,Real.log (fiberCard coarse (coarse k)) := by
    apply Finset.sum_lt_sum
    · intro k _
      exact Real.log_le_log (by exact_mod_cast fiber_card_positive fine k)
        (by exact_mod_cast fiber_card_le_of_refinement fine coarse href k)
    · exact ⟨h,Finset.mem_univ h,Real.log_lt_log
        (by exact_mod_cast fiber_card_positive fine h) (by exact_mod_cast hcard)⟩
  exact mul_lt_mul_of_pos_left hs (inv_pos.mpr (by exact_mod_cast Fintype.card_pos (α:=H)))

/-- Full finite F39 zero criterion for an actual refining pair, rather than
only the special case where the fine quotient separates all histories. -/
theorem fiber_mixing_zero_iff_same_fibers (fine : H → Q) (coarse : H → R)
    (href : ∀ h j,fine h=fine j → coarse h=coarse j) :
    fiberMixing fine coarse=0 ↔ ∀ h j,coarse h=coarse j → fine h=fine j := by
  classical
  constructor
  · intro hz h j hc
    by_contra hf
    have hs := fiber_volume_strict_of_witness fine coarse href h j hc hf
    unfold fiberMixing at hz
    linarith
  · intro hrev
    have hf (h : H) : fiberCard fine (fine h)=fiberCard coarse (coarse h) := by
      unfold fiberCard
      congr 1
      ext k
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨href k h,hrev k h⟩
    unfold fiberMixing fiberVolume
    simp_rw [hf]
    exact sub_self _

theorem fiber_mixing_chain {T : Type*} [Fintype T] [DecidableEq T]
    (fine : H → Q) (middle : H → R) (coarse : H → T) :
    fiberMixing fine coarse=fiberMixing fine middle+fiberMixing middle coarse := by
  unfold fiberMixing
  ring

end SixBirdsBH.Horizon
