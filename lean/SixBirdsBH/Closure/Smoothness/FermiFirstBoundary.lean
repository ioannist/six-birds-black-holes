import SixBirdsBH.Closure.Smoothness.FermiBend

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

/-- Only the longer, geometric chart interval is given.
Stop at the first face of the smaller test domain. -/
theorem first_boundary {T P : ℝ} {w : ℝ → ℝ} (hP : P ∈ Icc 0 T)
    (hc : ContinuousOn w (Icc 0 P)) (h₀ : 0 < w 0) (h : P = T ∨ w P ≤ 0) :
    ∃ t ∈ Icc 0 P, (t = T ∨ w t = 0) ∧ (∀ r ∈ Icc 0 t, 0 ≤ w r) ∧
      ∀ r ∈ Ico 0 t, 0 < w r := by
  let A := Icc 0 P ∩ w ⁻¹' Iic 0
  by_cases ha : A.Nonempty
  · have hh : IsClosed A := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    obtain ⟨t,ht⟩ := (isCompact_Icc.of_isClosed_subset hh inter_subset_left).exists_isLeast ha
    have hu : t ∈ Icc 0 P := ht.1.1
    have hw : w t ≤ 0 := ht.1.2
    have hs (r : ℝ) (hr : r ∈ Ico 0 t) : 0 < w r := by
      exact lt_of_not_ge (fun he => hr.2.not_ge
        (ht.2 ⟨⟨hr.1,hr.2.le.trans hu.2⟩,he⟩))
    have hr : 0 ≤ w t := by
      by_contra! hneg
      obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hu.1
        (hc.mono (Icc_subset_Icc le_rfl hu.2)) (show (0:ℝ) ∈ Icc (w t) (w 0) from
          ⟨hneg.le,h₀.le⟩)
      have hh : y < t := lt_of_le_of_ne hy.2 (by intro h'; rw [h'] at he; exact hneg.ne he)
      exact (hs y ⟨hy.1,hh⟩).ne' he
    refine ⟨t,hu,Or.inr (le_antisymm hw hr),?_,hs⟩
    intro z hz
    rcases hz.2.eq_or_lt with he|hl
    · rwa [he]
    · exact (hs z ⟨hz.1,hl⟩).le
  · have hp (t : ℝ) (ht : t ∈ Icc 0 P) : 0 < w t :=
      lt_of_not_ge (fun he => ha ⟨t,ht,he⟩)
    exact ⟨P,⟨hP.1,le_rfl⟩,Or.inl (h.resolve_right (hp _ ⟨hP.1,le_rfl⟩).not_ge),
      fun r hr => (hp r hr).le,fun r hr => hp r (Ico_subset_Icc_self hr)⟩

#print axioms first_boundary
end SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
