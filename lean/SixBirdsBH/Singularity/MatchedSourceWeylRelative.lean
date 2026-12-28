import SixBirdsBH.Singularity.MatchedSourceWeylApplication

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl

def silent (w : Box) : Box := fun i =>
  if i = 4 ∨ i = 5 ∨ i = 10 then 0 else w i

theorem silent_cost (w : Box) (h : w 9 = 0) : cost (silent w) = 0 := by
  simp [cost,price,silent,h,show (9 : Fin 15) ≠ 4 by decide,
    show (9 : Fin 15) ≠ 5 by decide,show (9 : Fin 15) ≠ 10 by decide]

/-- Comparison takes place on a box, so the zeroed jet need not
satisfy any spacetime field equation. -/
theorem relative (N : ℝ) :
    ∃ L ≥ 0, ∀ w : Box, (∀ i, |w i| ≤ N) → w 9 = 0 →
    ∀ r : ℝ, |w 4| ≤ r → |w 5| ≤ r → |w 10| ≤ r → |cost w| ≤ L*r := by
  let S := Icc (fun _ : Fin 15 => -N) (fun _ => N)
  have hc : ContDiff ℝ 1 cost := by
    unfold cost price compactness ratio
    fun_prop
  obtain ⟨L,hL⟩ := (hc.contDiffOn (s:=S)).exists_lipschitzOnWith
    one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨L,L.coe_nonneg,?_⟩
  intro w hb hz r ha hd hn
  have pos := (abs_nonneg _).trans ha
  have hw : w ∈ S :=
    ⟨fun i => (abs_le.mp (hb i)).1,fun i => (abs_le.mp (hb i)).2⟩
  have hu : ∀ i, |silent w i| ≤ N := by
    intro i
    unfold silent
    split
    · simpa only [abs_zero] using ((abs_nonneg _).trans (hb i))
    · exact hb i
  have hs : silent w ∈ S :=
    ⟨fun i => (abs_le.mp (hu i)).1,fun i => (abs_le.mp (hu i)).2⟩
  have hdist : dist w (silent w) ≤ r := by
    apply (dist_pi_le_iff pos).mpr
    intro i
    unfold silent
    split
    · rw [Real.dist_eq,sub_zero]
      next hi => rcases hi with rfl | rfl | rfl <;> assumption
    · simpa
  have hh := (hL.dist_le_mul _ hw _ hs).trans (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)
  simpa only [Real.dist_eq,silent_cost _ hz,sub_zero] using hh

end Weyl

#print axioms Weyl.silent_cost
#print axioms Weyl.relative
end SixBirdsBH.Singularity.MatchedSource
