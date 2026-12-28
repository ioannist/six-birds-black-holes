import SixBirdsBH.Singularity.RetirementAtlas

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Pre
open Real
variable {r t u X : ℝ → ℝ} {s l R L : ℝ}
open Wide
variable {p : Frozen} {b a K : ℝ} {w : Clock} (h : Wide p b)
variable (hw : w.Fits) (hp : Priced p b) (ha : 0 ≤ a) (hk : a < p.k) (hs : MaxSlope K)
namespace Approach
variable (g : Approach p b a w s L)

theorem separated :
    ∃ R, ∀ x ∈ Ico s L, g.r x ≤ R+(g.t x-g.t s) := by
  obtain ⟨R,_,h₀,hx,hR⟩ := g.beyond.exists
  refine ⟨R,fun x hi => ?_⟩
  have hh : Icc s x ⊆ Ico s L := fun y hy => ⟨hy.1,hy.2.trans_lt hi.2⟩
  refine excursion hi.1 (g.radius.mono hh) (g.forward.mono hh) h₀ hx ?_
  intro d hd hr
  have he (y : ℝ) (hy : y ∈ Icc d x) := hR y (hh ⟨hd.1.trans hy.1,hy.2⟩) (hr y hy)
  have hc : MonotoneOn g.u (Icc d x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc d x) ?_ ?_ ?_
    · exact fun y hy => (he _ hy).2.2.some.clockJet.continuousAt.continuousWithinAt
    · exact fun y hy => (he _ (interior_subset hy)).2.2.some.clockJet.differentiableAt.differentiableWithinAt
    intro y hy
    let l := (he y (interior_subset hy)).2.2.some
    rw [l.clockJet.deriv]
    exact l.forward
  have hd' := left_mem_Icc.mpr hd.2
  have hx' := right_mem_Icc.mpr hd.2
  rw [(he d hd').1,(he x hx').1,add_sub_cancel_right,add_sub_cancel_right]
  exact hc hd' hx' hd.2

include h hw hp ha hk hs
theorem bounded_time : ∃ T, ∀ x ∈ Ico s L, g.t x ≤ T := by
  obtain ⟨R,hb,_,_,hR⟩ := g.beyond.exists
  obtain ⟨T,hT⟩ := g.finite_date h hb
  by_cases ht : ∀ x ∈ Ico s L, g.t x ≤ T
  · exact ⟨T,ht⟩
  push Not at ht
  obtain ⟨d,hd,he⟩ := ht
  let D := g.r d+(rem p b a K w (g.E d) (g.u d)/floorB p b)*(L-d)
  obtain ⟨T₁,hT₁⟩ := g.finite_date h (le_max_left b D)
  refine ⟨max (g.t d) T₁,fun x hx => ?_⟩
  rcases le_total x d with hd'|hd'
  · exact (g.forward hx hd hd').trans (le_max_left _ _)
  have hf (y : ℝ) (hy : y ∈ Icc d x) : Nonempty (Leg p b a w g.r g.u g.E y) := by
    have hi : y ∈ Ico s L := ⟨hd.1.trans hy.1,hy.2.trans_lt hx.2⟩
    have hh := he.trans_le (g.forward hd hi hy.1)
    exact (hR y hi (le_of_not_ge (fun hu => hh.not_ge (hT y hi hu)))).2.2
  have hy : g.r x ≤ D := Pre.radius h hw hp ha hk hs hd' hx.2.le hf
  exact (hT₁ x hx (hy.trans (le_max_right _ _))).trans (le_max_right _ _)

theorem confined :
    ∃ T D, ∀ x ∈ Ico s L, g.t x ∈ Icc (g.t s) T ∧ g.r x ≤ D := by
  obtain ⟨R,hR⟩ := g.separated
  obtain ⟨T,hT⟩ := g.bounded_time h hw hp ha hk hs
  refine ⟨T,R+(T-g.t s),fun x hx => ⟨⟨g.forward g.first hx hx.1,hT x hx⟩,?_⟩⟩
  linarith only [hR x hx,hT x hx]
end Approach
end Pre

#print axioms Pre.Approach.separated
#print axioms Pre.Approach.bounded_time
#print axioms Pre.Approach.confined
end SixBirdsBH.Singularity.Retirement
