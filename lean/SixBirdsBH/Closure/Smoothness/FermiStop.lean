import SixBirdsBH.Closure.Smoothness.FermiCone
import SixBirdsBH.Closure.Smoothness.FermiUnits

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Segment
variable {s : Data} {q T t : ℝ} (p : Segment s q T) (h : s.Ready q)
include h

theorem stretch (ht : t ∈ Icc 0 p.stop) :
    p.x 0 * Real.cosh (Real.sqrt s.k * t) ≤ p.x t :=
  hyperbolic_comparison_on_Icc p.x p.v p.𝒜 (p.x 0) s.k p.stop s.kp p.duration.1
    rfl p.rest p.xd p.vd
    (fun z hz => (p.point h (Ioo_subset_Icc_self hz)).2.2.2.1) t ht

/-- No positive-length extension after the first boundary is needed. -/
theorem hit (hd : s.δ q / s.m ≤ p.x 0 * Real.cosh (Real.sqrt s.k * T)) :
    0 < p.stop ∧ p.ξ p.stop = s.δ q := by
  have ht : p.stop ∈ Icc 0 p.stop := ⟨p.duration.1,le_rfl⟩
  have edge (hx : s.X q ≤ p.x p.stop) : p.ξ p.stop = s.δ q := by
    have hh := (div_le_iff₀ s.slope).mp hx
    rw [mul_comm] at hh
    exact le_antisymm (p.box p.stop ht).2.2 (hh.trans (p.point h ht).2.2.1)
  have he : p.ξ p.stop = s.δ q := by
    rcases p.face with hT|hl|hr|hv|hs
    · apply edge
      exact (by rw [hT]; exact hd : s.X q ≤ p.x 0 *
        Real.cosh (Real.sqrt s.k * p.stop)).trans (p.stretch h ht)
    · exact False.elim ((p.positive h ht).ne' hl)
    · exact edge hr.ge
    · exact False.elim ((p.cone h ht).ne hv)
    · exact hs
  have hs : p.stop ≠ 0 := by
    intro hz
    rw [hz] at he
    exact p.inside.ne he
  exact ⟨lt_of_le_of_ne p.duration.1 (Ne.symm hs),he⟩

end Segment

#print axioms Segment.stretch
#print axioms Segment.hit
end SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
