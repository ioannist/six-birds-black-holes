import SixBirdsBH.Closure.Smoothness.FermiTrajectory
import SixBirdsBH.Closure.Smoothness.FermiFirstBoundary

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Flight
variable {s : Data} {q T : ℝ} (p : Flight s q T)

theorem truncate : ∃ w : Segment s q T, w.stop ≤ p.P ∧
    w.x = p.x ∧ w.v = p.v ∧ w.ξ = p.ξ ∧ w.N = p.N ∧ w.F = p.F := by
  obtain ⟨t,ht,he,hb,hs⟩ := first_boundary p.duration p.regular p.open_start p.terminal
  have sub : Icc (0:ℝ) t ⊆ Icc 0 p.P := Icc_subset_Icc le_rfl ht.2
  have box (z : ℝ) (hz : z ∈ Icc 0 t) :
      p.x z ∈ Icc 0 (s.X q) ∧ |p.v z| ≤ 1/4 ∧ p.ξ z ≤ s.δ q := by
    simpa only [slack,le_min_iff,sub_nonneg,mem_Icc] using hb z hz
  have before (z : ℝ) (hz : z ∈ Ico 0 t) : p.ξ z < s.δ q := by
    have hh := hs z hz
    simp only [slack,lt_min_iff,sub_pos] at hh
    exact hh.2.2
  have face : t = T ∨ p.x t = 0 ∨ p.x t = s.X q ∨ |p.v t| = 1/4 ∨ p.ξ t = s.δ q := by
    obtain ⟨hx,hv,hy⟩ := box t ⟨ht.1,le_rfl⟩
    rcases he with he | he
    · exact Or.inl he
    have hh := he.le
    simp only [slack,min_le_iff,sub_nonpos,or_assoc] at hh
    exact Or.inr (hh.imp (fun h => le_antisymm h hx.1) fun h =>
      h.imp (fun h => le_antisymm hx.2 h) fun h =>
        h.imp (le_antisymm hv) (le_antisymm hy))
  exact ⟨⟨t,⟨ht.1,ht.2.trans p.duration.2⟩,p.x,p.v,p.𝒜,p.N,p.F,p.ξ,
    p.start,p.inside,p.rest,fun z hz => p.xd z (sub hz),fun z hz => p.vd z (sub hz),
    p.nc.mono sub,p.fc.mono sub,fun z hz =>
      p.jets z (sub hz) (box z hz).1 (box z hz).2.1 (box z hz).2.2,
    box,before,face⟩,ht.2,rfl,rfl,rfl,rfl,rfl⟩
end Flight

#print axioms Flight.truncate
end SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
