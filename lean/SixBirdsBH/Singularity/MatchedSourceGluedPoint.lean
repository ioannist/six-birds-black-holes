import SixBirdsBH.Singularity.MatchedSourceGluedBounds

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Calendar
variable (p : Calendar)
structure Seed where
  k : ℝ
  M : ℝ
  d : ℝ
  a : ℝ
  U : ℝ
  c : ℝ
  κ : ℝ
  L : ℝ
  slow : k ∈ Ioo (0:ℝ) 1
  tail : 0 < d
  lapse : 0 < a
  held : 0 < U
  share : 0 < c
  coupling : 0 < κ
  price : 0 < L

def Seed.bound (w : Seed) : ℝ := max 1 (max (|w.M|+w.d) (max (w.k*w.d) w.a))

structure Point (p : Calendar) (ρ : ℝ) where
  v : ℝ
  x : ℝ → ℝ
  date : v ∈ p.clock
  positive : 1 ≤ ρ
  seed : 0 < x v
  move : DifferentiableAt ℝ x v
  area : ∀ᶠ z in 𝓝 v, x z + p.c z*(x z)⁻¹ + p.d z*((x z)⁻¹)^2 = ρ

variable {p} {ρ : ℝ} (y : Point p ρ) (w : Seed)
namespace Point

def motion : Motion where
  ρ := ρ
  v := y.v
  x := y.x
  c := p.c
  d := p.d
  a := p.a
  b := p.b
  H := p.H y.v
  ν := p.ν y.v
  m := stock w.M w.d w.k
  E := lapse w.a w.k
  A := w.k*w.d*(y.x y.v)^(-w.k)
  D := w.a*(y.x y.v)^(-w.k)
  positive := y.positive
  seed := y.seed
  cold := (p.signs y.date.1).1
  flat := (p.signs y.date.1).2
  move := y.move
  held := y.area
  dc := p.dc _
  dd := p.dd _
  da := p.da _
  db := p.db _
  mass := (slow w.M w.d w.a y.seed w.slow.1).1
  lapse := (slow w.M w.d w.a y.seed w.slow.1).2

theorem chart {N : ℝ} (hn : w.bound ≤ N)
    (ht : ∀ v ∈ p.clock, |p.a v| ≤ N ∧ |p.c v| ≤ N ∧ |p.b v| ≤ N ∧
      |p.d v| ≤ N ∧ |p.H v| ≤ N ∧ |p.ν v| ≤ N) : (y.motion w).Primitive N := by
  obtain ⟨hl,hh⟩ := max_le_iff.mp hn
  obtain ⟨hm,hk⟩ := max_le_iff.mp hh
  have hx : 1 ≤ y.x y.v := y.positive.trans (y.motion w).order
  obtain ⟨hu,hj,hq,hw⟩ := seed_bounds hx w.slow.1 w.tail w.lapse hm
    (max_le_iff.mp hk).1 (max_le_iff.mp hk).2
  obtain ⟨ha,hc,hb,hd,hH,hν⟩ := ht _ y.date
  exact ⟨hl,hc,hd,ha,hb,hu,hj,hq,hH,hν,hw⟩

theorem dates {δ : ℝ} (hm : ∀ v ∈ Icc p.mid p.v₁, δ ≤ p.ν v) :
    (y.motion w).OnCalendar p.ℓ δ ∧ (0 < p.H y.v → δ ≤ p.ν y.v) := by
  refine ⟨?_,fun h => hm _ ⟨?_,y.date.2⟩⟩
  · rcases le_or_gt y.v p.v₀ with he|he
    · have hh := he.trans (p.times.1.trans p.times.2.1).le
      exact Or.inl ⟨p.nopulse hh,(p.velocity_eq hh).trans (p.fixed he).2.1,p.left he⟩
    rcases le_or_gt p.mid y.v with hu|hu
    · exact Or.inr (Or.inr (hm y.v ⟨hu,y.date.2⟩))
    have hj := hu.trans p.times.2.1
    refine Or.inr (Or.inl ⟨p.nopulse hj.le,p.v₀,p.D,p.hd,
      ⟨lt_of_not_ge (mt (p.origin y.v).mp he.not_ge),?_⟩,?_⟩)
    · exact ((p.order y.v).mpr hj.le).trans (by linarith [p.small,p.he])
    · filter_upwards [Ioo_mem_nhds he hj] with z hz
      exact ⟨(p.profile_eq hz.2.le).trans (p.opened hz.1),p.dd z⟩
  · exact p.times.2.1.le.trans (le_of_not_ge (fun hh => h.ne' (p.before _ hh)))

end Point

end Calendar
end Weyl

#print axioms Weyl.Calendar.Point.motion
#print axioms Weyl.Calendar.Point.chart
#print axioms Weyl.Calendar.Point.dates
end SixBirdsBH.Singularity.MatchedSource
