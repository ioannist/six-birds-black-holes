import SixBirdsBH.Singularity.MatchedSourceRadialBill

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Radial
open Calendar

def amount (w : Box) : ℝ :=
  let u := w 0
  let y := w 1
  let c := w 2
  let d := w 3
  let q := ratio u c d y
  let D := -2*w 6*w 11
  let Q := -(2*c*w 11 + 3*d*u*w 11^2)
  show ℝ from -(D*q^2+u*Q*(q+1))/2 - q*w 13*(w 4+w 5*y)

theorem measured_cost (p : Motion) : p.actual p.v = amount p.box := by
  let D := -2*p.m (p.x p.v)*p.Ω
  have hc : p.C p.v = 1+p.u*D := by rw [Motion.C,compactness,p.change]; unfold D; ring
  have hq : p.q p.v = 1+p.u^2*p.Q := by rw [Motion.q,ratio,p.change,Motion.Q]; ring
  change p.ρ/2*(1-p.C p.v*(p.q p.v)^2)-_ =
    -(D*p.q p.v^2+p.u*p.Q*(p.q p.v+1))/2 -
      p.q p.v*p.E (p.x p.v)*(p.a p.v+p.b p.v*p.y p.v)
  have he : 1-p.C p.v*(p.q p.v)^2 = -p.u*(D*(p.q p.v)^2+p.u*p.Q*(p.q p.v+1)) := by
    rw [hc,hq]; ring
  rw [he]
  linear_combination -(D*(p.q p.v)^2+p.u*p.Q*(p.q p.v+1))/2*p.one

theorem point_actual {p : Calendar} {ρ : ℝ} (y : Point p ρ) (w : Seed) :
    y.outer w y.v = (y.motion w).actual y.v := by
  let z := y.motion w
  have hr : ρ = y.x y.v*(1+p.c y.v/y.x y.v^2+p.d y.v/y.x y.v^3) := by
    refine y.area.self_of_nhds.symm.trans ?_
    have := y.seed
    field_simp
  exact (Weyl.chart (a:=p.a y.v) (b:=p.b y.v) (m:=stock w.M w.d w.k (y.x y.v))
    (E:=lapse w.a w.k (y.x y.v)) z.pos y.seed hr).2

theorem amounts (N : ℝ) :
    ∃ V ≥ 0, ∀ p : Motion, p.Primitive N → p.actual p.v ≤ V := by
  let K := Motion.size N
  have hc : Continuous amount := by unfold amount ratio; fun_prop
  obtain ⟨V,hV⟩ := (isCompact_Icc (a:=fun _ : Fin 15 => -K)
    (b:=fun _ => K)).bddAbove_image hc.continuousOn
  refine ⟨max 0 V,le_max_left _ _,?_⟩
  intro p h
  have hw : p.box ∈ Icc (fun _ => -K) (fun _ => K) :=
    ⟨fun i => (abs_le.mp (p.bounds h i)).1,fun i => (abs_le.mp (p.bounds h i)).2⟩
  rw [measured_cost]
  exact (hV (mem_image_of_mem _ hw)).trans (le_max_right _ _)

end Radial
end Weyl

#print axioms Weyl.Radial.measured_cost
#print axioms Weyl.Radial.point_actual
#print axioms Weyl.Radial.amounts
end SixBirdsBH.Singularity.MatchedSource
