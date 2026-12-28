import SixBirdsBH.Singularity.RetirementGenerator

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Held
open Real Wide
variable {p : Frozen} {b r a u K : ℝ} {w : Clock} (h : Wide p b)
variable (hw : w.Fits) (hp : Priced p b) (ha : 0 ≤ a) (hk : a < p.k) (hs : MaxSlope K)
variable {j : Core} {P : ℝ} (hj : j.Regular b) (hb : j.Bound b P)

def Passage (j : Core) (p : Frozen) (b a : ℝ) (w : Clock) (d r₀ u₀ : ℝ) :=
  ∃ U : ℝ → ℝ, U r₀ = u₀ ∧
    (∀ x ≥ r₀, u₀ ≤ U x ∧ DifferentiableAt ℝ U x ∧
      let F := light j p b a w (U x) x
      let C₁ := rad j p b a w (U x) x
      let advance := deriv U x + switch d x*(F*C₁)⁻¹
      0 < advance ∧ -(F^2*C₁)*advance^2+C₁⁻¹ ≤ 0) ∧
    (∀ x ≥ b, U x = U b) ∧
    (Tendsto (fun y => ∫ x in max r₀ b..y, light j p b a w (U (max r₀ b)) x) atTop atTop ∧
    Tendsto (light j p b a w (U (max r₀ b))) atTop (𝓝 1) ∧
    Tendsto (rad j p b a w (U (max r₀ b))) atTop (𝓝 1))

include h hw
include hb in
theorem passage (a : ℝ) {d : ℝ} (hd : d ∈ Ioc 0 b) (hr : 0 ≤ r)
    (hu : ∀ v ≥ u, Ready w P v) : Passage j p b a w d r u := by
  obtain ⟨U,h₀,h₁,h₂⟩ := late_radial_escape_curve (r0:=r) (tube:=b) (u0:=u)
    (B:=light j p b a w) (C:=rad j p b a w) ((positive p b P).2)
    (switch_cont d) (range d) (fun x hx =>
      (outside hd.1 (show d/2 ≤ x by linarith [hd.1,hd.2])).1)
    (fun v hv x hx => by
      have hh := uniform h hw hb a (hu v hv) (hr.trans hx)
      exact ⟨(positive p b P).1.trans_le hh.1,lt_of_lt_of_le (by norm_num) hh.2.1⟩)
    (fun v hv x hx => speed h hw hb a (hu v hv) (hr.trans hx.1))
  refine ⟨U,h₀,?_,h₂,generator h hw a _ (le_max_right r b) j⟩
  intro x hx
  exact ⟨(h₁ x hx).1,(h₁ x hx).2.1.differentiableAt,(h₁ x hx).2.2⟩

include hj in
theorem waiting (a : ℝ) {d : ℝ} (hd : d ∈ Ioc 0 b) (hr : 0 ≤ r)
    (V : ℝ → ℝ) (v₀ seam x t₀ H uStart uLate : ℝ) :
    ∃ v u t : ℝ, v₀ ≤ v ∧ seam ≤ v ∧ uStart ≤ u ∧ uLate ≤ u ∧
      V v-2*x ≤ u ∧ t₀ ≤ t ∧ t-H = u ∧ Passage j p b a w d r u := by
  obtain ⟨P,hP⟩ := j.price hj
  let v := max v₀ seam
  obtain ⟨u,he,hu,ht,h₁,h₂⟩ :=
    ((ready w P).and ((eventually_ge_atTop uStart).and
    ((eventually_ge_atTop uLate).and ((eventually_ge_atTop (V v - 2*x)).and
    (eventually_ge_atTop (t₀-H)))))).exists
  exact ⟨v,u,u+H,le_max_left _ _,le_max_right _ _,hu,ht,h₁,by linarith,
    add_sub_cancel_right _ _,passage h hw hP a hd hr he⟩
end Held

#print axioms Held.passage
#print axioms Held.waiting
end SixBirdsBH.Singularity.Retirement
