import SixBirdsBH.Singularity.RetirementUnit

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

include h hw hp ha hk in
theorem endpoint {Y : Type*} [TopologicalSpace Y] {n : ℝ → ℝ}
    (hm : ∀ T D : ℝ, (∀ x ∈ Ico s L, g.t x ∈ Icc (g.t s) T ∧ g.r x ≤ D) →
      ∃ (j : UnitPatch Y) (F : ℝ → ℝ), j.Installed s L F g.t n) :
    ∃ T D A, ∀ x ∈ Ico s L, g.t x ∈ Icc (g.t s) T ∧ g.r x ≤ D ∧ n x ≤ A := by
  obtain ⟨K,hK⟩ := max_slope
  obtain ⟨T,D,ht⟩ := g.confined h hw hp ha hk hK
  obtain ⟨j,F,hF⟩ := hm T D ht
  obtain ⟨A,hA⟩ := j.bounded hF (fun x hx => (ht x hx).1.2)
  exact ⟨T,D,A,fun x hx => ⟨(ht x hx).1,(ht x hx).2,(hA x hx).2⟩⟩
end Approach

include h hw
theorem fixed (ha : 0 < a) {r u : ℝ} (hr : b ≤ r) (hu : u ≤ w.u₁) :
    B p b a w u r = p.lapseAt r ∧
    live p b a w r u = 1-2*(w.lam u*p.mass r)/r := by
  have hf := h.t.pos
  have he : EqOn (fun x => sat (w.q u*retirementRadialWeight b a cut x)*p.slope x)
      p.slope (Ioi r) := by
    intro x hx
    dsimp only
    rw [w.hold hu,one_mul,right (Readout.weight hf ha (hr.trans hx.le)),one_mul]
  constructor
  · rw [h.lapse_match a w u (by linarith),setIntegral_congr_fun measurableSet_Ioi he]
    rfl
  · rw [h.at_radius hw a u hr,Readout.early_mass h.t ha hu hr]
end Pre

#print axioms Pre.Approach.endpoint
#print axioms Pre.fixed
end SixBirdsBH.Singularity.Retirement
