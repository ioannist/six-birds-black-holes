import SixBirdsBH.Singularity.RetirementHeldVelocity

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

def shared (j : Core) (p : Frozen) (b : ℝ) :=
  ∀ r ∈ Icc (3*b/4) b, j.mass r = p.mass r ∧ j.f r = p.slope r

include h hj
theorem overlap (ht : shared j p b) (a : ℝ) (hu : Ready w P u)
    (hr : 3*b/4 ≤ r) :
    light j p b a w u r = B p b a w u r ∧ rad j p b a w u r = C p b a w u r := by
  rcases le_total b r with hs|hs
  · exact tube_value a w u hs j p
  have h₀ := h.t.pos
  have h₁ : 0 ≤ r := by linarith
  have h₂ : paste j p b := (ht b ⟨by linarith,le_rfl⟩).1
  obtain ⟨hl,hm⟩ := inner_value h hj h₂ a hu ⟨h₁,hs⟩
  rw [left hu.2.1.le] at hl hm
  rw [w.law hu.1.le,(ht _ ⟨hr,hs⟩).1] at hm
  refine ⟨?_,?_⟩
  · have hi := slope_int h a w u
    have hc := setIntegral_union (Ioc_disjoint_Ioi_same (a:=r) (b:=b))
      measurableSet_Ioi (hi.mono_set (fun _ hx => h₁.trans_lt hx.1))
      (hi.mono_set (Ioi_subset_Ioi h₀.le))
    rw [Ioc_union_Ioi_eq_Ioi hs] at hc
    have he : EqOn (fun x => share b a w u x*fbar p b x) (fun x => w.q u*j.f x) (Ioc r b) := by
      intro x hx
      have hh := hr.trans hx.1.le
      dsimp only [share,W]
      rw [Readout.flat h₀ a (by linarith [hx.2] : x ≤ 2*b),mul_one,left hu.2.1.le,
        h.fbar_outer hh,(ht x ⟨hh,hx.2⟩).2]
    rw [setIntegral_congr_fun measurableSet_Ioc he,integral_const_mul] at hc
    rw [hl,intervalIntegral.integral_of_le hs,B,fractionalEscapeLapse,
      fractionalEscapeLapse,hc,← exp_add]
    congr 1
    ring
  rw [hm,C,h.late_core a hu.2.1.le h₁ hs,h.mass_outside (show b/2 ≤ r by linarith)]

theorem regular_axis (a : ℝ) (w : Clock) (u : ℝ) {k : ℝ} (hr : r < b)
    (hc : 1-j.c r = k*r^2) :
    rad j p b a w u r = 1-w.star*w.q u*k*r^2 ∧
    HasDerivAt (fun v => rad j p b a w v r) (-(w.star*w.dq u*k)*r^2) u := by
  simp only [rad,if_pos hr,hc,← mul_assoc]
  refine ⟨trivial,?_⟩
  simpa only [neg_mul] using
    ((((w.q_rate u).const_mul w.star).mul_const k).mul_const (r^2)).const_sub 1
end Held

#print axioms Held.overlap
#print axioms Held.regular_axis
end SixBirdsBH.Singularity.Retirement
