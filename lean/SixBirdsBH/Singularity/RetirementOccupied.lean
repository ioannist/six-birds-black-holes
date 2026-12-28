import SixBirdsBH.Singularity.RetirementHeld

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

/-- Exact late branch of the occupied metric. Keep the two
physical coefficients on the WHOLE interior. -/
def light (j : Core) (p : Frozen) (b a : ℝ) (w : Clock) (u r : ℝ) :=
  if r < b then B p b a w u b * exp (w.q u*j.change b r) else B p b a w u r
def rad (j : Core) (p : Frozen) (b a : ℝ) (w : Clock) (u r : ℝ) :=
  if r < b then 1-w.star*w.q u*(1-j.c r) else C p b a w u r
def paste (j : Core) (p : Frozen) (b : ℝ) :=
  j.mass b = p.mass b

theorem tube_value (a : ℝ) (w : Clock) (u : ℝ) (hr : b ≤ r) (j : Core) (p : Frozen) :
    light j p b a w u r = B p b a w u r ∧ rad j p b a w u r = C p b a w u r := by
  simp only [light,rad,if_neg (not_lt.mpr hr),and_self]

include h
include hj in
theorem inner_value (ht : paste j p b) (a : ℝ) (hu : Ready w P u) (hr : r ∈ Icc 0 b) :
    light j p b a w u r =
      B p b a w u b*exp (-(sat (w.q u))*(∫ x in r..b, j.f x)) ∧
    rad j p b a w u r = 1-2*(w.lam u*sat (w.q u)*j.mass r)/r := by
  rw [left hu.2.1.le,w.law hu.1.le,neg_mul,← mul_neg,← j.primitive hj hr]
  rcases hr.2.eq_or_lt with he|he
  · have hh := h.late_core a hu.2.1.le h.t.pos.le (le_refl b)
    rw [h.on_tube] at hh
    rw [he,light,rad,if_neg (lt_irrefl _),if_neg (lt_irrefl _),C,hh,show j.mass b = _ from ht]
    simp [Core.change]
  rw [light,rad,if_pos he,if_pos he,j.mass_ratio hj r]
  exact ⟨rfl,by ring⟩

theorem out_value (a : ℝ) (hu : w.u₂ ≤ u) (hr : b ≤ r) (j : Core) :
    light j p b a w u r =
      exp (-(∫ x in Ioi r, sat (w.q u*retirementRadialWeight b a cut x)*p.slope x)) ∧
    rad j p b a w u r = 1-2*Readout.enclosed p b a w u r/r := by
  obtain ⟨hl,he⟩ := tube_value a w u hr j p
  have hh := h.t.pos
  exact ⟨hl.trans (h.lapse_match a w u (by linarith)),by rw [he,C,h.same a hu hr]⟩
end Held

#print axioms Held.tube_value
#print axioms Held.inner_value
#print axioms Held.out_value
end SixBirdsBH.Singularity.Retirement
