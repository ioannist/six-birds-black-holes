import SixBirdsBH.Singularity.RetirementOccupied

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

def lowB (p : Frozen) (b P : ℝ) := floorB p b*exp (-P)
def lowN (p : Frozen) (b P : ℝ) := lowB p b P/2
def highD (p : Frozen) (b P : ℝ) := (lowN p b P)⁻¹+1

theorem positive (p : Frozen) (b P : ℝ) : 0 < lowB p b P ∧ 0 < lowN p b P :=
  let ht : 0 < lowB p b P := mul_pos (exp_pos _) (exp_pos _)
  ⟨ht,half_pos ht⟩

include h hw hb
theorem uniform (a : ℝ) (hu : Ready w P u) (hr : 0 ≤ r) :
    lowB p b P ≤ light j p b a w u r ∧ rad j p b a w u r ∈ Icc (1/2:ℝ) 2 := by
  have hn := (w.q_pos u).le
  have ht := (Readout.final_level hw).le
  have hf : 0 < floorB p b := exp_pos _
  rcases lt_or_ge r b with hs|hs
  · obtain ⟨hc,hl⟩ := hb.2 r ⟨hr,hs.le⟩
    have hh : |w.star*w.q u*(1-j.c r)| ≤ 1/2 := by
      rw [abs_mul,abs_of_nonneg (mul_nonneg ht hn)]
      exact (mul_le_mul (mul_le_of_le_one_left hn (last_level hw)) hc
        (abs_nonneg _) hn).trans hu.2.2.le
    have he : |w.q u*j.change b r| ≤ P := by
      rw [abs_mul,abs_of_nonneg hn]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hu.2.1])).trans hl
    rw [light,rad,if_pos hs,if_pos hs]
    refine ⟨mul_le_mul (h.basic a hw u h.t.pos.le).1
      (exp_le_exp.mpr (abs_le.mp he).1) (exp_pos _).le (exp_pos _).le,?_⟩
    exact ⟨by linarith [(abs_le.mp hh).2],by linarith [(abs_le.mp hh).1]⟩
  obtain ⟨hl,he⟩ := tube_value a w u hs j p
  obtain ⟨hm,hc,_⟩ := h.basic a hw u hr
  have hv : C p b a w u r ≤ 1 := (h.compact_range hw a hr u).2
  rw [hl,he]
  exact ⟨(mul_le_of_le_one_right hf.le (exp_le_one_iff.mpr (by linarith [hb.1]))).trans hm,
    by linarith,by linarith⟩

theorem speed (a : ℝ) (hu : Ready w P u) (hr : 0 ≤ r) :
    lowN p b P ≤ light j p b a w u r*rad j p b a w u r := by
  obtain ⟨hl,hc⟩ := uniform h hw hb a hu hr
  rw [lowN,div_eq_mul_one_div]
  exact mul_le_mul hl hc.1 (by norm_num) ((positive _ _ _).1.le.trans hl)
end Held

#print axioms Held.positive
#print axioms Held.uniform
#print axioms Held.speed
end SixBirdsBH.Singularity.Retirement
