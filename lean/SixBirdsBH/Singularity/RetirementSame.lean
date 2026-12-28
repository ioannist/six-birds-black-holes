import SixBirdsBH.Singularity.RetirementShare
import SixBirdsBH.Singularity.LateRadialEscape

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Wide
open Real
variable {p : Frozen} {b r a u : ℝ} {w : Clock} (h : Wide p b)

theorem late (w : Clock) : ∀ᶠ u in atTop, w.u₂ ≤ u ∧ w.q u < 1/2 :=
  (eventually_ge_atTop _).and (w.q_zero.eventually (gt_mem_nhds (by norm_num)))

include h
theorem inner (a : ℝ) (w : Clock) (u : ℝ) (hr : 0 ≤ r) (ht : r ≤ 2*b) :
    enclosed p b a w u r = w.star*(sat (w.q u)*mbar p b r) := by
  have he : EqOn (hold p b a w u) (fun x => sat (w.q u)*rate p b x) (uIcc 0 r) := by
    rw [uIcc_of_le hr]
    intro x hx
    dsimp only [hold,share,W]
    rw [Readout.flat h.t.pos a (hx.2.trans ht),mul_one]
  rw [enclosed,intervalIntegral.integral_congr he,intervalIntegral.integral_const_mul]
  rfl

theorem late_core (a : ℝ) (hq : w.q u ≤ 1/2) (hr : 0 ≤ r) (ht : r ≤ b) :
    enclosed p b a w u r = w.star*w.q u*mbar p b r := by
  rw [h.inner a w u hr (by linarith),left hq,mul_assoc]

theorem same (a : ℝ) (hu : w.u₂ ≤ u) (hr : b ≤ r) :
    enclosed p b a w u r = Readout.enclosed p b a w u r := by
  have hb := h.t.pos
  have he : EqOn (hold p b a w u)
      (fun x => sat (w.q u*retirementRadialWeight b a cut x)*p.density x) (Ioc b r) := by
    intro x hx
    dsimp only [hold,rate,share,W]
    rw [h.density_outside (show b/2 ≤ x by linarith [hx.1])]
  have h₀ := h.hold_int a w u b
  have h₁ := h₀.symm.trans (h.hold_int a w u r)
  have hc := h.inner a w u hb.le (by linarith : b ≤ 2*b)
  rw [h.on_tube] at hc
  rw [enclosed,← intervalIntegral.integral_add_adjacent_intervals h₀ h₁,
    intervalIntegral.integral_of_le hr,setIntegral_congr_fun measurableSet_Ioc he,
    mul_add,← enclosed,hc,Readout.enclosed,fractionalEnclosedMass,w.law hu,mul_add]
end Wide

#print axioms Wide.late
#print axioms Wide.inner
#print axioms Wide.late_core
#print axioms Wide.same
end SixBirdsBH.Singularity.Retirement
