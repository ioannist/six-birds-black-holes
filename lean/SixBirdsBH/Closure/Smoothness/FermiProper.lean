import SixBirdsBH.Closure.Smoothness.FermiCone
import Mathlib.Data.Real.Sqrt

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Segment
variable {s : Data} {q T t : ℝ} (p : Segment s q T) (h : s.Ready q)
include h
def rate (z : ℝ) := Real.sqrt ((p.N z)^2 - (p.v z)^2) / p.F z
def time := ∫ z in (0:ℝ)..p.stop, p.rate z

theorem proper : p.stop*(1/8) ≤ p.time ∧ p.time ≤ p.stop*2 := by
  have hc : ContinuousOn p.v (Icc 0 p.stop) :=
    fun z hz => (p.vd z hz).continuousAt.continuousWithinAt
  have hd : ContinuousOn p.rate (Icc 0 p.stop) :=
    (Real.continuous_sqrt.comp_continuousOn ((p.nc.pow 2).sub (hc.pow 2))).div p.fc
      (fun z hz => (zero_lt_one.trans_le (p.point h hz).2.1.1).ne')
  have hh : IntervalIntegrable p.rate volume 0 p.stop := hd.intervalIntegrable_of_Icc p.duration.1
  have hb (z : ℝ) (hz : z ∈ Icc 0 p.stop) : p.rate z ∈ Icc (1/8:ℝ) 2 := by
    obtain ⟨hn,hf,_⟩ := p.point h hz
    obtain ⟨hl,hu,_⟩ := coefficients hn (p.cone h hz).le
    have hc' := zero_lt_one.trans_le hf.1
    have hr := Real.sq_sqrt (show 0 ≤ (p.N z)^2 - (p.v z)^2 by linarith)
    have h₀ := Real.sqrt_nonneg ((p.N z)^2 - (p.v z)^2)
    exact ⟨(le_div_iff₀ hc').mpr (by nlinarith [hf.2]),
      (div_le_iff₀ hc').mpr (by nlinarith [hf.1])⟩
  have h₁ := intervalIntegral.integral_mono_on p.duration.1
    (intervalIntegrable_const (c:=(1:ℝ)/8)) hh (fun z hz => (hb z hz).1)
  have h₂ := intervalIntegral.integral_mono_on p.duration.1
    hh (intervalIntegrable_const (c:=(2:ℝ))) (fun z hz => (hb z hz).2)
  simpa only [time,intervalIntegral.integral_const,sub_zero,smul_eq_mul] using And.intro h₁ h₂

end Segment

#print axioms Segment.proper
end SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
