import SixBirdsBH.Singularity.RetirementExcursion

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Wide
open Real
variable {p : Frozen} {b r a u : ℝ} {w : Clock} (h : Wide p b)
variable {K : ℝ}
variable (hw : w.Fits) (hp : Priced p b) (ha : 0 ≤ a) (hk : a < p.k) (hs : MaxSlope K)

def bump (w : Clock) (u : ℝ) := w.lam u/w.star
def live (p : Frozen) (b a : ℝ) (w : Clock) (r u : ℝ) :=
  1-bump w u*(1-compact p b a w r u)
def logLive (p : Frozen) (b a : ℝ) (w : Clock) (r u : ℝ) := log (live p b a w r u)

include hw
theorem level (u : ℝ) : w.lam u ≤ 1 := by
  have he (v : ℝ) (hv : v ≤ w.early) : w.lam v ≤ 1 := by
    have hh : v < 0 := by unfold Clock.early at hv; linarith [w.start]
    rw [w.exact_past hw hv]
    exact sub_le_self _ (div_nonneg w.loss.le (neg_nonneg.mpr hh.le))
  rcases le_total u w.early with h|h
  · exact he _ h
  exact (w.monotone h).trans (he _ le_rfl)

theorem bump_bound (u : ℝ) : bump w u ∈ Icc (0:ℝ) 2 := by
  have hs := Readout.final_level hw
  exact ⟨div_nonneg (by linarith [w.safe hw u]) hs.le,
    (div_le_iff₀ hs).mpr (by linarith [w.reserve hw,level hw u])⟩

include h
theorem live_mass (a : ℝ) (u : ℝ) (hr : b ≤ r) :
    bump w u * enclosed p b a w u r = Readout.enclosed p b a w u r := by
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
    mul_add,← enclosed,hc,Readout.enclosed,fractionalEnclosedMass,mul_add]
  rw [bump]
  have := (Readout.final_level hw).ne'
  field_simp
  <;> ring

theorem at_radius (a : ℝ) (u : ℝ) (hr : b ≤ r) :
    live p b a w r u = 1-2*Readout.enclosed p b a w u r/r := by
  rw [live,compact,C,sub_sub_cancel,← h.live_mass hw a u hr]
  ring

theorem live_range (a : ℝ) (hr : 0 ≤ r) (u : ℝ) :
    live p b a w r u ∈ Icc (1/2:ℝ) 1 := by
  have hc : 3/4 ≤ compact p b a w r u := (h.basic a hw u hr).2.1
  have ht := sub_nonneg.mpr (h.compact_range hw a hr u).2
  obtain ⟨hb,he⟩ := bump_bound hw u
  exact ⟨by unfold live; linarith only [mul_le_mul_of_nonneg_right he ht,hc],
    sub_le_self _ (mul_nonneg hb ht)⟩
end Wide

#print axioms Wide.level
#print axioms Wide.bump_bound
#print axioms Wide.live_mass
#print axioms Wide.at_radius
#print axioms Wide.live_range
end SixBirdsBH.Singularity.Retirement
