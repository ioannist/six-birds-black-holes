import SixBirdsBH.Singularity.RetirementFixedClockChoice

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1300000

namespace Clock
variable (w : Clock)

/-- Keep U itself equal to the threshold U₀ of Rank 7b. -/
theorem observation (h : w.Fits) {d u : ℝ} (hd : w.U/2 < d) (hu : |u+d| < d/4) :
    u < -3*w.U/8 ∧ u < w.early ∧
    1-w.lam u = w.ε/(-u) ∧ w.price u = w.ε/u^2 ∧
    HasDerivAt (fun x => 1-w.lam x) (w.ε/u^2) u := by
  have hp := w.start
  have ht := (abs_lt.mp hu).2
  have hj : u < -3*w.U/8 := by linarith
  have he : u < w.early := by unfold early; linarith
  have hl := w.ordered h
  have hb : w.price u = w.ε/u^2 :=
    (w.live (he.le.trans (hl.1.trans hl.2.1.le))).trans (w.exact_rate he.le)
  refine ⟨hj,he,?_,hb,?_⟩
  · rw [w.exact_past h he.le,sub_sub_cancel]
  rw [← hb]
  simpa using (w.lam_rate u).const_sub 1

theorem discriminant {U : ℝ} (hu : 0 < U) :
    U/2 < 9*U/16 ∧ |(-7*U/16)+(9*U/16)| < (9*U/16)/4 ∧
    -(2*U)/4 < -7*U/16 ∧ -7*U/16 < -U/4 := by
  rw [abs_lt]
  exact ⟨by linarith,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem all_thresholds {P : ℝ → Prop} (hp : ∀ᶠ U in atTop, P U)
    (floor collector : ℝ) :
    ∀ᶠ U in atTop, P U ∧ floor < U ∧ 8*collector < 3*U/8 := by
  filter_upwards [hp,eventually_gt_atTop floor,eventually_gt_atTop (64*collector/3)]
    with U h hf hc using ⟨h,hf,by linarith⟩
end Clock

#print axioms Clock.observation
#print axioms Clock.discriminant
#print axioms Clock.all_thresholds
end SixBirdsBH.Singularity.Retirement
