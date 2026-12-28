import SixBirdsBH.Singularity.RetirementTube
import SixBirdsBH.Singularity.RetirementSelection

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Readout
variable {p : Frozen} {b a M : ℝ} {w : Clock} (t : Tube p b)
  (ha : 0 < a) (hak : a < p.k) (hw : w.Fits)

def enclosed (p : Frozen) (b a : ℝ) (w : Clock) (u : ℝ) :=
  fractionalEnclosedMass b a (p.mass b) cut sat p.density (w.q u) (w.lam u)
def bondi (p : Frozen) (b a : ℝ) (w : Clock) (u : ℝ) :=
  fractionalBondiMass b a (p.mass b) cut sat p.density (w.q u) (w.lam u)
def total (p : Frozen) (b a : ℝ) :=
  p.mass b + ∫ r in Ioi b, retirementRadialWeight b a cut r * p.density r

theorem cut_cont : Continuous cut := (cut_smooth (n:=1)).continuous
theorem sat_cont : Continuous sat := (sat_smooth (n:=1)).continuous
include hw in
theorem final_level : 0 < w.star := by linarith [w.reserve hw]

include t ha hak
theorem at_infinity (w : Clock) (u : ℝ) :
    Tendsto (enclosed p b a w u) atTop (𝓝 (bondi p b a w u)) :=
  fractional_enclosed_mass_tends_to_bondi t.pos ha.le hak (w.q_pos u) cut_cont
    (fun x => (cut_range x).2) sat_cont.measurable (fun _ hx => left hx.2)
    (fun _ hx => limits hx) p.measurable t.tail

include hw
theorem retires (hM : 0 < M) :
    0 < M*w.star*total p b a ∧
    Tendsto (fun u => M*bondi p b a w u/w.q u) atTop (𝓝 (M*w.star*total p b a)) ∧
    Tendsto (fun u => M*bondi p b a w u) atTop (𝓝 0) :=
  fractional_bondi_mass_retirement t.pos ha.le hak t.stocked hM (final_level hw)
    cut_cont (fun x => (cut_range x).2) sat_cont.measurable (fun _ hx => left hx.2)
    (fun _ hx => limits hx) p.measurable t.tail w.q_pos w.q_zero w.limit

theorem strict_loss :
    ∃ L : ℝ → ℝ, (∀ u ≥ w.u₀, HasDerivAt (bondi p b a w) (-L u) u ∧ 0 < L u) ∧
      Tendsto (bondi p b a w) atTop (𝓝 0) ∧
      (∀ u ≥ w.u₀, IntegrableOn L (Ioi u) ∧ (∫ v in Ioi u, L v) = bondi p b a w u) ∧
      Tendsto (fun u => L u / (-w.dq u)) atTop (𝓝 (w.star*total p b a)) := by
  have hh := fractional_bondi_balance (u₀:=w.u₀) t.pos ha.le hak t.stocked (final_level hw)
    cut_cont (fun x => (cut_range x).2) p.measurable t.tail sat_deriv sat_jet
    (fun _ hx => left hx) (fun _ hx => right hx) (fun _ hx => strict hx)
    w.q_pos w.q_zero w.limit (fun u _ => w.q_rate u) (fun u _ => w.lam_rate u)
    (fun u _ => by linarith [w.safe hw u])
    (fun u _ => ⟨w.falling u,neg_nonpos.mpr (w.price_range u).1⟩) (fun u _ => w.no_gap u)
  refine ⟨_,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2 ?_⟩
  filter_upwards [eventually_gt_atTop w.u₂] with u hu
  exact ⟨w.law hu.le,by rw [w.taper hu.le,neg_zero],w.decreases ((w.ordered hw).2.2.trans hu)⟩
end Readout

#print axioms Readout.cut_cont
#print axioms Readout.sat_cont
#print axioms Readout.final_level
#print axioms Readout.at_infinity
#print axioms Readout.retires
#print axioms Readout.strict_loss
end SixBirdsBH.Singularity.Retirement
