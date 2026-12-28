import SixBirdsBH.Singularity.RetirementSame

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Wide
open Real
variable {p : Frozen} {b r a u : ℝ} {w : Clock} (h : Wide p b)

def B (p : Frozen) (b a : ℝ) (w : Clock) :=
  fractionalEscapeLapse (fbar p b) (share b a w)
def C (p : Frozen) (b a : ℝ) (w : Clock) (u r : ℝ) :=
  1-2*enclosed p b a w u r/r
def floorB (p : Frozen) (b : ℝ) := exp (-(∫ s in Ioi (0 : ℝ), fbar p b s))

include h
theorem basic (a : ℝ) (hw : w.Fits) (u : ℝ) (hr : 0 ≤ r) :
    floorB p b ≤ B p b a w u r ∧ 3/4 ≤ C p b a w u r ∧
    3/4*floorB p b ≤ B p b a w u r*C p b a w u r :=
  fractional_escape_speed_floor (mass:=enclosed p b a w) h.fbar_integrable
    h.fbar_nonneg (h.share_cont a w u) h.fbar_cont.measurable
    (fun s _ => share_range b a w u s) (fun _ hx => h.weak a hw u hx) r hr

/-- All sufficiently late starting events on (2253), including r₀=0.
The final leg uses exactly the exterior mass of (2140). -/
theorem escape (a : ℝ) (hw : w.Fits) :
    ∀ᶠ u₀ in atTop, ∀ r₀ ≥ (0:ℝ),
    ∃ U : ℝ → ℝ, U r₀ = u₀ ∧
      (∀ r ≥ r₀, u₀ ≤ U r ∧ w.q (U r) < 1/2 ∧ DifferentiableAt ℝ U r ∧
        let N := B p b a w (U r) r
        let K := C p b a w (U r) r
        let v := deriv U r + switch b r*(N*K)⁻¹
        0 < v ∧ -(N^2*K)*v^2 + K⁻¹ ≤ 0) ∧
      (∀ r ≥ b, U r = U b) ∧
      (∀ r ≥ max r₀ b, enclosed p b a w (U r) r = Readout.enclosed p b a w (U r) r) ∧
      Tendsto (fun r => ∫ s in (max r₀ b)..r, B p b a w (U (max r₀ b)) s) atTop atTop := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (late w)
  filter_upwards [eventually_ge_atTop T] with u₀ hu
  intro r₀ hr₀
  have hb := h.t.pos
  obtain ⟨U,hu₀,hc,he,ht⟩ := fractional_retirement_outgoing_path
    (tube:=b) (u0:=u₀) (fraction:=share b a w) (mass:=enclosed p b a w)
    hr₀ (switch_cont b) (range b) (fun _ x => (outside hb (by linarith)).1)
    h.fbar_integrable h.fbar_cont h.fbar_nonneg (fun _ _ => h.share_cont a w _)
    (fun _ _ _ _ => share_range _ _ _ _ _) (fun _ _ _ x => h.weak a hw _ x)
  refine ⟨U,hu₀,?_,he,?_,ht⟩
  · intro r hr
    exact ⟨(hc r hr).1,(hT _ (hu.trans (hc r hr).1)).2,(hc r hr).2⟩
  intro r hr
  exact h.same a (hT _ (hu.trans (hc r ((le_max_left _ _).trans hr)).1)).1
    ((le_max_right _ _).trans hr)
end Wide

#print axioms Wide.basic
#print axioms Wide.escape
end SixBirdsBH.Singularity.Retirement
