import SixBirdsBH.Singularity.RetirementPathLaw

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

def flux (p : Frozen) (b a : ℝ) (w : Clock) (r u v : ℝ) :=
  B p b a w u r ^ 2 * live p b a w r u * v
def exchange (p : Frozen) (b a : ℝ) (w : Clock) (r u v E : ℝ) :=
  (E*deriv (logB p b a w r) u + flux p b a w r u v/2*deriv (logLive p b a w r) u)*v

/-- Single tangent in the actual retarded exterior, with u
the original normalized label and R the area radius. -/
structure Leg (p : Frozen) (b a : ℝ) (w : Clock)
    (R U E : ℝ → ℝ) (x : ℝ) where
  dr : ℝ
  du : ℝ
  radius : b ≤ R x
  forward : 0 ≤ du
  energy : 0 < E x
  radiusJet : HasDerivAt R dr x
  clockJet : HasDerivAt U du x
  pair : E x = flux p b a w (R x) (U x) du+B p b a w (U x) (R x)*dr
  causal : 0 ≤ flux p b a w (R x) (U x) du*du + 2*B p b a w (U x) (R x)*du*dr
  euler : HasDerivAt E (exchange p b a w (R x) (U x) du (E x)) x

include h hw
variable {R U E : ℝ → ℝ} {x : ℝ}
theorem tangent (a : ℝ) (l : Leg p b a w R U E x) :
    l.dr ≤ E x/floorB p b ∧
    |exchange p b a w (R x) (U x) l.du (E x)/E x| ≤
      (|deriv (logB p b a w (R x)) (U x)| + |deriv (logLive p b a w (R x)) (U x)|)*l.du := by
  let B₀ := B p b a w (U x) (R x)
  let C₀ := live p b a w (R x) (U x)
  let z := flux p b a w (R x) (U x) l.du
  have hr := h.t.pos.le.trans l.radius
  have hf : 0 < floorB p b := exp_pos _
  have hb : floorB p b ≤ B₀ := (h.basic a hw (U x) hr).1
  have hc : 0 < C₀ := lt_of_lt_of_le (by norm_num) (h.live_range hw a hr (U x)).1
  have hz : 0 ≤ z := mul_nonneg (mul_nonneg (sq_nonneg _) hc.le) l.forward
  have he : z*(z-2*E x) ≤ 0 := by
    have hh := mul_nonneg (mul_nonneg (sq_nonneg B₀) hc.le) l.causal
    rw [l.pair]
    dsimp only [z,flux,B₀,C₀] at hh ⊢
    linarith only [hh]
  refine ⟨?_,(exterior_geodesic_log_energy_rate l.energy hz l.forward he).2.2⟩
  apply (le_div_iff₀ hf).mpr
  rcases le_total l.dr 0 with hd|hd
  · exact (mul_nonpos_of_nonpos_of_nonneg hd hf.le).trans l.energy.le
  have hg := mul_le_mul_of_nonneg_left hb hd
  have hm : E x = z+B₀*l.dr := l.pair
  linarith only [hm,hg,hz]
end Pre

#print axioms Pre.tangent
end SixBirdsBH.Singularity.Retirement
