import SixBirdsBH.Replica.Gravitational.FullLeadSchwartzProbe

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.FullLead
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology InnerProductSpace
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {Λ I R E G : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {l : Filter Λ}

open MeasureTheory FourierTransform SchwartzMap
open scoped SchwartzMap Real ComplexConjugate ContDiff

namespace Flow
variable {d : Gap} (p : Flow d E G)
def high := some true
def width (r : ℝ) := 2*π*r^2
def nu (d : Gap) (r q : ℝ) := d.val + width r * q
def supportAt (d : Gap) (r : ℝ) := (nu d r) ⁻¹' d.band high

theorem width_pos {r : ℝ} (hr : 0 < r) : 0 < width r := by
  unfold width
  positivity

theorem center : d.center high = d.val := by simp [Gap.center,signOf,high]

theorem band_pos {ν : ℝ} (h : ν ∈ d.band high) : 0 < ν := by
  rw [Gap.band,center] at h
  linarith [h.1,d.pos]

theorem home (d : Gap) (q : ℝ) :
    Tendsto (fun r => nu d r q) (𝓝[>] (0:ℝ)) (𝓝 d.val) := by
  simpa only [nu,width,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero] using
    (show Continuous (fun r => nu d r q) by unfold nu width; fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto

theorem retains (d : Gap) (q : ℝ) : ∀ᶠ r in 𝓝[>] (0:ℝ), q ∈ supportAt d r :=
  (home d q).eventually ((d.interior high).1.mem_nhds (by rw [← center];exact (d.interior high).2))

theorem support_meas (d : Gap) (r : ℝ) : MeasurableSet (supportAt d r) :=
  ((d.interior high).1.preimage (show Continuous (nu d r) by unfold nu; fun_prop)).measurableSet

def physicalAmp (b : Bool) (T r s : ℝ) :=
  p.bra none (p.V r T s (p.spin r s b (p.V r s 0 (p.vac (some b)))))

theorem resonant (b : Bool) (T : ℝ) {r : ℝ} (hr : 0 < r) (q s : ℝ) :
    phase (-(nu d r q)) (s/r^2) * p.physicalAmp b T r s =
    kernel q s * p.amp (some b) none (some b) s r T := by
  have he : phase (-(nu d r q)) (s/r^2) = kernel q s * phase (-d.val) (s/r^2) := by
    rw [kernel,phase,phase,phase,← Complex.exp_add,← add_mul,← Complex.ofReal_add]
    simp only [nu,width,neg_neg]
    congr 3
    field_simp
    ring
  rw [he,mul_assoc,amp,line,visit,map_smul,bra,inner_smul_right]
  rfl
end Flow

#print axioms Flow.width_pos
#print axioms Flow.center
#print axioms Flow.band_pos
#print axioms Flow.home
#print axioms Flow.retains
#print axioms Flow.support_meas
#print axioms Flow.resonant
end SixBirdsBH.Replica.Gravitational.FullLead
