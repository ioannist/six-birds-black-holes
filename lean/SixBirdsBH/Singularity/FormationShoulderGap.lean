import SixBirdsBH.Singularity.FormationPadSlope

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
namespace Mean
variable {f : FrontData} {μ w a t r d c K l η : ℝ} {e : Held f μ} {u : ℝ → ℝ}
variable (m : Mean e a d u η)
def speed (_ : Mean e a d u η) (t r : ℝ) :=
  e.B (t,r)*(e.plant a).C d (t,r)/r

theorem derivative_floor (hs : 3*f.s.L*a ≤ 1) (ht : dist t (f.S+8) ≤ 2*η) (hr : r ∈ window) :
    ∃ z, 1/20 < z ∧ HasDerivAt (m.speed t) z r := by
  obtain ⟨hb,hc,_⟩ := m.axis ht hr
  obtain ⟨z,hz,hz'⟩ := m.full_slope hs ht hr
  have he := e.derivative_B t r
  have hp : 0 < r := by linarith [hr.1]
  have hB : 0 < e.B (t,r) := by linarith [hb.1]
  have hC : 0 < (e.plant a).C d (t,r) := by linarith
  obtain ⟨_,h⟩ := m.admissible
  have hm := h.stock.1
  have hw := (f.s.shape_bounds r).1
  have hζ := e.small.1
  refine ⟨_,?_,(he.mul hz').congr_of_eventuallyEq ?_⟩
  · have hh := mul_le_mul hb.1 hz.le (by norm_num) hB.le
    have hu : 0 ≤ e.B (t,r)*(e.ζ*μ*(r*f.s.shape r)) *
        ((e.plant a).C d (t,r)/r) := by positivity
    linarith
  · filter_upwards with x
    simp only [speed,Pi.mul_apply,mul_div_assoc]

theorem clearance_gap (hs : 3*f.s.L*a ≤ 1) (ht : dist t (f.S+8) ≤ 2*η)
    (hu : u t ∈ Ioo (199/100:ℝ) (401/200))
    (hr : r ∈ window) (hx : 201/100 ≤ r) :
    m.speed t (u t)+1/4000 < m.speed t r := by
  have hh (x : ℝ) (h : x ∈ window) :
      ∃ z, 0 < z ∧ HasDerivAt (fun y => m.speed t y-y/20) z x := by
    obtain ⟨z,hz,hz'⟩ := m.derivative_floor hs ht h
    exact ⟨_,sub_pos.mpr hz,hz'.sub ((hasDerivAt_id' x).div_const 20)⟩
  have hv : StrictMonoOn (fun y => m.speed t y-y/20) window := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x h => (hh _ h).choose_spec.2.continuousAt.continuousWithinAt) ?_
    intro x h
    obtain ⟨z,hz,hz'⟩ := hh _ (interior_subset h)
    rwa [hz'.deriv]
  have h₀ : u t ∈ window := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hl := hv h₀ hr (show u t < r by linarith [hu.2])
  linarith [hu.2]

include m in
theorem near : ∀ᶠ t in 𝓝 (f.S+8), dist t (f.S+8) < η ∧
    u t ∈ Ioo (199/100:ℝ) (401/200) := by
  obtain ⟨c,K,hh⟩ := m.tuned
  have he := hh.track.2.1.continuous.continuousAt (x:=f.S+8)
  have ho : u (f.S+8) < 401/200 := by
    have hm : u (f.S+8) = 2*e.B (f.S+8,u (f.S+8)) := hh.matched
    have hb : e.B (f.S+8,u (f.S+8)) < 1 := hh.deficit.2
    linarith
  filter_upwards [m.signs.2,he.preimage_mem_nhds (gt_mem_nhds ho)] with x hx h
  exact ⟨hx.1,hx.2.1.1,h⟩
end Mean

end Source
end Plant

#print axioms Plant.Source.Mean.derivative_floor
#print axioms Plant.Source.Mean.clearance_gap
#print axioms Plant.Source.Mean.near
end SixBirdsBH.Singularity.Formation
