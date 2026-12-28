import SixBirdsBH.Singularity.FormationOptical

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Chart
variable {p : Plant} {c K t r d : ℝ} (f : Chart p)

def D (d : ℝ) (q : ℝ × ℝ) :=
  (2*f.radial d q.1 q.2*max q.2 1 - 2*p.G d q.1 q.2)/(max q.2 1)^2

def along (p : Plant) (d : ℝ) (u : ℝ → ℝ) (t : ℝ) :=
  p.B (t,u t)*p.C d (t,u t)/max (u t) 1

include f
theorem continuous_D (d : ℝ) : Continuous (f.D d) := by
  have hh : Continuous (fun q : ℝ × ℝ => f.radial d q.1 q.2) :=
    f.regular.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (fun q : ℝ × ℝ => max q.2 1) := continuous_snd.max continuous_const
  have hf : Continuous (fun q : ℝ × ℝ => p.G d q.1 q.2) := f.speedContinuous d
  exact (((continuous_const.mul hh).mul hc).sub (continuous_const.mul hf)).div
    (hc.pow 2) (fun x => pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one (le_max_right x.2 _)).ne')

theorem derivative_D (d t : ℝ) (hr : r ∈ window) :
    HasDerivAt (fun x => p.B (t,x)*p.C d (t,x)/x) (f.D d (t,r)) r := by
  have hp : 1 ≤ r := by linarith [hr.1]
  have hi := zero_lt_one.trans_le hp
  have h := ((f.derivative d t r).const_mul 2).div (hasDerivAt_id' r) hi.ne'
  simp only [D,max_eq_left hp]
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards with x
    simp only [Pi.div_apply,G]
    ring

theorem on_ray {u : ℝ → ℝ} (hd : p.Track d u) (hr : u p.mark ∈ window) :
    Continuous (along p d u) ∧ ∀ᶠ z in 𝓝 p.mark,
      along p d u z = p.B (z,u z)*p.C d (z,u z)/u z := by
  have h := hd.2.1.continuous
  refine ⟨((f.B.mul (f.C d)).comp (continuous_id.prodMk h)).div (h.max continuous_const)
    (fun x => (lt_of_lt_of_le zero_lt_one (le_max_right (u x) _)).ne'),?_⟩
  have hh : 1 < u p.mark := by linarith [hr.1]
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds hh)] with z hz
  rw [along,max_eq_left (le_of_lt hz)]

end Chart
end Plant

#print axioms Plant.Chart.continuous_D
#print axioms Plant.Chart.derivative_D
#print axioms Plant.Chart.on_ray
end SixBirdsBH.Singularity.Formation
