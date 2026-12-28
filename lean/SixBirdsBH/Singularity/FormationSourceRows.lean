import SixBirdsBH.Singularity.FormationShapeJet

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
/- The three rows of (46) after H stops. The density is mᵣ/r². -/
namespace Rows
def kk (r B C f v : ℝ) := C^2*f/(2*r) + 2*(B*v)/(B^2*r^2)
def nn (r f : ℝ) := 2*f/r
def angular (r C C' f f' D' : ℝ) := -r*D' + 3/2*f*C' + C*(f'+f^2)
def c : ℝ := 1/16384
theorem pos : 0 < c := by norm_num [c]
variable {μ η r v B C C' ζ w W W' : ℝ}

theorem outgoing (hm : 0 < μ) (he : 0 < η) (hr : r ∈ window) (hb : B ∈ Ico (999/1000:ℝ) 1)
    (hf : 0 ≤ w) (hv : μ/(2048*η) ≤ v) :
    c*μ/η ≤ kk r B C w v := by
  have hp : 0 < r := by linarith [hr.1]
  have hB : 0 < B := by linarith [hb.1]
  have h₀ : 0 ≤ C^2*w/(2*r) := by positivity
  have h₁ : B*r^2 ≤ 9 := (mul_le_of_le_one_left (sq_nonneg _) hb.2.le).trans
    (by nlinarith [hr.2])
  refine le_trans ?_ (le_add_of_nonneg_left h₀)
  rw [show 2*(B*v)/(B^2*r^2) = 2*v/(B*r^2) by field_simp]
  rw [div_le_div_iff₀ he (by positivity)]
  have hh := (div_le_iff₀ (by positivity : 0 < 2048*η)).mp hv
  unfold c
  linarith only [mul_le_mul_of_nonneg_left h₁ hm.le,hh,hm]

theorem ingoing (hm : 0 < μ) (hz : 0 < ζ) (hr : r ∈ window) (hw : 1/36 ≤ W) :
    c*(ζ*μ) ≤ nn r (ζ*μ*(r*W)) := by
  have hp : 0 < r := by linarith [hr.1]
  rw [nn,show 2*(ζ*μ*(r*W))/r = (2*W)*(ζ*μ) by field_simp]
  exact mul_le_mul_of_nonneg_right (by unfold c; linarith) (mul_pos hz hm).le

theorem mixed (hm : 0 < μ) (hz : ζ ∈ Ioc (0:ℝ) (1/4)) (hr : r ∈ window)
    (hc : C ∈ Ioc (0:ℝ) 1) (hd : 0 ≤ C') (hw : 13/16 ≤ w)
    (hp : 0 ≤ W) (hn : 1/216 ≤ -r*W') :
    c*μ ≤ angular r C C' (ζ*μ*(r*W)) (ζ*μ*(W+r*W')) (w*(μ*W')) := by
  have hz' := hz.1
  have hr' : 0 < r := by linarith [hr.1]
  have hx : 1/2 ≤ w-ζ*C := by linarith [hz.2,mul_le_of_le_one_right hz.1.le hc.2]
  have hq := mul_le_mul hx hn (by norm_num) (by linarith)
  have he := mul_le_mul_of_nonneg_left hq hm.le
  have h₀ := hc.1
  have ht : 0 ≤ 3/2*(ζ*μ*(r*W))*C' := by positivity
  have hl : 0 ≤ C*(ζ*μ*W+(ζ*μ*(r*W))^2) := by positivity
  unfold c angular
  linarith only [he,ht,hl,hm]
end Rows

end Source
end Plant

#print axioms Plant.Source.Rows.pos
#print axioms Plant.Source.Rows.outgoing
#print axioms Plant.Source.Rows.ingoing
#print axioms Plant.Source.Rows.mixed
end SixBirdsBH.Singularity.Formation
