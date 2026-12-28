import SixBirdsBH.Singularity.MatchedSourceWeylChart

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl

def phase (v₀ ℓ v : ℝ) := (v-v₀)/ℓ
def ramp (d : ℝ) (t : ℝ) := -d * Real.exp (-(t⁻¹))
def velocity (d ℓ t : ℝ) := ramp d t / (ℓ*t^2)
def slope (d ℓ t : ℝ) := -ramp d t*(1-2*t)/(ℓ^2*t^4)

variable {v₀ v d ℓ : ℝ}

theorem acceleration (hℓ : 0 < ℓ) (ht : 0 < phase v₀ ℓ v) :
    let t := phase v₀ ℓ v
    HasDerivAt (fun z => ramp d (phase v₀ ℓ z)) (velocity d ℓ t) v ∧
    HasDerivAt (fun z => velocity d ℓ (phase v₀ ℓ z)) (-slope d ℓ t) v := by
  intro t
  have he : HasDerivAt (phase v₀ ℓ) (1/ℓ) v :=
    ((hasDerivAt_id' v).sub_const v₀).div_const ℓ
  have h : HasDerivAt (fun z => ramp d (phase v₀ ℓ z)) (velocity d ℓ t) v := by
    refine (((he.inv ht.ne').neg.exp).const_mul (-d)).congr_deriv ?_
    unfold velocity t ramp
    simp only [Pi.neg_apply,Pi.inv_apply]
    field_simp
  refine ⟨h,(h.div ((he.pow 2).const_mul ℓ) (mul_ne_zero hℓ.ne' (pow_ne_zero _ ht.ne'))).congr_deriv ?_⟩
  unfold velocity slope t
  norm_num
  field_simp

theorem slow_germ (hd : 0 < d) (hl : 0 < ℓ) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) (1/8)) :
    0 < slope d ℓ t ∧ |velocity d ℓ t| ≤ ℓ * slope d ℓ t := by
  obtain ⟨hp,hq⟩ := ht
  have hx : ramp d t < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hd) (Real.exp_pos _)
  have he : 0 < 1-2*t := by linarith
  have hj : t^2 ≤ 1-2*t := by nlinarith
  unfold slope velocity
  rw [abs_of_neg (div_neg_of_neg_of_pos hx (by positivity))]
  refine ⟨div_pos (mul_pos (neg_pos.mpr hx) he) (by positivity),?_⟩
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hj (neg_nonneg.mpr hx.le)]

end Weyl

#print axioms Weyl.acceleration
#print axioms Weyl.slow_germ
end SixBirdsBH.Singularity.MatchedSource
