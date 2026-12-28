import SixBirdsBH.Replica.Gravitational.WallEndpointTurn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {x y t s z a b u v lam L K : ℝ}
def dominator (z t : ℝ) := z * exp (-(z*sinh t)) * cosh t

theorem dominator_integral (hz : 0 < z) :
    IntegrableOn (dominator z) (Ioi 0) ∧ (∫ t in Ioi 0, dominator z t) = 1 := by
  let f (t : ℝ) := -exp (-(z*sinh t))
  have hd : ∀ t ∈ Ici (0:ℝ), HasDerivAt f (dominator z t) t := by
    intro t _
    convert (((hasDerivAt_sinh t).const_mul z).neg.exp.neg) using 1
    unfold dominator
    simp only [Pi.neg_apply]
    ring
  have hp : ∀ t ∈ Ioi (0:ℝ), 0 ≤ dominator z t := by
    intro t _
    exact mul_nonneg (by positivity) (cosh_pos t).le
  have hs : Tendsto Real.sinh atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact Real.self_le_sinh_iff.mpr hx
  have ht : Tendsto f atTop (𝓝 0) := by
    simpa [f,Function.comp_def] using
      (tendsto_exp_neg_atTop_nhds_zero.comp (hs.const_mul_atTop hz)).neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht,
    (integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht).trans (by simp [f])⟩

def segment (u z t : ℝ) := z * exp (-(z*cosh t)) * evenPhase u t

theorem majorize (hz : 0 < z) (t : ℝ) :
    z * exp (-(z*cosh t)) ≤ z * exp (-(z*sinh t)) := by
  have he : sinh t ≤ cosh t := sub_nonneg.mp
    ((Real.cosh_sub_sinh t).symm ▸ (Real.exp_pos (-t)).le)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left he hz.le))) hz.le

theorem segment_size (hu : -(9/64) ≤ u) (hz : 0 < z) (ht : 0 ≤ t) :
    ‖segment u z t‖ ≤ dominator z t := by
  unfold segment dominator
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < z*exp (-(z*cosh t)))]
  exact mul_le_mul (majorize hz t) (phase_size hu ht) (abs_nonneg _) (by positivity)

#print axioms dominator
#print axioms dominator_integral
#print axioms segment
#print axioms majorize
#print axioms segment_size
end SixBirdsBH.Replica.Gravitational.WallInverse
