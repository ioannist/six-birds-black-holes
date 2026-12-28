import SixBirdsBH.Replica.Gravitational.WeightedKinetic

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

variable (h : 0 < l)

theorem density_pos_test {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {x : ℝ} (hx : |x| < bohrRawRadius l) (hp : 0 < f x) :
    0 < ∫ t, f t ∂(qLaw h : Measure ℝ) := by
  have hc : Continuous (bohrRawQDensity l) := by
    unfold bohrRawQDensity
    exact ((bohr_raw_q_profile_smooth h).continuous.mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).div_const _
  have hn' (t : ℝ) : 0 ≤ bohrRawQDensity l t := by
    by_cases ht : |t| < bohrRawRadius l
    · exact ((bohr_raw_q_density_support h).1.mpr ht).le
    · rw [(bohr_raw_q_density_support h).2 (le_of_not_gt ht)]
  change 0 < ∫ t, f t ∂(volume.withDensity (fun t => ENNReal.ofReal (bohrRawQDensity l t)))
  rw [integral_withDensity_eq_integral_toReal_smul (hc.measurable.ennreal_ofReal)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hn' _),smul_eq_mul]
  have hs : HasCompactSupport (fun t => bohrRawQDensity l t * f t) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -bohrRawRadius l) (b := bohrRawRadius l))
    intro t ht
    exact abs_le.mp (le_of_not_gt fun he =>
      ht (by simp only [(bohr_raw_q_density_support h).2 he.le,zero_mul]))
  exact (hc.mul hf).integral_pos_of_hasCompactSupport_nonneg_nonzero hs
    (fun t => mul_nonneg (hn' t) (hn t))
    (mul_pos ((bohr_raw_q_density_support h).1.mpr hx) hp).ne'

def cut (x c t : ℝ) := min c (max 0 (t-x))

theorem cut_cont (x c : ℝ) : Continuous (cut x c) := by unfold cut; fun_prop

theorem cut_gap {x c : ℝ} (hc : 0 < c) (hx : -bohrRawRadius l < x+c)
    (hy : x+c < bohrRawRadius l) :
    (∫ t, cut (x+2*c) c t ∂(qLaw h : Measure ℝ)) <
      ∫ t, cut x c t ∂(qLaw h : Measure ℝ) := by
  have hi (y : ℝ) : Integrable (cut y c) (qLaw h : Measure ℝ) := by
    exact under (cut_cont _ _).measurable (fun _ => le_min hc.le (le_max_left _ _))
      (fun _ => min_le_left _ _) (integrable_const c)
  rw [← sub_pos,← integral_sub (hi x) (hi _)]
  refine density_pos_test h ((cut_cont x c).sub (cut_cont _ _))
    (fun t => sub_nonneg.mpr (min_le_min le_rfl (max_le_max le_rfl (by linarith)))) (abs_lt.mpr ⟨hx,hy⟩) ?_
  unfold cut
  simp only [add_sub_cancel_left, max_eq_right hc.le, min_self]
  rw [max_eq_left (by linarith : x+c-(x+2*c) ≤ 0), min_eq_right hc.le,sub_zero]
  exact hc

theorem cut_order {x c : ℝ} (hc : 0 ≤ c) {s t : ListOf D} (hs : Monotone s) (ht : Monotone t)
    (i : Fin D) (hx : s i ≤ x) (hy : x+3*c ≤ t i) :
    (D : ℝ)⁻¹ * ∑ j, cut x c (s j) ≤ (D : ℝ)⁻¹ * ∑ j, cut (x+2*c) c (t j) := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
  unfold cut
  rcases le_total j i with hj | hj
  · rw [max_eq_left (sub_nonpos.mpr ((hs hj).trans hx)),min_eq_right hc]
    exact le_min hc (le_max_left _ _)
  · exact (min_le_left _ _).trans (le_min le_rfl (le_max_of_le_right (by linarith [ht hj])))

#print axioms density_pos_test
#print axioms cut_gap
#print axioms cut_order
end SixBirdsBH.Replica.Gravitational.SourceLimit
