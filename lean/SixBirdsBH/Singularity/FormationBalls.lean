import SixBirdsBH.Singularity.FormationSetting

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Ball
open MeasureTheory
def cap (r R : ℝ) := min ((r/R)^3) 1
def mass (μ : Measure ℝ) (r : ℝ) := ∫ R, cap r R ∂μ
def moment (μ : Measure ℝ) := ∫ R, 1/R^3 ∂μ

structure Shell (μ : Measure ℝ) (a : ℝ) : Prop where
  positive : 0 < a
  span : ∀ᵐ R ∂μ, R ∈ Icc (a*(1-1/1000)) (a*(1+1/1000))

namespace Shell
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a r : ℝ} (h : Shell μ a)
include h

omit [IsProbabilityMeasure μ] in
theorem lo : 0 < a*(1-1/1000) := mul_pos h.positive (by norm_num)

theorem prices (hr : 0 ≤ r) :
    0 ≤ mass μ r ∧ mass μ r ≤ 1 ∧ mass μ r ≤ r/(a*(1-1/1000)) ∧
    mass μ r ≤ (r/(a*(1-1/1000)))^3 := by
  have hh : ∀ᵐ R ∂μ, 0 ≤ cap r R ∧ cap r R ≤ 1 ∧ cap r R ≤ r/(a*(1-1/1000)) ∧
      cap r R ≤ (r/(a*(1-1/1000)))^3 := by
    filter_upwards [h.span] with R hR
    have hu := h.lo.trans_le hR.1
    have hn := div_nonneg hr hu.le
    have hl := div_le_div_of_nonneg_left hr h.lo hR.1
    refine ⟨le_min (by positivity) zero_le_one,min_le_right _ _,le_trans ?_ hl,
      le_trans (min_le_left _ _) (pow_le_pow_left₀ hn hl _)⟩
    rcases le_total (r/R) 1 with hm | hm
    · exact (min_le_left _ _).trans (pow_le_of_le_one hn hm (by norm_num))
    · exact (min_le_right _ _).trans hm
  have hi : Integrable (cap r) μ := by
    refine (integrable_const (1:ℝ)).mono' (by unfold cap; fun_prop) ?_
    filter_upwards [hh] with R hR
    rw [Real.norm_eq_abs,abs_of_nonneg hR.1]
    exact hR.2.1
  have bound (z : ℝ) (hz : ∀ᵐ R ∂μ, cap r R ≤ z) : mass μ r ≤ z := by
    simpa [mass] using integral_mono_ae hi (integrable_const z) hz
  exact ⟨integral_nonneg_of_ae (hh.mono fun _ h => h.1),
    bound _ (hh.mono fun _ h => h.2.1),bound _ (hh.mono fun _ h => h.2.2.1),
    bound _ (hh.mono fun _ h => h.2.2.2)⟩

theorem inverse : moment μ ≤ 1/(a*(1-1/1000))^3 := by
  have h₀ := h.lo
  have hb : ∀ᵐ R ∂μ, 0 ≤ 1/R^3 ∧ 1/R^3 ≤ 1/(a*(1-1/1000))^3 := by
    filter_upwards [h.span] with R hR
    have hp := h₀.trans_le hR.1
    exact ⟨by positivity,one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ h₀.le hR.1 _)⟩
  have hi : Integrable (fun R : ℝ => 1/R^3) μ := by
    refine (integrable_const (1/(a*(1-1/1000))^3)).mono' (measurable_const.div (measurable_id.pow_const (3:ℕ))).aestronglyMeasurable ?_
    filter_upwards [hb] with R hR
    rw [Real.norm_eq_abs,abs_of_nonneg hR.1]
    exact hR.2
  simpa [moment] using integral_mono_ae hi (integrable_const _) (hb.mono fun _ h => h.2)

theorem full (hr : a*(1+1/1000) ≤ r) : mass μ r = 1 := by
  unfold mass
  suffices hh : cap r =ᵐ[μ] fun _ => (1:ℝ) by simp [integral_congr_ae hh]
  filter_upwards [h.span] with R hR
  exact min_eq_right (one_le_pow₀ ((one_le_div (h.lo.trans_le hR.1)).mpr (hR.2.trans hr)))

theorem below (hr : r ≤ a*(1-1/1000)) : mass μ r = moment μ*r^3 := by
  unfold mass moment
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [h.span] with R hR
  have hd := (div_le_one (h.lo.trans_le hR.1)).mpr (hr.trans hR.1)
  have he : (r/R)^3 ≤ 1 := by
    simpa using (Odd.strictMono_pow (show Odd 3 by decide)).monotone hd
  rw [cap,min_eq_left he,div_pow]
  ring

end Shell
end Ball
end Plant

#print axioms Plant.Ball.Shell.lo
#print axioms Plant.Ball.Shell.prices
#print axioms Plant.Ball.Shell.inverse
#print axioms Plant.Ball.Shell.full
#print axioms Plant.Ball.Shell.below
end SixBirdsBH.Singularity.Formation
