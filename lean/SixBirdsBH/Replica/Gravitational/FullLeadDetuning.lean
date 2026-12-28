import SixBirdsBH.Replica.Gravitational.FullLeadWindows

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

namespace Gap
variable (d : Gap) (b : Atom)
def window (r : ℝ) : Set ℝ := (fun x => d.center b + r^2*x) ⁻¹' d.band b

theorem included (x : ℝ) : ∀ᶠ r in 𝓝[>] (0:ℝ), x ∈ d.window b r := by
  have hh : Continuous (fun r : ℝ => d.center b + r^2*x) := by fun_prop
  have h := (hh.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0)).eventually
    ((d.interior b).1.mem_nhds (by simpa using (d.interior b).2))
  exact h

theorem measurable_window (r : ℝ) : MeasurableSet (d.window b r) :=
  ((d.interior b).1.preimage (by fun_prop : Continuous
    (fun x => d.center b + r^2*x))).measurableSet

/-- Exhaustion in the actual squared L² norm. No uniformity
over vectors or over unbounded times is needed. -/
theorem discarded (p : ℝ → ℝ) (hp : Integrable p) :
    Tendsto (fun r => ∫ x, (d.window b r)ᶜ.indicator p x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : Tendsto (fun r => ∫ x, (d.window b r)ᶜ.indicator p x)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖p x‖)
      (Eventually.of_forall fun r =>
        (hp.indicator (d.measurable_window b r).compl).aestronglyMeasurable)
      (Eventually.of_forall fun r => Eventually.of_forall fun x => ?_) hp.norm
      (Eventually.of_forall fun x => ?_)
    · by_cases hx : x ∈ d.window b r <;> simp [hx]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [d.included b x] with r hr
      exact (Set.indicator_of_notMem (notMem_compl_iff.mpr hr) _).symm
  simpa only [integral_zero] using h

def identifyBand (r : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  (d.band b).indicator (fun y => r⁻¹ • f ((y - d.center b)/r^2)) x

theorem band_norm {r : ℝ} (hr : 0 < r) (f : ℝ → E) :
    ∫ y, ‖d.identifyBand b r f y‖^2 =
      ∫ x, (d.window b r).indicator (fun v => ‖f v‖^2) x := by
  let g := (d.window b r).indicator (fun v => ‖f v‖^2)
  have he (y : ℝ) :
      ‖d.identifyBand b r f y‖^2 = (r⁻¹)^2 * g ((y-d.center b)/r^2) := by
    have hm : (y - d.center b)/r^2 ∈ d.window b r ↔ y ∈ d.band b := by
      change d.center b + r^2 * ((y-d.center b)/r^2) ∈ d.band b ↔ _
      rw [mul_div_cancel₀ _ (pow_pos hr 2).ne',add_sub_cancel]
    by_cases h : y ∈ d.band b
    · simp [identifyBand,g,h,hm.mpr h,norm_smul,mul_pow,abs_of_pos hr]
    · simp [identifyBand,g,h,mt hm.mp h]
  simp_rw [he]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun x => g (x / r^2)) (d.center b),
    Measure.integral_comp_div,abs_of_pos (pow_pos hr 2),smul_eq_mul,← mul_assoc,
    inv_pow,inv_mul_cancel₀ (pow_pos hr 2).ne',one_mul]
end Gap

#print axioms Gap.window
#print axioms Gap.included
#print axioms Gap.measurable_window
#print axioms Gap.discarded
#print axioms Gap.identifyBand
#print axioms Gap.band_norm
end SixBirdsBH.Replica.Gravitational.FullLead
