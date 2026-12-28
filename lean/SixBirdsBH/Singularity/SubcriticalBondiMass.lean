import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Bondi stock of the separate subcritical construction. The two radial
measures have densities δ r² d_s(r) and r² D(r) on the positive half-line.
The latter has mass one. The axis cutoff is applied before integrating. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace SixBirdsBH.Singularity.SubcriticalBondiMass

/-- Smooth flat onset with inverse-square luminosity in the tail. -/
def releasedFraction (onset u : ℝ) := expNegInvGlue (u - onset)

theorem releasedFraction_tendsto (onset : ℝ) :
    Tendsto (releasedFraction onset) atTop (𝓝 1) := by
  have shift : Tendsto (fun u : ℝ => u - onset) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-onset) tendsto_id
  have decay := (tendsto_inv_atTop_zero.comp shift).neg
  have lim := Real.continuous_exp.continuousAt.tendsto.comp decay
  apply (show Tendsto (fun u : ℝ => Real.exp (-(u-onset)⁻¹)) atTop (𝓝 1) by simpa using lim).congr'
  filter_upwards [eventually_gt_atTop onset] with u hu
  simp [releasedFraction, expNegInvGlue, hu]

/-- Integrating the HVJ.2b radial profile and then taking late retarded
time leaves the entire retained seed term and the unreleased axis term. -/
theorem subcritical_bondi_residual (seed stock : Measure ℝ)
    [IsFiniteMeasure seed] [IsProbabilityMeasure stock]
    (hs : 0 < seed.real Set.univ) {lam : ℝ} (hlam : 0 < lam) (hkeep : lam < 1)
    (cut : ℝ → ℝ) (hm : Measurable cut) (hr : ∀ r, cut r ∈ Set.Icc (0 : ℝ) 1)
    (q : ℝ → ℝ) (hq : Tendsto q atTop (𝓝 1)) :
    let A := 1 + (1-lam) * seed.real Set.univ
    let eta := ∫ r, (1-cut r) ∂stock
    let mass (u : ℝ) := (∫ _ : ℝ, lam ∂seed) + ∫ r, A * (1-q u * cut r) ∂stock
    Tendsto mass atTop (𝓝 (lam * seed.real Set.univ + A * eta)) ∧
      0 < lam * seed.real Set.univ + A * eta := by
  dsimp only
  let A := 1 + (1-lam) * seed.real Set.univ
  have hA : 0 < A := by dsimp [A]; positivity [sub_pos.mpr hkeep]
  have hi : Integrable cut stock := Integrable.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ (fun r => by simpa [Real.norm_eq_abs, abs_of_nonneg (hr r).1] using (hr r).2))
  have he : (∫ r, (1-cut r) ∂stock) = 1 - ∫ r, cut r ∂stock := by
    rw [integral_sub (integrable_const _) hi]
    simp
  constructor
  · rw [he]
    have hlim := (tendsto_const_nhds (x := lam * seed.real Set.univ)).add
      ((tendsto_const_nhds (x := A)).mul
        ((tendsto_const_nhds (x := (1:ℝ))).sub (hq.mul_const (∫ r, cut r ∂stock))))
    simp only [one_mul] at hlim
    refine hlim.congr (fun u => ?_)
    rw [integral_const_mul, integral_sub (integrable_const _) (hi.const_mul (q u)), integral_const_mul]
    simp [A, mul_comm]
  · have heta : 0 ≤ ∫ r, (1-cut r) ∂stock := integral_nonneg (fun r => sub_nonneg.mpr (hr r).2)
    exact add_pos_of_pos_of_nonneg (mul_pos hlam hs) (mul_nonneg hA.le heta)

#print axioms releasedFraction_tendsto
#print axioms subcritical_bondi_residual
end SixBirdsBH.Singularity.SubcriticalBondiMass
