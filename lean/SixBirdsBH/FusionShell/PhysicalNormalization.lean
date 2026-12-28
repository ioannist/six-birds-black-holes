import SixBirdsBH.Thermodynamics.Norm.PhysicalCurve

/-! Conditional physical normalization with the two actual shell
recognitions used in the manuscript statement. -/
noncomputable section

namespace SixBirdsBH.Thermodynamics.Norm
open Shells

/-- Two consecutive shells at the same charge suffice to determine the
physical normalization. The consequent about a continuum entropy curve
uses the separately supplied global area and entropy laws. -/
theorem physical_normalization_two_shells {K C : ℕ} {Y : Type*}
    (AreaY EntropyY : Y → ℝ) (iota : Sector K C → Y)
    (a α μ σ G hbar sConv s₀ : ℝ) (i : Fin K) (q : Fin (C + 1))
    (ha : 0 < a) (hα : 0 < α) (hμ : 0 < μ) (_hσ : 0 < σ) (hG : 0 < G)
    (hhbar : 0 < hbar) (hgeometry : α = G ^ 2 * μ ^ 2)
    (hAreaLower : AreaY (iota (i.castSucc, q)) = physicalArea α a (i.castSucc, q))
    (hAreaUpper : AreaY (iota (i.succ, q)) = physicalArea α a (i.succ, q))
    (hEntropyLower : EntropyY (iota (i.castSucc, q)) = physicalEntropy σ sConv (i.castSucc, q))
    (hEntropyUpper : EntropyY (iota (i.succ, q)) = physicalEntropy σ sConv (i.succ, q))
    (hLawLower : EntropyY (iota (i.castSucc, q)) = AreaY (iota (i.castSucc, q)) / (4 * G * hbar) + s₀)
    (hLawUpper : EntropyY (iota (i.succ, q)) = AreaY (iota (i.succ, q)) / (4 * G * hbar) + s₀) :
    σ * Real.log 2 / (α * a) = 1 / (4 * G * hbar) ∧
      sConv = s₀ ∧ a = 4 * G * hbar * σ * Real.log 2 / α ∧
      (∀ M, physicalBeta a μ σ M = 8 * Real.pi * G * M / hbar) ∧
      (∀ Aphys Sphys : ℝ → ℝ,
        (∀ M, 0 < M → Aphys M = 16 * Real.pi * G ^ 2 * M ^ 2) →
        (∀ M, 0 < M → Sphys M = Aphys M / (4 * G * hbar) + s₀) →
        ∀ M, 0 < M → HasDerivAt Sphys (physicalBeta a μ σ M) M) := by
  have hl : EntropyY (iota (i.castSucc, q)) =
      (1 / (4 * G * hbar)) * AreaY (iota (i.castSucc, q)) + s₀ := by
    rw [hLawLower]
    ring
  have hu : EntropyY (iota (i.succ, q)) =
      (1 / (4 * G * hbar)) * AreaY (iota (i.succ, q)) + s₀ := by
    rw [hLawUpper]
    ring
  have hd := external_two_shell_difference AreaY EntropyY iota a α σ sConv
    (1 / (4 * G * hbar)) s₀ i q hAreaLower hAreaUpper hEntropyLower hEntropyUpper hl hu
  have hc := coefficient_from_source_difference a α σ (1 / (4 * G * hbar)) ha hα hd
  have hcoef : σ * Real.log 2 / (α * a) = 1 / (4 * G * hbar) := by
    change σ * Real.log 2 / (α * a) = _
    simpa [physicalAreaDensity, areaDensity, div_eq_mul_inv, _root_.mul_inv_rev, mul_assoc,
      mul_left_comm, mul_comm] using hc
  have hβ (M : ℝ) : physicalBeta a μ σ M = 8 * Real.pi * G * M / hbar := by
    rw [physicalBeta_geometry_return a α μ σ G M ha hα hμ hG hgeometry, hc]
    field_simp [hG.ne', hhbar.ne']
    ring
  refine ⟨hcoef, reference_entropy_return AreaY EntropyY iota a α σ sConv
      (1 / (4 * G * hbar)) s₀ ha hα (i.castSucc, q) hc hAreaLower hEntropyLower hl,
      matching_coefficient_spacing a α σ G hbar ha hα hG hhbar hc, hβ, ?_⟩
  intro Aphys Sphys hArea hLaw M hM
  rw [hβ]
  exact PhysicalCurve.external_curve_hasDerivAt Aphys Sphys G hbar s₀ hG hhbar hArea hLaw M hM

#print axioms physical_normalization_two_shells

end SixBirdsBH.Thermodynamics.Norm
