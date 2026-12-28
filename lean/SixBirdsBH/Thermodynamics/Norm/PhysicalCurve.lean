import SixBirdsBH.Thermodynamics.Norm.EntropyConstant
import SixBirdsBH.Thermodynamics.Norm.Units

/-! Actual external positive-mass curve return.

Global curve recognition and its external entropy/area law are explicit unpaid
external hypotheses. Finite source recognition alone does not determine a curve
derivative. The derivative below is earned from the external area law through
the arbitrary-function theorem on the connected positive-mass branch.
-/
noncomputable section

namespace SixBirdsBH.Thermodynamics.Norm.PhysicalCurve
open Shells
open EntropyConstant

/-- The actual arbitrary external entropy function acquires its derivative from
the global area law, rather than from the definition of the source extension. -/
theorem external_curve_hasDerivAt (Aphys Sphys : ℝ → ℝ) (G hbar Cexternal : ℝ)
    (hG : 0 < G) (hhbar : 0 < hbar)
    (hAreaCurve : ∀ M, 0 < M → Aphys M = 16 * Real.pi * G ^ 2 * M ^ 2)
    (hExternalCurveLaw : ∀ M, 0 < M →
      Sphys M = Aphys M / (4 * G * hbar) + Cexternal) :
    ∀ M, 0 < M → HasDerivAt Sphys (8 * Real.pi * G * M / hbar) M := by
  have harea : ∃ C : ℝ, ∀ M, 0 < M → Sphys M = (G / (4 * hbar)) * areaMass M + C := by
    refine ⟨Cexternal, ?_⟩
    intro M hM
    rw [hExternalCurveLaw M hM, hAreaCurve M hM]
    unfold areaMass
    field_simp [ne_of_gt hG, ne_of_gt hhbar]
    <;> ring
  have hd := (derivative_iff_area_constant Sphys (G / (4 * hbar))).mpr harea
  intro M hM
  convert hd M hM using 1 <;>
    field_simp [ne_of_gt hhbar] <;> ring

/-- One positive reference mass fixes the external curve's additive constant.
No endpoint at zero is needed or inferred. -/
theorem external_curve_reference (Aphys Sphys : ℝ → ℝ) (G hbar Cexternal Mref : ℝ)
    (hMref : 0 < Mref)
    (hExternalCurveLaw : ∀ M, 0 < M →
      Sphys M = Aphys M / (4 * G * hbar) + Cexternal) :
    Cexternal = Sphys Mref - Aphys Mref / (4 * G * hbar) := by
  have hr := hExternalCurveLaw Mref hMref
  linarith

/-- Consuming endpoint on actual original source masses. The global law earns
the actual curve derivative; the actual source readout recognition earns its
agreement with the independently normalized source beta. The global law and
the source entropy recognition remain external duties, not supplied objects. -/
theorem actual_source_curve_return {K C : ℕ}
    (Aphys Sphys : ℝ → ℝ) (a alpha mu sigma offset G hbar Cexternal : ℝ)
    (ha : 0 < a) (halpha : 0 < alpha) (hmu : 0 < mu) (hsigma : 0 < sigma)
    (hG : 0 < G) (hhbar : 0 < hbar) (i : Fin K) (q : Fin (C + 1))
    (hgeometry : alpha = G ^ 2 * mu ^ 2)
    (hAreaCurve : ∀ M, 0 < M → Aphys M = 16 * Real.pi * G ^ 2 * M ^ 2)
    (hExternalCurveLaw : ∀ M, 0 < M →
      Sphys M = Aphys M / (4 * G * hbar) + Cexternal)
    (hSourceEntropy : ∀ s : Sector K C,
      Sphys (physicalMass mu a s) = sigma * entropy s + offset) :
    physicalAreaDensity alpha sigma a = 1 / (4 * G * hbar) ∧
      offset = Cexternal ∧
      (∀ s : Sector K C, HasDerivAt Sphys
        (physicalBeta a mu sigma (physicalMass mu a s)) (physicalMass mu a s)) ∧
      (∀ sref : Sector K C, Cexternal = Sphys (physicalMass mu a sref) -
        Aphys (physicalMass mu a sref) / (4 * G * hbar)) := by
  have hpositive (s : Sector K C) : 0 < physicalMass mu a s :=
    mul_pos hmu (mass_pos a 0 ha s)
  have hSourceArea (s : Sector K C) :
      Aphys (physicalMass mu a s) = alpha * area a s := by
    have hg := physical_neutral_geometry a alpha mu G ha hgeometry s
    rw [hAreaCurve (physicalMass mu a s) (hpositive s)]
    exact hg.symm
  have hSourceLaw (s : Sector K C) : Sphys (physicalMass mu a s) =
      (1 / (4 * G * hbar)) * Aphys (physicalMass mu a s) + Cexternal := by
    rw [hExternalCurveLaw (physicalMass mu a s) (hpositive s)]
    ring
  have hnorm := recognized_normalization_return Aphys Sphys
    (fun s : Sector K C => physicalMass mu a s)
    a alpha mu sigma offset G hbar Cexternal ha halpha hmu hsigma hG hhbar i q
    hgeometry hSourceArea hSourceEntropy hSourceLaw
  rcases hnorm with ⟨hcoefficient, hoffset, _hspacing, hbeta⟩
  refine ⟨hcoefficient, hoffset, ?_, ?_⟩
  · intro s
    rw [hbeta (physicalMass mu a s)]
    exact external_curve_hasDerivAt Aphys Sphys G hbar Cexternal hG hhbar
      hAreaCurve hExternalCurveLaw (physicalMass mu a s) (hpositive s)
  · intro sref
    exact external_curve_reference Aphys Sphys G hbar Cexternal
      (physicalMass mu a sref) (hpositive sref) hExternalCurveLaw

#print axioms external_curve_hasDerivAt
#print axioms external_curve_reference
#print axioms actual_source_curve_return

end SixBirdsBH.Thermodynamics.Norm.PhysicalCurve
