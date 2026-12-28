import SixBirdsBH.Thermodynamics.Branches
import SixBirdsBH.Thermodynamics.Norm.ShellCoefficient

/-! Relative units and an explicit external-coefficient matching implication.

The external carrier, its affine area law, and its recognition of two actual
source shells are premises. They are not supplied by this file. Their difference
identifies the source coefficient; it is not installed as a beta premise.
The area spacing, unit scales, and reference offsets remain visible throughout.
-/
noncomputable section

namespace SixBirdsBH.Thermodynamics.Norm
open Shells Sign

def physicalArea {K C : ℕ} (alpha a : ℝ) (s : Sector K C) : ℝ :=
  alpha * area a s

def physicalMass {K C : ℕ} (mu a : ℝ) (s : Sector K C) : ℝ :=
  mu * mass a 0 s

def physicalEntropy {K C : ℕ} (sigma offset : ℝ) (s : Sector K C) : ℝ :=
  sigma * entropy s + offset

def physicalAreaDensity (alpha sigma a : ℝ) : ℝ := sigma * areaDensity a / alpha

/-- Entropy units divided by energy units; the code argument uses mass units. -/
def physicalBeta (a mu sigma Mphys : ℝ) : ℝ :=
  (sigma / mu) * neutralBetaLimit a (Mphys / mu)

theorem physical_source_area_law {K C : ℕ} (a alpha sigma offset : ℝ)
    (ha : 0 < a) (halpha : 0 < alpha) (s : Sector K C) :
    physicalEntropy sigma offset s =
      physicalAreaDensity alpha sigma a * physicalArea alpha a s + offset := by
  unfold physicalEntropy physicalAreaDensity physicalArea
  rw [source_entropy_area a ha s]
  field_simp [ne_of_gt halpha]
  <;> ring

/-- The independent neutral source geometry fixes the area/mass unit relation. -/
theorem physical_neutral_geometry {K C : ℕ} (a alpha mu G : ℝ) (ha : 0 < a)
    (hgeometry : alpha = G ^ 2 * mu ^ 2) (s : Sector K C) :
    physicalArea alpha a s = 16 * Real.pi * G ^ 2 * (physicalMass mu a s) ^ 2 := by
  unfold physicalArea physicalMass
  rw [neutral_area_mass_square a ha s, hgeometry]
  ring

/-- Only the two actual neighboring source points are consumed. The external
law and readout recognitions are independent hypotheses, with visible offsets. -/
theorem external_two_shell_difference {K C : ℕ} {Y : Type*}
    (AreaY EntropyY : Y → ℝ) (iota : Sector K C → Y)
    (a alpha sigma offset lambdaExternal Cexternal : ℝ)
    (i : Fin K) (q : Fin (C + 1))
    (hAreaLower : AreaY (iota (i.castSucc, q)) = alpha * area a (i.castSucc, q))
    (hAreaUpper : AreaY (iota (i.succ, q)) = alpha * area a (i.succ, q))
    (hEntropyLower : EntropyY (iota (i.castSucc, q)) =
      sigma * entropy (i.castSucc, q) + offset)
    (hEntropyUpper : EntropyY (iota (i.succ, q)) = sigma * entropy (i.succ, q) + offset)
    (hLawLower : EntropyY (iota (i.castSucc, q)) =
      lambdaExternal * AreaY (iota (i.castSucc, q)) + Cexternal)
    (hLawUpper : EntropyY (iota (i.succ, q)) =
      lambdaExternal * AreaY (iota (i.succ, q)) + Cexternal) :
    sigma * Real.log 2 = lambdaExternal * alpha * a := by
  rw [hEntropyLower, hAreaLower] at hLawLower
  rw [hEntropyUpper, hAreaUpper] at hLawUpper
  have he : entropy (i.succ, q) - entropy (i.castSucc, q) = Real.log 2 := by
    simpa only [upper, lower] using entropy_step i q
  have hA : area a (i.succ, q) - area a (i.castSucc, q) = a := by
    simpa only [upper, lower] using area_step a i q
  calc
    sigma * Real.log 2 = sigma * (entropy (i.succ, q) - entropy (i.castSucc, q)) := by
      rw [he]
    _ = lambdaExternal * alpha * (area a (i.succ, q) - area a (i.castSucc, q)) := by
      linear_combination hLawUpper - hLawLower
    _ = lambdaExternal * alpha * a := by rw [hA]

theorem coefficient_from_source_difference (a alpha sigma lambdaExternal : ℝ)
    (ha : 0 < a) (halpha : 0 < alpha)
    (hsource : sigma * Real.log 2 = lambdaExternal * alpha * a) :
    physicalAreaDensity alpha sigma a = lambdaExternal := by
  unfold physicalAreaDensity areaDensity
  field_simp [ne_of_gt ha, ne_of_gt halpha]
  nlinarith [hsource]

/-- A full recognition may be provided, but only the two specified source shells
are needed. This theorem does not construct the external recognition or law. -/
theorem recognized_external_coefficient {K C : ℕ} {Y : Type*}
    (AreaY EntropyY : Y → ℝ) (iota : Sector K C → Y)
    (a alpha sigma offset lambdaExternal Cexternal : ℝ)
    (ha : 0 < a) (halpha : 0 < alpha) (i : Fin K) (q : Fin (C + 1))
    (hArea : ∀ s, AreaY (iota s) = alpha * area a s)
    (hEntropy : ∀ s, EntropyY (iota s) = sigma * entropy s + offset)
    (hExternalLaw : ∀ s, EntropyY (iota s) = lambdaExternal * AreaY (iota s) + Cexternal) :
    physicalAreaDensity alpha sigma a = lambdaExternal := by
  apply coefficient_from_source_difference a alpha sigma lambdaExternal ha halpha
  exact external_two_shell_difference AreaY EntropyY iota a alpha sigma offset
    lambdaExternal Cexternal i q (hArea _) (hArea _) (hEntropy _) (hEntropy _)
    (hExternalLaw _) (hExternalLaw _)

/-- At one recognized actual point the remaining additive reference is fixed. -/
theorem reference_entropy_return {K C : ℕ} {Y : Type*}
    (AreaY EntropyY : Y → ℝ) (iota : Sector K C → Y)
    (a alpha sigma offset lambdaExternal Cexternal : ℝ)
    (ha : 0 < a) (halpha : 0 < alpha) (s : Sector K C)
    (hcoefficient : physicalAreaDensity alpha sigma a = lambdaExternal)
    (hArea : AreaY (iota s) = alpha * area a s)
    (hEntropy : EntropyY (iota s) = sigma * entropy s + offset)
    (hExternalLaw : EntropyY (iota s) = lambdaExternal * AreaY (iota s) + Cexternal) :
    offset = Cexternal := by
  have hsource := physical_source_area_law a alpha sigma offset ha halpha s
  rw [hcoefficient] at hsource
  unfold physicalEntropy physicalArea at hsource
  rw [hArea, hEntropy] at hExternalLaw
  linarith

/-- Geometry matching earns the physical beta coefficient; entropy and mass units
must both be converted. Positivity hypotheses exclude meaningless zero units. -/
theorem physicalBeta_geometry_return (a alpha mu sigma G Mphys : ℝ)
    (ha : 0 < a) (halpha : 0 < alpha) (hmu : 0 < mu) (hG : 0 < G)
    (hgeometry : alpha = G ^ 2 * mu ^ 2) :
    physicalBeta a mu sigma Mphys =
      32 * Real.pi * G ^ 2 * physicalAreaDensity alpha sigma a * Mphys := by
  unfold physicalBeta neutralBetaLimit physicalAreaDensity areaDensity
  rw [hgeometry]
  field_simp [ne_of_gt ha, ne_of_gt hmu, ne_of_gt hG]
  <;> ring

/-- At any nonzero physical mass, normalized beta is equivalent to the area
coefficient match. This is an audit equivalence, not a supplied matching proof. -/
theorem physicalBeta_hawking_iff (a alpha mu sigma G hbar Mphys : ℝ)
    (ha : 0 < a) (halpha : 0 < alpha) (hmu : 0 < mu) (hG : 0 < G)
    (hhbar : 0 < hbar) (hM : Mphys ≠ 0)
    (hgeometry : alpha = G ^ 2 * mu ^ 2) :
    physicalBeta a mu sigma Mphys = 8 * Real.pi * G * Mphys / hbar ↔
      physicalAreaDensity alpha sigma a = 1 / (4 * G * hbar) := by
  have hbeta := physicalBeta_geometry_return a alpha mu sigma G Mphys ha halpha hmu hG hgeometry
  have hscale : 32 * Real.pi * G ^ 2 * Mphys ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt Real.pi_pos))
      (pow_ne_zero 2 (ne_of_gt hG))) hM
  have htarget : 8 * Real.pi * G * Mphys / hbar =
      (32 * Real.pi * G ^ 2 * Mphys) * (1 / (4 * G * hbar)) := by
    field_simp [ne_of_gt hG, ne_of_gt hhbar]
    <;> ring
  constructor
  · intro h
    apply mul_left_cancel₀ hscale
    calc
      (32 * Real.pi * G ^ 2 * Mphys) * physicalAreaDensity alpha sigma a =
          physicalBeta a mu sigma Mphys := by rw [hbeta]; ring
      _ = 8 * Real.pi * G * Mphys / hbar := h
      _ = _ := htarget
  · intro h
    rw [hbeta, h, htarget]
    ring

theorem matching_coefficient_spacing (a alpha sigma G hbar : ℝ)
    (ha : 0 < a) (halpha : 0 < alpha) (hG : 0 < G) (hhbar : 0 < hbar)
    (hmatch : physicalAreaDensity alpha sigma a = 1 / (4 * G * hbar)) :
    a = 4 * G * hbar * sigma * Real.log 2 / alpha := by
  unfold physicalAreaDensity areaDensity at hmatch
  field_simp [ne_of_gt ha, ne_of_gt halpha, ne_of_gt hG, ne_of_gt hhbar] at hmatch ⊢
  nlinarith [hmatch]

/-- Derived consequence at unit scales, not a choice of source spacing. -/
theorem unit_scales_spacing (a : ℝ) (ha : 0 < a)
    (hmatch : physicalAreaDensity 1 1 a = 1 / (4 * (1 : ℝ) * 1)) :
    a = 4 * Real.log 2 := by
  simpa using matching_coefficient_spacing a 1 1 1 1 ha (by norm_num)
    (by norm_num) (by norm_num) hmatch

/-- Conditional relative normalization from the external law and recognition of
actual original source shells. Nothing here supplies those external premises. -/
theorem recognized_normalization_return {K C : ℕ} {Y : Type*}
    (AreaY EntropyY : Y → ℝ) (iota : Sector K C → Y)
    (a alpha mu sigma offset G hbar Cexternal : ℝ)
    (ha : 0 < a) (halpha : 0 < alpha) (hmu : 0 < mu) (hsigma : 0 < sigma)
    (hG : 0 < G) (hhbar : 0 < hbar) (i : Fin K) (q : Fin (C + 1))
    (hgeometry : alpha = G ^ 2 * mu ^ 2)
    (hArea : ∀ s, AreaY (iota s) = alpha * area a s)
    (hEntropy : ∀ s, EntropyY (iota s) = sigma * entropy s + offset)
    (hExternalLaw : ∀ s, EntropyY (iota s) =
      (1 / (4 * G * hbar)) * AreaY (iota s) + Cexternal) :
    physicalAreaDensity alpha sigma a = 1 / (4 * G * hbar) ∧
      offset = Cexternal ∧
      a = 4 * G * hbar * sigma * Real.log 2 / alpha ∧
      (∀ Mphys, physicalBeta a mu sigma Mphys = 8 * Real.pi * G * Mphys / hbar) := by
  have hc := recognized_external_coefficient AreaY EntropyY iota a alpha sigma offset
    (1 / (4 * G * hbar)) Cexternal ha halpha i q hArea hEntropy hExternalLaw
  refine ⟨hc, ?_, matching_coefficient_spacing a alpha sigma G hbar ha halpha hG hhbar hc, ?_⟩
  · exact reference_entropy_return AreaY EntropyY iota a alpha sigma offset
      (1 / (4 * G * hbar)) Cexternal ha halpha (i.castSucc, q) hc
      (hArea _) (hEntropy _) (hExternalLaw _)
  · intro Mphys
    rw [physicalBeta_geometry_return a alpha mu sigma G Mphys ha halpha hmu hG hgeometry, hc]
    field_simp [ne_of_gt hG, ne_of_gt hhbar]
    <;> ring

#print axioms physicalArea
#print axioms physicalMass
#print axioms physicalEntropy
#print axioms physicalAreaDensity
#print axioms physicalBeta
#print axioms physical_source_area_law
#print axioms physical_neutral_geometry
#print axioms external_two_shell_difference
#print axioms coefficient_from_source_difference
#print axioms recognized_external_coefficient
#print axioms reference_entropy_return
#print axioms physicalBeta_geometry_return
#print axioms physicalBeta_hawking_iff
#print axioms matching_coefficient_spacing
#print axioms unit_scales_spacing
#print axioms recognized_normalization_return

end SixBirdsBH.Thermodynamics.Norm
