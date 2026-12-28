import SixBirdsBH.Thermodynamics.Work.Base
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Stationary RN charge-work calculus in G=c=kB=1, with J=0.
The mass below is always the independently derived `Shells.rnMass`. Its
derivative is calculated first; the first law is an algebraic return using the
source entropy extension, with its free coefficient and reference explicit.
This file supplies no physical entropy recognition or absolute coefficient.
-/
noncomputable section

namespace SixBirdsBH.Thermodynamics.Work

/-- Differentiate the independent RN mass along arbitrary differentiable curves. -/
theorem mass_curve_hasDerivAt {r Q : ℝ → ℝ} {r' Q' t : ℝ}
    (hr : HasDerivAt r r' t) (hQ : HasDerivAt Q Q' t) (hr0 : r t ≠ 0) :
    HasDerivAt (fun u => Shells.rnMass (r u) (Q u))
      (radialCoefficient (r t) (Q t) * r' + potential (r t) (Q t) * Q') t := by
  have hd := (hr.div_const 2).add
    ((hQ.pow 2).div (hr.const_mul 2) (mul_ne_zero (by norm_num) hr0))
  change HasDerivAt (fun u => r u / 2 + Q u ^ 2 / (2 * r u)) _ t
  convert hd using 1 <;> dsimp [radialCoefficient, potential] <;>
    field_simp [hr0] <;> ring

theorem mass_radius_hasDerivAt (r Q : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun x => Shells.rnMass x Q) (radialCoefficient r Q) r := by
  simpa using mass_curve_hasDerivAt (hasDerivAt_id r) (hasDerivAt_const r Q) hr

theorem mass_charge_hasDerivAt (r Q : ℝ) (hr : r ≠ 0) :
    HasDerivAt (Shells.rnMass r) (potential r Q) Q := by
  simpa using mass_curve_hasDerivAt (hasDerivAt_const Q r) (hasDerivAt_id Q) hr

theorem entropyExtension_hasDerivAt (lambda S0 r : ℝ) :
    HasDerivAt (entropyExtension lambda S0) (8 * Real.pi * lambda * r) r := by
  convert (((hasDerivAt_id r).pow 2).const_mul (4 * Real.pi * lambda)).add_const S0
    using 1 <;> simp [entropyExtension] <;> ring

theorem entropy_curve_hasDerivAt (lambda S0 : ℝ) {r : ℝ → ℝ} {r' t : ℝ}
    (hr : HasDerivAt r r' t) :
    HasDerivAt (fun u => entropyExtension lambda S0 (r u))
      (8 * Real.pi * lambda * r t * r') t := by
  convert ((hr.pow 2).const_mul (4 * Real.pi * lambda)).add_const S0 using 1 <;>
    simp [entropyExtension] <;> ring

/-- This identity earns the entropy coefficient in the first law. It does not
divide by the radial mass derivative, which can vanish at extremality. -/
theorem temperature_entropy_radial (lambda r Q : ℝ) (hlambda : lambda ≠ 0)
    (hr : r ≠ 0) :
    temperature lambda r Q * (8 * Real.pi * lambda * r) = radialCoefficient r Q := by
  unfold temperature radialCoefficient
  field_simp [hlambda, hr, ne_of_gt Real.pi_pos]
  <;> ring

/-- The first law for the declared globally constant entropy reference. The
entropy derivative exists by `entropy_curve_hasDerivAt`, rather than by a
totalized-derivative convention. -/
theorem firstLaw_curve (lambda S0 : ℝ) {r Q : ℝ → ℝ} {r' Q' t : ℝ}
    (hr : HasDerivAt r r' t) (hQ : HasDerivAt Q Q' t)
    (hlambda : lambda ≠ 0) (hr0 : r t ≠ 0) :
    deriv (fun u => Shells.rnMass (r u) (Q u)) t =
      temperature lambda (r t) (Q t) *
        deriv (fun u => entropyExtension lambda S0 (r u)) t +
      potential (r t) (Q t) * Q' := by
  rw [(mass_curve_hasDerivAt hr hQ hr0).deriv,
    (entropy_curve_hasDerivAt lambda S0 hr).deriv]
  calc
    radialCoefficient (r t) (Q t) * r' + potential (r t) (Q t) * Q' =
        (temperature lambda (r t) (Q t) * (8 * Real.pi * lambda * r t)) * r' +
          potential (r t) (Q t) * Q' := by
            rw [temperature_entropy_radial lambda (r t) (Q t) hlambda hr0]
    _ = _ := by ring

theorem temperature_pos (lambda r Q : ℝ) (hlambda : 0 < lambda)
    (hr : 0 < r) (hQ : |Q| < r) : 0 < temperature lambda r Q := by
  have hsq : Q ^ 2 < r ^ 2 := sq_lt_sq.mpr (by simpa [abs_of_pos hr] using hQ)
  unfold temperature
  exact div_pos (sub_pos.mpr hsq) (by positivity)

/-- Inverse temperature is an inverse only on the nonextremal positive domain. -/
theorem inverseTemperature_consistent (lambda r Q : ℝ) (hlambda : 0 < lambda)
    (hr : 0 < r) (hQ : |Q| < r) :
    0 < inverseTemperature lambda r Q ∧
      inverseTemperature lambda r Q = (temperature lambda r Q)⁻¹ ∧
      temperature lambda r Q * inverseTemperature lambda r Q = 1 := by
  have hsq : Q ^ 2 < r ^ 2 := sq_lt_sq.mpr (by simpa [abs_of_pos hr] using hQ)
  have hn : r ^ 2 - Q ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr hsq)
  have hd : 16 * Real.pi * lambda * r ^ 3 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold inverseTemperature
    exact div_pos (by positivity) (sub_pos.mpr hsq)
  · simp [inverseTemperature, temperature, inv_div]
  · unfold temperature inverseTemperature
    field_simp [hn, hd]

/-- At extremality only the zero-temperature statement is asserted; there is
no inverse-temperature or division-by-temperature interpretation here. -/
theorem extremal_temperature_zero (lambda r Q : ℝ) (hext : Q ^ 2 = r ^ 2) :
    temperature lambda r Q = 0 := by
  simp [temperature, hext]

/-- A reference constant on each fixed-charge branch can vary with charge.
Its charge derivative contributes to the entropy derivative. -/
theorem shifted_reference_entropy_hasDerivAt (lambda S0 : ℝ) (c : ℝ → ℝ)
    {r Q : ℝ → ℝ} {r' Q' c' t : ℝ}
    (hr : HasDerivAt r r' t) (hQ : HasDerivAt Q Q' t)
    (hc : HasDerivAt c c' (Q t)) :
    HasDerivAt (fun u => entropyExtension lambda S0 (r u) + c (Q u))
      (8 * Real.pi * lambda * r t * r' + c' * Q') t := by
  exact (entropy_curve_hasDerivAt lambda S0 hr).add (hc.comp t hQ)

/-- A charge-dependent entropy reference changes the charge work coefficient
by minus temperature times the reference derivative. -/
theorem shifted_reference_firstLaw_curve (lambda S0 : ℝ) (c : ℝ → ℝ)
    {r Q : ℝ → ℝ} {r' Q' c' t : ℝ}
    (hr : HasDerivAt r r' t) (hQ : HasDerivAt Q Q' t)
    (hc : HasDerivAt c c' (Q t)) (hlambda : lambda ≠ 0) (hr0 : r t ≠ 0) :
    deriv (fun u => Shells.rnMass (r u) (Q u)) t =
      temperature lambda (r t) (Q t) *
        deriv (fun u => entropyExtension lambda S0 (r u) + c (Q u)) t +
      (potential (r t) (Q t) - temperature lambda (r t) (Q t) * c') * Q' := by
  rw [(mass_curve_hasDerivAt hr hQ hr0).deriv,
    (shifted_reference_entropy_hasDerivAt lambda S0 c hr hQ hc).deriv]
  have hrad := temperature_entropy_radial lambda (r t) (Q t) hlambda hr0
  calc
    radialCoefficient (r t) (Q t) * r' + potential (r t) (Q t) * Q' =
        (temperature lambda (r t) (Q t) * (8 * Real.pi * lambda * r t)) * r' +
          potential (r t) (Q t) * Q' := by rw [hrad]
    _ = _ := by ring

/-- Retaining the old potential after a reference change is valid exactly when
its missing work contribution vanishes (e.g. constant reference or fixed charge). -/
theorem shifted_reference_oldPotential_iff (lambda S0 : ℝ) (c : ℝ → ℝ)
    {r Q : ℝ → ℝ} {r' Q' c' t : ℝ}
    (hr : HasDerivAt r r' t) (hQ : HasDerivAt Q Q' t)
    (hc : HasDerivAt c c' (Q t)) (hlambda : lambda ≠ 0) (hr0 : r t ≠ 0) :
    (deriv (fun u => Shells.rnMass (r u) (Q u)) t =
      temperature lambda (r t) (Q t) *
        deriv (fun u => entropyExtension lambda S0 (r u) + c (Q u)) t +
      potential (r t) (Q t) * Q') ↔
      temperature lambda (r t) (Q t) * c' * Q' = 0 := by
  have hcorrect := shifted_reference_firstLaw_curve lambda S0 c hr hQ hc hlambda hr0
  constructor <;> intro h <;> nlinarith [hcorrect]

/-- An ordinary global constant adds no charge work correction. -/
theorem constant_reference_firstLaw_curve (lambda S0 C : ℝ)
    {r Q : ℝ → ℝ} {r' Q' t : ℝ}
    (hr : HasDerivAt r r' t) (hQ : HasDerivAt Q Q' t)
    (hlambda : lambda ≠ 0) (hr0 : r t ≠ 0) :
    deriv (fun u => Shells.rnMass (r u) (Q u)) t =
      temperature lambda (r t) (Q t) *
        deriv (fun u => entropyExtension lambda S0 (r u) + C) t +
      potential (r t) (Q t) * Q' := by
  simpa using shifted_reference_firstLaw_curve lambda S0 (fun _ => C) hr hQ
    (hasDerivAt_const (Q t) C) hlambda hr0

#print axioms mass_curve_hasDerivAt
#print axioms mass_radius_hasDerivAt
#print axioms mass_charge_hasDerivAt
#print axioms entropyExtension_hasDerivAt
#print axioms entropy_curve_hasDerivAt
#print axioms temperature_entropy_radial
#print axioms firstLaw_curve
#print axioms temperature_pos
#print axioms inverseTemperature_consistent
#print axioms extremal_temperature_zero
#print axioms shifted_reference_entropy_hasDerivAt
#print axioms shifted_reference_firstLaw_curve
#print axioms shifted_reference_oldPotential_iff
#print axioms constant_reference_firstLaw_curve

end SixBirdsBH.Thermodynamics.Work
