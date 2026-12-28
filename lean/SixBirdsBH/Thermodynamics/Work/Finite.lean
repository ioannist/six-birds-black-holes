import SixBirdsBH.Thermodynamics.Work.Base

/-! Exact finite RN first law. The rectangle is ordered: first vary radius at
charge Q0, then vary charge at radius r1. The coefficients are chord coefficients;
the charge coefficient cannot be replaced by its lower endpoint without a
quadratic remainder. No extremal inverse-temperature claim is made. -/
noncomputable section

namespace SixBirdsBH.Thermodynamics.Work

/-- Charge work is derived from the independently defined RN mass. -/
theorem fixed_radius_mass_chord (r Q0 Q1 : ℝ) (hr : 0 < r) :
    Shells.rnMass r Q1 - Shells.rnMass r Q0 =
      finitePotential r Q0 Q1 * (Q1 - Q0) := by
  unfold Shells.rnMass finitePotential
  field_simp [ne_of_gt hr]
  <;> ring

/-- The radial chord uses the actual RN mass difference and the entropy
extension with free coefficient lambda and charge-independent reference S0. -/
theorem fixed_charge_mass_chord (lambda S0 r0 r1 Q : ℝ)
    (hlambda : 0 < lambda) (h0 : 0 < r0) (h1 : 0 < r1) :
    Shells.rnMass r1 Q - Shells.rnMass r0 Q =
      finiteTemperature lambda r0 r1 Q *
        (entropyExtension lambda S0 r1 - entropyExtension lambda S0 r0) := by
  rw [Shells.rn_mass_difference r0 r1 Q h0 h1]
  have hsum : r0 + r1 ≠ 0 := by positivity
  unfold finiteTemperature entropyExtension
  field_simp [ne_of_gt hlambda, ne_of_gt h0, ne_of_gt h1,
    ne_of_gt Real.pi_pos, hsum]
  <;> ring

/-- Ordered rectangle: radial motion at Q0, followed by charge motion at r1.
No outer-root hypothesis is needed for this algebraic identity. -/
theorem finite_first_law (lambda S0 r0 r1 Q0 Q1 : ℝ)
    (hlambda : 0 < lambda) (h0 : 0 < r0) (h1 : 0 < r1) :
    Shells.rnMass r1 Q1 - Shells.rnMass r0 Q0 =
      finiteTemperature lambda r0 r1 Q0 *
        (entropyExtension lambda S0 r1 - entropyExtension lambda S0 r0) +
      finitePotential r1 Q0 Q1 * (Q1 - Q0) := by
  have hrad := fixed_charge_mass_chord lambda S0 r0 r1 Q0 hlambda h0 h1
  have hcharge := fixed_radius_mass_chord r1 Q0 Q1 h1
  linarith

/-- Strict outer lower radius and increasing radius earn positivity of the
finite temperature; no positivity is silently imposed at extremality. -/
theorem finiteTemperature_pos (lambda r0 r1 Q : ℝ)
    (hlambda : 0 < lambda) (h0 : 0 < r0) (h01 : r0 < r1)
    (houter : Q ^ 2 < r0 ^ 2) :
    0 < finiteTemperature lambda r0 r1 Q := by
  have h1 : 0 < r1 := lt_trans h0 h01
  have hmul := mul_lt_mul_of_pos_left h01 h0
  have hprod : Q ^ 2 < r0 * r1 := by nlinarith
  have hratio : Q ^ 2 / (r0 * r1) < 1 :=
    (div_lt_one (mul_pos h0 h1)).2 hprod
  unfold finiteTemperature
  exact div_pos (sub_pos.mpr hratio) (by positivity)

/-- The entropy form divides only by the strictly positive chord temperature. -/
theorem finite_entropy_first_law (lambda S0 r0 r1 Q0 Q1 : ℝ)
    (hlambda : 0 < lambda) (h0 : 0 < r0) (h01 : r0 < r1)
    (houter : Q0 ^ 2 < r0 ^ 2) :
    entropyExtension lambda S0 r1 - entropyExtension lambda S0 r0 =
      (Shells.rnMass r1 Q1 - Shells.rnMass r0 Q0 -
        finitePotential r1 Q0 Q1 * (Q1 - Q0)) /
      finiteTemperature lambda r0 r1 Q0 := by
  have hT := finiteTemperature_pos lambda r0 r1 Q0 hlambda h0 h01 houter
  apply (eq_div_iff (ne_of_gt hT)).2
  have hfirst := finite_first_law lambda S0 r0 r1 Q0 Q1 hlambda h0 (lt_trans h0 h01)
  nlinarith

/-- Explicit reciprocal-temperature version of the same earned entropy form. -/
theorem finite_entropy_first_law_reciprocal (lambda S0 r0 r1 Q0 Q1 : ℝ)
    (hlambda : 0 < lambda) (h0 : 0 < r0) (h01 : r0 < r1)
    (houter : Q0 ^ 2 < r0 ^ 2) :
    entropyExtension lambda S0 r1 - entropyExtension lambda S0 r0 =
      (finiteTemperature lambda r0 r1 Q0)⁻¹ *
        (Shells.rnMass r1 Q1 - Shells.rnMass r0 Q0 -
          finitePotential r1 Q0 Q1 * (Q1 - Q0)) := by
  rw [finite_entropy_first_law lambda S0 r0 r1 Q0 Q1 hlambda h0 h01 houter]
  rw [div_eq_mul_inv, mul_comm]

/-- The diagonal agrees with the continuum convention without asserting a
new limiting theorem. -/
theorem finiteTemperature_diagonal (lambda r Q : ℝ)
    (hlambda : 0 < lambda) (hr : 0 < r) :
    finiteTemperature lambda r r Q = temperature lambda r Q := by
  unfold finiteTemperature temperature
  have hsum : r + r ≠ 0 := by positivity
  field_simp [ne_of_gt hlambda, ne_of_gt hr, ne_of_gt Real.pi_pos, hsum]
  <;> ring

theorem finitePotential_diagonal (r Q : ℝ) (hr : 0 < r) :
    finitePotential r Q Q = potential r Q := by
  unfold finitePotential potential
  field_simp [ne_of_gt hr]
  <;> ring

/-- Exact correction between charge chord and its lower charge endpoint. -/
theorem finitePotential_lower_correction (r Q0 Q1 : ℝ) (hr : 0 < r) :
    finitePotential r Q0 Q1 - potential r Q0 = (Q1 - Q0) / (2 * r) := by
  unfold finitePotential potential
  field_simp [ne_of_gt hr]
  <;> ring

/-- Substituting the lower charge endpoint leaves a genuine quadratic
remainder, even though the radial entropy term is exact. -/
theorem finite_first_law_lower_potential_residual (lambda S0 r0 r1 Q0 Q1 : ℝ)
    (hlambda : 0 < lambda) (h0 : 0 < r0) (h1 : 0 < r1) :
    Shells.rnMass r1 Q1 - Shells.rnMass r0 Q0 -
      (finiteTemperature lambda r0 r1 Q0 *
          (entropyExtension lambda S0 r1 - entropyExtension lambda S0 r0) +
        potential r1 Q0 * (Q1 - Q0)) = (Q1 - Q0) ^ 2 / (2 * r1) := by
  rw [finite_first_law lambda S0 r0 r1 Q0 Q1 hlambda h0 h1]
  unfold finitePotential potential
  field_simp [ne_of_gt h1]
  <;> ring

/-- An affine charge entropy reference is lawful with its exact finite work
correction. The radius-independent constant S0 cancels as before. -/
theorem finite_first_law_affine_reference (lambda S0 kappa r0 r1 Q0 Q1 : ℝ)
    (hlambda : 0 < lambda) (h0 : 0 < r0) (h1 : 0 < r1) :
    Shells.rnMass r1 Q1 - Shells.rnMass r0 Q0 =
      finiteTemperature lambda r0 r1 Q0 *
        ((entropyExtension lambda S0 r1 + kappa * Q1) -
          (entropyExtension lambda S0 r0 + kappa * Q0)) +
      (finitePotential r1 Q0 Q1 - finiteTemperature lambda r0 r1 Q0 * kappa) *
        (Q1 - Q0) := by
  rw [finite_first_law lambda S0 r0 r1 Q0 Q1 hlambda h0 h1]
  ring

#print axioms fixed_radius_mass_chord
#print axioms fixed_charge_mass_chord
#print axioms finite_first_law
#print axioms finiteTemperature_pos
#print axioms finite_entropy_first_law
#print axioms finite_entropy_first_law_reciprocal
#print axioms finiteTemperature_diagonal
#print axioms finitePotential_diagonal
#print axioms finitePotential_lower_correction
#print axioms finite_first_law_lower_potential_residual
#print axioms finite_first_law_affine_reference

end SixBirdsBH.Thermodynamics.Work
