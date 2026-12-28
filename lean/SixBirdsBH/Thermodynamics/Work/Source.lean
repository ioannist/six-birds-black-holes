import SixBirdsBH.Thermodynamics.Work.Finite

/-! Return of the RN charge-work law to the actual finite shell source.
The same source count and radius are independent of the charge slot, so the
global constant-zero reference convention matches every original source shell.
The finite path first changes radius at Q0, then charge at the upper radius.
The original radial inverse temperature is retained, with its positive mass
increment earned from the accepted strict-outer condition. J is identically 0.
Source construction only; root owns all compiler checks and routine repairs. -/
noncomputable section

namespace SixBirdsBH.Thermodynamics.Work
open Shells Norm
attribute [local instance] Classical.propDecidable

variable {K C : ℕ}

theorem radius_charge_independent (a : ℝ) (r : Fin (K+1))
    (q0 q1 : Fin (C+1)) : radius a (r,q0) = radius a (r,q1) := rfl

theorem entropy_charge_independent (r : Fin (K+1))
    (q0 q1 : Fin (C+1)) : entropy (r,q0) = entropy (r,q1) := rfl

/-- The extension returns the actual original count at ALL charge slots.
No charge-dependent reference or changed degeneracy is supplied. -/
theorem source_entropy_extension (a : ℝ) (ha : 0<a) (s : Sector K C) :
    entropyExtension (areaDensity a) 0 (radius a s) = entropy s := by
  rw [source_entropy_area a ha s, sphere_area_return a ha s]
  unfold entropyExtension
  ring

/-- Exact energy/work identity for the actual independent RN masses.
This algebraic statement only needs positive radii; the following return earns
strict-outer applicability before using the physical inverse temperature. -/
theorem source_finite_energy_first_law (a h : ℝ) (ha : 0<a)
    (i : Fin K) (q0 q1 : Fin (C+1)) :
    mass a h (i.succ,q1) - mass a h (i.castSucc,q0) =
      finiteTemperature (areaDensity a) (radius a (i.castSucc,q0))
        (radius a (i.succ,q0)) (charge h (i.castSucc,q0)) *
        (entropy (i.succ,q1) - entropy (i.castSucc,q0)) +
      finitePotential (radius a (i.succ,q0))
        (charge h (i.castSucc,q0)) (charge h (i.succ,q1)) *
        (charge h (i.succ,q1) - charge h (i.castSucc,q0)) := by
  have hf := finite_first_law (areaDensity a) 0
    (radius a (i.castSucc,q0)) (radius a (i.succ,q0))
    (charge h (i.castSucc,q0)) (charge h (i.succ,q1))
    (area_density_positive a ha) (radius_pos a ha _) (radius_pos a ha _)
  rw [source_entropy_extension a ha (i.succ,q0),
    source_entropy_extension a ha (i.castSucc,q0)] at hf
  simpa only [mass, radius_charge_independent a i.succ q1 q0,
    entropy_charge_independent i.succ q1 q0] using hf

theorem source_radial_energy_first_law (a h : ℝ) (ha : 0<a)
    (i : Fin K) (q : Fin (C+1)) :
    massDifference a h i q =
      finiteTemperature (areaDensity a) (radius a (i.castSucc,q))
        (radius a (i.succ,q)) (charge h (i.castSucc,q)) * entropyDifference i q := by
  simpa only [massDifference, entropyDifference, charge_fixed, sub_self,
    mul_zero, add_zero] using source_finite_energy_first_law a h ha i q q

/-- The reciprocal chord temperature equals the accepted original quotient.
Its legality is earned from the independent RN mass and lower strict-outer
bound, rather than assumed as a desired temperature matching equation. -/
theorem source_directional_inverse_temperature (a h : ℝ) (ha : 0<a)
    (i : Fin K) (q : Fin (C+1))
    (houter : |charge h (i.castSucc,q)| < radius a (i.castSucc,q)) :
    directionalInverseTemperature a h i q =
      1 / finiteTemperature (areaDensity a) (radius a (i.castSucc,q))
        (radius a (i.succ,q)) (charge h (i.castSucc,q)) := by
  have hM : massDifference a h i q ≠ 0 :=
    ne_of_gt (mass_difference_pos a h ha i q houter)
  have hf := source_radial_energy_first_law a h ha i q
  have hT : finiteTemperature (areaDensity a) (radius a (i.castSucc,q))
      (radius a (i.succ,q)) (charge h (i.castSucc,q)) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hf
    exact hM hf
  apply (eq_div_iff hT).2
  unfold directionalInverseTemperature
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff hM).2
  nlinarith only [hf]

/-- Original finite source first law. The chord convention is radial at Q0,
then charge at r1; J=0 at both endpoints. No division by h or by Delta Q occurs. -/
theorem source_finite_entropy_first_law (a h : ℝ) (ha : 0<a)
    (i : Fin K) (q0 q1 : Fin (C+1))
    (houter : |charge h (i.castSucc,q0)| < radius a (i.castSucc,q0)) :
    entropy (i.succ,q1) - entropy (i.castSucc,q0) =
      directionalInverseTemperature a h i q0 *
        (mass a h (i.succ,q1) - mass a h (i.castSucc,q0) -
          finitePotential (radius a (i.succ,q0))
            (charge h (i.castSucc,q0)) (charge h (i.succ,q1)) *
            (charge h (i.succ,q1) - charge h (i.castSucc,q0))) := by
  have hf := source_finite_energy_first_law a h ha i q0 q1
  have hM : massDifference a h i q0 ≠ 0 :=
    ne_of_gt (mass_difference_pos a h ha i q0 houter)
  have hr := source_radial_energy_first_law a h ha i q0
  have hT : finiteTemperature (areaDensity a) (radius a (i.castSucc,q0))
      (radius a (i.succ,q0)) (charge h (i.castSucc,q0)) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hr
    exact hM hr
  rw [source_directional_inverse_temperature a h ha i q0 houter,
    one_div_mul_eq_div]
  apply (eq_div_iff hT).2
  nlinarith only [hf]

/-- The original independent global catalog bound earns the local hypothesis. -/
theorem source_catalog_first_law (a h : ℝ) (ha : 0<a)
    (hbound : |h| * (C : ℝ) < Real.sqrt (a/(4*Real.pi)))
    (i : Fin K) (q0 q1 : Fin (C+1)) :
    entropy (i.succ,q1) - entropy (i.castSucc,q0) =
      directionalInverseTemperature a h i q0 *
        (mass a h (i.succ,q1) - mass a h (i.castSucc,q0) -
          finitePotential (radius a (i.succ,q0))
            (charge h (i.castSucc,q0)) (charge h (i.succ,q1)) *
            (charge h (i.succ,q1) - charge h (i.castSucc,q0))) :=
  source_finite_entropy_first_law a h ha i q0 q1
    (catalog_strict_outer a h ha hbound _)

/-- Actual original-cut native expectations consume the SAME source M and Q
in the first law. Interior basis labels are arbitrary within both shells. -/
theorem source_native_first_law (a h : ℝ) (ha : 0<a)
    (hbound : |h| * (C : ℝ) < Real.sqrt (a/(4*Real.pi)))
    (i : Fin K) (q0 q1 : Fin (C+1)) (x0 x1 : FixedCatalog K C)
    (hx0 : x0.1 = (i.castSucc,q0)) (hx1 : x1.1 = (i.succ,q1)) :
    entropy (i.succ,q1) - entropy (i.castSucc,q0) =
      directionalInverseTemperature a h i q0 *
        ((Matrix.trace (nativeSectorReadout (fun s => (mass a h s : ℂ)) *
            (nativeCurrent x1).matrix)).re -
          (Matrix.trace (nativeSectorReadout (fun s => (mass a h s : ℂ)) *
            (nativeCurrent x0).matrix)).re -
          finitePotential (radius a (i.succ,q0))
            (charge h (i.castSucc,q0)) (charge h (i.succ,q1)) *
            ((Matrix.trace (nativeSectorReadout (fun s => (charge h s : ℂ)) *
                (nativeCurrent x1).matrix)).re -
              (Matrix.trace (nativeSectorReadout (fun s => (charge h s : ℂ)) *
                (nativeCurrent x0).matrix)).re)) := by
  simp only [native_mass_readout, native_charge_readout, Complex.ofReal_re, hx0, hx1]
  exact source_catalog_first_law a h ha hbound i q0 q1

/-- Whole physical joint-(M,Q) entropy needs charge-label injectivity (or C=0).
For h=0 and C>0 the original finer shell theorem above remains valid, while
accepted neutral_duplicate_slots prevents this stronger interpretation. -/
theorem source_joint_entropy (a h : ℝ) (ha : 0<a)
    (hslots : h ≠ 0 ∨ C = 0)
    (hbound : |h| * (C : ℝ) < Real.sqrt (a/(4*Real.pi))) (s : Sector K C) :
    Real.log (Fintype.card (JointFiber a h s)) = entropy s := by
  rw [joint_fiber_card a h ha hslots hbound s, entropy, interior_card]

theorem source_joint_first_law (a h : ℝ) (ha : 0<a)
    (hslots : h ≠ 0 ∨ C = 0)
    (hbound : |h| * (C : ℝ) < Real.sqrt (a/(4*Real.pi)))
    (i : Fin K) (q0 q1 : Fin (C+1)) :
    Real.log (Fintype.card (JointFiber a h (i.succ,q1))) -
        Real.log (Fintype.card (JointFiber a h (i.castSucc,q0))) =
      directionalInverseTemperature a h i q0 *
        (mass a h (i.succ,q1) - mass a h (i.castSucc,q0) -
          finitePotential (radius a (i.succ,q0))
            (charge h (i.castSucc,q0)) (charge h (i.succ,q1)) *
            (charge h (i.succ,q1) - charge h (i.castSucc,q0))) := by
  rw [source_joint_entropy a h ha hslots hbound _,
    source_joint_entropy a h ha hslots hbound _]
  exact source_catalog_first_law a h ha hbound i q0 q1

#print axioms radius_charge_independent
#print axioms entropy_charge_independent
#print axioms source_entropy_extension
#print axioms source_finite_energy_first_law
#print axioms source_radial_energy_first_law
#print axioms source_directional_inverse_temperature
#print axioms source_finite_entropy_first_law
#print axioms source_catalog_first_law
#print axioms source_native_first_law
#print axioms source_joint_entropy
#print axioms source_joint_first_law

end SixBirdsBH.Thermodynamics.Work
