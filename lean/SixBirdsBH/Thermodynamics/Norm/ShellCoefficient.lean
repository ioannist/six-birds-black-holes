import SixBirdsBH.Thermodynamics.Branches

/-! Conditional coefficient and reference normalization of actual shells.

The source counts, geometric area and independently obtained neutral mass are
unchanged. `areaDensity` is their derived ratio. The Hawking coefficient is a
TEST on this free scale, not a choice of the scale or an imported C4 theorem.
The exact original finite quotient belongs at the arithmetic mass midpoint;
its accepted positive lower-end correction remains present.

The positive integer degeneracy multiplier is an explicit CHANGED-source
control. It shows that temperature cannot fix the entropy constant. D=1 is
the original count; an arbitrary reference must not silently alter that count.
Source only; root owns compiler checks and routine repairs.
-/
noncomputable section

namespace SixBirdsBH.Thermodynamics.Norm
open Shells Sign

variable {K C : ℕ}

def areaDensity (a : ℝ) : ℝ := Real.log 2 / a

theorem area_density_positive (a : ℝ) (ha : 0 < a) : 0 < areaDensity a :=
  div_pos (Real.log_pos (by norm_num)) ha

theorem source_entropy_area (a : ℝ) (ha : 0 < a) (s : Sector K C) :
    entropy s = areaDensity a * area a s := by
  rw [entropy_quanta, areaDensity, area]
  field_simp [ne_of_gt ha]
  <;> ring

/-- The coefficient is returned from the actual shell readouts. -/
theorem source_density_ratio (a : ℝ) (ha : 0 < a) (s : Sector K C) :
    entropy s / area a s = areaDensity a := by
  rw [source_entropy_area a ha s]
  exact mul_div_cancel_right₀ _ (ne_of_gt (area_positive a ha s))

/-- TWO actual source shell values identify an affine coefficient. The
reference constant cancels; no source area-law conclusion is an input. -/
theorem source_difference_coefficient (a : ℝ) (ha : 0 < a) (lambda S0 : ℝ)
    (i : Fin K) (q : Fin (C+1))
    (hlower : entropy (i.castSucc,q) = lambda * area a (i.castSucc,q) + S0)
    (hupper : entropy (i.succ,q) = lambda * area a (i.succ,q) + S0) :
    lambda = areaDensity a := by
  have he := entropy_step i q
  have hA := area_step a i q
  change entropy (i.succ,q) - entropy (i.castSucc,q) = Real.log 2 at he
  change area a (i.succ,q) - area a (i.castSucc,q) = a at hA
  rw [hupper, hlower] at he
  have hl : lambda * a = Real.log 2 := by
    nlinarith [congrArg (fun x : ℝ => lambda * x) hA]
  exact (eq_div_iff (ne_of_gt ha)).2 hl

theorem neutral_beta_density (a M : ℝ) :
    neutralBetaLimit a M = 32 * Real.pi * areaDensity a * M := by
  unfold neutralBetaLimit areaDensity
  ring

/-- At a positive mass, the proposed Hawking normalization is equivalent
to a coefficient match. It is not proved unconditionally for this source. -/
theorem neutral_beta_calibration_iff (a M : ℝ) (hM : 0 < M) :
    neutralBetaLimit a M = 8 * Real.pi * M ↔ areaDensity a = 1 / 4 := by
  rw [neutral_beta_density]
  constructor
  · intro h
    apply mul_right_cancel₀ (show 32 * Real.pi * M ≠ 0 by positivity)
    nlinarith only [h]
  · intro h
    rw [h]
    ring

theorem density_quarter_iff_area_spacing (a : ℝ) (ha : 0 < a) :
    areaDensity a = 1 / 4 ↔ a = 4 * Real.log 2 := by
  unfold areaDensity
  rw [div_eq_iff (ne_of_gt ha)]
  constructor <;> intro h <;> linarith

theorem neutral_beta_spacing_iff (a : ℝ) (ha : 0 < a) (M : ℝ) (hM : 0 < M) :
    neutralBetaLimit a M = 8 * Real.pi * M ↔ a = 4 * Real.log 2 :=
  (neutral_beta_calibration_iff a M hM).trans (density_quarter_iff_area_spacing a ha)

def massMidpoint (a : ℝ) (i : Fin K) (q : Fin (C+1)) : ℝ :=
  (mass a 0 (i.castSucc,q) + mass a 0 (i.succ,q)) / 2

theorem mass_midpoint_positive (a : ℝ) (ha : 0 < a)
    (i : Fin K) (q : Fin (C+1)) : 0 < massMidpoint a i q :=
  div_pos (add_pos (mass_pos a 0 ha _) (mass_pos a 0 ha _)) (by norm_num)

/-- Exact finite normalization is at the arithmetic midpoint of the actual
mass endpoints, not at the lower endpoint. -/
theorem neutral_finite_midpoint_exact (a : ℝ) (ha : 0 < a)
    (i : Fin K) (q : Fin (C+1)) :
    directionalInverseTemperature a 0 i q = neutralBetaLimit a (massMidpoint a i q) := by
  rw [neutral_beta_exact a ha i q, neutralBetaLimit, massMidpoint,
    mass_neutral, mass_neutral]
  ring

theorem neutral_finite_midpoint_calibration_iff (a : ℝ) (ha : 0 < a)
    (i : Fin K) (q : Fin (C+1)) :
    directionalInverseTemperature a 0 i q = 8 * Real.pi * massMidpoint a i q ↔
      areaDensity a = 1 / 4 := by
  rw [neutral_finite_midpoint_exact a ha i q]
  exact neutral_beta_calibration_iff a _ (mass_midpoint_positive a ha i q)

/-- Under a matched coefficient, the accepted lower-end finite correction
is still strictly positive with its same quantitative bill. -/
theorem neutral_matched_lower_error (a : ℝ) (ha : 0 < a)
    (hmatch : areaDensity a = 1 / 4) (i : Fin K) (q : Fin (C+1)) :
    0 < directionalInverseTemperature a 0 i q /
      (8 * Real.pi * mass a 0 (i.castSucc,q)) - 1 ∧
    directionalInverseTemperature a 0 i q /
      (8 * Real.pi * mass a 0 (i.castSucc,q)) - 1 ≤
        1 / (4 * (quanta (i.castSucc,q) : ℝ)) := by
  have hb : neutralBetaLimit a (mass a 0 (i.castSucc,q)) =
      8 * Real.pi * mass a 0 (i.castSucc,q) :=
    (neutral_beta_calibration_iff a _ (mass_pos a 0 ha _)).2 hmatch
  constructor
  · simpa only [neutralRelativeError, hb] using neutral_relative_error_positive a ha i q
  · simpa only [neutralRelativeError, hb] using neutral_relative_error_bound a ha i q

def referenceConstant (Sref lambda Aref : ℝ) : ℝ := Sref - lambda * Aref

theorem reference_value_return (Sref lambda Aref : ℝ) :
    lambda * Aref + referenceConstant Sref lambda Aref = Sref := by
  unfold referenceConstant
  ring

theorem reference_constant_unique (Sref lambda Aref S0 : ℝ)
    (h : Sref = lambda * Aref + S0) : S0 = referenceConstant Sref lambda Aref := by
  unfold referenceConstant
  linarith

/-- Keeping the original count and its actual density fixes the original
source reference constant to zero, at any physical source shell. -/
theorem actual_source_reference_constant (a : ℝ) (ha : 0 < a) (s : Sector K C) :
    referenceConstant (entropy s) (areaDensity a) (area a s) = 0 := by
  rw [referenceConstant, source_entropy_area a ha s, sub_self]

abbrev ShiftedInterior (D : ℕ) (s : Sector K C) := Fin D × Interior s

theorem shifted_interior_card (D : ℕ) (s : Sector K C) :
    Fintype.card (ShiftedInterior D s) = D * 2 ^ quanta s := by
  simp [ShiftedInterior, interior_card]

def shiftedEntropy (D : ℕ) (s : Sector K C) : ℝ :=
  Real.log (Fintype.card (ShiftedInterior D s))

/-- This is a changed source with D independent microstates per old
microstate. D>0 is required; the empty D=0 catalog is not normalized. -/
theorem shifted_entropy_eq (D : ℕ) (hD : 0 < D) (s : Sector K C) :
    shiftedEntropy D s = Real.log D + entropy s := by
  have hDn : (D : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hD
  have hn : (Fintype.card (Interior s) : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (interior_card_positive s)
  have hc : Fintype.card (ShiftedInterior D s) = D * Fintype.card (Interior s) := by
    simp [ShiftedInterior]
  rw [shiftedEntropy, hc, Nat.cast_mul, Real.log_mul hDn hn]
  rfl

def shiftedLaw (D : ℕ) (hD : 0 < D) (s : Sector K C) :
    FiniteLaw (ShiftedInterior D s) := by
  letI : Nonempty (ShiftedInterior D s) :=
    ⟨(⟨0,hD⟩, Classical.choice (inferInstance : Nonempty (Interior s)))⟩
  exact FiniteLaw.uniform _

theorem shifted_uniform_entropy (D : ℕ) (hD : 0 < D) (s : Sector K C) :
    (shiftedLaw D hD s).entropy = shiftedEntropy D s := by
  letI : Nonempty (ShiftedInterior D s) :=
    ⟨(⟨0,hD⟩, Classical.choice (inferInstance : Nonempty (Interior s)))⟩
  exact SixBirdsBH.Horizon.uniform_entropy

theorem shifted_entropy_original (s : Sector K C) : shiftedEntropy 1 s = entropy s := by
  simpa only [Nat.cast_one, Real.log_one, zero_add] using
    shifted_entropy_eq 1 (by norm_num) s

theorem shifted_entropy_difference (D : ℕ) (hD : 0 < D)
    (i : Fin K) (q : Fin (C+1)) :
    shiftedEntropy D (i.succ,q) - shiftedEntropy D (i.castSucc,q) = Real.log 2 := by
  rw [shifted_entropy_eq D hD, shifted_entropy_eq D hD]
  have h := entropy_step i q
  change entropy (i.succ,q) - entropy (i.castSucc,q) = Real.log 2 at h
  linarith

def shiftedDirectionalInverseTemperature (D : ℕ) (a chargeStep : ℝ)
    (i : Fin K) (q : Fin (C+1)) : ℝ :=
  (shiftedEntropy D (i.succ,q) - shiftedEntropy D (i.castSucc,q)) /
    massDifference a chargeStep i q

theorem shifted_beta_unchanged (D : ℕ) (hD : 0 < D) (a chargeStep : ℝ)
    (i : Fin K) (q : Fin (C+1)) :
    shiftedDirectionalInverseTemperature D a chargeStep i q =
      directionalInverseTemperature a chargeStep i q := by
  rw [shiftedDirectionalInverseTemperature, shifted_entropy_difference D hD,
    directionalInverseTemperature, entropy_difference_log_two]

def shiftedNeutralEntropyExtension (D : ℕ) (a M : ℝ) : ℝ :=
  Real.log D + neutralEntropyExtension a M

theorem shifted_extension_matches (D : ℕ) (hD : 0 < D)
    (a : ℝ) (ha : 0 < a) (s : Sector K C) :
    shiftedNeutralEntropyExtension D a (mass a 0 s) = shiftedEntropy D s := by
  rw [shiftedNeutralEntropyExtension, neutral_entropy_extension_matches a ha s,
    shifted_entropy_eq D hD s]

theorem shifted_extension_hasDerivAt (D : ℕ) (a M : ℝ) :
    HasDerivAt (shiftedNeutralEntropyExtension D a) (neutralBetaLimit a M) M :=
  (neutral_entropy_extension_hasDerivAt a M).const_add (Real.log D)

theorem shifted_reference_constant (D : ℕ) (hD : 0 < D)
    (a : ℝ) (ha : 0 < a) (s : Sector K C) :
    referenceConstant (shiftedEntropy D s) (areaDensity a) (area a s) = Real.log D := by
  rw [referenceConstant, shifted_entropy_eq D hD s, source_entropy_area a ha s]
  ring

#print axioms areaDensity
#print axioms area_density_positive
#print axioms source_entropy_area
#print axioms source_density_ratio
#print axioms source_difference_coefficient
#print axioms neutral_beta_density
#print axioms neutral_beta_calibration_iff
#print axioms density_quarter_iff_area_spacing
#print axioms neutral_beta_spacing_iff
#print axioms massMidpoint
#print axioms mass_midpoint_positive
#print axioms neutral_finite_midpoint_exact
#print axioms neutral_finite_midpoint_calibration_iff
#print axioms neutral_matched_lower_error
#print axioms referenceConstant
#print axioms reference_value_return
#print axioms reference_constant_unique
#print axioms actual_source_reference_constant
#print axioms ShiftedInterior
#print axioms shifted_interior_card
#print axioms shiftedEntropy
#print axioms shifted_entropy_eq
#print axioms shiftedLaw
#print axioms shifted_uniform_entropy
#print axioms shifted_entropy_original
#print axioms shifted_entropy_difference
#print axioms shiftedDirectionalInverseTemperature
#print axioms shifted_beta_unchanged
#print axioms shiftedNeutralEntropyExtension
#print axioms shifted_extension_matches
#print axioms shifted_extension_hasDerivAt
#print axioms shifted_reference_constant

end SixBirdsBH.Thermodynamics.Norm
