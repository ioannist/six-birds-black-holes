import SixBirdsBH.Thermodynamics.Shells
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Independent Schwarzschild finite spherical enclosure comparison.

The imported geometric recognition is the flat-reference Brown--York energy
`R * (1 - sqrt (1 - 2*M/R))`. The source entropy remains the actual shell count
at arbitrary positive area spacing. Proper wall energy and proper wall clock
are distinct from ADM mass and asymptotic clock. This stationary comparison
contains no evaporation, work-term law, or absolute temperature normalization.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker
open SixBirdsQGGR

namespace SixBirdsBH.Thermodynamics.Sign.Cavity

open SixBirdsBH.Thermodynamics.Shells

def lapse (R M : ℝ) : ℝ := 1 - 2 * M / R

def energy (R M : ℝ) : ℝ := R * (1 - Real.sqrt (lapse R M))

def kappa (a : ℝ) : ℝ := 32 * Real.pi * Real.log 2 / a

/-- The continuous extension is earned by the neutral area/mass-square return. -/
def entropyExtension (a M : ℝ) : ℝ := (16 * Real.pi * Real.log 2 / a) * M ^ 2

def betaWall (a R M : ℝ) : ℝ := kappa a * M * Real.sqrt (lapse R M)

def betaSlope (a R M : ℝ) : ℝ :=
  kappa a * (1 - 3 * M / R) / Real.sqrt (lapse R M)

/-- Heat capacity with respect to proper wall energy, away from the turning point. -/
def heatCapacity (a R M : ℝ) : ℝ :=
  -(betaWall a R M) ^ 2 * (1 / Real.sqrt (lapse R M)) / betaSlope a R M

theorem kappa_pos (a : ℝ) (ha : 0 < a) : 0 < kappa a := by
  unfold kappa
  exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (Real.log_pos (by norm_num))) ha

theorem lapse_pos (R M : ℝ) (hR : 0 < R) (hM : M < R / 2) :
    0 < lapse R M := by
  unfold lapse
  have h : 2 * M / R < 1 := (div_lt_one hR).mpr (by linarith)
  linarith

theorem entropyExtension_on_shell {K C : ℕ} (a : ℝ) (ha : 0 < a)
    (s : Sector K C) : entropyExtension a (mass a 0 s) = entropy s := by
  have h := entropy_area_scaled a s
  rw [neutral_area_mass_square a ha s] at h
  unfold entropyExtension
  field_simp [ne_of_gt ha]
  nlinarith [h]

theorem entropyExtension_hasDerivAt (a M : ℝ) :
    HasDerivAt (entropyExtension a) (kappa a * M) M := by
  convert ((hasDerivAt_id M).pow 2).const_mul
    (16 * Real.pi * Real.log 2 / a) using 1 <;>
    simp [entropyExtension, kappa] <;> ring

theorem lapse_hasDerivAt (R M : ℝ) :
    HasDerivAt (lapse R) (-(2 / R)) M := by
  convert (hasDerivAt_const M (1 : ℝ)).sub
    (((hasDerivAt_id M).const_mul 2).div_const R) using 1 <;>
    simp [lapse] <;> ring

theorem energy_hasDerivAt (R M : ℝ) (hR : 0 < R) (hM : M < R / 2) :
    HasDerivAt (energy R) (1 / Real.sqrt (lapse R M)) M := by
  have hf := lapse_pos R M hR hM
  have hs := (lapse_hasDerivAt R M).sqrt (ne_of_gt hf)
  have hn := ne_of_gt (Real.sqrt_pos.mpr hf)
  convert ((hasDerivAt_const M (1 : ℝ)).sub hs).const_mul R using 1
  field_simp [ne_of_gt hR, hn]
  <;> ring

theorem betaWall_hasDerivAt (a R M : ℝ) (hR : 0 < R) (hM : M < R / 2) :
    HasDerivAt (betaWall a R) (betaSlope a R M) M := by
  have hf := lapse_pos R M hR hM
  have hs := (lapse_hasDerivAt R M).sqrt (ne_of_gt hf)
  have hn := ne_of_gt (Real.sqrt_pos.mpr hf)
  have hsq := Real.sq_sqrt (le_of_lt hf)
  have hsqR : R * (Real.sqrt (lapse R M)) ^ 2 = R - 2 * M := by
    rw [hsq]
    unfold lapse
    field_simp [ne_of_gt hR]
  convert (((hasDerivAt_id M).const_mul (kappa a)).mul hs) using 1
  unfold betaSlope
  simp only [id_eq, one_mul]
  field_simp [ne_of_gt hR, hn]
  linear_combination -(kappa a) * hsqR

/-- Derived entropy slope divided by the independently derived wall-energy slope. -/
theorem betaWall_derivative_ratio (a R M : ℝ) (hR : 0 < R)
    (hM : M < R / 2) :
    deriv (entropyExtension a) M / deriv (energy R) M = betaWall a R M := by
  rw [(entropyExtension_hasDerivAt a M).deriv, (energy_hasDerivAt R M hR hM).deriv]
  unfold betaWall
  simp only [div_eq_mul_inv, one_mul, inv_inv]

theorem betaWall_pos (a R M : ℝ) (ha : 0 < a) (hR : 0 < R)
    (hM : 0 < M) (hwall : M < R / 2) : 0 < betaWall a R M := by
  exact mul_pos (mul_pos (kappa_pos a ha) hM)
    (Real.sqrt_pos.mpr (lapse_pos R M hR hwall))

theorem betaSlope_pos_small (a R M : ℝ) (ha : 0 < a) (hR : 0 < R)
    (hM : M < R / 3) : 0 < betaSlope a R M := by
  have hwall : M < R / 2 := by linarith
  have h : 3 * M / R < 1 := (div_lt_one hR).mpr (by linarith)
  exact div_pos (mul_pos (kappa_pos a ha) (by linarith))
    (Real.sqrt_pos.mpr (lapse_pos R M hR hwall))

theorem betaSlope_neg_stable (a R M : ℝ) (ha : 0 < a) (hR : 0 < R)
    (hstable : R / 3 < M) (hwall : M < R / 2) : betaSlope a R M < 0 := by
  have h : 1 < 3 * M / R := (one_lt_div hR).mpr (by linarith)
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (kappa_pos a ha) (by linarith))
    (Real.sqrt_pos.mpr (lapse_pos R M hR hwall))

theorem betaSlope_turning (a R : ℝ) (hR : 0 < R) : betaSlope a R (R / 3) = 0 := by
  unfold betaSlope
  have h : 1 - 3 * (R / 3) / R = 0 := by field_simp [ne_of_gt hR]; ring
  rw [h, mul_zero, zero_div]

theorem heatCapacity_neg_small (a R M : ℝ) (ha : 0 < a) (hR : 0 < R)
    (hM : 0 < M) (hsmall : M < R / 3) : heatCapacity a R M < 0 := by
  have hwall : M < R / 2 := by linarith
  have hb := betaWall_pos a R M ha hR hM hwall
  have hs := Real.sqrt_pos.mpr (lapse_pos R M hR hwall)
  unfold heatCapacity
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hb)) (one_div_pos.mpr hs))
    (betaSlope_pos_small a R M ha hR hsmall)

theorem heatCapacity_pos_stable (a R M : ℝ) (ha : 0 < a) (hR : 0 < R)
    (hstable : R / 3 < M) (hwall : M < R / 2) : 0 < heatCapacity a R M := by
  have hM : 0 < M := by linarith
  have hb := betaWall_pos a R M ha hR hM hwall
  have hs := Real.sqrt_pos.mpr (lapse_pos R M hR hwall)
  unfold heatCapacity
  exact div_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hb)) (one_div_pos.mpr hs))
    (betaSlope_neg_stable a R M ha hR hstable hwall)

theorem betaWall_strictAntiOn_stable (a R : ℝ) (ha : 0 < a) (hR : 0 < R) :
    StrictAntiOn (betaWall a R) (Set.Ioo (R / 3) (R / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro M hM
    exact (betaWall_hasDerivAt a R M hR hM.2).continuousAt.continuousWithinAt
  · intro M hM
    have hm : M ∈ Set.Ioo (R / 3) (R / 2) := interior_subset hM
    rw [(betaWall_hasDerivAt a R M hR hm.2).deriv]
    exact betaSlope_neg_stable a R M ha hR hm.1 hm.2

theorem betaWall_strictMonoOn_small (a R : ℝ) (ha : 0 < a) (hR : 0 < R) :
    StrictMonoOn (betaWall a R) (Set.Ioo 0 (R / 3)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro M hM
    exact (betaWall_hasDerivAt a R M hR (by linarith [hM.2])).continuousAt.continuousWithinAt
  · intro M hM
    have hm : M ∈ Set.Ioo 0 (R / 3) := interior_subset hM
    rw [(betaWall_hasDerivAt a R M hR (by linarith [hm.2])).deriv]
    exact betaSlope_pos_small a R M ha hR hm.2

/-- Rationalized energy difference, valid for arbitrary two masses inside the wall. -/
theorem energy_difference (R L U : ℝ) (hR : 0 < R)
    (hL : L < R / 2) (hU : U < R / 2) :
    energy R U - energy R L =
      2 * (U - L) / (Real.sqrt (lapse R L) + Real.sqrt (lapse R U)) := by
  have hl := lapse_pos R L hR hL
  have hu := lapse_pos R U hR hU
  have hsl := Real.sq_sqrt (le_of_lt hl)
  have hsu := Real.sq_sqrt (le_of_lt hu)
  have hn : Real.sqrt (lapse R L) + Real.sqrt (lapse R U) ≠ 0 :=
    ne_of_gt (add_pos (Real.sqrt_pos.mpr hl) (Real.sqrt_pos.mpr hu))
  apply (eq_div_iff hn).mpr
  unfold energy
  have hdiff : lapse R L - lapse R U = 2 * (U - L) / R := by unfold lapse; ring
  calc
    (R * (1 - Real.sqrt (lapse R U)) - R * (1 - Real.sqrt (lapse R L))) *
        (Real.sqrt (lapse R L) + Real.sqrt (lapse R U)) =
        R * ((Real.sqrt (lapse R L)) ^ 2 - (Real.sqrt (lapse R U)) ^ 2) := by ring
    _ = R * (lapse R L - lapse R U) := by rw [hsl, hsu]
    _ = 2 * (U - L) := by rw [hdiff]; field_simp [ne_of_gt hR]

theorem energy_difference_pos (R L U : ℝ) (hR : 0 < R) (hLU : L < U)
    (hU : U < R / 2) : 0 < energy R U - energy R L := by
  rw [energy_difference R L U hR (lt_trans hLU hU) hU]
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hLU))
    (add_pos (Real.sqrt_pos.mpr (lapse_pos R L hR (lt_trans hLU hU)))
      (Real.sqrt_pos.mpr (lapse_pos R U hR hU)))

/-- Exact finite cell quotient; no claim that its turnover is exactly R/3. -/
def finiteBeta (a R L U : ℝ) : ℝ :=
  (entropyExtension a U - entropyExtension a L) / (energy R U - energy R L)

theorem finiteBeta_formula (a R L U : ℝ) (hR : 0 < R) (hLU : L < U)
    (hU : U < R / 2) :
    finiteBeta a R L U = (kappa a / 4) * (L + U) *
      (Real.sqrt (lapse R L) + Real.sqrt (lapse R U)) := by
  unfold finiteBeta
  rw [energy_difference R L U hR (lt_trans hLU hU) hU]
  unfold entropyExtension kappa
  field_simp [ne_of_gt (sub_pos.mpr hLU)]
  <;> ring

/-- The enclosure energy is consumed by the accepted actual physical code. -/
def wallHamiltonian {K C : ℕ} (a R : ℝ) :
    CMatrix (PhysicalInterior K C × PhysicalExterior K C)
      (PhysicalInterior K C × PhysicalExterior K C) :=
  (1 : CMatrix (PhysicalInterior K C) (PhysicalInterior K C)) ⊗ₖ
    exteriorSectorOperator (fun s : Sector K C => (energy R (mass a 0 s) : ℂ))

theorem wallHamiltonian_hermitian {K C : ℕ} (a R : ℝ) :
    (wallHamiltonian (K := K) (C := C) a R).IsHermitian := by
  change (wallHamiltonian a R)ᴴ = wallHamiltonian a R
  unfold wallHamiltonian
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    (exterior_sector_operator_hermitian (fun s : Sector K C => energy R (mass a 0 s))).eq]

theorem wallHamiltonian_compression {K C : ℕ} (a R : ℝ) :
    (code (K := K) (C := C))ᴴ * wallHamiltonian (K := K) (C := C) a R *
      (code (K := K) (C := C)) =
      logicalSectorOperator (fun s : Sector K C => (energy R (mass a 0 s) : ℂ)) :=
  sector_operator_compression _

theorem catalog_wall_readout {K C : ℕ} (a R : ℝ) (x : Logical K C) :
    Matrix.trace (wallHamiltonian a R * (catalog x).matrix) =
      (energy R (mass a 0 x.1) : ℂ) := catalog_sector_expectation _ x

theorem microcanonical_wall_readout {K C : ℕ} (a R : ℝ) (s : Sector K C) :
    Matrix.trace (wallHamiltonian a R * (microcanonicalCatalog s).matrix) =
      (energy R (mass a 0 s) : ℂ) := microcanonical_sector_expectation _ s

theorem native_wall_readout {K C : ℕ} (a R : ℝ) (x : FixedCatalog K C) :
    Matrix.trace (nativeSectorReadout (fun s => (energy R (mass a 0 s) : ℂ)) *
      (nativeCurrent x).matrix) = (energy R (mass a 0 x.1) : ℂ) :=
  native_sector_expectation _ x

#print axioms lapse
#print axioms energy
#print axioms kappa
#print axioms entropyExtension
#print axioms betaWall
#print axioms betaSlope
#print axioms heatCapacity
#print axioms kappa_pos
#print axioms lapse_pos
#print axioms entropyExtension_on_shell
#print axioms entropyExtension_hasDerivAt
#print axioms lapse_hasDerivAt
#print axioms energy_hasDerivAt
#print axioms betaWall_hasDerivAt
#print axioms betaWall_derivative_ratio
#print axioms betaWall_pos
#print axioms betaSlope_pos_small
#print axioms betaSlope_neg_stable
#print axioms betaSlope_turning
#print axioms heatCapacity_neg_small
#print axioms heatCapacity_pos_stable
#print axioms betaWall_strictAntiOn_stable
#print axioms betaWall_strictMonoOn_small
#print axioms energy_difference
#print axioms energy_difference_pos
#print axioms finiteBeta
#print axioms finiteBeta_formula
#print axioms wallHamiltonian
#print axioms wallHamiltonian_hermitian
#print axioms wallHamiltonian_compression
#print axioms catalog_wall_readout
#print axioms microcanonical_wall_readout
#print axioms native_wall_readout

end SixBirdsBH.Thermodynamics.Sign.Cavity
