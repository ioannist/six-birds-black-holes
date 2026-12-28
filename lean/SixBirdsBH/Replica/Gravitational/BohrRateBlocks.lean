import SixBirdsBH.Replica.Gravitational.BohrEmissionInstrument
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! The exact total-rate operator on all physical energy blocks.
Coincident Bohr labels do not incur a dimension or multiplicity cost. -/
noncomputable section
open Matrix Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace SixBirdsBH.Replica.Gravitational

variable {I : Type*} [Fintype I] [DecidableEq I]

def bohrEnergyProjection (E : I → ℝ) (z : ℝ) : Matrix I I ℂ :=
  diagonal (fun k => if E k = z then 1 else 0)

def bohrBathDiagonal (E : I → ℝ) (Ω z : ℝ) : Matrix I I ℂ :=
  diagonal (fun a => (emissionBath Ω (z - E a) : ℂ))

omit [DecidableEq I] in
private theorem bohr_rate_single_destination (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ)
    {Ω : ℝ} (hΩ : 0 < Ω) {i j : I} (h : E i = E j) (a : I) :
    (∑ ω : EmissionFrequency E,
      star (bohrEmissionOperator E O g Ω ω a i) * bohrEmissionOperator E O g Ω ω a j) =
      (g ^ 2 : ℝ) • (star (O a i) * (emissionBath Ω (E i - E a) : ℂ) * O a j) := by
  let w := E i - E a
  by_cases hw : 0 < w
  · let ω : EmissionFrequency E := ⟨w, mem_emission_frequencies.mpr ⟨hw, i, a, rfl⟩⟩
    rw [Finset.sum_eq_single ω]
    · have hJ : 0 ≤ emissionBath Ω w := by
        unfold emissionBath
        exact div_nonneg (le_max_right _ _) (add_nonneg hΩ.le (le_max_right _ _))
      have hs : (Real.sqrt (emissionBath Ω w) : ℂ) ^ 2 = (emissionBath Ω w : ℂ) := by
        exact_mod_cast Real.sq_sqrt hJ
      dsimp only [w] at hs
      simp only [bohrEmissionOperator, ω, w, ← h, ite_true,
        StarMul.star_mul, Complex.star_def, Complex.conj_ofReal, Complex.real_smul,
        Complex.ofReal_mul, Complex.ofReal_pow]
      linear_combination (g : ℂ) ^ 2 * (starRingEnd ℂ) (O a i) * O a j * hs
    · intro k _ hne
      have hk : E i - E a ≠ k.val := fun he => hne (Subtype.ext he.symm)
      simp [bohrEmissionOperator, hk]
    · simp
  · have hb : emissionBath Ω w = 0 := by
      simp [emissionBath, max_eq_right (le_of_not_gt hw)]
    change (∑ ω : EmissionFrequency E, star (bohrEmissionOperator E O g Ω ω a i) *
      bohrEmissionOperator E O g Ω ω a j) = (g ^ 2 : ℝ) • (star (O a i) * (emissionBath Ω w : ℂ) * O a j)
    rw [hb]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, smul_zero]
    apply Finset.sum_eq_zero
    intro k _
    have hk : E i - E a ≠ k.val := fun he => hw (by
      change 0 < E i - E a
      rw [he]
      exact (mem_emission_frequencies.mp k.property).1)
    simp [bohrEmissionOperator, hk]

theorem bohr_rate_energy_block_formula (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ)
    {Ω : ℝ} (hΩ : 0 < Ω) :
    bohrEmissionRate E O g Ω = g ^ 2 • ∑ z ∈ univ.image E,
      (O * bohrEnergyProjection E z)ᴴ * bohrBathDiagonal E Ω z * (O * bohrEnergyProjection E z) := by
  have hentry (z : ℝ) (i j : I) :
      ((O * bohrEnergyProjection E z)ᴴ * bohrBathDiagonal E Ω z * (O * bohrEnergyProjection E z)) i j =
        if E i = z ∧ E j = z then
          ∑ a, star (O a i) * (emissionBath Ω (z - E a) : ℂ) * O a j else 0 := by
    rw [Matrix.mul_apply]
    simp only [bohrEnergyProjection, bohrBathDiagonal, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    by_cases hi : E i = z <;> by_cases hj : E j = z <;> simp [hi, hj]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, hentry]
  by_cases h : E i = E j
  · rw [bohrEmissionRate, Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    simp_rw [bohr_rate_single_destination E O g hΩ h, ← Finset.smul_sum]
    rw [Finset.sum_eq_single (E i)]
    · simp [h]
    · intro z _ hne
      simp [Ne.symm hne]
    · simp
  · rw [bohr_emission_rate_same_energy E O g Ω h]
    rw [Finset.sum_eq_zero]
    · simp
    · intro z _
      exact if_neg (fun he => h (he.1.trans he.2.symm))

private theorem bohr_energy_projection_sum (E : I → ℝ) :
    (∑ z ∈ univ.image E, bohrEnergyProjection E z) = (1 : Matrix I I ℂ) := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases h : i = j
  · subst j
    simp only [bohrEnergyProjection, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    rw [Finset.sum_eq_single (E i)]
    · simp
    · intro z _ hne
      exact if_neg (Ne.symm hne)
    · simp
  · simp [bohrEnergyProjection, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

set_option maxHeartbeats 600000 in
/-- The exact collective-frequency rate op-norm has the source's
dimension-free ceiling, also on degenerate energy eigenspaces. -/
theorem bohr_rate_block_operator_bound (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ)
    {Ω : ℝ} (hΩ : 0 < Ω) :
    ‖bohrEmissionRate E O g Ω‖ ≤ g ^ 2 * ‖O‖ ^ 2 := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  let P := bohrEnergyProjection E
  let D := bohrBathDiagonal E Ω
  have hD (z : ℝ) : D z ≤ 1 := by
    apply Matrix.le_iff.mpr
    dsimp [D, bohrBathDiagonal]
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro a
    have hb : emissionBath Ω (z - E a) ≤ 1 := by
      unfold emissionBath
      exact (div_le_one (add_pos_of_pos_of_nonneg hΩ (le_max_right _ _))).mpr (by linarith)
    have hc : (1 : ℂ) - (emissionBath Ω (z - E a) : ℂ) =
        ((1 - emissionBath Ω (z - E a) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc]
    exact_mod_cast sub_nonneg.mpr hb
  have hP (z : ℝ) : (P z)ᴴ = P z := by
    simp [P, bohrEnergyProjection, Matrix.diagonal_conjTranspose, Pi.star_apply, apply_ite]
  have hPP (z : ℝ) : P z * P z = P z := by
    simp only [P, bohrEnergyProjection, Matrix.diagonal_mul_diagonal]
    congr 1
    ext a
    by_cases h : E a = z <;> simp [h]
  have hO : Oᴴ * O ≤ ‖O‖ ^ 2 • (1 : Matrix I I ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact CStarAlgebra.star_mul_le_algebraMap_norm_sq
  have hterm (z : ℝ) :
      (O * P z)ᴴ * D z * (O * P z) ≤ ‖O‖ ^ 2 • P z := by
    have h₁ := star_left_conjugate_le_conjugate (hD z) (O * P z)
    have h₂ := star_left_conjugate_le_conjugate hO (P z)
    change (O * P z)ᴴ * D z * (O * P z) ≤ (O * P z)ᴴ * 1 * (O * P z) at h₁
    change (P z)ᴴ * (Oᴴ * O) * P z ≤ (P z)ᴴ * (‖O‖ ^ 2 • (1 : Matrix I I ℂ)) * P z at h₂
    rw [Matrix.mul_one, Matrix.conjTranspose_mul] at h₁
    have hcomp : ((P z)ᴴ * Oᴴ) * (O * P z) = (P z)ᴴ * (Oᴴ * O) * P z := by
      simp [Matrix.mul_assoc]
    rw [hcomp, hP z] at h₁
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hP z, hPP z] at h₂
    rw [Matrix.conjTranspose_mul, hP z]
    calc
      _ ≤ P z * (Oᴴ * O) * P z := h₁
      _ ≤ _ := h₂
  have hsum : (∑ z ∈ univ.image E, (O * P z)ᴴ * D z * (O * P z)) ≤
      ‖O‖ ^ 2 • (1 : Matrix I I ℂ) := by
    calc
      _ ≤ ∑ z ∈ univ.image E, ‖O‖ ^ 2 • P z := Finset.sum_le_sum (fun z _ => hterm z)
      _ = _ := by rw [← Finset.smul_sum, bohr_energy_projection_sum E]
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity)
    (bohr_emission_rate_positive E O g Ω).nonneg).mpr
  rw [bohr_rate_energy_block_formula E O g hΩ, Algebra.algebraMap_eq_smul_one, ← smul_smul]
  apply Matrix.le_iff.mpr
  rw [← smul_sub]
  exact (Matrix.le_iff.mp hsum).smul (sq_nonneg g)

#print axioms bohr_rate_energy_block_formula
#print axioms bohr_rate_block_operator_bound

end SixBirdsBH.Replica.Gravitational
