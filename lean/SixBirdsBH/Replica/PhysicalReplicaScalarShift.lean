import SixBirdsBH.Replica.PhysicalThermofield

/-! A scalar energy shift changes the thermal amplitude by a global
factor and cancels in the normalized reduced state at every time. -/
noncomputable section
open Matrix Finset NormedSpace
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] [DecidableEq B] in
private theorem physical_tfd_norm_sq_smul (c : ℂ) (K : Matrix (A × B) (A × B) ℂ) :
    physicalTFDNormSq (c • K) = Complex.normSq c * physicalTFDNormSq K := by
  simp only [physicalTFDNormSq,Matrix.smul_apply,smul_eq_mul,Complex.normSq_mul,← Finset.mul_sum]

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
private theorem physical_tfd_gram_smul (c : ℂ) (K : Matrix (A × B) (A × B) ℂ) :
    physicalTFDGram (c • K) = Complex.normSq c • physicalTFDGram K := by
  ext i j
  simp only [physicalTFDGram,Matrix.smul_apply,smul_eq_mul,Complex.real_smul,mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [StarMul.star_mul,← Complex.mul_conj,← Complex.star_def]
  ring

omit [DecidableEq A] [DecidableEq B] in
private theorem physical_tfd_reduced_smul (c : ℂ) (hc : c ≠ 0)
    (K : Matrix (A × B) (A × B) ℂ) (hK : 0 < physicalTFDNormSq K) :
    ∃ h : 0 < physicalTFDNormSq (c • K),
      (physicalTFDReducedDensity (c • K) h).matrix = (physicalTFDReducedDensity K hK).matrix := by
  have hpos : 0 < Complex.normSq c := Complex.normSq_pos.mpr hc
  refine ⟨by rw [physical_tfd_norm_sq_smul]; exact mul_pos hpos hK,?_⟩
  change (physicalTFDNormSq (c • K))⁻¹ • physicalTFDGram (c • K) =
    (physicalTFDNormSq K)⁻¹ • physicalTFDGram K
  rw [physical_tfd_norm_sq_smul,physical_tfd_gram_smul,smul_smul]
  congr 1
  field_simp [hpos.ne',hK.ne']

theorem physical_thermal_amplitude_add_scalar (H : Matrix (A × B) (A × B) ℂ) (δ β t : ℝ) :
    physicalThermalAmplitude (H + (δ : ℂ) • 1) β t =
      Complex.exp ((Complex.ofReal (-β/2) - Complex.I*(t : ℂ))*(δ : ℂ)) • physicalThermalAmplitude H β t := by
  letI : NormedAlgebra ℚ (Matrix (A × B) (A × B) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let z := Complex.ofReal (-β/2) - Complex.I*(t : ℂ)
  change exp (z • (H+(δ : ℂ) • 1)) = Complex.exp (z*(δ : ℂ)) • exp (z • H)
  rw [smul_add,smul_smul,← Algebra.algebraMap_eq_smul_one,
    NormedSpace.exp_add_of_commute (Algebra.commutes _ _).symm,← NormedSpace.algebraMap_exp_comm,
    ← Complex.exp_eq_exp_ℂ,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one]

/-- Invariance of the actual normalized reduced thermal state, and
therefore of each factor in the two-time normalized purity product. -/
theorem physical_thermal_reduced_add_scalar (H : Matrix (A × B) (A × B) ℂ) (δ β t : ℝ)
    (hH : 0 < physicalTFDNormSq (physicalThermalAmplitude H β t)) :
    ∃ h : 0 < physicalTFDNormSq (physicalThermalAmplitude (H+(δ : ℂ) • 1) β t),
      (physicalTFDReducedDensity (physicalThermalAmplitude (H+(δ : ℂ) • 1) β t) h).matrix =
        (physicalTFDReducedDensity (physicalThermalAmplitude H β t) hH).matrix := by
  simp_rw [physical_thermal_amplitude_add_scalar]
  exact physical_tfd_reduced_smul _ (Complex.exp_ne_zero _) _ hH

#print axioms physical_thermal_amplitude_add_scalar
#print axioms physical_thermal_reduced_add_scalar

end SixBirdsBH.Replica
