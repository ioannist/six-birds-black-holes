import SixBirdsBH.Replica.Gravitational.Continuation
import SixBirdsBH.Replica.Gravitational.CatalogRows
import SixBirdsQGGR.Foundation.States
import SixBirdsQGGR.Foundation.PartialTrace

/-! Actual per-block normalization and nested external states of the EOW
preparation. The inputs are raw coefficients, not a density or an entropy
path supplied with its desired readout. Positive computed norm is the sole
nonzero-preparation premise; the Gaussian source earns it almost surely in
the mathematical gravitational return. This file does not formalize that
Gaussian measure or turn the reveal clock into Lorentzian evaporation. -/
noncomputable section
open scoped BigOperators ComplexOrder
open SixBirdsQGGR
namespace SixBirdsBH.Replica.Gravitational

variable {I U V H L : Type*} [Fintype I] [Fintype U] [Fintype V] [Fintype H]
  [DecidableEq U] [DecidableEq V] [DecidableEq H]
  [Fintype L] [Nonempty L] [DecidableEq L]

def coefficientNorm (C : I → ℂ) : ℝ := ∑ i, Complex.normSq (C i)

theorem coefficientNorm_nonneg (C : I → ℂ) : 0 ≤ coefficientNorm C :=
  Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (C i))

def normalizedCoefficient (C : I → ℂ) (i : I) : ℂ :=
  C i / (Real.sqrt (coefficientNorm C) : ℂ)

theorem normalizedCoefficient_norm (C : I → ℂ) (hC : 0 < coefficientNorm C) :
    (∑ i, normalizedCoefficient C i * star (normalizedCoefficient C i)) = 1 := by
  have hsq : (Real.sqrt (coefficientNorm C) : ℂ) *
      (Real.sqrt (coefficientNorm C) : ℂ) = (coefficientNorm C : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (coefficientNorm_nonneg C)
  have hsum : (∑ i, C i * star (C i)) = (coefficientNorm C : ℂ) := by
    unfold coefficientNorm
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    exact Complex.mul_conj (C i)
  calc
    _ = ∑ i, (C i * star (C i)) / (coefficientNorm C : ℂ) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [normalizedCoefficient, star_div₀, Complex.star_def,
        Complex.conj_ofReal, div_mul_div_comm, hsq]
    _ = (∑ i, C i * star (C i)) / (coefficientNorm C : ℂ) :=
      (Finset.sum_div _ _ _).symm
    _ = 1 := by rw [hsum]; exact div_self (by exact_mod_cast hC.ne')

def eowState (C : ((U × V) × H) → ℂ) (hC : 0 < coefficientNorm C) :
    Density ((U × V) × H) :=
  Density.pure (normalizedCoefficient C) (normalizedCoefficient_norm C hC)

def eowAB (C : ((U × V) × H) → ℂ) (hC : 0 < coefficientNorm C) : Density (U × V) :=
  (eowState C hC).marginalRight

def eowA (C : ((U × V) × H) → ℂ) (hC : 0 < coefficientNorm C) : Density U :=
  (eowAB C hC).marginalRight

/-- The actual reduced boundary matrix is the block Gram matrix divided by
its own total norm, preserving all external off-diagonal entries. -/
theorem eowAB_entry (C : ((U × V) × H) → ℂ) (hC : 0 < coefficientNorm C)
    (i j : U × V) :
    (eowAB C hC).matrix i j =
      (∑ h, C (i,h) * star (C (j,h))) / (coefficientNorm C : ℂ) := by
  have hsq : (Real.sqrt (coefficientNorm C) : ℂ) *
      (Real.sqrt (coefficientNorm C) : ℂ) = (coefficientNorm C : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (coefficientNorm_nonneg C)
  unfold eowAB Density.marginalRight partialTraceRight eowState Density.pure
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, normalizedCoefficient,
    star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, hsq]
  exact (Finset.sum_div _ _ _).symm

theorem eowA_entry (C : ((U × V) × H) → ℂ) (hC : 0 < coefficientNorm C)
    (i j : U) :
    (eowA C hC).matrix i j =
      ∑ v, (∑ h, C ((i,v),h) * star (C ((j,v),h))) / (coefficientNorm C : ℂ) := by
  change (∑ v, (eowAB C hC).matrix (i,v) (j,v)) = _
  simp only [eowAB_entry]

theorem eowA_replica_derivative (C : ((U × V) × H) → ℂ)
    (hC : 0 < coefficientNorm C) :
    HasDerivAt (fun n : ℝ => powerMoment n (eowA C hC).matrix)
      (-vonNeumannEntropy (eowA C hC).matrix) 1 :=
  density_powerMoment_derivative_one _

theorem eowAB_replica_derivative (C : ((U × V) × H) → ℂ)
    (hC : 0 < coefficientNorm C) :
    HasDerivAt (fun n : ℝ => powerMoment n (eowAB C hC).matrix)
      (-vonNeumannEntropy (eowAB C hC).matrix) 1 :=
  density_powerMoment_derivative_one _

theorem eow_catalog_vonNeumann_return (C : L → ((U × V) × H) → ℂ)
    (hC : ∀ label, 0 < coefficientNorm (C label)) :
    deriv (fun n => Real.log (annealedMoment (FiniteLaw.uniform L)
      (fun label => eowA (C label) (hC label)) n)) 1 =
      -meanEntropy (FiniteLaw.uniform L) (fun label => eowA (C label) (hC label)) ∧
    deriv (quenchedLogMoment (FiniteLaw.uniform L)
      (fun label => eowAB (C label) (hC label))) 1 =
      -meanEntropy (FiniteLaw.uniform L) (fun label => eowAB (C label) (hC label)) :=
  ⟨(annealed_log_derivative_one _ _).deriv, (quenched_log_derivative_one _ _).deriv⟩

#print axioms coefficientNorm_nonneg
#print axioms normalizedCoefficient_norm
#print axioms eowAB_entry
#print axioms eowA_entry
#print axioms eowA_replica_derivative
#print axioms eowAB_replica_derivative
#print axioms eow_catalog_vonNeumann_return

end SixBirdsBH.Replica.Gravitational
