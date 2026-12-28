import SixBirdsBH.Evaporation.GeometricFrontier.Kernel5
import SixBirdsBH.Recovery.AccessCarrier

noncomputable section
open scoped BigOperators Matrix Kronecker
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery

private theorem rectangular_encoding_mul {I J K : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K]
    (U : CMatrix K J) (V : CMatrix J I) (hU : IsEncoding U) (hV : IsEncoding V) :
    IsEncoding (U*V) := by
  unfold IsEncoding at *
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.conjTranspose,hU,
    Matrix.one_mul,hV]

theorem frontier_kernel5_isometry (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ) :
    IsEncoding (frontierKernel5 w0 wL wR wT t) := by
  rw [frontier_kernel_compiled5]
  exact rectangular_encoding_mul _ _ (cliffordCircuit_isClifford _).1 zeroBlankInclusion5_isometry

variable {E : Type*} [Fintype E] [DecidableEq E]

def zeroBlankInput5 (σ : Density (PairSpace × Basis E)) : Density (Basis (Fin 5) × Basis E) :=
  σ.encode (zeroBlankInclusion5 ⊗ₖ (1 : CMatrix (Basis E) (Basis E)))
    (local_product_isometry _ 1 zeroBlankInclusion5_isometry (by simp [IsEncoding]))

def frontierDensity5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ)
    (σ : Density (PairSpace × Basis E)) : Density (Basis (Fin 5) × Basis E) :=
  σ.encode (frontierKernel5 w0 wL wR wT t ⊗ₖ (1 : CMatrix (Basis E) (Basis E)))
    (local_product_isometry _ 1 (frontier_kernel5_isometry _ _ _ _ _) (by simp [IsEncoding]))

/-- Arbitrary DF/E correlations; only the three ORIGINAL blanks are fixed0. -/
theorem frontier_density_original_state5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ)
    (σ : Density (PairSpace × Basis E)) :
    frontierDensity5 w0 wL wR wT t σ =
      (networkSchedule5 w0 wL wR wT).state (zeroBlankInput5 σ) t := by
  apply density_ext
  simp only [frontierDensity5,zeroBlankInput5,LegalSchedule.state,Density.encode]
  rw [frontier_kernel_compiled5,LegalSchedule.compiled_matrix]
  have hm : ((networkSchedule5 w0 wL wR wT).cumulative t * zeroBlankInclusion5) ⊗ₖ
      (1 : CMatrix (Basis E) (Basis E)) =
      ((networkSchedule5 w0 wL wR wT).cumulative t ⊗ₖ (1 : CMatrix (Basis E) (Basis E))) *
        (zeroBlankInclusion5 ⊗ₖ (1 : CMatrix (Basis E) (Basis E))) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [hm,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem frontier_cut_original5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ)
    (σ : Density (PairSpace × Basis E)) :
    (frontierDensity5 w0 wL wR wT t σ).reindex (LegalSchedule.chart (Equiv.refl (Fin 5)) t) =
      (networkSchedule5 w0 wL wR wT).atCut (zeroBlankInput5 σ) t := by
  rw [frontier_density_original_state5]
  rfl

theorem frontier_access_original5 (w0 wL wR wT : List (CliffordGate Bool))
    (c : EvaporationClock 5) (J : Finset (Fin 5)) (σ : Density (PairSpace × Basis E)) :
    selectedDensity (accessSet (order:=Equiv.refl (Fin 5)) c J) (frontierDensity5 w0 wL wR wT c.val σ) =
      scheduleAccessDensity (networkSchedule5 w0 wL wR wT) (zeroBlankInput5 σ) c J := by
  rw [frontier_density_original_state5]
  rfl

/-- Named original entropy uses its actual absorbing cut, not a chosen mask. -/
theorem frontier_entropy_original5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ)
    (σ : Density (PairSpace × Basis E)) :
    renyiTwoBits (((frontierDensity5 w0 wL wR wT (min t 5) σ).reindex
      (LegalSchedule.chart (Equiv.refl (Fin 5)) (min t 5))).marginalRight) =
      (networkSchedule5 w0 wL wR wT).entropy (zeroBlankInput5 σ) t := by
  rw [frontier_cut_original5]
  rfl

#print axioms frontier_kernel5_isometry
#print axioms frontier_density_original_state5
#print axioms frontier_cut_original5
#print axioms frontier_access_original5
#print axioms frontier_entropy_original5
end SixBirdsBH.Evaporation.GeometricFrontier
