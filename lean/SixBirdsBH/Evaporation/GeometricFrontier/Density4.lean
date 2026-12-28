import SixBirdsBH.Evaporation.GeometricFrontier.Kernel4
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

theorem frontier_kernel4_isometry (w0 wL wR : List (CliffordGate Bool)) (t : ℕ) :
    IsEncoding (frontierKernel4 w0 wL wR t) := by
  rw [frontier_kernel_compiled4]
  exact rectangular_encoding_mul _ _ (cliffordCircuit_isClifford _).1 zeroBlankInclusion4_isometry

variable {E : Type*} [Fintype E] [DecidableEq E]

def zeroBlankInput4 (σ : Density (PairSpace × Basis E)) : Density (Basis (Fin 4) × Basis E) :=
  σ.encode (zeroBlankInclusion4 ⊗ₖ (1 : CMatrix (Basis E) (Basis E)))
    (local_product_isometry _ 1 zeroBlankInclusion4_isometry (by simp [IsEncoding]))

def frontierDensity4 (w0 wL wR : List (CliffordGate Bool)) (t : ℕ)
    (σ : Density (PairSpace × Basis E)) : Density (Basis (Fin 4) × Basis E) :=
  σ.encode (frontierKernel4 w0 wL wR t ⊗ₖ (1 : CMatrix (Basis E) (Basis E)))
    (local_product_isometry _ 1 (frontier_kernel4_isometry _ _ _ _) (by simp [IsEncoding]))

/-- Arbitrary DF/E correlations; only the two ORIGINAL blanks are fixed0. -/
theorem frontier_density_original_state4 (w0 wL wR : List (CliffordGate Bool)) (t : ℕ)
    (σ : Density (PairSpace × Basis E)) :
    frontierDensity4 w0 wL wR t σ =
      (networkSchedule4 w0 wL wR).state (zeroBlankInput4 σ) t := by
  apply density_ext
  simp only [frontierDensity4,zeroBlankInput4,LegalSchedule.state,Density.encode]
  rw [frontier_kernel_compiled4,LegalSchedule.compiled_matrix]
  have hm : ((networkSchedule4 w0 wL wR).cumulative t * zeroBlankInclusion4) ⊗ₖ
      (1 : CMatrix (Basis E) (Basis E)) =
      ((networkSchedule4 w0 wL wR).cumulative t ⊗ₖ (1 : CMatrix (Basis E) (Basis E))) *
        (zeroBlankInclusion4 ⊗ₖ (1 : CMatrix (Basis E) (Basis E))) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [hm,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem frontier_cut_original4 (w0 wL wR : List (CliffordGate Bool)) (t : ℕ)
    (σ : Density (PairSpace × Basis E)) :
    (frontierDensity4 w0 wL wR t σ).reindex (LegalSchedule.chart (Equiv.refl (Fin 4)) t) =
      (networkSchedule4 w0 wL wR).atCut (zeroBlankInput4 σ) t := by
  rw [frontier_density_original_state4]
  rfl

theorem frontier_access_original4 (w0 wL wR : List (CliffordGate Bool))
    (c : EvaporationClock 4) (J : Finset (Fin 4)) (σ : Density (PairSpace × Basis E)) :
    selectedDensity (accessSet (order:=Equiv.refl (Fin 4)) c J) (frontierDensity4 w0 wL wR c.val σ) =
      scheduleAccessDensity (networkSchedule4 w0 wL wR) (zeroBlankInput4 σ) c J := by
  rw [frontier_density_original_state4]
  rfl

/-- Named original entropy uses its actual absorbing cut, not a chosen mask. -/
theorem frontier_entropy_original4 (w0 wL wR : List (CliffordGate Bool)) (t : ℕ)
    (σ : Density (PairSpace × Basis E)) :
    renyiTwoBits (((frontierDensity4 w0 wL wR (min t 4) σ).reindex
      (LegalSchedule.chart (Equiv.refl (Fin 4)) (min t 4))).marginalRight) =
      (networkSchedule4 w0 wL wR).entropy (zeroBlankInput4 σ) t := by
  rw [frontier_cut_original4]
  rfl

#print axioms frontier_kernel4_isometry
#print axioms frontier_density_original_state4
#print axioms frontier_cut_original4
#print axioms frontier_access_original4
#print axioms frontier_entropy_original4
end SixBirdsBH.Evaporation.GeometricFrontier
