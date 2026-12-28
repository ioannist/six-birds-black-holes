import SixBirdsBH.Architecture.ProductPreparations
import SixBirdsBH.Access.TomographyProjectors

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Architecture
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Access

/-- X, Y, Z preparation axes. Each sign is a separate actual pure density. -/
def localProbeDensity (axis : Fin 3) (b : Qubit) : Density Qubit :=
  if axis=0 then (basisState b).encode OneGate.h.matrix OneGate.h.isometry
  else if axis=1 then ((basisState b).encode OneGate.h.matrix OneGate.h.isometry).encode OneGate.s.matrix OneGate.s.isometry
  else basisState b

theorem local_probe_prepared (axis : Fin 3) (b : Qubit) :
    HasCliffordPreparation ((localProbeDensity axis b).reindex unitBasisEquiv.symm) := by
  have hb : HasCliffordPreparation ((basisState b).reindex unitBasisEquiv.symm) := by
    rw [basisState_reindex]
    exact unit_basis_prepared b
  fin_cases axis
  · exact unit_prepared_evolve _ hb .h
  · exact unit_prepared_evolve _ (unit_prepared_evolve _ hb .h) .s
  · exact hb

def preparationAxis (s : Fin 4) : Fin 3 := if s=1 then 0 else if s=2 then 1 else 2

theorem local_probe_effect (s : Fin 4) (b : Qubit) :
    (localProbeDensity (preparationAxis s) b).matrix=(localTomographyPOVM s).effect b := by
  fin_cases s <;> simp [preparationAxis,localProbeDensity,localTomographyPOVM,
    rotatePOVM,xPOVM,zPOVM,Density.encode,hUnitary,Matrix.conjTranspose_mul,Matrix.mul_assoc]

variable {D : Type*} [Fintype D] [DecidableEq D]

def logicalProbeDensity (axes : D → Fin 3) (b : Basis D) : Density (Basis D) :=
  FiniteTensor.density (fun d => localProbeDensity (axes d) (b d))

theorem logical_probe_prepared (axes : D → Fin 3) (b : Basis D) :
    HasCliffordPreparation (logicalProbeDensity axes b) :=
  product_has_clifford_preparation _ (fun d => local_probe_prepared (axes d) (b d))

theorem logical_probe_effect (s : D → Fin 4) (b : Basis D) :
    (logicalProbeDensity (fun d => preparationAxis (s d)) b).matrix=(tomographyPOVM s).effect b := by
  change FiniteTensor.matrix _=FiniteTensor.matrix _
  congr 1
  funext d
  exact local_probe_effect (s d) (b d)

/-- Signed combinations are used only for linear reconstruction. Every queried
input is a separately prepared positive normalized product state. -/
theorem logical_probe_pauli_span (s : D → Fin 4) :
    (∑ b : Basis D,(pauliSign s b : ℂ) •
      (logicalProbeDensity (fun d => preparationAxis (s d)) b).matrix)=pauliTensor s := by
  simp_rw [logical_probe_effect]
  exact tomography_spectral s

theorem logical_probe_z (b : Basis D) : logicalProbeDensity (fun _ => 2) b=basisState b := by
  apply density_ext
  ext a c
  change (∏ d : D,(basisState (b d)).matrix (a d) (c d))= _
  by_cases ha : a=b
  · subst a
    by_cases hc : c=b
    · subst c
      simp [basisState,Density.pure,Matrix.vecMulVec]
    · obtain ⟨d,hd⟩ := Function.ne_iff.mp hc
      have hz : (∏ d : D,(basisState (b d)).matrix (b d) (c d))=0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ d)
        simp [basisState,Density.pure,Matrix.vecMulVec,hd]
      rw [hz]
      simp [basisState,Density.pure,Matrix.vecMulVec,hc]
  · obtain ⟨d,hd⟩ := Function.ne_iff.mp ha
    have hz : (∏ d : D,(basisState (b d)).matrix (a d) (c d))=0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ d)
      simp [basisState,Density.pure,Matrix.vecMulVec,hd]
    rw [hz]
    simp [basisState,Density.pure,Matrix.vecMulVec,ha]

end SixBirdsBH.Architecture
