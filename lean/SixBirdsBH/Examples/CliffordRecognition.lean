import SixBirdsBH.Evaporation.CliffordGateSemantics
import SixBirdsBH.Evaporation.CatalogPreparation

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Examples
open SixBirdsQGGR SixBirdsBH.Evaporation

theorem basis_encoded_matrix {I : Type*} [Fintype I] [DecidableEq I]
    (b : I) (U : CMatrix I I) (hU : IsEncoding U) (a c : I) :
    ((basisState b).encode U hU).matrix a c = U a b * star (U c b) := by
  simp [basisState, Density.encode, Density.pure, Matrix.vecMulVec,
    Matrix.mul_apply, Matrix.conjTranspose_apply, mul_ite, ite_mul]

def bellCircuitDensity : Density (Qubit × Qubit) :=
  (basisState (0,0)).encode (relocate twoBasisEquiv (cliffordCircuitMatrix bellWord))
    (relocate_isometry _ _ (cliffordCircuit_isClifford bellWord).1)

theorem bellCircuit_zero_column (a : Qubit × Qubit) :
    relocate twoBasisEquiv (cliffordCircuitMatrix bellWord) a (0,0) =
      if a.1=a.2 then hadamardCoefficient else 0 := by
  rw [bellWord_matrix]
  rcases a with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [cxMatrix, SingleClifford.matrix, Matrix.mul_apply, Matrix.kronecker_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The typed H/CX word, acting on its actual normalized zero input, produces
the mixed one-qubit marginal. This is an explicit matrix calculation. -/
theorem bellCircuit_marginal : bellCircuitDensity.marginalRight.matrix =
    !![(1/2 : ℂ),0;0,1/2] := by
  have hr : hadamardCoefficient * star hadamardCoefficient = (1/2 : ℂ) := by
    simpa only [mul_comm] using hadamardCoefficient_norm
  ext i j
  change (∑ q : Qubit, ((basisState (0,0)).encode
    (relocate twoBasisEquiv (cliffordCircuitMatrix bellWord)) _).matrix (i,q) (j,q)) = _
  simp only [basis_encoded_matrix, bellCircuit_zero_column]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ] <;> exact hr

theorem bellCircuit_entropy_one : renyiTwoBits bellCircuitDensity.marginalRight = 1 := by
  rw [renyiTwoBits_eq_purity, bellCircuit_marginal]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, Real.log_div, hlog]

end SixBirdsBH.Examples
