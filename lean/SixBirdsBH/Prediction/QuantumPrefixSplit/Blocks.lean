import SixBirdsBH.Evaporation.FiniteBell
import SixBirdsBH.Evaporation.PureStates

/-! P137 UNCOMPILED draft. The immediate use is the ACTUAL GHZ-prefix
radiation marginal after tracing Ref, not an assumed statement about entropy.
No compiler has been invoked for this source. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Prediction.QuantumPrefixSplit
open SixBirdsQGGR SixBirdsBH.Evaporation

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Equal classical R0 blocks with arbitrary normalized quantum rows. -/
def balancedBlocks (τ : Qubit → Density I) : Density (Qubit × I) :=
  Density.mix (1/2) (by norm_num) (by norm_num)
    ((basisState (0 : Qubit)).tensor (τ 0))
    ((basisState (1 : Qubit)).tensor (τ 1))

theorem balancedBlocks_entry (τ : Qubit → Density I) (a b : Qubit) (i j : I) :
    (balancedBlocks τ).matrix (a,i) (b,j) =
      if a=b then (1/2 : ℂ) * (τ a).matrix i j else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [balancedBlocks,Density.mix,Density.tensor,basisState,
      Density.pure,Matrix.kronecker_apply,Matrix.vecMulVec]

theorem balancedBlocks_square_entry (τ : Qubit → Density I) (a b : Qubit) (i j : I) :
    ((balancedBlocks τ).matrix * (balancedBlocks τ).matrix) (a,i) (b,j) =
      if a=b then (1/4 : ℂ) * ((τ a).matrix * (τ a).matrix) i j else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit,
      balancedBlocks_entry,Finset.mul_sum,mul_assoc] <;> ring

theorem balancedBlocks_trace_square (τ : Qubit → Density I) :
    Matrix.trace ((balancedBlocks τ).matrix * (balancedBlocks τ).matrix) =
      (1/4 : ℂ) * (Matrix.trace ((τ 0).matrix * (τ 0).matrix) +
        Matrix.trace ((τ 1).matrix * (τ 1).matrix)) := by
  simp [Matrix.trace,Fintype.sum_prod_type,Qubit,Fin.sum_univ_succ,
    balancedBlocks_square_entry,Finset.mul_sum,mul_add]

theorem balancedBlocks_purity (τ : Qubit → Density I) :
    purity (balancedBlocks τ) = (purity (τ 0) + purity (τ 1))/4 := by
  unfold purity
  rw [balancedBlocks_trace_square]
  simp [Complex.mul_re,Complex.add_re]
  ring

theorem balancedBlocks_purity_le_half (τ : Qubit → Density I) :
    purity (balancedBlocks τ) ≤ 1/2 := by
  rw [balancedBlocks_purity]
  have h0 := purity_le_one (τ 0)
  have h1 := purity_le_one (τ 1)
  linarith

theorem balancedBlocks_entropy_pos (τ : Qubit → Density I) :
    0 < renyiTwoBits (balancedBlocks τ) := by
  rw [renyiTwoBits_eq_purity]
  change 0 < -Real.log (purity (balancedBlocks τ)) / Real.log 2
  apply div_pos
  · apply neg_pos.mpr
    exact Real.log_neg (purity_pos _) (by
      have h := balancedBlocks_purity_le_half τ
      linarith)
  · exact Real.log_pos (by norm_num)

#print axioms balancedBlocks_entry
#print axioms balancedBlocks_square_entry
#print axioms balancedBlocks_trace_square
#print axioms balancedBlocks_purity
#print axioms balancedBlocks_purity_le_half
#print axioms balancedBlocks_entropy_pos
end SixBirdsBH.Prediction.QuantumPrefixSplit
