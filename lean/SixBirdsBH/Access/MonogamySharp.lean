import SixBirdsBH.Access.MonogamyBound

noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Access
open SixBirdsQGGR

/-- A normalized density attaining the 3/2 bound, constructed with a rational
positive diagonal Gram matrix rather than a supplied extremality premise. -/
def sharpBellState : Density (Fin 8) where
  matrix := bellEigenbasis * Matrix.diagonal ![1/6,0,0,0,0,0,0,0] * bellEigenbasisᴴ
  positive := by
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [Complex.le_def]
  trace_one := by
    norm_num [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
      bellEigenbasis,Matrix.vecMul_diagonal,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,Matrix.vecHead,Matrix.vecTail,
      Fin.sum_univ_succ,map_ofNat]

theorem sharp_bell_state_entries : sharpBellState.matrix =
    !![2/3,0,0,1/3,0,0,1/3,0;
       0,0,0,0,0,0,0,0;
       0,0,0,0,0,0,0,0;
       1/3,0,0,1/6,0,0,1/6,0;
       0,0,0,0,0,0,0,0;
       0,0,0,0,0,0,0,0;
       1/3,0,0,1/6,0,0,1/6,0;
       0,0,0,0,0,0,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sharpBellState,bellEigenbasis,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.vecMul_diagonal,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,Matrix.vecHead,Matrix.vecTail,Fin.sum_univ_succ,map_ofNat]

theorem sharp_monogamy_attained : infallFidelity sharpBellState + exteriorFidelity sharpBellState=3/2 := by
  unfold infallFidelity exteriorFidelity
  rw [← Complex.add_re,← Matrix.trace_add,← Matrix.add_mul,← bellSum,
    bell_sum_entries,sharp_bell_state_entries]
  norm_num [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ]

theorem monogamy_bound_is_sharp :
    (∀ ρ : Density (Fin 8),infallFidelity ρ+exteriorFidelity ρ≤3/2) ∧
      ∃ ρ : Density (Fin 8),infallFidelity ρ+exteriorFidelity ρ=3/2 :=
  ⟨all_density_monogamy,sharpBellState,sharp_monogamy_attained⟩

end SixBirdsBH.Access
