import SixBirdsBH.Recovery.BellMixtures

noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery

abbrev ThreeQubits := Qubit × (Qubit × Qubit)

def tripleIndex : ThreeQubits ≃ Fin 8 :=
  (Equiv.prodCongr (Equiv.refl Qubit) (finProdFinEquiv : Qubit × Qubit ≃ Fin 4)).trans
    (finProdFinEquiv : Qubit × Fin 4 ≃ Fin 8)

/-- The actual adjacent Bell projectors, in the A/B/C computational basis. -/
def infallProjector : CMatrix (Fin 8) (Fin 8) :=
  relocate ((Equiv.prodAssoc Qubit Qubit Qubit).trans tripleIndex)
    ((bellDensity Qubit).matrix ⊗ₖ (1 : CMatrix Qubit Qubit))

def exteriorProjector : CMatrix (Fin 8) (Fin 8) :=
  relocate tripleIndex ((1 : CMatrix Qubit Qubit) ⊗ₖ (bellDensity Qubit).matrix)

def bellSum := infallProjector + exteriorProjector

theorem bell_sum_entries : bellSum =
    !![1,0,0,1/2,0,0,1/2,0;
       0,1/2,0,0,0,0,0,1/2;
       0,0,0,0,0,0,0,0;
       1/2,0,0,1/2,0,0,0,0;
       0,0,0,0,1/2,0,0,1/2;
       0,0,0,0,0,0,0,0;
       1/2,0,0,0,0,0,1/2,0;
       0,1/2,0,0,1/2,0,0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bellSum,infallProjector,exteriorProjector,tripleIndex,relocate,
      finProdFinEquiv,Fin.divNat,Fin.modNat,Matrix.kronecker_apply,Matrix.one_apply,bell_density_entry,Qubit]

/-- Rational eigenbasis: the columns are v0,v1,w0,w1,z0,z1,e010,e101. -/
def bellEigenbasis : CMatrix (Fin 8) (Fin 8) :=
  !![2,0,0,0,-1,0,0,0;
     0,1,0,1,0,1,0,0;
     0,0,0,0,0,0,1,0;
     1,0,1,0,1,0,0,0;
     0,1,0,-1,0,1,0,0;
     0,0,0,0,0,0,0,1;
     1,0,-1,0,1,0,0,0;
     0,2,0,0,0,-1,0,0]

def bellEigenvalues : Fin 8 → ℂ := ![3/2,3/2,1/2,1/2,0,0,0,0]
def bellEigenInverse : CMatrix (Fin 8) (Fin 8) :=
  fun i j => ![1/6,1/6,1/2,1/2,1/3,1/3,1,1] i * star (bellEigenbasis j i)

theorem bell_eigen_left_inverse : bellEigenInverse * bellEigenbasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bellEigenInverse,bellEigenbasis,Matrix.vecMul_diagonal,Matrix.mul_diagonal,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.diagonal_apply,Matrix.vecHead,Matrix.vecTail,map_ofNat,Fin.sum_univ_succ,Matrix.one_apply]

theorem bell_sum_diagonalization :
    bellSum = bellEigenbasis * Matrix.diagonal bellEigenvalues * bellEigenInverse := by
  rw [bell_sum_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bellEigenInverse,bellEigenbasis,bellEigenvalues,Matrix.vecMul_diagonal,Matrix.mul_diagonal,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.diagonal_apply,Matrix.vecHead,Matrix.vecTail,map_ofNat,Fin.sum_univ_succ]

theorem bell_sum_charpoly : bellSum.charpoly =
    (Polynomial.X - Polynomial.C (3/2 : ℂ))^2 *
      (Polynomial.X - Polynomial.C (1/2 : ℂ))^2 * Polynomial.X^4 := by
  rw [bell_sum_diagonalization,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,
    bell_eigen_left_inverse,Matrix.one_mul,Matrix.charpoly_diagonal]
  simp [bellEigenvalues,Fin.prod_univ_succ]
  ring

/-- An exact Gram decomposition of the gap operator. -/
theorem bell_gap_gram : (3/2 : ℂ) • (1 : CMatrix (Fin 8) (Fin 8)) - bellSum =
    bellEigenbasis * Matrix.diagonal ![0,0,1/2,1/2,1/2,1/2,3/2,3/2] * bellEigenbasisᴴ := by
  rw [bell_sum_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bellEigenbasis,Matrix.vecMul_diagonal,Matrix.mul_diagonal,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply,Matrix.vecHead,Matrix.vecTail,map_ofNat,
      Fin.sum_univ_succ,Matrix.one_apply]

theorem bell_gap_positive : ((3/2 : ℂ) • (1 : CMatrix (Fin 8) (Fin 8)) - bellSum).PosSemidef := by
  rw [bell_gap_gram]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro i
  fin_cases i <;> norm_num [Complex.le_def]

end SixBirdsBH.Access
