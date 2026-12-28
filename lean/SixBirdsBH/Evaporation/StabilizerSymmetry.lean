import SixBirdsBH.Evaporation.StabilizerExpansion

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem qubitZ_zero_column (z : Bool) (i : Qubit) :
    qubitPauli false z i 0=if i=0 then (1 : ℂ) else 0 := by
  cases z <;> fin_cases i <;>
    norm_num [qubitPauli,zMatrix,Matrix.one_apply,Matrix.one_mul]

theorem zPauli_zero_column (z : W → Bool) (a : Basis W) :
    (zPauli z).matrix a (zeroWord W)=if a=zeroWord W then (1 : ℂ) else 0 := by
  simp only [zPauli_matrix,FiniteTensor.matrix_apply,zeroWord,qubitZ_zero_column]
  by_cases ha : a=zeroWord W
  · subst a
    simp [zeroWord]
  · rw [if_neg ha]
    obtain ⟨w,hw⟩ : ∃ w,a w≠0 := by
      by_contra! h
      exact ha (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hw])

theorem zPauli_zero_left (z : W → Bool) :
    (zPauli z).matrix*(basisState (zeroWord W)).matrix=(basisState (zeroWord W)).matrix := by
  ext a b
  simp [Matrix.mul_apply,basisState,Density.pure,Matrix.vecMulVec,ite_mul,mul_ite,zPauli_zero_column]

theorem zPauli_zero_conjugate (z : W → Bool) :
    (zPauli z).matrix*(basisState (zeroWord W)).matrix*(zPauli z).matrixᴴ=
      (basisState (zeroWord W)).matrix := by
  have hl := zPauli_zero_left z
  have hr := congrArg Matrix.conjTranspose hl
  simp only [Matrix.conjTranspose_mul,(basisState (zeroWord W)).positive.isHermitian.eq] at hr
  rw [hl,hr]

/-- Every actual signed transported Z element stabilizes the prepared density.
This is derived from the original zero density and actual unitary word. -/
theorem stabilizerFamily_density_symmetry (word : List (CliffordGate W)) (z : W → Bool) :
    (stabilizerFamily word z).matrix*(circuitZeroDensity word).matrix*(stabilizerFamily word z).matrixᴴ=
      (circuitZeroDensity word).matrix := by
  rw [← stabilizerFamily_conjugation]
  let U := cliffordCircuitMatrix word
  have hu : Uᴴ*U=1 := (cliffordCircuit_isClifford word).1
  change (U*(zPauli z).matrix*Uᴴ)*(U*(basisState (zeroWord W)).matrix*Uᴴ)*
    (U*(zPauli z).matrix*Uᴴ)ᴴ=U*(basisState (zeroWord W)).matrix*Uᴴ
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  calc
    _=U*((zPauli z).matrix*((Uᴴ*U)*(basisState (zeroWord W)).matrix*(Uᴴ*U))*(zPauli z).matrixᴴ)*Uᴴ := by
      noncomm_ring
    _=U*((zPauli z).matrix*(basisState (zeroWord W)).matrix*(zPauli z).matrixᴴ)*Uᴴ := by
      rw [hu]; simp only [Matrix.one_mul,Matrix.mul_one]
    _=_ := by rw [zPauli_zero_conjugate]

end SixBirdsBH.Evaporation
