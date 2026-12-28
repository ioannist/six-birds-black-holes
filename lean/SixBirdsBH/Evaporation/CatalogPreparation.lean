import SixBirdsBH.Evaporation.PauliSpectral

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

theorem density_ext {I : Type*} [Fintype I] {ρ σ : Density I}
    (h : ρ.matrix = σ.matrix) : ρ = σ := by
  cases ρ
  cases σ
  cases h
  rfl

def basisState {I : Type*} [Fintype I] [DecidableEq I] (b : I) : Density I :=
  Density.pure (fun i => if i=b then 1 else 0) (by simp)

def zeroWord (W : Type*) : Basis W := fun _ => 0
def flagWord {W : Type*} (flags : W → Bool) : Basis W := fun w => if flags w then 1 else 0

def flipPauli {W : Type*} (flags : W → Bool) : Pauli W :=
  ⟨0, flags, fun _ => false⟩

theorem qubitPauli_zero_column (x : Bool) (i : Qubit) :
    qubitPauli x false i 0 = if i=(if x then 1 else 0) then 1 else 0 := by
  cases x <;> fin_cases i <;>
    norm_num [qubitPauli, xMatrix, Matrix.one_apply, Matrix.mul_one]

theorem flipPauli_zero_column {W : Type*} [Fintype W] [DecidableEq W]
    (flags : W → Bool) (a : Basis W) :
    (flipPauli flags).matrix a (zeroWord W) = if a=flagWord flags then 1 else 0 := by
  simp only [Pauli.matrix, flipPauli, phase, Fin.val_zero, pow_zero, one_smul,
    FiniteTensor.matrix_apply, zeroWord, qubitPauli_zero_column]
  by_cases h : a=flagWord flags
  · subst a
    simp [flagWord]
  · rw [if_neg h]
    obtain ⟨w,hw⟩ : ∃ w, a w≠flagWord flags w := by
      by_contra! hn
      exact h (funext hn)
    apply Finset.prod_eq_zero (Finset.mem_univ w)
    simpa only [flagWord] using (if_neg hw :
      (if a w=flagWord flags w then (1 : ℂ) else 0)=0)

/-- The actual computational-basis catalog is prepared by an X-string on the
zero state, in arbitrary finite qubit count, including an empty wire set. -/
theorem flipPauli_prepares_basis {W : Type*} [Fintype W] [DecidableEq W]
    (flags : W → Bool) :
    (basisState (zeroWord W)).encode (flipPauli flags).matrix (flipPauli flags).isometry =
      basisState (flagWord flags) := by
  apply density_ext
  ext a b
  simp [basisState, Density.encode, Density.pure, Matrix.vecMulVec,
    Matrix.mul_apply, Matrix.conjTranspose_apply, mul_ite, ite_mul,
    flipPauli_zero_column]
  split_ifs <;> rfl

end SixBirdsBH.Evaporation
