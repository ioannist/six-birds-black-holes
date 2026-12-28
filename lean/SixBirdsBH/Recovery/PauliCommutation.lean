import SixBirdsBH.Evaporation.PauliArithmetic

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Every actual signed tensor Pauli commutes or anticommutes. The signs
come from the proved full multiplication law, not a supplied syndrome. -/
theorem pauli_commute_or_anticommute (p q : Pauli W) :
    p.matrix*q.matrix=q.matrix*p.matrix ∨ p.matrix*q.matrix=-(q.matrix*p.matrix) := by
  let a := (Finset.univ.filter (fun w => p.z w && q.x w)).card
  let b := (Finset.univ.filter (fun w => q.z w && p.x w)).card
  let T := FiniteTensor.matrix (fun w => qubitPauli (p.x w ^^ q.x w) (p.z w ^^ q.z w))
  have hp : p.matrix*q.matrix=(phase p.phaseIndex*phase q.phaseIndex*(-1 : ℂ)^a) • T := by
    rw [← Pauli.multiply_matrix]
    change phase (p.multiply q).phaseIndex • T= _
    rw [Pauli.multiply_phase]
  have hq : q.matrix*p.matrix=(phase p.phaseIndex*phase q.phaseIndex*(-1 : ℂ)^b) • T := by
    rw [← Pauli.multiply_matrix]
    change phase (q.multiply p).phaseIndex •
      FiniteTensor.matrix (fun w => qubitPauli (q.x w ^^ p.x w) (q.z w ^^ p.z w))= _
    rw [Pauli.multiply_phase]
    simp only [T,b,Bool.xor_comm,mul_comm]
  rcases neg_one_pow_eq_or ℂ a with ha | ha <;>
    rcases neg_one_pow_eq_or ℂ b with hb | hb
  · left; rw [hp,hq,ha,hb]
  · right; rw [hp,hq,ha,hb]; simp
  · right; rw [hp,hq,ha,hb]; simp
  · left; rw [hp,hq,ha,hb]

theorem pauli_conjugate_sign (p q : Pauli W) :
    p.matrix*q.matrix*p.matrixᴴ=q.matrix ∨ p.matrix*q.matrix*p.matrixᴴ=-q.matrix := by
  have hu : p.matrix*p.matrixᴴ=1 := mul_eq_one_comm.mp p.isometry
  rcases pauli_commute_or_anticommute p q with h | h
  · left
    rw [h,Matrix.mul_assoc,hu,Matrix.mul_one]
  · right
    rw [h,neg_mul,Matrix.mul_assoc,hu,Matrix.mul_one]

theorem pauli_double_conjugation (p : Pauli W) (A : CMatrix (Basis W) (Basis W)) :
    p.matrix*(p.matrix*A*p.matrixᴴ)*p.matrixᴴ=A := by
  have ht : (p.multiply p).TrivialBits := by
    constructor <;> intro w <;> simp [Pauli.multiply]
  have hp : p.matrix*p.matrix=phase (p.multiply p).phaseIndex • (1 : CMatrix (Basis W) _) := by
    rw [← Pauli.multiply_matrix,Pauli.matrix_of_trivial _ ht]
  calc
    _ = (p.matrix*p.matrix)*A*(p.matrix*p.matrix)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      noncomm_ring
    _ = A := by
      rw [hp,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
        Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul]
      rw [phase_unit,one_smul]

theorem conjugate_injective {I : Type*} [Fintype I] [DecidableEq I]
    (U : CMatrix I I) (hU : IsEncoding U) :
    Function.Injective (fun A : CMatrix I I => U*A*Uᴴ) := by
  intro A C h
  have he := congrArg (fun M => Uᴴ*M*U) h
  have hu : Uᴴ*U=1 := hU
  simpa only [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul,Matrix.mul_one] using he

end SixBirdsBH.Recovery
