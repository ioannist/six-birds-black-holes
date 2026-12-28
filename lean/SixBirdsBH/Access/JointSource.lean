import SixBirdsBH.Access.JointTransport

noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding

theorem joint_local_z_expansion (d : Bool) (a b : Qubit) :
    (basisState (diaryBit d)).matrix a b=(1/2 : ℂ)*
      ((1 : CMatrix Qubit Qubit) a b + (if d then (-1 : ℂ) else 1)*zMatrix a b) := by
  cases d <;> fin_cases a <;> fin_cases b <;>
    norm_num [diaryBit,basisState,Density.pure,Matrix.vecMulVec,zMatrix,Matrix.one_apply]

theorem joint_input_expansion (d : Bool) :
    (jointInput d).matrix=(1/8 : ℂ) • ∑ m : Fin 8,jointWeight d m • (jointInputPauli m).matrix := by
  apply relocate_injective jointBasis
  have hb : (jointInput d).reindex jointBasis=
      (basisState (diaryBit d)).tensor ((basisState (0 : Qubit)).tensor (basisState (0 : Qubit))) := by
    rw [jointInput,basisState_reindex,basisState_tensor,basisState_tensor]
    rfl
  change ((jointInput d).reindex jointBasis).matrix=_
  rw [hb]
  ext ⟨a,b,c⟩ ⟨e,f,g⟩
  change (basisState (diaryBit d)).matrix a e*((basisState (0 : Qubit)).matrix b f*
    (basisState (0 : Qubit)).matrix c g)=_
  rw [joint_local_z_expansion d,show (basisState (0 : Qubit)).matrix b f=
      (1/2 : ℂ)*((1 : CMatrix Qubit Qubit) b f+zMatrix b f) by
        simpa [diaryBit] using joint_local_z_expansion false b f,
    show (basisState (0 : Qubit)).matrix c g=
      (1/2 : ℂ)*((1 : CMatrix Qubit Qubit) c g+zMatrix c g) by
        simpa [diaryBit] using joint_local_z_expansion false c g]
  cases d <;>
    norm_num [relocate,jointBasis,jointWeight,jointInputPauli,jointMask,
      Pauli.matrix,phase,FiniteTensor.matrix_apply,qubitPauli,zMatrix,Matrix.one_mul,
      Matrix.mul_one,Matrix.smul_apply,Matrix.sum_apply,
      Fin.sum_univ_succ,Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ]
  all_goals simp only [Matrix.one_apply,Matrix.cons_val_zero,Matrix.cons_val_succ]
  all_goals ring

/-- Full complex density return derived by conjugating every input term. -/
theorem joint_density_expansion (d : Bool) :
    (jointDensity d).matrix=relocate jointBasis
      ((1/8 : ℂ) • ∑ m : Fin 8,jointWeight d m • (jointOutputPauli m).matrix) := by
  change relocate jointBasis (cliffordCircuitMatrix jointWord * (jointInput d).matrix *
    (cliffordCircuitMatrix jointWord)ᴴ)=_
  rw [joint_input_expansion]
  congr 1
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,
    pauliAfter_matrix,joint_signed_transport]

end SixBirdsBH.Access
