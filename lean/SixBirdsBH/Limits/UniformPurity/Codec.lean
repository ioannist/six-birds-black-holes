import SixBirdsBH.Limits.UniformPurity.Parseval
import SixBirdsBH.Limits.UniformPurity.Transitive

/-! UNCHECKED DRAFT. Exact Access I/X/Y/Z coordinates to actual signed Pauli
matrices. The Y phase is counted explicitly; the codec is not a validity or
moment premise. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.UniformPurity
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Access
open SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.FrameSynthesis
variable {W : Type*} [Fintype W] [DecidableEq W]

def tensorXBit (a : Fin 4) : Bool := ![false,true,true,false] a
def tensorZBit (a : Fin 4) : Bool := ![false,false,true,true] a

theorem local_tensor_pauli (a : Fin 4) :
    localPauli a=(if a=2 then Complex.I else 1) •
      qubitPauli (tensorXBit a) (tensorZBit a) := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [localPauli,yMatrix,tensorXBit,tensorZBit,qubitPauli,xMatrix,zMatrix,
      Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_succ,Fin.ext_iff]

def tensorYCount (s : W→Fin 4) : ℕ := (Finset.univ.filter (fun w=>s w=2)).card

def tensorPauli (s : W→Fin 4) : Pauli W :=
  ⟨⟨tensorYCount s % 4, Nat.mod_lt _ (by omega)⟩,
    fun w=>tensorXBit (s w),fun w=>tensorZBit (s w)⟩

theorem tensorPauli_matrix (s : W→Fin 4) : (tensorPauli s).matrix=pauliTensor s := by
  have hphase : (∏w : W,if s w=2 then (Complex.I : ℂ) else 1)=
      phase (tensorPauli s).phaseIndex := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const,one_pow,mul_one]
    unfold phase tensorPauli tensorYCount
    rw [← Complex.I_pow_eq_pow_mod]
  unfold pauliTensor
  simp_rw [local_tensor_pauli]
  rw [tensor_matrix_smul,hphase]
  rfl

theorem tensorPauli_hermitian (s : W→Fin 4) : (tensorPauli s).matrixᴴ=(tensorPauli s).matrix := by
  rw [tensorPauli_matrix]
  exact pauli_tensor_hermitian s

theorem local_tensor_bits_zero (a : Fin 4) :
    tensorXBit a=false ∧ tensorZBit a=false ↔ a=0 := by
  fin_cases a <;> norm_num [tensorXBit,tensorZBit]

/-- This excludes ALL central phases (including -I), using the actual tensor
coordinate and binary row rather than a noncentral label supplied as a field. -/
theorem tensorPauli_noncentral (s : W→Fin 4) (hs:s≠fun _=>0) : (tensorPauli s).binary≠0 := by
  intro hb
  apply hs
  funext w
  apply (local_tensor_bits_zero (s w)).mp
  constructor
  · apply bitValue_injective
    have h := congrArg (fun p : BinaryLabel W=>p.1 w) hb
    simpa [Pauli.binary,tensorPauli,bitValue] using h
  · apply bitValue_injective
    have h := congrArg (fun p : BinaryLabel W=>p.2 w) hb
    simpa [Pauli.binary,tensorPauli,bitValue] using h

theorem pauli_tensor_zero : pauliTensor (fun _ : W=>0)=1 := by
  simpa [pauliTensor,localPauli] using (FiniteTensor.matrix_one (ι:=fun _ : W=>Qubit))

theorem tensor_label_card : Fintype.card (W→Fin 4)=Fintype.card (Basis W)^2 := by
  simp only [Basis,Fintype.card_fun,Fintype.card_fin,Qubit]
  change ((2 : ℕ)^2)^Fintype.card W=(2^Fintype.card W)^2
  rw [← pow_mul,← pow_mul,Nat.mul_comm]

#print axioms local_tensor_pauli
#print axioms tensorPauli_matrix
#print axioms tensorPauli_hermitian
#print axioms tensorPauli_noncentral
#print axioms pauli_tensor_zero
#print axioms tensor_label_card
end SixBirdsBH.Limits.UniformPurity
