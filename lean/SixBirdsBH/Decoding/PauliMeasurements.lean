import SixBirdsBH.Instruments.Projective
import SixBirdsBH.Decoding.Language

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]

def rotatePOVM (M : FinitePOVM I Ω) (U : CMatrix I I) (hU : IsEncoding U) : FinitePOVM I Ω where
  effect ω := U*M.effect ω*Uᴴ
  positive ω := (M.positive ω).mul_mul_conjTranspose_same U
  complete := by
    rw [← Matrix.sum_mul,← Matrix.mul_sum,M.complete,Matrix.mul_one]
    exact mul_eq_one_comm.mp hU

theorem rotatePOVM_projective (M : FinitePOVM I Ω) (h : ∀ ω,M.effect ω*M.effect ω=M.effect ω)
    (U : CMatrix I I) (hU : IsEncoding U) (ω : Ω) :
    (rotatePOVM M U hU).effect ω*(rotatePOVM M U hU).effect ω=(rotatePOVM M U hU).effect ω := by
  change (U*M.effect ω*Uᴴ)*(U*M.effect ω*Uᴴ)=U*M.effect ω*Uᴴ
  calc
    _=U*(M.effect ω*(Uᴴ*U)*M.effect ω)*Uᴴ := by noncomm_ring
    _=_ := by rw [hU,Matrix.mul_one,h ω]

theorem rotatePOVM_probability (M : FinitePOVM I Ω) (U : CMatrix I I) (hU : IsEncoding U)
    (ω : Ω) (ρ : Density I) :
    outcomeProbability (rotatePOVM M U hU) ω (ρ.encode U hU)=outcomeProbability M ω ρ := by
  unfold outcomeProbability
  change (Matrix.trace ((U*M.effect ω*Uᴴ)*(U*ρ.matrix*Uᴴ))).re=_
  have he : (U*M.effect ω*Uᴴ)*(U*ρ.matrix*Uᴴ)=U*(M.effect ω*ρ.matrix)*Uᴴ := by
    calc
      _=U*(M.effect ω*(Uᴴ*U)*ρ.matrix)*Uᴴ := by noncomm_ring
      _=_ := by rw [hU,Matrix.mul_one]
  rw [he,Matrix.trace_mul_cycle,hU,Matrix.one_mul]

def zPOVM : FinitePOVM Qubit Qubit where
  effect b := (basisState b).matrix
  positive b := (basisState b).positive
  complete := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.sum_apply,basisState,Density.pure,Matrix.vecMulVec,Fin.sum_univ_succ,Qubit]

theorem zPOVM_projective (b : Qubit) : zPOVM.effect b*zPOVM.effect b=zPOVM.effect b :=
  (basisState_hasPureKet b).idempotent

def hUnitary : CMatrix Qubit Qubit := OneGate.h.matrix
theorem hUnitary_isometry : IsEncoding hUnitary := OneGate.h.isometry

def xPOVM : FinitePOVM Qubit Qubit := rotatePOVM zPOVM hUnitary hUnitary_isometry
theorem xPOVM_projective (b : Qubit) : xPOVM.effect b*xPOVM.effect b=xPOVM.effect b :=
  rotatePOVM_projective zPOVM zPOVM_projective hUnitary hUnitary_isometry b

inductive MeasurementAxis where
  | z | x
  deriving DecidableEq, Fintype

def MeasurementAxis.povm : MeasurementAxis → FinitePOVM Qubit Qubit
  | .z => zPOVM
  | .x => xPOVM

theorem MeasurementAxis.projective (a : MeasurementAxis) (b : Qubit) :
    a.povm.effect b*a.povm.effect b=a.povm.effect b := by
  cases a
  · exact zPOVM_projective b
  · exact xPOVM_projective b

def MeasurementAxis.instrument (a : MeasurementAxis) : Instrument Qubit Qubit Qubit Unit :=
  luders a.povm a.projective

theorem zPOVM_basis_probability (d b : Qubit) :
    outcomeProbability zPOVM b (basisState d)=if b=d then 1 else 0 := by
  fin_cases d <;> fin_cases b <;>
    norm_num [outcomeProbability,zPOVM,Matrix.trace,Matrix.mul_apply,
      basisState,Density.pure,Matrix.vecMulVec,Fin.sum_univ_succ,Qubit]

def hadamardDiary (d : Qubit) : Density Qubit := (basisState d).encode hUnitary hUnitary_isometry

theorem xPOVM_hadamard_probability (d b : Qubit) :
    outcomeProbability xPOVM b (hadamardDiary d)=if b=d then 1 else 0 := by
  rw [xPOVM,hadamardDiary,rotatePOVM_probability,zPOVM_basis_probability]

theorem hadamard_diary_record (d : Qubit) :
    MeasurementAxis.x.instrument.recorded.apply (hadamardDiary d)=
      (basisState d).tensor (hadamardDiary d) :=
  luders_certain_recorded xPOVM xPOVM_projective d (hadamardDiary d) (xPOVM_hadamard_probability d)

end SixBirdsBH.Decoding
