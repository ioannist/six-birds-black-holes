import SixBirdsBH.Decoding.PlacedGates
import SixBirdsBH.Decoding.TerminalCosts

/-! P58 scratch staging, NOT YET KERNEL CHECKED.
Actual local primitives for a controlled signed Pauli. This file contains no
supplied controlled-operator identity: the two-wire identity is derived by
finite matrix calculation from the existing native Clifford primitives.
-/
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.ControlledPauli
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Explicit control-first block diagonal, including coherences between the
control branches. No assumption that the control starts at zero. -/
def controlledMatrix (P : CMatrix I I) : CMatrix (Qubit × I) (Qubit × I) :=
  fun a b => if a.1=b.1 then if a.1=0 then (1 : CMatrix I I) a.2 b.2 else P a.2 b.2 else 0

theorem controlledMatrix_one : controlledMatrix (1 : CMatrix I I)=1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases b <;> simp [controlledMatrix,Matrix.one_apply,Prod.mk.injEq]

theorem controlledMatrix_mul (P Q : CMatrix I I) :
    controlledMatrix (P*Q)=controlledMatrix P*controlledMatrix Q := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases b <;>
    simp [controlledMatrix,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Matrix.one_apply]

theorem controlledMatrix_adjoint (P : CMatrix I I) :
    controlledMatrix Pᴴ=(controlledMatrix P)ᴴ := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases b <;> simp [controlledMatrix,Matrix.conjTranspose_apply,Matrix.one_apply,eq_comm]

theorem controlledMatrix_isometry (P : CMatrix I I) (hP : IsEncoding P) :
    IsEncoding (controlledMatrix P) := by
  change (controlledMatrix P)ᴴ*controlledMatrix P=1
  rw [←controlledMatrix_adjoint,←controlledMatrix_mul,hP,controlledMatrix_one]

theorem hadamardCoefficient_real : star hadamardCoefficient=hadamardCoefficient := by
  simp [hadamardCoefficient,Complex.star_def]

theorem hadamardCoefficient_square : hadamardCoefficient^2=(1/2 : ℂ) := by
  simpa [pow_two,hadamardCoefficient_real] using hadamardCoefficient_norm

/-- The target-single analogue of the owned control-single entry theorem. -/
theorem twoWire_single_target (g : SingleClifford) :
    relocate twoBasisEquiv (CliffordGate.single g true).matrix=
      (1 : CMatrix Qubit Qubit) ⊗ₖ g.matrix hadamardCoefficient := by
  ext a b
  rw [relocate]
  simp only [Matrix.submatrix_apply,singleGate_matrix_apply,twoBasisEquiv,
    Equiv.coe_fn_symm_mk,↓reduceIte,Matrix.kronecker_apply,Matrix.one_apply]
  rw [mul_comm]
  congr 1
  congr 1
  apply propext
  constructor
  · intro h
    exact congrFun h ⟨false,by decide⟩
  · intro h
    funext w
    rcases w with ⟨w,hw⟩
    cases w
    · exact h
    · exact (hw rfl).elim

/-- Chronology is CZ then CX. Its true-control branch is X^x Z^z. -/
def smallControlWord (x z : Bool) : List (CliffordGate Bool) :=
  (if z then [.single .h true,.cx false true (by decide),.single .h true] else []) ++
  (if x then [.cx false true (by decide)] else [])

theorem smallControlWord_length (x z : Bool) :
    (smallControlWord x z).length=(if z then 3 else 0)+(if x then 1 else 0) := by
  cases x <;> cases z <;> rfl

theorem smallControlWord_bound (x z : Bool) : (smallControlWord x z).length≤4 := by
  cases x <;> cases z <;> decide

/-- Universal local matrix semantics is a finite calculation on the ACTUAL
H/CX/H and CX primitives, retaining the signed XZ order. -/
theorem smallControlWord_matrix (x z : Bool) :
    relocate twoBasisEquiv (cliffordCircuitMatrix (smallControlWord x z))=
      controlledMatrix (qubitPauli x z) := by
  cases x <;> cases z
  all_goals simp only [smallControlWord,Bool.false_eq_true,
    ↓reduceIte,List.nil_append,List.append_nil,List.cons_append,List.nil_append,
    cliffordCircuitMatrix,Matrix.one_mul,relocate_mul,relocate_one,
    twoWire_single_target,twoWire_cx]
  all_goals ext ⟨a,u⟩ ⟨b,v⟩
  all_goals fin_cases a <;> fin_cases u <;> fin_cases b <;> fin_cases v
  all_goals norm_num [controlledMatrix,qubitPauli,SingleClifford.matrix,xMatrix,zMatrix,
    cxMatrix,Matrix.mul_apply,Matrix.kronecker_apply,Matrix.one_apply,
    Fintype.sum_prod_type,Fin.sum_univ_succ]
  all_goals ring_nf
  all_goals norm_num [hadamardCoefficient_square]

#print axioms controlledMatrix_mul
#print axioms controlledMatrix_isometry
#print axioms smallControlWord_matrix
end SixBirdsBH.Decoding.ControlledPauli
