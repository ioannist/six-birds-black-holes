import SixBirdsQGGR.Certificates.ExactMatrix
import SixBirdsBH.Certificates.NativeVacuum.Numeric

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Certificates.ExactNativeMatrix
open SixBirdsQGGR SixBirdsQGGR.Certificate SixBirdsBH.Evaporation
open SixBirdsBH.Decoding.LiteralChart
set_option maxHeartbeats 2400000

/-- Exact local X^x Z^z coefficient: the Z sign is on the INPUT column. -/
def localPauliCoefficient (x z : Bool) (i j : Qubit) : ExactScalar :=
  if i=(if x then 1-j else j) then
    if z ∧ j=1 then ExactScalar.neg ExactScalar.one else ExactScalar.one
  else ExactScalar.zero

theorem local_pauli_coefficient_value (x z : Bool) (i j : Qubit) :
    (localPauliCoefficient x z i j).value=qubitPauli x z i j := by
  cases x <;> cases z <;> fin_cases i <;> fin_cases j <;>
    norm_num [localPauliCoefficient,ExactScalar.value,ExactScalar.one,ExactScalar.zero,ExactScalar.neg,
      qubitPauli,xMatrix,zMatrix,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ]

def phaseCoefficient (r : Fin 4) : ExactScalar :=
  ![ExactScalar.one,⟨0,0,1,0⟩,ExactScalar.neg ExactScalar.one,⟨0,0,-1,0⟩] r

theorem phase_coefficient_value (r : Fin 4) : (phaseCoefficient r).value=phase r := by
  fin_cases r <;> norm_num [phaseCoefficient,ExactScalar.value,ExactScalar.one,ExactScalar.neg,phase,pow_succ]

def scalarProduct : List ExactScalar → ExactScalar
  | [] => ExactScalar.one
  | x::xs => ExactScalar.mul x (scalarProduct xs)

theorem scalarProduct_value (xs : List ExactScalar) :
    (scalarProduct xs).value=(xs.map ExactScalar.value).prod := by
  induction xs with
  | nil => simp [scalarProduct]
  | cons x xs ih => simp [scalarProduct,ExactScalar.value_mul,ih]

/-- Constructed coefficient product of actual signed Pauli labels. It has no
assumed matrix/source/isometry field. Physical coordinates stay low-first. -/
def exactPauliCoefficient {a : ℕ} (p : Pauli (Fin a)) (u v : Basis (Fin a)) : ExactScalar :=
  ExactScalar.mul (phaseCoefficient p.phaseIndex)
    (scalarProduct (List.ofFn (fun q : Fin a => localPauliCoefficient (p.x q) (p.z q) (u q) (v q))))

theorem exact_pauli_coefficient_value {a : ℕ} (p : Pauli (Fin a)) (u v : Basis (Fin a)) :
    (exactPauliCoefficient p u v).value=p.matrix u v := by
  rw [exactPauliCoefficient,ExactScalar.value_mul,phase_coefficient_value,scalarProduct_value,
    List.map_ofFn,List.prod_ofFn]
  change phase p.phaseIndex * (∏ q : Fin a,
    (localPauliCoefficient (p.x q) (p.z q) (u q) (v q)).value)=_
  simp only [local_pauli_coefficient_value]
  rfl

/-- The complete exact numeric matrix, not merely its nonzero labels. -/
def exactPauliMatrix {a : ℕ} (p : Pauli (Fin a)) : ExactMatrix (2^a) (2^a) :=
  fun i j => exactPauliCoefficient p (lowBasis a i) (lowBasis a j)

theorem exact_pauli_matrix_value {a : ℕ} (p : Pauli (Fin a)) :
    (exactPauliMatrix p).value=p.matrix.submatrix (lowBasis a) (lowBasis a) := by
  ext i j
  exact exact_pauli_coefficient_value p _ _

#print axioms local_pauli_coefficient_value
#print axioms phase_coefficient_value
#print axioms scalarProduct_value
#print axioms exact_pauli_coefficient_value
#print axioms exact_pauli_matrix_value
end SixBirdsBH.Certificates.ExactNativeMatrix
