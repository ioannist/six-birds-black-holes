import SixBirdsBH.Evaporation.GeometricFrontier.Pair

noncomputable section
open scoped BigOperators Matrix Kronecker
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsQGGR SixBirdsBH.Evaporation

abbrev PairSpace := Qubit × Qubit
abbrev FourSpace := Qubit × Qubit × Qubit × Qubit

/-- The graph's two original blank legs, with no condition on the D/F column. -/
def zeroBlank4 : CMatrix FourSpace PairSpace := fun b d =>
  if b = (d.1,d.2,0,0) then 1 else 0

def rootOperator4 (U : CMatrix PairSpace PairSpace) : CMatrix FourSpace FourSpace := fun b a =>
  if (b.2.1,b.2.2.2) = (a.2.1,a.2.2.2) then U (b.1,b.2.2.1) (a.1,a.2.2.1) else 0

def leftOperator4 (U : CMatrix PairSpace PairSpace) : CMatrix FourSpace FourSpace := fun b a =>
  if (b.2.2.1,b.2.2.2) = (a.2.2.1,a.2.2.2) then U (b.1,b.2.1) (a.1,a.2.1) else 0

def rightOperator4 (U : CMatrix PairSpace PairSpace) : CMatrix FourSpace FourSpace := fun b a =>
  if (b.1,b.2.1) = (a.1,a.2.1) then U (b.2.2.1,b.2.2.2) (a.2.2.1,a.2.2.2) else 0

/-- Root and left vertices contracted, with beta current and blank3 retained. -/
def leftKernel4 (U L : CMatrix PairSpace PairSpace) : CMatrix FourSpace PairSpace := fun b d =>
  if b.2.2.2 = 0 then ∑ alpha : Qubit, L (b.1,b.2.1) (alpha,d.2) * U (alpha,b.2.2.1) (d.1,0) else 0

/-- Full graph contraction, defined without a compiled circuit or density. -/
def boundaryKernel4 (U L R : CMatrix PairSpace PairSpace) : CMatrix FourSpace PairSpace := fun b d =>
  ∑ alpha : Qubit, ∑ beta : Qubit,
    L (b.1,b.2.1) (alpha,d.2) * R (b.2.2.1,b.2.2.2) (beta,0) * U (alpha,beta) (d.1,0)

theorem zeroBlank4_isometry : IsEncoding zeroBlank4 := by
  classical
  ext d e
  rcases d with ⟨d0,d1⟩
  rcases e with ⟨e0,e1⟩
  fin_cases d0 <;> fin_cases d1 <;> fin_cases e0 <;> fin_cases e1 <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,zeroBlank4,Matrix.one_apply]

theorem zeroBlank4_mul (A : CMatrix FourSpace FourSpace) (b : FourSpace) (d : PairSpace) :
    (A * zeroBlank4) b d = A b (d.1,d.2,0,0) := by
  classical
  simp [Matrix.mul_apply,zeroBlank4]

theorem root_left_contract4 (U L : CMatrix PairSpace PairSpace) :
    leftOperator4 L * rootOperator4 U * zeroBlank4 = leftKernel4 U L := by
  classical
  ext b d
  rcases b with ⟨b0,b1,b2,b3⟩
  fin_cases b2 <;> fin_cases b3
  all_goals rw [Matrix.mul_assoc]
  all_goals simp only [Matrix.mul_apply,Fintype.sum_prod_type]
  all_goals simp [rootOperator4,leftOperator4,zeroBlank4,leftKernel4,Prod.mk.injEq,ite_and,
    mul_ite,ite_mul,Finset.mul_sum,Finset.sum_mul]

theorem right_contract4 (U L R : CMatrix PairSpace PairSpace) :
    rightOperator4 R * leftKernel4 U L = boundaryKernel4 U L R := by
  classical
  ext b d
  simp only [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [rightOperator4,leftKernel4,boundaryKernel4,Prod.mk.injEq,ite_and,
    mul_ite,ite_mul,Finset.mul_sum,Finset.sum_mul]
  ring

theorem full_contract4 (U L R : CMatrix PairSpace PairSpace) :
    rightOperator4 R * leftOperator4 L * rootOperator4 U * zeroBlank4 = boundaryKernel4 U L R := by
  rw [Matrix.mul_assoc (rightOperator4 R),Matrix.mul_assoc (rightOperator4 R),root_left_contract4,
    right_contract4]

#print axioms zeroBlank4_isometry
#print axioms zeroBlank4_mul
#print axioms root_left_contract4
#print axioms right_contract4
#print axioms full_contract4
end SixBirdsBH.Evaporation.GeometricFrontier
