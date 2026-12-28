import SixBirdsBH.Evaporation.GeometricFrontier.Contraction4

noncomputable section
open scoped BigOperators Matrix Kronecker
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsQGGR SixBirdsBH.Evaporation

abbrev FiveSpace := FourSpace × Qubit

/-- The reserved ORIGINAL fifth blank is explicit, before the deep vertex. -/
def appendFifth (M : CMatrix FourSpace PairSpace) : CMatrix FiveSpace PairSpace :=
  fun b d => if b.2=0 then M b.1 d else 0

def deepOperator5 (T : CMatrix PairSpace PairSpace) : CMatrix FiveSpace FiveSpace := fun b a =>
  if (b.1.1,b.1.2.1,b.1.2.2.1) = (a.1.1,a.1.2.1,a.1.2.2.1) then
    T (b.1.2.2.2,b.2) (a.1.2.2.2,a.2) else 0

/-- Independent contraction over gamma; the four-wire kernel retains alpha/beta. -/
def deepKernel5 (T : CMatrix PairSpace PairSpace) (M : CMatrix FourSpace PairSpace) :
    CMatrix FiveSpace PairSpace := fun b d =>
  ∑ gamma : Qubit, T (b.1.2.2.2,b.2) (gamma,0) * M (b.1.1,b.1.2.1,b.1.2.2.1,gamma) d

theorem lift_four_append5 (A : CMatrix FourSpace FourSpace) (M : CMatrix FourSpace PairSpace) :
    (A ⊗ₖ (1 : CMatrix Qubit Qubit)) * appendFifth M = appendFifth (A*M) := by
  classical
  ext b d
  by_cases hb : b.2=0 <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,
      appendFifth,hb,mul_ite,ite_mul,Finset.sum_mul,Finset.mul_sum]

theorem appendFifth_gram (M : CMatrix FourSpace PairSpace) :
    (appendFifth M)ᴴ * appendFifth M = Mᴴ*M := by
  classical
  ext d e
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,appendFifth]

theorem appendFifth_zero_isometry : IsEncoding (appendFifth zeroBlank4) := by
  change (appendFifth zeroBlank4)ᴴ * appendFifth zeroBlank4 = 1
  rw [appendFifth_gram]
  exact zeroBlank4_isometry

theorem deep_contract5 (T : CMatrix PairSpace PairSpace) (M : CMatrix FourSpace PairSpace) :
    deepOperator5 T * appendFifth M = deepKernel5 T M := by
  classical
  ext ⟨⟨b0,b1,b2,b3⟩,b4⟩ d
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2
  all_goals
    simp [Matrix.mul_apply,Fintype.sum_prod_type,deepOperator5,appendFifth,deepKernel5,
      Prod.mk.injEq,ite_and,mul_ite,ite_mul]

#print axioms lift_four_append5
#print axioms appendFifth_gram
#print axioms appendFifth_zero_isometry
#print axioms deep_contract5
end SixBirdsBH.Evaporation.GeometricFrontier
