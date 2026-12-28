import SixBirdsBH.Evaporation.FiniteBell
import SixBirdsBH.Evaporation.PureStates
import SixBirdsBH.Evaporation.CliffordCircuit

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Prediction.EntropyAmbiguity.Source
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def cross (a b : I) : CMatrix I I := fun i j => if i=a ∧ j=b then 1 else 0

theorem cross_mul (a b c d : I) : cross a b * cross c d = if b=c then cross a d else 0 := by
  ext i j
  by_cases hi : i=a <;> by_cases hj : j=d <;> by_cases hbc : b=c <;>
    simp [cross,Matrix.mul_apply,hi,hj,hbc,eq_comm]

theorem trace_cross (a b : I) : Matrix.trace (cross a b) = if a=b then 1 else 0 := by
  by_cases h : a=b
  · subst b; simp [cross,Matrix.trace]
  · simp [cross,Matrix.trace,h]

def catKet (a b : I) (i : I) : ℂ :=
  (if i=a then hadamardCoefficient else 0)+(if i=b then hadamardCoefficient else 0)

theorem coefficient_square : hadamardCoefficient * star hadamardCoefficient = (1/2 : ℂ) := by
  simpa only [mul_comm] using hadamardCoefficient_norm

theorem catKet_normalized (a b : I) (hab : a≠b) :
    ∑ i, catKet a b i * star (catKet a b i) = 1 := by
  simp [catKet,star_add,mul_add,add_mul,Finset.sum_add_distrib,hab,Ne.symm hab]
  change hadamardCoefficient * star hadamardCoefficient + hadamardCoefficient * star hadamardCoefficient = 1
  rw [coefficient_square]
  norm_num

def catDensity (a b : I) (hab : a≠b) : Density I :=
  Density.pure (catKet a b) (catKet_normalized a b hab)

theorem catDensity_matrix (a b : I) (hab : a≠b) :
    (catDensity a b hab).matrix = (1/2 : ℂ) • (cross a a+cross a b+cross b a+cross b b) := by
  ext i j
  simp only [catDensity,Density.pure,Matrix.vecMulVec_apply,Pi.star_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,cross,catKet]
  split_ifs <;> simp_all [star_add] <;> ring_nf
  all_goals
    change hadamardCoefficient * star hadamardCoefficient = (1/2 : ℂ)
    exact coefficient_square

theorem trace_cross_product (a c : I) (b d : J) :
    partialTraceRight (cross (a,b) (c,d)) = if b=d then cross a c else 0 := by
  ext i j
  change (∑ x : J, cross (a,b) (c,d) (i,x) (j,x)) = _
  rw [Finset.sum_eq_single b]
  · by_cases hi : i=a <;> by_cases hj : j=c <;> by_cases hbd : b=d <;>
      simp [cross,hi,hj,hbd]
  · intro x _ hxb
    simp [cross,hxb]
  · simp

#print axioms cross_mul
#print axioms trace_cross
#print axioms catKet_normalized
#print axioms catDensity_matrix
#print axioms trace_cross_product
end SixBirdsBH.Prediction.EntropyAmbiguity.Source
