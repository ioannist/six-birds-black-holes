import SixBirdsBH.Closure.Smoothness.GuardedRetimedBill
import SixBirdsBH.Closure.Smoothness.RetimedImageSwap
import SixBirdsBH.Closure.Smoothness.RetimedInteriorWitness

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
open scoped Matrix Kronecker Topology
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open ProtectedReader ProtectedReader.Narrow Retimed
open Source Source.Live
open Filter Set
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 2100000
variable {F R J C I Z : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype Z] [DecidableEq Z]

/-- Only coordinates change. An occupied vector in J embeds
in the larger chart with the two number indices fixed. -/
def inclusion (a : I) (J : Type) [DecidableEq J] : CMatrix ((I × I) × J) J :=
  basisEncoding (fun y => ((a,a),y))

theorem inclusion_iso (a : I) (J : Type) [Fintype J] [DecidableEq J] :
    (inclusion a J)ᴴ * inclusion a J = 1 :=
  basisEncoding_isometry _ (fun _ _ h => congrArg Prod.snd h)

def extend (R : Type) [DecidableEq R] (A : CMatrix Z J) :=
  (1 : CMatrix R R) ⊗ₖ A

theorem rev_extend (R : Type) [DecidableEq R] (A : CMatrix Z J) :
    (extend R A)ᴴ = extend R Aᴴ := by
  ext i j
  by_cases h : i.1 = j.1 <;>
    simp [extend,Matrix.kroneckerMap_apply,Matrix.conjTranspose_apply,
      Matrix.one_apply,h,eq_comm]

theorem extend_iso (R : Type) [Fintype R] [DecidableEq R]
    {A : CMatrix Z J} (h : Aᴴ * A = 1) : (extend R A)ᴴ * extend R A = 1 := by
  rw [rev_extend,extend,extend,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    h,Matrix.one_kronecker_one]

def enlarge (A : CMatrix Z J) (X : CMatrix (R × J) (R × J)) :=
  extend R A * X * (extend R A)ᴴ

theorem enlarge_price (A : CMatrix Z J) (h : Aᴴ * A = 1)
    (X Y : CMatrix (R × J) (R × J)) :
    traceNorm (enlarge A X - enlarge A Y) ≤ traceNorm (X-Y) := by
  rw [enlarge,enlarge,← Matrix.sub_mul,← Matrix.mul_sub]
  exact isometry_price _ (extend_iso R h) _

theorem pull_column (A : CMatrix Z J) (op : CMatrix R R) :
    (op ⊗ₖ (1 : CMatrix Z Z)) * extend R A =
      extend R A * (op ⊗ₖ (1 : CMatrix J J)) := by
  rw [extend,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one,Matrix.one_mul,Matrix.mul_one]

theorem pass_column (A : CMatrix Z J) (X : CMatrix (R × J) (R × J)) (op : CMatrix R R) :
    let T := op ⊗ₖ (1 : CMatrix Z Z)
    let U := op ⊗ₖ (1 : CMatrix J J)
    T * enlarge A X * Tᴴ = enlarge A (U * X * Uᴴ) := by
  intro T U
  have he : T * extend R A = extend R A * U := pull_column _ _
  have hh := congrArg Matrix.conjTranspose he
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul] at hh
  rw [enlarge,enlarge,← Matrix.mul_assoc,← Matrix.mul_assoc,he]
  simp only [Matrix.mul_assoc,hh]

#print axioms inclusion
#print axioms inclusion_iso
#print axioms extend
#print axioms rev_extend
#print axioms extend_iso
#print axioms enlarge
#print axioms enlarge_price
#print axioms pull_column
#print axioms pass_column
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
