import SixBirdsBH.Closure.Smoothness.RetimedMatrixSpine

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
open scoped Matrix Kronecker Topology ComplexOrder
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

namespace Spine.Map

def iso (A : CMatrix J I) (h : Aᴴ * A = 1) : Map I J where
  act X := A * X * Aᴴ
  sums x := by rw [Matrix.mul_sum,Matrix.sum_mul]
  keeps X := by rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,h,Matrix.one_mul]
  cp := by
    intro R _ _ X hX
    have he : lift R (fun Y => A * Y * Aᴴ) X = enlarge A X := by
      ext ⟨i,u⟩ ⟨j,v⟩
      rw [enlarge,rev_extend]
      simp [lift,block,extend,Matrix.kroneckerMap_apply,Matrix.one_apply,
        Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,ite_mul,mul_ite]
    rw [he]
    exact hX.mul_mul_conjTranspose_same _

def fresh (I : Type) [Fintype I] (η : Density J) : Map I (I × J) where
  act X := X ⊗ₖ η.matrix
  sums x := by
    ext i j
    simp [Matrix.kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]
  keeps X := by rw [Matrix.trace_kronecker,η.trace_one,mul_one]
  cp := by
    intro R _ _ X hX
    exact (hX.kronecker η.positive).submatrix (Equiv.prodAssoc R I J).symm

def localUnit (I : Type) [Fintype I] [DecidableEq I] (A : Square J) (h : Aᴴ * A = 1) :
    Map (I × J) (I × J) := iso (extend I A) (extend_iso I h)

theorem localUnit_reached (A : Square J) (h : Aᴴ * A = 1) (X : Square (I × J)) :
    (localUnit I A h).act X = afterUnit X A := rfl
end Spine.Map

#print axioms Spine.Map.iso
#print axioms Spine.Map.fresh
#print axioms Spine.Map.localUnit_reached
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
