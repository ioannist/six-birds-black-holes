import SixBirdsBH.Closure.Smoothness.RetimedReadInChart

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

def reindex (ρ : Density (C × (R × F) × J)) : Density ((R × C) × F × J) where
  matrix := showAt ρ
  positive := ρ.positive.submatrix _
  trace_one := by
    let e : ((R × C) × F × J) ≃ (C × (R × F) × J) := ⟨unpack,place,fun _ => rfl,fun _ => rfl⟩
    exact (Equiv.sum_comp e (fun x => ρ.matrix x x)).trans ρ.trace_one

def represented (A : CMatrix Z J) (h : Aᴴ * A = 1) (ρ : Density (R × J)) :
    Density (R × Z) where
  matrix := enlarge A ρ.matrix
  positive := ρ.positive.mul_mul_conjTranspose_same _
  trace_one := by
    rw [enlarge,Matrix.trace_mul_comm,← Matrix.mul_assoc,
      extend_iso _ h,Matrix.one_mul,ρ.trace_one]

/-- At the same stopping cut take the genuine reference and
record marginal, without conditioning on a successful record. -/
def marginal (ρ : Density (R × Z)) : Density R where
  matrix := ∑ z : Z, ρ.matrix.submatrix (fun r => (r,z)) (fun r => (r,z))
  positive := Matrix.posSemidef_sum _ fun z _ => ρ.positive.submatrix _
  trace_one := by
    refine Eq.trans ?_ ρ.trace_one
    rw [Matrix.trace_sum]
    simp only [Matrix.trace,Fintype.sum_prod_type,Matrix.diag_apply,Matrix.submatrix_apply]
    rw [Finset.sum_comm]

theorem same_marginal (A : CMatrix Z J) (h : Aᴴ * A = 1) (ρ : Density (R × J)) :
    (marginal (represented A h ρ)).matrix = (marginal ρ).matrix := by
  ext i j
  let X := ρ.matrix.submatrix (Prod.mk i) (Prod.mk j)
  have he (z w : Z) :
      enlarge A ρ.matrix (i,z) (j,w) = (A * X * Aᴴ) z w := by
    rw [enlarge,rev_extend]
    simp [extend,Matrix.kroneckerMap_apply,Matrix.one_apply,
      Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
      ite_mul,mul_ite,X]
  have hw : (A * X * Aᴴ).trace = X.trace := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,h,Matrix.one_mul]
  simp only [marginal,represented,Matrix.sum_apply,Matrix.submatrix_apply,he]
  exact hw

#print axioms reindex
#print axioms represented
#print axioms marginal
#print axioms same_marginal
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
