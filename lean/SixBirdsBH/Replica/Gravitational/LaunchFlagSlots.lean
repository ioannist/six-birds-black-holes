import SixBirdsBH.Replica.Gravitational.LaunchReceiving

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Launch
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Replica.Gravitational.LogicalEmission NativePurityCone
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open Filter Set
open scoped Matrix Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {N : ℕ} {ε : ℝ}

variable {R I : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

def slice (X : CMatrix (R × I) (R × I)) (r s : R) : CMatrix I I :=
  fun i j => X (r,i) (s,j)

/-- Replacement prepared by the receiver when it sees any
wrong number of photons. No access to the lost input or body. -/
def dummy (u : I) : KrausFamily I I I where
  op k a i := if a = u ∧ i = k then 1 else 0
  complete := by
    ext a b
    simp [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.one_apply, apply_ite,ite_and,eq_comm]

theorem replace_ref (u : I) (X : CMatrix (R × I) (R × I)) (r s : R) (a b : I) :
    krausMap ((dummy u).withReference R).op X (r,a) (s,b) =
      if a=u ∧ b=u then (slice X r s).trace else 0 := by
  by_cases ha : a = u <;> by_cases hb : b = u <;>
    simp [KrausFamily.withReference,dummy,krausMap,Matrix.sum_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Matrix.one_apply,ite_mul,apply_ite,Matrix.trace,slice,ha,hb]

open SixBirdsBH.Closure.NativeEvolution
variable {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} {order : W ≃ Fin (n+1)}
    {B : Marks (n+1) → Type*} [∀ j, NormedAddCommGroup (B j)]
    [∀ j, InnerProductSpace ℂ (B j)]
variable {ε' : ℝ} {d : Design (n+1) ε'} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {r : Run d E} {s : Sectors r B}
namespace Spectrum
variable (p : Spectrum s)

def stage (S : NativeSchedule order) (t : ℝ) (j : Marks (n+1))
    (X : CMatrix (Basis W) (Basis W)) :=
  let Z := arrange (cutBasisEquiv (physicalCut order j.val)) (p.clockMatrix S t j)
  partialTraceRight (Z * X * Zᴴ)

theorem stage_trace (S : NativeSchedule order) (t : ℝ) (j : Marks (n+1))
    (X : CMatrix (Basis W) (Basis W)) :
    Matrix.trace (p.stage S t j X) = (s.weight t j : ℂ) * X.trace := by
  unfold stage
  dsimp only
  rw [deposit,trace_partialTraceRight]
  let e := cutBasisEquiv (physicalCut order j.val)
  have he (A : CMatrix (Basis W) (Basis W)) :
      Matrix.trace (A.submatrix e.symm e.symm) = A.trace :=
    Equiv.sum_comp e.symm fun i => A i i
  rw [he,p.block,Matrix.trace_smul,encoding_trace _ (S.prefix_isometry _) X]
  rfl

theorem wrong (S : NativeSchedule order) (t : ℝ) (j : Marks (n+1))
    (X : CMatrix (Basis W) (Basis W)) :
    (∑ k ∈ Finset.univ.erase j, Matrix.trace (p.stage S t k X)) =
      ((1-s.weight t j:ℝ):ℂ)*X.trace := by
  simp only [p.stage_trace,← Finset.sum_mul,← Complex.ofReal_sum,
    Finset.sum_erase_eq_sub (Finset.mem_univ j),s.mass]
  rw [Complex.ofReal_sub,sub_mul]
end Spectrum

#print axioms slice
#print axioms dummy
#print axioms replace_ref
#print axioms Spectrum.stage
#print axioms Spectrum.stage_trace
#print axioms Spectrum.wrong
end SixBirdsBH.Replica.Gravitational.Launch
