import SixBirdsBH.Closure.Smoothness.HeldBank
import SixBirdsBH.Closure.Smoothness.HeldReference

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.HeldDiary
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 750000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}

open ProtectedSlots OccupiedNativeInlet OccupiedBank OccupiedContact
open OccupiedRecordReturn ProtectedRecovery CompletedFlaggedBell
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate

open scoped ComplexOrder

def yes (Y : Mat Pair) := ((bellDensity Qubit).matrix * Y).trace.re

theorem loss (Y : Mat Pair) :
    1 - yes Y ≤ traceNorm (Y - (bellDensity Qubit).matrix) := by
  let P := (bellDensity Qubit).matrix
  have hp : P * P = P := (show HasPureKet (bellDensity Qubit) from ⟨_,rfl⟩).idempotent
  have hP : Pᴴ = P := (bellDensity Qubit).positive.isHermitian
  have hq : ‖P‖ ≤ 1 := by
    have hu : ‖star P * P‖ = ‖P‖ * ‖P‖ := CStarRing.norm_star_mul_self
    rw [Matrix.star_eq_conjTranspose,hP,hp] at hu
    nlinarith
  have ht := trace_pair_le_traceNorm (-P) (Y-P)
  rw [norm_neg, Matrix.neg_mul,Matrix.mul_sub,hp,Matrix.trace_neg,Matrix.trace_sub,
    Complex.neg_re,Complex.sub_re,show P.trace = 1 from (bellDensity Qubit).trace_one,
    Complex.one_re, neg_sub] at ht
  exact ht.trans (mul_le_of_le_one_left (traceNorm_nonneg_all _) hq)

theorem at_cut (σ : Density (Side F R)) (f r : Word F)
    (Y : Mat ((Qubit × R) × Rails F n)) :
    let U := lift (Qubit × R) (occupy (F:=F) (n:=n))
    1 - yes (pair (read (actual f r Y))) ≤
      traceNorm (Y - U * bellInput σ.matrix * Uᴴ) := by
  rw [equal]
  exact (loss _).trans (reduced σ f r Y)

/-- Matrix units in the same order used by the normal decoder theorem. -/
theorem along_units (Y : Mat Pair) :
    yes Y = (∑ a : Qubit, ∑ b : Qubit, (2:ℂ)⁻¹ * Y (b,b) (a,a)).re := by
  norm_num [yes,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Fintype.sum_prod_type,Fin.sum_univ_two,bell_density_entry,div_eq_mul_inv]

#print axioms loss
#print axioms at_cut
#print axioms along_units
end SixBirdsBH.Closure.Smoothness.HeldDiary
