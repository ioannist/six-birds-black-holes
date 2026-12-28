import SixBirdsBH.Closure.Smoothness.GuardedReindex

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.ProtectedReader
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords WholeRadiationChart
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open Filter
open scoped Topology
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 1650000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {u d δ : ℝ}
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

open NormalProgramme NormalProgramme.Console Retimed
open SixBirdsBH.Closure.Approximate
open SixBirdsBH.Access.TerminalField
namespace Narrow
variable [DecidableEq C]

theorem small_iso (A : CMatrix O I) (h : Aᴴ * A = 1) :
    ‖A‖ ≤ 1 := by
  rcases isEmpty_or_nonempty I with hi|hi
  · have hh : A = 0 := by ext i j; exact isEmptyElim j
    simp [hh]
  · have hq := Matrix.l2_opNorm_conjTranspose_mul_self A
    rw [h,norm_one] at hq
    nlinarith [norm_nonneg A]

theorem isometry_price (A : CMatrix O I) (h : Aᴴ * A = 1) (X : CMatrix I I) :
    traceNorm (A * X * Aᴴ) ≤ traceNorm X := by
  obtain ⟨T,ht,he⟩ := traceNorm_attained (A * X * Aᴴ)
  have heq : (T * (A * X * Aᴴ)).trace = ((Aᴴ * T * A) * X).trace := by
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have ha := small_iso A h
  have hc : ‖Aᴴ * T * A‖ ≤ 1 := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    have hl := (Matrix.l2_opNorm_mul Aᴴ T).trans
      (mul_le_one₀ (by rwa [Matrix.l2_opNorm_conjTranspose]) (norm_nonneg _) ht)
    exact mul_le_one₀ hl (norm_nonneg _) ha
  rw [← he,heq]
  exact (trace_pair_le_traceNorm _ _).trans
    (mul_le_of_le_one_left (traceNorm_nonneg_all _) hc)

theorem block_price (c : C) (X Y : CMatrix ((R × F) × J) ((R × F) × J)) :
    traceNorm (segment c X - segment c Y) ≤ traceNorm (X-Y) := by
  unfold segment
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  exact isometry_price _ (column_iso c) _

end Narrow

#print axioms Narrow.small_iso
#print axioms Narrow.isometry_price
#print axioms Narrow.block_price
end SixBirdsBH.Closure.Smoothness.ProtectedReader
