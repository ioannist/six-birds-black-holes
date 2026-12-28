import SixBirdsBH.Closure.Smoothness.GuardedStoppedRecord
import SixBirdsBH.Closure.Smoothness.GuardedStoppedLabels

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

open NormalProgramme NormalProgramme.Console
open SixBirdsBH.Decoding PhysicalProcessor SpectralContact

namespace Mail

open SixBirdsBH.Closure TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
open Classical
variable {f cap a : ℕ} {Z V W Y : Type}
attribute [local instance] readSet readEq spentSet spentEq
open Contexts


open SixBirdsBH.Access.TerminalField

variable [Fintype Z] [DecidableEq Z] [DecidableEq C]

/-- Supply the actual hidden-index law on the whole tape. This is the
summation after the read, without any individual comparison of its fibers. -/
theorem hidden_read (label : Z → C) (A : Instrument I F Z K) (X : CMatrix I I) :
    localView label ((krausMap A.recorded.op X).submatrix Prod.swap Prod.swap)
      = deliver (Executed.group label A) X := by
  rw [Executed.grouping]
  funext c i j
  simp only [localView,Matrix.submatrix_apply,Prod.swap_prod_mk,
    Instrument.recorded_map_entry,ite_true,Executed.merge,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : label z = c <;> simp [h,deliver]

/-- The diagonal of the pre-read ideal tape. Its private multiplicities
are already summed. Off-diagonal device entries never enter localView. -/
def cleanEntries (encode : C → Z) (Y : CQ C F) : CMatrix (F × Z) (F × Z) :=
  fun i j => ∑ o, if encode o = i.2 ∧ i.2 = j.2 then Y o i.1 j.1 else 0

theorem nominal (label : Z → C) (encode : C → Z) (h : ∀ o, label (encode o) = o)
    (Y : CQ C F) : localView label (cleanEntries encode Y) = Y := by
  funext c i j
  simp only [localView,cleanEntries,and_true]
  have expand (z : Z) :
      (if label z = c then ∑ o, if encode o = z then Y o i j else 0 else 0) =
      ∑ o, if encode o = z then (if o = c then Y o i j else 0) else 0 := by
    by_cases hz : label z = c
    · rw [if_pos hz]
      apply Finset.sum_congr rfl
      intro o _
      by_cases ho : encode o = z
      · subst z
        simp [show o = c from (h o).symm.trans hz]
      · simp [ho]
    · rw [if_neg hz]
      symm
      apply Finset.sum_eq_zero
      intro o _
      by_cases ho : encode o = z
      · subst z
        simp [show o ≠ c from fun he => hz ((h o).trans he)]
      · simp [ho]
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp

variable (c : Legal)
theorem actual (ρ : Density (((F × Far m n) × Tape c.2.val) × J)) (p : Accuracy) :
    let view := (capWord c).label
    Executed.Program p (ρ.reindex rightChart)
      (localRead F (Far m n × J) view)
      (ProtectedReader.native (collectedAt view ρ)) 0 0 ∧
    record (collectedAt view ρ) = localView view (partialTraceSpec ρ.matrix) :=
  ⟨real_endpoint _ _ _,reached _ _⟩

theorem ready (Y : CQ (Letterbox c) F) :
    localView (capWord c).label (cleanEntries (readyRecord c) Y) = Y :=
  nominal _ _ (clean_record c) Y

end Mail

#print axioms Mail.hidden_read
#print axioms Mail.nominal
#print axioms Mail.actual
#print axioms Mail.ready
end SixBirdsBH.Closure.Smoothness.ProtectedReader
