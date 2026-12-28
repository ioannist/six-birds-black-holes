import SixBirdsBH.Closure.Smoothness.GuardedActionChart

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.ProtectedReader
open scoped ComplexOrder Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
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
open Executed

open HeldDiary
open Retimed SixBirdsBH.Closure.Approximate
variable (c : Legal) (X : Density (Inlet 1 R)) {t k : ℕ}


theorem emitted_psd (z : Tape c.2.val) : (emitted c X z).PosSemidef := by
  by_cases he : readyRecord c ((capWord c).label z) = z
  · have hh := (nativeLaw (localOp 1) c R).branch_positive ((capWord c).label z) X
    rw [← he,at_record]
    exact hh
  rw [elsewhere c X z he]
  exact Matrix.PosSemidef.zero

theorem merge_norm [Fintype Z] [DecidableEq C] (g : Z → C) (Y : CQ Z I) :
    (∑ i, (Executed.merge g Y i).trace) = ∑ z, (Y z).trace := by
  simp only [Executed.merge,Matrix.trace_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp [apply_ite]

theorem emission_total : ∑ z, (emitted c X z).trace = 1 := by
  rw [← merge_norm (capWord c).label,from_rows]
  simp only [deliver,← Matrix.trace_sum,Instrument.branch_sum,
    trace_krausMap _ (nativeLaw (localOp 1) c R).forget.complete,X.trace_one]

theorem cut_psd (t n : ℕ) (z : Tape c.2.val) :
    (screen t n (emitted c X) z).PosSemidef := by
  have hs : (takeCut t (emitted c X) z).PosSemidef := by
    let e := front 1 t R
    let A := relocate e (emitted c X z)
    have h : A.PosSemidef := (emitted_psd c X z).submatrix _
    have he : takeCut t (emitted c X) z =
        ∑ j : Basis (Hole (schedule 1) t), A.submatrix (fun i => (i,j)) (fun i => (i,j)) := by
      ext i k
      simp only [takeCut,partialTraceRight,Matrix.of_apply,Matrix.sum_apply,A,e,Matrix.submatrix_apply]
    rw [he]
    exact Matrix.posSemidef_sum _ fun _ _ => h.submatrix _
  exact hs.mul_mul_conjTranspose_same _

theorem cut_total (t n : ℕ) : ∑ z, (screen t n (emitted c X) z).trace = 1 := by
  simp only [screen,branch_trace,takeCut,matrix_trace]
  exact emission_total c X

/-- Clean output before any actual read. It is generated from
    the physical ordered product of issuedRow, including private
    indices, the final hole trace and the number-code frame. -/
def stored (t n : ℕ) (b : Tape c.2.val → I) :
    Density ((Image 1 t R n × I) × Tape c.2.val) :=
  installed b (screen t n (emitted c X)) (cut_psd c X t n) (cut_total c X t n)

theorem read_stored (t n : ℕ) (b : Tape c.2.val → I) (label : I → Letterbox c)
    (h : ∀ z, label (b z) = (capWord c).label z) :
    deliver (localRead (Image 1 t R n) (Tape c.2.val) label) (stored c X t n b).matrix =
      Executed.merge (capWord c).label (screen t n (emitted c X)) := by
  rw [stored,installed]
  exact (delivered_chart b label _).trans (by rw [show label ∘ b = _ from funext h])

end Mail

#print axioms Mail.emitted_psd
#print axioms Mail.emission_total
#print axioms Mail.cut_psd
#print axioms Mail.cut_total
#print axioms Mail.stored
#print axioms Mail.read_stored
end SixBirdsBH.Closure.Smoothness.ProtectedReader
