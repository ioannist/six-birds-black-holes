import SixBirdsBH.Closure.Smoothness.RetimedOccupiedCalendar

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

open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords WholeRadiationChart
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open NormalProgramme NormalProgramme.Console
open SixBirdsBH.Decoding PhysicalProcessor SpectralContact
open SixBirdsBH.Closure TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
open Classical
attribute [local instance] readSet readEq spentSet spentEq
open Contexts SixBirdsBH.Access.TerminalField
open HeldDiary SixBirdsBH.Closure.Approximate Mail
namespace Spine
variable {K : Type} [Fintype K]

theorem prepare_block (M : KrausFamily I F K) (ρ : Density (R × I)) (r s : R) :
    block ((M.withReference R).apply ρ).matrix r s =
      krausMap M.op (block ρ.matrix r s) := by
  ext i j
  change ((M.withReference R).apply ρ).matrix (r,i) (s,j) = _
  rw [M.withReference_entry]
  simp only [krausMap,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    block,Matrix.submatrix_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Apply the producer only to the six physical inputs. Keep the
reference of the diary as well as the entire external reference. -/
def start (X : Density (Inlet 1 R)) (M : KrausFamily (Basis (PortIndex 1)) F K) :=
  (M.withReference (Qubit × R)).apply (X.reindex (Console.chart 1 R))

theorem start_ref (X : Density (Inlet 1 R)) (M : KrausFamily (Basis (PortIndex 1)) F K) :
    ref (start X M).matrix = ref (X.reindex (Console.chart 1 R)).matrix := by
  ext i j
  simp only [start,ref,Matrix.of_apply,prepare_block,trace_krausMap M.op M.complete]

variable {D S P : Type} {c : Cauchy S D I} {B : Type} [Fintype B] [DecidableEq B]
attribute [local instance] Sheet.finite Sheet.dec

def sourceSheet (σ : Density (R × F)) (Y : D → Square F) : Sheet D :=
  Source.Live.record (rest σ.matrix) Y

variable (σ : Density (R × F)) {Y : D → Square F}
    (t : Calendar c P (sourceSheet σ Y) C B J)

theorem one_mark (i : t.Time) :
    ref (t.atMark σ i).matrix = ref σ.matrix ∧
    rest (t.atMark σ i).matrix = (t.node i).state :=
  (t.segment i).same_input σ rfl

theorem one_station :
    ref (t.incoming σ).matrix = ref σ.matrix ∧
    rest (t.incoming σ).matrix = t.input.state ∧
    ref (t.released σ).matrix = ref σ.matrix ∧
    rest (t.released σ).matrix = t.out.state :=
  ⟨(t.ready.same_input σ rfl).1,(t.ready.same_input σ rfl).2,
    (t.ready.join t.crossAt).same_input σ rfl⟩
end Spine

#print axioms Spine.prepare_block
#print axioms Spine.start_ref
#print axioms Spine.one_mark
#print axioms Spine.one_station
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
