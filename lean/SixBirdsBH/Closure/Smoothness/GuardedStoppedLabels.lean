import SixBirdsBH.Closure.Smoothness.GuardedStoppedView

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

theorem point_read (inner : Bool) (e : W ≃ Fin n) (i : MultiInstruction W)
    (x : i.Outcome) :
    (single inner e i).label (some (x,())) = x := by
  cases i with
  | gates _ => exact Subsingleton.elim (α:=PUnit) _ _
  | measure _ => cases inner <;> rfl

def invert (y : Four) : Four :=
  (y.2,(parityBit y.2.1 y.1.2, parityBit y.2.2 y.1.1))

theorem back (y : Four) : parityLabel (invert y) = y := by
  have h (x z : Qubit) : parityBit x (parityBit x z) = z := by
    fin_cases x <;> fin_cases z <;> rfl
  simp [parityLabel,invert,h]

def clean : (i : Letter f a) → TemporalSource.Outcome (report (localOp f)) i → Pointer i
  | .inl _, _ => ()
  | .inr (.inl ⟨_,_⟩), x => some (x,())
  | .inr (.inr ⟨_,.inl _⟩), x => some (x,())
  | .inr (.inr ⟨_,.inr _⟩), x => invert x

theorem label_clean (i : Letter f a) (x : TemporalSource.Outcome (report (localOp f)) i) :
    (command i).label (clean i x) = x := by
  rcases i with t | (⟨t,i⟩ | ⟨t,i|i⟩)
  · exact Subsingleton.elim (α:=PUnit) _ _
  · exact point_read false (outerOrder t a) i x
  · exact point_read true (innerOrder f) i.val x
  · exact back x

def readyTape : (w : List (Letter f a)) → VisibleHistory (report (localOp f)) w → Tape w
  | [],_ => PUnit.unit
  | i::w,h => (clean i h.1, readyTape w h.2)

theorem clean_word (w : List (Letter f a)) (h : VisibleHistory (report (localOp f)) w) :
    (assemble w).label (readyTape w h) = h := by
  induction w with
  | nil => exact Subsingleton.elim (α:=PUnit) _ _
  | cons i w ih =>
    change ((command i).label (clean i h.1), (assemble w).label (readyTape w h.2)) = _
    rw [label_clean,ih]
    rfl

def readyRecord (c : Legal) (o : Letterbox c) := readyTape c.2.val o.1.2

theorem clean_record (c : Legal) (o : Letterbox c) :
    (capWord c).label (readyRecord c o) = o := by
  rcases o with ⟨⟨⟨⟩,h⟩,⟨⟩⟩
  change (((),(assemble c.2.val).label (readyTape c.2.val h)),()) = _
  rw [clean_word]

end Mail

#print axioms Mail.point_read
#print axioms Mail.back
#print axioms Mail.label_clean
#print axioms Mail.clean_word
#print axioms Mail.clean_record
end SixBirdsBH.Closure.Smoothness.ProtectedReader
