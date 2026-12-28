import SixBirdsBH.Closure.Smoothness.GuardedReceiving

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
attribute [local instance] Classical.propDecidable
variable {f cap a : ℕ} {Z V W Y : Type}

abbrev Bits (p : ℕ) := Fin p → Qubit

structure Message (Z V : Type) where
  p : ℕ
  q : ℕ
  left : Z → Bits p
  right : Z → Bits q
  label : Z → V
  collect : Bits p → Bits q → V
  inverse : ∀ z, collect (left z) (right z) = label z

def initial (m : ℕ) {n : ℕ} (x : Bits (m+n)) : Bits m := fun i => x (i.castAdd n)
def remaining (m : ℕ) {n : ℕ} (x : Bits (m+n)) : Bits n := fun i => x (i.natAdd m)

theorem split {i j : ℕ} (x : Bits i) (y : Bits j) :
    initial i (Fin.append x y) = x ∧ remaining i (Fin.append x y) = y :=
  ⟨funext (Fin.append_left x y),funext (Fin.append_right x y)⟩

def Message.join (s : Message Z V) (t : Message W Y) : Message (Z × W) (V × Y) where
  p := s.p + t.p
  q := s.q + t.q
  left z := Fin.append (s.left z.1) (t.left z.2)
  right z := Fin.append (s.right z.1) (t.right z.2)
  label z := (s.label z.1,t.label z.2)
  collect l r := (s.collect (initial s.p l) (initial s.q r),
    t.collect (remaining s.p l) (remaining s.q r))
  inverse z := by
    rw [(split _ _).1,(split _ _).1,(split _ _).2,(split _ _).2,s.inverse,t.inverse]

def quiet (Z V : Type) (v : V) : Message Z V where
  p := 0
  q := 0
  left _ _ := 0
  right _ _ := 0
  label _ := v
  collect _ _ := v
  inverse _ := rfl

def undigit : (a : Option MeasurementAxis) → Qubit → LocalOutcome a
  | none, _ => ()
  | some _, x => x

def expand (a : W → Option MeasurementAxis) (e : W ≃ Fin n) (x : Bits n) :
    LayerOutcome a := fun i => undigit (a i) (x (e i))

def serialize (a : W → Option MeasurementAxis) (e : W ≃ Fin n)
    (x : Device (LayerOutcome a) Unit) : Bits n :=
  code a (tag (expand a e (fun _ => 0)) x) ∘ e.symm

theorem measure_read (a : W → Option MeasurementAxis) (e : W ≃ Fin n)
    (x : Device (LayerOutcome a) Unit) :
    expand a e (serialize a e x) = tag (expand a e (fun _ => 0)) x := by
  have hh (t : Option MeasurementAxis) (z : LocalOutcome t) : undigit t (digit t z) = z := by
    cases t
    · exact Subsingleton.elim (α:=Unit) _ _
    · rfl
  funext i
  let y := tag (expand a e (fun _ => 0)) x
  change undigit (a i) (code a y (e.symm (e i))) = y i
  rw [Equiv.symm_apply_apply]
  exact hh _ _

def readRound (inner : Bool) (a : W → Option MeasurementAxis) (e : W ≃ Fin n) :
    Message (Device (LayerOutcome a) Unit) (LayerOutcome a) :=
  if inner then
    ⟨n,0,serialize a e,fun _ _ => 0,tag (expand a e (fun _ => 0)),
      fun x _ => expand a e x,measure_read a e⟩
  else
    ⟨0,n,fun _ _ => 0,serialize a e,tag (expand a e (fun _ => 0)),
      fun _ y => expand a e y,measure_read a e⟩

def single (side : Bool) (e : W ≃ Fin n) :
    (i : MultiInstruction W) → Message (Device i.Outcome Unit) i.Outcome
  | .gates _ => quiet _ PUnit PUnit.unit
  | .measure a => readRound side a.val e

abbrev Four := (Qubit × Qubit) × (Qubit × Qubit)
def parityBit (x y : Qubit) : Qubit := if x = y then 0 else 1

/-- Raw input pairs (zA,xA), (zB,xB). Grouping occurs at the handler. -/
def parityLabel (x : Four) : Four :=
  ((parityBit x.1.2 x.2.2,parityBit x.1.1 x.2.1),x.1)

def pairBits (x : Qubit × Qubit) : Bits 2 := ![x.1,x.2]

def bilateral : Message Four Four where
  p := 2
  q := 2
  left x := pairBits x.1
  right x := pairBits x.2
  label := parityLabel
  collect l r := parityLabel ((l 0,l 1),(r 0,r 1))
  inverse _ := rfl

theorem parity_complete (x : Four) :
    ((parityLabel x).2,
     (parityBit (parityLabel x).2.1 (parityLabel x).1.2,
      parityBit (parityLabel x).2.2 (parityLabel x).1.1)) = x := by
  have h (a b : Qubit) : parityBit a (parityBit a b) = b := by
    fin_cases a <;> fin_cases b <;> rfl
  simp [parityLabel,h]

end Mail

#print axioms Mail.split
#print axioms Mail.Message.join
#print axioms Mail.measure_read
#print axioms Mail.bilateral
#print axioms Mail.parity_complete
end SixBirdsBH.Closure.Smoothness.ProtectedReader
