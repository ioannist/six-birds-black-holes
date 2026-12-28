import SixBirdsBH.Instruments.Product
import SixBirdsBH.Decoding.PauliMeasurements
import SixBirdsBH.Decoding.PlacedGates
import Mathlib.Data.Finset.Sort

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- An idle wire has no measurement outcome, rather than an uncharged bit. -/
def LocalOutcome : Option MeasurementAxis → Type
  | none => Unit
  | some _ => Qubit

instance localOutcomeFintype (a : Option MeasurementAxis) : Fintype (LocalOutcome a) := by
  cases a <;> simp only [LocalOutcome] <;> exact inferInstance
instance localOutcomeDecidable (a : Option MeasurementAxis) : DecidableEq (LocalOutcome a) := by
  cases a <;> simp only [LocalOutcome] <;> exact inferInstance

def localMeasurement : (a : Option MeasurementAxis) → Instrument Qubit Qubit (LocalOutcome a) Unit
  | none => { op := fun _ _ => 1,complete := by simp [LocalOutcome] }
  | some a => a.instrument

abbrev LayerOutcome (a : W → Option MeasurementAxis) := (w : W) → LocalOutcome (a w)

def pauliLayer (a : W → Option MeasurementAxis) :
    Instrument (Basis W) (Basis W) (LayerOutcome a) (W → Unit) :=
  Instrument.product (fun w => localMeasurement (a w))

/-- A charged primitive measurement round measures a nonempty set of disjoint
single wires. Simultaneous local tests are a genuine product instrument. -/
abbrev PauliRound (W : Type*) :=
  {a : W → Option MeasurementAxis // ∃ w,(a w).isSome}

/-- A quantum gate layer contains nonoverlapping primitive supports. The
hardware convention permits all-to-all CX. An empty gate layer is omitted. -/
abbrev GateLayer (W : Type*) :=
  {s : Finset (PlacedGate W) // s.Nonempty ∧
    (↑s : Set (PlacedGate W)).Pairwise (fun g h =>
      Disjoint {p : W | g.touches p} {p : W | h.touches p})}

def gateLE (g h : PlacedGate W) : Prop := Fintype.equivFin _ g≤Fintype.equivFin _ h
instance gateLEDecidable : DecidableRel (gateLE (W:=W)) := fun _ _ => inferInstanceAs (Decidable (_≤_))
instance gateLETrans : IsTrans (PlacedGate W) gateLE := ⟨fun _ _ _ => le_trans⟩
instance gateLEAntisymm : Std.Antisymm (gateLE (W:=W)) :=
  ⟨fun _ _ h k => (Fintype.equivFin _).injective (le_antisymm h k)⟩
instance gateLETotal : Std.Total (gateLE (W:=W)) := ⟨fun a b => le_total _ _⟩

/-- A deterministic serialization fixes the denotation. Its ordering is a
coordinate convention; no optimal compilation is asserted. -/
def gateLayerWord (s : GateLayer W) : List (PlacedGate W) := s.val.sort gateLE

theorem gateLayerWord_length (s : GateLayer W) : (gateLayerWord s).length=s.val.card :=
  Finset.length_sort _

def singletonLayer (g : PlacedGate W) : GateLayer W :=
  ⟨{g},by simp,by simp⟩

theorem singletonLayer_word (g : PlacedGate W) : gateLayerWord (singletonLayer g)=[g] := by
  simp [gateLayerWord,singletonLayer]

def gateLayerMatrix (s : GateLayer W) : CMatrix (Basis W) (Basis W) := placedWordMatrix (gateLayerWord s)

theorem gateLayer_isometry (s : GateLayer W) : IsEncoding (gateLayerMatrix s) := placedWord_isometry _

def gateLayerInstrument (s : GateLayer W) : Instrument (Basis W) (Basis W) Unit Unit where
  op _ _ := gateLayerMatrix s
  complete := by simpa only [Fintype.sum_unique] using gateLayer_isometry s

/-- The empty local pattern has exactly one outcome and no information. It is
available algebraically, but excluded from the charged PauliRound syntax. -/
theorem idle_layer_branch (P : CMatrix (Basis W) (Basis W)) (h : LayerOutcome (fun _ : W => none)) :
    (pauliLayer (fun _ : W => none)).branch h P=P := by
  have he : ∀ k : W → Unit,(pauliLayer (fun _ : W => none)).op h k=1 := by
    intro k
    change FiniteTensor.matrix (fun _ : W => (1 : CMatrix Qubit Qubit))=1
    exact FiniteTensor.matrix_one
  simp only [Instrument.branch,krausMap,he,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  exact Fintype.sum_unique _

end SixBirdsBH.Decoding
