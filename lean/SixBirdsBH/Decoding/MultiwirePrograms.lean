import SixBirdsBH.Decoding.LocalLayers
import SixBirdsBH.Instruments.Programs

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

/-- The local private index is unique; it is never an extra visible record. -/
def pauliLayerUnit (a : W → Option MeasurementAxis) :
    Instrument (Basis W) (Basis W) (LayerOutcome a) Unit where
  op h _ := (pauliLayer a).op h (fun _ => ())
  complete := by simpa only [Fintype.sum_unique] using (pauliLayer a).complete

/-- Fixed-in-advance finite instructions: disjoint placed gates or simultaneous
local Pauli measurements. Adaptive control requires a separate syntax. -/
inductive MultiInstruction (W : Type*) where
  | gates (layer : GateLayer W)
  | measure (layer : PauliRound W)


def multiInstructionEquiv : MultiInstruction W ≃ (GateLayer W ⊕ PauliRound W) where
  toFun
    | .gates s => .inl s
    | .measure a => .inr a
  invFun
    | .inl s => .gates s
    | .inr a => .measure a
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

instance multiInstructionDecidable : DecidableEq (MultiInstruction W) := Classical.decEq _
instance multiInstructionFintype : Fintype (MultiInstruction W) := Fintype.ofEquiv _ multiInstructionEquiv.symm

def MultiInstruction.Outcome : MultiInstruction W → Type u
  | .gates _ => PUnit.{u+1}
  | .measure a => LayerOutcome a.val

instance multiOutcomeFintype (a : MultiInstruction W) : Fintype a.Outcome := by
  cases a <;> simp only [MultiInstruction.Outcome] <;> exact inferInstance
instance multiOutcomeDecidable (a : MultiInstruction W) : DecidableEq a.Outcome := by
  cases a <;> simp only [MultiInstruction.Outcome] <;> exact inferInstance

def MultiInstruction.instrument : (a : MultiInstruction W) → Instrument (Basis W) (Basis W) a.Outcome Unit
  | .gates s =>
    { op := fun _ _ => gateLayerMatrix s
      complete := by
        change (∑ _ : PUnit.{u+1},∑ _ : Unit,(gateLayerMatrix s)ᴴ*gateLayerMatrix s)=1
        simpa only [Fintype.sum_unique] using gateLayer_isometry s }
  | .measure a => pauliLayerUnit a.val

abbrev MultiHistory (w : List (MultiInstruction W)) := ProgramHistory MultiInstruction.Outcome w

def multiProgram (w : List (MultiInstruction W)) : Instrument (Basis W) (Basis W) (MultiHistory w) Unit :=
  program MultiInstruction.instrument w

def multiReadout {B : Type*} [Fintype B] [DecidableEq B] (w : List (MultiInstruction W))
    (decode : MultiHistory w → B) (ρ : Density (Basis W)) : FiniteLaw B :=
  programReadout MultiInstruction.instrument w decode ρ

/-- Total quantum instruction depth includes measurement rounds. -/
def multiDepth (w : List (MultiInstruction W)) : ℕ := w.length

def MultiInstruction.isGate : MultiInstruction W → Bool
  | .gates _ => true | .measure _ => false

def multiGateDepth (w : List (MultiInstruction W)) : ℕ := w.countP MultiInstruction.isGate

def multiMeasurementRounds (w : List (MultiInstruction W)) : ℕ := w.countP (fun a => !a.isGate)

def MultiInstruction.gateCount : MultiInstruction W → ℕ
  | .gates s => s.val.card | .measure _ => 0

def MultiInstruction.tCount : MultiInstruction W → ℕ
  | .gates s => ∑ g∈s.val,g.tCost | .measure _ => 0

def multiGateCount (w : List (MultiInstruction W)) : ℕ := (w.map MultiInstruction.gateCount).sum

def multiTCount (w : List (MultiInstruction W)) : ℕ := (w.map MultiInstruction.tCount).sum

def multiTDepth (w : List (MultiInstruction W)) : ℕ := w.countP (fun a => 0<a.tCount)

/-- All finite instruction words, with no denotational pruning. -/
def multiExactWords : ℕ → Finset (List (MultiInstruction W))
  | 0 => {[]}
  | d+1 => Finset.univ.biUnion (fun a => (multiExactWords d).image (a::·))

theorem mem_multiExactWords (w : List (MultiInstruction W)) (d : ℕ) :
    w∈multiExactWords d ↔ w.length=d := by
  induction d generalizing w with
  | zero => simp [multiExactWords]
  | succ d ih => cases w with
    | nil => simp [multiExactWords]
    | cons a w => simp [multiExactWords,ih]

def multiBoundedWords (d : ℕ) : Finset (List (MultiInstruction W)) :=
  (Finset.range (d+1)).biUnion multiExactWords

theorem mem_multiBoundedWords (w : List (MultiInstruction W)) (d : ℕ) :
    w∈multiBoundedWords d ↔ multiDepth w≤d := by
  simp only [multiBoundedWords,Finset.mem_biUnion,Finset.mem_range,mem_multiExactWords,multiDepth]
  constructor
  · rintro ⟨k,hk,rfl⟩; omega
  · intro h; exact ⟨w.length,by omega,rfl⟩

theorem multi_depth_partition (w : List (MultiInstruction W)) :
    multiGateDepth w+multiMeasurementRounds w=multiDepth w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp_all [multiGateDepth,multiMeasurementRounds,multiDepth,MultiInstruction.isGate] <;> omega

/-- Fixed output alphabet, all free classical functions of the whole history. -/
def MultiReadoutCode (W B : Type*) [Fintype W] [DecidableEq W] [Fintype B] (d : ℕ) :=
  (w : {w : List (MultiInstruction W) // w∈multiBoundedWords d}) × (MultiHistory w.val → B)

instance multiReadoutCodeFintype {B : Type*} [Fintype B] (d : ℕ) : Fintype (MultiReadoutCode W B d) := by
  unfold MultiReadoutCode
  exact inferInstance

theorem multi_readout_code_coverage {B : Type*} [Fintype B]
    (w : List (MultiInstruction W)) (decode : MultiHistory w → B) (d : ℕ) (h : multiDepth w≤d) :
    ∃ c : MultiReadoutCode W B d,c.1.val=w ∧ HEq c.2 decode :=
  ⟨⟨⟨w,(mem_multiBoundedWords w d).mpr h⟩,decode⟩,rfl,HEq.rfl⟩

end SixBirdsBH.Decoding
