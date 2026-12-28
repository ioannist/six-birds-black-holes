import SixBirdsBH.Decoding.Status.Core
import SixBirdsBH.Decoding.Status.Readout

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Decoding.Status.Native
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
open SixBirdsBH.Decoding

/-- One unbounded language: all finite fresh-zero ancillary caps and all finite
native instruction depths, with every output selection and free history map.
The outer catalogue bounds do not themselves contribute to the actual bill. -/
abbrev Code := (cap : ℕ) × (depth : ℕ) × MultiCode Unit Bool cap depth

def run (c : Code) (ρ : Density (Basis Unit)) : FiniteLaw Bool := codeReadout c.2.2 ρ

def actualAncillas (c : Code) : ℕ := c.2.2.1.val
def actualDepth (c : Code) : ℕ := multiDepth c.2.2.2.1.val

/-- Instruction count charges gate layers AND measurement rounds. All maps of
retained history are free. The width bill counts actual fresh-zero qubits. -/
def Fits (ancillas depth : ℕ) (c : Code) : Prop :=
  actualAncillas c≤ancillas ∧ actualDepth c≤depth

def Correct (source : Bool → Density (Basis Unit)) (c : Code) : Prop :=
  ∀ d,run c (source d)=FiniteLaw.point d

def Semantic (source : Bool → Density (Basis Unit)) : Prop := DescriptiveRecovery source id

theorem point_injective {B : Type*} [Fintype B] [DecidableEq B] :
    Function.Injective (FiniteLaw.point (α:=B)) := by
  intro a b h
  by_contra hab
  have hm := congrArg (fun p : FiniteLaw B => p.mass a) h
  simp [FiniteLaw.point,hab,Ne.symm hab] at hm

/-- Actual code denotation soundness, not an assumption of functional
completeness and not access to descriptions of unknown density matrices. -/
theorem correct_implies_semantic (source : Bool → Density (Basis Unit)) (c : Code)
    (hc : Correct source c) : Semantic source := by
  intro a b he
  apply point_injective
  exact (hc a).symm.trans ((congrArg (run c) he).trans (hc b))

theorem status_partition (source : Bool → Density (Basis Unit)) (ancillas depth : ℕ) :
    ∃! status,SixBirdsBH.Decoding.Status.Core.Holds (Semantic source) (Correct source) (Fits ancillas depth) status :=
  SixBirdsBH.Decoding.Status.Core.mathematical_partition _ _ _ (correct_implies_semantic source)

/-- At zero actual instructions the visible history is PUnit. Arbitrary fresh
independent ancillas, quantum output choices, and free handlers cannot turn
that one possible history into source-dependent classical information. -/
theorem zero_depth_constant (c : Code) (hz : actualDepth c=0) :
    ∃ b,∀ ρ,run c ρ=FiniteLaw.point b := by
  rcases c with ⟨cap,depth,⟨a,⟨w,hw⟩,out,decode⟩⟩
  change multiDepth w=0 at hz
  have he : w=[] := List.length_eq_zero_iff.mp hz
  subst w
  refine ⟨decode PUnit.unit,?_⟩
  intro ρ
  change realizedReadout a.val [] out decode ρ=_
  rw [realized_readout_return]
  exact program_empty_readout MultiInstruction.instrument decode _

theorem zero_depth_no_correct (source : Bool → Density (Basis Unit)) (c : Code)
    (hz : actualDepth c=0) : ¬Correct source c := by
  intro hc
  obtain ⟨b,hb⟩ := zero_depth_constant c hz
  have he : FiniteLaw.point false=FiniteLaw.point true :=
    (hc false).symm.trans ((hb (source false)).trans
      ((hb (source true)).symm.trans (hc true)))
  exact Bool.false_ne_true (point_injective he)

theorem budget_zero_no_code (source : Bool → Density (Basis Unit)) (ancillas : ℕ) :
    ¬SixBirdsBH.Decoding.Status.Core.AtBudget (Correct source) (Fits ancillas 0) := by
  rintro ⟨c,hc,hfit⟩
  exact zero_depth_no_correct source c (Nat.eq_zero_of_le_zero hfit.2) hc

#print axioms correct_implies_semantic
#print axioms status_partition
#print axioms zero_depth_constant
#print axioms zero_depth_no_correct
#print axioms budget_zero_no_code
end SixBirdsBH.Decoding.Status.Native
