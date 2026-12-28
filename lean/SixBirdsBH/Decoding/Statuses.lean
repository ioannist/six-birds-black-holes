import SixBirdsBH.Decoding.Status.OriginalHidden
import SixBirdsBH.Decoding.Status.HadamardSource

noncomputable section
namespace SixBirdsBH.Decoding.Status.Native
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Prediction
open SixBirdsBH.Decoding.Status.Source

/-- General actual native-code soundness for arbitrary source catalogue
and finite target alphabet; the target may include original formation labels. -/
theorem native_code_sound {W A B : Type*} [Fintype W] [DecidableEq W]
    [Fintype B] [DecidableEq B] {cap depth : ℕ}
    (source : A → Density (Basis W)) (target : A → B) (c : MultiCode W B cap depth)
    (hc : ∀ a,codeReadout c (source a)=FiniteLaw.point (target a)) :
    DescriptiveRecovery source target := by
  intro a b he
  apply point_injective
  exact (hc a).symm.trans ((congrArg (codeReadout c) he).trans (hc b))

/-- Literal factorization on the actual reached density carrier. This
set-theoretic factor is never substituted for a physical unknown-state decoder. -/
theorem semantic_iff_reached_factor (source : Bool → Density (Basis Unit)) :
    Semantic source ↔ ∃ f : Set.range source → Bool,
      ∀ d,f ⟨source d,⟨d,rfl⟩⟩=d := by
  constructor
  · exact descriptive_factor_on_image source id
  · rintro ⟨f,hf⟩ a b he
    exact (hf a).symm.trans ((congrArg f (Subtype.ext he)).trans (hf b))

/-- Actual selected density of the original legal SWAP schedule. The source
binding and exact access-set identity are proved in ORIGINAL_HIDDEN. -/
def actualHiddenRadiation (d : Bool) : Density (Basis Unit) :=
  (selectedDensity ({hiddenA} : Finset HiddenWires)
    (hiddenSchedule.state (classicalScheduleInitial (Z:=Unit)
      (fun _ : Unit => d) (fun _ : Fin 0 => false)) 1)).reindex
        (hiddenSelectedChart.trans unitBasisEquiv.symm)

theorem actual_hidden_source_return (d : Bool) : actualHiddenRadiation d=hiddenRadiation d :=
  original_hidden_radiation_return d

/-- Current radiation of the actual common16-primitive source in the same
one-wire input chart as the other fixtures. The source contains T/Tdg and is
explicitly outside the primary Clifford LegalSchedule source family. -/
def overlappingRadiation (d : Bool) : Density (Basis Unit) :=
  (primitiveRadiation d).reindex unitBasisEquiv.symm

theorem overlapping_semantic : Semantic overlappingRadiation := by
  intro a b h
  apply SixBirdsBH.Decoding.Status.Source.native_descriptive_factor
  simpa only [overlappingRadiation,primitive_native_chart] using h

theorem overlapping_no_code : ¬SixBirdsBH.Decoding.Status.Core.HasCode (Correct overlappingRadiation) := by
  rintro ⟨⟨cap,depth,c⟩,hc⟩
  exact primitive_no_unbounded_native_code ⟨cap,depth,c,hc⟩

def HoldsAt (source : Bool → Density (Basis Unit)) (ancillas depth : ℕ)
    (status : SixBirdsBH.Decoding.Status.Core.MathematicalStatus) : Prop :=
  SixBirdsBH.Decoding.Status.Core.Holds (Semantic source) (Correct source) (Fits ancillas depth) status

/-- Original-source no-semantic witness: the two original diary values have
identical actual current radiation. This is stronger than a bounded failure. -/
theorem no_semantic_example (ancillas depth : ℕ) :
    HoldsAt actualHiddenRadiation ancillas depth .noSemantic := by
  have he : actualHiddenRadiation=hiddenRadiation := funext actual_hidden_source_return
  rw [he]
  exact hidden_no_semantic

/-- Genuine unbounded no-code, with a semantic factor on exact current
radiation densities. No finite search or restricted free processing is used. -/
theorem no_code_example (ancillas depth : ℕ) :
    HoldsAt overlappingRadiation ancillas depth .noCode :=
  ⟨overlapping_semantic,overlapping_no_code⟩

/-- Same original H source, same unbounded native classical language: a real
finite code exists, while every zero-instruction code is excluded. -/
theorem over_budget_example (ancillas : ℕ) :
    HoldsAt hRadiation ancillas 0 .overBudget :=
  ⟨h_has_code,budget_zero_no_code hRadiation ancillas⟩

/-- The exact same native X-round code witnesses accessibility at its actual
bill: zero fresh ancillas, one charged instruction, one measurement round. -/
theorem accessible_example (ancillas : ℕ) :
    HoldsAt hRadiation ancillas 1 .accessible :=
  (h_at_budget_iff ancillas 1).mpr le_rfl

theorem x_code_resource_profile : actualAncillas xCode=0 ∧ actualDepth xCode=1 ∧
    multiGateDepth xWord=0 ∧ multiMeasurementRounds xWord=1 ∧ multiTCount xWord=0 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Full original no-semantic return: literal cut1 access and actual source
status are joined, rather than merely importing a source-chart lemma. -/
theorem original_no_semantic_status (ancillas depth : ℕ) :
    accessSet (order:=hiddenOrder) (1 : EvaporationClock 2) ∅={hiddenA} ∧
      HoldsAt actualHiddenRadiation ancillas depth .noSemantic :=
  ⟨original_hidden_access_set,no_semantic_example ancillas depth⟩

/-- The actual density-lens branch has exactly one mathematical outcome.
This classical existence theorem is not an unbounded code-search algorithm. -/
theorem actual_status_partition (source : Bool → Density (Basis Unit)) (ancillas depth : ℕ) :
    ∃! status,HoldsAt source ancillas depth status := status_partition source ancillas depth

/-- Each mathematical status is populated by the preceding actual source and
code returns. This table is a selection of proved fixtures, not a premise. -/
def fixture : SixBirdsBH.Decoding.Status.Core.MathematicalStatus → Bool → Density (Basis Unit)
  | .noSemantic => actualHiddenRadiation
  | .noCode => overlappingRadiation
  | .overBudget => hRadiation
  | .accessible => hRadiation

def fixtureDepth : SixBirdsBH.Decoding.Status.Core.MathematicalStatus → ℕ
  | .accessible => 1
  | _ => 0

theorem every_status_realized (status : SixBirdsBH.Decoding.Status.Core.MathematicalStatus) :
    HoldsAt (fixture status) 0 (fixtureDepth status) status := by
  cases status
  · exact no_semantic_example 0 0
  · exact no_code_example 0 0
  · exact over_budget_example 0
  · exact accessible_example 0

/-- Exactly the same semantic-yes/zero-budget-failure information occurs
for two actual sources with DIFFERENT unbounded outcomes. Thus bounded
failure alone cannot be promoted to no-code (or to over-budget). -/
theorem bounded_failure_ambiguous :
    (Semantic hRadiation ∧ ¬SixBirdsBH.Decoding.Status.Core.AtBudget (Correct hRadiation) (Fits 0 0)) ∧
    (Semantic overlappingRadiation ∧
      ¬SixBirdsBH.Decoding.Status.Core.AtBudget (Correct overlappingRadiation) (Fits 0 0)) ∧
    HoldsAt hRadiation 0 0 .overBudget ∧ HoldsAt overlappingRadiation 0 0 .noCode := by
  refine ⟨⟨h_semantic,budget_zero_no_code _ _⟩,
    ⟨overlapping_semantic,budget_zero_no_code _ _⟩,
    over_budget_example 0,no_code_example 0 0⟩

/-- A report may carry an accepted proof or remain unavailable. None supplies
no mathematical assertion: unknown-at-grade is not a fifth status. No
completeness or decidability of evidence discovery is being postulated. -/
abbrev AcceptedReport (source : Bool → Density (Basis Unit)) (ancillas depth : ℕ) :=
  Option {status : SixBirdsBH.Decoding.Status.Core.MathematicalStatus // HoldsAt source ancillas depth status}

def unknownReport (source : Bool → Density (Basis Unit)) (ancillas depth : ℕ) :
    AcceptedReport source ancillas depth := none

/-- The very same evidence-free report is available for every genuine status;
its being None cannot select a fifth physical/mathematical alternative. -/
theorem unknown_compatible_with_every_status (status : SixBirdsBH.Decoding.Status.Core.MathematicalStatus) :
    (unknownReport (fixture status) 0 (fixtureDepth status)=none) ∧
      HoldsAt (fixture status) 0 (fixtureDepth status) status :=
  ⟨rfl,every_status_realized status⟩

#print axioms native_code_sound
#print axioms semantic_iff_reached_factor
#print axioms actual_hidden_source_return
#print axioms overlapping_semantic
#print axioms overlapping_no_code
#print axioms no_semantic_example
#print axioms no_code_example
#print axioms over_budget_example
#print axioms accessible_example
#print axioms x_code_resource_profile
#print axioms original_no_semantic_status
#print axioms actual_status_partition
#print axioms every_status_realized
#print axioms bounded_failure_ambiguous
#print axioms unknown_compatible_with_every_status
end SixBirdsBH.Decoding.Status.Native
