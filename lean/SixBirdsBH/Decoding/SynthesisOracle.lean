import SixBirdsBH.Decoding.OracleQueries
import SixBirdsBH.Decoding.Counting

/-! The oracle is indexed WHOLE-CODE correctness in the original actual P50
inverse-encoded source family. Its internal verification work is outside this
query currency. One fixed tree is used for every hidden source label. Source
matrices, targets and labels are not ordinary algorithm inputs. -/
noncomputable section
namespace SixBirdsBH.Decoding.SynthesisOracle
open SixBirdsBH.Decoding.OracleSource.Oracle.DecisionTree SixBirdsBH.Decoding.OracleSource.Search.OR
open SixBirdsBH.Decoding.OracleQueries
open SixBirdsBH.Decoding.Counting.Core SixBirdsBH.Decoding.Counting.NativeZero
open SixBirdsBH.Decoding.Counting.Source
open SixBirdsBH.Decoding.Counting.Classical

/-- Decidable denotation equality is proved equivalent below to the actual
whole reached-source correctness predicate, rather than a free mask field. -/
def good (p : Label) (q : Bool) : Bool :=
  decide (wireDenote (bitOfWire q)=permTarget p)

theorem good_iff_actual_correct (p : Label) (q : Bool) :
    good p q=true ↔ Correct p (projection q) := by
  rw [correct_iff,projection_denote]
  simp only [good,decide_eq_true_eq]

/-- Actual two-code catalogue chart, fixed independently of the source. -/
def membership (p : Label) : BoolVector 2 := fun i => good p (bitOrder.symm i)

theorem membership_correct (p : Label) (i : Fin 2) :
    membership p i=true ↔ Correct p (projection (bitOrder.symm i)) :=
  good_iff_actual_correct p _

/-- A positive index certificate certifies the original full four-input
source return. It is not merely a successful diary sample. -/
theorem positive_whole_code_return (p : Label) (i : Fin 2)
    (h : membership p i=true) :
    ∀ z : Fin 4, (projection (bitOrder.symm i)).val.run (encodedRadiation p z)=
      SixBirdsBH.FiniteLaw.point (bit0 z) := (membership_correct p i).mp h

theorem existence_iff_membership (p : Label) :
    (∃ c : ZeroCode, Correct p c) ↔ ∃ i, membership p i=true := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨q,rfl⟩ := zero_code_normal_form c
    refine ⟨bitOrder q,?_⟩
    simpa [membership] using (good_iff_actual_correct p q).mpr hc
  · rintro ⟨i,hi⟩
    exact ⟨projection (bitOrder.symm i),(membership_correct p i).mp hi⟩

/-- These are actual inverse-encoded sources with their source charts proved
in P50, not three independently supplied correctness-bit vectors. -/
def zeroSource : Label := parityLabel
def leftSource : Label := Equiv.refl (Fin 4)
def rightSource : Label := Equiv.swap 1 2

theorem actual_zero_mask : membership zeroSource=allFalse 2 := by decide +kernel

theorem actual_left_mask : membership leftSource=oneHot (0 : Fin 2) := by decide +kernel

theorem actual_right_mask : membership rightSource=oneHot (1 : Fin 2) := by decide +kernel

theorem positive_sources_nonempty :
    Correct leftSource (projection false) ∧ Correct rightSource (projection true) := by
  constructor
  · exact (good_iff_actual_correct _ _).mp (by decide +kernel)
  · exact (good_iff_actual_correct _ _).mp (by decide +kernel)

attribute [local instance] Classical.propDecidable

/-- All 24 actual labels are permitted, but the same tree is fixed uniformly.
It cannot inspect the source label, actual state or denotation separately. -/
def NativeDecisionCorrect (t : OTree 2 Bool) : Prop :=
  ∀ p : Label, run t (membership p)=decide (∃ c : ZeroCode, Correct p c)

theorem native_correct_iff_or (t : OTree 2 Bool) : NativeDecisionCorrect t ↔
    ∀ p : Label, run t (membership p)=decide (∃ i, membership p i=true) := by
  unfold NativeDecisionCorrect
  simp_rw [existence_iff_membership]

/-- Only the source-supported zero and one-hots are used. No correctness on
unrealizable mask11 is assumed or inferred. -/
theorem native_decision_covers (t : OTree 2 Bool) (hc : NativeDecisionCorrect t) :
    ∀ i, i∈queries t (membership zeroSource) := by
  have h := (native_correct_iff_or t).mp hc
  rw [actual_zero_mask]
  apply zero_onehot_covers
  · simpa [actual_zero_mask,allFalse] using h zeroSource
  · intro i
    fin_cases i
    · simpa [actual_left_mask,oneHot] using h leftSource
    · simpa [actual_right_mask,oneHot] using h rightSource

theorem native_decision_two_queries (t : OTree 2 Bool) (hc : NativeDecisionCorrect t) :
    2≤Tree.oracleCount (Tree.trace emptyRead (membership zeroSource) t) := by
  rw [actual_trace_queries]
  have hall : (queries t (membership zeroSource)).toFinset=Finset.univ := by
    ext i
    simp [native_decision_covers t hc i]
  calc 2=(Finset.univ : Finset (Fin 2)).card := by simp
       _=(queries t (membership zeroSource)).toFinset.card := by rw [hall]
       _≤(queries t (membership zeroSource)).length := List.toFinset_card_le _

/-- Native synthesis returns an actual correct projection index or proves
there is no correct code in the covered zero joint-budget class. -/
def NativeFinderCorrect (t : OTree 2 (Option (Fin 2))) : Prop :=
  (∀ p i, run t (membership p)=some i → Correct p (projection (bitOrder.symm i))) ∧
  (∀ p, run t (membership p)=none → ¬∃ c : ZeroCode, Correct p c)

theorem native_finder_decides (t : OTree 2 (Option (Fin 2))) (hc : NativeFinderCorrect t) :
    NativeDecisionCorrect (mapOutput Option.isSome t) := by
  intro p
  rw [mapped_run]
  cases h : run t (membership p) with
  | none => simp [hc.2 p h]
  | some i => simp [show ∃ c : ZeroCode, Correct p c from ⟨_,hc.1 p i h⟩]

theorem native_find_or_none_two_queries (t : OTree 2 (Option (Fin 2))) (hc : NativeFinderCorrect t) :
    2≤Tree.oracleCount (Tree.trace emptyRead (membership zeroSource) t) := by
  have h := native_decision_two_queries (mapOutput Option.isSome t) (native_finder_decides t hc)
  simpa only [actual_trace_queries,mapped_queries] using h

theorem native_full_scan_correct : NativeFinderCorrect (fullScan 2) := by
  have hc := full_scan_correct 2
  constructor
  · intro p i hi
    exact (membership_correct p i).mp (hc.1 (membership p) i hi)
  · intro p hz he
    obtain ⟨i,hi⟩ := (existence_iff_membership p).mp he
    have hf := hc.2 (membership p) hz i
    simp [hf] at hi

theorem native_full_scan_sharp :
    (∀ p : Label, Tree.oracleCount (Tree.trace emptyRead (membership p) (fullScan 2))≤2) ∧
    Tree.oracleCount (Tree.trace emptyRead (membership zeroSource) (fullScan 2))=2 := by
  exact ⟨fun p => (full_scan_sharp 2).1 (membership p),by rw [actual_zero_mask]; exact (full_scan_sharp 2).2⟩

theorem native_certificate_one_query (p : Label) (i : Fin 2) :
    Tree.oracleCount (Tree.trace emptyRead (membership p) (checkPositive i))=1 ∧
    (run (checkPositive i) (membership p)=true ↔ Correct p (projection (bitOrder.symm i))) := by
  exact ⟨positive_check_one_query i _,by rw [positive_check_return]; exact membership_correct p i⟩

/-- Uniform checking of a supplied index still requires a query on the
all-false source: an actual positive source changes that index's membership. -/
theorem native_certificate_optimal (i : Fin 2) (t : OTree 2 Bool)
    (hc : ∀ p : Label, run t (membership p)=membership p i) :
    1 ≤ Tree.oracleCount (Tree.trace emptyRead (membership zeroSource) t) := by
  have hp : ∃ p : Label, membership p=oneHot i := by
    fin_cases i
    · exact ⟨leftSource,actual_left_mask⟩
    · exact ⟨rightSource,actual_right_mask⟩
  obtain ⟨p,hp⟩ := hp
  have hm : i∈queries t (membership zeroSource) := by
    rw [actual_zero_mask]
    by_contra hnot
    have he := missing_coordinate_collision t i hnot
    rw [←actual_zero_mask,←hp,hc,hc,actual_zero_mask,hp] at he
    simp [allFalse,oneHot] at he
  rw [actual_trace_queries]
  exact List.length_pos_of_mem hm

/-- Countercontrol: a public source LABEL permits a finite direct computation
of both derived correctness bits. Its ordinary input read is outside Empty;
no assertion of zero internal computation or zero physical cost follows. -/
def publicLabelTree : Tree Unit (Fin 2) Bool := .inputQuery () (.leaf false) (.leaf true)
def publicLabelRead (p : Label) (_ : Unit) : Bool := membership p 0 || membership p 1

theorem public_label_countercontrol (p : Label) :
    Tree.eval (publicLabelRead p) (membership p) publicLabelTree=publicLabelRead p () ∧
    Tree.oracleCount (Tree.trace (publicLabelRead p) (membership p) publicLabelTree)=0 ∧
    Tree.inputCount (Tree.trace (publicLabelRead p) (membership p) publicLabelTree)=1 := by
  cases h : publicLabelRead p () <;> simp [publicLabelTree,Tree.eval,Tree.trace,Tree.oracleCount,Tree.inputCount,h]

theorem public_label_correct (p : Label) :
    Tree.eval (publicLabelRead p) (membership p) publicLabelTree=true ↔
      ∃ c : ZeroCode, Correct p c := by
  rw [(public_label_countercontrol p).1,existence_iff_membership]
  change (membership p 0 || membership p 1)=true ↔ _
  constructor
  · intro h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  · rintro ⟨i,hi⟩
    apply Bool.or_eq_true_iff.mpr
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi

/-- Output verification on one original diary input is weaker than the
indexed whole-code correctness predicate supplied by this oracle. -/
theorem one_output_does_not_certify_code :
    (projection false).val.run (encodedRadiation zeroSource (1 : Fin 4))=
      SixBirdsBH.FiniteLaw.point (bit0 1) ∧ ¬Correct zeroSource (projection false) := by
  constructor
  · rw [actual_encoded_readout]
    apply congrArg SixBirdsBH.FiniteLaw.point
    rw [projection_denote]
    decide +kernel
  · intro hc
    have ht := (good_iff_actual_correct zeroSource false).mpr hc
    have hf : good zeroSource false=false := by decide +kernel
    rw [hf] at ht
    cases ht

#print axioms good_iff_actual_correct
#print axioms positive_whole_code_return
#print axioms existence_iff_membership
#print axioms actual_zero_mask
#print axioms actual_left_mask
#print axioms actual_right_mask
#print axioms positive_sources_nonempty
#print axioms native_correct_iff_or
#print axioms native_decision_covers
#print axioms native_decision_two_queries
#print axioms native_finder_decides
#print axioms native_find_or_none_two_queries
#print axioms native_full_scan_correct
#print axioms native_full_scan_sharp
#print axioms native_certificate_one_query
#print axioms native_certificate_optimal
#print axioms public_label_countercontrol
#print axioms public_label_correct
#print axioms one_output_does_not_certify_code
end SixBirdsBH.Decoding.SynthesisOracle
