import SixBirdsBH.Access.Partner.UniversalBornHistory
import SixBirdsBH.Access.Partner.OperationalJointRecognition
import SixBirdsBH.Access.Partner.F37Source

/-! Canonical F37 assembly on universal actual tagged Born history.
Author /root/control_memory_return; elaboration checked by Root.
ONE actual tagged history precedes an arbitrary, possibly infinite native
context family and both original diary inputs. Admission below is ONLY a
given local/native constructor and unrestricted free processing. It contains
no success, no-exterior-decoder, desired split or raw nondisturbance condition.
The original physical source is the canonical original cut2 marginal with
E_F traced. This theorem concerns THIS tagged history/class, not automatic
coverage of all original J_D/time settings or all fixed-G native constructors.
Uninserted-source returns are earned ONLY at successful joint candidates. -/
noncomputable section
open scoped BigOperators ENNReal Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3UniversalNativeF37
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory SixBirdsBH.P3InfallerRecognition
open SixBirdsBH.P3InfallerDecoderReduction SixBirdsBH.P3EarlierBinaryJointAccess
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Complementarity

abbrev History := SixBirdsBH.P3UniversalBornHistory.History
abbrev qA := SixBirdsBH.P3UniversalBornHistory.qA
abbrev qB := SixBirdsBH.P3UniversalBornHistory.qB

variable {C : Type} {O Ω K B : C → Type}
  [∀ c,Fintype (O c)] [∀ c,DecidableEq (O c)]
  [∀ c,Fintype (Ω c)] [∀ c,DecidableEq (Ω c)] [∀ c,Fintype (K c)]
  [∀ c,Fintype (B c)] {cap D : ℕ}

variable (N : ∀ c,Instrument BellOutcome (O c) (Ω c) (K c))
  (code : ∀ c,MultiCode Bool (B c) cap D)

local instance : ∀ c,DecidableEq (Ω c × NativeOutcome (code c)) :=
  fun _ => Classical.decEq _

/-- Literal given instruments and literal native programs; no semantic
replacement, synthesis or measurement-correctness premise is introduced. -/
def nativeInstrument (c : C) := joint (N c) (nativeExterior (code c))

def rawRecord (c : C) (h : History) : Ω c × NativeOutcome (code c) :=
  SixBirdsBH.P3UniversalBornHistory.record (nativeInstrument N code) c h

/-- Family/depth admission plus arbitrary FREE whole-record processing.
Even contexts that fail both recognition tests remain in this class. -/
def Admitted {J : Type} (j : History → J) : Prop :=
  ∃ c : C,∃ f : (Ω c × NativeOutcome (code c)) → J,j=f ∘ rawRecord N code c

/-- Exact native/source cylinder law under the ONE normalized history law. -/
theorem native_cylinder_probability (c : C) (d : Bool)
    (q : Bool × Qubit) (r : Ω c × NativeOutcome (code c)) :
    SixBirdsBH.P3UniversalBornHistory.historyMeasure
      (SixBirdsBH.P3UniversalBornHistory.cylinder (nativeInstrument N code) c q r)=
        ENNReal.ofReal ((earlier (N c) (nativeExterior (code c))).probability
          (q,r) (preparedPhysical d)) :=
  SixBirdsBH.P3UniversalBornHistory.actual_cylinder_probability (nativeInstrument N code) c d q r

/-- Literal original cut2 source, including the original formation trace. -/
theorem original_cut2_cylinder_probability (c : C) (d : Bool)
    (q : Bool × Qubit) (r : Ω c × NativeOutcome (code c)) :
    SixBirdsBH.P3UniversalBornHistory.historyMeasure
      (SixBirdsBH.P3UniversalBornHistory.cylinder (nativeInstrument N code) c q r)=
        ENNReal.ofReal ((earlier (N c) (nativeExterior (code c))).probability
          (q,r) (((originalFull d 2).marginalRight).reindex physicalChart)) := by
  rw [original_physical_return d 2 (by decide)]
  exact native_cylinder_probability N code c d q r

/-- EXACT criterion for a specified processed record: raw decoders must
factor through its GIVEN processor f. Arbitrary raw decoders are not enough. -/
theorem processed_factors_iff_paired_zeroerror {J : Type} (c : C)
    (f : (Ω c × NativeOutcome (code c)) → J) :
    CarriesBothAccesses (f ∘ rawRecord N code c) qA qB ↔
      ∃ alpha : J → Bool,∃ beta : J → Qubit,
        ∀ (d : Bool) (q : Bool × Qubit) (r : Ω c × NativeOutcome (code c)),
          q≠(alpha (f r),beta (f r)) →
            (earlier (N c) (nativeExterior (code c))).probability (q,r) (preparedPhysical d)=0 := by
  constructor
  · rintro ⟨⟨alpha,ha⟩,⟨beta,hb⟩⟩
    refine ⟨alpha,beta,?_⟩
    apply (SixBirdsBH.P3UniversalBornHistory.pair_factorization_iff_actual_zeroerror
      (nativeInstrument N code) c (alpha ∘ f) (beta ∘ f)).mp
    intro h
    exact ⟨congrFun ha h,congrFun hb h⟩
  · rintro ⟨alpha,beta,hp⟩
    have hf := (SixBirdsBH.P3UniversalBornHistory.pair_factorization_iff_actual_zeroerror
      (nativeInstrument N code) c (alpha ∘ f) (beta ∘ f)).mpr hp
    constructor
    · refine ⟨alpha,?_⟩
      funext h
      exact (hf h).1
    · refine ⟨beta,?_⟩
      funext h
      exact (hf h).2

private theorem paired_recognition_of_processed_factors {J : Type} (c : C)
    (f : (Ω c × NativeOutcome (code c)) → J)
    (hf : CarriesBothAccesses (f ∘ rawRecord N code c) qA qB) :
    ∃ alpha : J → Bool,∃ beta : J → Qubit,
      BinaryRecognized (N c) (nativeExterior (code c)) (alpha ∘ f) ∧
      PartnerRecognized (N c) (nativeExterior (code c)) (beta ∘ f) := by
  obtain ⟨alpha,beta,hp⟩ := (processed_factors_iff_paired_zeroerror N code c f).mp hf
  refine ⟨alpha,beta,?_,?_⟩
  · intro d b t a y hn
    exact hp d (b,t) (a,y) (fun he=>hn (congrArg Prod.fst he))
  · intro d b t a y hn
    exact hp d (b,t) (a,y) (fun he=>hn (congrArg Prod.snd he))

/-- A successful processed factor earns BOTH separate ORIGINAL calibration
returns and full original tagged branch return, with the same native word.
This has no conclusion about failed uninserted contexts' record laws. -/
theorem processed_factors_original_returns {J : Type} (c : C)
    (f : (Ω c × NativeOutcome (code c)) → J)
    (hf : CarriesBothAccesses (f ∘ rawRecord N code c) qA qB) :
    ∃ alpha : J → Bool,∃ beta : J → Qubit,
      (∀ (d : Bool) (b : Bool) (a : Ω c) (y : NativeOutcome (code c)),b≠alpha (f (a,y)) →
        (SixBirdsBH.P3WholeBinaryRecognition.diagnostic (N c) (nativeExterior (code c))).probability
          (b,(a,y)) (preparedPhysical d)=0) ∧
      (∀ (d : Bool) (t : Qubit) (a : Ω c) (y : NativeOutcome (code c)),t≠beta (f (a,y)) →
        (jointTarget (N c) (nativeExterior (code c))).probability (t,(a,y)) (preparedPhysical d)=0) ∧
      (∀ (d : Bool) (b : Bool) (t : Qubit) (a : Ω c) (y : NativeOutcome (code c)),
        (earlier (N c) (nativeExterior (code c))).branch ((b,t),(a,y)) (preparedPhysical d).matrix=
          if (b,t)=(alpha (f (a,y)),beta (f (a,y))) then
            (nativeInstrument N code c).branch (a,y) (preparedPhysical d).matrix else 0) := by
  obtain ⟨alpha,beta,ha,hb⟩ := paired_recognition_of_processed_factors N code c f hf
  have hs := SixBirdsBH.P3OperationalJointRecognition.joint_recognition_implies_separate
    (N c) (nativeExterior (code c)) (alpha ∘ f) (beta ∘ f) ha hb
  have hr := (recognized_tags_iff_actual_branch_return (N c) (nativeExterior (code c))
    (alpha ∘ f) (beta ∘ f)).mp ⟨ha,hb⟩
  exact ⟨alpha,beta,hs.1,hs.2,hr⟩

/-- Exterior status is a SEPARATE theorem premise, never an admission test.
It ranges over every free decoder, both source labels and the actual code. -/
theorem no_joint_access_of_exterior_family {J : Type}
    (hNo : ∀ c : C,¬∃ g : NativeOutcome (code c) → Qubit,
      ∀ (d : Bool) (t : Qubit) (y : NativeOutcome (code c)),t≠g y →
        (exteriorTarget (nativeExterior (code c))).probability (t,y) (preparedPhysical d)=0) :
    ¬JointAccessExists qA qB (Admitted (J:=J) N code) := by
  rintro ⟨j,⟨c,f,rfl⟩,hf⟩
  obtain ⟨alpha,beta,ha,hb⟩ := paired_recognition_of_processed_factors N code c f hf
  exact (SixBirdsBH.P3EarlierBinaryJointAccess.no_joint_access_of_no_exterior_decoder
    (N c) (nativeExterior (code c)) (hNo c)) ⟨alpha ∘ f,beta ∘ f,ha,hb⟩

private theorem tag_probability (d : Bool) (q : Bool × Qubit) :
    SixBirdsBH.P3EarlierTagSource.tagInstrument.probability q (preparedPhysical d)=
      SixBirdsBH.P3EarlierTagSource.weight q := by
  unfold Instrument.probability
  rw [SixBirdsBH.P3EarlierTagSource.branch_return,Matrix.trace_smul,
    (SixBirdsBH.P3EarlierTagSource.density q).trace_one]
  simp only [smul_eq_mul,mul_one,Complex.ofReal_re]

/-- Separate formedness is the actual sharp binary measurement and its Born
marginal; this is independent of the native family and any success predicate. -/
def BinaryReadoutEvidence : Prop :=
  (∀ b,binaryBellPOVM.effect b*binaryBellPOVM.effect b=binaryBellPOVM.effect b) ∧
  ∀ (d : Bool) (b : Bool),(∑ t : Qubit,
    SixBirdsBH.P3EarlierTagSource.tagInstrument.probability (b,t) (preparedPhysical d))=
      if b then (1/4:ℝ) else 3/4

def PartnerReadoutEvidence : Prop :=
  (∀ t,partnerPOVM.effect t*partnerPOVM.effect t=partnerPOVM.effect t) ∧
  ∀ (d : Bool) (t : Qubit),(∑ b : Bool,
    SixBirdsBH.P3EarlierTagSource.tagInstrument.probability (b,t) (preparedPhysical d))=(1/2:ℝ)

theorem separate_measured_accesses :
    IndividuallyFormedAccess BinaryReadoutEvidence qA qA ∧
      IndividuallyFormedAccess PartnerReadoutEvidence qB qB := by
  constructor
  · refine ⟨⟨binary_bell_projective,?_⟩,⟨id,rfl⟩⟩
    intro d b
    simp_rw [tag_probability]
    cases b <;> norm_num [SixBirdsBH.P3EarlierTagSource.weight,Fin.sum_univ_succ,Qubit]
  · refine ⟨⟨partner_projective,?_⟩,⟨id,rfl⟩⟩
    intro d t
    simp_rw [tag_probability]
    norm_num [SixBirdsBH.P3EarlierTagSource.weight,Fintype.sum_bool]

/-- The EXISTING Six Birds F37 split criterion, instantiated on this SAME
actual tagged history and constructor/depth/processing class. -/
theorem actual_F37_split_characterization {J : Type} :
    ComplementaryAtScope BinaryReadoutEvidence PartnerReadoutEvidence qA qB qA qB
      (Admitted (J:=J) N code) ↔
      ∀ j : History → J,Admitted N code j →
        ∃ h h',j h=j h' ∧ (qA h≠qA h' ∨ qB h≠qB h') :=
  complementarity_split_criterion_without_surjectivity
    SixBirdsBH.P3UniversalBornHistory.history_nonempty
    BinaryReadoutEvidence PartnerReadoutEvidence qA qB qA qB (Admitted N code)
    separate_measured_accesses.1 separate_measured_accesses.2

/-- F37 for every given native context at the same cap/depth, conditional
only on the family's actually matching exterior no-decoder theorem. -/
theorem actual_native_family_F37 {J : Type}
    (hNo : ∀ c : C,¬∃ g : NativeOutcome (code c) → Qubit,
      ∀ (d : Bool) (t : Qubit) (y : NativeOutcome (code c)),t≠g y →
        (exteriorTarget (nativeExterior (code c))).probability (t,y) (preparedPhysical d)=0) :
    ComplementaryAtScope BinaryReadoutEvidence PartnerReadoutEvidence qA qB qA qB
      (Admitted (J:=J) N code) :=
  ⟨separate_measured_accesses.1,separate_measured_accesses.2,
    no_joint_access_of_exterior_family N code hNo⟩

/-- ONE fixed H, every admitted processed whole record, an actual split pair.
This is a direct application of imported F37, not a redefined criterion. -/
theorem every_admitted_processed_record_split {J : Type}
    (hNo : ∀ c : C,¬∃ g : NativeOutcome (code c) → Qubit,
      ∀ (d : Bool) (t : Qubit) (y : NativeOutcome (code c)),t≠g y →
        (exteriorTarget (nativeExterior (code c))).probability (t,y) (preparedPhysical d)=0)
    (j : History → J) (hj : Admitted N code j) :
    ∃ h h',j h=j h' ∧ (qA h≠qA h' ∨ qB h≠qB h') :=
  (actual_F37_split_characterization N code).mp (actual_native_family_F37 N code hNo) j hj

/- Scope: C can be infinite, all outcome types are finite, and the SAME H and
probability law precede every context/d. Neither an uncountable independent
product nor a common denominator is used. Each MultiCode retains its literal
native constructor, ancillas, word, output selector and cap/D; processors are
unrestricted and already free. MultiCode's language/depth is not silently
identified with the original fixed-G prefix/full-Z class. That coverage and
the original all-time/J_D/history identification require their own adapters.
All source cylinder laws here are TAGGED. Only successful joint candidates
earn the original uninserted full branch return proved above. -/
end SixBirdsBH.P3UniversalNativeF37
