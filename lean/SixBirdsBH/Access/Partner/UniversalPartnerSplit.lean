import SixBirdsBH.Access.Partner.UniversalNativeF37
import SixBirdsBH.Access.Partner.WholeBinaryRecognition
import SixBirdsBH.Access.Partner.OperationalJointRecognition

/-! Canonical positive same-record partner split on actual Born history.
Author /root/control_memory_return; elaboration checked by Root.
This is a PARTNER split, not the qA-or-qB disjunction of F37. Any raw partner
factor would decode the actual paired diagnostic; the actual exterior
no-decoder theorem excludes it without assuming binary-tag recognition.
Successful earlier-binary calibration separately earns local hBell and then
transports positive SAME-raw-record partner witnesses to the ORIGINAL
partner-FIRST experiment, with its binary tag NOT inserted. N and the native
word/cap/depth are unchanged. No entropy constant or all-time/J_D recognition
is claimed, and no success/status condition is put in native admission. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3UniversalPartnerSplit
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory SixBirdsBH.P3InfallerRecognition
open SixBirdsBH.P3InfallerDecoderReduction SixBirdsBH.P3EarlierBinaryJointAccess
open SixBirdsBH.P3UniversalNativeF37
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Complementarity

variable {C : Type} {O Ω K B : C → Type}
  [∀ c,Fintype (O c)] [∀ c,DecidableEq (O c)]
  [∀ c,Fintype (Ω c)] [∀ c,DecidableEq (Ω c)] [∀ c,Fintype (K c)]
  [∀ c,Fintype (B c)] {cap D : ℕ}

variable (N : ∀ c,Instrument BellOutcome (O c) (Ω c) (K c))
  (code : ∀ c,MultiCode Bool (B c) cap D)

local instance : ∀ c,DecidableEq (Ω c × NativeOutcome (code c)) :=
  fun _=>Classical.decEq _

/-- A PARTNER factor alone decodes the actual paired diagnostic. Positivity
earns an actual point of the SAME H; no binary decoder is assumed. -/
theorem raw_partner_factor_implies_actual_recognition (c : C)
    (beta : (Ω c × NativeOutcome (code c)) → Qubit)
    (hf : ∀ h : History,beta (rawRecord N code c h)=qB h) :
    PartnerRecognized (N c) (nativeExterior (code c)) beta := by
  intro d b t a y hn
  have hz : ¬0<(earlier (N c) (nativeExterior (code c))).probability
      ((b,t),(a,y)) (preparedPhysical d) := by
    intro hp
    obtain ⟨u,hu⟩ := SixBirdsBH.P3UniversalBornHistory.support_surjective
      (nativeInstrument N code) c d (b,t) (a,y) hp
    have he := hf ((b,t),u)
    change beta (SixBirdsBH.P3UniversalBornHistory.record
      (nativeInstrument N code) c ((b,t),u))=t at he
    rw [hu] at he
    exact hn he.symm
  exact le_antisymm (le_of_not_gt hz)
    ((earlier (N c) (nativeExterior (code c))).probability_nonnegative _ _)

/-- Exterior no-decoding rules out ANY raw partner factor, independently of
whether the candidate infaller recognizes the earlier binary tag. -/
theorem no_raw_partner_factor (c : C)
    (hNo : ¬∃ g : NativeOutcome (code c) → Qubit,
      ∀ (d : Bool) (t : Qubit) (y : NativeOutcome (code c)),t≠g y →
        (exteriorTarget (nativeExterior (code c))).probability (t,y) (preparedPhysical d)=0) :
    ¬∃ beta : (Ω c × NativeOutcome (code c)) → Qubit,
      ∀ h : History,beta (rawRecord N code c h)=qB h := by
  rintro ⟨beta,hf⟩
  have hp := raw_partner_factor_implies_actual_recognition N code c beta hf
  obtain ⟨a,_,hg⟩ := earlier_decoder_reduces (N c) (nativeExterior (code c)) beta hp
  exact hNo ⟨fun y=>beta (a,y),hg⟩

/-- A SAME-RAW-record split specifically changes the partner. Both finite
tagged record cells have strictly positive ACTUAL probability at d=false;
the individual real-seed points are not asserted to have positive measure. -/
theorem positive_same_raw_partner_split (c : C)
    (hNo : ¬∃ g : NativeOutcome (code c) → Qubit,
      ∀ (d : Bool) (t : Qubit) (y : NativeOutcome (code c)),t≠g y →
        (exteriorTarget (nativeExterior (code c))).probability (t,y) (preparedPhysical d)=0) :
    ∃ h₀ h₁ : History,rawRecord N code c h₀=rawRecord N code c h₁ ∧ qB h₀≠qB h₁ ∧
      0<(earlier (N c) (nativeExterior (code c))).probability
        (h₀.1,rawRecord N code c h₀) (preparedPhysical false) ∧
      0<(earlier (N c) (nativeExterior (code c))).probability
        (h₁.1,rawRecord N code c h₁) (preparedPhysical false) := by
  classical
  have hs : ∃ h₀ h₁ : History,rawRecord N code c h₀=rawRecord N code c h₁ ∧ qB h₀≠qB h₁ := by
    by_contra hn
    have hc : ∀ h₀ h₁ : History,rawRecord N code c h₀=rawRecord N code c h₁ → qB h₀=qB h₁ := by
      intro h₀ h₁ he
      exact Classical.byContradiction (fun hne=>hn ⟨h₀,h₁,he,hne⟩)
    obtain ⟨beta,hbeta⟩ := factor_through_carrier_of_fiber_constant
      SixBirdsBH.P3UniversalBornHistory.history_nonempty (rawRecord N code c) qB hc
    exact no_raw_partner_factor N code c hNo ⟨beta,fun h=>congrFun hbeta h⟩
  obtain ⟨h₀,h₁,he,hne⟩ := hs
  exact ⟨h₀,h₁,he,hne,
    SixBirdsBH.P3UniversalBornHistory.actual_record_positive (nativeInstrument N code) c false h₀,
    SixBirdsBH.P3UniversalBornHistory.actual_record_positive (nativeInstrument N code) c false h₁⟩

/-- Every FREE whole-record processor preserves the exhibited equality and
partner difference; the raw witnesses retain their actual positive cells. -/
theorem processed_partner_split {J : Type} (c : C)
    (hNo : ¬∃ g : NativeOutcome (code c) → Qubit,
      ∀ (d : Bool) (t : Qubit) (y : NativeOutcome (code c)),t≠g y →
        (exteriorTarget (nativeExterior (code c))).probability (t,y) (preparedPhysical d)=0)
    (f : (Ω c × NativeOutcome (code c)) → J) :
    ∃ h₀ h₁ : History,f (rawRecord N code c h₀)=f (rawRecord N code c h₁) ∧ qB h₀≠qB h₁ ∧
      0<(earlier (N c) (nativeExterior (code c))).probability
        (h₀.1,rawRecord N code c h₀) (preparedPhysical false) ∧
      0<(earlier (N c) (nativeExterior (code c))).probability
        (h₁.1,rawRecord N code c h₁) (preparedPhysical false) := by
  obtain ⟨h₀,h₁,he,hne,hp₀,hp₁⟩ := positive_same_raw_partner_split N code c hNo
  exact ⟨h₀,h₁,congrArg f he,hne,hp₀,hp₁⟩

/-- The native admitted class has a PARTNER-specific split at EVERY
processed record. Exterior status remains outside its constructor admission. -/
theorem every_admitted_partner_split {J : Type}
    (hNo : ∀ c : C,¬∃ g : NativeOutcome (code c) → Qubit,
      ∀ (d : Bool) (t : Qubit) (y : NativeOutcome (code c)),t≠g y →
        (exteriorTarget (nativeExterior (code c))).probability (t,y) (preparedPhysical d)=0)
    (j : History → J) (hj : Admitted N code j) :
    ∃ h₀ h₁ : History,j h₀=j h₁ ∧ qB h₀≠qB h₁ := by
  obtain ⟨c,f,rfl⟩ := hj
  obtain ⟨h₀,h₁,he,hne,_,_⟩ := processed_partner_split N code c (hNo c) f
  exact ⟨h₀,h₁,he,hne⟩

private theorem original_positive_of_tagged
    (c : C) (bit : Ω c → Bool)
    (hBell : ∀ b,(∑ a,if bit a=b then (∑ k,((N c).op a k)ᴴ*(N c).op a k) else 0)=
      binaryBellPOVM.effect b)
    (d : Bool) (b : Bool) (t : Qubit) (r : Ω c × NativeOutcome (code c))
    (hp : 0<(earlier (N c) (nativeExterior (code c))).probability ((b,t),r) (preparedPhysical d)) :
    0<(jointTarget (N c) (nativeExterior (code c))).probability (t,r) (preparedPhysical d) := by
  rcases r with ⟨a,y⟩
  unfold Instrument.probability at hp ⊢
  rw [SixBirdsBH.P3OperationalJointRecognition.sharp_tag_branch
    (N c) (nativeExterior (code c)) bit hBell] at hp
  by_cases hb : b=bit a
  · simpa only [if_pos hb] using hp
  · simp only [if_neg hb,Matrix.trace_zero,Complex.zero_re] at hp
    exact False.elim ((lt_irrefl 0) hp)

/-- Direct beta obligation on the ORIGINAL partner-FIRST source, with NO
binary tag inserted: one SAME whole raw record has positive probability at
BOTH target values, uniformly over BOTH d. Only the actual earlier-binary
calibration is assumed; whole alpha may depend on the entire exterior record.
No full coarse NO-output correctness or entropy constant is assumed/claimed. -/
theorem original_partner_positive_split (c : C)
    (hNo : ¬∃ g : NativeOutcome (code c) → Qubit,
      ∀ (d : Bool) (t : Qubit) (y : NativeOutcome (code c)),t≠g y →
        (exteriorTarget (nativeExterior (code c))).probability (t,y) (preparedPhysical d)=0)
    (alpha : (Ω c × NativeOutcome (code c)) → Bool)
    (hα : ∀ (b : Bool) (a : Ω c) (y : NativeOutcome (code c)),b≠alpha (a,y) →
      (SixBirdsBH.P3WholeBinaryRecognition.diagnostic (N c) (nativeExterior (code c))).probability
        (b,(a,y)) (preparedPhysical false)=0) :
    ∃ r : Ω c × NativeOutcome (code c),∀ d : Bool,
      0<(jointTarget (N c) (nativeExterior (code c))).probability (0,r) (preparedPhysical d) ∧
      0<(jointTarget (N c) (nativeExterior (code c))).probability (1,r) (preparedPhysical d) := by
  obtain ⟨bit,hBell⟩ := SixBirdsBH.P3WholeBinaryRecognition.whole_binary_recognition_forces_sharp_coarsening
    (N c) (nativeExterior (code c)) alpha hα
  obtain ⟨h₀,h₁,he,hne,_,_⟩ := positive_same_raw_partner_split N code c hNo
  suffices hs : ∃ (t₀ t₁ : Qubit) (r : Ω c × NativeOutcome (code c)),t₀≠t₁ ∧
      ∀ d : Bool,
        0<(jointTarget (N c) (nativeExterior (code c))).probability (t₀,r) (preparedPhysical d) ∧
        0<(jointTarget (N c) (nativeExterior (code c))).probability (t₁,r) (preparedPhysical d) by
    obtain ⟨t₀,t₁,r,ht,hp⟩ := hs
    fin_cases t₀ <;> fin_cases t₁
    · exact False.elim (ht rfl)
    · exact ⟨r,hp⟩
    · exact ⟨r,fun d=>⟨(hp d).2,(hp d).1⟩⟩
    · exact False.elim (ht rfl)
  refine ⟨h₀.1.2,h₁.1.2,rawRecord N code c h₀,hne,?_⟩
  intro d
  have hp₀ := SixBirdsBH.P3UniversalBornHistory.actual_record_positive
    (nativeInstrument N code) c d h₀
  have hp₁ := SixBirdsBH.P3UniversalBornHistory.actual_record_positive
    (nativeInstrument N code) c d h₁
  have hp₁' : 0<(earlier (N c) (nativeExterior (code c))).probability
      (h₁.1,rawRecord N code c h₀) (preparedPhysical d) := by
    rw [he]
    exact hp₁
  exact ⟨original_positive_of_tagged N code c bit hBell d h₀.1.1 h₀.1.2 _ hp₀,
    original_positive_of_tagged N code c bit hBell d h₁.1.1 h₁.1.2 _ hp₁'⟩

/- Scope: the split is partner-specific and positive on actual finite Born
cells; no lower entropy constant is asserted. Every processor maps the SAME
raw outcome to the SAME output, so unrestricted free whole-record handlers
do not evade it. N/code, ancillas, word, output selector, cap and D are those
given at c. Fixed-G and all original time/J_D class recognition require the
separate native/source adapters; no original wholesale status is promoted.
Only actual earlier-binary calibration licenses the uninserted-original
transport. No raw uninserted return is fabricated for failed calibration. -/
end SixBirdsBH.P3UniversalPartnerSplit
