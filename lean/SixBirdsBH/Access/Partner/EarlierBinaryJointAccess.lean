import SixBirdsBH.Access.Partner.OriginalInfallerReturn

/-! Canonical earlier binary/partner joint-access diagnostic.
Author /root/control_memory_return; elaboration checked by Root.
The ACTUAL earlier binary Bell tag and partner tag are commuting sharp
measurements on AB and CD. N and E are arbitrary complete local instruments.
Both free decoders may use the WHOLE (a,y) record. No local bit(a), all-input
Bell coarsening or full coarse quantum-output correctness is assumed.
Successful recovery of BOTH earlier tags earns the original uninserted full
physical branch return. No nondisturbance is installed for failed candidates.
This exact joint-diagnostic recognition is not automatically recognition of
every originally declared native observer, nor a setting-independent history.
E_F is traced; only retained physical outputs are asserted. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3EarlierBinaryJointAccess
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory SixBirdsBH.P3InfallerRecognition
open SixBirdsBH.P3InfallerDecoderReduction

/-- Joint PVM of the actual declared binary Bell and actual partner readout. -/
def tagsPOVM : FinitePOVM Quad (Bool × Qubit) where
  effect q := binaryBellPOVM.effect q.1 ⊗ₖ partnerPOVM.effect q.2
  positive q := (binaryBellPOVM.positive q.1).kronecker (partnerPOVM.positive q.2)
  complete := by
    calc
      _=(∑ b : Bool,binaryBellPOVM.effect b) ⊗ₖ
          (∑ t : Qubit,partnerPOVM.effect t) := by
        ext ⟨a,z⟩ ⟨c,w⟩
        simp [Fintype.sum_prod_type,Matrix.sum_apply,Matrix.kronecker_apply,
          Finset.sum_mul,Finset.mul_sum] <;> ring
      _=1 := by rw [binaryBellPOVM.complete,partnerPOVM.complete,Matrix.one_kronecker_one]

theorem tags_projective (q : Bool × Qubit) :
    tagsPOVM.effect q*tagsPOVM.effect q=tagsPOVM.effect q := by
  change (binaryBellPOVM.effect q.1 ⊗ₖ partnerPOVM.effect q.2)*
    (binaryBellPOVM.effect q.1 ⊗ₖ partnerPOVM.effect q.2)=_
  rw [← Matrix.mul_kronecker_mul,binary_bell_projective,partner_projective]
  rfl

/-- This is the literal binary-FIRST experiment followed by the commuting
partner measurement; no four-Bell refinement replaces the binary NO branch. -/
theorem actual_binary_then_partner (b : Bool) (t : Qubit) (P : CMatrix Quad Quad) :
    ((luders (leftPOVM (J:=EarlyZOutcome) binaryBellPOVM)
      (leftPOVM_projective binaryBellPOVM binary_bell_projective)).comp
        (luders (rightPOVM (I:=BellOutcome) partnerPOVM)
          (rightPOVM_projective partnerPOVM partner_projective))).branch (b,t) P=
      (luders tagsPOVM tags_projective).branch (b,t) P := by
  simpa only [luders_branch,tagsPOVM] using
    disjoint_joint_branch binaryBellPOVM partnerPOVM binary_bell_projective
      partner_projective b t P

variable {O V Ω Y K L : Type*} [Fintype O] [DecidableEq O]
  [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
  [Fintype Y] [DecidableEq Y] [Fintype K] [Fintype L]

def earlier (N : Instrument BellOutcome O Ω K) (E : Instrument EarlyZOutcome V Y L) :=
  (luders tagsPOVM tags_projective).comp (joint N E)

/-- Recognition of the earlier binary observation, independently of any
partner decoder, failure statement or resource threshold. alpha may use y. -/
def BinaryRecognized (N : Instrument BellOutcome O Ω K)
    (E : Instrument EarlyZOutcome V Y L) (alpha : Ω × Y → Bool) : Prop :=
  ∀ (d : Bool) (b : Bool) (t : Qubit) (a : Ω) (y : Y),b≠alpha (a,y) →
    (earlier N E).probability ((b,t),(a,y)) (preparedPhysical d)=0

def PartnerRecognized (N : Instrument BellOutcome O Ω K)
    (E : Instrument EarlyZOutcome V Y L) (beta : Ω × Y → Qubit) : Prop :=
  ∀ (d : Bool) (b : Bool) (t : Qubit) (a : Ω) (y : Y),t≠beta (a,y) →
    (earlier N E).probability ((b,t),(a,y)) (preparedPhysical d)=0

private theorem yes_input (d : Bool) (t : Qubit) :
    (luders tagsPOVM tags_projective).branch (true,t) (preparedPhysical d).matrix=
      (1/4:ℂ) • (bellPOVM.effect (0,0) ⊗ₖ sigma d t) := by
  have ht : targetInput d t=globalTarget t*(preparedPhysical d).matrix*globalTarget t := by
    rw [targetInput,partnerLuders,reference_luders,luders_branch]
    rfl
  have hl : tagsPOVM.effect (true,t)=yesProjector*globalTarget t := by
    change bellPOVM.effect (0,0) ⊗ₖ partnerPOVM.effect t=
      (bellPOVM.effect (0,0) ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))*
        ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ partnerPOVM.effect t)
    rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  have hr : tagsPOVM.effect (true,t)=globalTarget t*yesProjector := by
    change bellPOVM.effect (0,0) ⊗ₖ partnerPOVM.effect t=
      ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ partnerPOVM.effect t)*
        (bellPOVM.effect (0,0) ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rw [luders_branch]
  calc
    _=(yesProjector*globalTarget t)*(preparedPhysical d).matrix*
        (globalTarget t*yesProjector) := by rw [← hl,← hr]
    _=yesProjector*targetInput d t*yesProjector := by rw [ht]; simp [Matrix.mul_assoc]
    _=_ := SixBirdsBH.P3OriginalInfallerReturn.actual_source_product d t

private theorem joint_operator (N : Instrument BellOutcome O Ω K)
    (E : Instrument EarlyZOutcome V Y L) (a : Ω) (y : Y) (k : K) (l : L) :
    (joint N E).op (a,y) (k,l)=N.op a k ⊗ₖ E.op y l := by
  change ((1 : CMatrix O O) ⊗ₖ E.op y l)*
    (N.op a k ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))=_
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

private theorem joint_tensor_branch (N : Instrument BellOutcome O Ω K)
    (E : Instrument EarlyZOutcome V Y L) (a : Ω) (y : Y)
    (P : CMatrix BellOutcome BellOutcome) (S : CMatrix EarlyZOutcome EarlyZOutcome) :
    (joint N E).branch (a,y) (P ⊗ₖ S)=N.branch a P ⊗ₖ E.branch y S := by
  simp only [Instrument.branch,krausMap,joint_operator,Fintype.sum_prod_type,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
  ext ⟨o,v⟩ ⟨p,w⟩
  simp only [Matrix.sum_apply,Matrix.kronecker_apply,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

/-- Actual YES branch for arbitrary N: the earlier PVM supplies the right
support; no measurement-correctness hypothesis about N supplies it. -/
theorem actual_yes_branch (N : Instrument BellOutcome O Ω K)
    (E : Instrument EarlyZOutcome V Y L) (d : Bool) (t : Qubit) (a : Ω) (y : Y) :
    (earlier N E).branch ((true,t),(a,y)) (preparedPhysical d).matrix=
      (1/4:ℂ) • (N.branch a (bellState (0,0)).matrix ⊗ₖ E.branch y (sigma d t)) := by
  rw [earlier,Instrument.comp_branch,yes_input]
  have hs (c : ℂ) (P : CMatrix Quad Quad) :
      (joint N E).branch (a,y) (c • P)=c • (joint N E).branch (a,y) P := by
    simp only [Instrument.branch,krausMap,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
  rw [hs,joint_tensor_branch,bellState_matrix]

theorem actual_yes_probability (N : Instrument BellOutcome O Ω K)
    (E : Instrument EarlyZOutcome V Y L) (d : Bool) (t : Qubit) (a : Ω) (y : Y) :
    (earlier N E).probability ((true,t),(a,y)) (preparedPhysical d)=
      (N.probability a (bellState (0,0))/4)*
        (exteriorTarget E).probability (t,y) (preparedPhysical d) := by
  have hi : (Matrix.trace (N.branch a (bellState (0,0)).matrix)).im=0 :=
    ((Complex.le_def.mp (N.branch_positive a (bellState (0,0))).trace_nonneg).2).symm
  change (Matrix.trace ((earlier N E).branch ((true,t),(a,y)) (preparedPhysical d).matrix)).re=_
  rw [actual_yes_branch,Matrix.trace_smul,Matrix.trace_kronecker,exterior_probability]
  simp only [Complex.mul_re,hi,mul_zero,sub_zero,Instrument.probability]
  norm_num <;> simp only [hi,zero_mul,mul_zero,add_zero,sub_zero] <;> ring

/-- Selected from N alone, before E, both diary inputs and either decoder. -/
theorem positive_outcome (N : Instrument BellOutcome O Ω K) :
    ∃ a : Ω,0<N.probability a (bellState (0,0)) := by
  by_contra hn
  push_neg at hn
  have hs := Finset.sum_nonpos (s:=Finset.univ) (fun a _=>hn a)
  rw [N.probability_sum] at hs
  norm_num at hs

/-- The partner part of joint access alone already forces the exterior
decoder. No restriction makes alpha or beta a function of N's outcome alone. -/
theorem earlier_decoder_reduces (N : Instrument BellOutcome O Ω K)
    (E : Instrument EarlyZOutcome V Y L) (beta : Ω × Y → Qubit)
    (hbeta : PartnerRecognized N E beta) :
    ∃ a₀ : Ω,0<N.probability a₀ (bellState (0,0)) ∧
      ∀ (d : Bool) (t : Qubit) (y : Y),t≠beta (a₀,y) →
        (exteriorTarget E).probability (t,y) (preparedPhysical d)=0 := by
  obtain ⟨a,ha⟩ := positive_outcome N
  refine ⟨a,ha,?_⟩
  intro d t y ht
  have h := hbeta d true t a y ht
  rw [actual_yes_probability] at h
  exact (mul_eq_zero.mp h).resolve_left (ne_of_gt (div_pos ha (by norm_num)))

/-- Direct whole-record joint-access obstruction at the SAME exterior
instrument, with catalog-uniform decoders and both original diary inputs. -/
theorem no_joint_access_of_no_exterior_decoder
    (N : Instrument BellOutcome O Ω K) (E : Instrument EarlyZOutcome V Y L)
    (hno : ¬∃ g : Y → Qubit,∀ (d : Bool) (t : Qubit) (y : Y),t≠g y →
      (exteriorTarget E).probability (t,y) (preparedPhysical d)=0) :
    ¬∃ (alpha : Ω × Y → Bool) (beta : Ω × Y → Qubit),
      BinaryRecognized N E alpha ∧ PartnerRecognized N E beta := by
  rintro ⟨alpha,beta,_,hb⟩
  obtain ⟨a,_,hg⟩ := earlier_decoder_reduces N E beta hb
  exact hno ⟨fun y=>beta (a,y),hg⟩

/-- Exact joint-tag recognition iff the full ORIGINAL uninserted physical
branch is returned with its unique pair of tags. This does not define the
native class by success, or assert this return on unsuccessful candidates. -/
theorem recognized_tags_iff_actual_branch_return
    (N : Instrument BellOutcome O Ω K) (E : Instrument EarlyZOutcome V Y L)
    (alpha : Ω × Y → Bool) (beta : Ω × Y → Qubit) :
    (BinaryRecognized N E alpha ∧ PartnerRecognized N E beta) ↔
      ∀ (d : Bool) (b : Bool) (t : Qubit) (a : Ω) (y : Y),
        (earlier N E).branch ((b,t),(a,y)) (preparedPhysical d).matrix=
          if (b,t)=(alpha (a,y),beta (a,y)) then
            (joint N E).branch (a,y) (preparedPhysical d).matrix else 0 := by
  have hc := SixBirdsBH.P9FinitePVMTargetFirst.target_first_catalog_iff
    (joint N E) tagsPOVM tags_projective
    (fun r : Ω × Y=>(alpha r,beta r)) (fun d : Bool=>preparedPhysical d)
  constructor
  · rintro ⟨ha,hb⟩
    have hp : ∀ (d : Bool) (q : Bool × Qubit) (r : Ω × Y),
        q≠(alpha r,beta r) →
          (earlier N E).probability (q,r) (preparedPhysical d)=0 := by
      rintro d ⟨b,t⟩ ⟨a,y⟩ hn
      by_cases h : b=alpha (a,y)
      · exact hb d b t a y (fun ht=>hn (Prod.ext h ht))
      · exact ha d b t a y h
    exact fun d b t a y=>(hc.mp hp) d (b,t) (a,y)
  · intro h
    have hp := hc.mpr (fun d q r=>h d q.1 q.2 r.1 r.2)
    constructor
    · intro d b t a y hn
      exact hp d (b,t) (a,y) (fun he=>hn (congrArg Prod.fst he))
    · intro d b t a y hn
      exact hp d (b,t) (a,y) (fun he=>hn (congrArg Prod.snd he))

/-- Literal native-code reduction: SAME ancillas, word, output selector,
cap and depth, changing only the already-unrestricted free handler. The
original fixed-G/full-Z subset still uses its existing coverage adapter. -/
theorem same_native_word_decoder_reduction
    (N : Instrument BellOutcome O Ω K) {B : Type*} [Fintype B]
    {cap D : ℕ} (c : MultiCode Bool B cap D)
    (beta : Ω × NativeOutcome c → Qubit)
    (hbeta : PartnerRecognized N (nativeExterior c) beta) :
    ∃ a₀ : Ω,0<N.probability a₀ (bellState (0,0)) ∧
      ∃ c' : MultiCode Bool Qubit cap D,c'.1=c.1 ∧ HEq c'.2.1 c.2.1 ∧
        HEq c'.2.2.1 c.2.2.1 ∧ ∀ (d : Bool) (t : Qubit) (y : NativeOutcome c'),
          t≠nativeHandler c' y →
            (exteriorTarget (nativeExterior c')).probability (t,y) (preparedPhysical d)=0 := by
  obtain ⟨a,ha,hg⟩ := earlier_decoder_reduces N (nativeExterior c) beta hbeta
  let c' : MultiCode Bool Qubit cap D :=
    ⟨c.1,c.2.1,c.2.2.1,fun h=>beta (a,((),(((),h),())))⟩
  refine ⟨a,ha,c',rfl,HEq.rfl,HEq.rfl,?_⟩
  intro d t y hn
  rcases y with ⟨u,⟨⟨v,h⟩,w⟩⟩
  cases u
  cases v
  cases w
  exact hg d t ((),(((),h),())) hn

/- Source self-review: the gain over the existing all-input N-bit theorem is
arbitrary N and an exterior-dependent whole-record alpha. Sharpness is paid
by the ACTUAL earlier binary/partner experiment. Its simultaneous successful
recovery earns raw-source return via the finite-PVM criterion above. A claim
about earlier binary recognition in a DIFFERENT experiment without partner
insertion needs its own bridge; it is not silently substituted here. No
common-H, full original J_D, all-time, entropy or gravity completion follows. -/
end SixBirdsBH.P3EarlierBinaryJointAccess
