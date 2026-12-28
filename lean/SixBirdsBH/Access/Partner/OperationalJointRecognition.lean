import SixBirdsBH.Access.Partner.WholeBinaryRecognition
import SixBirdsBH.Access.Partner.EarlierBinaryJointAccess

/-! Canonical equivalence of separate and joint operational recognition.
Author /root/control_memory_return; elaboration checked by Root.
For FIXED arbitrary complete local rectangular N and E, separate operational
binary-only and partner-only access is existentially equivalent to access to
the commuting joint earlier tags. All decoders may use the WHOLE raw record.
Forward binary calibration uses only original d=false; reverse earns both d.
Only the free binary decoder may change. N, E, their words and resources do not.
Coarse zero probabilities follow from zero source-square-root amplitudes;
NO false equality between a coarse Lüders branch and a sum of fine branches
is used. Original J_D/history/time identification is not supplied by this file. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3OperationalJointRecognition
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory SixBirdsBH.P3InfallerRecognition
open SixBirdsBH.P3InfallerDecoderReduction
open SixBirdsBH.P3EarlierBinaryJointAccess

private theorem gram_sum_zero {I J T : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype T] (A : T → CMatrix J I)
    (h : ∑ k,A k*(A k)ᴴ=0) : ∀ k,A k=0 := by
  have ht : (∑ k,Matrix.trace (A k*(A k)ᴴ))=0 := by
    rw [← Matrix.trace_sum,h,Matrix.trace_zero]
  intro k
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _=>(Matrix.posSemidef_self_mul_conjTranspose (A j)).trace_nonneg)).mp
      ht k (Finset.mem_univ k)

/-- Coarsening is performed on amplitudes before squaring. Vanishing of
every fine branch in a fiber kills the coarse branch, including cross terms. -/
private theorem coarse_zero_of_fine_zero
    {I J R T U K : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
    [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U] [Fintype K]
    (M : Instrument I J R K) (A : FinitePOVM I T) (F : FinitePOVM I U)
    (hA : ∀ t,A.effect t*A.effect t=A.effect t)
    (hF : ∀ u,F.effect u*F.effect u=F.effect u)
    {W : Type*} [Fintype W] (fiber : W → U) (t : T) (r : R) (ρ : Density I)
    (hsum : A.effect t=∑ w,F.effect (fiber w))
    (hp : ∀ w,((luders F hF).comp M).probability (fiber w,r) ρ=0) :
    ((luders A hA).comp M).probability (t,r) ρ=0 := by
  obtain ⟨B,hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp ρ.positive
  let S : CMatrix I I := Bᴴ
  have hρ : ρ.matrix=S*Sᴴ := by
    simpa only [S,Matrix.conjTranspose_conjTranspose] using hB
  have hgram (u : U) :
      ((luders F hF).comp M).branch (u,r) ρ.matrix=
        ∑ k,(M.op r k*F.effect u*S)*(M.op r k*F.effect u*S)ᴴ := by
    rw [Instrument.comp_branch,luders_branch]
    simp only [Instrument.branch,krausMap,hρ,Matrix.conjTranspose_mul,
      (F.positive u).isHermitian.eq,Matrix.mul_assoc]
  have hz (w : W) (k : K) : M.op r k*F.effect (fiber w)*S=0 := by
    apply gram_sum_zero (fun k=>M.op r k*F.effect (fiber w)*S)
    rw [← hgram]
    exact Instrument.zero_probability_branch _ _ ρ (hp w)
  have hc (k : K) : M.op r k*A.effect t*S=0 := by
    rw [hsum,Matrix.mul_sum,Matrix.sum_mul]
    simp only [hz,Finset.sum_const_zero]
  have hb : ((luders A hA).comp M).branch (t,r) ρ.matrix=
      ∑ k,(M.op r k*A.effect t*S)*(M.op r k*A.effect t*S)ᴴ := by
    rw [Instrument.comp_branch,luders_branch]
    simp only [Instrument.branch,krausMap,hρ,Matrix.conjTranspose_mul,
      (A.positive t).isHermitian.eq,Matrix.mul_assoc]
  simp only [Instrument.probability,hb,hc,Matrix.zero_mul,
    Finset.sum_const_zero,Matrix.trace_zero,Complex.zero_re]

private theorem binary_effect_sum (b : Bool) :
    (leftPOVM (J:=EarlyZOutcome) binaryBellPOVM).effect b=
      ∑ t : Qubit,tagsPOVM.effect (b,t) := by
  ext ⟨a,z⟩ ⟨c,w⟩
  have h := congrArg (fun P : CMatrix EarlyZOutcome EarlyZOutcome=>P z w) partnerPOVM.complete
  simp only [Matrix.sum_apply] at h
  change binaryBellPOVM.effect b a c*(1 : CMatrix EarlyZOutcome EarlyZOutcome) z w=
    ∑ t,binaryBellPOVM.effect b a c*partnerPOVM.effect t z w
  rw [← Finset.mul_sum,h]

private theorem partner_effect_sum (t : Qubit) :
    (referencePOVM (R:=BellOutcome) partnerPOVM).effect t=
      ∑ b : Bool,tagsPOVM.effect (b,t) := by
  ext ⟨a,z⟩ ⟨c,w⟩
  have h := congrArg (fun P : CMatrix BellOutcome BellOutcome=>P a c) binaryBellPOVM.complete
  simp only [Matrix.sum_apply] at h
  change (1 : CMatrix BellOutcome BellOutcome) a c*partnerPOVM.effect t z w=
    ∑ b,binaryBellPOVM.effect b a c*partnerPOVM.effect t z w
  rw [← Finset.sum_mul,h]

variable {O V Ω Y K L : Type*} [Fintype O] [DecidableEq O]
  [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
  [Fintype Y] [DecidableEq Y] [Fintype K] [Fintype L]

private theorem binary_mul (b c : Bool) :
    binaryBellPOVM.effect b*binaryBellPOVM.effect c=
      if b=c then binaryBellPOVM.effect b else 0 := by
  cases b <;> cases c <;>
    simp [binaryBellPOVM,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_one,bell_povm_projective] <;> abel

private theorem joint_operator (N : Instrument BellOutcome O Ω K)
    (E : Instrument EarlyZOutcome V Y L) (a : Ω) (y : Y) (k : K) (l : L) :
    (joint N E).op (a,y) (k,l)=N.op a k ⊗ₖ E.op y l := by
  change ((1 : CMatrix O O) ⊗ₖ E.op y l)*
    (N.op a k ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))=_
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

/-- Earned sharp coarsening makes the JOINT-tag branch the original
partner-only branch with the binary label attached, on ALL input matrices. -/
theorem sharp_tag_branch (N : Instrument BellOutcome O Ω K)
    (E : Instrument EarlyZOutcome V Y L) (bit : Ω → Bool)
    (hBell : ∀ b,(∑ a,if bit a=b then (∑ k,(N.op a k)ᴴ*N.op a k) else 0)=
      binaryBellPOVM.effect b)
    (b : Bool) (t : Qubit) (a : Ω) (y : Y) (P : CMatrix Quad Quad) :
    (earlier N E).branch ((b,t),(a,y)) P=
      if b=bit a then (jointTarget N E).branch (t,(a,y)) P else 0 := by
  have hs (k : K) : N.op a k=N.op a k*binaryBellPOVM.effect (bit a) :=
    instrument_sharp_coarse_right_support N bit binaryBellPOVM.effect
      (fun b=>(binaryBellPOVM.positive b).isHermitian.eq) binary_bell_projective hBell a k
  have hcol (k : K) : N.op a k*binaryBellPOVM.effect b=
      if b=bit a then N.op a k else 0 := by
    by_cases hb : b=bit a
    · rw [if_pos hb,hb,← hs]
    · rw [if_neg hb]
      calc
        _=(N.op a k*binaryBellPOVM.effect (bit a))*binaryBellPOVM.effect b := by rw [← hs]
        _=0 := by rw [Matrix.mul_assoc,binary_mul,if_neg (Ne.symm hb),Matrix.mul_zero]
  have hop (k : K) (l : L) :
      (earlier N E).op ((b,t),(a,y)) ((),(k,l))=
        if b=bit a then (jointTarget N E).op (t,(a,y)) ((),(k,l)) else 0 := by
    change ((joint N E).op (a,y) (k,l))*
      (binaryBellPOVM.effect b ⊗ₖ partnerPOVM.effect t)=_
    rw [joint_operator,← Matrix.mul_kronecker_mul,hcol]
    by_cases hb : b=bit a
    · rw [if_pos hb,if_pos hb]
      change N.op a k ⊗ₖ (E.op y l*partnerPOVM.effect t)=
        ((joint N E).op (a,y) (k,l))*
          ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ partnerPOVM.effect t)
      rw [joint_operator,← Matrix.mul_kronecker_mul,Matrix.mul_one]
    · simp [hb]
  by_cases hb : b=bit a
  · simp only [Instrument.branch,krausMap,Fintype.sum_prod_type,Fintype.sum_unique,
      hop,if_pos hb]
  · simp only [Instrument.branch,krausMap,Fintype.sum_prod_type,Fintype.sum_unique,
      hop,if_neg hb,Matrix.zero_mul,Finset.sum_const_zero]

/-- Separate access earns a local binary decoder for the JOINT experiment;
the original partner decoder beta and both physical instruments are preserved. -/
theorem separate_recognition_refines_to_joint
    (N : Instrument BellOutcome O Ω K) (E : Instrument EarlyZOutcome V Y L)
    (alpha : Ω × Y → Bool) (beta : Ω × Y → Qubit)
    (hα : ∀ (b : Bool) (a : Ω) (y : Y),b≠alpha (a,y) →
      (SixBirdsBH.P3WholeBinaryRecognition.diagnostic N E).probability
        (b,(a,y)) (preparedPhysical false)=0)
    (hβ : ∀ (d : Bool) (t : Qubit) (a : Ω) (y : Y),t≠beta (a,y) →
      (jointTarget N E).probability (t,(a,y)) (preparedPhysical d)=0) :
    ∃ bit : Ω → Bool,
      (∀ b,(∑ a,if bit a=b then (∑ k,(N.op a k)ᴴ*N.op a k) else 0)=binaryBellPOVM.effect b) ∧
      BinaryRecognized N E (fun r=>bit r.1) ∧ PartnerRecognized N E beta := by
  obtain ⟨bit,hBell⟩ := SixBirdsBH.P3WholeBinaryRecognition.whole_binary_recognition_forces_sharp_coarsening
    N E alpha hα
  refine ⟨bit,hBell,?_,?_⟩
  · intro d b t a y hn
    simp only at hn
    simp [Instrument.probability,sharp_tag_branch N E bit hBell,hn]
  · intro d b t a y hn
    by_cases hb : b=bit a
    · simpa only [Instrument.probability,sharp_tag_branch N E bit hBell,if_pos hb] using hβ d t a y hn
    · simp [Instrument.probability,sharp_tag_branch N E bit hBell,hb]

/-- Paired recovery implies both ORIGINAL coarse diagnostic recoveries with
the SAME decoders. Vanishing amplitudes, not added Born laws, pay this step. -/
theorem joint_recognition_implies_separate
    (N : Instrument BellOutcome O Ω K) (E : Instrument EarlyZOutcome V Y L)
    (alpha : Ω × Y → Bool) (beta : Ω × Y → Qubit)
    (hα : BinaryRecognized N E alpha) (hβ : PartnerRecognized N E beta) :
    (∀ (d : Bool) (b : Bool) (a : Ω) (y : Y),b≠alpha (a,y) →
      (SixBirdsBH.P3WholeBinaryRecognition.diagnostic N E).probability
        (b,(a,y)) (preparedPhysical d)=0) ∧
    (∀ (d : Bool) (t : Qubit) (a : Ω) (y : Y),t≠beta (a,y) →
      (jointTarget N E).probability (t,(a,y)) (preparedPhysical d)=0) := by
  constructor
  · intro d b a y hn
    exact coarse_zero_of_fine_zero (joint N E)
      (leftPOVM (J:=EarlyZOutcome) binaryBellPOVM) tagsPOVM
      (leftPOVM_projective binaryBellPOVM binary_bell_projective) tags_projective
      (fun t : Qubit=>(b,t)) b (a,y) (preparedPhysical d) (binary_effect_sum b)
      (fun t=>hα d b t a y hn)
  · intro d t a y hn
    have hp := coarse_zero_of_fine_zero (joint N E)
      (referencePOVM (R:=BellOutcome) partnerPOVM) tagsPOVM
      (reference_povm_projective partnerPOVM partner_projective) tags_projective
      (fun b : Bool=>(b,t)) t (a,y) (preparedPhysical d) (partner_effect_sum t)
      (fun b=>hβ d b t a y hn)
    simpa only [jointTarget,partnerLuders,reference_luders] using hp

/-- Exact existential equivalence of separate and simultaneous operational
access. Forward calibration uses ONE d; reverse returns BOTH d. Neither
whole-record alpha nor beta is assumed to be a function of N's outcome alone. -/
theorem operational_joint_recognition_iff
    (N : Instrument BellOutcome O Ω K) (E : Instrument EarlyZOutcome V Y L) :
    (∃ (alpha : Ω × Y → Bool) (beta : Ω × Y → Qubit),
      (∀ (b : Bool) (a : Ω) (y : Y),b≠alpha (a,y) →
        (SixBirdsBH.P3WholeBinaryRecognition.diagnostic N E).probability
          (b,(a,y)) (preparedPhysical false)=0) ∧
      (∀ (d : Bool) (t : Qubit) (a : Ω) (y : Y),t≠beta (a,y) →
        (jointTarget N E).probability (t,(a,y)) (preparedPhysical d)=0)) ↔
    (∃ (alpha' : Ω × Y → Bool) (beta' : Ω × Y → Qubit),
      BinaryRecognized N E alpha' ∧ PartnerRecognized N E beta') := by
  constructor
  · rintro ⟨alpha,beta,hα,hβ⟩
    obtain ⟨bit,_,ha,hb⟩ := separate_recognition_refines_to_joint N E alpha beta hα hβ
    exact ⟨fun r=>bit r.1,beta,ha,hb⟩
  · rintro ⟨alpha,beta,hα,hβ⟩
    obtain ⟨ha,hb⟩ := joint_recognition_implies_separate N E alpha beta hα hβ
    exact ⟨alpha,beta,ha false,hb⟩

/-- Actual uninserted original physical branch return is EARNED by separate
operational access. The tags may use a new free alpha'=bit(a); beta is kept. -/
theorem separate_recognition_actual_tagged_return
    (N : Instrument BellOutcome O Ω K) (E : Instrument EarlyZOutcome V Y L)
    (alpha : Ω × Y → Bool) (beta : Ω × Y → Qubit)
    (hα : ∀ (b : Bool) (a : Ω) (y : Y),b≠alpha (a,y) →
      (SixBirdsBH.P3WholeBinaryRecognition.diagnostic N E).probability
        (b,(a,y)) (preparedPhysical false)=0)
    (hβ : ∀ (d : Bool) (t : Qubit) (a : Ω) (y : Y),t≠beta (a,y) →
      (jointTarget N E).probability (t,(a,y)) (preparedPhysical d)=0) :
    ∃ bit : Ω → Bool,∀ (d : Bool) (b : Bool) (t : Qubit) (a : Ω) (y : Y),
      (earlier N E).branch ((b,t),(a,y)) (preparedPhysical d).matrix=
        if (b,t)=(bit a,beta (a,y)) then
          (joint N E).branch (a,y) (preparedPhysical d).matrix else 0 := by
  obtain ⟨bit,_,ha,hb⟩ := separate_recognition_refines_to_joint N E alpha beta hα hβ
  exact ⟨bit,(recognized_tags_iff_actual_branch_return N E (fun r=>bit r.1) beta).mp ⟨ha,hb⟩⟩

/- Self-review: the equivalence keeps N/E fixed and changes at most free
classical readout. Instantiating E with nativeExterior c preserves the exact
given native word, ancillas, selector, cap and depth; the existing decoder
reduction only replaces its free handler. This is a bridge among the THREE
actual calibration experiments, not a new premise identifying an original
common H, all declared J_D/time settings, E_F outputs, or quantum access.
Success earns the full branch return; failed candidates are not assigned a
fictional nondisturbing diagnostic. Source-only, no elaboration claim. -/
end SixBirdsBH.P3OperationalJointRecognition
