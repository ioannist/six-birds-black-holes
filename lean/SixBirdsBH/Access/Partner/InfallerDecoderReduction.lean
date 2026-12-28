import SixBirdsBH.Access.Partner.InfallerRecognition
import SixBirdsBH.Recovery.ChannelReindex

/-! Canonical exterior decoder reduction. Author /root/control_memory_return.
Root checked the intended effect/product hypotheses and proof elaboration.
Direct decoder reduction for arbitrary complete exterior instruments. The
physical Bell/source factorization is an EXPLICIT premise, awaiting its
separate original-source proof. The SAME exterior native word/cap/output
selector is preserved; only the already-free classical handler changes.
MultiCode is the broader native language: the original fixed-G prefix/full-Z
subset still uses its existing coverage adapter, not an equality of classes.
The source is preparedPhysical, after tracing inaccessible E_F: no purified
E_F/reference factorization or preservation is asserted. Quantum outputs in
the branch identity below are only the retained PHYSICAL outputs. No
unmeasured-source marginal return on failing candidates is assumed. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3InfallerDecoderReduction
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory SixBirdsBH.P3InfallerRecognition

def targetInput (d : Bool) (t : Qubit) : CMatrix Quad Quad :=
  (partnerLuders.withReference BellOutcome).branch t (preparedPhysical d).matrix

/-- Actual unnormalized CD marginal of the actual target-FIRST branch. -/
def sigma (d : Bool) (t : Qubit) : CMatrix EarlyZOutcome EarlyZOutcome :=
  fun z w=>∑ b : BellOutcome,targetInput d t (b,z) (b,w)

def yesProjector : CMatrix Quad Quad :=
  bellPOVM.effect (0,0) ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome)

variable {O V Ω Y K L : Type*} [Fintype O] [DecidableEq O]
  [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
  [Fintype Y] [DecidableEq Y] [Fintype K] [Fintype L]

/-- Actual local N followed by the disjoint exterior E, retaining both records. -/
def joint (N : Instrument BellOutcome O Ω K) (E : Instrument EarlyZOutcome V Y L) :=
  (localLift N).comp (E.withReference O)
def jointTarget (N : Instrument BellOutcome O Ω K) (E : Instrument EarlyZOutcome V Y L) :=
  (partnerLuders.withReference BellOutcome).comp (joint N E)
def exteriorTarget (E : Instrument EarlyZOutcome V Y L) :=
  (partnerLuders.withReference BellOutcome).comp (E.withReference BellOutcome)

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

private theorem reference_branch_entry (E : Instrument EarlyZOutcome V Y L)
    (y : Y) (P : CMatrix Quad Quad) (b c : BellOutcome) (v w : V) :
    (E.withReference BellOutcome).branch y P (b,v) (c,w)=
      E.branch y (fun z u=>P (b,z) (c,u)) v w := by
  simp [Instrument.branch,Instrument.withReference,krausMap,Matrix.sum_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply,
    Matrix.one_apply,Fintype.sum_prod_type,apply_ite,ite_mul,mul_ite,Finset.sum_mul]

private theorem reference_trace (E : Instrument EarlyZOutcome V Y L)
    (y : Y) (P : CMatrix Quad Quad) :
    Matrix.trace ((E.withReference BellOutcome).branch y P)=
      Matrix.trace (E.branch y (fun z w=>∑ b : BellOutcome,P (b,z) (b,w))) := by
  change (∑ i : BellOutcome × V,(E.withReference BellOutcome).branch y P i i)=_
  rw [Fintype.sum_prod_type]
  simp_rw [reference_branch_entry]
  change (∑ b : BellOutcome,Matrix.trace (E.branch y (fun z w=>P (b,z) (b,w))))=_
  rw [← Matrix.trace_sum]
  congr 1
  unfold Instrument.branch
  rw [← krausMap_sum]
  rfl

theorem exterior_probability (E : Instrument EarlyZOutcome V Y L)
    (d : Bool) (t : Qubit) (y : Y) :
    (exteriorTarget E).probability (t,y) (preparedPhysical d)=
      (Matrix.trace (E.branch y (sigma d t))).re := by
  unfold Instrument.probability
  rw [exteriorTarget,Instrument.comp_branch,reference_trace]
  rfl

section BinaryInfaller
variable (N : Instrument BellOutcome O Ω K) (bit : Ω → Bool)
  (hBell : ∀ q,(∑ a,if bit a=q then (∑ k,(N.op a k)ᴴ*N.op a k) else 0)=binaryBellPOVM.effect q)

include hBell in
private theorem local_support (a : Ω) (k : K) :
    N.op a k=N.op a k*binaryBellPOVM.effect (bit a) :=
  instrument_sharp_coarse_right_support N bit binaryBellPOVM.effect
    (fun q=>(binaryBellPOVM.positive q).isHermitian.eq) binary_bell_projective hBell a k

include hBell in
/-- One positive YES outcome chosen from N alone, before d or exterior code. -/
theorem positive_yes_outcome : ∃ a : Ω,bit a=true ∧ 0<N.probability a (bellState (0,0)) := by
  have hex : ∃ a,0<N.probability a (bellState (0,0)) := by
    by_contra hn
    push_neg at hn
    have hs := Finset.sum_nonpos (s:=Finset.univ) (fun a _=>hn a)
    rw [N.probability_sum] at hs
    norm_num at hs
  obtain ⟨a,hp⟩ := hex
  refine ⟨a,?_,hp⟩
  by_contra hn
  have hf : bit a=false := by cases hb : bit a <;> simp_all
  have hzero (k : K) : N.op a k*(bellState (0,0)).matrix=0 := by
    rw [bellState_matrix]
    calc
      _=(N.op a k*(1-bellPOVM.effect (0,0)))*bellPOVM.effect (0,0) := by
        simpa only [hf,binaryBellPOVM,ite_false] using
          congrArg (fun P : CMatrix O BellOutcome=>P*bellPOVM.effect (0,0))
            (local_support N bit hBell a k)
      _=0 := by
        rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,bell_povm_projective,sub_self,Matrix.mul_zero]
  have hz : N.probability a (bellState (0,0))=0 := by
    simp only [Instrument.probability,Instrument.branch,krausMap,hzero,Matrix.zero_mul,
      Finset.sum_const_zero,Matrix.trace_zero,Complex.zero_re]
  exact (ne_of_gt hp) hz

variable
  (hproduct : ∀ (d : Bool) (t : Qubit),yesProjector*targetInput d t*yesProjector=
    (1/4:ℂ) • (bellPOVM.effect (0,0) ⊗ₖ sigma d t))

include hBell hproduct in
/-- Full quantum branch factorization; actual source product identity is the
explicit hproduct premise, not a field filled by a desired decoder conclusion. -/
theorem yes_joint_branch (E : Instrument EarlyZOutcome V Y L)
    (d : Bool) (t : Qubit) (a : Ω) (ha : bit a=true) (y : Y) :
    (jointTarget N E).branch (t,(a,y)) (preparedPhysical d).matrix=
      (1/4:ℂ) • (N.branch a (bellState (0,0)).matrix ⊗ₖ E.branch y (sigma d t)) := by
  rw [jointTarget,Instrument.comp_branch]
  change (joint N E).branch (a,y) (targetInput d t)=_
  have hs (k : K) : N.op a k=N.op a k*bellPOVM.effect (0,0) := by
    simpa only [ha,binaryBellPOVM,ite_true] using local_support N bit hBell a k
  have hP : yesProjectorᴴ=yesProjector := by
    simp only [yesProjector,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      (bellPOVM.positive ((0,0):BellOutcome)).isHermitian.eq]
  have hfix : yesProjector*(bellPOVM.effect (0,0) ⊗ₖ sigma d t)*yesProjector=
      bellPOVM.effect (0,0) ⊗ₖ sigma d t := by
    simp only [yesProjector,← Matrix.mul_kronecker_mul,bell_povm_projective,
      Matrix.one_mul,Matrix.mul_one]
  have hblock : yesProjector*targetInput d t*yesProjector=
      (1/4:ℂ) • (yesProjector*(bellPOVM.effect (0,0) ⊗ₖ sigma d t)*yesProjector) := by
    rw [hfix]
    exact hproduct d t
  have hk (p : K × L) :
      (joint N E).op (a,y) p*targetInput d t*((joint N E).op (a,y) p)ᴴ=
        (1/4:ℂ) • ((joint N E).op (a,y) p*
          (bellPOVM.effect (0,0) ⊗ₖ sigma d t)*((joint N E).op (a,y) p)ᴴ) := by
    have hr : (joint N E).op (a,y) p=(joint N E).op (a,y) p*yesProjector := by
      rw [joint_operator]
      change N.op a p.1 ⊗ₖ E.op y p.2=
        (N.op a p.1 ⊗ₖ E.op y p.2)*(bellPOVM.effect (0,0) ⊗ₖ 1)
      rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,← hs]
    exact kraus_block_return _ _ _ _ hP hr _ hblock
  calc
    _=(1/4:ℂ) • (joint N E).branch (a,y) (bellPOVM.effect (0,0) ⊗ₖ sigma d t) := by
      simp only [Instrument.branch,krausMap,hk,Finset.smul_sum]
    _=_ := by rw [joint_tensor_branch,bellState_matrix]

include hBell hproduct in
theorem yes_joint_probability (E : Instrument EarlyZOutcome V Y L)
    (d : Bool) (t : Qubit) (a : Ω) (ha : bit a=true) (y : Y) :
    (jointTarget N E).probability (t,(a,y)) (preparedPhysical d)=
      (N.probability a (bellState (0,0))/4)*
        (exteriorTarget E).probability (t,y) (preparedPhysical d) := by
  have hi : (Matrix.trace (N.branch a (bellState (0,0)).matrix)).im=0 :=
    ((Complex.le_def.mp (N.branch_positive a (bellState (0,0))).trace_nonneg).2).symm
  change (Matrix.trace ((jointTarget N E).branch (t,(a,y)) (preparedPhysical d).matrix)).re=_
  rw [yes_joint_branch N bit hBell hproduct E d t a ha y,Matrix.trace_smul,
    Matrix.trace_kronecker,exterior_probability]
  simp only [Complex.mul_re,hi,mul_zero,sub_zero,Instrument.probability]
  norm_num <;> simp only [hi,zero_mul,mul_zero,add_zero,sub_zero] <;> ring

include hBell hproduct in
/-- The same a0 and the same restricted handler precede ALL source inputs. -/
theorem joint_zeroerror_implies_exterior_zeroerror (E : Instrument EarlyZOutcome V Y L)
    (f : Ω × Y → Qubit)
    (hf : ∀ (d : Bool) (t : Qubit) (a : Ω) (y : Y),t≠f (a,y) →
      (jointTarget N E).probability (t,(a,y)) (preparedPhysical d)=0) :
    ∃ a₀ : Ω,bit a₀=true ∧ 0<N.probability a₀ (bellState (0,0)) ∧
      ∀ (d : Bool) (t : Qubit) (y : Y),t≠f (a₀,y) →
        (exteriorTarget E).probability (t,y) (preparedPhysical d)=0 := by
  obtain ⟨a,ha,hp⟩ := positive_yes_outcome N bit hBell
  refine ⟨a,ha,hp,?_⟩
  intro d t y hn
  have he := hf d t a y hn
  rw [yes_joint_probability N bit hBell hproduct E d t a ha y] at he
  exact (mul_eq_zero.mp he).resolve_left (ne_of_gt (div_pos hp (by norm_num)))

private theorem exterior_overlap (E : Instrument EarlyZOutcome V Y L) (d : Bool)
    (hno : ¬∃ g : Y → Qubit,∀ (t : Qubit) (y : Y),t≠g y →
      (exteriorTarget E).probability (t,y) (preparedPhysical d)=0) :
    ∃ y : Y,0<(exteriorTarget E).probability (0,y) (preparedPhysical d) ∧
      0<(exteriorTarget E).probability (1,y) (preparedPhysical d) := by
  by_contra hn
  apply hno
  refine ⟨fun y=>if 0<(exteriorTarget E).probability (0,y) (preparedPhysical d) then 0 else 1,?_⟩
  intro t y ht
  fin_cases t
  · by_cases hp : 0<(exteriorTarget E).probability (0,y) (preparedPhysical d)
    · simp [hp] at ht
    · exact le_antisymm (le_of_not_gt hp) ((exteriorTarget E).probability_nonnegative _ _)
  · by_cases hp : 0<(exteriorTarget E).probability (0,y) (preparedPhysical d)
    · have hq : ¬0<(exteriorTarget E).probability (1,y) (preparedPhysical d) :=
        fun h=>hn ⟨y,hp,h⟩
      exact le_antisymm (le_of_not_gt hq) ((exteriorTarget E).probability_nonnegative _ _)
    · simp [hp] at ht

include hBell hproduct in
/-- Direct same-WHOLE-record split from the exterior no-exact-decoder
condition. No marginal-return assumption on failing N/E candidates is used. -/
theorem joint_supported_split_of_exterior_no_decoder (E : Instrument EarlyZOutcome V Y L)
    (d : Bool)
    (hno : ¬∃ g : Y → Qubit,∀ (t : Qubit) (y : Y),t≠g y →
      (exteriorTarget E).probability (t,y) (preparedPhysical d)=0) :
    ∃ a : Ω,∃ y : Y,bit a=true ∧
      0<(jointTarget N E).probability (0,(a,y)) (preparedPhysical d) ∧
      0<(jointTarget N E).probability (1,(a,y)) (preparedPhysical d) := by
  obtain ⟨a,ha,hp⟩ := positive_yes_outcome N bit hBell
  obtain ⟨y,h0,h1⟩ := exterior_overlap E d hno
  refine ⟨a,y,ha,?_,?_⟩
  · rw [yes_joint_probability N bit hBell hproduct E d 0 a ha y]
    exact mul_pos (div_pos hp (by norm_num)) h0
  · rw [yes_joint_probability N bit hBell hproduct E d 1 a ha y]
    exact mul_pos (div_pos hp (by norm_num)) h1

end BinaryInfaller

/-- Literal existing native instrument, including fresh-zero preparation,
every raw program outcome, output selector, and the input's basis chart. -/
def nativeExterior {B : Type*} [Fintype B] {cap D : ℕ}
    (c : MultiCode Bool B cap D) :=
  (Instrument.ofChannel (reindexFamily twoBasisEquiv.symm)).comp
    (realizedProgram c.1.val c.2.1.val c.2.2.1)
abbrev NativeOutcome {B : Type*} [Fintype B] {cap D : ℕ}
    (c : MultiCode Bool B cap D) := Unit × ((Unit × MultiHistory c.2.1.val) × Unit)
def nativeHandler {B : Type*} [Fintype B] {cap D : ℕ}
    (c : MultiCode Bool B cap D) (y : NativeOutcome c) : B := c.2.2.2 y.2.1.2

/-- REAL same-code quantifier: c' has identical ancilla count, bounded word
and output selector, at the SAME cap/depth. Only its free handler changes. -/
theorem same_native_word_decoder_reduction
    (N : Instrument BellOutcome O Ω K) (bit : Ω → Bool)
    (hBell : ∀ q,(∑ a,if bit a=q then (∑ k,(N.op a k)ᴴ*N.op a k) else 0)=binaryBellPOVM.effect q)
    (hproduct : ∀ (d : Bool) (t : Qubit),yesProjector*targetInput d t*yesProjector=
      (1/4:ℂ) • (bellPOVM.effect (0,0) ⊗ₖ sigma d t))
    {B : Type*} [Fintype B] {cap D : ℕ} (c : MultiCode Bool B cap D)
    (f : Ω × NativeOutcome c → Qubit)
    (hf : ∀ (d : Bool) (t : Qubit) (a : Ω) (y : NativeOutcome c),t≠f (a,y) →
      (jointTarget N (nativeExterior c)).probability (t,(a,y)) (preparedPhysical d)=0) :
    ∃ a₀ : Ω,bit a₀=true ∧ 0<N.probability a₀ (bellState (0,0)) ∧
      ∃ c' : MultiCode Bool Qubit cap D,c'.1=c.1 ∧ HEq c'.2.1 c.2.1 ∧
        HEq c'.2.2.1 c.2.2.1 ∧ ∀ (d : Bool) (t : Qubit) (y : NativeOutcome c'),
          t≠nativeHandler c' y →
            (exteriorTarget (nativeExterior c')).probability (t,y) (preparedPhysical d)=0 := by
  obtain ⟨a,ha,hp,hg⟩ :=
    joint_zeroerror_implies_exterior_zeroerror N bit hBell hproduct (nativeExterior c) f hf
  let c' : MultiCode Bool Qubit cap D :=
    ⟨c.1,c.2.1,c.2.2.1,fun h=>f (a,((),(((),h),())))⟩
  refine ⟨a,ha,hp,c',rfl,HEq.rfl,HEq.rfl,?_⟩
  intro d t y hn
  rcases y with ⟨u,⟨⟨v,h⟩,w⟩⟩
  cases u
  cases v
  cases w
  exact hg d t ((),(((),h),())) hn

end SixBirdsBH.P3InfallerDecoderReduction
