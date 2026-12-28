import SixBirdsBH.Access.Partner.OriginalInfallerReturn
import SixBirdsBH.Access.Partner.OriginalNoSourceAdapter

/-! Canonical one-source whole-record binary recognition.
Author /root/control_memory_return; proof elaboration checked by Root.
The actual BINARY Bell measurement is performed FIRST, with no prior partner
measurement. Arbitrary complete rectangular AB-local N and CD-local E follow.
Correct recovery of its tag by a WHOLE-record alpha(a,y), on ONE original
source, earns a local sharp binary coarsening of N on ALL inputs. Neither a
local tag, desired partner failure, nor coarse output faithfulness is assumed.
The source has E_F traced. Original class/native recognition and all-time
coverage remain separate from these exact operational implications. -/
noncomputable section
set_option maxHeartbeats 4000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3WholeBinaryRecognition
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory SixBirdsBH.P3InfallerRecognition
open SixBirdsBH.P3InfallerDecoderReduction SixBirdsBH.P3OriginalNoSourceAdapter

def binaryPre : Instrument Quad Quad Bool Unit :=
  luders (leftPOVM (J:=EarlyZOutcome) binaryBellPOVM)
    (leftPOVM_projective binaryBellPOVM binary_bell_projective)

variable {O V Ω Y K L : Type*} [Fintype O] [DecidableEq O]
  [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
  [Fintype Y] [DecidableEq Y] [Fintype K] [Fintype L]

def diagnostic (N : Instrument BellOutcome O Ω K)
    (E : Instrument EarlyZOutcome V Y L) := binaryPre.comp (joint N E)

private theorem mixed_qubit : (maximallyMixed Qubit).matrix=
    (1/2:ℂ) • (1 : CMatrix Qubit Qubit) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [maximallyMixed,Matrix.diagonal_apply,Matrix.one_apply,
      Matrix.smul_apply,Qubit]

private theorem logical_local_expectation (H : CMatrix BellOutcome BellOutcome) :
    Matrix.trace ((H ⊗ₖ (1 : CMatrix Qubit Qubit))*logicalSource)=
      (1/4:ℂ)*Matrix.trace H := by
  simp [logicalSource,Matrix.trace,Matrix.mul_apply,Matrix.kronecker_apply,
    Matrix.one_apply,bell_density_entry,Fintype.sum_prod_type,
    Fin.sum_univ_succ,Qubit] <;> ring

/-- Faithful AB source marginal, derived from the actual original encoding,
for arbitrary complex H; no desired probability or source-law field. -/
theorem actual_local_expectation (d : Bool) (H : CMatrix BellOutcome BellOutcome) :
    Matrix.trace ((H ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))*
      (preparedPhysical d).matrix)=(1/4:ℂ)*Matrix.trace H := by
  rw [original_source_encoding]
  calc
    _=Matrix.trace (((H ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))*
        physicalEncoding d)*logicalSource*(physicalEncoding d)ᴴ) := by
      simp only [Matrix.mul_assoc]
    _=Matrix.trace ((physicalEncoding d*(H ⊗ₖ (1 : CMatrix Qubit Qubit)))*
        logicalSource*(physicalEncoding d)ᴴ) := by
          rw [local_operator_intertwine]
          simp only [physicalEncoding]
    _=Matrix.trace ((H ⊗ₖ (1 : CMatrix Qubit Qubit))*logicalSource) := by
      rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,
        physical_encoding_isometry,Matrix.one_mul]
    _=_ := logical_local_expectation H

private theorem binary_input_encoding (d : Bool) (b : Bool) :
    binaryPre.branch b (preparedPhysical d).matrix=
      physicalEncoding d*((binaryBellPOVM.effect b ⊗ₖ (1 : CMatrix Qubit Qubit))*
        logicalSource*(binaryBellPOVM.effect b ⊗ₖ (1 : CMatrix Qubit Qubit)))*
          (physicalEncoding d)ᴴ := by
  rw [binaryPre,luders_branch,original_source_encoding]
  have hi := local_operator_intertwine d (binaryBellPOVM.effect b)
  have hr := congrArg Matrix.conjTranspose hi
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,(binaryBellPOVM.positive b).isHermitian.eq] at hr
  change (binaryBellPOVM.effect b ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))*
    (physicalEncoding d*logicalSource*(physicalEncoding d)ᴴ)*
    (binaryBellPOVM.effect b ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))=_
  calc
    _=((binaryBellPOVM.effect b ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))*
        physicalEncoding d)*logicalSource*((physicalEncoding d)ᴴ*
          (binaryBellPOVM.effect b ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))) := by
      simp only [Matrix.mul_assoc]
    _=_ := by
      rw [hi,hr]
      simp only [physicalEncoding,Matrix.mul_assoc,
        Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

private theorem logical_yes :
    (bellPOVM.effect (0,0) ⊗ₖ (1 : CMatrix Qubit Qubit))*logicalSource*
      (bellPOVM.effect (0,0) ⊗ₖ (1 : CMatrix Qubit Qubit))=
        (1/8:ℂ) • (bellPOVM.effect (0,0) ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨e,f⟩,g⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    fin_cases f <;> fin_cases g <;>
    norm_num [logicalSource,bell_zero_effect,bell_density_entry,Matrix.mul_apply,
      Matrix.kronecker_apply,Matrix.one_apply,Matrix.smul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

private theorem actual_yes_input (d : Bool) :
    binaryPre.branch true (preparedPhysical d).matrix=
      (1/4:ℂ) • (bellPOVM.effect (0,0) ⊗ₖ
        (logicalEncoding d*(maximallyMixed Qubit).matrix*(logicalEncoding d)ᴴ)) := by
  rw [binary_input_encoding]
  change physicalEncoding d*
    ((bellPOVM.effect (0,0) ⊗ₖ (1 : CMatrix Qubit Qubit))*logicalSource*
      (bellPOVM.effect (0,0) ⊗ₖ (1 : CMatrix Qubit Qubit)))*
        (physicalEncoding d)ᴴ=_
  rw [logical_yes,mixed_qubit]
  simp only [physicalEncoding,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Matrix.mul_smul,Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    Matrix.kronecker_smul,smul_smul]
  congr 1
  ring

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

private theorem yes_probability (N : Instrument BellOutcome O Ω K)
    (E : Instrument EarlyZOutcome V Y L) (d : Bool) (a : Ω) (y : Y) :
    (diagnostic N E).probability (true,(a,y)) (preparedPhysical d)=
      (N.probability a (bellState (0,0))/4)*
        (pullEarly d E).probability y (maximallyMixed Qubit) := by
  have hs (c : ℂ) (P : CMatrix Quad Quad) :
      (joint N E).branch (a,y) (c • P)=c • (joint N E).branch (a,y) P := by
    simp only [Instrument.branch,krausMap,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
  have hi : (Matrix.trace (N.branch a (bellState (0,0)).matrix)).im=0 :=
    ((Complex.le_def.mp (N.branch_positive a (bellState (0,0))).trace_nonneg).2).symm
  rw [bellState_matrix] at hi
  unfold Instrument.probability
  rw [diagnostic,Instrument.comp_branch,actual_yes_input,hs,joint_tensor_branch,
    Matrix.trace_smul,Matrix.trace_kronecker]
  rw [pull_early_branch,bellState_matrix]
  norm_num [hi] <;> ring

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

private theorem faithful_early_zero (E : Instrument EarlyZOutcome V Y L)
    (d : Bool) (y : Y)
    (hp : (pullEarly d E).probability y (maximallyMixed Qubit)=0) :
    ∀ l,E.op y l*logicalEncoding d=0 := by
  have hz := (pullEarly d E).zero_probability_branch y (maximallyMixed Qubit) hp
  have he : (pullEarly d E).branch y (maximallyMixed Qubit).matrix=
      (1/2:ℂ) • (∑ l,(E.op y l*logicalEncoding d)*(E.op y l*logicalEncoding d)ᴴ) := by
    simp only [Instrument.branch,krausMap,pullEarly,mixed_qubit,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Finset.smul_sum]
  rw [he] at hz
  exact gram_sum_zero _ ((smul_eq_zero.mp hz).resolve_left (by norm_num))

private theorem zero_early_kills_diagnostic (N : Instrument BellOutcome O Ω K)
    (E : Instrument EarlyZOutcome V Y L) (d : Bool) (b : Bool) (a : Ω) (y : Y)
    (h : ∀ l,E.op y l*logicalEncoding d=0) :
    (diagnostic N E).probability (b,(a,y)) (preparedPhysical d)=0 := by
  have hop (k : K) (l : L) :
      (diagnostic N E).op (b,(a,y)) ((),(k,l))*physicalEncoding d=0 := by
    change ((joint N E).op (a,y) (k,l)*
      (binaryBellPOVM.effect b ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome)))*
        ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ logicalEncoding d)=0
    rw [joint_operator,← Matrix.mul_kronecker_mul,Matrix.mul_one,
      ← Matrix.mul_kronecker_mul,Matrix.mul_one,h,Matrix.kronecker_zero]
  have hb (k : K) (l : L) :
      (diagnostic N E).op (b,(a,y)) ((),(k,l))*
        (preparedPhysical d).matrix*((diagnostic N E).op (b,(a,y)) ((),(k,l)))ᴴ=0 := by
    rw [original_source_encoding]
    calc
      _=(((diagnostic N E).op (b,(a,y)) ((),(k,l))*physicalEncoding d)*logicalSource)*
          ((physicalEncoding d)ᴴ*((diagnostic N E).op (b,(a,y)) ((),(k,l)))ᴴ) := by
        simp only [Matrix.mul_assoc]
      _=0 := by rw [hop,Matrix.zero_mul,Matrix.zero_mul]
  simp only [Instrument.probability,Instrument.branch,krausMap,Fintype.sum_prod_type,
    Fintype.sum_unique,hb,Finset.sum_const_zero,Matrix.trace_zero,Complex.zero_re]

private theorem local_probability_gram (N : Instrument BellOutcome O Ω K)
    (d : Bool) (b : Bool) (a : Ω) :
    (binaryPre.comp (localLift N)).probability (b,a) (preparedPhysical d)=
      (1/4:ℝ)*(∑ k,(Matrix.trace ((N.op a k*binaryBellPOVM.effect b)*
        (N.op a k*binaryBellPOVM.effect b)ᴴ)).re) := by
  have hop (k : K) :
      (binaryPre.comp (localLift N)).op (b,a) ((),k)=
        (N.op a k*binaryBellPOVM.effect b) ⊗ₖ
          (1 : CMatrix EarlyZOutcome EarlyZOutcome) := by
    change (N.op a k ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))*
      (binaryBellPOVM.effect b ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))=_
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  have ht (A : CMatrix O BellOutcome) :
      Matrix.trace ((A ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))*
        (preparedPhysical d).matrix*(A ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))ᴴ)=
          (1/4:ℂ)*Matrix.trace (A*Aᴴ) := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,
      Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul,actual_local_expectation,
      Matrix.trace_mul_comm Aᴴ A]
  simp only [Instrument.probability,Instrument.branch,krausMap,Fintype.sum_prod_type,
    Fintype.sum_unique,hop,Matrix.trace_sum,Complex.re_sum,ht]
  simp [Complex.mul_re,Finset.mul_sum]

private theorem faithful_local_zero (N : Instrument BellOutcome O Ω K)
    (d : Bool) (b : Bool) (a : Ω)
    (hp : (binaryPre.comp (localLift N)).probability (b,a) (preparedPhysical d)=0) :
    ∀ k,N.op a k*binaryBellPOVM.effect b=0 := by
  rw [local_probability_gram] at hp
  have hs : (∑ k,(Matrix.trace ((N.op a k*binaryBellPOVM.effect b)*
      (N.op a k*binaryBellPOVM.effect b)ᴴ)).re)=0 := by linarith
  intro k
  have hPSD := Matrix.posSemidef_self_mul_conjTranspose (N.op a k*binaryBellPOVM.effect b)
  have hr := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _=>(Complex.le_def.mp
      (Matrix.posSemidef_self_mul_conjTranspose (N.op a j*binaryBellPOVM.effect b)).trace_nonneg).1)).mp
        hs k (Finset.mem_univ k)
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  apply Complex.ext
  · exact hr
  · exact ((Complex.le_def.mp hPSD.trace_nonneg).2).symm

private theorem no_local_zero_of_positive_yes
    (N : Instrument BellOutcome O Ω K) (E : Instrument EarlyZOutcome V Y L)
    (alpha : Ω × Y → Bool)
    (hα : ∀ (b : Bool) (a : Ω) (y : Y),b≠alpha (a,y) →
      (diagnostic N E).probability (b,(a,y)) (preparedPhysical false)=0)
    (a : Ω) (ha : 0<N.probability a (bellState (0,0))) :
    ∀ k,N.op a k*binaryBellPOVM.effect false=0 := by
  have hy (y : Y) : (diagnostic N E).probability (false,(a,y))
      (preparedPhysical false)=0 := by
    cases he : alpha (a,y) with
    | true => exact hα false a y (by simp [he])
    | false =>
      have hz := hα true a y (by simp [he])
      rw [yes_probability] at hz
      have hp := (mul_eq_zero.mp hz).resolve_left (ne_of_gt (div_pos ha (by norm_num)))
      exact zero_early_kills_diagnostic N E false false a y (faithful_early_zero E false y hp)
  have hp : (binaryPre.comp (localLift N)).probability (false,a) (preparedPhysical false)=0 := by
    have ht := (binaryPre.comp (localLift N)).comp_probability_first
      (E.withReference O) (preparedPhysical false) (false,a)
    have he (y : Y) : ((binaryPre.comp (localLift N)).comp (E.withReference O)).probability
        ((false,a),y) (preparedPhysical false)=
          (diagnostic N E).probability (false,(a,y)) (preparedPhysical false) := by
      simp only [Instrument.probability,Instrument.comp_branch,diagnostic,joint]
    simp_rw [he,hy] at ht
    simpa using ht.symm
  exact faithful_local_zero N false false a hp

private theorem yes_local_zero_of_zero (N : Instrument BellOutcome O Ω K) (a : Ω)
    (ha : N.probability a (bellState (0,0))=0) :
    ∀ k,N.op a k*binaryBellPOVM.effect true=0 := by
  have hz := N.zero_probability_branch a (bellState (0,0)) ha
  have he (k : K) :
      (N.op a k*bellPOVM.effect (0,0))*(N.op a k*bellPOVM.effect (0,0))ᴴ=
        N.op a k*bellPOVM.effect (0,0)*(N.op a k)ᴴ := by
    rw [Matrix.conjTranspose_mul,(bellPOVM.positive ((0,0):BellOutcome)).isHermitian.eq]
    calc
      _=N.op a k*(bellPOVM.effect (0,0)*bellPOVM.effect (0,0))*(N.op a k)ᴴ := by
        simp only [Matrix.mul_assoc]
      _=_ := by rw [bell_povm_projective]
  apply gram_sum_zero (fun k=>N.op a k*binaryBellPOVM.effect true)
  simpa only [binaryBellPOVM,ite_true,he,Instrument.branch,krausMap,bellState_matrix] using hz

private theorem binary_mul (b c : Bool) :
    binaryBellPOVM.effect b*binaryBellPOVM.effect c=
      if b=c then binaryBellPOVM.effect b else 0 := by
  cases b <;> cases c <;>
    simp [binaryBellPOVM,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_one,bell_povm_projective] <;> abel

/-- Calibration of the WHOLE alpha record on ONE original source earns an
all-input LOCAL bit, fixed by N alone. No local alpha premise is smuggled in. -/
theorem whole_binary_recognition_forces_sharp_coarsening
    (N : Instrument BellOutcome O Ω K) (E : Instrument EarlyZOutcome V Y L)
    (alpha : Ω × Y → Bool)
    (hα : ∀ (b : Bool) (a : Ω) (y : Y),b≠alpha (a,y) →
      (diagnostic N E).probability (b,(a,y)) (preparedPhysical false)=0) :
    ∃ bit : Ω → Bool,∀ b : Bool,
      (∑ a,if bit a=b then (∑ k,(N.op a k)ᴴ*N.op a k) else 0)=binaryBellPOVM.effect b := by
  classical
  let bit : Ω → Bool := fun a=>if 0<N.probability a (bellState (0,0)) then true else false
  have hs (a : Ω) (k : K) : N.op a k=N.op a k*binaryBellPOVM.effect (bit a) := by
    by_cases ha : 0<N.probability a (bellState (0,0))
    · have hz := no_local_zero_of_positive_yes N E alpha hα a ha k
      simp only [binaryBellPOVM,Bool.false_eq_true,ite_false,Matrix.mul_sub,Matrix.mul_one] at hz
      simpa only [bit,if_pos ha,binaryBellPOVM,ite_true] using sub_eq_zero.mp hz
    · have hp : N.probability a (bellState (0,0))=0 :=
        le_antisymm (le_of_not_gt ha) (N.probability_nonnegative _ _)
      have hz := yes_local_zero_of_zero N a hp k
      simp only [binaryBellPOVM,ite_true] at hz
      simp only [bit,if_neg ha,binaryBellPOVM,Bool.false_eq_true,ite_false,
        Matrix.mul_sub,Matrix.mul_one,hz,sub_zero]
  refine ⟨bit,?_⟩
  intro b
  let B := binaryBellPOVM.effect b
  have hB : Bᴴ=B := (binaryBellPOVM.positive b).isHermitian.eq
  have hcol (a : Ω) (k : K) : N.op a k*B=if bit a=b then N.op a k else 0 := by
    by_cases ha : bit a=b
    · rw [if_pos ha]
      simpa only [B,ha] using (hs a k).symm
    · rw [if_neg ha]
      calc
        _=(N.op a k*binaryBellPOVM.effect (bit a))*B := by rw [← hs a k]
        _=0 := by rw [Matrix.mul_assoc,binary_mul,if_neg ha,Matrix.mul_zero]
  have hgram (a : Ω) (k : K) : B*((N.op a k)ᴴ*N.op a k)*B=
      if bit a=b then (N.op a k)ᴴ*N.op a k else 0 := by
    calc
      _=(N.op a k*B)ᴴ*(N.op a k*B) := by
        rw [Matrix.conjTranspose_mul,hB]
        simp only [Matrix.mul_assoc]
      _=_ := by rw [hcol]; split_ifs <;> simp
  have ht := congrArg (fun P : CMatrix BellOutcome BellOutcome=>B*P*B) N.complete
  have hBB : B*B=B := binary_bell_projective b
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_one,hBB] at ht
  simp_rw [hgram] at ht
  simpa only [Finset.sum_ite_irrel,Finset.sum_const_zero] using ht

/-- Full-CQ/quantum branch return is earned for successful binary-tag
candidates. The BOTH-d conclusion has its corresponding BOTH-d premise. -/
theorem binary_catalog_recognition_iff_actual_branch_return
    (N : Instrument BellOutcome O Ω K) (E : Instrument EarlyZOutcome V Y L)
    (alpha : Ω × Y → Bool) :
    (∀ (d : Bool) (b : Bool) (a : Ω) (y : Y),b≠alpha (a,y) →
      (diagnostic N E).probability (b,(a,y)) (preparedPhysical d)=0) ↔
      ∀ (d : Bool) (b : Bool) (a : Ω) (y : Y),
        (diagnostic N E).branch (b,(a,y)) (preparedPhysical d).matrix=
          if b=alpha (a,y) then (joint N E).branch (a,y) (preparedPhysical d).matrix else 0 := by
  have h := SixBirdsBH.P9FinitePVMTargetFirst.target_first_catalog_iff
    (joint N E) (leftPOVM (J:=EarlyZOutcome) binaryBellPOVM)
    (leftPOVM_projective binaryBellPOVM binary_bell_projective) alpha
    (fun d : Bool=>preparedPhysical d)
  constructor
  · intro hp d b a y
    exact (h.mp (fun d b r hn=>hp d b r.1 r.2 hn)) d b (a,y)
  · intro hp d b a y hn
    exact (h.mpr (fun d b r=>hp d b r.1 r.2)) d b (a,y) hn

/-- Every CQ record block and physical matrix entry is retained in the
earned original-source return, including zero-probability records. -/
theorem binary_catalog_recorded_return
    (N : Instrument BellOutcome O Ω K) (E : Instrument EarlyZOutcome V Y L)
    (alpha : Ω × Y → Bool)
    (hα : ∀ (d : Bool) (b : Bool) (a : Ω) (y : Y),b≠alpha (a,y) →
      (diagnostic N E).probability (b,(a,y)) (preparedPhysical d)=0)
    (d : Bool) (b c : Bool) (r s : Ω × Y) (o p : O × V) :
    ((diagnostic N E).recorded.apply (preparedPhysical d)).matrix ((b,r),o) ((c,s),p)=
      if (b,r)=(c,s) then if b=alpha r then
        ((joint N E).recorded.apply (preparedPhysical d)).matrix (r,o) (s,p) else 0 else 0 := by
  exact SixBirdsBH.P9FinitePVMTargetFirst.target_first_recorded_entry
    (joint N E) (leftPOVM (J:=EarlyZOutcome) binaryBellPOVM)
    (leftPOVM_projective binaryBellPOVM binary_bell_projective) alpha (preparedPhysical d)
    (fun b r hn=>hα d b r.1 r.2 hn) b c r s o p

/-- The direct original native consequence: alpha can use the WHOLE record
on the binary-only calibration; beta uses the WHOLE ORIGINAL target-first
record. Derived hBell discharges the existing same-program reduction. -/
theorem whole_binary_same_native_word_decoder
    (N : Instrument BellOutcome O Ω K) {B : Type*} [Fintype B]
    {cap D : ℕ} (c : MultiCode Bool B cap D)
    (alpha : Ω × NativeOutcome c → Bool) (beta : Ω × NativeOutcome c → Qubit)
    (hα : ∀ (b : Bool) (a : Ω) (y : NativeOutcome c),b≠alpha (a,y) →
      (diagnostic N (nativeExterior c)).probability (b,(a,y)) (preparedPhysical false)=0)
    (hβ : ∀ (d : Bool) (t : Qubit) (a : Ω) (y : NativeOutcome c),t≠beta (a,y) →
      (jointTarget N (nativeExterior c)).probability (t,(a,y)) (preparedPhysical d)=0) :
    ∃ bit : Ω → Bool,∃ a₀ : Ω,bit a₀=true ∧
      0<N.probability a₀ (bellState (0,0)) ∧
      ∃ c' : MultiCode Bool Qubit cap D,c'.1=c.1 ∧ HEq c'.2.1 c.2.1 ∧
        HEq c'.2.2.1 c.2.2.1 ∧ ∀ (d : Bool) (t : Qubit) (y : NativeOutcome c'),
          t≠nativeHandler c' y →
            (exteriorTarget (nativeExterior c')).probability (t,y) (preparedPhysical d)=0 := by
  obtain ⟨bit,hBell⟩ := whole_binary_recognition_forces_sharp_coarsening
    N (nativeExterior c) alpha hα
  refine ⟨bit,?_⟩
  exact SixBirdsBH.P3OriginalInfallerReturn.actual_same_native_word_decoder N bit hBell c beta hβ

/- Self-review: unlike a later binary outcome with only matching source laws,
alpha recognizes the actual EARLIER binary sharp tag. The calibration has
no partner inserted and uses only d=false. Local bit(a) is E/alpha-independent
in the proof, while neither alpha nor beta is restricted to local records.
No admission rule is defined by partner success. Complete E and the actual
faithful source marginals are essential; incomplete postselection would not
justify removing y. Full original J_D, resource coverage beyond the existing
fixed-G/native adapters, common-H and all-time conclusions remain separate. -/
end SixBirdsBH.P3WholeBinaryRecognition
