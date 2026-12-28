import SixBirdsBH.Access.Partner.SourceRestrictedObserverModel

/-! Canonical physical core of the record-law counterexample.
Author /root/control_memory_return; proof elaboration checked by Root.
Outgoing B-Z FIRST, retaining r, then the ACTUAL binary Bell Lüders instrument.
All operators are fixed before d or the target. E_F is traced, as in the
canonical physical source. The target-first whole record recovers the partner
exactly, and forgetting the target returns the actual untargeted record.
The actual binary/target/G0 probabilities are computed; FULL coarse NO quantum
output correctness fails. Ideal-instrument record comparison is separate.
This refutes only an admission interpretation that
accepts these record-law returns; it is not a wholesale P3.F37 refutation or
an original native infaller synthesis/recognition theorem. -/
noncomputable section
set_option maxHeartbeats 4000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3RecordLawCounterexample
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory SixBirdsBH.P3InfallerRecognition
open SixBirdsBH.P3InfallerDecoderReduction

def outgoingEffect (r : Qubit) : CMatrix BellOutcome BellOutcome :=
  (1 : CMatrix Qubit Qubit) ⊗ₖ zPOVM.effect r
def observer : Instrument BellOutcome BellOutcome (Qubit × Bool) (Unit × Unit) :=
  (luders (rightPOVM (I:=Qubit) zPOVM)
    (rightPOVM_projective zPOVM zPOVM_projective)).comp
      (luders binaryBellPOVM binary_bell_projective)
def bit (a : Qubit × Bool) : Bool := a.2
def handler (a : Qubit × Bool) : Qubit := a.1
def postAB (r : Qubit) (b : Bool) : CMatrix BellOutcome BellOutcome :=
  binaryBellPOVM.effect b*outgoingEffect r*binaryBellPOVM.effect b
def eta (d : Bool) (r : Qubit) : CMatrix EarlyZOutcome EarlyZOutcome :=
  SixBirdsBH.P3OriginalNoSourceAdapter.logicalEncoding d*zPOVM.effect r*(SixBirdsBH.P3OriginalNoSourceAdapter.logicalEncoding d)ᴴ
def weight (b : Bool) : ℝ := if b then 1/8 else 3/8

theorem observer_operator (r : Qubit) (b : Bool) :
    observer.op (r,b) ((),())=binaryBellPOVM.effect b*outgoingEffect r := rfl

private theorem logical_fine (r : Qubit) (b : Bool) :
    SixBirdsBH.P3SourceRestrictedDecoderReduction.fine observer (r,b)=(1/4:ℂ) • (postAB r b ⊗ₖ zPOVM.effect r) := by
  have hZ : (outgoingEffect r)ᴴ=outgoingEffect r := by
    simp [outgoingEffect,Matrix.conjTranspose_kronecker,
      (zPOVM.positive r).isHermitian.eq]
  have hB : (binaryBellPOVM.effect b)ᴴ=binaryBellPOVM.effect b :=
    (binaryBellPOVM.positive b).isHermitian.eq
  have hm (M N : CMatrix BellOutcome BellOutcome) :
      (M*N) ⊗ₖ (1 : CMatrix Qubit Qubit)=
        (M ⊗ₖ (1 : CMatrix Qubit Qubit))*(N ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  have hp :
      (outgoingEffect r ⊗ₖ (1 : CMatrix Qubit Qubit))*
        SixBirdsBH.P3SourceRestrictedNoBridge.source.matrix*
        (outgoingEffect r ⊗ₖ (1 : CMatrix Qubit Qubit))=
          (1/4:ℂ) • (outgoingEffect r ⊗ₖ zPOVM.effect r) := by
    ext ⟨⟨a,c⟩,i⟩ ⟨⟨e,f⟩,j⟩
    fin_cases r <;> fin_cases a <;> fin_cases c <;> fin_cases i <;>
      fin_cases e <;> fin_cases f <;> fin_cases j <;>
      norm_num [outgoingEffect,SixBirdsBH.P3SourceRestrictedNoBridge.source,
        Density.reindex,Density.tensor,maximallyMixed,Matrix.diagonal_apply,
        bell_density_entry,zPOVM,basisState,Density.pure,Matrix.vecMulVec,
        Matrix.mul_apply,Matrix.kronecker_apply,Matrix.one_apply,Matrix.smul_apply,
        Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]
  simp only [SixBirdsBH.P3SourceRestrictedDecoderReduction.fine,krausMap,
    Fintype.sum_prod_type,Fintype.sum_unique]
  change (((binaryBellPOVM.effect b*outgoingEffect r) ⊗ₖ (1 : CMatrix Qubit Qubit))*
    SixBirdsBH.P3SourceRestrictedNoBridge.source.matrix*
      ((binaryBellPOVM.effect b*outgoingEffect r) ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ)=_
  simp only [Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Matrix.conjTranspose_mul,hZ,hB]
  calc
    _=(binaryBellPOVM.effect b ⊗ₖ (1 : CMatrix Qubit Qubit))*
        ((outgoingEffect r ⊗ₖ (1 : CMatrix Qubit Qubit))*
          SixBirdsBH.P3SourceRestrictedNoBridge.source.matrix*
          (outgoingEffect r ⊗ₖ (1 : CMatrix Qubit Qubit)))*
        (binaryBellPOVM.effect b ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
          simp only [hm,Matrix.mul_assoc]
    _=_ := by rw [hp]; simp [postAB,Matrix.mul_smul,Matrix.smul_mul,
      ← Matrix.mul_kronecker_mul,Matrix.mul_assoc]

private theorem post_trace (r : Qubit) (b : Bool) :
    Matrix.trace (postAB r b)=if b then (1/2:ℂ) else 3/2 := by
  fin_cases r <;> cases b <;>
    norm_num [postAB,outgoingEffect,binaryBellPOVM,bell_zero_effect,
      bell_density_entry,zPOVM,basisState,Density.pure,Matrix.vecMulVec,
      Matrix.trace,Matrix.mul_apply,Matrix.kronecker_apply,Matrix.one_apply,
      Matrix.sub_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

/-- Actual original physical output, for BOTH diary inputs. The encoding is
a proof chart, not a supplied physical operation or a hidden target oracle. -/
theorem actual_fine_product (d : Bool) (r : Qubit) (b : Bool) :
    (localLift observer).branch (r,b) (preparedPhysical d).matrix=
      (1/4:ℂ) • (postAB r b ⊗ₖ eta d r) := by
  rw [SixBirdsBH.P3SourceRestrictedDecoderReduction.fine_encoding,logical_fine]
  simp only [SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding,eta,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Matrix.mul_smul,Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

private theorem eta_target (d : Bool) (t r : Qubit) :
    partnerPOVM.effect t*eta d r*partnerPOVM.effect t=
      if t=r then eta d r else 0 := by
  have ht : (partnerPOVM.effect t)ᴴ=partnerPOVM.effect t :=
    (partnerPOVM.positive t).isHermitian.eq
  have hz : (zPOVM.effect t)ᴴ=zPOVM.effect t := (zPOVM.positive t).isHermitian.eq
  have hr := congrArg Matrix.conjTranspose (SixBirdsBH.P3OriginalNoSourceAdapter.target_intertwine d t)
  simp only [Matrix.conjTranspose_mul,ht,hz] at hr
  have hb : zPOVM.effect t*zPOVM.effect r*zPOVM.effect t=
      if t=r then zPOVM.effect r else 0 := by
    ext i j
    fin_cases t <;> fin_cases r <;> fin_cases i <;> fin_cases j <;>
      norm_num [zPOVM,basisState,Density.pure,Matrix.vecMulVec,
        Matrix.mul_apply,Fin.sum_univ_succ,Qubit]
  calc
    _=(partnerPOVM.effect t*SixBirdsBH.P3OriginalNoSourceAdapter.logicalEncoding d)*zPOVM.effect r*
        ((SixBirdsBH.P3OriginalNoSourceAdapter.logicalEncoding d)ᴴ*partnerPOVM.effect t) := by simp [eta,Matrix.mul_assoc]
    _=SixBirdsBH.P3OriginalNoSourceAdapter.logicalEncoding d*(zPOVM.effect t*zPOVM.effect r*zPOVM.effect t)*
        (SixBirdsBH.P3OriginalNoSourceAdapter.logicalEncoding d)ᴴ := by rw [SixBirdsBH.P3OriginalNoSourceAdapter.target_intertwine,hr]; simp [Matrix.mul_assoc]
    _=_ := by rw [hb]; split_ifs <;> simp [eta]

private theorem local_target (d : Bool) (t : Qubit) (a : Qubit × Bool) :
    (localLift observer).branch a (targetInput d t)=
      globalTarget t*((localLift observer).branch a (preparedPhysical d).matrix)*globalTarget t := by
  have ht : targetInput d t=globalTarget t*(preparedPhysical d).matrix*globalTarget t := by
    rw [targetInput,partnerLuders,reference_luders,luders_branch]
    rfl
  have hc (M : CMatrix BellOutcome BellOutcome) :
      (M ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))*globalTarget t=
        globalTarget t*(M ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome)) := by
    simp only [globalTarget,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  rw [ht]
  simp only [Instrument.branch,krausMap,localLift,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _=((observer.op a k ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))*globalTarget t)*
      (preparedPhysical d).matrix*(globalTarget t*((observer.op a k)ᴴ ⊗ₖ 1)) := by
        simp only [Matrix.mul_assoc]
    _=_ := by rw [hc,(hc ((observer.op a k)ᴴ)).symm]; simp only [Matrix.mul_assoc]

/-- Successful recovery is derived on the ACTUAL target-first source; it
also earns full physical target-forgetting return for this candidate. -/
theorem actual_target_local_branch (d : Bool) (t r : Qubit) (b : Bool) :
    (localLift observer).branch (r,b) (targetInput d t)=
      if t=r then (localLift observer).branch (r,b) (preparedPhysical d).matrix else 0 := by
  rw [local_target,actual_fine_product]
  simp only [globalTarget,Matrix.mul_smul,Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,eta_target]
  split_ifs <;> simp [actual_fine_product]

variable {V Y L : Type*} [Fintype V] [DecidableEq V]
  [Fintype Y] [DecidableEq Y] [Fintype L]

private theorem exterior_tensor (E : Instrument EarlyZOutcome V Y L)
    (y : Y) (P : CMatrix BellOutcome BellOutcome) (S : CMatrix EarlyZOutcome EarlyZOutcome) :
    (E.withReference BellOutcome).branch y (P ⊗ₖ S)=P ⊗ₖ E.branch y S := by
  simp only [Instrument.branch,krausMap,Instrument.withReference,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  ext ⟨a,z⟩ ⟨c,w⟩
  simp only [Matrix.sum_apply,Matrix.kronecker_apply,Finset.mul_sum]

theorem actual_joint_target_branch (E : Instrument EarlyZOutcome V Y L)
    (d : Bool) (t r : Qubit) (b : Bool) (y : Y) :
    (jointTarget observer E).branch (t,((r,b),y)) (preparedPhysical d).matrix=
      if t=r then (joint observer E).branch ((r,b),y) (preparedPhysical d).matrix else 0 := by
  rw [jointTarget,Instrument.comp_branch,joint,Instrument.comp_branch]
  change (E.withReference BellOutcome).branch y
    ((localLift observer).branch (r,b) (targetInput d t))=_
  rw [actual_target_local_branch]
  by_cases h : t=r
  · simp only [h,ite_true,joint,Instrument.comp_branch]
  · simp [h,Instrument.branch,krausMap]

theorem actual_whole_record_zeroerror (E : Instrument EarlyZOutcome V Y L)
    (d : Bool) (t : Qubit) (a : Qubit × Bool) (y : Y) (h : t≠handler a) :
    (jointTarget observer E).probability (t,(a,y)) (preparedPhysical d)=0 := by
  rcases a with ⟨r,b⟩
  simp only [handler] at h
  simp [Instrument.probability,actual_joint_target_branch,h]

theorem actual_forget_target_return (E : Instrument EarlyZOutcome V Y L)
    (d : Bool) (r : Qubit) (b : Bool) (y : Y) :
    (∑ t : Qubit,(jointTarget observer E).branch (t,((r,b),y)) (preparedPhysical d).matrix)=
      (joint observer E).branch ((r,b),y) (preparedPhysical d).matrix := by
  simp only [actual_joint_target_branch]
  fin_cases r <;> norm_num [Fin.sum_univ_succ,Qubit]

/-- The actual target/whole-record law, with arbitrary physical early E.
Summing r gives weight(b)*Born_E(eta_t). Comparison with a separately
named ideal binary experiment is not a conclusion of this lemma.
The target-forgotten law is actual, by actual_forget_target_return. -/
theorem actual_joint_probability (E : Instrument EarlyZOutcome V Y L)
    (d : Bool) (t r : Qubit) (b : Bool) (y : Y) :
    (jointTarget observer E).probability (t,((r,b),y)) (preparedPhysical d)=
      if t=r then weight b*(Matrix.trace (E.branch y (eta d r))).re else 0 := by
  simp only [Instrument.probability,actual_joint_target_branch]
  by_cases h : t=r
  · rw [if_pos h,if_pos h,joint,Instrument.comp_branch,actual_fine_product]
    have hs (P : CMatrix Quad Quad) :
        (E.withReference BellOutcome).branch y ((1/4:ℂ) • P)=
          (1/4:ℂ) • (E.withReference BellOutcome).branch y P := by
      simp [Instrument.branch,krausMap,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
    rw [hs,exterior_tensor,Matrix.trace_smul,Matrix.trace_kronecker,post_trace]
    cases b <;> norm_num [weight,Complex.mul_re] <;> ring
  · simp [h]

def fullEarlyZ : Instrument EarlyZOutcome EarlyZOutcome EarlyZOutcome Unit :=
  luders (basisPOVM EarlyZOutcome) basis_povm_projective

private theorem eta_Z (d : Bool) (r : Qubit) (z : EarlyZOutcome) :
    (Matrix.trace (fullEarlyZ.branch z (eta d r))).re=
      if z.1=z.2 then (1/2:ℝ) else 0 := by
  have hs : (starRingEnd ℂ) hadamardCoefficient=hadamardCoefficient := hadamardCoefficient_star
  have hh : hadamardCoefficient*hadamardCoefficient=(1/2:ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  rcases z with ⟨z,w⟩
  cases d <;> fin_cases r <;> fin_cases z <;> fin_cases w <;>
    norm_num [fullEarlyZ,luders_branch,basisPOVM,eta,SixBirdsBH.P3OriginalNoSourceAdapter.logicalEncoding,SixBirdsBH.P3OriginalNoSourceAdapter.diaryPhase,
      bellBasisUnitary,bellWord_matrix,SingleClifford.matrix,cxMatrix,
      zPOVM,basisState,Density.pure,Matrix.vecMulVec,Matrix.trace,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply,
      Matrix.one_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit,hs,hh] <;>
    ring_nf <;> norm_num [pow_two,hh]

/-- Literal empty-prefix full early-Z law: BOTH original d, actual binary
NO branch retained, whole preliminary r retained, and exact target T=r. -/
theorem actual_G0_law (d : Bool) (t r : Qubit) (b : Bool) (z : EarlyZOutcome) :
    (jointTarget observer fullEarlyZ).probability (t,((r,b),z)) (preparedPhysical d)=
      if t=r ∧ z.1=z.2 then (if b then (1/16:ℝ) else 3/16) else 0 := by
  rw [actual_joint_probability,eta_Z]
  by_cases h : t=r <;> by_cases hz : z.1=z.2 <;> cases b <;>
    norm_num [h,hz,weight]

/-- Computes this observer's coarse binary/target/full-Z law. The target
remains uniform and its binary YES probability is 1/4. An equality with a
separately named ideal binary instrument is not asserted by this theorem. -/
theorem actual_G0_binary_target_law (d : Bool) (t : Qubit) (b : Bool)
    (z : EarlyZOutcome) :
    (∑ r : Qubit,(jointTarget observer fullEarlyZ).probability
      (t,((r,b),z)) (preparedPhysical d))=
      if z.1=z.2 then (if b then (1/16:ℝ) else 3/16) else 0 := by
  simp only [actual_G0_law]
  fin_cases t <;> by_cases hz : z.1=z.2 <;>
    norm_num [hz,Fin.sum_univ_succ,Qubit]

/-- The untargeted WHOLE source record is the actual sequential experiment,
with no preliminary target performed or target value supplied to N. -/
theorem actual_G0_untargeted_law (d : Bool) (r : Qubit) (b : Bool)
    (z : EarlyZOutcome) :
    (joint observer fullEarlyZ).probability ((r,b),z) (preparedPhysical d)=
      if z.1=z.2 then (if b then (1/16:ℝ) else 3/16) else 0 := by
  have he : (jointTarget observer fullEarlyZ).probability (r,((r,b),z))
      (preparedPhysical d)=(joint observer fullEarlyZ).probability ((r,b),z)
        (preparedPhysical d) := by
    simp [Instrument.probability,actual_joint_target_branch]
  rw [← he,actual_G0_law]
  simp

/-- A concrete FULL physical NO-output mismatch. This is the coherence
that record-only/source-law admission fails to constrain. -/
theorem actual_NO_matrix_mismatch :
    (∑ a : Qubit × Bool,if bit a=false then
      (localLift observer).branch a (preparedPhysical false).matrix else 0)
        (((0,0),(0,0)):Quad) (((0,1),(0,0)):Quad)=0 ∧
    SixBirdsBH.P3SourceRestrictedDecoderReduction.physicalNo (((0,0),(0,0)):Quad) (((0,1),(0,0)):Quad)=(1/16:ℂ) := by
  constructor
  · simp only [Fintype.sum_prod_type,Fintype.sum_bool,bit,Bool.true_eq_false,ite_true,ite_false,
      add_zero,zero_add,Matrix.sum_apply,actual_fine_product,Matrix.smul_apply,
      Matrix.kronecker_apply]
    have hz (r : Qubit) : postAB r false ((0,0):BellOutcome) ((0,1):BellOutcome)=0 := by
      fin_cases r <;> norm_num [postAB,outgoingEffect,binaryBellPOVM,bell_zero_effect,
        bell_density_entry,zPOVM,basisState,Density.pure,Matrix.vecMulVec,
        Matrix.mul_apply,Matrix.kronecker_apply,Matrix.one_apply,Matrix.sub_apply,
        Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]
    simp [hz]
  · rw [SixBirdsBH.P3SourceRestrictedDecoderReduction.physicalNo,SixBirdsBH.P3OriginalNoSourceAdapter.original_source_encoding]
    have hs : (starRingEnd ℂ) hadamardCoefficient=hadamardCoefficient := hadamardCoefficient_star
    have hh : hadamardCoefficient*hadamardCoefficient=(1/2:ℂ) := by
      simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
    norm_num [SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding,SixBirdsBH.P3OriginalNoSourceAdapter.logicalSource,SixBirdsBH.P3OriginalNoSourceAdapter.logicalEncoding,SixBirdsBH.P3OriginalNoSourceAdapter.diaryPhase,
      binaryBellPOVM,bell_zero_effect,bell_density_entry,bellBasisUnitary,
      bellWord_matrix,SingleClifford.matrix,cxMatrix,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.one_apply,
      Matrix.sub_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit,hs,hh] <;>
      ring_nf <;> norm_num [pow_two,hh]

theorem not_no_source_correct : ¬SixBirdsBH.P3SourceRestrictedDecoderReduction.NoSourceCorrect observer bit := by
  intro h
  have he := congrArg (fun P : CMatrix Quad Quad=>
    P (((0,0),(0,0)):Quad) (((0,1),(0,0)):Quad)) h
  dsimp only at he
  have hm := actual_NO_matrix_mismatch
  change _=SixBirdsBH.P3SourceRestrictedDecoderReduction.physicalNo _ _ at he
  rw [hm.1,hm.2] at he
  norm_num at he

/- Self-review: actual_G0_law and actual_forget_target_return establish the
adverse result for record-law admission, including the joint target law and
retained preliminary outcome. They do not establish that this observer has
the SAME prescribed coarse quantum instrument: actual_NO_matrix_mismatch
proves it does not. The infaller is a genuine complete sequential instrument,
not a probability record with successful decoding assumed as a field.
No independently named ideal-binary comparison, conditioned-formation theorem,
explicit eight-history carrier or native-G0-code identification is exported.
Those remain separate mathematical/model or adapter obligations. No all-time,
full J_D, binary primitive synthesis, E_F output or whole original P3.F37
conclusion is claimed by this Source candidate. -/
end SixBirdsBH.P3RecordLawCounterexample
