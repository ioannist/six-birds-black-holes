import SixBirdsBH.Access.Partner.OriginalNoSourceAdapter
import SixBirdsBH.Access.Partner.NoBridge
import SixBirdsBH.Access.Partner.InfallerDecoderReduction

/-! Canonical source-restricted NO decoder reduction. Author /root/named_native_review.
Root checked the physical transport and proof elaboration.
Source-restricted FULL physical NO-output correctness at ONE original input.
No all-input binary-POVM correctness and no desired split are hypotheses.
The physical source has inaccessible E_F traced. The same physical exterior
instrument/code and one fixed handler work for BOTH original inputs.
Original JD/common-history and all-time recognition remain separate. -/
noncomputable section
set_option maxHeartbeats 4000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3SourceRestrictedDecoderReduction
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory SixBirdsBH.P3InfallerRecognition

variable {Ω K V Y L : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype K]
  [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y] [Fintype L]

def fine (N : Instrument BellOutcome BellOutcome Ω K) (a : Ω) : CMatrix SixBirdsBH.P3SourceRestrictedNoBridge.ABC SixBirdsBH.P3SourceRestrictedNoBridge.ABC :=
  krausMap (fun k => N.op a k ⊗ₖ (1 : CMatrix Qubit Qubit)) SixBirdsBH.P3SourceRestrictedNoBridge.source.matrix

def kappa (N : Instrument BellOutcome BellOutcome Ω K) (a : Ω) : ℝ :=
  (Matrix.trace (fine N a)).re

def physicalNo : CMatrix Quad Quad :=
  (binaryBellPOVM.effect false ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))*
    (preparedPhysical false).matrix*
      (binaryBellPOVM.effect false ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))

/-- Actual full quantum coarse output, not equality of Boolean probabilities. -/
def NoSourceCorrect (N : Instrument BellOutcome BellOutcome Ω K) (bit : Ω → Bool) : Prop :=
  (∑ a,if bit a=false then (localLift N).branch a (preparedPhysical false).matrix else 0)=physicalNo

private theorem logical_source_eq : SixBirdsBH.P3OriginalNoSourceAdapter.logicalSource=SixBirdsBH.P3SourceRestrictedNoBridge.source.matrix := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩
  simp [SixBirdsBH.P3OriginalNoSourceAdapter.logicalSource,SixBirdsBH.P3SourceRestrictedNoBridge.source,Density.reindex,Density.tensor,maximallyMixed,
    Matrix.diagonal_apply,Matrix.one_apply]

private theorem encoding_erase (d : Bool) (P : CMatrix SixBirdsBH.P3SourceRestrictedNoBridge.ABC SixBirdsBH.P3SourceRestrictedNoBridge.ABC) :
    (SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding d)ᴴ*(SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding d*P*(SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding d)ᴴ)*
      SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding d=P := by
  calc
    _=((SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding d)ᴴ*SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding d)*P*
      ((SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding d)ᴴ*SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding d) := by simp only [Matrix.mul_assoc]
    _=P := by rw [SixBirdsBH.P3OriginalNoSourceAdapter.physical_encoding_isometry,Matrix.one_mul,Matrix.mul_one]

private theorem kraus_encoding (d : Bool) (M : CMatrix BellOutcome BellOutcome) :
    (M ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))*(preparedPhysical d).matrix*
        (M ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))ᴴ=
      SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding d*
        ((M ⊗ₖ (1 : CMatrix Qubit Qubit))*SixBirdsBH.P3SourceRestrictedNoBridge.source.matrix*
          (M ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ)*(SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding d)ᴴ := by
  rw [SixBirdsBH.P3OriginalNoSourceAdapter.original_source_encoding,logical_source_eq]
  have hi := SixBirdsBH.P3OriginalNoSourceAdapter.local_operator_intertwine d M
  have hr := congrArg Matrix.conjTranspose hi
  simp only [Matrix.conjTranspose_mul] at hr
  calc
    _=((M ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))*SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding d)*
      SixBirdsBH.P3SourceRestrictedNoBridge.source.matrix*((SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding d)ᴴ*(M ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))ᴴ) := by simp only [Matrix.mul_assoc]
    _=(SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding d*(M ⊗ₖ (1 : CMatrix Qubit Qubit)))*SixBirdsBH.P3SourceRestrictedNoBridge.source.matrix*
      ((M ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ*(SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding d)ᴴ) := by
        rw [hi,hr]
        simp only [SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding]
    _=_ := by simp only [SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding,Matrix.mul_assoc]

theorem fine_encoding (N : Instrument BellOutcome BellOutcome Ω K) (d : Bool) (a : Ω) :
    (localLift N).branch a (preparedPhysical d).matrix=
      SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding d*fine N a*(SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding d)ᴴ := by
  simp only [Instrument.branch,krausMap,localLift,kraus_encoding,
    fine,Matrix.mul_sum,Matrix.sum_mul]

/-- The selected branch weight is the ACTUAL infaller outcome probability
for BOTH original inputs, even though the source contract used only false. -/
theorem physical_outcome_kappa (N : Instrument BellOutcome BellOutcome Ω K)
    (d : Bool) (a : Ω) :
    (localLift N).probability a (preparedPhysical d)=kappa N a := by
  unfold Instrument.probability
  rw [fine_encoding,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    SixBirdsBH.P3OriginalNoSourceAdapter.physical_encoding_isometry,Matrix.one_mul]
  rfl

private theorem no_projector_eq :
    SixBirdsBH.P3SourceRestrictedNoBridge.noProjector=binaryBellPOVM.effect false ⊗ₖ (1 : CMatrix Qubit Qubit) := by
  ext ⟨a,c⟩ ⟨b,d⟩
  by_cases hab : a=b <;> by_cases hcd : c=d <;>
    simp [SixBirdsBH.P3SourceRestrictedNoBridge.noProjector,binaryBellPOVM,bell_zero_effect,
      Matrix.sub_apply,Matrix.kronecker_apply,Matrix.one_apply,Prod.mk.injEq,hab,hcd,sub_mul]

private theorem physical_no_encoding :
    physicalNo=SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding false*SixBirdsBH.P3SourceRestrictedNoBridge.coarseNo*(SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding false)ᴴ := by
  have h := kraus_encoding false (binaryBellPOVM.effect false)
  have hh : (binaryBellPOVM.effect false)ᴴ=binaryBellPOVM.effect false :=
    (binaryBellPOVM.positive false).isHermitian.eq
  simpa only [physicalNo,SixBirdsBH.P3SourceRestrictedNoBridge.coarseNo,no_projector_eq,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,hh] using h

/-- The ONE-source contract earns the fixed logical coarse NO equality. -/
theorem logical_no_sum (N : Instrument BellOutcome BellOutcome Ω K) (bit : Ω → Bool)
    (hNo : NoSourceCorrect N bit) :
    (∑ a,if bit a=false then fine N a else 0)=SixBirdsBH.P3SourceRestrictedNoBridge.coarseNo := by
  have h := congrArg (fun P : CMatrix Quad Quad =>
    (SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding false)ᴴ*P*SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding false) hNo
  have hterm (a : Ω) :
      (SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding false)ᴴ*
        (if bit a=false then (localLift N).branch a (preparedPhysical false).matrix else 0)*
        SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding false=
      if bit a=false then fine N a else 0 := by
    by_cases ha : bit a=false
    · rw [if_pos ha,fine_encoding,encoding_erase,if_pos ha]
    · simp [ha]
  simp only [Matrix.mul_sum,Matrix.sum_mul] at h
  simpa only [hterm,physical_no_encoding,encoding_erase] using h

private theorem fine_positive (N : Instrument BellOutcome BellOutcome Ω K) (a : Ω) :
    (fine N a).PosSemidef := krausMap_positive _ _ SixBirdsBH.P3SourceRestrictedNoBridge.source.positive

private theorem fine_trace (N : Instrument BellOutcome BellOutcome Ω K) (a : Ω) :
    Matrix.trace (fine N a)=(kappa N a : ℂ) := by
  apply Complex.ext
  · rfl
  · have h := (Complex.le_def.mp (fine_positive N a).trace_nonneg).2
    simpa using h.symm

private theorem coarse_no_trace : Matrix.trace SixBirdsBH.P3SourceRestrictedNoBridge.coarseNo=3/4 := by
  rw [SixBirdsBH.P3SourceRestrictedNoBridge.coarseNo_gram,Matrix.trace_smul,Matrix.trace_mul_comm,SixBirdsBH.P3SourceRestrictedNoBridge.V0_gram,Matrix.trace_smul]
  norm_num [Matrix.trace,Matrix.one_apply,Fin.sum_univ_succ,Qubit]

private theorem no_residual_positive (N : Instrument BellOutcome BellOutcome Ω K)
    (bit : Ω → Bool) (hNo : NoSourceCorrect N bit) (a : Ω) (ha : bit a=false) :
    (SixBirdsBH.P3SourceRestrictedNoBridge.coarseNo-fine N a).PosSemidef := by
  have he : SixBirdsBH.P3SourceRestrictedNoBridge.coarseNo-fine N a=
      ∑ b ∈ Finset.univ.erase a,if bit b=false then fine N b else 0 := by
    rw [← logical_no_sum N bit hNo]
    have hs := Finset.sum_erase_add (s:=Finset.univ)
      (f:=fun b => if bit b=false then fine N b else 0) (Finset.mem_univ a)
    dsimp only at hs
    rw [if_pos ha] at hs
    rw [← hs]
    abel
  rw [he]
  exact Matrix.posSemidef_sum _ (fun b _ => by
    split_ifs
    · exact fine_positive N b
    · exact Matrix.PosSemidef.zero)

/-- One actual positive NO outcome is selected from N BEFORE both d and E. -/
theorem positive_no_outcome (N : Instrument BellOutcome BellOutcome Ω K)
    (bit : Ω → Bool) (hNo : NoSourceCorrect N bit) :
    ∃ a : Ω,bit a=false ∧ 0<kappa N a := by
  have ht : (∑ a,if bit a=false then kappa N a else 0)=3/4 := by
    have h := congrArg (fun P : CMatrix SixBirdsBH.P3SourceRestrictedNoBridge.ABC SixBirdsBH.P3SourceRestrictedNoBridge.ABC => (Matrix.trace P).re)
      (logical_no_sum N bit hNo)
    simpa [Matrix.trace_sum,coarse_no_trace,kappa,apply_ite] using h
  by_contra hn
  push_neg at hn
  have hs : (∑ a,if bit a=false then kappa N a else 0)≤0 :=
    Finset.sum_nonpos (fun a _ => by
      by_cases ha : bit a=false
      · rw [if_pos ha]
        exact hn a ha
      · simp [ha])
  rw [ht] at hs
  norm_num at hs

private def traceLocal {I : Type*} [Fintype I]
    (P : CMatrix (BellOutcome × I) (BellOutcome × I)) : CMatrix I I :=
  fun z w => ∑ ab : BellOutcome,P (ab,z) (ab,w)

private theorem trace_local_encoding {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (W : CMatrix J I)
    (P : CMatrix (BellOutcome × I) (BellOutcome × I)) :
    traceLocal (((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ W)*P*
      ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ W)ᴴ)=W*traceLocal P*Wᴴ := by
  have he (a b : BellOutcome) (z w : J) :
      (((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ W)*P*
        ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ W)ᴴ) (a,z) (b,w)=
      (W*(show CMatrix I I from fun u v=>P (a,u) (b,v))*Wᴴ) z w := by
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply,
      Matrix.one_apply,Fintype.sum_prod_type,apply_ite,ite_mul,mul_ite,Finset.sum_mul]
  have htrace : traceLocal P=∑ a : BellOutcome,(show CMatrix I I from fun u v=>P (a,u) (a,v)) := by
    ext u v
    simp [traceLocal,Matrix.sum_apply]
  ext z w
  change (∑ a : BellOutcome,_)=_
  simp_rw [he]
  rw [htrace]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply,Finset.sum_apply]

private theorem source_early : traceLocal SixBirdsBH.P3SourceRestrictedNoBridge.source.matrix=
    (1/2 : ℂ) • (1 : CMatrix Qubit Qubit) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [traceLocal,SixBirdsBH.P3SourceRestrictedNoBridge.source,Density.reindex,Density.tensor,maximallyMixed,
      Matrix.diagonal_apply,bell_density_entry,Matrix.one_apply,Matrix.smul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

/-- Actual physical early marginal domination, earned from NO source faithfulness. -/
theorem physical_early_domination (N : Instrument BellOutcome BellOutcome Ω K)
    (bit : Ω → Bool) (hNo : NoSourceCorrect N bit) (d : Bool) (a : Ω) (ha : bit a=false) :
    (traceLocal ((localLift N).branch a (preparedPhysical d).matrix)-
      ((2*kappa N a/3 : ℝ) : ℂ) • traceLocal (preparedPhysical d).matrix).PosSemidef := by
  have h := SixBirdsBH.P3SourceRestrictedNoBridge.fine_no_early_domination (fine N a) (fine_positive N a)
    (no_residual_positive N bit hNo a ha)
  rw [fine_trace] at h
  have hp := h.mul_mul_conjTranspose_same (SixBirdsBH.P3OriginalNoSourceAdapter.logicalEncoding d)
  rw [fine_encoding,SixBirdsBH.P3OriginalNoSourceAdapter.original_source_encoding,logical_source_eq]
  change (traceLocal (((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ SixBirdsBH.P3OriginalNoSourceAdapter.logicalEncoding d)*
      fine N a*((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ SixBirdsBH.P3OriginalNoSourceAdapter.logicalEncoding d)ᴴ)-
    ((2*kappa N a/3 : ℝ) : ℂ) • traceLocal
      (((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ SixBirdsBH.P3OriginalNoSourceAdapter.logicalEncoding d)*SixBirdsBH.P3SourceRestrictedNoBridge.source.matrix*
        ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ SixBirdsBH.P3OriginalNoSourceAdapter.logicalEncoding d)ᴴ)).PosSemidef
  rw [trace_local_encoding,trace_local_encoding,source_early]
  have hc : (((2*kappa N a/3 : ℝ) : ℂ)*(1/2:ℂ))=(kappa N a : ℂ)/3 := by
    push_cast
    ring
  simpa only [SixBirdsBH.P3SourceRestrictedNoBridge.traceAB,traceLocal,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,smul_smul,hc] using hp

private theorem commute_early {I : Type*} [Fintype I] [DecidableEq I]
    (M : CMatrix BellOutcome BellOutcome) (T : CMatrix I I) :
    (M ⊗ₖ (1 : CMatrix I I))*((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ T)=
      ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ T)*(M ⊗ₖ (1 : CMatrix I I)) := by
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp

private theorem local_target_branch (N : Instrument BellOutcome BellOutcome Ω K)
    (a : Ω) (d : Bool) (t : Qubit) :
    (localLift N).branch a (SixBirdsBH.P3InfallerDecoderReduction.targetInput d t)=
      globalTarget t*((localLift N).branch a (preparedPhysical d).matrix)*globalTarget t := by
  have ht : SixBirdsBH.P3InfallerDecoderReduction.targetInput d t=globalTarget t*(preparedPhysical d).matrix*globalTarget t := by
    rw [SixBirdsBH.P3InfallerDecoderReduction.targetInput,partnerLuders,reference_luders,luders_branch]
    rfl
  rw [ht]
  simp only [Instrument.branch,krausMap,localLift,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _=((N.op a k ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))*globalTarget t)*
      (preparedPhysical d).matrix*(globalTarget t*((N.op a k)ᴴ ⊗ₖ 1)) := by simp only [Matrix.mul_assoc]
    _=(globalTarget t*(N.op a k ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome)))*
      (preparedPhysical d).matrix*(((N.op a k)ᴴ ⊗ₖ 1)*globalTarget t) := by
      have hleft : (N.op a k ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))*globalTarget t=
          globalTarget t*(N.op a k ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome)) :=
        commute_early _ _
      have hright : globalTarget t*((N.op a k)ᴴ ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))=
          ((N.op a k)ᴴ ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))*globalTarget t :=
        (commute_early _ _).symm
      rw [hleft,hright]
    _=_ := by simp only [Matrix.mul_assoc]

private theorem reference_branch_entry {I : Type*} [Fintype I] [DecidableEq I]
    (E : Instrument I V Y L) (y : Y)
    (P : CMatrix (BellOutcome × I) (BellOutcome × I))
    (b c : BellOutcome) (v w : V) :
    (E.withReference BellOutcome).branch y P (b,v) (c,w)=
      E.branch y (fun z u=>P (b,z) (c,u)) v w := by
  simp [Instrument.branch,Instrument.withReference,krausMap,Matrix.sum_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply,
    Matrix.one_apply,Fintype.sum_prod_type,apply_ite,ite_mul,mul_ite,Finset.sum_mul]

private theorem reference_trace {I : Type*} [Fintype I] [DecidableEq I]
    (E : Instrument I V Y L) (y : Y)
    (P : CMatrix (BellOutcome × I) (BellOutcome × I)) :
    Matrix.trace ((E.withReference BellOutcome).branch y P)=Matrix.trace (E.branch y (traceLocal P)) := by
  change (∑ i : BellOutcome × V,(E.withReference BellOutcome).branch y P i i)=_
  rw [Fintype.sum_prod_type]
  simp_rw [reference_branch_entry]
  change (∑ b : BellOutcome,Matrix.trace (E.branch y (fun z w=>P (b,z) (b,w))))=_
  rw [← Matrix.trace_sum]
  congr 1
  unfold Instrument.branch
  rw [← krausMap_sum]
  rfl

private theorem target_marginal (P : CMatrix Quad Quad) (t : Qubit) :
    traceLocal (globalTarget t*P*globalTarget t)=
      partnerPOVM.effect t*traceLocal P*partnerPOVM.effect t := by
  have h := trace_local_encoding (partnerPOVM.effect t) P
  simpa only [globalTarget,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    (partnerPOVM.positive t).isHermitian.eq] using h

private theorem joint_probability (N : Instrument BellOutcome BellOutcome Ω K)
    (E : Instrument EarlyZOutcome V Y L) (d : Bool) (t : Qubit) (a : Ω) (y : Y) :
    (SixBirdsBH.P3InfallerDecoderReduction.jointTarget N E).probability (t,(a,y)) (preparedPhysical d)=
      (Matrix.trace (E.branch y (partnerPOVM.effect t*
        traceLocal ((localLift N).branch a (preparedPhysical d).matrix)*partnerPOVM.effect t))).re := by
  unfold Instrument.probability
  rw [SixBirdsBH.P3InfallerDecoderReduction.jointTarget,Instrument.comp_branch,
    SixBirdsBH.P3InfallerDecoderReduction.joint,Instrument.comp_branch]
  change (Matrix.trace ((E.withReference BellOutcome).branch y
    ((localLift N).branch a (SixBirdsBH.P3InfallerDecoderReduction.targetInput d t)))).re=_
  rw [local_target_branch,reference_trace,target_marginal]

private theorem exterior_probability (E : Instrument EarlyZOutcome V Y L)
    (d : Bool) (t : Qubit) (y : Y) :
    (SixBirdsBH.P3InfallerDecoderReduction.exteriorTarget E).probability (t,y) (preparedPhysical d)=
      (Matrix.trace (E.branch y (partnerPOVM.effect t*
        traceLocal (preparedPhysical d).matrix*partnerPOVM.effect t))).re := by
  unfold Instrument.probability
  rw [SixBirdsBH.P3InfallerDecoderReduction.exteriorTarget,Instrument.comp_branch]
  have ht : SixBirdsBH.P3InfallerDecoderReduction.targetInput d t=globalTarget t*(preparedPhysical d).matrix*globalTarget t := by
    rw [SixBirdsBH.P3InfallerDecoderReduction.targetInput,partnerLuders,reference_luders,luders_branch]
    rfl
  change (Matrix.trace ((E.withReference BellOutcome).branch y (SixBirdsBH.P3InfallerDecoderReduction.targetInput d t))).re=_
  rw [ht,reference_trace,target_marginal]

/-- All original inputs and arbitrary complete early instruments, with an
actual derived constant; no probability-domination field is supplied. -/
theorem no_joint_probability_lower_bound
    (N : Instrument BellOutcome BellOutcome Ω K) (bit : Ω → Bool)
    (hNo : NoSourceCorrect N bit) (E : Instrument EarlyZOutcome V Y L)
    (d : Bool) (t : Qubit) (a : Ω) (ha : bit a=false) (y : Y) :
    (2*kappa N a/3)*(SixBirdsBH.P3InfallerDecoderReduction.exteriorTarget E).probability (t,y) (preparedPhysical d)≤
      (SixBirdsBH.P3InfallerDecoderReduction.jointTarget N E).probability (t,(a,y)) (preparedPhysical d) := by
  have h := physical_early_domination N bit hNo d a ha
  have hc := h.mul_mul_conjTranspose_same (partnerPOVM.effect t)
  rw [(partnerPOVM.positive t).isHermitian.eq] at hc
  have hp := krausMap_positive (E.op y) _ hc
  have hr := (Complex.le_def.mp hp.trace_nonneg).1
  rw [joint_probability,exterior_probability]
  change 0≤(Matrix.trace (E.branch y _)).re at hr
  simp only [Instrument.branch,krausMap,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,Finset.sum_sub_distrib,← Finset.smul_sum,
    Matrix.trace_sub,Matrix.trace_smul,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,smul_eq_mul] at hr
  change 0≤(Matrix.trace (E.branch y (partnerPOVM.effect t*
      traceLocal ((localLift N).branch a (preparedPhysical d).matrix)*partnerPOVM.effect t))).re-
    (2*kappa N a/3)*(Matrix.trace (E.branch y (partnerPOVM.effect t*
      traceLocal (preparedPhysical d).matrix*partnerPOVM.effect t))).re at hr
  exact sub_nonneg.mp hr

/-- One positive NO outcome and one restricted handler, fixed before BOTH d. -/
theorem joint_zeroerror_implies_exterior_zeroerror
    (N : Instrument BellOutcome BellOutcome Ω K) (bit : Ω → Bool)
    (hNo : NoSourceCorrect N bit) (E : Instrument EarlyZOutcome V Y L)
    (f : Ω × Y → Qubit)
    (hf : ∀ (d : Bool) (t : Qubit) (a : Ω) (y : Y),t≠f (a,y) →
      (SixBirdsBH.P3InfallerDecoderReduction.jointTarget N E).probability (t,(a,y)) (preparedPhysical d)=0) :
    ∃ a₀ : Ω,bit a₀=false ∧ 0<kappa N a₀ ∧
      ∀ (d : Bool) (t : Qubit) (y : Y),t≠f (a₀,y) →
        (SixBirdsBH.P3InfallerDecoderReduction.exteriorTarget E).probability (t,y) (preparedPhysical d)=0 := by
  obtain ⟨a,ha,hk⟩ := positive_no_outcome N bit hNo
  refine ⟨a,ha,hk,?_⟩
  intro d t y hn
  have h := no_joint_probability_lower_bound N bit hNo E d t a ha y
  rw [hf d t a y hn] at h
  have hp := (SixBirdsBH.P3InfallerDecoderReduction.exteriorTarget E).probability_nonnegative (t,y) (preparedPhysical d)
  have hc : 0<2*kappa N a/3 := by positivity
  exact le_antisymm (by nlinarith) hp

/-- Literal old native code reuse: ancillas, word, selector, cap and depth
are identical. Only the existing unrestricted classical handler changes. -/
theorem same_native_word_decoder_reduction
    (N : Instrument BellOutcome BellOutcome Ω K) (bit : Ω → Bool)
    (hNo : NoSourceCorrect N bit) {B : Type*} [Fintype B] {cap D : ℕ}
    (c : MultiCode Bool B cap D) (f : Ω × SixBirdsBH.P3InfallerDecoderReduction.NativeOutcome c → Qubit)
    (hf : ∀ (d : Bool) (t : Qubit) (a : Ω) (y : SixBirdsBH.P3InfallerDecoderReduction.NativeOutcome c),t≠f (a,y) →
      (SixBirdsBH.P3InfallerDecoderReduction.jointTarget N (SixBirdsBH.P3InfallerDecoderReduction.nativeExterior c)).probability (t,(a,y)) (preparedPhysical d)=0) :
    ∃ a₀ : Ω,bit a₀=false ∧ 0<kappa N a₀ ∧
      ∃ c' : MultiCode Bool Qubit cap D,c'.1=c.1 ∧ HEq c'.2.1 c.2.1 ∧
        HEq c'.2.2.1 c.2.2.1 ∧ ∀ (d : Bool) (t : Qubit) (y : SixBirdsBH.P3InfallerDecoderReduction.NativeOutcome c'),
          t≠SixBirdsBH.P3InfallerDecoderReduction.nativeHandler c' y →
            (SixBirdsBH.P3InfallerDecoderReduction.exteriorTarget (SixBirdsBH.P3InfallerDecoderReduction.nativeExterior c')).probability (t,y) (preparedPhysical d)=0 := by
  obtain ⟨a,ha,hk,hg⟩ := joint_zeroerror_implies_exterior_zeroerror N bit hNo (SixBirdsBH.P3InfallerDecoderReduction.nativeExterior c) f hf
  let c' : MultiCode Bool Qubit cap D :=
    ⟨c.1,c.2.1,c.2.2.1,fun h=>f (a,((),(((),h),())))⟩
  refine ⟨a,ha,hk,c',rfl,HEq.rfl,HEq.rfl,?_⟩
  intro d t y hn
  rcases y with ⟨u,⟨⟨v,h⟩,w⟩⟩
  cases u
  cases v
  cases w
  exact hg d t ((),(((),h),())) hn

end SixBirdsBH.P3SourceRestrictedDecoderReduction
