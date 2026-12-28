import SixBirdsBH.Access.Partner.EarlierBinaryJointAccess
import SixBirdsBH.Access.Partner.OriginalNoSourceAdapter

/-! Canonical actual original-source normalized joint-tag branches.
Author /root/control_memory_return; elaboration checked by Root.
The four normalized densities below are the ACTUAL joint binary/partner
PVM branches on the original physical source, divided by their earned Born
weights. The encoding is only a proof chart. All inaccessible E_F is traced.
The target removes the diary column phase, so these same densities return
the actual inserted-tag experiment on BOTH original diary inputs, for any
subsequent complete physical instrument. No target-forgotten raw return is
asserted for an unsuccessful/unrecognized original observation context. -/
noncomputable section
set_option maxHeartbeats 4000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3EarlierTagSource
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory SixBirdsBH.P3OriginalNoSourceAdapter
open SixBirdsBH.P3EarlierBinaryJointAccess

abbrev Tag := Bool × Qubit
abbrev tagInstrument : Instrument Quad Quad Tag Unit := luders tagsPOVM tags_projective

def weight (q : Tag) : ℝ := if q.1 then 1/8 else 3/8

theorem weight_pos (q : Tag) : 0<weight q := by
  rcases q with ⟨b,t⟩
  cases b <;> norm_num [weight]

theorem weight_total : (∑ q : Tag,weight q)=1 := by
  norm_num [weight,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_succ,Qubit]

def baseLaw : FiniteLaw Tag where
  mass := weight
  nonneg q := (weight_pos q).le
  total := weight_total

private def postAB (t : Qubit) (b : Bool) : CMatrix BellOutcome BellOutcome :=
  binaryBellPOVM.effect b*((1 : CMatrix Qubit Qubit) ⊗ₖ zPOVM.effect t)*
    binaryBellPOVM.effect b

private def eta (d : Bool) (t : Qubit) : CMatrix EarlyZOutcome EarlyZOutcome :=
  logicalEncoding d*zPOVM.effect t*(logicalEncoding d)ᴴ

private theorem logical_target (t : Qubit) :
    ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ zPOVM.effect t)*logicalSource*
      ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ zPOVM.effect t)=
        (1/4:ℂ) • (((1 : CMatrix Qubit Qubit) ⊗ₖ zPOVM.effect t) ⊗ₖ zPOVM.effect t) := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨e,f⟩,g⟩
  fin_cases t <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases e <;> fin_cases f <;> fin_cases g <;>
    norm_num [logicalSource,bell_density_entry,zPOVM,basisState,Density.pure,
      Matrix.vecMulVec,Matrix.mul_apply,Matrix.kronecker_apply,Matrix.one_apply,
      Matrix.smul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

private theorem logical_tag (b : Bool) (t : Qubit) :
    (binaryBellPOVM.effect b ⊗ₖ zPOVM.effect t)*logicalSource*
      (binaryBellPOVM.effect b ⊗ₖ zPOVM.effect t)=
        (1/4:ℂ) • (postAB t b ⊗ₖ zPOVM.effect t) := by
  have hl : binaryBellPOVM.effect b ⊗ₖ zPOVM.effect t=
      (binaryBellPOVM.effect b ⊗ₖ (1 : CMatrix Qubit Qubit))*
        ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ zPOVM.effect t) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  have hr : binaryBellPOVM.effect b ⊗ₖ zPOVM.effect t=
      ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ zPOVM.effect t)*
        (binaryBellPOVM.effect b ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  calc
    _=(binaryBellPOVM.effect b ⊗ₖ (1 : CMatrix Qubit Qubit))*
        (((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ zPOVM.effect t)*logicalSource*
          ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ zPOVM.effect t))*
        (binaryBellPOVM.effect b ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
      nth_rw 1 [hl]
      nth_rw 1 [hr]
      simp only [Matrix.mul_assoc]
    _=_ := by
      rw [logical_target]
      simp only [Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_kronecker_mul,
        Matrix.one_mul,Matrix.mul_one,postAB]

private theorem actual_tag_product (d : Bool) (q : Tag) :
    tagInstrument.branch q (preparedPhysical d).matrix=
      (1/4:ℂ) • (postAB q.2 q.1 ⊗ₖ eta d q.2) := by
  have hi : tagsPOVM.effect q*physicalEncoding d=
      physicalEncoding d*(binaryBellPOVM.effect q.1 ⊗ₖ zPOVM.effect q.2) := by
    change (binaryBellPOVM.effect q.1 ⊗ₖ partnerPOVM.effect q.2)*
      ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ logicalEncoding d)=
        ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ logicalEncoding d)*
          (binaryBellPOVM.effect q.1 ⊗ₖ zPOVM.effect q.2)
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      Matrix.mul_one,Matrix.one_mul,target_intertwine]
  have hr := congrArg Matrix.conjTranspose hi
  simp only [Matrix.conjTranspose_mul,(tagsPOVM.positive q).isHermitian.eq,
    Matrix.conjTranspose_kronecker,(binaryBellPOVM.positive q.1).isHermitian.eq,
    (zPOVM.positive q.2).isHermitian.eq] at hr
  rw [luders_branch,original_source_encoding]
  calc
    _=(tagsPOVM.effect q*physicalEncoding d)*logicalSource*
        ((physicalEncoding d)ᴴ*tagsPOVM.effect q) := by simp only [Matrix.mul_assoc]
    _=physicalEncoding d*
        ((binaryBellPOVM.effect q.1 ⊗ₖ zPOVM.effect q.2)*logicalSource*
          (binaryBellPOVM.effect q.1 ⊗ₖ zPOVM.effect q.2))*
        (physicalEncoding d)ᴴ := by rw [hi,hr]; simp only [Matrix.mul_assoc]
    _=_ := by
      rw [logical_tag]
      simp only [physicalEncoding,eta,Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one,Matrix.mul_smul,Matrix.smul_mul,
        ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

private theorem eta_entry (d : Bool) (t : Qubit) (z w : EarlyZOutcome) :
    eta d t z w=logicalEncoding d z t*star (logicalEncoding d w t) := by
  simp [eta,zPOVM,basisState,Density.pure,Matrix.vecMulVec,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Finset.sum_mul,apply_ite,ite_mul,mul_ite]

private theorem eta_independent (d : Bool) (t : Qubit) : eta d t=eta false t := by
  ext z w
  rw [eta_entry,eta_entry]
  cases d <;> fin_cases t <;> simp [logicalEncoding,diaryPhase]

private theorem eta_trace (d : Bool) (t : Qubit) : Matrix.trace (eta d t)=1 := by
  rw [eta,Matrix.trace_mul_comm,← Matrix.mul_assoc,logical_encoding_isometry,Matrix.one_mul]
  exact (basisState t).trace_one

private theorem post_trace (t : Qubit) (b : Bool) :
    Matrix.trace (postAB t b)=if b then (1/2:ℂ) else 3/2 := by
  fin_cases t <;> cases b <;>
    norm_num [postAB,binaryBellPOVM,bell_zero_effect,bell_density_entry,
      zPOVM,basisState,Density.pure,Matrix.vecMulVec,Matrix.trace,
      Matrix.mul_apply,Matrix.kronecker_apply,Matrix.one_apply,Matrix.sub_apply,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

private theorem actual_tag_trace (d : Bool) (q : Tag) :
    Matrix.trace (tagInstrument.branch q (preparedPhysical d).matrix)=(weight q:ℂ) := by
  rw [actual_tag_product,Matrix.trace_smul,Matrix.trace_kronecker,post_trace,eta_trace,mul_one]
  rcases q with ⟨b,t⟩
  cases b <;> norm_num [weight]

private theorem actual_tag_independent (d : Bool) (q : Tag) :
    tagInstrument.branch q (preparedPhysical d).matrix=
      tagInstrument.branch q (preparedPhysical false).matrix := by
  rw [actual_tag_product,actual_tag_product,eta_independent]

/-- The ACTUAL false-source branch divided by its strictly positive Born
weight; positivity and trace normalization are derived, not supplied fields. -/
def density (q : Tag) : Density Quad where
  matrix := ((weight q)⁻¹:ℝ) • tagInstrument.branch q (preparedPhysical false).matrix
  positive := (tagInstrument.branch_positive q (preparedPhysical false)).smul
    (inv_nonneg.mpr (weight_pos q).le)
  trace_one := by
    rw [Matrix.trace_smul,actual_tag_trace]
    rcases q with ⟨b,t⟩
    cases b <;> norm_num [weight,Complex.real_smul]

/-- BOTH original diary sources return the same fixed actual tagged density. -/
theorem branch_return (d : Bool) (q : Tag) :
    (luders tagsPOVM tags_projective).branch q (preparedPhysical d).matrix=
      (weight q:ℂ) • (density q).matrix := by
  change tagInstrument.branch q (preparedPhysical d).matrix=_
  rw [actual_tag_independent]
  rcases q with ⟨b,t⟩
  cases b <;> ext x y <;>
    norm_num [density,weight,Matrix.smul_apply,Complex.real_smul] <;> ring

/-- Actual Born return for ANY subsequent complete global physical
instrument. No local/product restriction is required after the earlier tags. -/
theorem probability_return {O R K : Type*} [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R] [Fintype K]
    (M : Instrument Quad O R K) (d : Bool) (q : Tag) (r : R) :
    ((luders tagsPOVM tags_projective).comp M).probability (q,r) (preparedPhysical d)=
      weight q*M.probability r (density q) := by
  have hs (c : ℂ) (P : CMatrix Quad Quad) : M.branch r (c • P)=c • M.branch r P := by
    simp only [Instrument.branch,krausMap,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
  unfold Instrument.probability
  rw [Instrument.comp_branch,branch_return,hs,Matrix.trace_smul]
  simp [Complex.mul_re]

/- Scope: baseLaw and density are fixed before the subsequent instrument,
native context and diary input. probability_return concerns the ACTUAL
inserted earlier-tag experiment. Successful uninserted contexts obtain their
separate full tagged return from the existing recognition criterion; no law
equality on arbitrary failed uninserted contexts is asserted. This is not
original J_D/all-time coverage, E_F purification return or a resource bill. -/
end SixBirdsBH.P3EarlierTagSource
