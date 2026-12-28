import SixBirdsBH.Access.Partner.AllCapCode

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P74AllCapTargetFirst
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory SixBirdsBH.P74AllCapZero

/-- Actual fresh-preparation amplitudes, derived from the existing constructor. -/
theorem preparation_cell (a : ℕ) (z : Basis (AncillaWires Bool a)) (x : Basis Bool) :
    (ancillaPrepare (W:=Bool) a).op () z x=
      if oldBits a z=x ∧ freshBits a z=freshZero a then 1 else 0 := by
  cases a with
  | zero => simp [ancillaPrepare,isometryFamily,oldBits,freshBits,bitsChart,
      freshZero,Matrix.one_apply]
  | succ a => simp [ancillaPrepare,appendBasisFamily,oldBits,freshBits,
      bitsChart,freshZero,Prod.ext_iff] <;> split_ifs <;> aesop

theorem preparation_delta (a : ℕ) (z : Basis (AncillaWires Bool a)) (x : Basis Bool) :
    (ancillaPrepare (W:=Bool) a).op () z x=if z=appendZero a x then 1 else 0 := by
  rw [preparation_cell]
  have he : (oldBits a z=x ∧ freshBits a z=freshZero a) ↔ z=appendZero a x := by
    change ((bitsChart a z).1=x ∧ (bitsChart a z).2=freshZero a) ↔ _
    rw [←Prod.mk.injEq]
    exact (bitsChart a).apply_eq_iff_eq_symm_apply
  simp only [he]

/-- The only extra operation is the original physical/native CD basis chart. -/
def physicalAppend (a : ℕ) :=
  (reindexFamily twoBasisEquiv.symm).comp (ancillaPrepare (W:=Bool) a)

theorem physical_append_entry (a : ℕ) (z : Basis (AncillaWires Bool a)) (x : Qubit × Qubit) :
    (physicalAppend a).op ((),()) z x=(ancillaPrepare (W:=Bool) a).op () z (twoBasisEquiv.symm x) := by
  simp [physicalAppend,KrausFamily.comp,reindexFamily,traceFamily,attachUnit,
    Matrix.mul_apply,Prod.mk.injEq]

/-- Rectangular operator identity: outside the append-zero image the row is zero. -/
theorem rectangular_projector_factor (a : ℕ) (z : Basis (AncillaWires Bool a)) :
    (basisState z).matrix*(physicalAppend a).op ((),())=
      if freshBits a z=freshZero a then
        (physicalAppend a).op ((),())*(basisState (twoBasisEquiv (oldBits a z))).matrix else 0 := by
  by_cases hf : freshBits a z=freshZero a
  · have hz : appendZero a (oldBits a z)=z := by
      apply (bitsChart a).injective
      simp only [appendZero,Equiv.apply_symm_apply]
      exact Prod.ext rfl hf.symm
    have hr (x : Qubit × Qubit) : (physicalAppend a).op ((),()) z x=
        if twoBasisEquiv (oldBits a z)=x then 1 else 0 := by
      rw [physical_append_entry,preparation_cell]
      simp only [hf,and_true,Equiv.apply_eq_iff_eq_symm_apply]
    have hc (w : Basis (AncillaWires Bool a)) :
        (physicalAppend a).op ((),()) w (twoBasisEquiv (oldBits a z))=
          if w=z then 1 else 0 := by
      rw [physical_append_entry,Equiv.symm_apply_apply,preparation_delta,hz]
    rw [if_pos hf]
    ext w x
    by_cases hw : w=z
    · subst w
      by_cases hx : twoBasisEquiv (oldBits a z)=x
      · subst x
        simp [Matrix.mul_apply,basisState,Density.pure,Matrix.vecMulVec,hr,hc]
      · simp [Matrix.mul_apply,basisState,Density.pure,Matrix.vecMulVec,hr,hc,hx,Ne.symm hx]
    · by_cases hx : twoBasisEquiv (oldBits a z)=x
      · subst x
        simp [Matrix.mul_apply,basisState,Density.pure,Matrix.vecMulVec,hr,hc,hw,Ne.symm hw]
      · simp [Matrix.mul_apply,basisState,Density.pure,Matrix.vecMulVec,hr,hc,hw,Ne.symm hw,hx,Ne.symm hx]
  · have hr (x : Qubit × Qubit) : (physicalAppend a).op ((),()) z x=0 := by
      rw [physical_append_entry,preparation_cell]
      simp [hf]
    rw [if_neg hf]
    ext w x
    simp [Matrix.mul_apply,basisState,Density.pure,Matrix.vecMulVec,hr]

/-- A complete RECTANGULAR actual native context on the ORIGINAL physical input.
The target remains before this channel. No extended target PVM is installed. -/
def nativeContext (a : ℕ) :=
  (Instrument.ofChannel ((physicalAppend a).withReference BellOutcome)).comp
    (pairedZ bellPOVM bell_povm_projective (Basis (AncillaWires Bool a)))

theorem original_preparation_return (a : ℕ) (d : Bool) :
    (((physicalAppend a).withReference BellOutcome).apply (preparedPhysical d))=
      ((ancillaPrepare (W:=Bool) a).withReference BellOutcome).apply (originalNativeInput d) := by
  rw [physicalAppend,KrausFamily.comp_reference_apply,reindexFamily_reference]
  rfl

/-- The rectangular context is EXACTLY the same admitted all-cap native record law. -/
theorem native_context_code_return {B : Type*} [Fintype B] [DecidableEq B] {cap : ℕ}
    (c : AllCapJointCode B cap) (hc : c.gateDepth≤0) (d : Bool) :
    ((nativeContext c.a.val).outcomeLaw (preparedPhysical d)).push
      (fun r=>c.handler r.2)=allCapZeroLaw c hc d := by
  have hp (r : BellOutcome × Basis (AncillaWires Bool c.a.val)) :
      (nativeContext c.a.val).probability ((),r) (preparedPhysical d)=
        (pairedZ bellPOVM bell_povm_projective (Basis (AncillaWires Bool c.a.val))).probability r
          (((ancillaPrepare (W:=Bool) c.a.val).withReference BellOutcome).apply
            (originalNativeInput d)) := by
    rw [nativeContext,Instrument.leading_channel_probability,original_preparation_return]
  apply FiniteLaw.ext
  intro k
  change (∑ r : Unit × (BellOutcome × Basis (AncillaWires Bool c.a.val)),
    if c.handler r.2=k then (nativeContext c.a.val).probability r (preparedPhysical d) else 0)=
    ∑ r : BellOutcome × Basis (AncillaWires Bool c.a.val),if c.handler r=k then
      (pairedZ bellPOVM bell_povm_projective (Basis (AncillaWires Bool c.a.val))).probability r
        (((ancillaPrepare (W:=Bool) c.a.val).withReference BellOutcome).apply
          (originalNativeInput d)) else 0
  simp only [Fintype.sum_prod_type,Fintype.sum_unique,hp]

def targetNative (a : ℕ) :=
  (partnerLuders.withReference BellOutcome).comp (nativeContext a)

theorem native_operator_factor (a : ℕ) (b : BellOutcome)
    (z : Basis (AncillaWires Bool a)) :
    (nativeContext a).op ((),(b,z)) (((),()),((),()))=
      if freshBits a z=freshZero a then
        ((physicalAppend a).withReference BellOutcome).op ((),())*
          baseEffect b (twoBasisEquiv (oldBits a z)) else 0 := by
  change (((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ (basisState z).matrix)*
    (bellPOVM.effect b ⊗ₖ (1 : CMatrix (Basis (AncillaWires Bool a)) _)))*
    ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ (physicalAppend a).op ((),()))=_
  rw [←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    ←Matrix.mul_kronecker_mul,Matrix.mul_one,rectangular_projector_factor]
  by_cases hf : freshBits a z=freshZero a
  · rw [if_pos hf,if_pos hf]
    change bellPOVM.effect b ⊗ₖ
      ((physicalAppend a).op ((),())*(basisState (twoBasisEquiv (oldBits a z))).matrix)=
      ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ (physicalAppend a).op ((),()))*
        (bellPOVM.effect b ⊗ₖ (basisState (twoBasisEquiv (oldBits a z))).matrix)
    rw [←Matrix.mul_kronecker_mul,Matrix.one_mul]
  · simp [hf]

/-- RIGHT composition by the actual original target, before all fresh preparation. -/
theorem target_native_operator_factor (a : ℕ) (t : Qubit) (b : BellOutcome)
    (z : Basis (AncillaWires Bool a)) :
    (targetNative a).op (t,((),(b,z))) ((),(((),()),((),())))=
      if freshBits a z=freshZero a then
        ((physicalAppend a).withReference BellOutcome).op ((),())*
          targetFirst.op (t,(b,twoBasisEquiv (oldBits a z))) ((),((),())) else 0 := by
  change (nativeContext a).op ((),(b,z)) (((),()),((),()))*
    ((partnerLuders.withReference BellOutcome).op t ())=_
  rw [native_operator_factor]
  by_cases hf : freshBits a z=freshZero a
  · rw [if_pos hf,if_pos hf]
    change _=((physicalAppend a).withReference BellOutcome).op ((),())*
      (baseInstrument.op (b,twoBasisEquiv (oldBits a z)) ((),())*
        (partnerLuders.withReference BellOutcome).op t ())
    rw [actual_base_operator,Matrix.mul_assoc]
  · simp [hf]

/-- Every input MATRIX, not just a normalized density or a nonzero target branch. -/
theorem target_native_branch (a : ℕ) (t : Qubit) (b : BellOutcome)
    (z : Basis (AncillaWires Bool a)) (P : CMatrix Quad Quad) :
    (targetNative a).branch (t,((),(b,z))) P=
      if freshBits a z=freshZero a then
        krausMap ((physicalAppend a).withReference BellOutcome).op
          (targetFirst.branch (t,(b,twoBasisEquiv (oldBits a z))) P) else 0 := by
  have hn : (targetNative a).branch (t,((),(b,z))) P=
      (targetNative a).op (t,((),(b,z))) ((),(((),()),((),())))*P*
        ((targetNative a).op (t,((),(b,z))) ((),(((),()),((),()))))ᴴ := by
    simp only [Instrument.branch,krausMap,Fintype.sum_prod_type,Fintype.sum_unique]
  have ho : targetFirst.branch (t,(b,twoBasisEquiv (oldBits a z))) P=
      targetFirst.op (t,(b,twoBasisEquiv (oldBits a z))) ((),((),()))*P*
        (targetFirst.op (t,(b,twoBasisEquiv (oldBits a z))) ((),((),())))ᴴ := by
    simp only [Instrument.branch,krausMap,Fintype.sum_prod_type,Fintype.sum_unique]
  rw [hn,target_native_operator_factor,ho]
  by_cases hf : freshBits a z=freshZero a <;>
    simp only [hf,if_true,if_false,krausMap,Fintype.sum_prod_type,Fintype.sum_unique,
      Matrix.conjTranspose_mul,Matrix.mul_assoc,Matrix.zero_mul,Matrix.conjTranspose_zero,
      Matrix.mul_zero]

theorem target_native_probability (a : ℕ) (t : Qubit) (b : BellOutcome)
    (z : Basis (AncillaWires Bool a)) (ρ : Density Quad) :
    (targetNative a).probability (t,((),(b,z))) ρ=
      if freshBits a z=freshZero a then
        targetFirst.probability (t,(b,twoBasisEquiv (oldBits a z))) ρ else 0 := by
  rw [Instrument.probability,target_native_branch]
  by_cases hf : freshBits a z=freshZero a
  · rw [if_pos hf,if_pos hf,trace_krausMap _ ((physicalAppend a).withReference BellOutcome).complete]
    rfl
  · simp [hf]

/-- Actual pointwise joint source law, not an inference from a native marginal. -/
theorem original_target_first_pointwise (a : ℕ) (d : Bool) (t : Qubit) (b : BellOutcome)
    (z : Basis (AncillaWires Bool a)) :
    (targetNative a).probability (t,((),(b,z))) (preparedPhysical d)=
      if freshBits a z=freshZero a then
        (actualHistoryLaw d).mass (t,(b,twoBasisEquiv (oldBits a z))) else 0 :=
  target_native_probability a t b z (preparedPhysical d)

def sharedRaw (a : ℕ) : BellOutcome × Basis (AncillaWires Bool a) :=
  ((0,0),appendZero a (twoBasisEquiv.symm (0,0)))

theorem same_raw_both_targets_positive (a : ℕ) (d : Bool) (t : Qubit) :
    (targetNative a).probability (t,((),sharedRaw a)) (preparedPhysical d)=1/16 := by
  rw [original_target_first_pointwise]
  simp [sharedRaw,oldBits,freshBits,appendZero,actual_history_mass]

/-- One fixed wholehandler and decoder precede BOTH catalog labels.
All actual native contexts remain admitted; zeroerror is the failed success test. -/
theorem zeroerror_failure {B : Type*} (a : ℕ)
    (f : (BellOutcome × Basis (AncillaWires Bool a)) → B) (decode : B → Qubit) :
    ∀ d : Bool,¬∀ (t : Qubit) (r : Unit × (BellOutcome × Basis (AncillaWires Bool a))),
      t≠decode (f r.2) → (targetNative a).probability (t,r) (preparedPhysical d)=0 := by
  intro d he
  let t : Qubit := if decode (f (sharedRaw a))=0 then 1 else 0
  have ht : t≠decode (f (sharedRaw a)) := by
    dsimp only [t]
    split_ifs with h
    · rw [h]; decide
    · exact Ne.symm h
  have hz := he t ((),sharedRaw a) ht
  rw [same_raw_both_targets_positive] at hz
  norm_num at hz
end SixBirdsBH.P74AllCapTargetFirst
