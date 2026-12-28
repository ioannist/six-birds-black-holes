import SixBirdsBH.Access.EncodedPartnerDecoder
import SixBirdsBH.Access.BellShortcut
import SixBirdsBH.Access.TomographyProjectors

noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments SixBirdsBH.Decoding

def chartPOVM {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype Ω] [DecidableEq Ω] (M : FinitePOVM I Ω) (e : I ≃ J) : FinitePOVM J Ω where
  effect r := relocate e (M.effect r)
  positive r := (M.positive r).submatrix e.symm
  complete := by
    ext i j
    have he := congrArg (fun P : CMatrix I I => P (e.symm i) (e.symm j)) M.complete
    simpa [relocate,Matrix.sum_apply,Matrix.one_apply,e.symm.injective.eq_iff] using he

theorem chart_povm_projective {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype Ω] [DecidableEq Ω] (M : FinitePOVM I Ω) (e : I ≃ J)
    (hM : ∀ r,M.effect r*M.effect r=M.effect r) (r : Ω) :
    (chartPOVM M e).effect r*(chartPOVM M e).effect r=(chartPOVM M e).effect r := by
  change relocate e (M.effect r)*relocate e (M.effect r)=relocate e (M.effect r)
  rw [← relocate_mul,hM]

def nativeInfallPOVM := chartPOVM (leftPOVM (J:=Qubit) binaryBellPOVM) (Equiv.prodAssoc Qubit Qubit Qubit)
theorem native_infall_projective (b : Bool) :
    nativeInfallPOVM.effect b*nativeInfallPOVM.effect b=nativeInfallPOVM.effect b :=
  chart_povm_projective _ _ (leftPOVM_projective binaryBellPOVM binary_bell_projective) b

def nativeEarlyZ := referencePOVM (R:=Qubit) (rightPOVM (I:=Qubit) zPOVM)
theorem native_early_z_projective (c : Qubit) : nativeEarlyZ.effect c*nativeEarlyZ.effect c=nativeEarlyZ.effect c :=
  reference_povm_projective _ (rightPOVM_projective zPOVM zPOVM_projective) c

def nativeShortcutContinuation := (luders nativeEarlyZ native_early_z_projective).comp (luders nativeInfallPOVM native_infall_projective)
def nativeShortcutHistory := bellShortcutHistory phasePartnerUnitary phase_partner_isometry nativeShortcutContinuation

/-- Actual decoded-partner measurement, not the old diary target. -/
theorem phase_partner_target_effect (t : Qubit) :
    (rotatePOVM zPOVM phasePartnerUnitary phase_partner_isometry).effect t=(localTomographyPOVM 2).effect t := by
  change (OneGate.s.matrix*OneGate.h.matrix)*zPOVM.effect t*(OneGate.s.matrix*OneGate.h.matrix)ᴴ=
    OneGate.s.matrix*(OneGate.h.matrix*zPOVM.effect t*OneGate.h.matrixᴴ)*OneGate.s.matrixᴴ
  rw [Matrix.conjTranspose_mul]
  noncomm_ring

theorem native_shortcut_original_factor (h : (Qubit × Qubit) × (Qubit × Bool))
    (hh : 0<nativeShortcutHistory.probability h
      (((encodedPartnerSchedule.state (SixBirdsBH.Access.phaseInitial false) 2).marginalRight).reindex phasePhysicalChart)) :
    h.1.1=h.1.2 := by
  rw [encoded_partner_original_source 2 (by omega),encoded_partner_prepared_return] at hh
  exact bell_shortcut_factor _ _ _ _ h hh

theorem native_shortcut_original_forget_target :
    (nativeShortcutHistory.outcomeLaw
      (((encodedPartnerSchedule.state (phaseInitial false) 2).marginalRight).reindex phasePhysicalChart)).push
        (fun h => (h.1.2,h.2))=
      ((luders liftedOutgoingRecord lifted_outgoing_projective).comp nativeShortcutContinuation).outcomeLaw
        (((encodedPartnerSchedule.state (phaseInitial false) 2).marginalRight).reindex phasePhysicalChart) := by
  rw [encoded_partner_original_source 2 (by omega),encoded_partner_prepared_return]
  exact bell_shortcut_forget_target _ _ _ _

theorem encoded_bell_entry (U : CMatrix Qubit Qubit) (hU : IsEncoding U) (b c e f : Qubit) :
    (encodedBell U hU).matrix (b,c) (e,f)=(1/2 : ℂ)*U c b*star (U f e) := by
  fin_cases b <;> fin_cases e <;>
    simp [encodedBell,Density.encode,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.kronecker_apply,Matrix.one_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Qubit,bell_density_entry] <;> ring <;> simp

def partnerPhase (c : Qubit) : ℂ := if c=0 then 1 else Complex.I
def partnerSign (b c : Qubit) : ℂ := if b=1 ∧ c=1 then -1 else 1

theorem phase_encoded_bell_entry (b c e f : Qubit) :
    (encodedBell phasePartnerUnitary phase_partner_isometry).matrix (b,c) (e,f)=
      (1/4 : ℂ)*partnerPhase c*star (partnerPhase f)*partnerSign b c*partnerSign e f := by
  have hc : hadamardCoefficient*hadamardCoefficient=(1/2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  rw [encoded_bell_entry]
  fin_cases b <;> fin_cases c <;> fin_cases e <;> fin_cases f <;>
    norm_num [phasePartnerUnitary,OneGate.matrix,SingleClifford.matrix,Matrix.mul_apply,
      Fin.sum_univ_succ,Qubit,partnerPhase,partnerSign,hadamardCoefficient_star,hc] <;>
    ring_nf <;> simp [pow_two,hc] <;> norm_num <;> ring

theorem native_exterior_infall_probability (b c : Qubit) (a : Bool) :
    ((luders liftedOutgoingRecord lifted_outgoing_projective).comp nativeShortcutContinuation).probability (b,(c,a)) encodedPartnerPrepared=
      if b=0 then 1/8 else if a then 0 else 1/4 := by
  rw [encoded_partner_prepared_return]
  fin_cases b <;> fin_cases c <;> cases a <;>
    norm_num [nativeShortcutContinuation,Instrument.probability,Instrument.comp_branch,luders_branch,
      liftedOutgoingRecord,referencePOVM,outgoingRecord,nativeEarlyZ,nativeInfallPOVM,chartPOVM,
      leftPOVM,rightPOVM,zPOVM,binaryBellPOVM,bell_zero_effect,relocate,matchedBellSource,Density.tensor,
      Matrix.kronecker_apply,Matrix.one_apply,Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,
      Fin.sum_univ_succ,Qubit,basisState,Density.pure,Matrix.vecMulVec,bell_density_entry,
      phase_encoded_bell_entry,partnerPhase,partnerSign]

theorem native_shortcut_probability (t b c : Qubit) (a : Bool) :
    nativeShortcutHistory.probability ((t,b),(c,a)) encodedPartnerPrepared=
      if t=b then (if b=0 then 1/8 else if a then 0 else 1/4) else 0 := by
  have he : nativeShortcutHistory.probability ((t,b),(c,a)) encodedPartnerPrepared=
      if t=b then ((luders liftedOutgoingRecord lifted_outgoing_projective).comp nativeShortcutContinuation).probability (b,(c,a)) encodedPartnerPrepared else 0 := by
    rw [encoded_partner_prepared_return]
    apply matched_history_probability
    · exact lifted_early_outgoing_commute _ _
    · intro u v huv
      rw [lifted_bell_joint_probability,if_neg huv]
  rw [he,native_exterior_infall_probability]

theorem native_original_infall_probability (a : Bool) :
    (luders nativeInfallPOVM native_infall_projective).probability a encodedPartnerPrepared=
      if a then 1/4 else 3/4 := by
  rw [luders_probability,encoded_partner_prepared_return]
  cases a <;>
    norm_num [outcomeProbability,nativeInfallPOVM,chartPOVM,leftPOVM,binaryBellPOVM,
      bell_zero_effect,relocate,matchedBellSource,Density.tensor,Matrix.kronecker_apply,
      Matrix.one_apply,Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Qubit,basisState,Density.pure,Matrix.vecMulVec,bell_density_entry,phase_encoded_bell_entry,
      partnerPhase,partnerSign]

theorem native_shortcut_infall_return (a : Bool) :
    (∑ t : Qubit,∑ b : Qubit,∑ c : Qubit,nativeShortcutHistory.probability ((t,b),(c,a)) encodedPartnerPrepared)=
      (luders nativeInfallPOVM native_infall_projective).probability a encodedPartnerPrepared := by
  cases a <;> norm_num [native_shortcut_probability,native_original_infall_probability,Fin.sum_univ_succ,Qubit]

abbrev NativeShortcutSupport := {h : (Qubit × Qubit) × (Qubit × Bool) //
  0<nativeShortcutHistory.probability h encodedPartnerPrepared}

theorem native_shortcut_support_nonempty : Nonempty NativeShortcutSupport := by
  refine ⟨⟨((0,0),(0,true)),?_⟩⟩
  norm_num [native_shortcut_probability]

def nativeJointRecord (h : NativeShortcutSupport) : (Qubit × Qubit) × Bool :=
  ((h.val.1.2,h.val.2.1),h.val.2.2)

/-- A fixed nonempty supported physical history carries both declared outcomes.
This is a positive joint-access witness, not a universal class exclusion. -/
theorem native_joint_record_factors :
    ∃ a : ((Qubit × Qubit) × Bool) → Bool,∃ b : ((Qubit × Qubit) × Bool) → Qubit,
      ∀ h : NativeShortcutSupport,a (nativeJointRecord h)=h.val.2.2 ∧ b (nativeJointRecord h)=h.val.1.1 := by
  refine ⟨Prod.snd,fun r => r.1.1,?_⟩
  intro h
  refine ⟨rfl,?_⟩
  have hh : 0<nativeShortcutHistory.probability h.val
      (matchedBellSource (basisState (0 : Qubit)) phasePartnerUnitary phase_partner_isometry) := by
    simpa only [← encoded_partner_prepared_return] using h.property
  exact (bell_shortcut_factor _ _ _ _ h.val hh).symm

theorem native_full_z_operator (b c : Qubit) :
    (liftedOutgoingRecord (A:=Qubit)).effect b*nativeEarlyZ.effect c=
      (1 : CMatrix Qubit Qubit) ⊗ₖ (basisState (b,c)).matrix := by
  change (1 ⊗ₖ ((basisState b).matrix ⊗ₖ 1))*(1 ⊗ₖ (1 ⊗ₖ (basisState c).matrix))=_
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one]
  rw [← basisState_tensor]
  rfl

end SixBirdsBH.Access
