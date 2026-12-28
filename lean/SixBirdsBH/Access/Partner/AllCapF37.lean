import SixBirdsBH.Access.Partner.AllCapCode
import SixBirdsBH.Access.Partner.F37Source

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P74AllCapF37Return
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory SixBirdsBH.P74AllCapZero
open SixBirdsBH.Decoding.NativeClassicalOutput
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Complementarity

/-- ONE actual code and free handler precede BOTH original catalog labels. -/
def recordFamily {K : Type} {cap : ℕ} (c : AllCapJointCode K cap) (hc : c.gateDepth≤0) :=
  fun (d : Bool) => allCapHistoryRecord c hc d

def AdmittedFamily {K : Type} (cap : ℕ)
    (j : (d : Bool) → SupportedHistory d → K) : Prop :=
  ∃ c : AllCapJointCode K cap,∃ hc : c.gateDepth≤0,j=recordFamily c hc

/-- Admission is native constructor/depth, never success or a desired source law. -/
def actualAllCapD0Class {K : Type} (cap : ℕ) (d : Bool)
    (j : SupportedHistory d → K) : Prop :=
  ∃ family : (x : Bool) → SupportedHistory x → K,AdmittedFamily cap family ∧ j=family d

theorem class_iff_code {K : Type} (cap : ℕ) (d : Bool) (j : SupportedHistory d → K) :
    actualAllCapD0Class cap d j ↔
      ∃ c : AllCapJointCode K cap,∃ hc : c.gateDepth≤0,j=allCapHistoryRecord c hc d := by
  constructor
  · rintro ⟨family,⟨c,hc,rfl⟩,rfl⟩
    exact ⟨c,hc,rfl⟩
  · rintro ⟨c,hc,rfl⟩
    exact ⟨recordFamily c hc,⟨c,hc,rfl⟩,rfl⟩

/-- The actual full Bell marginal, including the ENTIRE infalling record. -/
theorem measured_Bell_return (d : Bool) (b : BellOutcome) :
    ((actualHistoryLaw d).push (fun h=>h.2.1)).mass b=
      outcomeProbability (leftPOVM (J:=Qubit × Qubit) bellPOVM) b (preparedPhysical d) := by
  rw [show (fun h : RawHistory=>h.2.1)=Prod.fst ∘ Prod.snd from rfl,
    ←law_push_comp,actual_history_base_law_return]
  change (∑ h : BellOutcome × EarlyZOutcome,if h.1=b then
    baseInstrument.probability h (preparedPhysical d) else 0)=_
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact disjoint_record_first bellPOVM (basisPOVM (Qubit × Qubit))
    bell_povm_projective basis_povm_projective b (preparedPhysical d)

theorem measured_partner_return (d : Bool) (t : Qubit) :
    ((actualHistoryLaw d).push Prod.fst).mass t=
      (partnerLuders.withReference (Qubit × Qubit)).probability t (preparedPhysical d) := by
  change (∑ h : Qubit × (BellOutcome × EarlyZOutcome),if h.1=t then
    targetFirst.probability h (preparedPhysical d) else 0)=_
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact Instrument.comp_probability_first (partnerLuders.withReference (Qubit × Qubit))
    baseInstrument (preparedPhysical d) t

/-- These are measured local-access evidence, NOT P9 layer-formation gates. -/
def BellReadoutEvidence (d : Bool) : Prop :=
  relocate twoBasisEquiv (cliffordCircuitMatrix bellReadoutWord)=bellBasisUnitaryᴴ ∧
  bellReadoutWord.length=2 ∧ ∀ b,
    ((actualHistoryLaw d).push (fun h=>h.2.1)).mass b=
      outcomeProbability (leftPOVM (J:=Qubit × Qubit) bellPOVM) b (preparedPhysical d)

def PartnerReadoutEvidence (d : Bool) : Prop :=
  (∀ t,partnerPOVM.effect t*partnerPOVM.effect t=partnerPOVM.effect t) ∧
  (∀ (ρ : Density (Qubit × Qubit)) t,
    outcomeProbability partnerPOVM t ρ=outcomeProbability zPOVM t (earlyDecoder.apply ρ)) ∧
  ∀ t,((actualHistoryLaw d).push Prod.fst).mass t=
    (partnerLuders.withReference (Qubit × Qubit)).probability t (preparedPhysical d)

theorem separate_measured_accesses (d : Bool) :
    IndividuallyFormedAccess (BellReadoutEvidence d) (qA d) (qA d) ∧
    IndividuallyFormedAccess (PartnerReadoutEvidence d) (qB d) (qB d) := by
  constructor
  · exact ⟨⟨bell_readout_word_return,bell_readout_word_length,measured_Bell_return d⟩,⟨id,rfl⟩⟩
  · exact ⟨⟨partner_projective,(fun ρ t=>actual_decoder_target_probability t ρ),
      measured_partner_return d⟩,⟨id,rfl⟩⟩

theorem every_actual_class_split {K : Type} (cap : ℕ) (d : Bool)
    (j : SupportedHistory d → K) (hj : actualAllCapD0Class cap d j) :
    ∃ h h',j h=j h' ∧ (qA d h≠qA d h' ∨ qB d h≠qB d h') := by
  obtain ⟨c,hc,rfl⟩ := (class_iff_code cap d j).mp hj
  obtain ⟨h,h',he,hne⟩ := every_all_cap_zero_code_split c hc d
  exact ⟨h,h',he,Or.inr hne⟩

/-- Actual primary F37, on the SAME supported history and all-cap native D0 class. -/
theorem actual_F37_split_characterization {K : Type} (cap : ℕ) (d : Bool) :
    ComplementaryAtScope (BellReadoutEvidence d) (PartnerReadoutEvidence d)
      (qA d) (qB d) (qA d) (qB d) (actualAllCapD0Class (K:=K) cap d) ↔
      ∀ j : SupportedHistory d → K,actualAllCapD0Class cap d j →
        ∃ h h',j h=j h' ∧ (qA d h≠qA d h' ∨ qB d h≠qB d h') :=
  complementarity_split_criterion_without_surjectivity
    (show Nonempty (SupportedHistory d) from ⟨supportedCoordinate d 0 (0,0) (0,0) rfl⟩)
    (BellReadoutEvidence d) (PartnerReadoutEvidence d) (qA d) (qB d) (qA d) (qB d)
    (actualAllCapD0Class cap d) (separate_measured_accesses d).1 (separate_measured_accesses d).2

theorem actual_all_cap_D0_F37 {K : Type} (cap : ℕ) (d : Bool) :
    ComplementaryAtScope (BellReadoutEvidence d) (PartnerReadoutEvidence d)
      (qA d) (qB d) (qA d) (qB d) (actualAllCapD0Class (K:=K) cap d) :=
  (actual_F37_split_characterization cap d).mpr (every_actual_class_split cap d)

theorem actual_all_cap_D0_noJointAccess {K : Type} (cap : ℕ) (d : Bool) :
    ¬JointAccessExists (qA d) (qB d) (actualAllCapD0Class (K:=K) cap d) :=
  (actual_all_cap_D0_F37 cap d).2.2

/-- Admission's SAME code has an actual native Born-law return for BOTH sources. -/
theorem admitted_family_native_return {K : Type} [Fintype K] [DecidableEq K]
    (cap : ℕ) (family : (d : Bool) → SupportedHistory d → K)
    (hf : AdmittedFamily cap family) :
    ∃ c : AllCapJointCode K cap,∃ hc : c.gateDepth≤0,
      family=recordFamily c hc ∧ c.a.val≤cap ∧
      multiGateDepth c.exteriorProgram=0 ∧ multiMeasurementRounds c.exteriorProgram=1 ∧
      multiDepth c.exteriorProgram=1 ∧ ∀ d,
      allCapZeroLaw c hc d=(originalBaseLaw d).push (fun h=>
        c.handler (h.1,appendZero c.a.val (twoBasisEquiv.symm h.2))) := by
  obtain ⟨c,hc,rfl⟩ := hf
  have hb := zero_bill c hc
  exact ⟨c,hc,rfl,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2,all_cap_zero_original_law c hc⟩

/-- No choice of retained exterior quantum outputs changes this classical readout. -/
theorem every_output_selection_return {K : Type} [Fintype K] [DecidableEq K] {cap : ℕ}
    (c : AllCapJointCode K cap) (out : Finset (AncillaWires Bool c.a.val))
    (b : BellOutcome) (ρ : Density (Basis Bool)) :
    realizedReadout c.a.val c.exteriorProgram out
      (fun h=>c.handler (b,terminalZOutcome (oldWire c.a.val) c.gatePrefix h)) ρ=
      terminalZReadout (oldWire c.a.val) c.gatePrefix (fun z=>c.handler (b,z))
        ((ancillaPrepare c.a.val).apply ρ) :=
  realized_readout_return _ _ _ _ _

/-- Even an arbitrary complete trailing channel on the whole paired output
preserves each actual raw probability. There is no discarded-record loophole. -/
theorem paired_trailing_channel_return {O L : Type*} [Fintype O] [DecidableEq O] [Fintype L]
    (a : ℕ) (C : KrausFamily (BellOutcome × Basis (AncillaWires Bool a)) O L)
    (r : BellOutcome × Basis (AncillaWires Bool a))
    (ρ : Density (BellOutcome × Basis Bool)) :
    ((pairedZ bellPOVM bell_povm_projective (Basis (AncillaWires Bool a))).comp
      (Instrument.ofChannel C)).probability (r,())
        (((ancillaPrepare (W:=Bool) a).withReference BellOutcome).apply ρ)=
      (pairedZ bellPOVM bell_povm_projective (Basis (AncillaWires Bool a))).probability r
        (((ancillaPrepare (W:=Bool) a).withReference BellOutcome).apply ρ) :=
  Instrument.trailing_channel_probability _ _ _ _
end SixBirdsBH.P74AllCapF37Return
