import SixBirdsBH.Access.Partner.AllCapF37
import SixBirdsBH.Access.Partner.OperationalCriterion

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P74AllCapPhysicalF37
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory SixBirdsBH.P74AllCapZero
open SixBirdsBH.P74AllCapF37Return SixBirdsBH.P74AllCapTargetFirst
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Complementarity

/-- The original physical history's actual native record after literal zero append. -/
def embeddedRaw (a : ℕ) (h : RawHistory) :
    Unit × (BellOutcome × Basis (AncillaWires Bool a)) :=
  ((),(h.2.1,appendZero a (twoBasisEquiv.symm h.2.2)))

theorem embedded_joint_probability (a : ℕ) (d : Bool) (h : RawHistory) :
    (targetNative a).probability (h.1,embeddedRaw a h) (preparedPhysical d)=
      (actualHistoryLaw d).mass h := by
  rcases h with ⟨t,b,z⟩
  simp [embeddedRaw,original_target_first_pointwise,oldBits,freshBits,appendZero]

/-- Exact physical zeroerror/factor return for the SAME admitted code and handler.
The target is measured FIRST on the original input; it is not a native-law coupling. -/
theorem physical_zeroerror_iff_supported_factor {K : Type} {cap : ℕ}
    (c : AllCapJointCode K cap) (hc : c.gateDepth≤0) (decode : K → Qubit) (d : Bool) :
    (∀ (t : Qubit) (r : Unit × (BellOutcome × Basis (AncillaWires Bool c.a.val))),
      t≠decode (c.handler r.2) →
        (targetNative c.a.val).probability (t,r) (preparedPhysical d)=0) ↔
      ∀ h : SupportedHistory d,decode (allCapHistoryRecord c hc d h)=qB d h := by
  constructor
  · intro hp h
    by_contra hne
    have hw : h.val.1≠decode (c.handler (embeddedRaw c.a.val h.val).2) := by
      change qB d h≠decode (allCapHistoryRecord c hc d h)
      exact Ne.symm hne
    have hz := hp h.val.1 (embeddedRaw c.a.val h.val) hw
    rw [embedded_joint_probability] at hz
    exact (ne_of_gt h.property) hz
  · intro hs t r hw
    rcases r with ⟨u,b,z⟩
    cases u
    rw [original_target_first_pointwise]
    by_cases hf : freshBits c.a.val z=freshZero c.a.val
    · rw [if_pos hf]
      let z₀ : EarlyZOutcome := twoBasisEquiv (oldBits c.a.val z)
      change (actualHistoryLaw d).mass (t,(b,z₀))=0
      by_cases hd : z₀.1=z₀.2
      · let h : SupportedHistory d := supportedCoordinate d t b z₀ hd
        have hz : appendZero c.a.val (twoBasisEquiv.symm z₀)=z := by
          dsimp only [z₀]
          rw [Equiv.symm_apply_apply]
          apply (bitsChart c.a.val).injective
          simp only [appendZero,Equiv.apply_symm_apply]
          exact Prod.ext rfl hf.symm
        have he : decode (c.handler (b,z))=t := by
          have hh := hs h
          change decode (c.handler (b,appendZero c.a.val (twoBasisEquiv.symm z₀)))=t at hh
          simpa only [hz] using hh
        exact False.elim (hw he.symm)
      · rw [actual_history_mass,if_neg hd]
    · rw [if_neg hf]

/-- The same code/handler/decoder precedes ALL original catalog values. -/
theorem uniform_physical_zeroerror_iff_factor {K : Type} {cap : ℕ}
    (c : AllCapJointCode K cap) (hc : c.gateDepth≤0) (decode : K → Qubit) :
    (∀ (d : Bool) (t : Qubit)
      (r : Unit × (BellOutcome × Basis (AncillaWires Bool c.a.val))),
      t≠decode (c.handler r.2) →
        (targetNative c.a.val).probability (t,r) (preparedPhysical d)=0) ↔
      ∀ (d : Bool) (h : SupportedHistory d),
        decode (allCapHistoryRecord c hc d h)=qB d h := by
  constructor
  · intro hp d
    exact (physical_zeroerror_iff_supported_factor c hc decode d).mp (hp d)
  · intro hf d
    exact (physical_zeroerror_iff_supported_factor c hc decode d).mpr (hf d)

/-- The unchanged F37 carrier class has EXACTLY this actual native success test.
This is a theorem about the original admitted class, not a new admission predicate. -/
theorem actual_joint_iff_native_zeroerror {K : Type} (cap : ℕ) (d : Bool) :
    JointAccessExists (qA d) (qB d) (actualAllCapD0Class (K:=K) cap d) ↔
      ∃ c : AllCapJointCode K cap,∃ hc : c.gateDepth≤0,
      ∃ readBell : K → BellOutcome,∃ decode : K → Qubit,
      (∀ h : SupportedHistory d,readBell (allCapHistoryRecord c hc d h)=qA d h) ∧
      ∀ (t : Qubit) (r : Unit × (BellOutcome × Basis (AncillaWires Bool c.a.val))),
        t≠decode (c.handler r.2) →
          (targetNative c.a.val).probability (t,r) (preparedPhysical d)=0 := by
  constructor
  · rintro ⟨j,hj,⟨readBell,hA⟩,⟨decode,hB⟩⟩
    obtain ⟨c,hc,rfl⟩ := (class_iff_code cap d j).mp hj
    refine ⟨c,hc,readBell,decode,?_,?_⟩
    · intro h
      exact congrFun hA h
    · apply (physical_zeroerror_iff_supported_factor c hc decode d).mpr
      intro h
      exact congrFun hB h
  · rintro ⟨c,hc,readBell,decode,hA,hp⟩
    have hB := (physical_zeroerror_iff_supported_factor c hc decode d).mp hp
    refine ⟨allCapHistoryRecord c hc d,
      (class_iff_code cap d _).mpr ⟨c,hc,rfl⟩,⟨readBell,?_⟩,⟨decode,?_⟩⟩
    · funext h
      exact hA h
    · funext h
      exact hB h

/-- Operational joint success is excluded by the ACTUAL primary-F37 instance.
Recovery hypotheses are success tests, never conditions for native admission. -/
theorem F37_excludes_physical_joint_success {K : Type} {cap : ℕ}
    (c : AllCapJointCode K cap) (hc : c.gateDepth≤0)
    (readBell : K → BellOutcome) (decode : K → Qubit) (d : Bool) :
    ¬((∀ h : SupportedHistory d,readBell (allCapHistoryRecord c hc d h)=qA d h) ∧
      ∀ (t : Qubit) (r : Unit × (BellOutcome × Basis (AncillaWires Bool c.a.val))),
        t≠decode (c.handler r.2) →
          (targetNative c.a.val).probability (t,r) (preparedPhysical d)=0) := by
  rintro ⟨hA,hp⟩
  apply actual_all_cap_D0_noJointAccess (K:=K) cap d
  exact (actual_joint_iff_native_zeroerror cap d).mpr ⟨c,hc,readBell,decode,hA,hp⟩

/-- One actual admitted family receives the physical joint law and F37 return.
Admission/evidence definitions are imported unchanged; no success filter is added. -/
theorem admitted_family_physical_F37_return {K : Type} [Fintype K] [DecidableEq K]
    (cap : ℕ) (family : (d : Bool) → SupportedHistory d → K)
    (hf : AdmittedFamily cap family) (decode : K → Qubit) :
    ∃ c : AllCapJointCode K cap,∃ hc : c.gateDepth≤0,
      family=recordFamily c hc ∧ c.a.val≤cap ∧
      multiGateDepth c.exteriorProgram=0 ∧ multiMeasurementRounds c.exteriorProgram=1 ∧
      multiDepth c.exteriorProgram=1 ∧ ∀ d : Bool,
      (((nativeContext c.a.val).outcomeLaw (preparedPhysical d)).push
        (fun r=>c.handler r.2)=allCapZeroLaw c hc d) ∧
      (∀ h : RawHistory,(targetNative c.a.val).probability
        (h.1,embeddedRaw c.a.val h) (preparedPhysical d)=(actualHistoryLaw d).mass h) ∧
      (¬∀ (t : Qubit) (r : Unit × (BellOutcome × Basis (AncillaWires Bool c.a.val))),
        t≠decode (c.handler r.2) →
          (targetNative c.a.val).probability (t,r) (preparedPhysical d)=0) ∧
      (¬∀ (t : Qubit) (r : Unit × (BellOutcome × Basis (AncillaWires Bool c.a.val))),
        (targetNative c.a.val).branch (t,r) (preparedPhysical d).matrix=
          if t=decode (c.handler r.2) then
            (nativeContext c.a.val).branch r (preparedPhysical d).matrix else 0) ∧
      ComplementaryAtScope (BellReadoutEvidence d) (PartnerReadoutEvidence d)
        (qA d) (qB d) (qA d) (qB d) (actualAllCapD0Class (K:=K) cap d) ∧
      ¬JointAccessExists (qA d) (qB d) (actualAllCapD0Class (K:=K) cap d) := by
  obtain ⟨c,hc,rfl⟩ := hf
  have hb := zero_bill c hc
  refine ⟨c,hc,rfl,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2,?_⟩
  intro d
  exact ⟨native_context_code_return c hc d,embedded_joint_probability c.a.val d,
    zeroerror_failure c.a.val c.handler decode d,
    no_actual_whole_branch_tag c.a.val c.handler decode d,
    actual_all_cap_D0_F37 cap d,actual_all_cap_D0_noJointAccess cap d⟩

/-- Preserve every original output selector; no extra quantum-operation budget
is licensed by this record-law invariance. -/
theorem same_code_output_selection {K : Type} [Fintype K] [DecidableEq K] {cap : ℕ}
    (c : AllCapJointCode K cap) (out : Finset (AncillaWires Bool c.a.val))
    (b : BellOutcome) (ρ : Density (Basis Bool)) :
    realizedReadout c.a.val c.exteriorProgram out
      (fun h=>c.handler (b,terminalZOutcome (oldWire c.a.val) c.gatePrefix h)) ρ=
      terminalZReadout (oldWire c.a.val) c.gatePrefix (fun z=>c.handler (b,z))
        ((ancillaPrepare c.a.val).apply ρ) :=
  every_output_selection_return c out b ρ
end SixBirdsBH.P74AllCapPhysicalF37
