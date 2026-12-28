import SixBirdsBH.Access.Partner.ZeroAncilla

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P74AllCapZero
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory

/-- Actual original cut2 input, with only the proved native CD basis chart. -/
def originalInputChart : (BellOutcome × Basis Bool) ≃ Quad :=
  Equiv.prodCongr (Equiv.refl _) twoBasisEquiv
def originalNativeInput (d : Bool) := (preparedPhysical d).reindex originalInputChart.symm

theorem original_source_return (d : Bool) (t : ℕ) (ht : 1≤t) :
    ((originalFull d t).marginalRight).reindex
      (physicalChart.trans originalInputChart.symm)=originalNativeInput d := by
  rw [←density_reindex_trans,original_physical_return d t ht]
  rfl

/-- a ranges over EVERY actual finite fresh-zero count allowed by cap. -/
structure AllCapJointCode (B : Type*) (cap : ℕ) where
  a : Fin (cap+1)
  gatePrefix : List (GateLayer (AncillaWires Bool a.val))
  handler : (BellOutcome × Basis (AncillaWires Bool a.val)) → B

def oldWire : (a : ℕ) → AncillaWires Bool a
  | 0 => false
  | a+1 => Sum.inl false
def AllCapJointCode.gateDepth {B : Type*} {cap : ℕ} (c : AllCapJointCode B cap) :=
  c.gatePrefix.length
def AllCapJointCode.exteriorProgram {B : Type*} {cap : ℕ} (c : AllCapJointCode B cap) :=
  terminalZProgram (oldWire c.a.val) c.gatePrefix

theorem all_cap_coverage {B : Type*} (cap a : ℕ) (ha : a≤cap)
    (w : List (GateLayer (AncillaWires Bool a)))
    (f : (BellOutcome × Basis (AncillaWires Bool a)) → B) :
    ∃ c : AllCapJointCode B cap,c.a.val=a ∧ HEq c.gatePrefix w ∧ HEq c.handler f :=
  ⟨⟨⟨a,by omega⟩,w,f⟩,rfl,HEq.rfl,HEq.rfl⟩

theorem zero_prefix {B : Type*} {cap : ℕ} (c : AllCapJointCode B cap)
    (hc : c.gateDepth≤0) : c.gatePrefix=[] :=
  List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hc)

theorem zero_bill {B : Type*} {cap : ℕ} (c : AllCapJointCode B cap)
    (hc : c.gateDepth≤0) : c.a.val≤cap ∧
      multiGateDepth c.exteriorProgram=0 ∧ multiMeasurementRounds c.exteriorProgram=1 ∧
        multiDepth c.exteriorProgram=1 := by
  have hb := terminal_z_cost (oldWire c.a.val) c.gatePrefix
  have hz : c.gatePrefix.length=0 := Nat.eq_zero_of_le_zero hc
  rw [hz] at hb
  exact ⟨Nat.le_of_lt_succ c.a.isLt,hb⟩

/-- Every allowed zero-depth prefix returns the actual extended FULL-Z word. -/
theorem zero_paired_native_operator {B : Type*} {cap : ℕ}
    (c : AllCapJointCode B cap) (hc : c.gateDepth≤0) (b : BellOutcome)
    (h : MultiHistory c.exteriorProgram) :
    (pairedZ bellPOVM bell_povm_projective (Basis (AncillaWires Bool c.a.val))).op
      (b,terminalZOutcome (oldWire c.a.val) c.gatePrefix h) ((),())=
      bellPOVM.effect b ⊗ₖ programWord MultiInstruction.instrument c.exteriorProgram h := by
  rcases c with ⟨a,w,handler⟩
  change w.length≤0 at hc
  have hw : w=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hc)
  subst w
  exact paired_native_operator bellPOVM bell_povm_projective a.val (oldWire a.val) b h

/-- Bell b enters only the free classical map, never the exterior gate prefix. -/
theorem zero_native_code_coverage {B : Type*} [Fintype B] [DecidableEq B]
    {cap : ℕ} (c : AllCapJointCode B cap) (hc : c.gateDepth≤0) (b : BellOutcome) :
    ∃ code : MultiCode Bool B cap 1,code.1.val=c.a.val ∧ ∀ ρ,
      codeReadout code ρ=terminalZReadout (oldWire c.a.val) c.gatePrefix
        (fun z=>c.handler (b,z)) ((ancillaPrepare c.a.val).apply ρ) := by
  exact terminal_z_ancilla_coverage c.a.val cap 0 (Nat.le_of_lt_succ c.a.isLt)
    (oldWire c.a.val) c.gatePrefix hc (fun z=>c.handler (b,z))

def allCapZeroLaw {B : Type*} [Fintype B] [DecidableEq B] {cap : ℕ}
    (c : AllCapJointCode B cap) (_hc : c.gateDepth≤0) (d : Bool) : FiniteLaw B :=
  preparedWholeLaw bellPOVM bell_povm_projective c.a.val c.handler (originalNativeInput d)

theorem original_basis_probability (d : Bool) (b : BellOutcome) (x : Basis Bool) :
    (pairedZ bellPOVM bell_povm_projective (Basis Bool)).probability (b,x)
      (originalNativeInput d)=baseInstrument.probability (b,twoBasisEquiv x) (preparedPhysical d) := by
  rw [paired_basis_probability]
  change _=(pairedZ bellPOVM bell_povm_projective (Qubit × Qubit)).probability
    (b,twoBasisEquiv x) (preparedPhysical d)
  rw [paired_basis_probability]
  rfl

/-- Entire paired source law: extended measured bits are the old bits plus ZERO. -/
theorem all_cap_zero_original_law {B : Type*} [Fintype B] [DecidableEq B]
    {cap : ℕ} (c : AllCapJointCode B cap) (hc : c.gateDepth≤0) (d : Bool) :
    allCapZeroLaw c hc d=(originalBaseLaw d).push
      (fun h=>c.handler (h.1,appendZero c.a.val (twoBasisEquiv.symm h.2))) := by
  rw [allCapZeroLaw,prepared_whole_law]
  apply FiniteLaw.ext
  intro k
  change (∑ h : BellOutcome × Basis Bool,if c.handler (h.1,appendZero c.a.val h.2)=k then
    (pairedZ bellPOVM bell_povm_projective (Basis Bool)).probability h
      (originalNativeInput d) else 0)=
    ∑ h : BellOutcome × EarlyZOutcome,if c.handler
      (h.1,appendZero c.a.val (twoBasisEquiv.symm h.2))=k then
        baseInstrument.probability h (preparedPhysical d) else 0
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  have h := twoBasisEquiv.sum_comp (fun z=>if c.handler
    (b,appendZero c.a.val (twoBasisEquiv.symm z))=k then
      baseInstrument.probability (b,z) (preparedPhysical d) else 0)
  simpa only [Equiv.symm_apply_apply,original_basis_probability] using h

def allCapHistoryRecord {B : Type*} {cap : ℕ} (c : AllCapJointCode B cap)
    (_hc : c.gateDepth≤0) (d : Bool) (h : SupportedHistory d) : B :=
  c.handler (qA d h,appendZero c.a.val (twoBasisEquiv.symm h.val.2.2))

/-- Same handler for BOTH original source labels; no source label is an input. -/
theorem all_cap_zero_raw_history_return {B : Type*} [Fintype B] [DecidableEq B]
    {cap : ℕ} (c : AllCapJointCode B cap) (hc : c.gateDepth≤0) (d : Bool) :
    allCapZeroLaw c hc d=(actualHistoryLaw d).push (fun h=>
      c.handler (h.2.1,appendZero c.a.val (twoBasisEquiv.symm h.2.2))) := by
  rw [all_cap_zero_original_law,←actual_history_base_law_return]
  exact SixBirdsBH.Decoding.NativeClassicalOutput.law_push_comp _ _ _

theorem every_all_cap_zero_code_split {B : Type*} {cap : ℕ}
    (c : AllCapJointCode B cap) (hc : c.gateDepth≤0) (d : Bool) :
    ∃ h₀ h₁ : SupportedHistory d,
      allCapHistoryRecord c hc d h₀=allCapHistoryRecord c hc d h₁ ∧ qB d h₀≠qB d h₁ := by
  exact every_joint_free_record_split d
    (fun h=>c.handler (h.1,appendZero c.a.val (twoBasisEquiv.symm h.2)))

/-- No further free processing of the same entire record can recover qB. -/
theorem no_all_cap_zero_partner {B : Type*} {cap : ℕ}
    (c : AllCapJointCode B cap) (hc : c.gateDepth≤0) (d : Bool) (g : B → Qubit) :
    ¬∀ h : SupportedHistory d,g (allCapHistoryRecord c hc d h)=qB d h := by
  intro hg
  obtain ⟨h₀,h₁,he,hne⟩ := every_all_cap_zero_code_split c hc d
  apply hne
  rw [←hg h₀,←hg h₁,he]
end SixBirdsBH.P74AllCapZero
