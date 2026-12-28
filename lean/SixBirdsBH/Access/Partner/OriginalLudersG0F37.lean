import SixBirdsBH.Access.Partner.OriginalLudersG0History
import SixBirdsBH.Access.BoundedPartner

/-! Canonical F37 assembly for the actual original bare binary Bell instance.
Source author /root/control_memory_return; elaboration checked by Root.
The independently fixed apparatus is literal bare binary Bell Lüders.
Admission includes EVERY original G0 exterior code at each cap, every selector
and every FREE processor of the entire joint record. The same eight-point
history has actual uninserted and target-FIRST laws for both source inputs.
Earlier-binary calibration is earned by idempotence. Separate partner access
has its actual G1/M1/native2 witness, outside the G0 joint class. Imported F37
is applied to this original finite history. No arbitrary-refinement/all-time,
coherent or quantum-operational conclusion is asserted. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3OriginalLudersG0F37
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Access.BoundedImplementation
open SixBirdsBH.Exploration.PartnerHistory SixBirdsBH.P3InfallerRecognition
open SixBirdsBH.P3InfallerDecoderReduction
open SixBirdsBH.P3OriginalLudersG0History
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Complementarity

local instance nativeDecidable {cap : ℕ} (c : CircuitCode Bool Unit cap 0) :
    DecidableEq (NativeOutcome (compile c)) := Classical.decEq _

private theorem binary_mul (b c : Bool) :
    binaryBellPOVM.effect b*binaryBellPOVM.effect c=
      if b=c then binaryBellPOVM.effect b else 0 := by
  cases b <;> cases c <;>
    simp [binaryBellPOVM,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_one,bell_povm_projective] <;> abel

/-- Literal repeated-earlier-BINARY branch return on ANY complex input and
arbitrary complete disjoint exterior instrument. No source/decoder hypothesis. -/
theorem earlier_binary_branch {V Y L : Type*} [Fintype V] [DecidableEq V]
    [Fintype Y] [DecidableEq Y] [Fintype L]
    (E : Instrument EarlyZOutcome V Y L) (tag out : Bool) (y : Y)
    (P : CMatrix Quad Quad) :
    (SixBirdsBH.P3WholeBinaryRecognition.diagnostic bare E).branch (tag,(out,y)) P=
      if tag=out then (joint bare E).branch (out,y) P else 0 := by
  have hop (l : L) :
      (SixBirdsBH.P3WholeBinaryRecognition.diagnostic bare E).op
        (tag,(out,y)) ((),((),l))=
      if tag=out then (joint bare E).op (out,y) ((),l) else 0 := by
    change (((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ E.op y l)*
      (binaryBellPOVM.effect out ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome)))*
        (binaryBellPOVM.effect tag ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))=_
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
      ← Matrix.mul_kronecker_mul,Matrix.mul_one,binary_mul]
    by_cases h : tag=out
    · rw [if_pos h.symm,if_pos h]
      change binaryBellPOVM.effect out ⊗ₖ E.op y l=
        ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ E.op y l)*
          (binaryBellPOVM.effect out ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))
      rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    · simp [h,Ne.symm h]
  by_cases h : tag=out
  · simp only [Instrument.branch,krausMap,Fintype.sum_prod_type,
      Fintype.sum_unique,hop,if_pos h]
  · simp only [Instrument.branch,krausMap,Fintype.sum_prod_type,
      Fintype.sum_unique,hop,if_neg h,Matrix.zero_mul,Finset.sum_const_zero]

/-- The actual earlier binary tag is the actual infalling outcome, on BOTH
original sources and every original G0 exterior code; calibration is derived. -/
theorem actual_earlier_binary_readout {cap : ℕ}
    (c : CircuitCode Bool Unit cap 0) (d : Bool) (tag out : Bool)
    (y : NativeOutcome (compile c)) :
    (SixBirdsBH.P3WholeBinaryRecognition.diagnostic bare (nativeExterior (compile c))).probability
      (tag,(out,y)) (preparedPhysical d)=
        if tag=out then (joint bare (nativeExterior (compile c))).probability
          (out,y) (preparedPhysical d) else 0 := by
  unfold Instrument.probability
  rw [earlier_binary_branch]
  by_cases h : tag=out <;> simp [h]

/-- Fixed apparatus and original constructor/cap/selector plus unrestricted
WHOLE processing. No success, calibration, no-decoder or split is in admission. -/
def Admitted (cap : ℕ) (J : Type) (j : History → J) : Prop :=
  ∃ c : CircuitCode Bool Unit cap 0,
    ∃ f : Bool × NativeOutcome (compile c) → J,j=f ∘ nativeRecord c

/-- Every admitted record has an actual POSITIVE partner split on the SAME
original eight-history carrier, with its SAME original native circuit. -/
theorem every_admitted_positive_partner_split {cap : ℕ} {J : Type}
    (j : History → J) (hj : Admitted cap J j) :
    ∃ c : CircuitCode Bool Unit cap 0,∃ h₀ h₁ : History,
      j h₀=j h₁ ∧ qB h₀≠qB h₁ ∧ ∀ d : Bool,
        0<(jointTarget bare (nativeExterior (compile c))).probability
          (qB h₀,nativeRecord c h₀) (preparedPhysical d) ∧
        0<(jointTarget bare (nativeExterior (compile c))).probability
          (qB h₁,nativeRecord c h₁) (preparedPhysical d) := by
  obtain ⟨c,f,rfl⟩ := hj
  obtain ⟨h₀,h₁,he,hne,hp⟩ := positive_partner_split c f
  exact ⟨c,h₀,h₁,he,hne,hp⟩

/-- Actual sharp-PVM/Born formedness, with identity factors on THIS H.
The independently measured partner has its EXACT existing G1/M1/native2
physical readout/bounded-return witness; it is not granted to a G0 decoder. -/
theorem separate_measured_accesses (cap : ℕ) :
    IndividuallyFormedAccess SixBirdsBH.P3UniversalNativeF37.BinaryReadoutEvidence qA qA ∧
    IndividuallyFormedAccess SixBirdsBH.P3UniversalNativeF37.PartnerReadoutEvidence qB qB ∧
    ∃ c : MultiCode Bool Qubit cap 2,c.1.val=0 ∧
      multiGateDepth c.2.1.val=1 ∧ multiMeasurementRounds c.2.1.val=1 ∧
      multiDepth c.2.1.val=2 ∧ ∀ (ρ : Density EarlyZOutcome) (t : Qubit),
        (codeReadout c (ρ.reindex twoBasisEquiv.symm)).mass t=
          outcomeProbability partnerPOVM t ρ := by
  refine ⟨⟨SixBirdsBH.P3UniversalNativeF37.separate_measured_accesses.1.1,⟨id,rfl⟩⟩,
    ⟨SixBirdsBH.P3UniversalNativeF37.separate_measured_accesses.2.1,⟨id,rfl⟩⟩,?_⟩
  exact SixBirdsBH.Access.BoundedReturn.cheap_partner_upper cap

/-- Actual imported Six Birds F37 on THIS original finite H, fixed bare
apparatus, and EVERY original G0 constructor/free whole-record handler. -/
theorem actual_original_G0_F37 (cap : ℕ) (J : Type) :
    ComplementaryAtScope SixBirdsBH.P3UniversalNativeF37.BinaryReadoutEvidence
      SixBirdsBH.P3UniversalNativeF37.PartnerReadoutEvidence qA qB qA qB (Admitted cap J) := by
  apply (complementarity_split_criterion_without_surjectivity
    (show Nonempty History from ⟨(true,(0,0))⟩)
    SixBirdsBH.P3UniversalNativeF37.BinaryReadoutEvidence
    SixBirdsBH.P3UniversalNativeF37.PartnerReadoutEvidence qA qB qA qB (Admitted cap J)
    (separate_measured_accesses cap).1 (separate_measured_accesses cap).2.1).mpr
  intro j hj
  obtain ⟨c,h₀,h₁,he,hne,_⟩ := every_admitted_positive_partner_split j hj
  exact ⟨h₀,h₁,he,Or.inr hne⟩

theorem original_G0_no_joint_access (cap : ℕ) (J : Type) :
    ¬JointAccessExists qA qB (Admitted cap J) :=
  (actual_original_G0_F37 cap J).2.2

/- Author self-review, Source only:
1. bare is the actual binary Lüders instrument imported from the independent
   law leaf; no full-Bell refinement substitutes its coherent NO branch.
2. earlier_binary_branch is an all-complex, all-E idempotence proof, so the
   earlier qA calibration is a theorem and not a supplied admission field.
3. Parent original_record_law_return and original_target_law_return give both
   actual source returns for THIS fixed apparatus, all G0 codes and both d.
   Parent every_free_handler_return, binary_factor and
   original_cut2_record_law_return retain whole processing and original source.
4. Admitted includes every constructor/selector/free handler at cap, with no
   desired success/no-beta condition. The positive split precedes F37; F37
   is the actual imported theorem, not a newly defined criterion.
5. Formedness is the already derived physical sharp-PVM/Born evidence, not
   True. The separate partner witness uses the exact existing
   BoundedReturn.cheap_partner_upper / NamedXX.actual_target_readout theorem
   at G1/M1/native2. Nothing charges this witness as G0.
6. This finite original instance does not cover arbitrary retained binary
   refinements, an arbitrary-infaller passive H, all times, coherent E_F
   outputs, or quantum operational access. Existing XOR/leakage controls
   remain independent controls. Root owns build and final acceptance;
   Tightness supplies independent Source review only;
   the author did not author the imported actual-law leaf or claim its review.
-/
end SixBirdsBH.P3OriginalLudersG0F37
