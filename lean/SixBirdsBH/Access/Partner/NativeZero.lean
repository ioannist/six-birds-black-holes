import SixBirdsBH.Access.Partner.HistoryReturn
import SixBirdsBH.Access.Partner.Cut

/-! Literal empty gate-prefix/full-Z/free-handler semantics on the ACTUAL early
CD register at the proved cut2. This fixed-width language excludes free native
X rounds; arbitrary fresh-zero extensions remain a separately named adapter. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Exploration.PartnerHistory
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access

abbrev NativeZeroHistory := MultiHistory (terminalZProgram false ([] : List (GateLayer Bool)))
def nativeZeroChart : NativeZeroHistory ≃ EarlyZOutcome :=
  (terminalZOutcome false []).trans twoBasisEquiv

theorem relocate_basis_projector {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (i : I) :
    relocate e (basisState i).matrix=(basisState (e i)).matrix := by
  ext a b
  simp [relocate,basisState,Density.pure,Matrix.vecMulVec,Equiv.symm_apply_eq]

/-- Actual native terminal-Z program word, including the empty-prefix
history dummy coordinates, returned as the physical CD projector. -/
theorem native_zero_program_operator (h : NativeZeroHistory) :
    relocate twoBasisEquiv
      (programWord MultiInstruction.instrument (terminalZProgram false []) h)=
        (basisState (nativeZeroChart h)).matrix := by
  change relocate twoBasisEquiv (programWord MultiInstruction.instrument
    (layerInstructions ([] : List (GateLayer Bool))++[allZInstruction false]) h)=_
  rw [layer_final_word,allZ_operator]
  simp only [layerWordMatrix,Matrix.mul_one]
  exact relocate_basis_projector twoBasisEquiv _

def nativeZeroRecordChart : (BellOutcome × NativeZeroHistory) ≃
    (BellOutcome × EarlyZOutcome) := Equiv.prodCongr (Equiv.refl _) nativeZeroChart

/-- An outcome reindex of the already complete disjoint Bell/Z instrument.
The next theorem identifies every operator with the actual native program. -/
def nativeZeroJointInstrument : Instrument Quad Quad
    (BellOutcome × NativeZeroHistory) (Unit × Unit) where
  op h k := baseInstrument.op (nativeZeroRecordChart h) k
  complete := by
    rw [←baseInstrument.complete]
    exact nativeZeroRecordChart.sum_comp (fun h=>∑ k,(baseInstrument.op h k)ᴴ*baseInstrument.op h k)

theorem native_zero_actual_joint_operator (b : BellOutcome) (h : NativeZeroHistory) :
    nativeZeroJointInstrument.op (b,h) ((),())=
      bellPOVM.effect b ⊗ₖ relocate twoBasisEquiv
        (programWord MultiInstruction.instrument (terminalZProgram false []) h) := by
  rw [native_zero_program_operator]
  change ((1 : CMatrix (Qubit × Qubit) _) ⊗ₖ (basisState (nativeZeroChart h)).matrix)*
    (bellPOVM.effect b ⊗ₖ (1 : CMatrix (Qubit × Qubit) _))=_
  rw [←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

def nativeZeroJointLaw {B : Type*} [Fintype B] [DecidableEq B]
    (f : (BellOutcome × Basis Bool) → B) (d : Bool) : FiniteLaw B :=
  (nativeZeroJointInstrument.outcomeLaw (preparedPhysical d)).push
    (fun h=>f (h.1,terminalZOutcome false [] h.2))

/-- Whole joint raw-record law: the handler reads actual Bell/native outcomes,
not source labels, and is arbitrary on the entire measured record. -/
theorem native_zero_joint_law_return {B : Type*} [Fintype B] [DecidableEq B]
    (f : (BellOutcome × Basis Bool) → B) (d : Bool) :
    nativeZeroJointLaw f d=(originalBaseLaw d).push
      (fun h=>f (h.1,twoBasisEquiv.symm h.2)) := by
  apply FiniteLaw.ext
  intro b
  change (∑ h,if f (h.1,terminalZOutcome false [] h.2)=b then
    nativeZeroJointInstrument.probability h (preparedPhysical d) else 0)=_
  have hp (h : BellOutcome × NativeZeroHistory) :
      nativeZeroJointInstrument.probability h (preparedPhysical d)=
        baseInstrument.probability (nativeZeroRecordChart h) (preparedPhysical d) := rfl
  simp only [hp]
  change (∑ h,if f (h.1,terminalZOutcome false [] h.2)=b then
      baseInstrument.probability (nativeZeroRecordChart h) (preparedPhysical d) else 0)=
    ∑ h,if f (h.1,twoBasisEquiv.symm h.2)=b then baseInstrument.probability h (preparedPhysical d) else 0
  have hd (h : BellOutcome × NativeZeroHistory) :
      f ((nativeZeroRecordChart h).1,twoBasisEquiv.symm (nativeZeroRecordChart h).2)=
        f (h.1,terminalZOutcome false [] h.2) := by
    change f (h.1,twoBasisEquiv.symm (twoBasisEquiv (terminalZOutcome false [] h.2)))=_
    rw [twoBasisEquiv.symm_apply_apply]
  calc
    _=∑ h,if f ((nativeZeroRecordChart h).1,twoBasisEquiv.symm (nativeZeroRecordChart h).2)=b then
        baseInstrument.probability (nativeZeroRecordChart h) (preparedPhysical d) else 0 := by
      apply Finset.sum_congr rfl
      intro h _
      rw [hd]
    _=_ := nativeZeroRecordChart.sum_comp (fun h=>if f (h.1,twoBasisEquiv.symm h.2)=b
      then baseInstrument.probability h (preparedPhysical d) else 0)

/-- Every literal zero-budget code is its actual empty-prefix/full-Z/free-map
experiment; this is syntax coverage, not a factorization-defined class. -/
theorem zero_budget_literal_and_law {B : Type*} [Fintype B] [DecidableEq B]
    (c : GatePrefixJointCode B) (hc : c.gateDepth≤0) (d : Bool) :
    c=freeJointHandler c.handler ∧
      nativeZeroJointLaw c.handler d=(originalBaseLaw d).push
        (fun h=>c.handler (h.1,twoBasisEquiv.symm h.2)) :=
  ⟨zero_budget_code_coverage c hc,native_zero_joint_law_return c.handler d⟩

theorem every_zero_budget_code_supported_split {B : Type*}
    (c : GatePrefixJointCode B) (hc : c.gateDepth≤0) (d : Bool) :
    ∃ h₀ h₁ : SupportedHistory d,
      c.historyRecord d h₀=c.historyRecord d h₁ ∧ qB d h₀≠qB d h₁ := by
  exact every_joint_free_record_split d (fun h=>c.handler (h.1,twoBasisEquiv.symm h.2))

#print axioms native_zero_program_operator
#print axioms native_zero_actual_joint_operator
#print axioms native_zero_joint_law_return
#print axioms zero_budget_literal_and_law
#print axioms every_zero_budget_code_supported_split
end SixBirdsBH.Exploration.PartnerHistory
