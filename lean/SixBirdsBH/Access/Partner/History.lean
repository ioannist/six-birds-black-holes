import SixBirdsBH.Access.Partner.Source
import SixBirdsBH.Access.Partner.SharpSupport
import SixBirdsBH.Decoding.TerminalZ

/-! STAGED, NOT KERNEL-CHECKED. Actual sequential histories and the literal
original C.5 prefix/full-Z/free-handler syntax. Source-law return is NOT
replaced by an assertion that unperformed incompatible measurements coexist. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Exploration.PartnerHistory
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access

abbrev BellOutcome := Qubit × Qubit
abbrev EarlyZOutcome := Qubit × Qubit
abbrev RawHistory := Qubit × (BellOutcome × EarlyZOutcome)

/-- Physically perform the declared pulled-back partner Luders instrument,
THEN the disjoint full Bell and full early Z instruments. F remains traced
and inaccessible; no source law or support has been installed as a field. -/
def targetFirst :=
  (partnerLuders.withReference (Qubit × Qubit)).comp baseInstrument

def actualHistoryLaw (d : Bool) : FiniteLaw RawHistory :=
  targetFirst.outcomeLaw (preparedPhysical d)

/-- Only actually supported measured outcomes belong to the common carrier. -/
def SupportedHistory (d : Bool) := {h : RawHistory // 0<(actualHistoryLaw d).mass h}

def qA (d : Bool) (h : SupportedHistory d) : BellOutcome := h.val.2.1
def qB (d : Bool) (h : SupportedHistory d) : Qubit := h.val.1

def originalBaseLaw (d : Bool) := baseInstrument.outcomeLaw (preparedPhysical d)

variable (K : Type*)
/-- Literal finite universal placed-gate prefix, mandatory full computational
Z, unrestricted processing of the ENTIRE exterior/infall record. This is a
code constructor with operational denotation, not a factorization-defined
admissibility predicate. OneGate includes T. Native primitive X rounds are
not constructors of the prefix; converting them requires paid H gates. -/
structure GatePrefixJointCode where
  gatePrefix : List (GateLayer Bool)
  handler : (BellOutcome × Basis Bool) → K

variable {K}

def GatePrefixJointCode.gateDepth (c : GatePrefixJointCode K) := c.gatePrefix.length

theorem empty_prefix_of_zero_budget (c : GatePrefixJointCode K)
    (hc : c.gateDepth≤0) : c.gatePrefix=[] := by
  apply List.length_eq_zero_iff.mp
  exact Nat.eq_zero_of_le_zero hc

/-- Actual existing native terminal-Z operational denotation of the exterior
component. The full joint Bell/native chart still needs its source-law join. -/
def GatePrefixJointCode.exteriorProgram (c : GatePrefixJointCode K) :=
  terminalZProgram false c.gatePrefix

theorem GatePrefixJointCode.resource_return (c : GatePrefixJointCode K) :
    multiGateDepth c.exteriorProgram=c.gateDepth ∧
      multiMeasurementRounds c.exteriorProgram=1 ∧
        multiDepth c.exteriorProgram=c.gateDepth+1 := by
  exact terminal_z_cost false c.gatePrefix

/-- The classical function is unrestricted on BOTH measured records. No
postprocessing budget can be bypassed because none is imposed. This definition
becomes the actual source record only after the explicit law-return theorem. -/
def GatePrefixJointCode.historyRecord (c : GatePrefixJointCode K) (d : Bool)
    (h : SupportedHistory d) : K :=
  c.handler (qA d h,twoBasisEquiv.symm h.val.2.2)

/-- Arbitrary output types/maps are permitted by the literal constructor. -/
def freeJointHandler (f : (BellOutcome × Basis Bool) → K) : GatePrefixJointCode K :=
  ⟨[],f⟩

theorem free_handler_gate_depth (f : (BellOutcome × Basis Bool) → K) :
    (freeJointHandler f).gateDepth=0 := rfl

/-- Every zero-budget code is literally the empty-prefix constructor with
its own unrestricted handler. No enumeration or restricted function whitelist. -/
theorem zero_budget_code_coverage (c : GatePrefixJointCode K) (hc : c.gateDepth≤0) :
    c=freeJointHandler c.handler := by
  cases c with
  | mk gatePrefix handler =>
    have hp : gatePrefix=[] := empty_prefix_of_zero_budget ⟨gatePrefix,handler⟩ hc
    subst gatePrefix
    rfl

/-- A SHARP coarsening specification is an equality of effects on ALL inputs,
not equality of one source's Bell outcome distribution. This is the separate
broader refinement target, not asserted automatically for every C.5 protocol. -/
def SharpJointCoarsening {O Ω L : Type*} [Fintype O] [DecidableEq O]
    [Fintype Ω] [DecidableEq Ω] [Fintype L]
    (M : Instrument Quad O Ω L) (bell : Ω → BellOutcome) (earlyZ : Ω → EarlyZOutcome) : Prop :=
  (∀ b,(∑ h,if bell h=b then (∑ k,(M.op h k)ᴴ*M.op h k) else 0)=
      bellPOVM.effect b ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) ∧
  (∀ z,(∑ h,if earlyZ h=z then (∑ k,(M.op h k)ᴴ*M.op h k) else 0)=
      (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) ⊗ₖ (basisPOVM (Qubit × Qubit)).effect z)

#print axioms empty_prefix_of_zero_budget
#print axioms GatePrefixJointCode.resource_return
#print axioms free_handler_gate_depth
#print axioms zero_budget_code_coverage

/- Remaining ACTUAL returns before any F37 claim:
- SOURCE's derived blocks must give actualHistoryLaw.mass(t,(b,z))=
  if z.1=z.2 then1/16else0, and its qA/Z push must equal originalBaseLaw.
- Prove the full recorded PHYSICAL density return (F excluded), then arbitrary
  physical continuation laws; never claim the original full purified state was
  unchanged or a simultaneous incompatible P_t/Z instrument was implemented.
- Exhibit the original cut2 radiation chart and prove the zero-prefix native
  terminal-Z/Bell semantics returns the raw base law. Then the code constructor
  coverage above supplies ALL original fixed-width free joint handlers.
- Infer supported split histories (0,b,z),(1,b,z) FOR EVERY code, with actual
  support proved from source arithmetic, and instantiate F37 on that H.
- Declared fresh-zero ancillas can be added by tensoring their deterministic Z
  bits. They are not silently included in this fixed two-wire constructor.
- The generic SharpJointCoarsening bridge needs grouped Gram=sum baseEffect,
  then the REFINEMENT lemma, plus any exact common-noise carrier required for
  intrinsically stochastic refinement records. No finite universal seed for
  arbitrary real refinement probabilities is asserted.
- The distinct source-wise outcome-distribution-preserving class has NOT been
  proved a subset of SharpJointCoarsening, and must not inherit its result. -/
end SixBirdsBH.Exploration.PartnerHistory
