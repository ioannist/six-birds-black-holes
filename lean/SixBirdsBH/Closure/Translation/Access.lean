import SixBirdsBH.Closure.CompiledContexts
import SixBirdsBH.Closure.Translation.QuantumOutput
import SixBirdsBH.Access.Partner.OperationalJointRecognition
import SixBirdsBH.Instruments.TargetFirstCriterion

/-! An actual diagnostic joint-access residual on every admitted context and
every whole-record handler. Diagnostic insertion is a DECLARED experiment;
it is not identified with the uninserted Layer law on failed candidates.
The full original C5 identification still needs its actual readout, time and
class compatibility adapter. No universal zero or G0-to-full-class extension
is proved here. The separate quantum predicate uses real selected quantum
outputs and is not identified with classical F37 or coherent hardness. -/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Closure.Translation.Access

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Instruments SixBirdsBH.Decoding
attribute [local instance] Classical.propDecidable

section Diagnostic
variable {I O T V L : Type} [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] [Fintype T] [DecidableEq T]
  [Fintype V] [DecidableEq V] [Fintype L]

/-- Actual probability of an incorrect jointly measured tag, using one
whole-record handler. Zero-probability cells cost zero; no division occurs. -/
def failureScore (M : Instrument I O (T × V) L) (rho : Density I) (f : V → T) : ℝ :=
  (((M.outcomeLaw rho).push (fun z => decide (z.1=f z.2))).mass false)

/-- Independent operational success: every actual wrong-tag Born cell
vanishes. The same handler precedes all declared source inputs. -/
def Recognizes {H : Type} (M : Instrument I O (T × V) L)
    (source : H → Density I) (f : V → T) : Prop :=
  ∀ h t r,t≠f r → M.probability (t,r) (source h)=0

theorem failure_zero_iff (M : Instrument I O (T × V) L) (rho : Density I) (f : V → T) :
    failureScore M rho f=0 ↔ ∀ t r,t≠f r → M.probability (t,r) rho=0 := by
  have hn (z : T × V) : 0≤
      (if decide (z.1=f z.2)=false then M.probability z rho else 0) := by
    split
    · exact M.probability_nonnegative _ _
    · exact le_rfl
  change (∑ z : T × V,if decide (z.1=f z.2)=false then M.probability z rho else 0)=0 ↔ _
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hn z)]
  constructor
  · intro hz t r he
    have h := hz (t,r) (Finset.mem_univ _)
    simpa [he] using h
  · intro hz z _
    by_cases he : z.1=f z.2
    · simp [he]
    · simpa [he] using hz z.1 z.2 he

/-- Probability-one and null-cell conventions agree for the actual
normalized joint diagnostic law, without conditioning on a null outcome. -/
theorem failure_zero_iff_probability_one (M : Instrument I O (T × V) L)
    (rho : Density I) (f : V → T) :
    failureScore M rho f=0 ↔
      (((M.outcomeLaw rho).push (fun z => decide (z.1=f z.2))).mass true)=1 := by
  let p := (M.outcomeLaw rho).push (fun z => decide (z.1=f z.2))
  have ht := p.total
  simp only [Fintype.sum_bool] at ht
  change p.mass false=0 ↔ p.mass true=1
  constructor <;> intro h <;> linarith

end Diagnostic

section Compiled
open SixBirdsBH.Closure.TemporalProgram

variable {P R H A B : Type} {n : ℕ}
  [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]
  [Fintype H] [Nonempty H] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {order : P ≃ Fin n} {cap : ℕ} {F : Fin (n+1) → Type} [∀ t,Fintype (F t)]
  {lim : Limits}
  (Ω K : Sigma F → Type) [∀ i,Fintype (Ω i)] [∀ i,DecidableEq (Ω i)]
  [∀ i,Fintype (K i)] [∀ i,DecidableEq (K i)]
  (support : Sigma F → Finset P)
  (primitive : ∀ i : Sigma F,
    Instrument (Basis (Selected (support i))) (Basis (Selected (support i))) (Ω i) (K i))
  (S : LegalSchedule order)

local notation "ContextC" => Contexts.Context order cap F lim
local notation "OutcomeC" => CompiledContexts.Outcome (order:=order) (cap:=cap) (F:=F) (lim:=lim) Ω
local notation "familyC" => CompiledContexts.family (cap:=cap) (lim:=lim) Ω K support primitive S

/-- ALL independently admitted contexts and ALL free handlers. Neither
success nor a source/diagnostic/access test occurs in this carrier. -/
abbrev Record := Σ c : ContextC,OutcomeC c → A × B

/-- A declared actual sharp joint diagnostic, followed by the actual
complete compiled context. Only the physical P factor is measured; the
entire inaccessible reference remains untouched. This inserted experiment
is not assumed equal to the uninserted Layer source/history. -/
def experiment (tag : FinitePOVM (Basis P) (A × B))
    (sharp : ∀ q,tag.effect q*tag.effect q=tag.effect q) (c : ContextC) :=
  ((luders tag sharp).withReference R).comp ((familyC c).withReference R)

/-- Uniform access to the independently specified actual joint diagnostic
tags. One context and one handler precede ALL source inputs. The decoder
gets only its complete actual visible record, never h or private Kraus data. -/
def ActualDiagnosticAccess (tag : FinitePOVM (Basis P) (A × B))
    (sharp : ∀ q,tag.effect q*tag.effect q=tag.effect q)
    (source : H → Density (R × Basis P)) : Prop :=
  ∃ r : Record (order:=order) (cap:=cap) (lim:=lim) (A:=A) (B:=B) Ω,
    Recognizes (experiment Ω K support primitive S tag sharp r.1) source r.2

/-- Finite data-dependent residual. The success filter belongs ONLY to the
residual evaluation; the admitted Record class above contains every handler. -/
def diagnosticDefect (tag : FinitePOVM (Basis P) (A × B))
    (sharp : ∀ q,tag.effect q*tag.effect q=tag.effect q)
    (source : H → Density (R × Basis P)) : ℕ :=
  (Finset.univ.filter (fun r : Record (order:=order) (cap:=cap) (lim:=lim) (A:=A) (B:=B) Ω =>
    ∀ h : H,failureScore (experiment Ω K support primitive S tag sharp r.1) (source h) r.2=0)).card

/-- Exact residual translation on the full declared class. This proves no
numerical zero and does not identify the declared diagnostic with C5. -/
theorem diagnostic_defect_zero_iff (tag : FinitePOVM (Basis P) (A × B))
    (sharp : ∀ q,tag.effect q*tag.effect q=tag.effect q)
    (source : H → Density (R × Basis P)) :
    diagnosticDefect (cap:=cap) (lim:=lim) Ω K support primitive S tag sharp source=0 ↔
      ¬ActualDiagnosticAccess (cap:=cap) (lim:=lim) Ω K support primitive S tag sharp source := by
  rw [diagnosticDefect,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  constructor
  · intro hz
    rintro ⟨r,hr⟩
    apply hz (Finset.mem_univ r)
    intro h
    exact (failure_zero_iff _ _ _).mpr (hr h)
  · intro hn r _ hr
    apply hn
    refine ⟨r,?_⟩
    intro h
    exact (failure_zero_iff _ _ _).mp (hr h)

/-- A successful sharp diagnostic earns the original uninserted branch
return on THIS source, retaining all reference matrix entries. No such
nondisturbance/return is assigned to failed candidates. -/
theorem successful_compiled_branch_return (tag : FinitePOVM (Basis P) (A × B))
    (sharp : ∀ q,tag.effect q*tag.effect q=tag.effect q)
    (source : H → Density (R × Basis P))
    (r : Record (order:=order) (cap:=cap) (lim:=lim) (A:=A) (B:=B) Ω) :
    (∀ h,failureScore (experiment Ω K support primitive S tag sharp r.1) (source h) r.2=0) ↔
      ∀ h q o,(experiment Ω K support primitive S tag sharp r.1).branch (q,o) (source h).matrix =
        if q=r.2 o then ((familyC r.1).withReference R).branch o (source h).matrix else 0 := by
  have hp := SixBirdsBH.P9FinitePVMTargetFirst.target_first_catalog_iff
    ((familyC r.1).withReference R) (referencePOVM (R:=R) tag)
    (reference_povm_projective tag sharp) r.2 source
  simpa only [experiment,reference_luders,failure_zero_iff] using hp

end Compiled

section PhysicalPartner
open SixBirdsBH.Access SixBirdsBH.Exploration.PartnerHistory
open SixBirdsBH.P3InfallerRecognition SixBirdsBH.P3InfallerDecoderReduction
open SixBirdsBH.P3EarlierBinaryJointAccess

variable {O V X Y K L : Type} [Fintype O] [DecidableEq O]
  [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype K] [Fintype L]

private theorem partner_score_iff (N : Instrument BellOutcome O X K)
    (E : Instrument EarlyZOutcome V Y L) (f : X × Y → Bool × Qubit) :
    (∀ d : Bool,failureScore (earlier N E) (preparedPhysical d) f=0) ↔
      BinaryRecognized N E (fun r => (f r).1) ∧
      PartnerRecognized N E (fun r => (f r).2) := by
  simp only [failure_zero_iff]
  constructor
  · intro h
    constructor
    · intro d b t x y hn
      exact h d (b,t) (x,y) (fun he => hn (congrArg Prod.fst he))
    · intro d b t x y hn
      exact h d (b,t) (x,y) (fun he => hn (congrArg Prod.snd he))
  · rintro ⟨ha,hb⟩ d ⟨b,t⟩ ⟨x,y⟩ hn
    by_cases he : b=(f (x,y)).1
    · exact hb d b t x y (fun ht => hn (Prod.ext he ht))
    · exact ha d b t x y he

/-- Concrete actual original-cut recognition, not arbitrary tags named
physical. The accepted source adapter includes the actual formation average.
Its scope is the cut2 retained physical marginal; E_F is already traced. -/
theorem partner_original_score_iff (N : Instrument BellOutcome O X K)
    (E : Instrument EarlyZOutcome V Y L) (f : X × Y → Bool × Qubit) :
    (∀ d : Bool,failureScore (earlier N E)
      (((originalFull d 2).marginalRight).reindex physicalChart) f=0) ↔
      BinaryRecognized N E (fun r => (f r).1) ∧
      PartnerRecognized N E (fun r => (f r).2) := by
  simp_rw [original_physical_return _ 2 (by decide)]
  exact partner_score_iff N E f

/-- The actual original separate binary/partner diagnostics are equivalent
to one whole-record joint-tag decoder at precisely the accepted N/E scope.
No inference from unrelated marginal laws or full-class compatibility occurs. -/
theorem partner_separate_access_iff (N : Instrument BellOutcome O X K)
    (E : Instrument EarlyZOutcome V Y L) :
    (∃ f : X × Y → Bool × Qubit,∀ d : Bool,failureScore (earlier N E)
      (((originalFull d 2).marginalRight).reindex physicalChart) f=0) ↔
    (∃ (alpha : X × Y → Bool) (beta : X × Y → Qubit),
      (∀ b x y,b≠alpha (x,y) →
        (SixBirdsBH.P3WholeBinaryRecognition.diagnostic N E).probability
          (b,(x,y)) (preparedPhysical false)=0) ∧
      (∀ d t x y,t≠beta (x,y) →
        (jointTarget N E).probability (t,(x,y)) (preparedPhysical d)=0)) := by
  rw [SixBirdsBH.P3OperationalJointRecognition.operational_joint_recognition_iff]
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨(fun r => (f r).1),(fun r => (f r).2),(partner_original_score_iff N E f).mp hf⟩
  · rintro ⟨alpha,beta,ha,hb⟩
    refine ⟨(fun r => (alpha r,beta r)),?_⟩
    exact (partner_original_score_iff N E _).mpr ⟨ha,hb⟩

end PhysicalPartner

section Quantum
open SixBirdsBH.Limits.NativeWordSource

variable {P H D : Type} {m : ℕ} [Fintype P] [DecidableEq P]
  [Fintype H] [Nonempty H] [Fintype D] [DecidableEq D]
  {order : P ≃ Fin (m+1)} {F : Fin (m+2) → Type} [∀ t,Fintype (F t)]
  (Ω K : Sigma F → Type) [∀ i,Fintype (Ω i)] [∀ i,DecidableEq (Ω i)]
  [∀ i,Fintype (K i)] [∀ i,DecidableEq (K i)]
  (support : Sigma F → Finset P)
  (primitive : ∀ i : Sigma F,
    Instrument (Basis (Selected (support i))) (Basis (Selected (support i))) (Ω i) (K i))

/-- Separate quantum-instrument access in its actual selected-output
language. One native code precedes every source input. This is not classical
joint-tag access, a hardness predicate, or a quantum AMPS compatibility claim. -/
def QuantumInstrumentAccess (S : NativeSchedule order) (t : Fin (m+2))
    (cap depth : ℕ) (source : H → Density (Basis D × Basis P)) : Prop :=
  ∃ c : QuantumCode (Radiation order t.val) D cap depth,∀ h,
    QuantumOutput.dropHole (QuantumOutput.nativeCodeAtCut Ω K support primitive S t c (source h)) =
      bellDensity (Basis D)

theorem quantum_instrument_access_iff (S : NativeSchedule order) (t : Fin (m+2))
    (cap depth : ℕ) (source : H → Density (Basis D × Basis P)) :
    QuantumInstrumentAccess Ω K support primitive S t cap depth source ↔
      ∃ c : QuantumCode (Radiation order t.val) D cap depth,∀ h,
        QuantumExactSuccess (QuantumOutput.dropHole ((source h).reindex
          (QuantumOutput.currentChart t))) c := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,fun h => ?_⟩
    exact ((QuantumOutput.native_code_fidelity_return Ω K support primitive S t c (source h) 0).2.1).mp (hc h)
  · rintro ⟨c,hc⟩
    refine ⟨c,fun h => ?_⟩
    exact ((QuantumOutput.native_code_fidelity_return Ω K support primitive S t c (source h) 0).2.1).mpr (hc h)

end Quantum

#print axioms failureScore
#print axioms Recognizes
#print axioms failure_zero_iff
#print axioms failure_zero_iff_probability_one
#print axioms Record
#print axioms experiment
#print axioms ActualDiagnosticAccess
#print axioms diagnosticDefect
#print axioms diagnostic_defect_zero_iff
#print axioms successful_compiled_branch_return
#print axioms partner_original_score_iff
#print axioms partner_separate_access_iff
#print axioms QuantumInstrumentAccess
#print axioms quantum_instrument_access_iff

end SixBirdsBH.Closure.Translation.Access
