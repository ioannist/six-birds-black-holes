import SixBirdsBH.Closure.Contexts
import SixBirdsBH.Closure.TemporalSource
import SixBirdsBH.Closure.NativeEvolution
import SixBirdsBH.Closure.ChronologyRows
import SixBirdsBH.Closure.RecordSource
import SixBirdsBH.Foundation.ClockLaw

/-! The actual admitted context class is compiled on one original physical
input/output carrier. Each context prepares its own fresh ancillary pool,
executes its actual chronology, and traces the pool only at its declared end.
The independently constructed full-support setting law chooses ONE whole
context. The latent source label is not inserted into the visible record.
All formation/reference wires remain untouched quantum spectators. -/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Closure.CompiledContexts

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Instruments SixBirdsBH.Decoding
open SixBirdsBH.Closure.TemporalProgram
attribute [local instance] Classical.propDecidable

variable {P : Type} {n : ℕ} [Fintype P] [DecidableEq P]
  {order : P ≃ Fin n} {cap : ℕ} {F : Fin (n+1) → Type}
  [∀ t, Fintype (F t)] {lim : Limits}

abbrev Context := Contexts.Context order cap F lim

abbrev Outcome (Ω : Sigma F → Type) (c : Context (order:=order) (cap:=cap) (F:=F) (lim:=lim)) :=
  (Unit × TemporalSource.VisibleHistory Ω c.2.val) × Unit

abbrev Hidden (K : Sigma F → Type) (c : Context (order:=order) (cap:=cap) (F:=F) (lim:=lim)) :=
  (Unit × TemporalSource.PrivateHistory K c.2.val) × Basis (Fin c.1.val)

variable (Ω K : Sigma F → Type) [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  (support : Sigma F → Finset P)
  (primitive : ∀ i : Sigma F,
    Instrument (Basis (Selected (support i))) (Basis (Selected (support i))) (Ω i) (K i))

instance outcomeFintype (c : Context (order:=order) (cap:=cap) (F:=F) (lim:=lim)) :
    Fintype (Outcome Ω c) := by unfold Outcome; infer_instance
instance outcomeDecidable (c : Context (order:=order) (cap:=cap) (F:=F) (lim:=lim)) :
    DecidableEq (Outcome Ω c) := Classical.decEq _
instance hiddenFintype (c : Context (order:=order) (cap:=cap) (F:=F) (lim:=lim)) :
    Fintype (Hidden K c) := by unfold Hidden; infer_instance

/-- No source-return, admissibility or target conclusion is a constructor
field: this is the literal checked original-source compilation. -/
def family (S : LegalSchedule order) (c : Context (order:=order) (cap:=cap) (F:=F) (lim:=lim)) :
    Instrument (Basis P) (Basis P) (Outcome Ω c) (Hidden K c) :=
  TemporalSource.realized Ω K support primitive S c.2.val

/-- The full CQ branch, not just a scalar record distribution, comes from
fresh preparation, actual instruction composition and the final trace. -/
theorem family_reference_branch {R : Type} [Fintype R] [DecidableEq R]
    (S : LegalSchedule order) (c : Context (order:=order) (cap:=cap) (F:=F) (lim:=lim))
    (h : TemporalSource.VisibleHistory Ω c.2.val) (X : CMatrix (R × Basis P) _) :
    ((family Ω K support primitive S c).withReference R).branch (((),h),()) X =
      ((Instrument.ofChannel (TemporalSource.discard (P:=P) c.1.val)).withReference R).branch ()
        (branchFold
          (fun i => (TemporalSource.instruction Ω K support primitive S i).withReference R)
          c.2.val h
          (((Instrument.ofChannel (TemporalSource.prepare (P:=P) c.1.val)).withReference R).branch () X)) :=
  TemporalSource.realized_reference_branch Ω K support primitive S c.2.val h X

/-- All handlers of the whole record are free; final output discard does
not alter any of their actual Born laws. -/
theorem whole_handler_return {B : Type} [Fintype B] [DecidableEq B]
    (S : LegalSchedule order) (c : Context (order:=order) (cap:=cap) (F:=F) (lim:=lim))
    (f : TemporalSource.VisibleHistory Ω c.2.val → B) (rho : Density (Basis P)) :
    ((family Ω K support primitive S c).outcomeLaw rho).push (fun h => f h.1.2) =
      ((TemporalSource.program Ω K support primitive S c.2.val).outcomeLaw
        ((TemporalSource.prepare c.1.val).apply rho)).push f :=
  TemporalSource.readout_return Ω K support primitive S c.2.val f rho

/-- Every premise of the temporal chain return is constructed from the
actual visible histories. No current-profile Markov condition is supplied. -/
theorem whole_handler_history_return {B : Type} [Fintype B] [DecidableEq B]
    (S : LegalSchedule order) (c : Context (order:=order) (cap:=cap) (F:=F) (lim:=lim))
    (f : TemporalSource.VisibleHistory Ω c.2.val → B) (rho : Density (Basis P)) :
    (ChronologyRows.chronologyChainLaw
      (TemporalSource.instruction Ω K support primitive S) c.2.val
      ((TemporalSource.prepare c.1.val).apply rho)).push f =
        ((family Ω K support primitive S c).outcomeLaw rho).push (fun h => f h.1.2) := by
  rw [ChronologyRows.chronology_chainLaw_eq,whole_handler_return]
  rfl

/-- Constructed solely from independently fixed syntax and resources. -/
def setting : FiniteLaw (Context (order:=order) (cap:=cap) (F:=F) (lim:=lim)) :=
  FiniteLaw.uniform _

theorem setting_positive (c : Context (order:=order) (cap:=cap) (F:=F) (lim:=lim)) :
    0 < (setting (order:=order) (cap:=cap) (F:=F) (lim:=lim)).mass c := by
  change 0 < (Fintype.card (Context (order:=order) (cap:=cap) (F:=F) (lim:=lim)) : ℝ)⁻¹
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

variable {H R : Type} [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R]

/-- The actual common source/record law retains the whole original quantum
source at the instrument input, including inaccessible formation reference. -/
def law (S : LegalSchedule order) (mu : FiniteLaw H) (rho : H → Density (R × Basis P)) :
    FiniteLaw (H × Sigma (Outcome (order:=order) (cap:=cap) (F:=F) (lim:=lim) Ω)) :=
  RecordSource.law mu setting (fun c => (family Ω K support primitive S c).withReference R) rho

theorem law_mass (S : LegalSchedule order) (mu : FiniteLaw H)
    (rho : H → Density (R × Basis P)) (h : H) (c : Context (order:=order) (cap:=cap) (F:=F) (lim:=lim))
    (r : Outcome Ω c) :
    (law (cap:=cap) (lim:=lim) Ω K support primitive S mu rho).mass (h,⟨c,r⟩) =
      mu.mass h * setting.mass c *
        ((family Ω K support primitive S c).withReference R).probability r (rho h) :=
  RecordSource.law_mass mu setting _ rho h c r

/-- Experimental settings are independent of the latent physical source,
as a theorem of the actual compiled instruments and setting construction. -/
theorem source_setting_independent (S : LegalSchedule order) (mu : FiniteLaw H)
    (rho : H → Density (R × Basis P)) (h : H) (c : Context (order:=order) (cap:=cap) (F:=F) (lim:=lim)) :
    ((law (cap:=cap) (lim:=lim) Ω K support primitive S mu rho).push
      (fun x => (x.1,x.2.1))).mass (h,c) = mu.mass h * setting.mass c :=
  RecordSource.source_context_mass mu setting _ rho h c

theorem supported_nonempty (S : LegalSchedule order) (mu : FiniteLaw H)
    (rho : H → Density (R × Basis P)) :
    Nonempty {x // 0 < (law (cap:=cap) (lim:=lim) Ω K support primitive S mu rho).mass x} :=
  RecordSource.supported_carrier_nonempty mu setting _ rho

/-- Conditioning the setting of the same actual compiled experiment returns
the original context law. No product of incompatible context outcomes occurs. -/
theorem context_law_return (S : LegalSchedule order) (rho : Density (R × Basis P))
    (c : Context (order:=order) (cap:=cap) (F:=F) (lim:=lim)) :
    (((TaggedInstrument.tagInstrument setting
      (fun d => (family Ω K support primitive S d).withReference R)).outcomeLaw rho).posterior
        Sigma.fst c) =
      (((family Ω K support primitive S c).withReference R).outcomeLaw rho).push (Sigma.mk c) :=
  TaggedInstrument.supported_context_law setting _ rho c (setting_positive c)

#print axioms Context
#print axioms Outcome
#print axioms Hidden
#print axioms outcomeFintype
#print axioms outcomeDecidable
#print axioms hiddenFintype
#print axioms family
#print axioms family_reference_branch
#print axioms whole_handler_return
#print axioms whole_handler_history_return
#print axioms setting
#print axioms setting_positive
#print axioms law
#print axioms law_mass
#print axioms source_setting_independent
#print axioms supported_nonempty
#print axioms context_law_return

end SixBirdsBH.Closure.CompiledContexts
