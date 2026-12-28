import SixBirdsBH.Closure.Smoothness.NormalProgrammePorts
import SixBirdsBH.Closure.Smoothness.NormalProgrammeThermal

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalProgramme
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1520000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords FilteredPortSource MatchedPortReadouts
  InstalledReadouts
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

namespace Console
open PhysicalProcessor SpectralContact CompleteSuffix
variable [DecidableEq C] [DecidableEq K]
open SixBirdsBH.Closure SixBirdsBH.Decoding TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
attribute [local instance] Classical.propDecidable
variable {P : Type} [Fintype P] [DecidableEq P]
  {order : P ≃ Fin n} {cap a : ℕ} {B : Fin (n+1) → Type}
  [∀ t, Fintype (B t)] {lim : Limits}
variable {f : ℕ} {L : Fin (f+5+1) → Type}
    [∀ t, Fintype (L t)]

/-- The fixed original catalogue. Entries other than the unique
two-site instruction at t=2 can use only the retained inside ports. -/
abbrev menu (L : Fin (f+5+1) → Type) (t : Fin (f+5+1)) :=
  {_i : L t // t.val ≤ 2} ⊕ {_u : Unit // t.val = 2}

abbrev inside (f : ℕ) :=
  {d : InstrumentData f // d.wires ⊆ {aPort f,aFlag f}}

def crossed (x : Sigma (menu L)) := x.2.isRight

def catalogue (g : ∀ t, L t → inside f) (x : Sigma (menu L)) : InstrumentData f :=
  Sum.elim (fun i => (g x.1 i.val).val) (fun _ => macroData f) x.2

omit [∀ t, Fintype (L t)] in
theorem legal_ports (g : ∀ t, L t → inside f) (x : Sigma (menu L)) :
    if crossed x then x.1.val = 2 ∧ catalogue g x = macroData f
    else x.1.val ≤ 2 ∧ (catalogue g x).wires ⊆ {aPort f,aFlag f} := by
  rcases x with ⟨t,i|i⟩
  · exact ⟨i.property,(g t i.val).property⟩
  · exact ⟨i.property,rfl⟩

abbrev schedule (f : ℕ) := Equiv.refl (PortIndex f)
variable (g : ∀ t, L t → inside f)
abbrev report (x : Sigma (menu L)) := (catalogue g x).V
abbrev waste (x : Sigma (menu L)) := (catalogue g x).U
abbrev wires (x : Sigma (menu L)) := (catalogue g x).wires

local instance readSet (x : Sigma (menu L)) : Fintype (report g x) := (catalogue g x).obs
local instance readEq (x : Sigma (menu L)) : DecidableEq (report g x) := (catalogue g x).seen
local instance spentSet (x : Sigma (menu L)) : Fintype (waste g x) := (catalogue g x).hidden
local instance spentEq (x : Sigma (menu L)) : DecidableEq (waste g x) := (catalogue g x).index

def portOp (x : Sigma (menu L)) :
    Instrument (Basis (Selected (wires g x))) (Basis (Selected (wires g x)))
      (report g x) (waste g x) :=
  (catalogue g x).op

theorem declared (c : Contexts.Context (schedule f) cap (menu L) lim)
    (h : VisibleHistory (report g) c.2.val) (X : CMatrix (R × Basis (PortIndex f)) _) :
    ((CompiledContexts.family (report g) (waste g) (wires g) (portOp g) (idle (schedule f)) c
      ).withReference R).branch (((),h),()) X =
      ((Instrument.ofChannel (discard (P:=PortIndex f) c.1.val)).withReference R).branch ()
        (branchFold (fun i =>
          (lower (order:=schedule f) (a:=c.1.val) (report g) (waste g) (wires g) (portOp g)
            crossed i).withReference R)
          c.2.val h (((Instrument.ofChannel (TemporalSource.prepare (P:=PortIndex f) c.1.val)
            ).withReference R).branch () X)) :=
  whole_history (report g) (waste g) (wires g) (portOp g) crossed c h X

end Console

#print axioms Console.legal_ports
#print axioms Console.declared
end SixBirdsBH.Closure.Smoothness.NormalProgramme
