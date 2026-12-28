import SixBirdsBH.Closure.Smoothness.NormalProgrammeDevice
import SixBirdsBH.Closure.CompiledContexts
import SixBirdsBH.Closure.Smoothness.NormalProgrammeBank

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

def idle (order : P ≃ Fin n) : LegalSchedule order := ⟨fun _ => []⟩

theorem idle_step (t : Fin n) : (idle order).stepPhysical t = 1 := by
  let e := cutBasisEquiv (physicalCut order t.val)
  have he := congrArg (relocate e.symm) ((idle order).stepPhysical_cut t)
  change relocate e.symm (relocate e _) = relocate e.symm
    ((1 : CMatrix (Basis (Radiation order t.val)) _) ⊗ₖ
      (1 : CMatrix (Basis (Hole order t.val)) _)) at he
  simpa only [relocate_symm,Matrix.one_kronecker_one,relocate_one] using he

variable (Ω W : Sigma B → Type) [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
  [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
  (s : Sigma B → Finset P)
  (M : ∀ i : Sigma B,
    Instrument (Basis (Selected (s i))) (Basis (Selected (s i))) (Ω i) (W i))

theorem handoff (t : Fin n) (h : PUnit) :
    (instruction Ω W s M (idle order) (tick (a:=a) (F:=B) t)).op h () = 1 := by
  rw [tick_operator, idle_step, augmentedMatrix_one]

/-- One command in the controller of the released wires only, including
the preassigned pool. All other owner factors stay at identity. -/
def released (order : P ≃ Fin n) (a t : ℕ)
    (i : MultiInstruction (Radiation order t ⊕ Fin a)) :=
  chartInstrument (nativeChart order a t).symm
    ((cleanDevice i.instrument).withReference (Basis (Hole order t)))

/-- An inside command in its declared chart. The separated macro instead
uses the signed four-bit circuit and its private synchronized bank.
Its ideal support family M is evaluated by that circuit, before extension. -/
def atSupport (two : Sigma B → Bool) (a : ℕ) (i : Sigma B) :=
  physicalExtension a (localPhysicalInstrument (s i)
    (if two i then M i else cleanDevice (M i)))

def lower (two : Sigma B → Bool) : (i : Action order a B) →
    Instrument (Physical P a) (Physical P a) (Outcome Ω i) (Hidden W i)
  | .inl _ =>
    { op := fun _ _ => 1
      complete := by simp [Outcome,Hidden] }
  | .inr (.inl ⟨t,i⟩) => released order a t.val i
  | .inr (.inr i) => atSupport Ω W s M two a i

theorem agreement (two : Sigma B → Bool) :
    lower (order:=order) (a:=a) Ω W s M two = instruction Ω W s M (idle order) := by
  funext i
  rcases i with t | (⟨t,i⟩ | i)
  · have h : (fun (_ : PUnit) (_ : Unit) => (1 : CMatrix (Physical P a) _)) =
      (instruction Ω W s M (idle order) (tick (a:=a) (F:=B) t)).op := by
      funext o k
      cases k
      exact (handoff Ω W s M t o).symm
    simp only [tick,instruction] at h
    simp only [lower,instruction,Instrument.mk.injEq]
    exact h
  · rfl
  · simp only [lower,atSupport,cleanDevice_eq,ite_self,instruction]

end Console

#print axioms Console.idle_step
#print axioms Console.handoff
#print axioms Console.agreement
end SixBirdsBH.Closure.Smoothness.NormalProgramme
