import SixBirdsBH.Closure.Smoothness.NormalProgrammePattern
import SixBirdsBH.Closure.Smoothness.NormalProgrammeWires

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
open HeldDiary

attribute [local instance] readSet readEq spentSet spentEq
variable (g : ∀ t, L t → inside f) (c : Contexts.Context (schedule f) cap (menu L) lim)
  {E : Fin (need c) → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
  {D : Cells E → Type} [∀ j, Fintype (D j)]

abbrev Records := CompiledContexts.Outcome (report g) c

/-- The good summand, with the original reference outside the
controller and *all* source factors restored to their original chart. -/
def nativeLaw (R : Type) [Fintype R] [DecidableEq R] :=
  chartInstrument (chart f R).symm
    ((CompiledContexts.family (report g) (waste g) (wires g) (portOp g) (idle (schedule f))
      c).withReference (Qubit × R))

def pulseCount (cap f : ℕ) (lim : Limits) :=
  NormalProgrammeWord.cap (padding cap (f+5) lim) f

def runWith (B : ∀ j, Instrument (Inlet f R) (Inlet f R) (Records g c) (D j))
    (X : Density (Inlet f R)) : CQ (Records g c) (Inlet f R) := by
  classical
  exact sectors (supply E (tune (pulseCount cap f lim))) (fun _ => none)
    (nativeLaw g c R) B X

theorem warm (B : ∀ j, Instrument (Inlet f R) (Inlet f R) (Records g c) (D j))
    (X : Density (Inlet f R)) :
    halfDistance (runWith g c B X) (deliver (nativeLaw g c R) X.matrix) ≤ allowance := by
  classical
  have hn := (uniform c (A:=E) (fun _ => X) (nativeLaw g c R)).1
  have hc := (NormalProgrammeWord.cover (padding cap (f+5) lim) f).2.2.2.2.2.2
  let p := tune (pulseCount cap f lim)
  have he := defects (E:=E) p
  rw [Fintype.card_fin] at he
  unfold runWith
  exact (driven _ _ _ _ _).trans (he.trans ((mul_le_mul_of_nonneg_right
    (by exact_mod_cast hn : (need c:ℝ) ≤ pulseCount cap f lim)
    (by linarith [p.pos] : 0 ≤ 6*p.b)).trans hc))

end Console

#print axioms Console.warm
end SixBirdsBH.Closure.Smoothness.NormalProgramme
