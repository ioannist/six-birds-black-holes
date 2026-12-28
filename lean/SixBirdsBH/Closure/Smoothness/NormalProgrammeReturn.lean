import SixBirdsBH.Closure.Smoothness.NormalProgrammeLaw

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

omit [DecidableEq C] [DecidableEq K] in
theorem chart_block (e : I ≃ J) (M : Instrument J J C K) (X : CMatrix I I) (o : C) :
    relocate e ((chartInstrument e.symm M).branch o X) = M.branch o (relocate e X) := by
  simp only [Instrument.branch,krausMap,chartInstrument,relocate_sum,relocate_mul,
    relocate_adjoint,relocate_inverse]

/-- Every visible history and reference matrix unit in the comparator
of Console.original, in the unaltered TemporalSource chart. -/
theorem terminal (h : VisibleHistory (report g) c.2.val)
    (X : CMatrix (Inlet f R) (Inlet f R)) :
    relocate (chart f R) (deliver (nativeLaw g c R) X (((),h),())) =
      ((Instrument.ofChannel (discard (P:=PortIndex f) c.1.val)).withReference
        (Qubit × R)).branch ()
        (branchFold (fun i =>
          (lower (order:=schedule f) (a:=c.1.val) (report g) (waste g) (wires g) (portOp g)
            crossed i).withReference (Qubit × R))
          c.2.val h (((Instrument.ofChannel (TemporalSource.prepare (P:=PortIndex f) c.1.val)
            ).withReference (Qubit × R)).branch () (relocate (chart f R) X))) := by
  unfold deliver nativeLaw
  rw [chart_block]
  exact declared g c h _

end Console

#print axioms Console.chart_block
#print axioms Console.terminal
end SixBirdsBH.Closure.Smoothness.NormalProgramme
