import SixBirdsBH.Closure.Smoothness.GuardedOperandCurrent

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.ProtectedReader
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords WholeRadiationChart
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open Filter
open scoped Topology
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 1650000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {u d δ : ℝ}
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

open NormalProgramme NormalProgramme.Console
open SixBirdsBH.Decoding PhysicalProcessor SpectralContact

namespace Mail

open SixBirdsBH.Closure TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
open Classical
variable {f cap a : ℕ} {Z V W Y : Type}
attribute [local instance] readSet readEq spentSet spentEq
open Contexts


open SixBirdsBH.Access.TerminalField
open Executed

namespace Motor

/-- Occupy the generator before passing any operator to the reference
    extension. The other wires are transported by identity. -/
def arm : (i : Letter f a) → Pointer i → PrivateBit i →
    CMatrix (Base f a) (Base f a)
  | .inl _, _, _ => 1
  | .inr (.inl ⟨t,m⟩), z, _ =>
    relocate (nativeChart (schedule f) a t.val).symm
      ((1 : CMatrix (Basis (Hole (schedule f) t.val)) _) ⊗ₖ turn m z)
  | .inr (.inr ⟨_,.inl m⟩), z, _ =>
    relocate ((sumBasisEquiv (PortIndex f) (Fin a)).trans (Equiv.prodComm _ _)).symm
      ((1 : CMatrix (Basis (Fin a)) _) ⊗ₖ
        relocate ((outputChart ({aPort f,aFlag f} : Finset (PortIndex f))).trans
          (Equiv.prodComm _ _)).symm
          ((1 : CMatrix (Basis (Unselected ({aPort f,aFlag f} : Finset (PortIndex f)))) _)
            ⊗ₖ turn m.val z))
  | .inr (.inr ⟨_,.inr _⟩), z, _ =>
    (physicalExtension a (localPhysicalInstrument (both f) (chartInstrument (abChart f).symm Console.separated))).op
      (parityLabel z) ()

theorem resolve (p : Accuracy) (i : Letter f a) (z : Pointer i) (j : PrivateBit i) :
    arm i z j = issuedRow i z j := by
  rcases i with t | (⟨t,m⟩ | ⟨t,m|m⟩)
  · rfl
  · simp only [arm,issuedRow,at_socket p]
  · simp only [arm,issuedRow,at_socket p]
  · rfl

theorem placed (p : Accuracy) (i : Letter f a) (z : Visible i) (j : PrivateBit i) :
    arm i (Mail.clean i z) j = (gateRow i).op z j :=
  (resolve p _ _ _).trans (fires i z j)

end Motor

end Mail

#print axioms Mail.Motor.arm
#print axioms Mail.Motor.resolve
#print axioms Mail.Motor.placed
end SixBirdsBH.Closure.Smoothness.ProtectedReader
