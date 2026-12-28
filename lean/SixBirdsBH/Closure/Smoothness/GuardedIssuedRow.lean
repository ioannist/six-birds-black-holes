import SixBirdsBH.Closure.Smoothness.GuardedStoppedThermal
import SixBirdsBH.Closure.Smoothness.NormalProgrammeReturn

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

abbrev Visible (i : Letter f a) := TemporalSource.Outcome (report (localOp f)) i
abbrev PrivateBit (i : Letter f a) := TemporalSource.Hidden (waste (localOp f)) i
abbrev Base (f a : ℕ) := Physical (PortIndex f) a

def gateRow (i : Letter f a) := lower (order:=schedule f) (a:=a)
  (report (localOp f)) (waste (localOp f)) (wires (localOp f)) (portOp (localOp f)) crossed i

/-- The submatrix at the actual occupied device input. In the native
chart Hole is passive and in the inner chart every exterior qubit and
the pool are passive. The fine bits are already the two produced pairs. -/
def issuedRow : (i : Letter f a) → Pointer i → PrivateBit i →
    CMatrix (Base f a) (Base f a)
  | .inl _, _, _ => 1
  | .inr (.inl ⟨t,m⟩), z, _ =>
    relocate (nativeChart (schedule f) a t.val).symm
      ((1 : CMatrix (Basis (Hole (schedule f) t.val)) _) ⊗ₖ row m.instrument none z)
  | .inr (.inr ⟨_,.inl m⟩), z, _ =>
    relocate ((sumBasisEquiv (PortIndex f) (Fin a)).trans (Equiv.prodComm _ _)).symm
      ((1 : CMatrix (Basis (Fin a)) _) ⊗ₖ
        relocate ((outputChart ({aPort f,aFlag f} : Finset (PortIndex f))).trans
          (Equiv.prodComm _ _)).symm
          ((1 : CMatrix (Basis (Unselected ({aPort f,aFlag f} : Finset (PortIndex f)))) _)
            ⊗ₖ row m.val.instrument none z))
  | .inr (.inr ⟨_,.inr _⟩), z, _ =>
    (physicalExtension a (localPhysicalInstrument (both f) (chartInstrument (abChart f).symm separated))).op
      (parityLabel z) ()

theorem fires (i : Letter f a) (o : Visible i) (k : PrivateBit i) :
    issuedRow i (Mail.clean i o) k = (gateRow i).op o k := by
  rcases i with t | (⟨t,m⟩ | ⟨t,m|m⟩)
  · rfl
  · rfl
  · rfl
  · simp only [issuedRow,Mail.clean,back]
    rfl

theorem unused (i : Letter f a) (z : Pointer i) (k : PrivateBit i)
    (h : Mail.clean i ((command i).label z) ≠ z) : issuedRow i z k = 0 := by
  have wrong (o : Visible i) (e : Mail.clean i o = z) : False := by
    subst z
    exact h (by rw [label_clean])
  rcases i with t | (⟨t,m⟩ | ⟨t,m|m⟩)
  · exact (h (Subsingleton.elim (α:=Unit) _ _)).elim
  · change Device m.Outcome Unit at z
    rcases z with _|⟨x,⟨⟩⟩
    · have he : row m.instrument none none = 0 := rfl
      ext x y
      simp [issuedRow,he,relocate]
    · exact (wrong x rfl).elim
  · change Device m.val.Outcome Unit at z
    rcases z with _|⟨x,⟨⟩⟩
    · have he : row m.val.instrument none none = 0 := rfl
      ext x y
      simp [issuedRow,he,relocate]
    · exact (wrong x rfl).elim
  · exact (h (parity_complete z)).elim

end Mail

#print axioms Mail.fires
#print axioms Mail.unused
end SixBirdsBH.Closure.Smoothness.ProtectedReader
