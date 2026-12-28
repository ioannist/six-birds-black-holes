import SixBirdsBH.Closure.Smoothness.NormalProgrammeContexts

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
open ThreeRealizations
variable {f : ℕ}

abbrev PortIndex (f : ℕ) := Fin (f+5)
def bPort (f : ℕ) : PortIndex f := ⟨0,by omega⟩
def aPort (f : ℕ) : PortIndex f := ⟨f+3,by omega⟩
def aFlag (f : ℕ) : PortIndex f := ⟨f+4,by omega⟩
def both (f : ℕ) := ({aPort f,bPort f} : Finset (PortIndex f))
theorem separate (f : ℕ) : aPort f ≠ bPort f := by
  simp [aPort,bPort]

def abChart (f : ℕ) : Basis (Selected (both f)) ≃ (Qubit × Qubit) where
  toFun x := (x ⟨aPort f,by simp [both]⟩,x ⟨bPort f,by simp [both]⟩)
  invFun x i := if i.val = aPort f then x.1 else x.2
  left_inv x := by
    funext i
    have h := i.property
    simp only [both,Finset.mem_insert,Finset.mem_singleton] at h
    rcases i with ⟨i,hi⟩
    rcases h with h | h <;> change i = _ at h <;> subst i
    · simp
    · simp [(separate f).symm]
  right_inv x := by simp [(separate f).symm]

def separated : Instrument (Qubit × Qubit) (Qubit × Qubit)
    ((Qubit × Qubit) × (Qubit × Qubit)) Unit where
  op c _ := privateBankParityKraus c
  complete := by
    simpa only [Fintype.sum_unique] using
      realization1_pauli_parity_kraus_complete.2.2.2.2.2.2.1

theorem separated_entry (r : (Qubit × Qubit) × (Qubit × Qubit)) :
    relocate (abChart f) ((chartInstrument (abChart f).symm separated).op r ()) =
      ((1/2:ℝ):ℂ) • pauliParityProj r.1 := relocate_inverse _ _

/-- At the diagnostic cut the two outside releases and only those
two are native. Every formation cell, then D, precedes the final pair. -/
theorem order_test (q : PortIndex f) :
    (q.val < 2 ↔ q.val = 0 ∨ q.val = 1) ∧
    (∀ i : Fin f, 2 ≤ i.val+2 ∧ i.val+2 < f+2) ∧ f+2 < (aPort f).val ∧
    (aPort f).val+1 = (aFlag f).val ∧ (aFlag f).val+1 = f+5 := by
  unfold aPort aFlag
  dsimp
  refine ⟨by omega,fun i => by omega,by omega,rfl,rfl⟩

/-- An instrument is input data only on one station. The separated
case below has no input of this kind. -/
structure InstrumentData (f : ℕ) where
  wires : Finset (PortIndex f)
  V : Type
  U : Type
  obs : Fintype V
  seen : DecidableEq V
  hidden : Fintype U
  index : DecidableEq U
  op : @Instrument (Basis (Selected wires)) (Basis (Selected wires)) V U
    _ _ _ obs hidden

def macroData (f : ℕ) : InstrumentData f where
  wires := both f
  V := (Qubit × Qubit) × (Qubit × Qubit)
  U := Unit
  obs := inferInstance
  seen := inferInstance
  hidden := inferInstance
  index := inferInstance
  op := chartInstrument (abChart f).symm separated

end Console

#print axioms Console.separate
#print axioms Console.separated_entry
#print axioms Console.order_test
end SixBirdsBH.Closure.Smoothness.NormalProgramme
