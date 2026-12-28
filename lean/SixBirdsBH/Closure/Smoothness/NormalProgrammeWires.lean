import SixBirdsBH.Closure.Smoothness.NormalProgrammeInventory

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

abbrev Inlet (f : ℕ) (R : Type) := Data (Fin f) (Port R)

def put (x : Inlet f R) (i : PortIndex f) : Qubit :=
  if _h0 : i.val = 0 then x.1.2.2.1.2
  else if _h1 : i.val = 1 then x.1.2.2.2.2
  else if h : i.val < f+2 then x.2 (some ⟨i.val-2,by omega⟩)
  else if i.val = f+2 then x.2 none
  else if i.val = f+3 then x.1.2.2.1.1
  else x.1.2.2.2.1

def collect (x : (Qubit × R) × Basis (PortIndex f)) : Inlet f R :=
  ((x.1.1, x.1.2, (x.2 (aPort f),x.2 (bPort f)), (x.2 (aFlag f),x.2 ⟨1,by omega⟩)),
    fun i => i.elim (x.2 ⟨f+2,by omega⟩) (fun k => x.2 ⟨k.val+2,by omega⟩))

omit [Fintype R] [DecidableEq R] in
theorem recover (x : Inlet f R) :
    collect ((x.1.1,x.1.2.1),put x) = x := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [collect,put,aPort,bPort,aFlag]
  · cases i with
    | none => simp [collect,put]
    | some i => simp [collect,put]

omit [Fintype R] [DecidableEq R] in
theorem place_all (x : (Qubit × R) × Basis (PortIndex f)) :
    put (collect x) = x.2 := by
  funext i
  simp only [put,collect,Option.elim,aPort,bPort,aFlag]
  split_ifs <;> apply congrArg x.2 <;> apply Fin.ext <;> dsimp <;> try omega
  rw [Nat.mod_eq_of_lt (by omega : 1 < f+5)]
  omega

def chart (f : ℕ) (R : Type) : Inlet f R ≃ (Qubit × R) × Basis (PortIndex f) where
  toFun x := ((x.1.1,x.1.2.1),put x)
  invFun := collect
  left_inv := recover
  right_inv x := Prod.ext rfl (place_all x)

end Console

#print axioms Console.recover
#print axioms Console.place_all
end SixBirdsBH.Closure.Smoothness.NormalProgramme
