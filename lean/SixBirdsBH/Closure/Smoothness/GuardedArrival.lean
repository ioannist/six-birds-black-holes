import SixBirdsBH.Closure.Smoothness.GuardedWidths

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
attribute [local instance] Classical.propDecidable
variable {f cap a : ℕ} {Z V W Y : Type}
attribute [local instance] readSet readEq spentSet spentEq
open Contexts

def fill {p h : ℕ} (hp : p ≤ h) (w : Bits p) : Bits h :=
  fun i => if hi : i.val < p then w ⟨i.val,hi⟩ else 0

def firstN {p h : ℕ} (hp : p ≤ h) (w : Bits h) : Bits p :=
  fun i => w (Fin.castLE hp i)

theorem fill_read {p h : ℕ} (hp : p ≤ h) (w : Bits p) :
    firstN hp (fill hp w) = w := by
  funext i
  simp [firstN,fill,i.isLt]

/-- A paid visible bit may use the last outside asset in its own
pad. A hidden value is never an argument to this readdressing. -/
def wireOrder {p h : ℕ} (hp : p ≤ h) (i : Option (Fin p)) : Equiv.Perm (Fin (h+1)) :=
  i.elim (Equiv.refl _) (fun j => Equiv.swap (Fin.castLE hp j).castSucc (Fin.last h))

def routed {p h : ℕ} (hp : p ≤ h) (i : Option (Fin p)) (w : Bits p) : Bits (h+1) :=
  fill (Nat.le_succ_of_le hp) w ∘ wireOrder hp i

def restore {p h : ℕ} (hp : p ≤ h) (i : Option (Fin p)) (w : Bits (h+1)) : Bits p :=
  firstN (Nat.le_succ_of_le hp) (w ∘ (wireOrder hp i).symm)

theorem recover {p h : ℕ} (hp : p ≤ h) (i : Option (Fin p)) (w : Bits p) :
    restore hp i (routed hp i w) = w := by
  unfold restore routed
  rw [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,fill_read]

theorem spare {p h : ℕ} (hp : p ≤ h) (w : Bits p) :
    routed hp none w (Fin.last h) = 0 ∧
    ∀ j, routed hp (some j) w (Fin.last h) = w j := by
  constructor
  · simp [routed,wireOrder,fill,Nat.not_lt_of_ge hp]
  · intro j
    simp [routed,wireOrder,fill,j.isLt]

variable (c : Legal) {h : ℕ} (hp : (capWord c).q ≤ h)
  (old : Option (Fin (capWord c).q))
abbrev Arrivals (h : ℕ) := Bits 4 × Bits (h+1)
abbrev Letterbox (c : Legal) := Records (localOp 1) c

def transmit (z : Tape c.2.val) : Arrivals h :=
  (fill (fits c).1 ((capWord c).left z),routed hp old ((capWord c).right z))

def project (w : Arrivals h) : Letterbox c :=
  (capWord c).collect (firstN (fits c).1 w.1) (restore hp old w.2)

theorem pointer_read (z : Tape c.2.val) :
    project c hp old (transmit c hp old z) = (capWord c).label z := by
  simp only [project,transmit,fill_read,recover,Message.inverse]

theorem delivered (X : CMatrix (F × Tape c.2.val) (F × Tape c.2.val)) :
    receiving (project c hp old)
      (duplicate F (transmit c hp old) * X * (duplicate F (transmit c hp old))ᴴ) =
      localView (capWord c).label X :=
  nominal_delivery _ _ _ (pointer_read c hp old) X

theorem unfiltered (Y : Density ((F × Tape c.2.val) × Arrivals h)) :
    (∑ o, (receiving (project c hp old) Y.matrix o).trace) = 1 :=
  real_total (project c hp old) Y

end Mail

#print axioms Mail.fill_read
#print axioms Mail.recover
#print axioms Mail.spare
#print axioms Mail.pointer_read
#print axioms Mail.delivered
#print axioms Mail.unfiltered
end SixBirdsBH.Closure.Smoothness.ProtectedReader
