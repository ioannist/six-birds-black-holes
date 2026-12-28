import SixBirdsBH.Closure.Smoothness.GuardedLetters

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

def meters : Letter f a → ℕ := nativeWordCost fun _ i => if i.isGate then 0 else 1

theorem single_width (i : Letter f a) {k : ℕ} (ht : actionClock i ≤ k) :
    (command i).p ≤ 2*infallerCost i ∧
    (command i).q ≤ (k+a)*meters i + 2*infallerCost i := by
  rcases i with t | (⟨t,i|i⟩ | ⟨t,i|i⟩)
  · exact ⟨le_rfl, Nat.zero_le _⟩
  · exact ⟨le_rfl, Nat.zero_le _⟩
  · change t.val ≤ k at ht
    change 0 ≤ 0 ∧ t.val+a ≤ (k+a)*1 + 0
    simp [ht]
  · rcases i with ⟨i|i,h⟩
    · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    · exact ⟨le_rfl,Nat.zero_le _⟩
  · change 2 ≤ 2 ∧ 2 ≤ (k+a)*0 + 2
    simp

theorem tape_width (w : List (Letter f a)) {s k : ℕ} (hs : s ≤ f+5)
    (h : LegalFrom s w) (he : finishClock s w ≤ k) :
    (assemble w).p ≤ 2*wordCost infallerCost w ∧
    (assemble w).q ≤ (k+a)*wordCost meters w + 2*wordCost infallerCost w := by
  induction w generalizing s with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | cons i w ih =>
    have ie := (legal_finish s (i::w) hs h).2
    obtain ⟨hi,hw⟩ := h
    have it : actionClock i ≤ k := by omega
    obtain ⟨pa,pb⟩ := single_width i it
    have hn : actionAfter i ≤ f+5 := by
      rcases i with t | (⟨t,i⟩ | ⟨t,i⟩) <;> simp only [actionAfter,actionClock] <;> omega
    obtain ⟨qa,qb⟩ := ih hn hw he
    change (command i).p + (assemble w).p ≤ _ ∧ (command i).q + (assemble w).q ≤ _
    have expand (cost : Letter f a → ℕ) :
        wordCost cost (i::w) = cost i + wordCost cost w := by simp [wordCost]
    simp only [expand,Nat.mul_add]
    omega

def budget : Limits := ⟨16,8,6,8,2,2,2⟩
abbrev Legal := Context (schedule 1) 1 (menu (resident 1)) budget
abbrev lastClock (c : Legal) := endClock (schedule 1) 1 (menu (resident 1)) budget c

theorem fits (c : Legal) :
    (capWord c).p ≤ 4 ∧ (capWord c).q ≤ 18 ∧
    ((lastClock c).val ≤ 2 → (capWord c).q ≤ 10) := by
  obtain ⟨hs,_,_,_,_,hn,_,hi⟩ := context_admissible _ _ _ _ c
  change wordCost meters c.2.val ≤ 2 at hn
  change wordCost infallerCost c.2.val ≤ 2 at hi
  have ha := context_ancilla_bound _ _ _ _ c
  have h := (legal_finish 0 c.2.val (Nat.zero_le _) hs).1
  obtain ⟨l,r⟩ := tape_width c.2.val (Nat.zero_le _) hs (k:=6) h
  change (assemble c.2.val).p ≤ 4 ∧ (assemble c.2.val).q ≤ 18 ∧
    (finishClock 0 c.2.val ≤ 2 → (assemble c.2.val).q ≤ 10)
  refine ⟨by omega,?_,fun e => ?_⟩
  · have := Nat.mul_le_mul (show 6+c.1.val ≤ 7 by omega) hn
    omega
  · have r' := (tape_width c.2.val (Nat.zero_le _) hs e).2
    have := Nat.mul_le_mul (show 2+c.1.val ≤ 3 by omega) hn
    omega

end Mail

#print axioms Mail.single_width
#print axioms Mail.tape_width
#print axioms Mail.fits
end SixBirdsBH.Closure.Smoothness.ProtectedReader
