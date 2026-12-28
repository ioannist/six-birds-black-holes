import SixBirdsBH.Closure.Smoothness.NormalProgrammeOrder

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

namespace NormalProgrammeWord

abbrev PairCell := Qubit × Qubit

/-- All four columns of a local thermal-target SWAP. -/
def swap (q : PairCell) : PairCell :=
  let t := q.1 + q.2
  let s := t + q.1
  (s,s+t)

theorem swap_column (q : PairCell) : swap q = q.swap := by
  obtain ⟨i,j⟩ := q
  fin_cases i <;> fin_cases j <;> decide

def changedAt (S : Finset F) (z : F → PairCell) : F → PairCell :=
  fun i => if i ∈ S then (z i).swap else z i

def pulse (i : F) (z : F → PairCell) := Function.update z i (swap (z i))

omit [Fintype F] in
theorem fresh (S : Finset F) {i : F} (h : i ∉ S) (z : F → PairCell) :
    pulse i (changedAt S z) = changedAt (insert i S) z := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [pulse,changedAt,h,swap_column]
  · simp [pulse,changedAt,hj]

def runBank (l : List F) (z : F → PairCell) := l.foldr pulse z

omit [Fintype F] in
theorem on_subset (l : List F) (h : l.Nodup) (z : F → PairCell) :
    runBank l z = changedAt l.toFinset z := by
  induction l with
  | nil => funext i; simp [runBank,changedAt]
  | cons i l ih =>
    rw [List.nodup_cons] at h
    change pulse i (runBank l z) = _
    rw [ih h.2, fresh _ (by simpa using h.1)]
    simp

/-- Independent ket and bra and all displaced private indices.
The result holds for every ordering, including the empty bank. -/
theorem whole (l : List F) (h : l.Nodup) (hc : ∀ i, i ∈ l)
    (x y : F → PairCell) :
    (runBank l x,runBank l y) = (fun i => (x i).swap,fun i => (y i).swap) ∧
    l.length * (3*47) = 141 * Fintype.card F := by
  have he : l.toFinset = Finset.univ := Finset.eq_univ_of_forall (by simpa)
  have hn : l.length = Fintype.card F := by
    rw [← List.toFinset_card_of_nodup h,he,Finset.card_univ]
  rw [on_subset l h,on_subset l h,he,hn]
  simp [funext_iff,changedAt,mul_comm]

/-- A prefix of n actual substitutions. Both the Kraus channel
and its action on the clean prefix are threaded into the next call.
Composition preserves arbitrary quantum and classical continuations. -/
def Prepends (p : Accuracy) (n : ℕ) (X Y : Density I)
    (A : ∀ {K : Type} [Fintype K], Instrument I O C K → Instrument I O C K) :=
  ∀ {K : Type} [Fintype K] {M : Instrument I O C K} {Z j},
    Chain p Y M Z j → Chain p X (A M) Z (n+j)

theorem stack {p : Accuracy} {X Y Z : Density I}
    {A B : ∀ {K : Type} [Fintype K], Instrument I O C K → Instrument I O C K}
    (a : Prepends p n X Y A) (b : Prepends p m Y Z B) :
    Prepends (C:=C) (O:=O) p (n+m) X Z (fun M => A (B M)) := by
  intro K _ M W j q
  rw [Nat.add_assoc]
  exact a (b q)

def actions (G : F → Density I → Density I) (l : List F) (X : Density I) :=
  l.foldr G X

def fronts (A : ∀ (_ : F) {K : Type} [Fintype K], Instrument I O C K → Instrument I O C K)
    (l : List F) {K : Type} [Fintype K] (M : Instrument I O C K) :=
  l.foldl (fun V i => A i V) M

omit [Fintype F] [DecidableEq F] in
theorem repeat_cell {p : Accuracy}
    (A : ∀ (_ : F) {K : Type} [Fintype K], Instrument I O C K → Instrument I O C K)
    (G : F → Density I → Density I) (l : List F) (X : Density I)
    (cell : ∀ i Y, Prepends p 141 Y (G i Y) (A i)) :
    Prepends (C:=C) (O:=O) p (l.length*141) X (actions G l X) (fronts A l) := by
  induction l with
  | nil =>
    intro K _ M Z j q
    simpa [actions,fronts] using q
  | cons i l ih =>
    rw [List.length_cons,Nat.succ_mul]
    exact stack ih (cell i _)

end NormalProgrammeWord

#print axioms NormalProgrammeWord.swap_column
#print axioms NormalProgrammeWord.fresh
#print axioms NormalProgrammeWord.on_subset
#print axioms NormalProgrammeWord.whole
#print axioms NormalProgrammeWord.stack
#print axioms NormalProgrammeWord.repeat_cell
end SixBirdsBH.Closure.Smoothness.NormalProgramme
