import SixBirdsBH.Closure.Smoothness.ExecutedFaces

/-! Sum the actual complete histories including every failed trial.
A group is a measured event, not an extra wire to the handler. -/
noncomputable section
open scoped Matrix Kronecker Matrix.Norms.L2Operator
namespace SixBirdsBH.Closure.Smoothness.Executed
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords WholeRadiationChart
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1700000

variable {I J R G C O K L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G] [Fintype C]
    [Fintype O] [DecidableEq O] [Fintype K] [Fintype L]
open AppendedHandler FilteredPortSource

variable {B : Type} [Fintype B] [DecidableEq B]

def merge (g : C → B) (X : CQ C O) : CQ B O :=
  fun b => ∑ c, if g c = b then X c else 0

def group (g : C → B) (M : Instrument I O C K) : Instrument I O B (C × K) where
  op b p := if g p.1 = b then M.op p.1 p.2 else 0
  complete := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ M.complete
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp [apply_ite,eq_comm]

omit [DecidableEq O] in
theorem grouping (g : C → B) (M : Instrument I O C K) (X : CMatrix I I) :
    deliver (group g M) X = merge g (deliver M X) := by
  funext b
  simp only [merge,deliver,group,Instrument.branch,krausMap,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : g c = b <;> simp [h]

omit [DecidableEq O] [Fintype B] in
theorem event (g : C → B) (X : CQ C O) (S : Finset B) :
    mass S (merge g X) = ∑ c, if g c ∈ S then (X c).trace.re else 0 := by
  classical
  simp only [mass,merge,Matrix.trace_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : g c ∈ S <;> simp [apply_ite,eq_comm,h]

abbrev FullRecord := Flags × Delivered
def counted (x : FullRecord) : Delivered :=
  (x.2.1, x.2.2 && decide (x.1 = (0,0)))

theorem counted_iff (x : FullRecord) :
    counted x ∈ yes true ↔ x.1 = (0,0) ∧ x.2 ∈ yes true := by
  simp [counted,yes,and_assoc,and_left_comm,and_comm]

theorem exact_flag (c : Fine) (s : Flags) (y : Bool)
    (h : c.2 = s) (h' : y = decide (c ∈ completedRecords)) :
    counted (s,c,y) = (c,y) := by
  subst s y
  by_cases hc : c ∈ completedRecords
  · have hs : c.2 = (0,0) := (Finset.mem_filter.mp hc).2.2
    simp [counted,hs,hc]
  · simp [counted,hc]

set_option maxRecDepth 8192 in
theorem inclusion (M : Instrument I O FullRecord K) (ρ : Density I) :
    mass (yes true) (deliver (group counted M) ρ.matrix) ≤
      mass (yes true) (deliver (group Prod.snd M) ρ.matrix) := by
  rw [grouping counted,grouping Prod.snd,event counted,event Prod.snd]
  apply Finset.sum_le_sum
  intro x _
  simp only [counted_iff]
  have h : 0 ≤ ((deliver M ρ.matrix x).trace).re := M.probability_nonnegative x ρ
  split_ifs with a b <;> first | exact le_rfl | exact h | exact (b a.2).elim

#print axioms group
#print axioms grouping
#print axioms event
#print axioms counted_iff
#print axioms exact_flag
#print axioms inclusion
end SixBirdsBH.Closure.Smoothness.Executed
