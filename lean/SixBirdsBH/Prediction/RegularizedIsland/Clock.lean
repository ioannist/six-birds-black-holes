import SixBirdsBH.Prediction.RegularizedIsland.Law
import SixBirdsBH.Information.ClockRegularization
import SixBirdsBH.Foundation.ClockLaw

/-! UNCHECKED. Literal island kernel, entropy-only smoothing on emissions,
identity at terminal; genuine clock-preserving predictive/conditional KL. -/
noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsBH.Prediction.RegularizedIsland
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsBH.Information SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Prediction.EntropyConditional

/-- FIXED entropy alphabet N+1; no smoothing across clocks or reached-set
renormalization. Terminal absorption is retained literally. -/
def smoothedIslandKernel (N refSize : ℕ) (η : ℝ) (hη:0<η) (hη1:η<1)
    (y : GridState N) : FiniteLaw (GridState N) :=
  if y.1=terminalClock N then FiniteLaw.point y else
    clockRegularized (nextClock y.1) (islandEntropy N refSize y.1) η hη hη1

theorem smoothed_island_emission (N refSize : ℕ) (t : EvaporationClock N)
    (ht:t.val<N) (s : EntropyGrid N) (η : ℝ) (hη:0<η) (hη1:η<1) :
    smoothedIslandKernel N refSize η hη hη1 (t,s)=
      clockRegularized (nextClock t) (tropicalIndex N refSize (nextClock t)) η hη hη1 := by
  have hn:t≠terminalClock N := by intro he;have hh:=congrArg Fin.val he;dsimp [terminalClock] at hh;omega
  simp only [smoothedIslandKernel,if_neg hn,island_target_emission N refSize t ht]

theorem smoothed_island_terminal (N refSize : ℕ) (s : EntropyGrid N)
    (η : ℝ) (hη:0<η) (hη1:η<1) :
    smoothedIslandKernel N refSize η hη hη1 (terminalClock N,s)=FiniteLaw.point (terminalClock N,s) := by
  simp only [smoothedIslandKernel,if_true]

variable {X : Type*} [Fintype X] {N : ℕ}

def taggedCurrent (t : EvaporationClock N) (current : X→EntropyGrid N) (x : X) : GridState N := (t,current x)
def taggedFuture (t : EvaporationClock N) (next : X→EntropyGrid N) (x : X) : FiniteLaw (GridState N) :=
  FiniteLaw.point (nextClock t,next x)

def clockPrediction (μ : FiniteLaw X) (current next : X→EntropyGrid N) (t : EvaporationClock N)
    (refSize : ℕ) (η : ℝ) (hη:0<η) (hη1:η<1) : ℝ≥0∞ :=
  predictiveLoss μ (taggedCurrent t current) (taggedFuture t next) (smoothedIslandKernel N refSize η hη hη1)

def clockMisspecification (μ : FiniteLaw X) (current next : X→EntropyGrid N) (t : EvaporationClock N)
    (refSize : ℕ) (η : ℝ) (hη:0<η) (hη1:η<1) : ℝ≥0∞ :=
  misspecification μ (taggedCurrent t current) (taggedFuture t next) (smoothedIslandKernel N refSize η hη hη1)

def ClockKLReturn (μ : FiniteLaw X) (current next : X→EntropyGrid N) (t : EvaporationClock N)
    (refSize : ℕ) (η : ℝ) (hη:0<η) (hη1:η<1) : Prop :=
  clockPrediction μ current next t refSize η hη hη1≠∞ ∧
  clockMisspecification μ current next t refSize η hη hη1≠∞ ∧
  (clockPrediction μ current next t refSize η hη hη1).toReal=
    smoothedCrossEntropy (N+1) η (eventMass μ (fun x=>next x≠tropicalIndex N refSize (nextClock t))) ∧
  (clockMisspecification μ current next t refSize η hη hη1).toReal=
    smoothedCrossEntropy (N+1) η (eventMass μ (fun x=>next x≠tropicalIndex N refSize (nextClock t)))-
      conditionalEntropy μ (taggedCurrent t current) (taggedFuture t next)

/-- Every current/source clock hypothesis is derived from the actual tagged
readouts; no supported-clock or desired row law is a supplied field. -/
theorem clock_emission_kl_return (μ : FiniteLaw X) (current next : X→EntropyGrid N)
    (t : EvaporationClock N) (ht:t.val<N) (refSize : ℕ)
    (η : ℝ) (hη:0<η) (hη1:η<1) : ClockKLReturn μ current next t refSize η hη hη1 := by
  let b := tropicalIndex N refSize (nextClock t)
  let K := smoothedIslandKernel N refSize η hη hη1
  have hclock : ∀x,0<μ.mass x→∀z,(taggedFuture t next x).mass z≠0→z.1=nextClock (taggedCurrent t current x).1 := by
    intro x _ z hz
    have he:z=(nextClock t,next x) := by
      by_contra hn
      exact hz (by simp [taggedFuture,FiniteLaw.point,hn])
    rw [he]
    rfl
  have hrows : ∀y,0<(μ.push (taggedCurrent t current)).mass y→K y=
      clockRegularized (nextClock y.1) (islandEntropy N refSize y.1) η hη hη1 := by
    intro y hy
    have hc:y.1=t := μ.push_support (taggedCurrent t current) (fun y=>y.1=t) (fun x _=>rfl) y hy
    have hn:y.1≠terminalClock N := by intro he;have hh:=congrArg Fin.val (hc.symm.trans he);dsimp [terminalClock] at hh;omega
    exact if_neg hn
  have hpred : clockPrediction μ current next t refSize η hη hη1≠∞ := by
    apply (weightedKL_ne_top_iff _ _ _).mpr
    intro x hx z hzK
    by_contra hzP
    have hc:=hclock x hx z hzP
    change z.1=nextClock t at hc
    change (smoothedIslandKernel N refSize η hη hη1 (t,current x)).mass z=0 at hzK
    rw [smoothed_island_emission N refSize t ht,clockRegularized_mass,if_pos hc] at hzK
    exact (ne_of_gt (regularizedPoint_pos b z.2 η hη hη1)) hzK
  have hmis : clockMisspecification μ current next t refSize η hη hη1≠∞ :=
    clock_regularized_misspecification_ne_top μ (taggedCurrent t current) (taggedFuture t next) K
      (fun y=>nextClock y.1) (fun y=>islandEntropy N refSize y.1) η hη hη1 hclock hrows
  have hmismatch : mismatchProbability μ (taggedFuture t next)
      (fun x=>(nextClock (taggedCurrent t current x).1,islandEntropy N refSize (taggedCurrent t current x).1))=
      eventMass μ (fun x=>next x≠b) := by
    change mismatchProbability μ (fun x=>FiniteLaw.point (nextClock t,next x))
      (fun _=>(nextClock t,islandEntropy N refSize t))=_
    rw [island_target_emission N refSize t ht,point_mismatch_event]
    change eventMass μ (fun x=>(nextClock t,next x)≠(nextClock t,b))=eventMass μ (fun x=>next x≠b)
    unfold eventMass
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx:next x=b <;> simp [hx]
  have hmisformula := clock_regularized_misspecification μ (taggedCurrent t current) (taggedFuture t next) K
    (fun y=>nextClock y.1) (fun y=>islandEntropy N refSize y.1) η hη hη1 hclock hrows
  rw [hmismatch] at hmisformula
  have hr : ∀x,0<μ.mass x→∀z,(taggedFuture t next x).mass z≠0→
      (K (taggedCurrent t current x)).mass z=
        if z=(nextClock t,b) then 1-η+η/Fintype.card (EntropyGrid N) else η/Fintype.card (EntropyGrid N) := by
    intro x hx z hz
    change (smoothedIslandKernel N refSize η hη hη1 (t,current x)).mass z=_
    rw [smoothed_island_emission N refSize t ht]
    exact clockRegularized_two_level _ _ _ η hη hη1 (hclock x hx) z hz
  have hn:(0 : ℝ)<Fintype.card (EntropyGrid N) := by exact_mod_cast Fintype.card_pos
  have hformula := weightedKL_two_level_toReal μ (taggedFuture t next)
    (fun x=>K (taggedCurrent t current x)) (fun _=>(nextClock t,b))
    (η/Fintype.card (EntropyGrid N)) (1-η+η/Fintype.card (EntropyGrid N))
    (div_pos hη hn) (add_pos (sub_pos.mpr hη1) (div_pos hη hn)) hr
  have hmicro : mismatchProbability μ (taggedFuture t next) (fun _=>(nextClock t,b))=
      eventMass μ (fun x=>next x≠b) := by
    change mismatchProbability μ (fun x=>FiniteLaw.point (nextClock t,next x)) (fun _=>(nextClock t,b))=_
    rw [point_mismatch_event]
    change eventMass μ (fun x=>(nextClock t,next x)≠(nextClock t,b))=eventMass μ (fun x=>next x≠b)
    unfold eventMass
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx:next x=b <;> simp [hx]
  have hAvg : averageEntropy μ (taggedFuture t next)=0 := by
    simp [averageEntropy,taggedFuture]
  rw [hmicro,hAvg,sub_zero,←mismatchCost_eq_neg_log _ Fintype.card_pos η hη] at hformula
  refine ⟨hpred,hmis,?_,?_⟩
  · change (weightedKL μ (taggedFuture t next) (fun x=>K (taggedCurrent t current x))).toReal=_
    rw [hformula]
    simp only [Fintype.card_fin]
    unfold smoothedCrossEntropy matchCost
    ring
  · change (misspecification μ (taggedCurrent t current) (taggedFuture t next) K).toReal=_
    rw [hmisformula]
    simp only [Fintype.card_fin]
    unfold smoothedCrossEntropy
    ring

#print axioms smoothed_island_emission
#print axioms smoothed_island_terminal
#print axioms clock_emission_kl_return
end SixBirdsBH.Prediction.RegularizedIsland
