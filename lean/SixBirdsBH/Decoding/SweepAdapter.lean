import SixBirdsBH.Decoding.Address
import SixBirdsBH.Decoding.T8
import SixBirdsBH.Decoding.T8Bridges

/-! Actual closed two-stage decoder → declared operational sweep adapter.
The two intervals are the real prefix and address-continuation operations;
both include the mandatory retained-H interface. Costs on the unused direct
0→2 edge are not asserted to be hardware costs. The result bounds charged
interface capacity and hence any full implementation peak that bounds it.
No additive double charge, per-input allocation, gate/time or geometry claim.
-/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Decoding.SweepAdapter
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.SurrogatePackaging SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion
open SixBirdsBH.Decoding.Address SixBirdsBH.Decoding.T8

inductive Phase where | input | retained | answer
  deriving DecidableEq,Fintype

def phaseIndex : Phase → Fin 3
  | .input => 0 | .retained => 1 | .answer => 2

def StageCarrier (n : Nat) (H : Type) : Phase → Type
  | .input => Data n | .retained => H | .answer => Bool

instance stageCarrierFintype (n : Nat) (H : Type) [Fintype H] (s : Phase) :
    Fintype (StageCarrier n H s) := by
  cases s <;> dsimp [StageCarrier] <;> infer_instance

instance stageCarrierDecidableEq (n : Nat) (H : Type) [DecidableEq H] (s : Phase) :
    DecidableEq (StageCarrier n H s) := by
  cases s <;> dsimp [StageCarrier] <;> infer_instance

def actualStage {H : Type} [Fintype H] [DecidableEq H] (n : Nat)
    {PIndex : Type} [Fintype PIndex] {K : Fin (n+1) → Type} [∀a,Fintype (K a)]
    (P : KrausFamily (Data n) H PIndex) (D : ∀a,KrausFamily H Bool (K a))
    (h : History n) : (s : Phase) → Density (StageCarrier n H s)
  | .input => dataDensity n h
  | .retained => P.apply (dataDensity n h)
  | .answer => (D (publicAddress n h)).apply (P.apply (dataDensity n h))

theorem actual_stage_channels {H : Type} [Fintype H] [DecidableEq H] (n : Nat)
    {PIndex : Type} [Fintype PIndex] {K : Fin (n+1) → Type} [∀a,Fintype (K a)]
    (P : KrausFamily (Data n) H PIndex) (D : ∀a,KrausFamily H Bool (K a))
    (h : History n) :
    P.apply (actualStage n P D h .input)=actualStage n P D h .retained ∧
    (D (publicAddress n h)).apply (actualStage n P D h .retained)=actualStage n P D h .answer :=
  ⟨rfl,rfl⟩

/-- The public phase skeleton is fixed by the closed P;D interface, before
examining the source bits or desired memory bound. It contains its actual H
state even for the later Fin1 marker when n=0. -/
def actualPhaseWalk : List (Fin 3) := [phaseIndex .retained,phaseIndex .answer]

theorem actual_phase_endpoints : finish (phaseIndex .input) actualPhaseWalk=phaseIndex .answer ∧
    (phaseIndex .input::actualPhaseWalk).Nodup := by decide

theorem actual_walk_bottleneck (n : Nat) :
    cost .bottleneck (threeSlice (n+1 : ℚ) (by positivity)) 0 actualPhaseWalk=n+1 := by
  simp only [actualPhaseWalk,phaseIndex,cost,combine]
  change max (n+1 : ℚ) (max (n+1) 0)=n+1
  have hN : (0 : ℚ)≤n+1 := by positivity
  simp only [max_eq_left hN,max_self]

/-- An actual source-correct decoder, together with a claimed qubit-equivalent
budget for the retained carrier, EARNS the resource inequality. -/
theorem source_budget_lower_bound {H : Type} [Fintype H] [DecidableEq H] (n q : Nat)
    {PIndex : Type} [Fintype PIndex] {K : Fin (n+1) → Type} [∀a,Fintype (K a)]
    (P : KrausFamily (Data n) H PIndex) (D : ∀a,KrausFamily H Bool (K a))
    (hc : Correct n P D) (hbudget : Fintype.card H≤2^q) : n+1≤q := by
  have h := le_trans (actual_source_charged_memory_bound n P D hc) hbudget
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2 : Nat))).mp h

/-- The two lawful interval edges are dominated by any implementation peak
q that bounds their shared retained-H endpoint. Nothing is asserted about the
unused direct edge or about a late answer microstep after data erasure. -/
theorem actual_interval_cost_domination {H : Type} [Fintype H] [DecidableEq H] (n q : Nat)
    {PIndex : Type} [Fintype PIndex] {K : Fin (n+1) → Type} [∀a,Fintype (K a)]
    (P : KrausFamily (Data n) H PIndex) (D : ∀a,KrausFamily H Bool (K a))
    (hc : Correct n P D) (hbudget : Fintype.card H≤2^q) :
    (threeSlice (n+1 : ℚ) (by positivity)).dist 0 1≤q ∧
    (threeSlice (n+1 : ℚ) (by positivity)).dist 1 2≤q := by
  have hq : (n+1 : ℚ)≤q := by exact_mod_cast source_budget_lower_bound n q P D hc hbudget
  exact ⟨hq,hq⟩

/-- SPT6 now applies to an actual operational route with a PROVED resource
coupling, not just an unattached table of proposed geometric sweep prices. -/
theorem actual_decoder_to_sweep_return {H : Type} [Fintype H] [DecidableEq H] (n q : Nat)
    {PIndex : Type} [Fintype PIndex] {K : Fin (n+1) → Type} [∀a,Fintype (K a)]
    (P : KrausFamily (Data n) H PIndex) (D : ∀a,KrausFamily H Bool (K a))
    (hc : Correct n P D) (hbudget : Fintype.card H≤2^q) :
    (bottleneck (threeSlice (n+1 : ℚ) (by positivity))).dist 0 2≤q := by
  have hb := distance_le_walk .bottleneck (threeSlice (n+1 : ℚ) (by positivity))
    (0 : Fin 3) actualPhaseWalk
  have hq : (n+1 : ℚ)≤q := by exact_mod_cast source_budget_lower_bound n q P D hc hbudget
  have hw : finish (0 : Fin 3) actualPhaseWalk=(2 : Fin 3) := actual_phase_endpoints.1
  rw [hw,actual_walk_bottleneck] at hb
  exact le_trans hb hq

theorem over_budget_no_correct_decoder {H : Type} [Fintype H] [DecidableEq H] (n q : Nat)
    {PIndex : Type} [Fintype PIndex] {K : Fin (n+1) → Type} [∀a,Fintype (K a)]
    (P : KrausFamily (Data n) H PIndex) (D : ∀a,KrausFamily H Bool (K a))
    (hbudget : Fintype.card H≤2^q) (hq : q<n+1) : ¬Correct n P D := by
  intro hc
  exact (Nat.not_lt_of_ge (source_budget_lower_bound n q P D hc hbudget)) hq

#print axioms actual_stage_channels
#print axioms actual_phase_endpoints
#print axioms actual_walk_bottleneck
#print axioms source_budget_lower_bound
#print axioms actual_interval_cost_domination
#print axioms actual_decoder_to_sweep_return
#print axioms over_budget_no_correct_decoder
end SixBirdsBH.Decoding.SweepAdapter
