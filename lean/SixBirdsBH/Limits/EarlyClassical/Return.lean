import SixBirdsBH.Limits.EarlyClassical.Final
import SixBirdsBH.Limits.EarlyClassical.Calibration

/-! UNCHECKED until focused receipt. Exact original B.3 early CLASSICAL
probability lower bound, on the retained sampled-once physical schedule host.
Per-instance physical recovery may depend on that schedule; this is not a
single unknown-schedule decoder, circuit-cost or coherent-recovery theorem. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.EarlyClassical
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource SixBirdsBH.Prediction.OriginalSaturation

theorem eventMass_mono {T : Type*} [Fintype T] (μ : FiniteLaw T) (P Q : T→Prop)
    (h:∀x,P x→Q x) : eventMass μ P≤eventMass μ Q := by
  unfold eventMass
  apply Finset.sum_le_sum
  intro x _
  by_cases hp:P x
  · simp only [if_pos hp,if_pos (h x hp)]
    exact le_rfl
  · simp only [if_neg hp]
    split_ifs <;> first | exact μ.nonneg x | exact le_rfl

theorem eventMass_nonneg {T : Type*} [Fintype T] (μ : FiniteLaw T) (P : T→Prop) :
    0≤eventMass μ P := by
  unfold eventMass
  exact Finset.sum_nonneg (fun x _=>by split_ifs <;> first | exact μ.nonneg x | exact le_rfl)

theorem eventMass_le_one {T : Type*} [Fintype T] (μ : FiniteLaw T) (P : T→Prop) :
    eventMass μ P≤1 := by
  have h := eventMass_mono μ P (fun _=>True) (by simp)
  simpa only [eventMass,if_true,μ.total] using h

variable {Z : Type*} [Fintype Z] [DecidableEq Z]
  {n : ℕ} (physicalOrder : EarlyWires Z≃Fin (n+1))

def earlyClassicalProbability (d : Unit→Bool) (f : Fin 0→Bool) : ℝ :=
  eventMass (scheduleLaw (order:=physicalOrder)) (fun x=>
    operationalCollapseTime (sampledSchedule x.1 x.2)<
      classicalSaturationTime (sampledSchedule x.1 x.2) (Nat.succ_pos n) d f)

/-- Actual primary n=2r≥4,m=1,k=0, radiation cut r-1. The witness is transported
through ONE final channel for BOTH source inputs before the common POVM is
constructed; the event law is returned on the original sampled-once host. -/
theorem original_early_classical_probability (r : ℕ) (hr:2≤r) (hnr:n+1=2*r)
    (d : Unit→Bool) (f : Fin 0→Bool) :
    (((2 : ℝ)^(2*r)-4)*((2 : ℝ)^(2*r)+2))/(9*(((2 : ℝ)^(2*r))^2-1))≤
      earlyClassicalProbability physicalOrder d f := by
  let c : EvaporationClock (n+1) := ⟨r-1,by omega⟩
  let A := accessSet (order:=physicalOrder) c ∅
  have hA : A.card=r-1 := by
    have h := access_card (order:=physicalOrder) c (∅ : Finset (EarlyWires Z)) (by
      intro p hp; simp at hp)
    simpa only [A,Finset.card_empty,Nat.add_zero,c] using h
  have hZ : Fintype.card Z=2*r-1 := by
    have h := Fintype.card_congr physicalOrder
    simp only [EarlyWires,ClassicalWires,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin] at h
    omega
  have hzpos : 0<Fintype.card Z := by omega
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp hzpos
  have hnum := actual_even_witness_lower z A r hr hZ hA
  have hpush := eventMass_push (scheduleLaw (order:=physicalOrder))
    (fun x=>finalChannel x.1 x.2) (fun C=>0<witnessCount A C)
  rw [final_channel_marginal] at hpush
  rw [hpush] at hnum
  apply hnum.trans
  apply eventMass_mono
  intro x hx
  obtain ⟨b,hb⟩ := positive_witnessCount_exists A (finalChannel x.1 x.2) hx
  have hzero := sampled_witness_operational_zero x.1 x.2 c b hb
  have hcollapse := operationalCollapseTime_le (sampledSchedule x.1 x.2) c hzero
  have hstar := classicalSaturationTime_even_lower (sampledSchedule x.1 x.2)
    (Nat.succ_pos n) r hnr d f
  exact lt_of_lt_of_le (lt_of_le_of_lt hcollapse (by dsimp [c]; omega)) hstar

theorem original_early_classical_explicit_error (r : ℕ) (hr:2≤r) (hnr:n+1=2*r)
    (d : Unit→Bool) (f : Fin 0→Bool) :
    1/9-1/(2 : ℝ)^(2*r)≤earlyClassicalProbability physicalOrder d f :=
  (early_classical_scalar_lower _ (even_scalar_dimensions r hr).2.2.2).trans
    (original_early_classical_probability physicalOrder r hr hnr d f)

#print axioms eventMass_mono
#print axioms eventMass_le_one
#print axioms original_early_classical_probability
#print axioms original_early_classical_explicit_error
end SixBirdsBH.Limits.EarlyClassical
