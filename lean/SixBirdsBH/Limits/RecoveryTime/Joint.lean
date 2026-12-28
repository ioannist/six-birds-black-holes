import SixBirdsBH.Limits.RecoveryTime.Finite
import SixBirdsBH.Limits.Saturation.Time

/-! UNCHECKED. Actual recovery and genuine conditioned-entropy saturation
on the SAME retained sampled schedule. Union only: no independence assumption. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.RecoveryTime
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open SixBirdsBH.Limits.Saturation SixBirdsBH.Prediction.OriginalSaturation

theorem event_mass_or_le {T : Type*} [Fintype T] (μ : FiniteLaw T) (P Q : T→Prop) :
    eventMass μ (fun x=>P x∨Q x)≤eventMass μ P+eventMass μ Q := by
  unfold eventMass
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hp:P x <;> by_cases hq:Q x <;> simp only [hp,hq,true_or,false_or,if_true,if_false]
  all_goals linarith [μ.nonneg x]

universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z≃Fin (n+1)}

/-- Classical recovery retains unknown formation; saturation entropy is the
conditioned pure classical source for each d,f. Both events use exactly x. -/
theorem original_classical_joint (e l t : EvaporationClock (n+1))
    (he:0<e.val) (hl:0<l.val) (d0 : D)
    (hEarly:2*e.val≤n+1+Fintype.card D+Fintype.card F)
    (hLate:n+1+Fintype.card D+Fintype.card F≤2*l.val)
    (hSat:n+1≤2*t.val) (d : D→Bool) (f : F→Bool) :
    eventMass (scheduleLaw (order:=order)) (fun x=>
      (descriptiveCollapseTime (sampledSchedule x.1 x.2)≤e.val ∨
        l.val<descriptiveCollapseTime (sampledSchedule x.1 x.2)) ∨
        t.val<classicalSaturationTime (sampledSchedule x.1 x.2) (by omega) d f)≤
      (1/2 : ℝ)^(n+1+Fintype.card D+Fintype.card F-2*e.val)+
      (1/2 : ℝ)^(2*l.val-(n+1+Fintype.card D+Fintype.card F))+
      (1/2 : ℝ)^Nat.dist (2*t.val) (n+1) := by
  have hu := event_mass_or_le (scheduleLaw (order:=order))
    (fun x=>descriptiveCollapseTime (sampledSchedule x.1 x.2)≤e.val ∨
      l.val<descriptiveCollapseTime (sampledSchedule x.1 x.2))
    (fun x=>t.val<classicalSaturationTime (sampledSchedule x.1 x.2) (by omega) d f)
  have hr := (event_mass_or_le (scheduleLaw (order:=order)) _ _).trans
    (add_le_add (original_classical_time_early (order:=order) e he d0 hEarly)
      (original_classical_time_late (order:=order) l hl hLate))
  exact hu.trans (add_le_add hr (classical_saturationTime_tail_bound (physicalOrder:=order) d f t hSat))

/-- Quantum saturation uses conditioned q=m, whereas recovery uses the actual
formation-purified source. Their separate source types are not identified. -/
theorem original_quantum_joint (e l t : EvaporationClock (n+1))
    (he:0<e.val) (hl:0<l.val) (d0 : D)
    (hEarly:2*e.val≤n+1+Fintype.card D+Fintype.card F)
    (hLate:n+1+Fintype.card D+Fintype.card F≤2*l.val)
    (hSat:n+1+Fintype.card D≤2*t.val) (f : F→Bool) :
    eventMass (scheduleLaw (order:=order)) (fun x=>
      (coherentCollapseTime (sampledSchedule x.1 x.2)≤e.val ∨
        l.val<coherentCollapseTime (sampledSchedule x.1 x.2)) ∨
        t.val<quantumSaturationTime (sampledSchedule x.1 x.2) f)≤
      (1/2 : ℝ)^(n+1+Fintype.card D+Fintype.card F-2*e.val)+
      (1/2 : ℝ)^(2*l.val-(n+1+Fintype.card D+Fintype.card F))+
      (1/2 : ℝ)^Nat.dist (2*t.val) (n+1+Fintype.card D) := by
  have hu := event_mass_or_le (scheduleLaw (order:=order))
    (fun x=>coherentCollapseTime (sampledSchedule x.1 x.2)≤e.val ∨
      l.val<coherentCollapseTime (sampledSchedule x.1 x.2))
    (fun x=>t.val<quantumSaturationTime (sampledSchedule x.1 x.2) f)
  have hr := (event_mass_or_le (scheduleLaw (order:=order)) _ _).trans
    (add_le_add (original_quantum_time_early (order:=order) e he d0 hEarly)
      (original_quantum_time_late (order:=order) l hl hLate))
  exact hu.trans (add_le_add hr (quantum_saturationTime_tail_bound (physicalOrder:=order) f t hSat))

#print axioms event_mass_or_le
#print axioms original_classical_joint
#print axioms original_quantum_joint
end SixBirdsBH.Limits.RecoveryTime
