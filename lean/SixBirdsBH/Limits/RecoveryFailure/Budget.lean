import SixBirdsBH.Limits.RecoveryFailure.Original

/-! UNCHECKED. Fixed legal-subset recovery witnesses give upper tails of the
ORIGINAL minimum interior budgets. No optimized-subset distribution or lower
bound is inferred from this fixed-J test. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.RecoveryFailure
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z≃Fin (n+1)}

theorem event_mass_mono {T : Type*} [Fintype T] (μ : FiniteLaw T)
    (P Q : T→Prop) (h:∀x,P x→Q x) : eventMass μ P≤eventMass μ Q := by
  unfold eventMass
  apply Finset.sum_le_sum
  intro x _
  by_cases hp:P x
  · simp only [if_pos hp,if_pos (h x hp)]
    exact le_rfl
  · simp only [if_neg hp]
    split_ifs <;> first | exact μ.nonneg x | exact le_rfl

/-- Fully explicit original-source profile at one fixed legal J. The actual
physical-size and disjoint radiation/interior-cardinality laws pay h=N-a. -/
theorem original_failure_profiles (c : EvaporationClock (n+1)) (hc:0<c.val)
    (J : Finset (ClassicalWires D F Z)) (hJ:LegalInterior (order:=order) c J) :
    (eventMass (scheduleLaw (order:=order))
      (fun x=>¬CoherentSuccess (sampledSchedule x.1 x.2) c J)≤
      min 1 ((((4^Fintype.card D-1)*2^(n+1-Fintype.card D+Fintype.card F) : ℕ) : ℝ) *
        (((4^(n+1-(c.val+J.card))-1 : ℕ) : ℝ)/((4^(n+1)-1 : ℕ) : ℝ)))) ∧
    (eventMass (scheduleLaw (order:=order))
      (fun x=>¬ClassicalSuccess (sampledSchedule x.1 x.2) c J)≤
      min 1 ((((2^Fintype.card D-1)*2^(n+1+Fintype.card F) : ℕ) : ℝ) *
        (((4^(n+1-(c.val+J.card))-1 : ℕ) : ℝ)/((4^(n+1)-1 : ℕ) : ℝ)))) := by
  have hN : Fintype.card (ClassicalWires D F Z)=n+1 := by
    simpa only [Fintype.card_fin] using Fintype.card_congr order
  have hn : n+1≠0 := by omega
  constructor
  · have h := original_quantum_failure_upper (order:=order) c hc J
    simpa only [complementFraction,hN,if_neg hn,access_card c J hJ] using h
  · have h := original_classical_failure_upper (order:=order) c hc J
    simpa only [complementFraction,hN,if_neg hn,access_card c J hJ] using h

/-- The lower-level event is failure of ONE fixed legal interior subset.
An optimal budget exceeding its size implies that actual-source failure. -/
theorem original_quantum_budget_tail (c : EvaporationClock (n+1)) (hc:0<c.val)
    (J : Finset (ClassicalWires D F Z)) (hJ:LegalInterior (order:=order) c J) :
    eventMass (scheduleLaw (order:=order))
      (fun x=>J.card<coherentBudget (sampledSchedule x.1 x.2) c)≤
    min 1 (((4^Fintype.card D-1)*2^(Fintype.card (ClassicalWires D F Z)-Fintype.card D+Fintype.card F) : ℕ) *
      complementFraction (accessSet (order:=order) c J)) := by
  have hsub (x : PhysicalNormalizerChannel (ClassicalWires D F Z) × SuffixChannels order) :
      J.card<coherentBudget (sampledSchedule x.1 x.2) c →
      ¬CoherentSuccess (sampledSchedule x.1 x.2) c J := by
    intro hbig hs
    exact (Nat.not_lt_of_ge (coherentBudget_le _ c ⟨J,hJ,rfl,hs⟩)) hbig
  exact (event_mass_mono (scheduleLaw (order:=order)) _ _ hsub).trans
    (original_quantum_failure_upper (order:=order) c hc J)

theorem original_classical_budget_tails (c : EvaporationClock (n+1)) (hc:0<c.val)
    (J : Finset (ClassicalWires D F Z)) (hJ:LegalInterior (order:=order) c J) :
    (eventMass (scheduleLaw (order:=order))
      (fun x=>J.card<descriptiveBudget (sampledSchedule x.1 x.2) c)≤
      min 1 (((2^Fintype.card D-1)*2^(Fintype.card (ClassicalWires D F Z)+Fintype.card F) : ℕ) *
        complementFraction (accessSet (order:=order) c J))) ∧
    (eventMass (scheduleLaw (order:=order))
      (fun x=>J.card<operationalBudget (sampledSchedule x.1 x.2) c)≤
      min 1 (((2^Fintype.card D-1)*2^(Fintype.card (ClassicalWires D F Z)+Fintype.card F) : ℕ) *
        complementFraction (accessSet (order:=order) c J))) := by
  have hd (x : PhysicalNormalizerChannel (ClassicalWires D F Z) × SuffixChannels order) :
      J.card<descriptiveBudget (sampledSchedule x.1 x.2) c →
      ¬ClassicalSuccess (sampledSchedule x.1 x.2) c J := by
    intro hbig hs
    exact (Nat.not_lt_of_ge (descriptiveBudget_le _ c ⟨J,hJ,rfl,hs⟩)) hbig
  have ho (x : PhysicalNormalizerChannel (ClassicalWires D F Z) × SuffixChannels order) :
      J.card<operationalBudget (sampledSchedule x.1 x.2) c →
      ¬ClassicalSuccess (sampledSchedule x.1 x.2) c J := by
    intro hbig hs
    have hop := (classical_descriptive_iff_operational _ c J).mp hs
    exact (Nat.not_lt_of_ge (operationalBudget_le _ c ⟨J,hJ,rfl,hop⟩)) hbig
  exact ⟨(event_mass_mono (scheduleLaw (order:=order)) _ _ hd).trans
      (original_classical_failure_upper (order:=order) c hc J),
    (event_mass_mono (scheduleLaw (order:=order)) _ _ ho).trans
      (original_classical_failure_upper (order:=order) c hc J)⟩

#print axioms event_mass_mono
#print axioms original_failure_profiles
#print axioms original_quantum_budget_tail
#print axioms original_classical_budget_tails
end SixBirdsBH.Limits.RecoveryFailure
