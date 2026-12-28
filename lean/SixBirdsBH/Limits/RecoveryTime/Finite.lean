import SixBirdsBH.Limits.RecoveryTime.Time
import SixBirdsBH.Limits.RecoveryTime.Scalar

/-! UNCHECKED. Finite-cut TWO-SIDED tails for the existing ORIGINAL radiation
collapse times, center (N+m+k)/2, before any normalized-limit argument. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.RecoveryTime
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z≃Fin (n+1)}

include order in
private theorem physical_size : n+1=Fintype.card D+Fintype.card F+Fintype.card Z := by
  have h : Fintype.card (ClassicalWires D F Z)=n+1 := by simpa using Fintype.card_congr order
  simpa only [ClassicalWires,Fintype.card_sum,Nat.add_assoc] using h.symm

private theorem radiation_access_card (c : EvaporationClock (n+1)) :
    (accessSet (order:=order) c ∅).card=c.val := by
  simpa using access_card (order:=order) c ∅ (by simp [LegalInterior])

private theorem early_radiation_bound (c : EvaporationClock (n+1))
    (he:2*c.val≤n+1+Fintype.card D+Fintype.card F) :
    earlyBound (accessSet (order:=order) c ∅)≤
      (1/2 : ℝ)^(n+1+Fintype.card D+Fintype.card F-2*c.val) := by
  have hN : Fintype.card (ClassicalWires D F Z)=n+1 := by simpa using Fintype.card_congr order
  have h := early_dyadic_envelope (n+1) (Fintype.card D) (Fintype.card F) (Fintype.card Z)
    c.val (by omega) (physical_size (order:=order)) (by have := c.isLt; omega) he
  unfold earlyBound
  apply (min_le_right _ _).trans
  simpa only [hN,radiation_access_card] using h

private theorem late_radiation_bounds (c : EvaporationClock (n+1))
    (hl:n+1+Fintype.card D+Fintype.card F≤2*c.val) :
    min 1 (((4^Fintype.card D-1)*2^(Fintype.card (ClassicalWires D F Z)-Fintype.card D+Fintype.card F) : ℕ) *
      complementFraction (accessSet (order:=order) c ∅))≤
      (1/2 : ℝ)^(2*c.val-(n+1+Fintype.card D+Fintype.card F)) ∧
    min 1 (((2^Fintype.card D-1)*2^(Fintype.card (ClassicalWires D F Z)+Fintype.card F) : ℕ) *
      complementFraction (accessSet (order:=order) c ∅))≤
      (1/2 : ℝ)^(2*c.val-(n+1+Fintype.card D+Fintype.card F)) := by
  have hN : Fintype.card (ClassicalWires D F Z)=n+1 := by simpa using Fintype.card_congr order
  have hm : Fintype.card D≤n+1 := by have := physical_size (order:=order); omega
  have hcf : complementFraction (accessSet (order:=order) c ∅)=
      (((4^(n+1-c.val)-1 : ℕ) : ℝ)/((4^(n+1)-1 : ℕ) : ℝ)) := by
    simp only [complementFraction,hN,show n+1≠0 by omega,if_false,radiation_access_card]
  have hratio : 0≤(((4^(n+1-c.val)-1 : ℕ) : ℝ)/((4^(n+1)-1 : ℕ) : ℝ)) := by positivity
  have hc := bad_counts_le_power (n+1) (Fintype.card D) (Fintype.card F) hm
  have htail := late_dyadic_envelope (n+1) (n+1+Fintype.card D+Fintype.card F) c.val
    (by omega) (by have := c.isLt; omega) hl
  constructor
  · apply (min_le_right _ _).trans
    rw [hN,hcf]
    exact (mul_le_mul_of_nonneg_right hc.1 hratio).trans htail
  · apply (min_le_right _ _).trans
    rw [hN,hcf]
    exact (mul_le_mul_of_nonneg_right hc.2 hratio).trans htail

theorem original_classical_time_early (c : EvaporationClock (n+1)) (hc:0<c.val) (d : D)
    (he:2*c.val≤n+1+Fintype.card D+Fintype.card F) :
    eventMass (scheduleLaw (order:=order)) (fun x=>
      descriptiveCollapseTime (sampledSchedule x.1 x.2)≤c.val)≤
      (1/2 : ℝ)^(n+1+Fintype.card D+Fintype.card F-2*c.val) := by
  have h := original_classical_early_upper (order:=order) c hc ∅ d
  simpa only [classical_collapse_iff_source] using h.trans (early_radiation_bound c he)

theorem original_quantum_time_early (c : EvaporationClock (n+1)) (hc:0<c.val) (d : D)
    (he:2*c.val≤n+1+Fintype.card D+Fintype.card F) :
    eventMass (scheduleLaw (order:=order)) (fun x=>
      coherentCollapseTime (sampledSchedule x.1 x.2)≤c.val)≤
      (1/2 : ℝ)^(n+1+Fintype.card D+Fintype.card F-2*c.val) := by
  have h := original_quantum_early_upper (order:=order) c hc ∅ d
  simpa only [quantum_collapse_iff_source] using h.trans (early_radiation_bound c he)

theorem original_classical_time_late (c : EvaporationClock (n+1)) (hc:0<c.val)
    (hl:n+1+Fintype.card D+Fintype.card F≤2*c.val) :
    eventMass (scheduleLaw (order:=order)) (fun x=>
      c.val<descriptiveCollapseTime (sampledSchedule x.1 x.2))≤
      (1/2 : ℝ)^(2*c.val-(n+1+Fintype.card D+Fintype.card F)) := by
  have h := original_classical_failure_upper (order:=order) c hc ∅
  simpa only [classical_late_iff_source] using h.trans (late_radiation_bounds c hl).2

theorem original_quantum_time_late (c : EvaporationClock (n+1)) (hc:0<c.val)
    (hl:n+1+Fintype.card D+Fintype.card F≤2*c.val) :
    eventMass (scheduleLaw (order:=order)) (fun x=>
      c.val<coherentCollapseTime (sampledSchedule x.1 x.2))≤
      (1/2 : ℝ)^(2*c.val-(n+1+Fintype.card D+Fintype.card F)) := by
  have h := original_quantum_failure_upper (order:=order) c hc ∅
  simpa only [quantum_late_iff_source] using h.trans (late_radiation_bounds c hl).1

#print axioms original_classical_time_early
#print axioms original_quantum_time_early
#print axioms original_classical_time_late
#print axioms original_quantum_time_late
end SixBirdsBH.Limits.RecoveryTime
