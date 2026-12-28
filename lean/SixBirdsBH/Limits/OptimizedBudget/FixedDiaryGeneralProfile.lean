import SixBirdsBH.Limits.OptimizedBudget.TupleLowerProfile
import SixBirdsBH.Limits.OptimizedBudget.TupleUpperProfile
import SixBirdsBH.Limits.OptimizedBudget.BudgetConvergence

/-! Actual fixed-positive-diary optimized budget profiles for kappa < 1.
Only original physical size/time/formation ratios are premises. The actual
lower and upper threshold returns supply both sides of convergence, with
all diary rows sharing one optimized access union. Positive actual clocks
include normalized time tau=0; the constructed fast profile is zero.
Empty diaries, clock zero, kappa=1 and tau=1 retain their separate returns.
No efficiency, decoder-depth, gravitational or common-sample-space claim. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget.FixedDiaryGeneralProfile
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Evaporation.FinalChannelSource SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Limits.EarlyClassical
universe u
variable {D : Type u} [Fintype D] [DecidableEq D]
  {F Z : ℕ  →  Type u} [∀j,Fintype (F j)] [∀j,DecidableEq (F j)]
  [∀j,Fintype (Z j)] [∀j,DecidableEq (Z j)]
  {n : ℕ  →  ℕ} {order : ∀j,ClassicalWires D (F j) (Z j) ≃ Fin (n j+1)}

private theorem actual_formation_range (kappa : ℝ) (hkappa : kappa < 1)
    (hF : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa)) :
    0 ≤ kappa ∧ kappa < 1 :=
  ⟨ge_of_tendsto' hF (fun j=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),hkappa⟩

/-- All original diary Z logicals optimize ONE shared interior support union.
The q=4^|D| entropy root is the actual normalized descriptive budget limit. -/
theorem original_fixed_diary_classical_profile_in_probability (hm : 0 < Fintype.card D)
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0 < (c j).val)
    (tau kappa : ℝ) (hN : Tendsto (fun j=>n j+1) atTop atTop)
    (htau : tau < 1) (hkappa : kappa < 1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hF : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa)) :
    ∀eps : ℝ,0 < eps  → 
      Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
        (fun x=>eps < |(descriptiveBudget (sampledSchedule x.1 x.2) (c j) : ℝ)/
          (n j+1 : ℕ)-tupleProfile (Fintype.card D) tau kappa|)) atTop (𝓝 0) := by
  have hk := actual_formation_range kappa hkappa hF
  have hr := tuple_profile_range (Fintype.card D) hm tau kappa htau hk.2
  refine budget_converges_from_floor_tails
    (fun j=>PhysicalNormalizerChannel (ClassicalWires D (F j) (Z j)) × SuffixChannels (order j))
    (fun j=>scheduleLaw (order:=order j))
    (fun j x=>descriptiveBudget (sampledSchedule x.1 x.2) (c j))
    (fun j=>n j+1) hN (tupleProfile (Fintype.card D) tau kappa)
    (tupleProfileCap (Fintype.card D) tau) hr.1 hr.2 ?_ ?_
  · intro beta hbeta hbelow
    have hb : Tendsto (fun j=>(Nat.floor (beta*((n j+1 : ℕ) : ℝ)) : ℝ)/(n j+1 : ℕ))
        atTop (𝓝 beta) :=
      (tendsto_nat_floor_mul_div_atTop hbeta.1.le).comp (tendsto_natCast_atTop_atTop.comp hN)
    exact TupleLowerProfile.original_fixed_diary_classical_lower_cdf (order:=order)
      hm c hc (fun j=>Nat.floor (beta*((n j+1 : ℕ) : ℝ))) tau kappa beta
      hN htau hk.2 ht hF hb hbeta.1.le hbelow
  · intro beta hbeta habove
    have hb : Tendsto (fun j=>(Nat.floor (beta*((n j+1 : ℕ) : ℝ)) : ℝ)/(n j+1 : ℕ))
        atTop (𝓝 beta) :=
      (tendsto_nat_floor_mul_div_atTop hbeta.1.le).comp (tendsto_natCast_atTop_atTop.comp hN)
    exact TupleUpperProfile.original_fixed_diary_classical_upper_tail (order:=order)
      hm c hc (fun j=>Nat.floor (beta*((n j+1 : ℕ) : ℝ))) tau kappa beta
      hN htau hk.2 ht hF hb habove hbeta.2

/-- Operational classical recovery has the SAME actual optimized budget and
therefore the same normalized profile; no new decoder or cost premise. -/
theorem original_fixed_diary_operational_profile_in_probability (hm : 0 < Fintype.card D)
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0 < (c j).val)
    (tau kappa : ℝ) (hN : Tendsto (fun j=>n j+1) atTop atTop)
    (htau : tau < 1) (hkappa : kappa < 1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hF : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa)) :
    ∀eps : ℝ,0 < eps  → 
      Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
        (fun x=>eps < |(operationalBudget (sampledSchedule x.1 x.2) (c j) : ℝ)/
          (n j+1 : ℕ)-tupleProfile (Fintype.card D) tau kappa|)) atTop (𝓝 0) := by
  simpa only [classical_budgets_equal] using
    original_fixed_diary_classical_profile_in_probability (order:=order)
      hm c hc tau kappa hN htau hkappa ht hF

/-- ALL original diary X/Z logicals optimize ONE shared access union. The
q=4^(2|D|) entropy root is the actual coherent budget profile, with original
reference/formation semantics retained by the two physical tail returns. -/
theorem original_fixed_diary_coherent_profile_in_probability (hm : 0 < Fintype.card D)
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0 < (c j).val)
    (tau kappa : ℝ) (hN : Tendsto (fun j=>n j+1) atTop atTop)
    (htau : tau < 1) (hkappa : kappa < 1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hF : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa)) :
    ∀eps : ℝ,0 < eps  → 
      Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
        (fun x=>eps < |(coherentBudget (sampledSchedule x.1 x.2) (c j) : ℝ)/
          (n j+1 : ℕ)-tupleProfile (2*Fintype.card D) tau kappa|)) atTop (𝓝 0) := by
  have hk := actual_formation_range kappa hkappa hF
  have hell : 0 < 2*Fintype.card D := Nat.mul_pos (by decide : 0 < 2) hm
  have hr := tuple_profile_range (2*Fintype.card D) hell tau kappa htau hk.2
  refine budget_converges_from_floor_tails
    (fun j=>PhysicalNormalizerChannel (ClassicalWires D (F j) (Z j)) × SuffixChannels (order j))
    (fun j=>scheduleLaw (order:=order j))
    (fun j x=>coherentBudget (sampledSchedule x.1 x.2) (c j))
    (fun j=>n j+1) hN (tupleProfile (2*Fintype.card D) tau kappa)
    (tupleProfileCap (2*Fintype.card D) tau) hr.1 hr.2 ?_ ?_
  · intro beta hbeta hbelow
    have hb : Tendsto (fun j=>(Nat.floor (beta*((n j+1 : ℕ) : ℝ)) : ℝ)/(n j+1 : ℕ))
        atTop (𝓝 beta) :=
      (tendsto_nat_floor_mul_div_atTop hbeta.1.le).comp (tendsto_natCast_atTop_atTop.comp hN)
    exact TupleLowerProfile.original_fixed_diary_coherent_lower_cdf (order:=order)
      hm c hc (fun j=>Nat.floor (beta*((n j+1 : ℕ) : ℝ))) tau kappa beta
      hN htau hk.2 ht hF hb hbeta.1.le hbelow
  · intro beta hbeta habove
    have hb : Tendsto (fun j=>(Nat.floor (beta*((n j+1 : ℕ) : ℝ)) : ℝ)/(n j+1 : ℕ))
        atTop (𝓝 beta) :=
      (tendsto_nat_floor_mul_div_atTop hbeta.1.le).comp (tendsto_natCast_atTop_atTop.comp hN)
    exact TupleUpperProfile.original_fixed_diary_coherent_upper_tail (order:=order)
      hm c hc (fun j=>Nat.floor (beta*((n j+1 : ℕ) : ℝ))) tau kappa beta
      hN htau hk.2 ht hF hb habove hbeta.2

end SixBirdsBH.Limits.OptimizedBudget.FixedDiaryGeneralProfile
