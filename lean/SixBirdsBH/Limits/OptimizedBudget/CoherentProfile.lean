import SixBirdsBH.Limits.OptimizedBudget.CoherentThreshold
import SixBirdsBH.Limits.OptimizedBudget.BudgetConvergence

/-! Constructed optimized COHERENT profile on the original one-diary source.
Only actual physical size/time/formation ratios are premises. The two finite
threshold limits, integer floor comparisons and deviation union bound are
proved inputs. Positive actual clocks include normalized time tau=0; the
fast zero-profile regime is included without treating clock zero as scrambled.
No mean, target-cardinality, entropy-rate or probability limit is assumed. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Evaporation.UniformNormalizerChannels
universe u
variable {D F Z : ℕ → Type u}
  [∀j,Fintype (D j)] [∀j,DecidableEq (D j)] [∀j,Unique (D j)]
  [∀j,Fintype (F j)] [∀j,DecidableEq (F j)]
  [∀j,Fintype (Z j)] [∀j,DecidableEq (Z j)]
  {n : ℕ → ℕ} {order : ∀j,ClassicalWires (D j) (F j) (Z j) ≃ Fin (n j+1)}

/-- The actual original coherent budget/N converges in probability to the
q16 root, including its constructed zero value in the fast regime. -/
theorem original_coherent_profile_in_probability
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val)
    (tau kappa : ℝ) (hN : Tendsto (fun j => n j+1) atTop atTop)
    (htau : tau<1) (hkappa : kappa<1)
    (ht : Tendsto (fun j => ((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hk : Tendsto (fun j => (Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa)) :
    ∀eps : ℝ,0<eps →
      Tendsto (fun j => eventMass (scheduleLaw (order:=order j))
        (fun x => eps < |(coherentBudget (sampledSchedule x.1 x.2) (c j) : ℝ)/
          (n j+1 : ℕ)-coherentProfile tau kappa|)) atTop (𝓝 0) := by
  have hr := coherent_profile_range tau kappa htau hkappa
  refine budget_converges_from_floor_tails
    (fun j => PhysicalNormalizerChannel (ClassicalWires (D j) (F j) (Z j)) ×
      SuffixChannels (order j))
    (fun j => scheduleLaw (order:=order j))
    (fun j x => coherentBudget (sampledSchedule x.1 x.2) (c j))
    (fun j => n j+1) hN (coherentProfile tau kappa) (coherentProfileCap tau) hr.1 hr.2 ?_ ?_
  · intro beta hbeta hbelow
    have hb : Tendsto (fun j => (Nat.floor (beta*((n j+1 : ℕ) : ℝ)) : ℝ)/(n j+1 : ℕ))
        atTop (𝓝 beta) :=
      (tendsto_nat_floor_mul_div_atTop hbeta.1.le).comp (tendsto_natCast_atTop_atTop.comp hN)
    exact original_coherent_threshold_below (order:=order) c hc
      (fun j => Nat.floor (beta*((n j+1 : ℕ) : ℝ))) tau kappa beta hN htau hkappa ht hk hb hbelow
  · intro beta hbeta habove
    have hb : Tendsto (fun j => (Nat.floor (beta*((n j+1 : ℕ) : ℝ)) : ℝ)/(n j+1 : ℕ))
        atTop (𝓝 beta) :=
      (tendsto_nat_floor_mul_div_atTop hbeta.1.le).comp (tendsto_natCast_atTop_atTop.comp hN)
    exact original_coherent_threshold_above (order:=order) c hc
      (fun j => Nat.floor (beta*((n j+1 : ℕ) : ℝ))) tau kappa beta hN htau hkappa
      ht hk hb habove hbeta.2

/-- In the fast regime the limit is literally zero, not a claimed exponent
zero at beta=0. The original coherent budget remains nonnegative. -/
theorem original_coherent_fast_profile_zero
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val)
    (tau kappa : ℝ) (hN : Tendsto (fun j => n j+1) atTop atTop)
    (htau : tau<1) (hkappa : kappa<1)
    (ht : Tendsto (fun j => ((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hk : Tendsto (fun j => (Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa))
    (hfast : 1+kappa≤2*tau) :
    ∀eps : ℝ,0<eps →
      Tendsto (fun j => eventMass (scheduleLaw (order:=order j))
        (fun x => eps < (coherentBudget (sampledSchedule x.1 x.2) (c j) : ℝ)/(n j+1 : ℕ)))
        atTop (𝓝 0) := by
  have h := original_coherent_profile_in_probability (order:=order) c hc tau kappa hN htau hkappa ht hk
  have hz := coherent_profile_zero tau kappa hfast
  have he (j : ℕ) (x : PhysicalNormalizerChannel (ClassicalWires (D j) (F j) (Z j)) ×
      SuffixChannels (order j)) :
      |(coherentBudget (sampledSchedule x.1 x.2) (c j) : ℝ)/(n j+1 : ℕ)-coherentProfile tau kappa| =
        (coherentBudget (sampledSchedule x.1 x.2) (c j) : ℝ)/(n j+1 : ℕ) := by
    rw [hz,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  intro eps heps
  simpa only [he] using h eps heps

end SixBirdsBH.Limits.OptimizedBudget
