import SixBirdsBH.Limits.OptimizedBudget.CounterFamily

/-! Actual original-model asymptotic counterexample at normalized time 1/4.
Each size has its OWN original finite scheduleLaw. No common probability
space, independent axes, empirical word law, or limiting profile is assumed.
The explicit deviation event tends to one, disproving convergence in
probability to the proposed value 1/4 for this admitted growing family. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget.CounterFamily
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure

private theorem shifted_envelope_limit :
    Tendsto (fun r : ℕ => blockFailureEnvelope (r+1)) atTop (𝓝 0) :=
  block_failure_envelope_limit.comp (tendsto_add_atTop_nat 1)

theorem classical_tail_limit : Tendsto classicalTail atTop (𝓝 0) := by
  apply squeeze_zero _ classical_tail_bound shifted_envelope_limit
  intro r
  exact event_mass_nonneg _ _

theorem operational_tail_limit : Tendsto operationalTail atTop (𝓝 0) := by
  apply squeeze_zero _ operational_tail_bound shifted_envelope_limit
  intro r
  exact event_mass_nonneg _ _

theorem coherent_tail_limit : Tendsto coherentTail atTop (𝓝 0) := by
  have he : Tendsto (fun r : ℕ => 2*blockFailureEnvelope (r+1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using shifted_envelope_limit.const_mul 2
  apply squeeze_zero _ coherent_tail_bound he
  intro r
  exact event_mass_nonneg _ _

def normalizedCoherent (r : ℕ) (x : Sample r) : ℝ :=
  (coherentBudget (sampled r x) (cut r) : ℝ) / (Fintype.card (Physical r) : ℝ)

/-- The smaller-budget event is compared with the ACTUAL physical size. -/
theorem coherent_small_implies_separation (r : ℕ) (x : Sample r)
    (hb : coherentBudget (sampled r x) (cut r) ≤ 8*(r+1)) :
    normalizedCoherent r x ≤ 1/5 ∧
      1/25 < |normalizedCoherent r x-1/4| := by
  have hp : (0 : ℝ) < r+1 := by positivity
  have hN : (0 : ℝ) < (Fintype.card (Physical r) : ℝ) := by
    rw [(size_and_time r).1]
    positivity
  have hn : normalizedCoherent r x ≤ 1/5 := by
    unfold normalizedCoherent
    apply (div_le_iff₀ hN).mpr
    rw [(size_and_time r).1]
    have hb' : (coherentBudget (sampled r x) (cut r) : ℝ) ≤ ((8*(r+1) : ℕ) : ℝ) := by
      exact_mod_cast hb
    push_cast at hb' ⊢
    nlinarith
  refine ⟨hn,?_⟩
  rw [abs_of_nonpos (by linarith : normalizedCoherent r x-1/4 ≤ 0)]
  linarith

def coherentDeviation (r : ℕ) : ℝ :=
  eventMass (law r) (fun x => 1/25 < |normalizedCoherent r x-1/4|)

private theorem complement_mass {A : Type*} [Fintype A] (p : FiniteLaw A) (P : A → Prop) :
    eventMass p (fun a => ¬P a) = 1-eventMass p P := by
  have hs : eventMass p P + eventMass p (fun a => ¬P a) = 1 := by
    unfold eventMass
    rw [←Finset.sum_add_distrib,←p.total]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hp : P a <;> simp [hp]
  linarith

/-- Exact finite deviation lower bound; no desired aggregate estimate is an
input. The physical budget upper-tail bound supplies the only error term. -/
theorem coherent_deviation_lower (r : ℕ) :
    1-2*blockFailureEnvelope (r+1) ≤ coherentDeviation r := by
  have hi (x : Sample r) :
      ¬(1/25 < |normalizedCoherent r x-1/4|) →
        8*(r+1) < coherentBudget (sampled r x) (cut r) := by
    intro hn
    by_contra hb
    exact hn (coherent_small_implies_separation r x (Nat.le_of_not_gt hb)).2
  have hm := SixBirdsBH.Limits.Refinement.eventMass_mono (law r) hi
  change eventMass (law r) (fun x => ¬(1/25 < |normalizedCoherent r x-1/4|)) ≤
    coherentTail r at hm
  rw [complement_mass] at hm
  change 1-coherentDeviation r ≤ coherentTail r at hm
  have ht := coherent_tail_bound r
  linarith

/-- Probability of a fixed 1/25 deviation from the proposed normalized
linear value tends to ONE, on the actual original schedule family. -/
theorem coherent_deviation_limit : Tendsto coherentDeviation atTop (𝓝 1) := by
  have hlo : Tendsto (fun r : ℕ => 1-2*blockFailureEnvelope (r+1)) atTop (𝓝 1) := by
    have he := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub (shifted_envelope_limit.const_mul 2)
    simpa only [mul_zero,sub_zero] using he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    coherent_deviation_lower (fun r => event_mass_le_one (law r) _)

theorem not_linear_quarter_convergence :
    ¬Tendsto coherentDeviation atTop (𝓝 0) := by
  intro h
  have he : (1 : ℝ) = 0 := tendsto_nhds_unique coherent_deviation_limit h
  norm_num at he

end SixBirdsBH.Limits.OptimizedBudget.CounterFamily
