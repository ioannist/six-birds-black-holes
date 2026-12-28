import SixBirdsBH.Replica.Gravitational.ThermalUVLaw
import SixBirdsBH.Replica.Gravitational.ThermalUVProcess

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalUV
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
set_option maxHeartbeats 560000
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {u v t r x y z δ ε b : ℝ} {n m k : ℕ}


open SoftClock hiding unitCost window prior weight
open TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium
open BohrThermalEmissionContinuumReturn BohrBeyRigidity SourceLimit MarkedLimit
variable {J : Band}

variable {H : Type*} [MetricSpace H]
namespace Rates
variable (A : Rates) {V Z : Plane}

theorem tail_zero (t u : ℝ) : A.tail 0 (t,u) = 1 := rfl
theorem tail_succ (n : ℕ) (t u : ℝ) : A.tail (n+1) (t,u) = A.step t u (A.tail n) := rfl
theorem mass_zero (t u : ℝ) : A.mass 0 (t,u) = A.stay t u := by
  rw [mass,ContinuousMap.sub_apply,tail_zero,tail_succ,tail,A.step_one,sub_sub_cancel]

theorem mass_succ (n : ℕ) (t u : ℝ) : A.mass (n+1) (t,u) = A.step t u (A.mass n) := by
  rw [mass,ContinuousMap.sub_apply,tail_succ,A.tail_succ (n+1),mass,A.step_sub]

theorem tail_nn (k : ℕ) (ht : 0 ≤ t) (hu : 0 ≤ u) : 0 ≤ A.tail k (t,u) := by
  induction k generalizing t u with
  | zero => exact zero_le_one
  | succ k ih => exact A.step_nonneg ht hu fun _ hs _ hv => ih hs.1 hv.1

theorem mass_nn (k : ℕ) (ht : 0 ≤ t) (hu : 0 ≤ u) : 0 ≤ A.mass k (t,u) := by
  induction k generalizing t u with
  | zero => rw [A.mass_zero];exact (A.stay_pos _ _).le
  | succ k ih =>
    rw [A.mass_succ]
    exact A.step_nonneg ht hu fun _ hs _ hv => ih hs.1 hv.1

theorem tail_le (k : ℕ) (ht : 0 ≤ t) (hu : 0 ≤ u) : A.tail k (t,u) ≤ 1 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have h := A.mass_nn k ht hu
    rw [mass,ContinuousMap.sub_apply,sub_nonneg] at h
    exact h.trans ih

theorem mass_le (k : ℕ) (ht : 0 ≤ t) (hu : 0 ≤ u) : A.mass k (t,u) ≤ 1 :=
  (sub_le_self _ (A.tail_nn (k+1) ht hu)).trans (A.tail_le k ht hu)

theorem mass_sum (k : ℕ) (t u : ℝ) :
    (∑ i ∈ Finset.range k, A.mass i (t,u)) = 1 - A.tail k (t,u) := by
  induction k with
  | zero => simp [tail_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,mass,ContinuousMap.sub_apply]
    abel
end Rates

#print axioms Rates.mass_zero
#print axioms Rates.mass_succ
#print axioms Rates.tail_nn
#print axioms Rates.mass_nn
#print axioms Rates.tail_le
#print axioms Rates.mass_le
#print axioms Rates.mass_sum
end SixBirdsBH.Replica.Gravitational.ThermalUV
