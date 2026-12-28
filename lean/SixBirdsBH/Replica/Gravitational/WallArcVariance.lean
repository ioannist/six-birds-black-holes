import SixBirdsBH.Replica.Gravitational.WallArcDecay

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)

def firstCost (D : ℕ) := ∫ X, cost hl X ∂law lam D

theorem cost_variance (hD : 2 ≤ D) :
    firstCost hl D ≤ √(secondCost hl D) := by
  let c := firstCost hl D
  haveI := probability hl hD
  have hi := wall_int hl hD (cost_cont hl D)
  have hj := wall_int hl hD ((cost_cont hl D).pow 2)
  have hk : Integrable (fun X => cost hl X * (2*c)) (law lam D) := hi.mul_const _
  have hn : (0:ℝ) ≤ ∫ X, cost hl X ^ 2 - cost hl X * (2*c) + c^2 ∂law lam D :=
    integral_nonneg fun X => by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (cost hl X-c)]
  have hu : Integrable (fun X => cost hl X ^ 2 - cost hl X * (2*c)) (law lam D) := hj.sub hk
  rw [integral_add hu (integrable_const _),integral_sub hj hk,integral_mul_const,
    integral_const,probReal_univ,one_smul] at hn
  change 0 ≤ secondCost hl D - c * (2*c) + c^2 at hn
  change c ≤ _
  exact Real.le_sqrt_of_sq_le (by nlinarith)

include bey in
theorem cost_small : Tendsto (secondCost hl) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => cost_nn hl) ?_ (cost_decay hl bey)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  exact le_mul_of_one_le_left (cost_nn hl) (by exact_mod_cast hd)

include bey in
theorem first_small : Tendsto (firstCost hl) atTop (𝓝 0) := by
  have ht := (cost_small hl bey).sqrt
  rw [Real.sqrt_zero] at ht
  exact squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg fun _ => positive_cost hl))
    ((eventually_ge_atTop (2:ℕ)).mono fun _ hd => cost_variance hl hd) ht

#print axioms firstCost
#print axioms cost_variance
#print axioms cost_small
#print axioms first_small
end SixBirdsBH.Replica.Gravitational.WallInverse
