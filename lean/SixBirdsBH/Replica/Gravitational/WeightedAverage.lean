import SixBirdsBH.Replica.Gravitational.WeightedDefect

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

variable (h : 0 < l) (ha : 0 < a) (u : SquareTest l) (v : SingleTest l)

def detSq (R : Reference D) :=
  squaredAverage (residual h u v (Cquant h R) (quant h D))
def actualSq (R : Reference D) (w : Sample) :=
  squaredAverage (residual h u v (Bp h ha R w) (level l a D w))

theorem ordinary (bey : BeyTheorem24) (R : ∀ d, Reference d) (hd : 2 ≤ D) :
    Integrable (actualSq h ha u v (R D)) (law h ha D) ∧
    (∫ w, actualSq h ha u v (R D) w ∂law h ha D) ≤
      2 * detSq h u v (R D) + 2 * ∫ w, rowCost h ha u v (R D) w ^ 2 ∂law h ha D := by
  let c := 2 * detSq h u v (R D)
  let r := rowCost h ha u v (R D)
  have hr := (cost_small h ha u v bey R).int D hd 2
  have hh : Integrable (fun w => c + 2 * r w ^ 2) (law h ha D) :=
    (integrable_const c).add (hr.const_mul _)
  have hb (w) : actualSq h ha u v (R D) w ≤ c + 2 * r w ^ 2 :=
    avg_le _ _ (residual_bound h ha u v (R D) w)
  have hm : Measurable (actualSq h ha u v (R D)) :=
    measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
      (residual_meas h ha u v (R D) i).pow_const 2)
  have hi := under hm (fun w => by unfold actualSq squaredAverage; positivity) hb hh
  refine ⟨hi,(integral_mono hi hh hb).trans_eq ?_⟩
  rw [integral_add (integrable_const c) (hr.const_mul 2)]
  simp [c,integral_const_mul]

/-- At every growing physical size sequence, the genuine deterministic
mean-square hypothesis suffices for the source-averaged rows. -/
theorem averaged (bey : BeyTheorem24) (R : ∀ d, Reference d) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun j => detSq h u v (R (n j))) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ w, actualSq h ha u v (R (n j)) w ∂law h ha (n j)) atTop (𝓝 0) := by
  have hc := ((cost_small h ha u v bey R).lim 2 (by decide)).comp hn
  have he := (ht.const_mul 2).add (hc.const_mul 2)
  rw [mul_zero,add_zero] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [hn.eventually (eventually_ge_atTop 2)] with j hj
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => by unfold actualSq squaredAverage; positivity))]
  exact (ordinary h ha u v bey R hj).2

#print axioms ordinary
#print axioms averaged
end SixBirdsBH.Replica.Gravitational.SourceLimit
