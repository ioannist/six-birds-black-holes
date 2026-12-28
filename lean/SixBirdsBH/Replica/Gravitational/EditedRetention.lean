import SixBirdsBH.Replica.Gravitational.EditedProduct

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
open RecordKernel
variable {R : ℝ} {j : ℕ}


variable (s : Setup) (v : Side)

theorem retained (bey : BeyTheorem24) (t : Tests) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun p => product s v t u p - product s .base t u p) (lawAt s) (𝓝 0) := by
  have hd := ((ratio_zero s v bey t hu).abs.mul_const t.F).add
    (test_zero s v bey t (add_nonneg s.hβ hu)).abs
  simp only [abs_zero,zero_mul,add_zero] at hd
  refine squeeze_zero_norm' ?_ hd
  filter_upwards [product_eq s v bey t hu,product_eq s .base bey t hu,
    available s bey t s.hβ,typical s] with p hv ho hf hw
  have hn := tilt_in hu (fun i => (in_range s .base hw p.1 i).1) (hf.2 .base)
  have he : |weight s .base u p| ≤ 1 := (abs_of_nonneg hn.1).trans_le hn.2
  have hb : |test s v t (s.β+u) p| ≤ t.F :=
    views_bound _ _ _ _ _ s.hΩ (t.clock p.1).1 t.positive.2.2.1 (t.bound p.1) _ _
  rw [Real.norm_eq_abs,hv,ho,show ∀ x y a b : ℝ, x*a-y*b=(x-y)*a+y*(a-b) by
    intros;ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) he

#print axioms retained
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
