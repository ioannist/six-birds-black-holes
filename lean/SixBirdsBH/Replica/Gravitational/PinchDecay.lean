import SixBirdsBH.Replica.Gravitational.PinchDiffuse

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open Set BohrThermalEmissionContinuumReturn
open SourceLimit hiding X
variable {l : ℝ} (h : 0 < l)

open Polynomial BohrBeyEquilibrium
variable {u v f g p y : ℝ[X]} {n m : ℕ}

variable {W : Cell l × Cell l → ℝ}

include h in
theorem propagated (hw : Continuous W) (m : ℕ) :
    (step (rate l))^[m] (T l W) = T l (fun s => multiplier s^m * W s) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih,step_T h (show
      Continuous (fun s => multiplier s^m * W s) from ((multiplier_cont l).pow m).mul hw)]
    simp only [pow_succ',multiplier,mul_assoc]

include h in
theorem vanish (hw : Continuous W) :
    Tendsto (fun m : ℕ => (step (rate l))^[m+m] (T l W) 1 1) atTop (𝓝 0) := by
  haveI := bohr_raw_q_probability_measure_isProb h
  simp only [propagated h hw,T,eval_one,mul_one,pow_add,←sq]
  rw [←integral_zero (μ := pairLaw l) (G := ℝ)]
  apply tendsto_integral_of_dominated_convergence (fun s => ‖W s‖)
    (fun m => ((((multiplier_cont l).pow m).pow 2).mul hw).aestronglyMeasurable)
    (hw.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  · intro m
    filter_upwards [contract h] with s hs
    rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (pow_nonneg hs.1 _)
      (pow_le_one₀ hs.1 hs.2.le))
  · filter_upwards [contract h] with s hs
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hs.1 hs.2).pow 2).mul_const (W s)

#print axioms propagated
#print axioms vanish
end SixBirdsBH.Replica.Gravitational.Pinch
