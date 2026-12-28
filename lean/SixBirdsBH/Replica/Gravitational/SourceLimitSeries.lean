import SixBirdsBH.Replica.Gravitational.SourceLimitModes

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open Polynomial Polynomial.Chebyshev

theorem band_slot (h : 0 < l) {x : ListOf D} (hx : UnitBand l x) (i : Fin D) :
    x i ∈ Icc (-bohrRawRadius l) (bohrRawRadius l) := by
  have hr := radius_pos h
  have hl := hx i
  rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul] at hl
  exact abs_le.mp hl

theorem diagonal_limit {x y : ∀ d, ListOf d}
    {u v : ℝ} (hx : ∀ d i, x d i ∈ Icc u v) (hy : ∀ d i, y d i ∈ Icc u v)
    (ht : Tendsto (fun d => ‖x d - y d‖) atTop (𝓝 0)) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc u v)) :
    Tendsto (fun d => ‖Matrix.diagonal (fun i => f (x d i)) -
      Matrix.diagonal (fun i => f (y d i))‖) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε/2) (half_pos hε)
  filter_upwards [ht.eventually_lt_const hδ] with d hd
  rw [dist_zero_right,Real.norm_of_nonneg (norm_nonneg _),Matrix.diagonal_sub,
    Matrix.l2_opNorm_diagonal]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr
  intro i
  have hxy : dist (x d i) (y d i) < δ := by
    rw [dist_eq_norm]
    exact (norm_le_pi_norm (x d - y d) i).trans_lt hd
  have he := (hu _ (hx d i) _ (hy d i) hxy).le
  rwa [dist_eq_norm] at he

theorem price_zero (h : 0 < l) {x y : ∀ d, ListOf d}
    (hx : ∀ d, UnitBand l (x d)) (hy : ∀ d, UnitBand l (y d))
    (ht : Tendsto (fun d => ‖x d - y d‖) atTop (𝓝 0)) :
    Tendsto (fun d => ∑' k, costOf l (x d) (y d) k) atTop (𝓝 0) := by
  have hh : Tendsto (fun d => ∑' k, costOf l (x d) (y d) k) atTop (𝓝 (∑' _ : ℕ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence ((bohr_mehler_log_price_summable h).mul_left 4)
    · intro k
      let f (z : ℝ) : ℂ := ↑((T ℝ ((k+1:ℕ) : ℤ)).eval (z/bohrRawRadius l))
      have hf : Continuous f := by unfold f; fun_prop
      have hd := diagonal_limit (fun d => band_slot h (hx d)) (fun d => band_slot h (hy d))
        ht hf.continuousOn
      have hc := hd.const_mul (2 * bohrMehlerLogCoeff l k)
      rw [mul_zero] at hc
      exact hc
    · exact .of_forall fun d k => by
        simpa only [Real.norm_of_nonneg (cost_nn h _ _ k),abs_of_nonneg (cost_nn h _ _ k)] using
          cost_bound h (hx d) (hy d) k
  simpa only [tsum_zero] using hh

#print axioms band_slot
#print axioms diagonal_limit
#print axioms price_zero
end SixBirdsBH.Replica.Gravitational.SourceLimit
