import SixBirdsBH.Replica.Gravitational.RowLawResidual

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open SixBirdsBH.Evaporation Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles Fermion Quenched
open SourceLimit hiding X
open Polynomial
variable {N P : ℕ → ℕ} {F : ∀ i, Fin 2 → Mat (N i)} {D : ℕ} {l : ℝ} {x : Alg} {p y : ℝ[X]}
variable (h : 0 < l) (H : Frozen N P (mixed l) F)
open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium Set

def empirical (h : 0 < l) (R : Reference D) (f : SingleTest l) :=
  (D : ℝ)⁻¹ * ∑ i, f (Sslot h R i)

theorem mean_cost (R : Reference D) (f g : SingleTest l) :
    dist (empirical h R f) (empirical h R g) ≤ ‖f-g‖ := by
  rw [dist_eq_norm,empirical,empirical,←mul_sub,←Finset.sum_sub_distrib,norm_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (D : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ (D:ℝ)⁻¹)).trans ?_
  have hb (i : Fin D) : ‖f (Sslot h R i) - g (Sslot h R i)‖ ≤ ‖f-g‖ :=
    (f-g).norm_coe_le_norm _
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hb i))
    (by positivity : 0 ≤ (D : ℝ)⁻¹)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) inv_mul_le_one

include h in
theorem law_cost (f g : SingleTest l) :
    dist (∫ x, f x ∂law l) (∫ x, g x ∂law l) ≤ ‖f-g‖ := by
  haveI := bohr_raw_q_probability_measure_isProb h
  have hi (u : SingleTest l) : Integrable u (law l) :=
    u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [dist_eq_norm,←integral_sub (hi f) (hi g)]
  refine (norm_integral_le_of_norm_le_const (C := ‖f-g‖)
    (.of_forall fun x => (f-g).norm_coe_le_norm x)).trans (by simp)

theorem old_moment (p : ℝ[X]) :
    Tendsto (fun j => empirical h (slot H j) (probe l p)) atTop
      (𝓝 (∫ x, probe l p x ∂law l)) := by
  have ht := finite_trace h H (allowed' p)
  rw [marginal h] at ht
  simp only [evaluated_probe h,Probe.eval,avg,trace_diagonal,Complex.re_sum,Complex.ofReal_re,
    div_eq_inv_mul] at ht
  exact ht

#print axioms mean_cost
#print axioms law_cost
#print axioms old_moment
end SixBirdsBH.Replica.Gravitational.Pinch
