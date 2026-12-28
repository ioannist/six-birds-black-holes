import SixBirdsBH.Replica.Gravitational.MarkedEvents
import SixBirdsBH.Replica.Gravitational.MarkedEnsemble

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
open RecordKernel

theorem read_change (E : ListOf D) (B : Coupling D) (g : ℝ) (hΩ : 0 < Ω) (hδ : 0 ≤ δ)
    (hL : 0 ≤ L) (i : Fin D) {u v : Tape m → ℝ}
    (huv : ∀ r, |u r - v r| ≤ L * (events r : ℝ)) :
    |readAt E B g Ω δ i u - readAt E B g Ω δ i v| ≤
      L * (m * δ * (g^2 * ‖B‖^2)) := by
  have he := bohr_expected_jumps_le E B g hΩ hδ (pureAt i) (pure_prob i).1 (pure_prob i).2 m
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hL)
  unfold readAt bohrPathRecordExpectation
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (path_nn E B g hΩ hδ i z),mul_left_comm L,
    ← read_events E z]
  exact mul_le_mul_of_nonneg_left (huv _) (path_nn E B g hΩ hδ i z)

theorem path_change (E : ListOf D) (B : Coupling D) (g : ℝ) (hΩ : 0 < Ω) (hδ : 0 ≤ δ)
    (hL : 0 ≤ L) (β : ℝ) (J : Band) {u v : ℝ → Tape m → ℝ}
    (huv : ∀ e r, |u e r - v e r| ≤ L * (events r : ℝ)) :
    |jointPath E B g Ω δ (gibbs β E J) u - jointPath E B g Ω δ (gibbs β E J) v| ≤
      L * (m * δ * (g^2 * ‖B‖^2)) := by
  rcases D.eq_zero_or_pos with hd|hd
  · subst D
    simp only [jointPath,Finset.univ_eq_empty,Finset.sum_empty,sub_zero,abs_zero]
    positivity
  have hp := normalized β E J
  let C := L * (m * δ * (g^2 * ‖B‖^2))
  have hs : C = ∑ i, gibbs β E J i * C := by rw [← Finset.sum_mul,hp.2 hd,one_mul]
  unfold jointPath
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hs.ge)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (hp.1 _)]
  exact mul_le_mul_of_nonneg_left (read_change E B g hΩ hδ hL i (huv _)) (hp.1 _)

theorem path_sum (E : ListOf D) (B : Coupling D) (g Ω δ : ℝ) (π : ListOf D)
    (u : ℕ → ℝ → Tape m → ℝ) (K : ℕ) :
    jointPath E B g Ω δ π (fun e r => ∑ k ∈ Finset.range K, u k e r) =
      ∑ k ∈ Finset.range K, jointPath E B g Ω δ π (u k) := by
  unfold jointPath bohrPathRecordExpectation
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

#print axioms read_change
#print axioms path_change
#print axioms path_sum
end SixBirdsBH.Replica.Gravitational.MarkedLimit
