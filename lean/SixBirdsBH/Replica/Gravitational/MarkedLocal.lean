import SixBirdsBH.Replica.Gravitational.MarkedStep
import SixBirdsBH.Replica.Gravitational.MarkedInterval
import SixBirdsBH.Replica.Gravitational.MarkedTransfer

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
variable (E : ListOf D) (B : Coupling D) (g : ℝ) (hΩ : 0 < Ω)
  (T : ℝ) (W : Writer H) (f : C(H,ℝ))

theorem local_transfer (m k : ℕ) (z : H) (i : Fin D) (hη : 0 ≤ η)
    (V : Score H (Fin D))
    (hv : ∀ u j, |trialHead E B g Ω δ T W f m k u j - V ((m*δ,u),j)| ≤ η) :
    |(∑ j, bohrSimpleTransitionRate E B g Ω i j *
          trialHead E B g Ω δ T W f m k (W k (T-m*δ,E i-E j,z)) j) -
       (chain E B g hΩ).transfer T W k V ((m*δ,z),i)| ≤ g^2 * ‖B‖^2 * η := by
  rw [finite_transfer,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb := bohr_total_rate_operator_bound E B (g := g) hΩ i
  rw [bohr_simple_rate_eq_transition_sum E B hΩ] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hη)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have hr : 0 ≤ bohrSimpleTransitionRate E B g Ω i j := (chain E B g hΩ).positive _ _
  rw [← mul_sub,abs_mul,abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (hv _ _) hr

theorem local_bound (m k : ℕ) (z : H) (i : Fin D) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hv : ∀ u j, |trialHead E B g Ω δ T W f m k u j -
      (chain E B g hΩ).head T W f k ((m*δ,u),j)| ≤ η)
    (he : |trialHead E B g Ω δ T W f m (k+1) z i -
      (chain E B g hΩ).head T W f (k+1) ((m*δ,z),i)| ≤ L)
    (hs : let A := chain E B g hΩ
          let J := A.transfer T W k (A.head T W f k)
          ∀ s ∈ Icc (m*δ) (m*δ+δ), |J ((m*δ,z),i) - J ((s,z),i)| ≤ η) :
    |trialHead E B g Ω δ T W f (m+1) (k+1) z i -
      (chain E B g hΩ).head T W f (k+1) (((m+1:ℕ)*δ,z),i)| ≤
        L + δ*((g^2*‖B‖^2+1)*η) := by
  let A := chain E B g hΩ
  let J := A.transfer T W k (A.head T W f k)
  let t := (m:ℝ)*δ
  let r := bohrSimpleRate E B g Ω i
  let a := Real.exp (-δ*r)
  let b := emissionTickFactor δ r
  have hx : A.hazard i = r := chain_rate _ _ _ _ _
  have hr : 0 ≤ r := hx ▸ A.haz_nn i
  have hp := hold (t := t) hδ (A.haz_nn i) (fun s => J ((s,z),i))
    (by fun_prop) hs
  rw [Nat.cast_succ,add_mul,one_mul,trial_step]
  refine (abs_sub_le _ (a * A.head T W f (k+1) ((t,z),i) + b * J ((t,z),i)) _).trans
    ((add_le_add (show _ ≤ L + δ*(g^2*‖B‖^2 * η) from ?_) (show |a * A.head T W f (k+1) ((t,z),i) + b * J ((t,z),i) -
      A.head T W f (k+1) ((t+δ,z),i)| ≤ δ * η from ?_)).trans ?_)
  · change |a * _ + b * _ - (a * _ + b * _)| ≤ _
    rw [add_sub_add_comm,← mul_sub,← mul_sub]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (survival_le hδ hr)).trans he
    · have hb := bohr_tick_factor_bounds hδ hr
      have hb₀ : 0 ≤ b := (div_nonneg hδ (by positivity)).trans hb.1
      rw [abs_mul,abs_of_nonneg hb₀]
      exact mul_le_mul hb.2 (local_transfer E B g hΩ T W f m k z i hη _ hv)
        (abs_nonneg _) hδ
  · unfold a b
    rw [← hx]
    exact hp
  · exact le_of_eq (by ring)

#print axioms local_transfer
#print axioms local_bound
end SixBirdsBH.Replica.Gravitational.MarkedLimit
