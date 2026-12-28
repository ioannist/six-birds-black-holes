import SixBirdsBH.Replica.Gravitational.MarkedLocal
import SixBirdsBH.Replica.Gravitational.MarkedReadout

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

theorem shrinking (k : ℕ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 ≤ δ → δ < r → ∀ m : ℕ, m*δ ≤ T →
    ∀ z i, |trialHead E B g Ω δ T W f m k z i -
      (chain E B g hΩ).head T W f k ((m*δ,z),i)| ≤ ε := by
  induction k generalizing ε with
  | zero =>
    refine ⟨1,zero_lt_one,fun δ _ _ m _ z i => ?_⟩
    simp only [trial_zero,Jump.head,ContinuousMap.coe_mk,chain_rate,sub_self,abs_zero]
    exact hε.le
  | succ k ih =>
    let K := g^2 * ‖B‖^2 + 1
    let A := chain E B g hΩ
    let J := A.transfer T W k (A.head T W f k)
    obtain ⟨η,hη,he⟩ := shrink (T*K) hε
    obtain ⟨r,hr,hv⟩ := ih hη
    obtain ⟨c,hc,hu⟩ := time_control J T hη
    refine ⟨min r c,lt_min hr hc,fun δ hδ hd m hm z i => ?_⟩
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hd
    refine le_trans (b := m*δ * (K*η)) ?_
      ((mul_le_mul_of_nonneg_right hm (by unfold K; positivity)).trans (by rwa [← mul_assoc]))
    induction m with
    | zero => simp [trial_start,Jump.start]
    | succ m ih' =>
      rw [Nat.cast_succ,add_mul,one_mul] at hm ⊢
      have ht : m*δ ≤ T := (le_add_of_nonneg_right hδ).trans hm
      rw [add_mul]
      have ha := local_bound E B g hΩ T W f m k z i hη.le hδ (hv _ hδ h1 _ ht)
        (ih' ht) (hu _ δ (by positivity) hδ hm h2 z i)
      rw [Nat.cast_succ,add_mul,one_mul] at ha
      exact ha

open RecordKernel

theorem clock_limit {N : ℕ → ℕ} {d : ℕ → ℝ} (hd : ∀ j, 0 ≤ d j)
    (ht : ∀ j, N j * d j = T) (hl : Tendsto d atTop (𝓝 0))
    (k : ℕ) (init : C(ℝ,H)) (β : ℝ) (J : Band) :
    Tendsto (fun j => jointPath E B g Ω (d j) (gibbs β E J)
      (fun e => inspect T (d j) W f (N j) k (init e))) atTop
      (𝓝 (observe E β J T init ((chain E B g hΩ).head T W f k))) := by
  unfold jointPath observe
  refine tendsto_finset_sum _ (fun i _ => Tendsto.const_mul _ ?_)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr,hu⟩ := shrinking E B g hΩ T W f k (half_pos hε)
  filter_upwards [hl.eventually_lt_const hr] with j hj
  have he := hu _ (hd j) hj (N j) (ht j).le (init (E i)) i
  rw [ht j] at he
  rw [Real.dist_eq]
  exact he.trans_lt (half_lt_self hε)

#print axioms shrinking
#print axioms clock_limit
end SixBirdsBH.Replica.Gravitational.MarkedLimit
