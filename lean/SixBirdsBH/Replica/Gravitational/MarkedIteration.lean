import SixBirdsBH.Replica.Gravitational.MarkedTransfer
import SixBirdsBH.Replica.Gravitational.MarkedSurvival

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
variable {h : 0 < l} {ha : 0 < a} {R : ∀ d, Reference d}
  {P : (p : ℕ × Sample) → Score H (Fin p.1)} {V : Score H (Cell l)}

/-- One envelope per state, uniform over the clock and the entire
retained history. No assumption of measurability for the witness. -/
def Close (h : 0 < l) (ha : 0 < a) (n : ℕ → ℕ) (T : ℝ)
    (P : (p : ℕ × Sample) → Score H (Fin p.1)) (V : Score H (Cell l)) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ p in physicalDraws h ha n, ∃ e : Fin p.1 → ℝ,
    (∀ i, 0 ≤ e i) ∧ countMean e ≤ ε ∧
    ∀ t ∈ Icc 0 T, ∀ z i, |P p ((t,z),i) - V ((t,z),here h (a := a) p i)| ≤ e i

theorem shrink (K : ℝ) (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ K*η ≤ ε := by
  refine ⟨ε/(|K|+1),by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left ((le_abs_self K).trans (by linarith)) hε.le

theorem Close.transfer (hp : Close h ha n T P V) (bey : BeyTheorem24)
    (hn : Tendsto n atTop atTop) (hr : DeterministicRows h R n)
    (g Φ : ℝ) (hΩ : 0 < Ω) (W : Writer H) (k : ℕ) :
    Close h ha n T (fun p => (actual h ha g Φ hΩ R p).transfer T W k (P p))
      ((native h g Φ hΩ).transfer T W k V) := by
  intro ε hε
  let K := g^2 * (Oprice l+1)^2
  have hk : 0 ≤ K := by unfold K; positivity
  obtain ⟨η,hη,heu⟩ := shrink (K+1) hε
  have ht := compact_tests bey ha hn hr (work_compact g Φ hΩ T W h k V) hη
  filter_upwards [hp η hη,ht,limits bey h ha hn R] with p hi hj hs
  obtain ⟨e,he,he',hv⟩ := hi
  obtain ⟨b,hb,hb',hu⟩ := hj
  let B := actual h ha g Φ hΩ R p
  let r (i j : Fin p.1) := B.kernel (i,j)
  have hc (j : Fin p.1) : (∑ i, r i j) ≤ K :=
    (bohr_rate_column_operator_bound (X l a Φ p.1 p.2) (O h ha (R p.1) p.2) g hΩ j).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs.2.2 2) (sq_nonneg _))
  refine ⟨fun i => (∑ j, r i j * e j) + b i,
    fun i => add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (B.positive _ _) (he _)) (hb i),
    ?_,?_⟩
  · rw [add_avg]
    refine (add_le_add ((avg_column r he hc).trans (mul_le_mul_of_nonneg_left he' hk))
      hb').trans ?_
    simpa only [add_mul,one_mul] using heu
  · intro t hT z i
    exact (transfer_diff g Φ hΩ T W h ha R p k V (P p) (t,z) i e (hv t hT)).trans
      (add_le_add le_rfl (hu _ (mem_image_of_mem _ (show (t,z) ∈ Icc 0 T ×ˢ univ from
        ⟨hT,mem_univ _⟩)) i))

theorem hazard_limit (bey : BeyTheorem24) (ha : 0 < a) (hn : Tendsto n atTop atTop)
    (hr : DeterministicRows h R n) (g Φ : ℝ) (hΩ : 0 < Ω) :
    Tendsto (fun p => countMean (fun i => |(actual h ha g Φ hΩ R p).hazard i -
      (native h g Φ hΩ).hazard (here h (a := a) p i)|)) (physicalDraws h ha n) (𝓝 0) := by
  simp_rw [physical_hazard]
  exact one_test bey ha hn hr _

theorem Close.evolve (hp : Close h ha n T P V) (bey : BeyTheorem24)
    (hn : Tendsto n atTop atTop) (hr : DeterministicRows h R n) (hT : 0 ≤ T)
    (g Φ : ℝ) (hΩ : 0 < Ω) :
    Close h ha n T (fun p => (actual h ha g Φ hΩ R p).evolve (P p))
      ((native h g Φ hΩ).evolve V) := by
  intro ε hε
  obtain ⟨M,hM,hu⟩ := score_bound V T
  obtain ⟨η,hη,heu⟩ := shrink (T*(1+T*M)) hε
  filter_upwards [hp η hη,(hazard_limit bey ha hn hr g Φ hΩ).eventually_lt_const hη]
    with p hi hj
  obtain ⟨e,he,he',hv⟩ := hi
  let B := actual h ha g Φ hΩ R p
  let A := native h g Φ hΩ
  let x := here h (a := a) p
  let b := fun i => |B.hazard i-A.hazard (x i)|
  refine ⟨fun i => T * (e i + T*M*b i),fun i => by have := he i; unfold b; positivity,?_,?_⟩
  · rw [mul_avg,add_avg,mul_avg]
    refine (mul_le_mul_of_nonneg_left (add_le_add he' (mul_le_mul_of_nonneg_left hj.le
      (mul_nonneg hT hM))) hT).trans ?_
    linarith
  · intro t ht z i
    exact flow_change ht.1 ht.2 (B.haz_nn i) (A.haz_nn (x i))
      (f := fun s => P p ((s,z),i)) (b := fun s => V ((s,z),x i))
      (by fun_prop) (by fun_prop) (fun s hs => hu s hs _ _) (fun s hs => hv s hs _ _)

#print axioms shrink
#print axioms Close.transfer
#print axioms hazard_limit
#print axioms Close.evolve
end SixBirdsBH.Replica.Gravitational.MarkedLimit
