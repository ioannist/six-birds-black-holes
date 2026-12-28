import SixBirdsBH.Replica.Gravitational.MarkedPriors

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

variable {J : Band}

def first (l Φ T : ℝ) (init : C(ℝ, H)) (V : Score H (Cell l)) : SingleTest l :=
  ⟨fun x => V ((T,init (energyAt l Φ x)),x),
    V.continuous.comp ((continuous_const.prodMk (init.continuous.comp (en_cont l Φ))).prodMk
      continuous_id)⟩

def observe (E : ListOf D) (β : ℝ) (J : Band) (T : ℝ)
    (init : C(ℝ, H)) (P : Score H (Fin D)) :=
  ∑ i, gibbs β E J i * P ((T,init (E i)),i)

theorem weighted_diff (E : ListOf D) (J : Band) {z : ℝ} (hz : 0 < z)
    (hr : Rich β z E J) (v w e : Fin D → ℝ) (he : ∀ i, |v i - w i| ≤ e i) :
    |(∑ i, gibbs β E J i * v i) - ∑ i, gibbs β E J i * w i| ≤ z⁻¹ * countMean e := by
  rw [← Finset.sum_sub_distrib,countMean,← mul_assoc,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg ((normalized β E J).1 i)]
  refine mul_le_mul ?_ (he _) (abs_nonneg _) (by positivity)
  simpa only [one_div,_root_.mul_inv_rev] using hr.2 i

omit [CompactSpace H] in
theorem Close.read (hp : Close h ha n T P V) (bey : BeyTheorem24)
    (hn : Tendsto n atTop atTop) (hT : 0 ≤ T) (hΦ : 0 < Φ) (hβ : 0 ≤ β)
    (hm : Admitted h (SourceLimit.unitCost Φ l) J) (init : C(ℝ,H)) :
    Tendsto (fun p => observe (X l a Φ p.1 p.2) β J T init (P p))
      (physicalDraws h ha n) (𝓝 (prior l Φ β J (first l Φ T init V))) := by
  obtain ⟨z,hz,hg⟩ := rich bey h ha hΦ hβ hn hm
  refine (initial_law bey h ha hΦ hβ hn hm (first l Φ T init V)).congr_dist ?_
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η,hη,heu⟩ := shrink z⁻¹ (half_pos hε)
  filter_upwards [hp η hη,hg] with p hi hr
  obtain ⟨e,he,he',hv⟩ := hi
  rw [dist_zero_right,Real.norm_of_nonneg dist_nonneg,dist_comm,Real.dist_eq]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  let E := X l a Φ p.1 p.2
  refine (weighted_diff E J hz hr (fun i => P p ((T,init (E i)),i))
    (fun i => first l Φ T init V (live h a p.1 p.2 i)) e ?_).trans
    ((mul_le_mul_of_nonneg_left he' (by positivity)).trans heu)
  intro i
  simp only [first,ContinuousMap.coe_mk,physical_value h Φ]
  exact hv T ⟨hT,le_rfl⟩ _ i

/-- On the original full or positive-mass band Gibbs law,
with the energy used to start the same observer. -/
theorem prior_heads (bey : BeyTheorem24) (ha : 0 < a) (hn : Tendsto n atTop atTop)
    (hr : DeterministicRows h R n) (hT : 0 ≤ T) (hΦ : 0 < Φ) (hβ : 0 ≤ β)
    (hm : Admitted h (SourceLimit.unitCost Φ l) J)
    (g : ℝ) (hΩ : 0 < Ω) (init : C(ℝ,H)) (W : Writer H) (f : C(H, ℝ)) (k : ℕ) :
    Tendsto (fun p => observe (X l a Φ p.1 p.2) β J T init
      ((actual h ha g Φ hΩ R p).head T W f k))
      (physicalDraws h ha n)
      (𝓝 (prior l Φ β J (first l Φ T init ((native h g Φ hΩ).head T W f k)))) :=
  (heads bey ha hn hr hT g Φ hΩ W f k).read bey hn hT hΦ hβ hm init

#print axioms weighted_diff
#print axioms Close.read
#print axioms prior_heads
end SixBirdsBH.Replica.Gravitational.MarkedLimit
