import SixBirdsBH.Replica.Gravitational.MarkedBand
import SixBirdsBH.Replica.Gravitational.MarkedCutoff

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
variable {h : 0 < l} {ha : 0 < a} {J : Band} {p : ℕ × Sample}

theorem band_upper (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (hn : Tendsto n atTop atTop)
    {U : Set (Cell l)} (hc : IsClosed U) (hu : bohrRawQProbabilityMeasure l (frontier U) = 0)
    (f : SingleTest l) {b : ℝ} (hb : (∫ x, U.indicator f x ∂bohrRawQProbabilityMeasure l) < b) :
    ∀ᶠ p in physicalDraws h ha n, countMean (fun i => U.indicator f (live h a p.1 p.2 i)) < b := by
  obtain ⟨m,hm⟩ := ((approx_integral h hc hu f).eventually_lt_const hb).exists
  filter_upwards [(empirical bey h ha hn (majorant hc f m)).eventually_lt_const hm] with p hp
  exact lt_of_le_of_lt (mono (fun i => majorizes hc f m _)) hp

theorem band_both (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (hΦ : 0 < Φ)
    (hn : Tendsto n atTop atTop) (J : Band) (f : SingleTest l) :
    Tendsto (fun p : ℕ × Sample => countMean (fun i =>
      (region l Φ J).indicator f (live h a p.1 p.2 i))) (physicalDraws h ha n)
        (𝓝 (∫ x, (region l Φ J).indicator f x ∂bohrRawQProbabilityMeasure l)) := by
  have hc := region_closed l Φ J
  have hu := boundary_null h hΦ J
  apply tendsto_order.mpr
  refine ⟨?_,fun b hb => band_upper bey h ha hn hc hu f hb⟩
  intro b hb
  have ht := band_upper bey h ha hn hc hu (-f) (b := -b)
  have he (x : Cell l) : (region l Φ J).indicator (⇑(-f)) x =
      -(region l Φ J).indicator f x := by
    by_cases h : x ∈ region l Φ J <;> simp [h]
  simp_rw [he,integral_neg,neg_lt_neg_iff,countMean,Finset.sum_neg_distrib,mul_neg] at ht
  simpa only [neg_lt_neg_iff,countMean] using ht hb

def weight (l Φ β : ℝ) : SingleTest l :=
  ⟨fun x => Real.exp (-(β * energyAt l Φ x)),
    Real.continuous_exp.comp (continuous_const.mul (en_cont l Φ)).neg⟩

def num (Φ β : ℝ) (J : Band) (v : SingleTest l) :=
  ∫ x, (region l Φ J).indicator (⇑(weight l Φ β * v)) x ∂bohrRawQProbabilityMeasure l

def prior (l Φ β : ℝ) (J : Band) (v : SingleTest l) :=
  num Φ β J v / num Φ β J (1 : SingleTest l)

theorem denom (h : 0 < l) (Φ β : ℝ) (hm : Admitted h (SourceLimit.unitCost Φ l) J) :
    0 < num Φ β J (1 : SingleTest l) := by
  haveI := bohr_raw_q_probability_measure_isProb h
  have hw (x) : 0 < weight l Φ β x := Real.exp_pos _
  have hi := (weight l Φ β).continuous.integrable_of_hasCompactSupport
    (μ := bohrRawQProbabilityMeasure l) (HasCompactSupport.of_compactSpace _)
  have hs : Function.support ((region l Φ J).indicator (weight l Φ β)) = region l Φ J := by
    ext x
    by_cases hx : x ∈ region l Φ J <;> simp [hx,(hw x).ne']
  rw [num,mul_one,integral_pos_iff_support_of_nonneg
    (Set.indicator_nonneg fun x _ => (hw x).le)
    (hi.indicator (region_closed l Φ J).measurableSet),hs]
  exact weight_pos h Φ hm

#print axioms band_upper
#print axioms band_both
#print axioms denom
end SixBirdsBH.Replica.Gravitational.MarkedLimit
