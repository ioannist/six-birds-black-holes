import SixBirdsBH.Replica.Gravitational.MarkedAverages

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

abbrev physicalDraws (h : 0 < l) (ha : 0 < a) (n : ℕ → ℕ) := draws (law h ha) n

theorem limits (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (hn : Tendsto n atTop atTop)
    (R : ∀ d, Reference d) :
    ∀ᶠ p in physicalDraws h ha n, 2 ≤ p.1 ∧ ‖Bp h ha (R p.1) p.2‖ ≤ limitPrice l + 1 ∧
      ‖O h ha (R p.1) p.2‖ ≤ Oprice l + 1 := by
  have hb := of_small hn (coupling_small bey h ha R)
  have he := of_small hn (joint_small bey h ha 0 R)
  filter_upwards [(sizes (law h ha) hn).eventually (eventually_ge_atTop 2),
    hb.eventually_lt_const zero_lt_one,he.eventually_lt_const zero_lt_one] with p hd ht hu
  refine ⟨hd,?_,?_⟩
  · have hc := norm_le_norm_sub_add (Bp h ha (R p.1) p.2) (Cquant h (R p.1))
    rw [add_comm]
    exact hc.trans (add_le_add ht.le (reference_le h _))
  · have ho : ‖O h ha (R p.1) p.2 - Oref h (R p.1)‖ ≤ 1 :=
      (le_max_right _ _).trans hu.le
    rw [add_comm]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add ho (Oref_bound h _))

def err (h : 0 < l) (ha : 0 < a) (R : ∀ d, Reference d) (p : ℕ × Sample)
    (u : SquareTest l) : Fin p.1 → ℝ :=
  residual h u (averageK h u) (Bp h ha (R p.1) p.2) (level l a p.1 p.2)

theorem one_test (bey : BeyTheorem24) (ha : 0 < a) (hn : Tendsto n atTop atTop)
    (hr : DeterministicRows h R n) (u : SquareTest l) :
    Tendsto (fun p => countMean (fun i => |err h ha R p u i|)) (physicalDraws h ha n)
      (𝓝 0) := by
  have ht := averaged h ha u (averageK h u) bey R hn (hr u _ (fun _ => rfl))
  have hs := of_mean hn (fun d hd => (ordinary h ha u (averageK h u) bey R hd).1)
    (fun d w => by unfold actualSq squaredAverage; positivity) ht
  have hu := hs.sqrt
  rw [Real.sqrt_zero] at hu
  exact squeeze_zero (fun p => by unfold countMean; positivity) (fun p =>
    square_abs (err h ha R p u)) hu

theorem empirical (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a)
    (hn : Tendsto n atTop atTop) (f : SingleTest l) :
    Tendsto (fun p : ℕ × Sample => countMean fun i => f (live h a p.1 p.2 i))
      (physicalDraws h ha n) (𝓝 (∫ x, f x ∂bohrRawQProbabilityMeasure l)) := by
  have hu := (quant_weak h f).comp (sizes (law h ha) hn)
  have hv := of_small hn (grid_gap_small bey h ha (atStart f))
  refine hu.congr_dist ?_
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hv
  filter_upwards [(sizes (law h ha) hn).eventually (eventually_ge_atTop 1)] with p hp
  rw [dist_comm,Real.dist_eq]
  change |countMean (fun i => f (live h a p.1 p.2 i)) -
    countMean (fun i => f (quantCell h p.1 i))| ≤ _
  refine (avg_change _ _).trans ?_
  refine (mono (fun i => gap_slot h (atStart f) (level l a p.1 p.2) i i)).trans_eq ?_
  exact const_avg hp _

#print axioms limits
#print axioms one_test
#print axioms empirical
end SixBirdsBH.Replica.Gravitational.MarkedLimit
