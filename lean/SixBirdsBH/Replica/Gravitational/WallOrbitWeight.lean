import SixBirdsBH.Replica.Gravitational.WallOrbitSweep

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)


variable {b₀ : ℝ} (hb₀ : 0 < b₀) (m : ℕ)

variable {P Q : ℕ → ℝ} {R T : ℝ}

open Metric
variable {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L) {e : ℕ → ℝ}


variable {S U : Type} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U]


namespace Funnel
variable (q : Funnel S U B L e) (he : ∀ i, B ≤ e i) {s : Finset ℕ}
    (hs : ∀ i ∈ s, e i ≤ T)


include hB hL he q

theorem finite_orbit (s : Finset ℕ) :
    ∑ i ∈ s, exp (-2*e i) ≤ (2*collarPrice B*(1+L))*exp (-B) := by
  let c := 2*collarPrice B*(1+L)
  have hi (i : ℕ) (_ : i ∈ s) : Integrable (sweep (e i)) (volume.restrict (Ioi B)) :=
    (sweep_int (e i)).integrableOn
  have hj : Integrable (fun t => c*exp (-t)) (volume.restrict (Ioi B)) :=
    (integrableOn_exp_neg_Ioi B).const_mul _
  have hu : ∀ᵐ t ∂volume.restrict (Ioi B), (∑ i ∈ s, sweep (e i) t) ≤ c*exp (-t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 ≤ t := (hB.trans ht).le
    rw [sweep_count]
    have hc := q.primitive_bound (s := s.filter (fun i => e i < t)) hB hL he
      (fun i hi => (Finset.mem_filter.mp hi).2.le) ht'
    refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*exp (-2*t))).trans_eq ?_
    unfold c
    rw [show -t = t+(-2*t) by ring,exp_add]
    ring
  have ha := integral_mono_ae (integrable_finset_sum s hi) hj hu
  rw [integral_finset_sum s hi,integral_const_mul,integral_exp_neg_Ioi] at ha
  have hh (i : ℕ) := sweep_eq (he i)
  simpa only [hh] using ha

theorem orbit_weight :
    Summable (fun i => exp (-2*e i)) ∧
    ∑' i, exp (-2*e i) ≤ (2*collarPrice B*(1+L))*exp (-B) := by
  have hn : (0 : ℕ → ℝ) ≤ fun i => exp (-2*e i) := fun _ => (exp_pos _).le
  exact ⟨summable_of_sum_le hn (q.finite_orbit hB hL he),
    Real.tsum_le_of_sum_le hn (q.finite_orbit hB hL he)⟩
end Funnel

#print axioms Funnel.finite_orbit
#print axioms Funnel.orbit_weight
end SixBirdsBH.Replica.Gravitational.WallInverse
