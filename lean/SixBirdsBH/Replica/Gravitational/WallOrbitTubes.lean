import SixBirdsBH.Replica.Gravitational.WallOrbitPacking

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


def overlap (s : Finset ℕ) (p : S) :=
  ∑ i ∈ s, (ball (q.point i) (B/8)).indicator (fun _ => (1:ℝ)) p

theorem collar_finite : q.surface q.collar ≠ ∞ := by
  rw [q.collar_area]
  exact ENNReal.ofReal_ne_top

theorem tube_int (i : ℕ) :
    Integrable ((ball (q.point i) (B/8)).indicator (fun _ => (1:ℝ))) q.surface :=
  (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const (measure_ne_top_of_subset (q.tube i) q.collar_finite))

theorem overlap_int (s : Finset ℕ) : Integrable (q.overlap s) q.surface :=
  integrable_finset_sum s (fun i _ => q.tube_int i)

include hB he in
theorem overlap_mass (s : Finset ℕ) :
    (∫ p, q.overlap s p ∂q.surface) = (s.card:ℝ)*diskArea (B/8) := by
  unfold overlap
  rw [integral_finset_sum _ (f := fun i =>
    (ball (q.point i) (B/8)).indicator (fun _ => (1:ℝ))) (fun i _ => q.tube_int i)]
  simp only [integral_indicator_const (1:ℝ) measurableSet_ball,smul_eq_mul,mul_one,measureReal_def,q.embedded he,
    ENNReal.toReal_ofReal (diskArea_pos (by positivity : 0 < B/8)).le,Finset.sum_const,
    nsmul_eq_mul]

include hB he hs in
theorem overlap_bound (ht : 0 ≤ T) (p : S) :
    q.overlap s p ≤ q.collar.indicator (fun _ => pointPrice B*exp T) p := by
  classical
  by_cases hp : p ∈ q.collar
  · rw [indicator_of_mem hp,overlap]
    let r := s.filter (fun i => p ∈ ball (q.point i) (B/8))
    have hr : ∀ i ∈ r, e i ≤ T := fun i hi => hs i (Finset.mem_filter.mp hi).1
    have hu := q.pack hB he hr p ht (fun i hi => (Finset.mem_filter.mp hi).2)
    simpa [r,Set.indicator,Finset.sum_filter] using hu
  · rw [indicator_of_notMem hp,overlap]
    exact le_of_eq (Finset.sum_eq_zero (fun i _ =>
      indicator_of_notMem (fun hi => hp (q.tube i hi)) _))
end Funnel

#print axioms Funnel.overlap
#print axioms Funnel.collar_finite
#print axioms Funnel.tube_int
#print axioms Funnel.overlap_int
#print axioms Funnel.overlap_mass
#print axioms Funnel.overlap_bound
end SixBirdsBH.Replica.Gravitational.WallInverse
