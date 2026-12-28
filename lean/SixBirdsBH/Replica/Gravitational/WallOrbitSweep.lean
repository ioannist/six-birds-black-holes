import SixBirdsBH.Replica.Gravitational.WallOrbitCount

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


def sweep (x : ℝ) := (Ioi x).indicator (fun t => 2 * exp (-2*t))

theorem sweep_int (x : ℝ) : Integrable (sweep x) := by
  apply (integrable_indicator_iff measurableSet_Ioi).mpr
  exact (integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0) x).const_mul _

theorem sweep_eq {x : ℝ} (hx : B ≤ x) :
    (∫ t in Ioi B, sweep x t) = exp (-2*x) := by
  rw [sweep,setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi hx),
    integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0)]
  ring

theorem sweep_count (s : Finset ℕ) (e : ℕ → ℝ) (t : ℝ) :
    (∑ i ∈ s, sweep (e i) t) =
      ((s.filter (fun i => e i < t)).card:ℝ) * (2 * exp (-2*t)) := by
  classical
  rw [←nsmul_eq_mul,←Finset.sum_const,Finset.sum_filter]
  simp [sweep,indicator]

#print axioms sweep
#print axioms sweep_int
#print axioms sweep_eq
#print axioms sweep_count
end SixBirdsBH.Replica.Gravitational.WallInverse
