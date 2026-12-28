import SixBirdsBH.Replica.Gravitational.WallOrbitTubes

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


def collarPrice (B : ℝ) :=
  pointPrice B * (2*π+sinh (B/8)) / diskArea (B/8)

include hB in
theorem collarPrice_pos : 0 < collarPrice B := by
  have ha := pointPrice_pos hB
  have hb : 0 < sinh (B/8) := sinh_pos_iff.mpr (by positivity)
  exact div_pos (by positivity) (diskArea_pos (by positivity))

include hB hL in
theorem surface_price :
    q.surface.real q.collar ≤ (2*π+sinh (B/8))*(1+L) := by
  have hb : 0 < sinh (B/8) := sinh_pos_iff.mpr (by positivity)
  rw [measureReal_def,q.collar_area,ENNReal.toReal_ofReal (by positivity)]
  nlinarith [mul_nonneg pi_pos.le hL]

include hB hL he hs q in
theorem primitive_bound (ht : 0 ≤ T) :
    (s.card:ℝ) ≤ collarPrice B * (1+L) * exp T := by
  have hi : Integrable (q.collar.indicator (fun _ => pointPrice B*exp T)) q.surface :=
    (integrable_indicator_iff q.region).mpr (integrableOn_const q.collar_finite)
  have hc := integral_mono (q.overlap_int s) hi (q.overlap_bound hB he hs ht)
  rw [q.overlap_mass hB he,integral_indicator q.region,setIntegral_const,smul_eq_mul] at hc
  rw [collarPrice,div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_div_iff₀ (diskArea_pos (by positivity))]
  refine hc.trans ((mul_le_mul_of_nonneg_right (q.surface_price hB hL)
    (mul_nonneg (pointPrice_pos hB).le (exp_pos _).le)).trans_eq ?_)
  ring

end Funnel

#print axioms Funnel.collarPrice
#print axioms Funnel.collarPrice_pos
#print axioms Funnel.surface_price
#print axioms Funnel.primitive_bound
end SixBirdsBH.Replica.Gravitational.WallInverse
