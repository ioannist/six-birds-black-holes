import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The common pre-retirement energy estimate. The two exterior radial
metric charts give the same cone inequality, and the compact, advanced,
and retarded clock charges have one cumulative bound each. -/

open Filter MeasureTheory Set

namespace SixBirdsBH.Singularity

/-- In both exterior charts, write `p=B^2*C*clockDot` and let `E`
be the energy of the chart's time translation. Causality gives
`p*(p-2*E) ≤ 0` after multiplying by positive coefficients, since
the angular term is nonnegative. The exact Euler identity uses the
same `E` on both sides of the matching seam. -/
theorem exterior_geodesic_log_energy_rate {p E clockDot logBRate logCRate : ℝ}
    (hE : 0 < E) (hp : 0 ≤ p) (hclock : 0 ≤ clockDot) (hcone : p*(p-2*E) ≤ 0) :
    p ≤ 2*E ∧ |p-E| ≤ E ∧
      |(E*logBRate+(p/2)*logCRate)*clockDot/E| ≤ (|logBRate|+|logCRate|)*clockDot := by
  have hP : p ≤ 2*E := by
    rcases hp.eq_or_lt with h | h
    · linarith
    · have hNonpos := nonpos_of_mul_nonpos_right hcone h
      linarith
  have hRadial : |p-E| ≤ E := by
    apply abs_le.mpr
    constructor <;> linarith
  refine ⟨hP, hRadial, ?_⟩
  have hNormalized : 0 ≤ p/(2*E) ∧ p/(2*E) ≤ 1 :=
    ⟨div_nonneg hp (by positivity), (div_le_one (by positivity)).2 hP⟩
  rw [show (E*logBRate+(p/2)*logCRate)*clockDot/E =
      (logBRate+(p/(2*E))*logCRate)*clockDot by field_simp]
  rw [abs_mul, abs_of_nonneg hclock]
  apply mul_le_mul_of_nonneg_right _ hclock
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_nonneg hNormalized.1]
  exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hNormalized.2)

/-- The accumulated charge from one physical clock. The three
applications use ordinary time, advanced time and retarded time. -/
noncomputable def clockAccumulation (clock rate : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x in 0..clock s, rate x

private theorem clockAccumulation_bound {clock rate : ℝ → ℝ} {a b : ℝ}
    (hclock : clock a ≤ clock b) (hRate : Integrable rate) (hNonneg : ∀ x, 0 ≤ rate x) :
    clockAccumulation clock rate b - clockAccumulation clock rate a ≤ ∫ x, rate x := by
  rw [clockAccumulation, clockAccumulation,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hRate.intervalIntegrable (a := 0) (b := clock a))
      (hRate.intervalIntegrable (a := clock a) (b := clock b)), add_sub_cancel_left,
    intervalIntegral.integral_of_le hclock]
  exact integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hNonneg) hRate

/-- One bound for the pre-retirement energy, even if the active clock
changes arbitrarily often along the path. The energy is a single
absolutely continuous quantity. A stationary point can use any clock
with a nonnegative charge. There is no comparison factor per visit. -/
theorem pre_retirement_all_visits_energy_bound {a b : ℝ} (hab : a ≤ b) {energy : ℝ → ℝ}
    (ha : 0 < energy a) (hb : 0 < energy b)
    {clock rate : Fin 3 → ℝ → ℝ}
    (hClockOrder : ∀ i, clock i a ≤ clock i b)
    (hRates : ∀ i, Integrable (rate i)) (hNonneg : ∀ i x, 0 ≤ rate i x)
    (hEnergy : AbsolutelyContinuousOnInterval (fun s => Real.log (energy s)) a b)
    (hAccumulated : ∀ i, AbsolutelyContinuousOnInterval (clockAccumulation (clock i) (rate i)) a b)
    (hForward : ∀ᵐ s ∂ volume.restrict (Icc a b),
      ∀ i, 0 ≤ deriv (clockAccumulation (clock i) (rate i)) s)
    (hLocal : ∀ᵐ s ∂ volume.restrict (Icc a b), ∃ i,
      |deriv (fun s => Real.log (energy s)) s| ≤ deriv (clockAccumulation (clock i) (rate i)) s) :
    energy b ≤ energy a * Real.exp ((∫ x, rate 0 x) + (∫ x, rate 1 x) + ∫ x, rate 2 x) := by
  let P := fun i => clockAccumulation (clock i) (rate i)
  let D := fun i => deriv (P i)
  have hInt (i : Fin 3) : IntervalIntegrable (D i) volume a b :=
    (hAccumulated i).intervalIntegrable_deriv
  have hLocalSum : ∀ᵐ s ∂ volume.restrict (Icc a b),
      deriv (fun s => Real.log (energy s)) s ≤ D 0 s + D 1 s + D 2 s := by
    filter_upwards [hForward, hLocal] with s hF hL
    obtain ⟨i, hi⟩ := hL
    change |deriv (fun s => Real.log (energy s)) s| ≤ D i s at hi
    have hF' (j : Fin 3) : 0 ≤ D j s := hF j
    have he := (le_abs_self (deriv (fun s => Real.log (energy s)) s)).trans hi
    fin_cases i
    · exact he.trans (show D 0 s ≤ _ by linarith only [hF' 1, hF' 2])
    · exact he.trans (show D 1 s ≤ _ by linarith only [hF' 0, hF' 2])
    · exact he.trans (show D 2 s ≤ _ by linarith only [hF' 0, hF' 1])
  have hTotal := intervalIntegral.integral_mono_ae_restrict hab hEnergy.intervalIntegrable_deriv
    (((hInt 0).add (hInt 1)).add (hInt 2)) hLocalSum
  rw [hEnergy.integral_deriv_eq_sub, intervalIntegral.integral_add ((hInt 0).add (hInt 1)) (hInt 2),
    intervalIntegral.integral_add (hInt 0) (hInt 1)] at hTotal
  have hP (i : Fin 3) : (∫ s in a..b, D i s) ≤ ∫ x, rate i x := by
    change (∫ s in a..b, deriv (clockAccumulation (clock i) (rate i)) s) ≤ _
    rw [(hAccumulated i).integral_deriv_eq_sub]
    exact clockAccumulation_bound (hClockOrder i) (hRates i) (hNonneg i)
  have hLog : Real.log (energy b) ≤ Real.log (energy a) +
      ((∫ x, rate 0 x) + (∫ x, rate 1 x) + ∫ x, rate 2 x) := by
    linarith only [hTotal, hP 0, hP 1, hP 2]
  have hExp := Real.exp_le_exp.mpr hLog
  rwa [Real.exp_add, Real.exp_log ha, Real.exp_log hb] at hExp

#print axioms exterior_geodesic_log_energy_rate
#print axioms pre_retirement_all_visits_energy_bound

end SixBirdsBH.Singularity
