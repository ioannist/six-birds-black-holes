import SixBirdsBH.Replica.Gravitational.WallWidthReturn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium BohrSpectralQuantiles
open BohrBeyRigidity Joint Matrix SoftClock SixBirdsBH.Replica.Scrambling
open scoped Matrix Matrix.Norms.L2Operator
local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩

theorem moving_quotient_limit {D : ℕ → ℕ} {A Q T : ℕ → ℝ} {A₀ Q₀ : ℝ}
    (hd : Tendsto D atTop atTop) (hA₀ : 0 < A₀)
    (hA : Tendsto (fun i => (D i : ℝ) * (A i - A₀)) atTop (𝓝 0))
    (hQ : Tendsto (fun i => (D i : ℝ) * (Q i - Q₀) - T i) atTop (𝓝 0))
    (hT : ∃ B : ℝ, ∀ᶠ i in atTop, |T i / (D i : ℝ)| ≤ B) :
    (∀ᶠ i in atTop, 0 < A i) ∧
    Tendsto (fun i => (D i : ℝ) * (Q i / A i - Q₀ / A₀) - T i / A₀) atTop (𝓝 0) := by
  have hDreal : Tendsto (fun i => (D i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  have hDinv : Tendsto (fun i => (D i : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hDreal
  have hAdiff : Tendsto (fun i => A i - A₀) atTop (𝓝 0) := by
    have hmul : Tendsto (fun i => (D i : ℝ)⁻¹ * ((D i : ℝ) * (A i - A₀))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hDinv.mul hA
    refine hmul.congr' ?_
    filter_upwards [hd.eventually (eventually_ge_atTop 1)] with i hD1
    have hDne : (D i : ℝ) ≠ 0 := by exact_mod_cast (show D i ≠ 0 by omega)
    field_simp [hDne]
  have hAlim : Tendsto A atTop (𝓝 A₀) := by
    simpa only [sub_add_cancel, zero_add] using hAdiff.add (tendsto_const_nhds (x := A₀))
  have hApos : ∀ᶠ i in atTop, 0 < A i :=
    hAlim.eventually (Ioi_mem_nhds hA₀)
  have hAlow : ∀ᶠ i in atTop, A₀ / 2 < A i :=
    hAlim.eventually (Ioi_mem_nhds (half_lt_self hA₀))
  obtain ⟨B, hB⟩ := hT
  have hQbound : ∀ᶠ i in atTop, |Q i| ≤ 1 + B + |Q₀| := by
    have hb1 : ∀ᶠ i in atTop, |(D i : ℝ) * (Q i - Q₀) - T i| < 1 :=
      hQ.eventually (Metric.ball_mem_nhds 0 zero_lt_one) |>.mono fun i hi => by
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hi
    filter_upwards [hb1, hB, hd.eventually (eventually_ge_atTop 1)] with i h1 hBi hD1
    have hDge : (1 : ℝ) ≤ (D i : ℝ) := by exact_mod_cast hD1
    have hDpos : (0 : ℝ) < (D i : ℝ) := zero_lt_one.trans_le hDge
    have hrem : |Q i - Q₀ - T i / (D i : ℝ)| ≤ 1 := by
      have heq : Q i - Q₀ - T i / (D i : ℝ) = ((D i : ℝ) * (Q i - Q₀) - T i) / (D i : ℝ) := by
        field_simp [hDpos.ne']
      rw [heq, abs_div, abs_of_pos hDpos]
      exact (div_le_one hDpos).mpr (h1.le.trans hDge)
    have hdecomp : Q i = (Q i - Q₀ - T i / (D i : ℝ)) + T i / (D i : ℝ) + Q₀ := by ring
    rw [hdecomp]
    exact (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hrem hBi)) le_rfl)
  refine ⟨hApos, ?_⟩
  have hterm1 : Tendsto (fun i => ((D i : ℝ) * (Q i - Q₀) - T i) / A₀) atTop (𝓝 0) := by
    simpa only [zero_div] using hQ.div_const A₀
  have hterm2 : Tendsto (fun i => Q i * ((D i : ℝ) * (A i - A₀)) / (A i * A₀)) atTop (𝓝 0) := by
    let C := max 0 (1 + B + |Q₀|)
    have hCnn : 0 ≤ C := le_max_left _ _
    have hcoef : 0 < (A₀ / 2) * A₀ := mul_pos (half_pos hA₀) hA₀
    have hbound_lim : Tendsto (fun i => (C / ((A₀ / 2) * A₀)) * |(D i : ℝ) * (A i - A₀)|)
        atTop (𝓝 0) := by
      simpa only [abs_zero, mul_zero] using hA.abs.const_mul (C / ((A₀ / 2) * A₀))
    refine squeeze_zero_norm' ?_ hbound_lim
    filter_upwards [hQbound, hAlow] with i hQi hAi
    rw [Real.norm_eq_abs, abs_div, abs_mul]
    have hAipos : 0 < A i := (half_pos hA₀).trans hAi
    have hden_pos : 0 < A i * A₀ := mul_pos hAipos hA₀
    have hden_ge : (A₀ / 2) * A₀ ≤ A i * A₀ := mul_le_mul_of_nonneg_right hAi.le hA₀.le
    rw [abs_of_pos hden_pos]
    calc |Q i| * |(D i : ℝ) * (A i - A₀)| / (A i * A₀)
        ≤ C * |(D i : ℝ) * (A i - A₀)| / (A i * A₀) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hQi.trans (le_max_right _ _)) (abs_nonneg _))
            hden_pos.le
      _ ≤ C * |(D i : ℝ) * (A i - A₀)| / ((A₀ / 2) * A₀) :=
          div_le_div_of_nonneg_left (mul_nonneg hCnn (abs_nonneg _)) hcoef hden_ge
      _ = (C / ((A₀ / 2) * A₀)) * |(D i : ℝ) * (A i - A₀)| := by ring
  have hsub := hterm1.sub hterm2
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [hApos] with i hAi
  have hAine : A i ≠ 0 := hAi.ne'
  have hA₀ne : A₀ ≠ 0 := hA₀.ne'
  field_simp [hAine, hA₀ne]
  ring

theorem constant_quotient_limit {D : ℕ → ℕ} {A Q T : ℕ → ℝ} {A₀ Q₀ Cχ : ℝ}
    (hd : Tendsto D atTop atTop) (hA₀ : 0 < A₀)
    (hA : Tendsto (fun i => (D i : ℝ) * (A i - A₀)) atTop (𝓝 0))
    (hQ : Tendsto (fun i => (D i : ℝ) * (Q i - Q₀) - T i) atTop (𝓝 0))
    (hT : Tendsto T atTop (𝓝 Cχ)) :
    (∀ᶠ i in atTop, 0 < A i) ∧
    Tendsto (fun i => (D i : ℝ) * (Q i / A i - Q₀ / A₀)) atTop (𝓝 (Cχ / A₀)) := by
  have hDinv : Tendsto (fun i => (D i : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hd)
  have hTdiv : Tendsto (fun i => T i / (D i : ℝ)) atTop (𝓝 0) := by
    have hm := hT.mul hDinv
    simpa only [mul_zero, div_eq_mul_inv] using hm
  have hTbd : ∃ B : ℝ, ∀ᶠ i in atTop, |T i / (D i : ℝ)| ≤ B := by
    refine ⟨1, ?_⟩
    filter_upwards [hTdiv.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with i hi
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hi.le
  obtain ⟨hpos, hmov⟩ := moving_quotient_limit hd hA₀ hA hQ hTbd
  refine ⟨hpos, ?_⟩
  have hadd := hmov.add (hT.div_const A₀)
  simpa only [sub_add_cancel, zero_add] using hadd

theorem width_posterior {lam b₀ c M : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (hc : 0 < c)
    (bey : BeyTheorem24)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
    (hA₀ : 0 < leadingOne hl p)
    (P : ℕ → ℝ → ℝ → ℝ) (hPm : ∀ n, Measurable (Function.uncurry (P n)))
    (hP : PairGrowth (chamber lam) P)
    {vD : ℕ → ℝ → ℝ} (hv : driftSmall lam vD)
    {D J₀ j : ℕ → ℕ} (hd : Tendsto D atTop atTop)
    {F : ℕ → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    [∀ i, MeasurableSpace (F i)] [∀ i, MeasurableSingletonClass (F i)]
    (hst : Stages c D J₀ j F)
    {W : ℕ → Type*} [∀ i, MeasurableSpace (W i)]
    (μ : ∀ i, Measure (W i)) [∀ i, IsProbabilityMeasure (μ i)]
    (raw : ∀ i, W i → Fin (D i) → ℝ)
    (hraw : ∀ i, MeasurePreserving (raw i) (μ i) (law lam (D i)))
    (slot : ∀ i, W i → Fin (D i) → F i) (hs : ∀ i, Measurable (slot i))
    (q0 : ∀ i, W i → Matrix (Fin (D i)) (Fin (D i)) ℂ) (hq : ∀ i, Measurable (q0 i))
    (hQ : ∀ᶠ i in atTop, ∀ᵐ w ∂μ i, chartCore (slot i w) (q0 i w) (j i) M) :
    (∀ᶠ i in atTop,
      0 < avgFirst hl h₀ p P (μ i) (displaced lam b₀ vD (D i)) (raw i) (slot i) (q0 i)) ∧
    Tendsto (fun i => (D i : ℝ) *
      (avgSecond hl h₀ p P (μ i) (displaced lam b₀ vD (D i)) (raw i) (slot i) (q0 i) /
        avgFirst hl h₀ p P (μ i) (displaced lam b₀ vD (D i)) (raw i) (slot i) (q0 i) -
        leadingTwo hl p / leadingOne hl p) -
      avgTrace p (μ i) (displaced lam b₀ vD (D i)) lam (raw i) (slot i) (q0 i) /
        leadingOne hl p) atTop (𝓝 0) := by
  obtain ⟨hA, hB, hT⟩ := width_return hl h₀ hc bey p hΦ hΩ h₁ h₂ P hPm hP hv hd hst
    μ raw hraw slot hs q0 hq hQ
  exact moving_quotient_limit hd hA₀ hA hB hT

theorem width_posterior_const {lam b₀ c M Cχ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (hc : 0 < c)
    (bey : BeyTheorem24)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
    (hA₀ : 0 < leadingOne hl p)
    (P : ℕ → ℝ → ℝ → ℝ) (hPm : ∀ n, Measurable (Function.uncurry (P n)))
    (hP : PairGrowth (chamber lam) P)
    {vD : ℕ → ℝ → ℝ} (hv : driftSmall lam vD)
    {D J₀ j : ℕ → ℕ} (hd : Tendsto D atTop atTop)
    {F : ℕ → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    [∀ i, MeasurableSpace (F i)] [∀ i, MeasurableSingletonClass (F i)]
    (hst : Stages c D J₀ j F)
    {W : ℕ → Type*} [∀ i, MeasurableSpace (W i)]
    (μ : ∀ i, Measure (W i)) [∀ i, IsProbabilityMeasure (μ i)]
    (raw : ∀ i, W i → Fin (D i) → ℝ)
    (hraw : ∀ i, MeasurePreserving (raw i) (μ i) (law lam (D i)))
    (slot : ∀ i, W i → Fin (D i) → F i) (hs : ∀ i, Measurable (slot i))
    (q0 : ∀ i, W i → Matrix (Fin (D i)) (Fin (D i)) ℂ) (hq : ∀ i, Measurable (q0 i))
    (hQ : ∀ᶠ i in atTop, ∀ᵐ w ∂μ i, chartCore (slot i w) (q0 i w) (j i) M)
    (hT : Tendsto (fun i =>
      avgTrace p (μ i) (displaced lam b₀ vD (D i)) lam (raw i) (slot i) (q0 i))
      atTop (𝓝 Cχ)) :
    (∀ᶠ i in atTop,
      0 < avgFirst hl h₀ p P (μ i) (displaced lam b₀ vD (D i)) (raw i) (slot i) (q0 i)) ∧
    Tendsto (fun i => (D i : ℝ) *
      (avgSecond hl h₀ p P (μ i) (displaced lam b₀ vD (D i)) (raw i) (slot i) (q0 i) /
        avgFirst hl h₀ p P (μ i) (displaced lam b₀ vD (D i)) (raw i) (slot i) (q0 i) -
        leadingTwo hl p / leadingOne hl p)) atTop (𝓝 (Cχ / leadingOne hl p)) := by
  obtain ⟨hA, hB, _⟩ := width_return hl h₀ hc bey p hΦ hΩ h₁ h₂ P hPm hP hv hd hst
    μ raw hraw slot hs q0 hq hQ
  exact constant_quotient_limit hd hA₀ hA hB hT

#print axioms moving_quotient_limit
#print axioms constant_quotient_limit
#print axioms width_posterior
#print axioms width_posterior_const
end SixBirdsBH.Replica.Gravitational.WallInverse
