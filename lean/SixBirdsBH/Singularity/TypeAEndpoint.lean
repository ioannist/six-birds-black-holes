import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The scalar endpoint estimate for the centre-line Type-A forcing. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace SixBirdsBH.Singularity

/-- A bounded increase of the mean along the full interval forces a negative
terminal derivative once exponential forcing dominates the source remainder
and the initial-data term. The drift may vary over the whole interval. -/
theorem typeA_centre_line_endpoint
    (g v dv a : ℝ → ℝ) (T a₀ a₁ c R B : ℝ)
    (hT : 0 < T) (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hc : 0 ≤ c) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (ha : Continuous a) (hv : ContinuousOn v (Icc 0 T))
    (hdrift : ∀ t ∈ Icc 0 T, a₀ ≤ a t ∧ a t ≤ a₁)
    (hg : ∀ t ∈ Icc 0 T, HasDerivAt g (v t) t)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt v (dv t) t)
    (hforcing : ∀ t ∈ Icc 0 T, dv t + a t * v t ≤ -c * Real.exp (2 * (t - T)) + R)
    (hspan : g T - g 0 ≤ B) :
    let C := c / (2 + a₁)
    v T ≤ -C + R / a₀ + (B + C / 2) / ((Real.exp (a₀ * T) - 1) / a₀) := by
  dsimp only
  let C := c / (2 + a₁)
  let Q := R / a₀
  let J := (Real.exp (a₀ * T) - 1) / a₀
  change v T ≤ -C + Q + (B + C / 2) / J
  have hC : 0 ≤ C := div_nonneg hc (by linarith)
  have hQ : 0 ≤ Q := div_nonneg hR ha₀.le
  have hJ : 0 < J := by
    apply div_pos _ ha₀
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha₀ hT))
  let H (t : ℝ) := v t + C * Real.exp (2 * (t - T)) - Q
  let F (t : ℝ) := ∫ x in (0 : ℝ)..t, a x
  let μ (t : ℝ) := Real.exp (F t - F T)
  have hμ (t : ℝ) : HasDerivAt μ (μ t * a t) t := by
    have h := intervalIntegral.integral_hasDerivAt_right (a := 0)
      (ha.intervalIntegrable 0 t) ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
    exact (h.sub_const (F T)).exp
  have hμT : μ T = 1 := by simp [μ]
  have hpos (t : ℝ) : 0 < μ t := Real.exp_pos _
  have hE (b : ℝ) (t : ℝ) :
      HasDerivAt (fun x => Real.exp (b * (x - T))) (Real.exp (b * (t - T)) * b) t := by
    simpa using (((hasDerivAt_id t).sub_const T).const_mul b).exp
  have hH (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt H (dv t + C * (Real.exp (2 * (t - T)) * 2)) t :=
    ((hderiv t ht).add ((hE 2 t).const_mul C)).sub_const Q
  have hdecrease : AntitoneOn (fun t => μ t * H t) (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (ContinuousOn.mul (fun t _ => (hμ t).continuousAt.continuousWithinAt)
        (fun t ht => (hH t ht).continuousAt.continuousWithinAt))
      (fun t ht => ((hμ t).mul (hH t (interior_subset ht))).hasDerivWithinAt)
    intro t ht
    have ht' := interior_subset ht
    have ha := hdrift t ht'
    have hCeq : C * (2 + a₁) = c := div_mul_cancel₀ _ (by linarith)
    have hQeq : Q * a₀ = R := div_mul_cancel₀ _ ha₀.ne'
    have h1 := mul_nonneg (Real.exp_pos (2 * (t - T))).le (mul_nonneg hC (sub_nonneg.mpr ha.2))
    have h2 := mul_nonneg hQ (sub_nonneg.mpr ha.1)
    have h3 := hforcing t ht'
    rw [show μ t * a t * H t + μ t * (dv t + C * (Real.exp (2 * (t - T)) * 2)) =
      μ t * (dv t + a t * v t + C * (2 + a t) * Real.exp (2 * (t - T)) - Q * a t) by
      simp [H]; ring]
    apply mul_nonpos_of_nonneg_of_nonpos (hpos t).le
    have h4 := congrArg (· * Real.exp (2 * (t - T))) hCeq
    nlinarith only [h1, h2, h3, h4, hQeq]
  by_cases hk : H T ≤ 0
  · have hb : 0 ≤ (B + C / 2) / J := div_nonneg (by positivity) hJ.le
    simp only [H, sub_self, mul_zero, Real.exp_zero, mul_one] at hk
    linarith
  · have hk' : 0 < H T := lt_of_not_ge hk
    have hpoint (t : ℝ) (ht : t ∈ Icc 0 T) :
        H T * Real.exp (a₀ * (T - t)) - C * Real.exp (2 * (t - T)) ≤ v t := by
      have hmono := hdecrease ht ⟨hT.le, le_rfl⟩ ht.2
      change μ T * H T ≤ μ t * H t at hmono
      rw [hμT, one_mul] at hmono
      have hi := intervalIntegral.integral_mono_on (μ := volume) ht.2
        (continuous_const.intervalIntegrable t T) (ha.intervalIntegrable t T)
        (fun x hx => (hdrift x ⟨ht.1.trans hx.1, hx.2⟩).1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hi
      have hF : F T - F t = ∫ x in t..T, a x := by
        have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (ha.intervalIntegrable 0 t) (ha.intervalIntegrable t T)
        dsimp only [F]
        linarith
      have hweight : Real.exp (a₀ * (T - t)) ≤ (μ t)⁻¹ := by
        change _ ≤ (Real.exp (F t - F T))⁻¹
        rw [← Real.exp_neg, neg_sub]
        apply Real.exp_le_exp.mpr
        rw [hF]
        linarith
      have he' : H T * Real.exp (a₀ * (T - t)) ≤ H t := by
        have hdv : H T / μ t ≤ H t :=
          (div_le_iff₀ (hpos t)).mpr (by simpa [mul_comm] using hmono)
        rw [div_eq_mul_inv] at hdv
        exact (mul_le_mul_of_nonneg_left hweight hk'.le).trans hdv
      dsimp only [H] at he'
      linarith
    have hleft : Continuous (fun t => H T * Real.exp (a₀ * (T - t))) := by fun_prop
    have hright : Continuous (fun t => C * Real.exp (2 * (t - T))) := by fun_prop
    have hmid := intervalIntegral.integral_mono_on (μ := volume) hT.le
      ((hleft.sub hright).intervalIntegrable 0 T)
      (hv.intervalIntegrable_of_Icc hT.le) hpoint
    rw [intervalIntegral.integral_sub (hleft.intervalIntegrable 0 T)
      (hright.intervalIntegrable 0 T)] at hmid
    have hgint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by rwa [uIcc_of_le hT.le]) (hv.intervalIntegrable_of_Icc hT.le)
    rw [hgint] at hmid
    have hli : (∫ t in (0 : ℝ)..T, H T * Real.exp (a₀ * (T - t))) = H T * J := by
      have hF' (t : ℝ) :
          HasDerivAt (fun x => -H T * Real.exp (a₀ * (T - x)) / a₀)
            (H T * Real.exp (a₀ * (T - t))) t := by
        have he := (((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul a₀).exp
        change HasDerivAt (fun x => Real.exp (a₀ * (T - x)))
          (Real.exp (a₀ * (T - t)) * (a₀ * (0 - 1))) t at he
        convert (he.const_mul (-H T)).div_const a₀ using 1
        field_simp
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF' t)
        (hleft.intervalIntegrable 0 T)]
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero, J]
      ring
    have hri : (∫ t in (0 : ℝ)..T, C * Real.exp (2 * (t - T))) ≤ C / 2 := by
      have hF' (t : ℝ) : HasDerivAt (fun x => C * Real.exp (2 * (x - T)) / 2)
          (C * Real.exp (2 * (t - T))) t := by
        convert ((hE 2 t).const_mul C).div_const 2 using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF' t)
        (hright.intervalIntegrable 0 T)]
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      exact sub_le_self _ (by positivity)
    rw [hli] at hmid
    have hf : H T ≤ (B + C / 2) / J := (le_div_iff₀ hJ).mpr (by linarith)
    simp only [H, sub_self, mul_zero, Real.exp_zero, mul_one] at hf
    linarith

/-- Convert the centre-line decrease to the affine slope and weighted current
on the same null ray, using the radius, affine scale and response bounds at
the attained endpoint. -/
theorem typeA_same_ray_endpoint (ell r R c K f : ℝ)
    (hell : 0 < ell) (hr : 0 < r) (hR : 0 < R) (hc : 0 < c) (hK : 0 < K)
    (hradius : r ≤ R * ell ^ (3 / 2 : ℝ))
    (w u response affine dr : Fin 2 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1) (hline : ∑ i, w i * u i ≤ -c)
    (haffine : ∀ i, K * ell ^ (-(15 / 2) : ℝ) ≤ affine i)
    (hresponse : ∀ i, response i ≤ c / 2)
    (hradiusTerm : ∀ i, 2 * dr i * f ≤ (c * K / 4) * ell ^ (-(15 / 2) : ℝ) * r) :
    ∃ i : Fin 2,
      let slope := affine i * (u i + response i)
      let current := (r ^ 2 * slope + 2 * r * dr i * f) / r ^ 4
      slope ≤ -(c * K / 2) * ell ^ (-(15 / 2) : ℝ) ∧
        current ≤ -(c * K / (4 * R ^ 2)) * ell ^ (-(21 / 2) : ℝ) := by
  have hidx : ∃ i, 0 < w i := by
    by_contra! h
    have hs := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    rw [hwsum] at hs
    norm_num at hs
  have hi : ∃ i, u i ≤ -c := by
    by_contra! h
    obtain ⟨i, hi⟩ := hidx
    have hlt : (∑ j, w j * (-c)) < ∑ j, w j * u j := Finset.sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_left (h j).le (hw j))
      ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left (h i) hi⟩
    rw [← Finset.sum_mul, hwsum, one_mul] at hlt
    linarith
  obtain ⟨i, hi⟩ := hi
  let g := ell ^ (-(15 / 2) : ℝ)
  let p := ell ^ (3 / 2 : ℝ)
  have hg : 0 < g := Real.rpow_pos_of_pos hell _
  have hp : 0 < p := Real.rpow_pos_of_pos hell _
  have hA : 0 < affine i := (mul_pos hK hg).trans_le (haffine i)
  have hjet : affine i * (u i + response i) ≤ -(c * K / 2) * g := by
    calc
      _ ≤ affine i * (-(c / 2)) := mul_le_mul_of_nonneg_left
        (by linarith [hi, hresponse i]) hA.le
      _ ≤ (K * g) * (-(c / 2)) := mul_le_mul_of_nonpos_right (haffine i) (by linarith)
      _ = _ := by ring
  refine ⟨i, hjet, ?_⟩
  dsimp only
  have hscaled : (r ^ 2 * (affine i * (u i + response i)) + 2 * r * dr i * f) / r ^ 4 ≤
      -(c * K / 4) * g / r ^ 2 := by
    apply (div_le_iff₀ (pow_pos hr 4)).mpr
    have hleft := mul_le_mul_of_nonneg_left hjet (sq_nonneg r)
    have hright := mul_le_mul_of_nonneg_left (hradiusTerm i) hr.le
    rw [show -(c * K / 4) * g / r ^ 2 * r ^ 4 = -(c * K / 4) * g * r ^ 2 by
      field_simp [hr.ne']]
    nlinarith only [hleft, hright]
  refine hscaled.trans ?_
  have hsq : r ^ 2 ≤ (R * p) ^ 2 := pow_le_pow_left₀ hr.le hradius 2
  have hone : ((R * p) ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ :=
    (inv_le_inv₀ (sq_pos_of_pos (mul_pos hR hp)) (sq_pos_of_pos hr)).mpr hsq
  have hnegative : -(c * K / 4) * g ≤ 0 := by
    have hcp : 0 ≤ (c * K / 4) * g := by positivity
    linarith
  have hmono := mul_le_mul_of_nonpos_left hone hnegative
  rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hmono
  refine hmono.trans_eq ?_
  have hpower : g / p ^ 2 = ell ^ (-(21 / 2) : ℝ) := by
    dsimp [g, p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hell.le, ← Real.rpow_sub hell]
    norm_num
  rw [← hpower, mul_pow]
  field_simp [hR.ne', hp.ne']

/-- The derivative defining the current shares the same radius and mean
derivatives as the two-ray estimate. -/
theorem typeA_weighted_current (r f : ℝ → ℝ) (x dr df : ℝ)
    (hr : HasDerivAt r dr x) (hf : HasDerivAt f df x) :
    HasDerivAt (fun y => r y ^ 2 * f y) (r x ^ 2 * df + 2 * r x * dr * f x) x := by
  have h := (hr.mul hr).mul hf
  simp only [pow_two]
  convert h using 1
  simp only [Pi.mul_apply]
  ring

/-- In the centre-line coordinates, the weighted second-null Hessian and
the mixed Hessian cancel both transverse second derivatives. -/
theorem typeA_coframe_hessian_balance
    (s₁ s₂ ds₁ ds₂ fτ fσ fττ fτσ fσσ : ℝ) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) :
    let fx := s₁ * (fτ + fσ)
    let fy := s₂ * (fτ - fσ)
    let fxx := s₁ ^ 2 * (fττ + 2 * fτσ + fσσ) + ds₁ * (fτ + fσ)
    let fyy := s₂ ^ 2 * (fττ - 2 * fτσ + fσσ) + ds₂ * (fτ - fσ)
    let fxy := s₁ * s₂ * (fττ - fσσ)
    fxy + ((s₂ / s₁) * (fxx + 2 * s₁ * fx) +
      (s₁ / s₂) * (fyy + 2 * s₂ * fy)) / 2 =
      2 * s₁ * s₂ * (fττ + (1 + (ds₁ / s₁ ^ 2 + ds₂ / s₂ ^ 2) / 4) * fτ +
        ((ds₁ / s₁ ^ 2 - ds₂ / s₂ ^ 2) / 4) * fσ) := by
  dsimp only
  field_simp
  ring

/-- Absorb the transverse first derivative using the two one-sided null
derivative bounds, while retaining the Type-A forcing in the comparison. -/
theorem typeA_coframe_forcing
    (L N P w K A E fτ fσ fττ driftτ driftσ C : ℝ)
    (hL : 0 ≤ L) (hN : 0 ≤ N) (hw : 0 < w) (hK : 0 < K)
    (hcoframe : 0 ≤ P + Real.sqrt (L * N))
    (hbalance : P + (w * L + N / w) / 2 =
      -K * (fττ + driftτ * fτ + driftσ * fσ) - A + E)
    (hupper₁ : fτ + fσ ≤ C) (hupper₂ : fτ - fσ ≤ C) :
    fττ + (driftτ + |driftσ|) * fτ ≤ (E - A) / K + |driftσ| * C := by
  have hWL : 0 ≤ w * L := mul_nonneg hw.le hL
  have hWN : 0 ≤ N / w := div_nonneg hN hw.le
  have he : (w * L) * (N / w) = L * N := by field_simp
  have hAM : Real.sqrt (L * N) ≤ (w * L + N / w) / 2 := by
    rw [← he, Real.sqrt_le_left (by positivity)]
    nlinarith only [sq_nonneg (w * L - N / w)]
  have h1 : fττ + driftτ * fτ + driftσ * fσ ≤ (E - A) / K :=
    (le_div_iff₀ hK).mpr (by nlinarith only [hcoframe, hAM, hbalance])
  have hs : |fσ| ≤ C - fτ := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : -(driftσ * fσ) ≤ |driftσ| * (C - fτ) := by
    calc
      _ ≤ |driftσ * fσ| := neg_le_abs _
      _ = |driftσ| * |fσ| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  linarith only [h1, h2, mul_sub |driftσ| C fτ]

/-- On a legal preceding unit null segment, bounded mean and decreasing
lapse turn the weighted second-derivative upper bound into a slope bound. -/
theorem typeA_null_segment_slope (f v h dv : ℝ → ℝ) (x B A : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hlapse : AntitoneOn h (Icc (x - 1) x))
    (hpos : ∀ t ∈ Icc (x - 1) x, 0 < h t)
    (hbounded : ∀ t ∈ Icc (x - 1) x, |f t| ≤ B)
    (hf : ∀ t ∈ Icc (x - 1) x, HasDerivAt f (v t) t)
    (hweighted : ∀ t ∈ Icc (x - 1) x, HasDerivAt (fun y => v y / h y) (dv t) t)
    (hupper : ∀ t ∈ Icc (x - 1) x, h t * dv t ≤ A) :
    v x ≤ 2 * B + A := by
  have hl : x - 1 < x := by linarith
  have hx : x ∈ Icc (x - 1) x := ⟨hl.le, le_rfl⟩
  obtain ⟨s, hs, hseed⟩ := exists_hasDerivAt_eq_slope f v hl
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t (Ioo_subset_Icc_self ht))
  have hs' := Ioo_subset_Icc_self hs
  have hleft : x - 1 ∈ Icc (x - 1) x := ⟨le_rfl, hl.le⟩
  have hseed' : v s ≤ 2 * B := by
    rw [hseed, show x - (x - 1) = 1 by ring, div_one]
    linarith only [(abs_le.mp (hbounded x hx)).2, (abs_le.mp (hbounded (x - 1) hleft)).1]
  let u (t : ℝ) := v t / h t - (A / h x) * t
  have hdu (t : ℝ) (ht : t ∈ Icc (x - 1) x) :
      HasDerivAt u (dv t - A / h x) t := by
    simpa [u] using (hweighted t ht).sub ((hasDerivAt_id t).const_mul (A / h x))
  have hu : AntitoneOn u (Icc (x - 1) x) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (hdu t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdu t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have ht' := interior_subset ht
    have hv : dv t ≤ A / h t :=
      (le_div_iff₀ (hpos t ht')).mpr (by simpa [mul_comm] using hupper t ht')
    exact sub_nonpos.mpr (hv.trans (div_le_div_of_nonneg_left hA (hpos x hx)
      (hlapse ht' hx ht'.2)))
  have hcompare := hu hs' hx hs.2.le
  change v x / h x - (A / h x) * x ≤ v s / h s - (A / h x) * s at hcompare
  have hmul := mul_le_mul_of_nonneg_right hcompare (hpos x hx).le
  have hrw (z : ℝ) : (A / h x * z) * h x = A * z := by
    field_simp [(hpos x hx).ne']
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ (hpos x hx).ne', hrw, hrw] at hmul
  have hseedscaled : v s / h s * h x ≤ 2 * B := by
    rw [div_mul_eq_mul_div, mul_comm (v s), ← div_mul_eq_mul_div]
    apply (mul_le_mul_of_nonneg_left hseed' (div_nonneg (hpos x hx).le (hpos s hs').le)).trans
    exact mul_le_of_le_one_left (by positivity)
      ((div_le_one (hpos s hs')).mpr (hlapse hs' hx hs.2.le))
  have hlen : A * (x - s) ≤ A := by
    simpa using mul_le_mul_of_nonneg_left (show x - s ≤ 1 by linarith [hs.1]) hA
  linarith only [hmul, hseedscaled, hlen, mul_sub A x s]

#print axioms typeA_centre_line_endpoint
#print axioms typeA_same_ray_endpoint
#print axioms typeA_weighted_current
#print axioms typeA_coframe_hessian_balance
#print axioms typeA_coframe_forcing
#print axioms typeA_null_segment_slope

end SixBirdsBH.Singularity
