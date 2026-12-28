import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues

/-! The selected continuum emission kernel in the original spectral coordinate.
The Bose factors below follow from the source Gamma kernel, with the
finite-energy recoil and the original frequency-dependent bath retained. -/
noncomputable section
open Filter MeasureTheory Set Topology
open scoped ComplexConjugate

namespace SixBirdsBH.Replica.Gravitational

private theorem gamma_one_vertical_normSq {z : ℝ} (hz : 0 < z) :
    Complex.normSq (Complex.Gamma (1 + (z : ℂ) * Complex.I)) =
      Real.pi * z / Real.sinh (Real.pi * z) := by
  let w := (z : ℂ) * Complex.I
  have hw : w ≠ 0 := mul_ne_zero (by exact_mod_cast hz.ne') Complex.I_ne_zero
  have hconj : conj (1 + w) = 1 - w := by
    simp [w, Complex.conj_I, sub_eq_add_neg]
  have hsin : Complex.sin ((Real.pi : ℂ) * w) =
      (Real.sinh (Real.pi * z) : ℂ) * Complex.I := by
    rw [show (Real.pi : ℂ) * w = ((Real.pi * z : ℝ) : ℂ) * Complex.I by
      push_cast; dsimp [w]; ring]
    rw [Complex.sin_mul_I, Complex.ofReal_sinh]
  have hsh : (Real.sinh (Real.pi * z) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hz)).ne'
  apply Complex.ofReal_injective
  change (Complex.normSq (Complex.Gamma (1 + w)) : ℂ) = _
  rw [← Complex.mul_conj, ← Complex.Gamma_conj, hconj,
    add_comm 1 w, Complex.Gamma_add_one w hw, mul_assoc,
    Complex.Gamma_mul_Gamma_one_sub w, hsin]
  push_cast
  dsimp only [w]
  field_simp [hsh, Complex.I_ne_zero]

theorem gamma_two_vertical_normSq {z : ℝ} (hz : 0 < z) :
    Complex.normSq (Complex.Gamma (2 + (z : ℂ) * Complex.I)) =
      (1 + z ^ 2) * (Real.pi * z / Real.sinh (Real.pi * z)) := by
  let w := 1 + (z : ℂ) * Complex.I
  have hwre : w.re = 1 := by simp [w, Complex.mul_re]
  have hw : w ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hwre
    norm_num at hwre
  have he : 2 + (z : ℂ) * Complex.I = w + 1 := by dsimp [w]; ring
  rw [he, Complex.Gamma_add_one w hw, Complex.normSq_mul, gamma_one_vertical_normSq hz]
  congr 1
  simp [w, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

def spectralEnergy (Φ u : ℝ) : ℝ := u ^ 2 / (4 * Φ)

def emissionBath (Ω ω : ℝ) : ℝ := max ω 0 / (Ω + max ω 0)

def emissionBose (z : ℝ) : ℝ := 1 / (Real.exp z - 1)

def sourceGammaWeight (u v : ℝ) : ℝ :=
  v * Real.sinh (2 * Real.pi * v) / Real.pi ^ 2 *
    Complex.normSq (Complex.Gamma (2 + ((u + v : ℝ) : ℂ) * Complex.I) *
      Complex.Gamma (2 + ((u - v : ℝ) : ℂ) * Complex.I)) / 6

def sourceDropRate (g Φ Ω u x : ℝ) : ℝ :=
  if 0 < x ∧ x < u then
    g ^ 2 * sourceGammaWeight u (u - x) *
      emissionBath Ω (spectralEnergy Φ u - spectralEnergy Φ (u - x))
  else 0

def recoilFrequency (Φ u x : ℝ) : ℝ := x * (2 * u - x) / (4 * Φ)

private theorem coth_bose {x : ℝ} (hx : 0 < x) :
    Real.cosh x / Real.sinh x = 1 + 2 * emissionBose (2 * x) := by
  have hsh : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx).ne'
  have he : Real.exp (2 * x) - 1 ≠ 0 := by
    exact (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
  unfold emissionBose
  field_simp [hsh, he]
  rw [show 2 * x = x + x by ring, Real.exp_add, Real.sinh_eq, Real.cosh_eq]
  have hprod : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination Real.exp x * hprod

private theorem source_gamma_bose {u v : ℝ} (hv : 0 < v) (hvu : v < u) :
    sourceGammaWeight u v =
      v * (u + v) * (u - v) * (1 + (u + v) ^ 2) * (1 + (u - v) ^ 2) / 3 *
        (emissionBose (2 * Real.pi * (u - v)) - emissionBose (2 * Real.pi * (u + v))) := by
  have hm : 0 < u - v := sub_pos.mpr hvu
  have hp : 0 < u + v := add_pos (hv.trans hvu) hv
  let a := Real.pi * (u - v)
  let b := Real.pi * (u + v)
  have ha : 0 < a := mul_pos Real.pi_pos hm
  have hb : 0 < b := mul_pos Real.pi_pos hp
  have hs : Real.sinh (2 * Real.pi * v) = Real.sinh b * Real.cosh a -
      Real.cosh b * Real.sinh a := by
    rw [← Real.sinh_sub, show b - a = 2 * Real.pi * v by dsimp [a, b]; ring]
  have hd : Real.sinh (2 * Real.pi * v) / (Real.sinh a * Real.sinh b) =
      Real.cosh a / Real.sinh a - Real.cosh b / Real.sinh b := by
    rw [hs]
    field_simp [(Real.sinh_pos_iff.mpr ha).ne', (Real.sinh_pos_iff.mpr hb).ne']
  have hc : Real.cosh a / Real.sinh a - Real.cosh b / Real.sinh b =
      2 * (emissionBose (2 * Real.pi * (u - v)) - emissionBose (2 * Real.pi * (u + v))) := by
    rw [coth_bose ha, coth_bose hb]
    dsimp [a, b]
    ring_nf
  unfold sourceGammaWeight
  rw [Complex.normSq_mul, gamma_two_vertical_normSq hp, gamma_two_vertical_normSq hm]
  change v * Real.sinh (2 * Real.pi * v) / Real.pi ^ 2 *
      ((1 + (u + v) ^ 2) * (Real.pi * (u + v) / Real.sinh b) *
        ((1 + (u - v) ^ 2) * (Real.pi * (u - v) / Real.sinh a))) / 6 = _
  calc
    _ = v * (u + v) * (u - v) * (1 + (u + v) ^ 2) * (1 + (u - v) ^ 2) / 6 *
        (Real.sinh (2 * Real.pi * v) / (Real.sinh a * Real.sinh b)) := by
      field_simp [Real.pi_ne_zero, (Real.sinh_pos_iff.mpr ha).ne', (Real.sinh_pos_iff.mpr hb).ne']
    _ = _ := by rw [hd, hc]; ring

theorem emission_source_drop_density (g Φ Ω u x : ℝ) (hx : 0 < x) (hxu : x < u) :
    sourceDropRate g Φ Ω u x =
      g ^ 2 / 3 * (u - x) * x * (2 * u - x) * (1 + x ^ 2) * (1 + (2 * u - x) ^ 2) *
        (emissionBose (2 * Real.pi * x) - emissionBose (2 * Real.pi * (2 * u - x))) *
        emissionBath Ω (recoilFrequency Φ u x) := by
  rw [sourceDropRate, if_pos ⟨hx, hxu⟩,
    source_gamma_bose (sub_pos.mpr hxu) (sub_lt_self _ hx)]
  rw [show u + (u - x) = 2 * u - x by ring, sub_sub_cancel,
    show spectralEnergy Φ u - spectralEnergy Φ (u - x) = recoilFrequency Φ u x by
      unfold spectralEnergy recoilFrequency
      rw [← sub_div]
      congr 1
      ring]
  ring

theorem emission_recoil_identity (Φ u x : ℝ) (hΦ : 0 < Φ) (hu : 0 < u) :
    (4 * Real.pi * Φ / u) * recoilFrequency Φ u x + Real.pi * x ^ 2 / u =
      2 * Real.pi * x := by
  unfold recoilFrequency
  field_simp [hΦ.ne', hu.ne']
  ring

def spectralHeightAfterEmission (Φ u ω : ℝ) : ℝ :=
  Real.sqrt (u ^ 2 - 4 * Φ * ω)

def emittedFrequencyRate (g Φ Ω u ω : ℝ) : ℝ :=
  if ω ∈ Ioo 0 (spectralEnergy Φ u) then
    let v := spectralHeightAfterEmission Φ u ω
    sourceDropRate g Φ Ω u (u - v) * (2 * Φ / v)
  else 0

private theorem emitted_frequency_height {Φ u ω : ℝ} (hΦ : 0 < Φ) (hu : 0 < u)
    (hω : ω ∈ Ioo 0 (spectralEnergy Φ u)) :
    let v := spectralHeightAfterEmission Φ u ω
    0 < v ∧ v < u ∧ v ^ 2 = u ^ 2 - 4 * Φ * ω ∧ recoilFrequency Φ u (u - v) = ω := by
  dsimp only
  let v := spectralHeightAfterEmission Φ u ω
  have h4 : 0 < 4 * Φ := by positivity
  have hw : 4 * Φ * ω < u ^ 2 := by
    have h := (lt_div_iff₀ h4).mp hω.2
    linarith
  have hs : 0 < u ^ 2 - 4 * Φ * ω := sub_pos.mpr hw
  have hv : 0 < v := Real.sqrt_pos.2 hs
  have hv2 : v ^ 2 = u ^ 2 - 4 * Φ * ω := Real.sq_sqrt hs.le
  have hvu : v < u := by
    by_contra! h
    have hpow := pow_le_pow_left₀ hu.le h 2
    linarith only [hv2, hpow, mul_pos h4 hω.1]
  refine ⟨hv, hvu, hv2, ?_⟩
  unfold recoilFrequency
  apply (div_eq_iff h4.ne').mpr
  linear_combination -hv2

theorem emitted_frequency_density {g Φ Ω u ω : ℝ} (hΦ : 0 < Φ) (hu : 0 < u)
    (hω : ω ∈ Ioo 0 (spectralEnergy Φ u)) :
    let v := spectralHeightAfterEmission Φ u ω
    emittedFrequencyRate g Φ Ω u ω =
      (8 * g ^ 2 * Φ ^ 2 / 3) * ω * (1 + 4 * u ^ 2 - 8 * Φ * ω + 16 * Φ ^ 2 * ω ^ 2) *
        emissionBath Ω ω * (emissionBose (2 * Real.pi * (u - v)) -
          emissionBose (2 * Real.pi * (u + v))) := by
  dsimp only
  let v := spectralHeightAfterEmission Φ u ω
  obtain ⟨hv, hvu, hv2, hback⟩ := emitted_frequency_height hΦ hu hω
  change 0 < v at hv
  change v < u at hvu
  change v ^ 2 = u ^ 2 - 4 * Φ * ω at hv2
  change recoilFrequency Φ u (u - v) = ω at hback
  rw [emittedFrequencyRate, if_pos hω]
  change sourceDropRate g Φ Ω u (u - v) * (2 * Φ / v) = _
  rw [emission_source_drop_density g Φ Ω u (u - v) (sub_pos.mpr hvu) (sub_lt_self _ hv),
    hback, show u - (u - v) = v by ring, show 2 * u - (u - v) = u + v by ring]
  have hpair : (u - v) * (u + v) = 4 * Φ * ω := by linear_combination -hv2
  have hpoly : (1 + (u - v) ^ 2) * (1 + (u + v) ^ 2) =
      1 + 4 * u ^ 2 - 8 * Φ * ω + 16 * Φ ^ 2 * ω ^ 2 := by
    calc
      _ = 1 + 2 * (u ^ 2 + v ^ 2) + (u ^ 2 - v ^ 2) ^ 2 := by ring
      _ = _ := by rw [hv2]; ring
  calc
    _ = (g ^ 2 / 3) * (2 * Φ) * ((u - v) * (u + v)) *
        ((1 + (u - v) ^ 2) * (1 + (u + v) ^ 2)) *
        emissionBath Ω ω * (emissionBose (2 * Real.pi * (u - v)) -
          emissionBose (2 * Real.pi * (u + v))) := by field_simp [hv.ne']
    _ = _ := by rw [hpair, hpoly]; ring

private theorem recoil_frequency_image {Φ u : ℝ} (hΦ : 0 < Φ) (hu : 0 < u) :
    recoilFrequency Φ u '' Ioo 0 u = Ioo 0 (spectralEnergy Φ u) := by
  have h4 : 0 < 4 * Φ := by positivity
  ext ω
  constructor
  · rintro ⟨x, ⟨hx, hxu⟩, rfl⟩
    refine ⟨div_pos (mul_pos hx (by linarith)) h4, ?_⟩
    unfold recoilFrequency spectralEnergy
    exact div_lt_div_of_pos_right (by nlinarith only [sq_pos_of_pos (sub_pos.mpr hxu)]) h4
  · intro hω
    obtain ⟨hv, hvu, -, hback⟩ := emitted_frequency_height hΦ hu hω
    exact ⟨u - spectralHeightAfterEmission Φ u ω,
      ⟨sub_pos.mpr hvu, sub_lt_self _ hv⟩, hback⟩

/-- The proper-frequency law is the pushforward of the actual drop law.
The identity holds against arbitrary scalar frequency tests. -/
theorem emission_frequency_pushforward {Φ u : ℝ} (hΦ : 0 < Φ) (hu : 0 < u)
    (g Ω : ℝ) (test : ℝ → ℝ) :
    (∫ ω in Ioo 0 (spectralEnergy Φ u), test ω * emittedFrequencyRate g Φ Ω u ω) =
      ∫ x in Ioo 0 u, test (recoilFrequency Φ u x) * sourceDropRate g Φ Ω u x := by
  have h4 : 0 < 4 * Φ := by positivity
  have h2 : 0 < 2 * Φ := by positivity
  have hinj : InjOn (recoilFrequency Φ u) (Ioo 0 u) := by
    intro a ha b hb he
    have he' : (a - b) * (2 * u - a - b) = 0 := by
      have h := (div_left_inj' h4.ne').mp he
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_right (by linarith [ha.2, hb.2]))
  have hd (x : ℝ) : HasDerivAt (recoilFrequency Φ u) ((u - x) / (2 * Φ)) x := by
    have h := ((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub (2 * u))).div_const (4 * Φ)
    convert h using 1
    simp only [id_eq]
    field_simp [h4.ne', h2.ne']
    ring
  rw [← recoil_frequency_image hΦ hu,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun x _ => (hd x).hasDerivWithinAt) hinj]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hx0 : 0 < x := hx.1
  have hxu : x < u := hx.2
  have hmem : recoilFrequency Φ u x ∈ Ioo 0 (spectralEnergy Φ u) :=
    (recoil_frequency_image hΦ hu) ▸ mem_image_of_mem _ hx
  have hs : spectralHeightAfterEmission Φ u (recoilFrequency Φ u x) = u - x := by
    unfold spectralHeightAfterEmission recoilFrequency
    rw [show u ^ 2 - 4 * Φ * (x * (2 * u - x) / (4 * Φ)) = (u - x) ^ 2 by
      field_simp [h4.ne']; ring]
    exact Real.sqrt_sq (sub_nonneg.mpr hxu.le)
  change |(u - x) / (2 * Φ)| •
      (test (recoilFrequency Φ u x) * emittedFrequencyRate g Φ Ω u (recoilFrequency Φ u x)) =
    test (recoilFrequency Φ u x) * sourceDropRate g Φ Ω u x
  rw [emittedFrequencyRate, if_pos hmem]
  dsimp only
  rw [hs, sub_sub_cancel, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hxu.le) h2.le), smul_eq_mul]
  field_simp [(sub_pos.mpr hxu).ne', h2.ne']

def normalizedDropRate (g Φ Ω u x : ℝ) : ℝ :=
  sourceDropRate g Φ Ω u x / (g ^ 2 * u ^ 4)

def limitingBoseDrop (x : ℝ) : ℝ :=
  (8 / 3) * x * (1 + x ^ 2) * emissionBose (2 * Real.pi * x)

theorem source_drop_joint_measurable (g Φ Ω : ℝ) :
    Measurable (fun p : ℝ × ℝ => sourceDropRate g Φ Ω p.1 p.2) := by
  have he : (fun p : ℝ × ℝ => sourceDropRate g Φ Ω p.1 p.2) = fun p =>
      if 0 < p.2 ∧ p.2 < p.1 then
        let u := p.1
        let x := p.2
        g ^ 2 / 3 * (u - x) * x * (2 * u - x) * (1 + x ^ 2) * (1 + (2 * u - x) ^ 2) *
          (emissionBose (2 * Real.pi * x) - emissionBose (2 * Real.pi * (2 * u - x))) *
          emissionBath Ω (recoilFrequency Φ u x)
      else 0 := by
    funext p
    by_cases h : 0 < p.2 ∧ p.2 < p.1
    · rw [if_pos h, emission_source_drop_density g Φ Ω p.1 p.2 h.1 h.2]
    · simp [sourceDropRate, h]
  rw [he]
  apply Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)) _ measurable_const
  unfold emissionBose emissionBath recoilFrequency
  fun_prop

private def dropPrefactor (u x : ℝ) : ℝ :=
  x * (1 + x ^ 2) / 3 * ((1 - x / u) * (2 - x / u) * ((2 - x / u) ^ 2 + u⁻¹ ^ 2))

private theorem normalized_drop_eq {g Φ Ω u x : ℝ} (hg : 0 < g) (hx : 0 < x) (hxu : x < u) :
    normalizedDropRate g Φ Ω u x =
      dropPrefactor u x *
        (emissionBose (2 * Real.pi * x) - emissionBose (2 * Real.pi * (2 * u - x))) *
        emissionBath Ω (recoilFrequency Φ u x) := by
  rw [normalizedDropRate, emission_source_drop_density g Φ Ω u x hx hxu]
  unfold dropPrefactor
  field_simp [hg.ne', (hx.trans hxu).ne']
  ring

private theorem emission_bose_pos {z : ℝ} (hz : 0 < z) : 0 < emissionBose z :=
  one_div_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr hz))

private theorem emission_bose_decreasing {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    emissionBose b ≤ emissionBose a :=
  one_div_le_one_div_of_le (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha))
    (sub_le_sub_right (Real.exp_le_exp.mpr hab) 1)

private theorem bath_unit_interval {Ω : ℝ} (hΩ : 0 < Ω) (ω : ℝ) :
    0 ≤ emissionBath Ω ω ∧ emissionBath Ω ω ≤ 1 := by
  have hn := le_max_right ω 0
  have hp := add_pos_of_pos_of_nonneg hΩ hn
  unfold emissionBath
  exact ⟨div_nonneg hn hp.le, (div_le_one hp).mpr (by linarith)⟩

private theorem normalized_drop_majorant_positive {g Φ Ω u x : ℝ} (hg : 0 < g) (hΩ : 0 < Ω)
    (hu : 0 < u) (hx : 0 < x) :
    0 ≤ normalizedDropRate g Φ Ω u x ∧
      normalizedDropRate g Φ Ω u x ≤ (1 + u⁻¹ ^ 2 / 4) * limitingBoseDrop x := by
  have hb : 0 < emissionBose (2 * Real.pi * x) := emission_bose_pos (by positivity)
  have hlim : 0 ≤ limitingBoseDrop x := by
    unfold limitingBoseDrop
    positivity
  by_cases hxu : x < u
  · rw [normalized_drop_eq hg hx hxu]
    have hratio0 : 0 ≤ x / u := div_nonneg hx.le hu.le
    have hratio1 := (div_lt_one hu).mpr hxu
    have hA : 0 ≤ 1 - x / u := sub_nonneg.mpr hratio1.le
    have hB : 0 ≤ 2 - x / u := by linarith
    have hW : 0 ≤ (2 - x / u) ^ 2 + u⁻¹ ^ 2 := by positivity
    have hWmax : (2 - x / u) ^ 2 + u⁻¹ ^ 2 ≤ 4 + u⁻¹ ^ 2 := by
      have h := pow_le_pow_left₀ hB (show 2 - x / u ≤ 2 by linarith) 2
      nlinarith
    have hP0 : 0 ≤ dropPrefactor u x := by
      unfold dropPrefactor
      positivity
    have hP : dropPrefactor u x ≤ x * (1 + x ^ 2) / 3 * (2 * (4 + u⁻¹ ^ 2)) := by
      unfold dropPrefactor
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ (1 * 2) * (4 + u⁻¹ ^ 2) := mul_le_mul
          (mul_le_mul (by linarith) (by linarith) hB (by norm_num)) hWmax hW (by norm_num)
        _ = _ := by norm_num
    set A := emissionBose (2 * Real.pi * x)
    set B := emissionBose (2 * Real.pi * (2 * u - x))
    have hdiff : 0 ≤ A - B := sub_nonneg.mpr (emission_bose_decreasing (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    have hBelow : 0 ≤ B := (emission_bose_pos (mul_pos (by positivity) (by linarith))).le
    have hBath := bath_unit_interval hΩ (recoilFrequency Φ u x)
    refine ⟨mul_nonneg (mul_nonneg hP0 hdiff) hBath.1, ?_⟩
    calc
      _ ≤ dropPrefactor u x * (A - B) :=
        mul_le_of_le_one_right (mul_nonneg hP0 hdiff) hBath.2
      _ ≤ (x * (1 + x ^ 2) / 3 * (2 * (4 + u⁻¹ ^ 2))) * A :=
        mul_le_mul hP (sub_le_self A hBelow) hdiff (by positivity)
      _ = _ := by unfold limitingBoseDrop; dsimp only [A]; ring
  · have he : normalizedDropRate g Φ Ω u x = 0 := by
      simp [normalizedDropRate, sourceDropRate, hxu]
    rw [he]
    exact ⟨le_rfl, mul_nonneg (by positivity) hlim⟩

/-- A fixed Bose majorant for the actual normalized rates at every u ≥ 1. -/
theorem normalized_drop_majorant {g Φ Ω u x : ℝ} (hg : 0 < g) (hΩ : 0 < Ω)
    (hu : 1 ≤ u) (hx : 0 < x) :
    0 ≤ normalizedDropRate g Φ Ω u x ∧
      normalizedDropRate g Φ Ω u x ≤ (5 / 4) * limitingBoseDrop x := by
  have hu0 := zero_lt_one.trans_le hu
  have h := normalized_drop_majorant_positive (Φ := Φ) hg hΩ hu0 hx
  have hinv := pow_le_pow_left₀ (inv_nonneg.mpr hu0.le) (inv_le_one_of_one_le₀ hu) 2
  have hb : 0 < emissionBose (2 * Real.pi * x) := emission_bose_pos (by positivity)
  have hlim : 0 ≤ limitingBoseDrop x := by unfold limitingBoseDrop; positivity
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (by nlinarith) hlim)⟩

/-- A single finite proposal rate can cover every height between zero and U,
including the low-energy states after a jump. -/
theorem source_drop_compact_majorant {g Φ Ω U u x : ℝ} (hg : 0 < g) (hΩ : 0 < Ω)
    (hu : 0 ≤ u) (huU : u ≤ U) (hx : 0 < x) :
    0 ≤ sourceDropRate g Φ Ω u x ∧
      sourceDropRate g Φ Ω u x ≤ g ^ 2 * (U ^ 4 + U ^ 2 / 4) * limitingBoseDrop x := by
  have hb : 0 < emissionBose (2 * Real.pi * x) := emission_bose_pos (by positivity)
  have hlim : 0 ≤ limitingBoseDrop x := by unfold limitingBoseDrop; positivity
  obtain rfl | hu0 := hu.eq_or_lt
  · rw [show sourceDropRate g Φ Ω 0 x = 0 by simp [sourceDropRate, hx, hx.not_gt]]
    exact ⟨le_rfl, mul_nonneg (by positivity) hlim⟩
  · have hd : 0 < g ^ 2 * u ^ 4 := by positivity
    have h := normalized_drop_majorant_positive (Φ := Φ) hg hΩ hu0 hx
    unfold normalizedDropRate at h
    refine ⟨by simpa using (le_div_iff₀ hd).mp h.1, ?_⟩
    calc
      _ ≤ ((1 + u⁻¹ ^ 2 / 4) * limitingBoseDrop x) * (g ^ 2 * u ^ 4) :=
        (div_le_iff₀ hd).mp h.2
      _ = g ^ 2 * (u ^ 4 + u ^ 2 / 4) * limitingBoseDrop x := by
        field_simp [hu0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (pow_le_pow_left₀ hu0.le huU _) (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ hu0.le huU _) (by norm_num))) (sq_nonneg _)) hlim

private theorem emission_bose_tendsto_zero : Tendsto emissionBose atTop (𝓝 0) := by
  have h : Tendsto (fun z : ℝ => Real.exp z - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) Real.tendsto_exp_atTop
  have hv := tendsto_inv_atTop_zero.comp h
  have he : emissionBose = fun z : ℝ => (Real.exp z - 1)⁻¹ := funext fun _ => one_div _
  rw [he]
  exact hv

private theorem bath_tendsto_one (Ω : ℝ) : Tendsto (emissionBath Ω) atTop (𝓝 1) := by
  have ht : Tendsto (fun ω : ℝ => Ω + ω) atTop atTop :=
    tendsto_atTop_add_const_left atTop Ω tendsto_id
  have hv : Tendsto (fun ω : ℝ => Ω / (Ω + ω)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Function.comp_apply] using (tendsto_inv_atTop_zero.comp ht).const_mul Ω
  have h : Tendsto (fun ω : ℝ => 1 - Ω / (Ω + ω)) atTop (𝓝 1) := by
    simpa only [sub_zero] using hv.const_sub 1
  apply h.congr'
  filter_upwards [eventually_gt_atTop |Ω|] with ω hω
  have hω0 : 0 ≤ ω := (abs_nonneg Ω).trans hω.le
  have hp : Ω + ω ≠ 0 := by linarith [neg_abs_le Ω]
  unfold emissionBath
  rw [max_eq_left hω0]
  field_simp [hp]
  ring

theorem normalized_drop_tendsto_bose {g Φ Ω x : ℝ} (hg : 0 < g) (hΦ : 0 < Φ) (hx : 0 < x) :
    Tendsto (fun u => normalizedDropRate g Φ Ω u x) atTop (𝓝 (limitingBoseDrop x)) := by
  have hinv : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hratio : Tendsto (fun u : ℝ => x / u) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul x
  have hP : Tendsto (fun u : ℝ => dropPrefactor u x) atTop (𝓝 ((8 / 3) * x * (1 + x ^ 2))) := by
    have h := (((hratio.const_sub 1).mul (hratio.const_sub 2)).mul
      (((hratio.const_sub 2).pow 2).add (hinv.pow 2))).const_mul (x * (1 + x ^ 2) / 3)
    convert h using 1
    norm_num
    ring
  have hu : Tendsto (fun u : ℝ => 2 * u - x) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-x)
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
  have hz : Tendsto (fun u : ℝ => emissionBose (2 * Real.pi * (2 * u - x))) atTop (𝓝 0) :=
    emission_bose_tendsto_zero.comp (hu.const_mul_atTop (by positivity))
  have hfreq : Tendsto (fun u : ℝ => recoilFrequency Φ u x) atTop atTop :=
    (hu.const_mul_atTop hx).atTop_div_const (by positivity)
  have h := (hP.mul (hz.const_sub (emissionBose (2 * Real.pi * x)))).mul
    ((bath_tendsto_one Ω).comp hfreq)
  rw [limitingBoseDrop]
  simp only [sub_zero, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop x] with u hu
  exact (normalized_drop_eq hg hx hu).symm

private theorem bose_power_integrable (n : ℕ) (hn : 1 ≤ n) :
    IntegrableOn (fun x : ℝ => x ^ n * emissionBose (2 * Real.pi * x)) (Ioi 0) := by
  let c := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let b (x : ℝ) := x ^ n * emissionBose (c * x)
  have hb : Measurable b := by unfold b emissionBose; fun_prop
  have hb0 {x : ℝ} (hx : 0 < x) : 0 ≤ b x :=
    mul_nonneg (pow_nonneg hx.le _) (emission_bose_pos (mul_pos hc hx)).le
  change IntegrableOn b (Ioi 0)
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  apply IntegrableOn.union
  · have hconst : IntegrableOn (fun _ : ℝ => 1 / c) (Ioc 0 1) := by
      rw [IntegrableOn]
      exact integrable_const _
    apply hconst.mono' hb.aestronglyMeasurable
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have he : c * x ≤ Real.exp (c * x) - 1 := by linarith [Real.add_one_le_exp (c * x)]
    rw [Real.norm_eq_abs, abs_of_nonneg (hb0 hx0)]
    calc
      b x ≤ x * emissionBose (c * x) :=
        mul_le_mul_of_nonneg_right
          (by simpa using pow_le_pow_of_le_one hx0.le hx1 hn)
          (emission_bose_pos (mul_pos hc hx0)).le
      _ ≤ x * (1 / (c * x)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (mul_pos hc hx0) he) hx0.le
      _ = 1 / c := by field_simp [hx0.ne', hc.ne']
  · let d := 1 - Real.exp (-c)
    have hd : 0 < d := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
    have hdom : IntegrableOn (fun x => x ^ n * Real.exp (-(c * x)) / d) (Ioi 1) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ))
        (b := c) (by linarith [Nat.cast_nonneg (α := ℝ) n]) le_rfl hc
      have h' : IntegrableOn (fun x : ℝ => x ^ n * Real.exp (-(c * x))) (Ioi 0) := by
        simpa [Real.rpow_natCast, Real.rpow_one, neg_mul] using h
      exact (h'.mono_set (Ioi_subset_Ioi zero_le_one)).div_const d
    apply hdom.mono' hb.aestronglyMeasurable
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hprod : 1 ≤ Real.exp (-c) * Real.exp (c * x) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hx1 : 1 < x := hx
      nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hx1.le)]
    have hden : d * Real.exp (c * x) ≤ Real.exp (c * x) - 1 := by
      dsimp [d]
      linarith only [hprod]
    rw [Real.norm_eq_abs, abs_of_nonneg (hb0 hx0)]
    calc
      b x ≤ x ^ n * (1 / (d * Real.exp (c * x))) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
          (mul_pos hd (Real.exp_pos _)) hden) (pow_nonneg hx0.le _)
      _ = _ := by
        rw [Real.exp_neg]
        field_simp [(Real.exp_pos (c * x)).ne', hd.ne']

private theorem bose_geometric_sum {z : ℝ} (hz : 0 < z) :
    (∑' j : ℕ, Real.exp (-z) ^ (j + 1)) = emissionBose z := by
  have hr0 := (Real.exp_pos (-z)).le
  have hr1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz)
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1, emissionBose, Real.exp_neg]
  have he := (Real.one_lt_exp_iff.mpr hz)
  field_simp [(Real.exp_pos z).ne', (sub_pos.mpr he).ne']

theorem bose_power_integral (n : ℕ) (hn : 1 ≤ n) :
    (∫ x in Ioi (0 : ℝ), x ^ n * emissionBose (2 * Real.pi * x)) =
      n.factorial / (2 * Real.pi) ^ (n + 1) *
        (∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ (n + 1)) := by
  let c := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let rate (j : ℕ) := c * ((j : ℝ) + 1)
  have hr j : 0 < rate j := by dsimp [rate]; positivity
  let F (j : ℕ) (x : ℝ) := x ^ n * Real.exp (-(rate j * x))
  have hFi (j : ℕ) : IntegrableOn (F j) (Ioi 0) := by
    simpa [F, Real.rpow_natCast, Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ))
        (b := rate j) (by linarith [Nat.cast_nonneg (α := ℝ) n]) le_rfl (hr j)
  have hF (j : ℕ) : (∫ x in Ioi (0 : ℝ), F j x) =
      (n.factorial / c ^ (n + 1)) * (1 / ((j : ℝ) + 1) ^ (n + 1)) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((n + 1 : ℕ) : ℝ))
      (by positivity) (hr j)
    have ha : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
    rw [ha] at h
    have hΓ : Real.Gamma ((n + 1 : ℕ) : ℝ) = n.factorial := by
      rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial]
    have h' : (∫ x in Ioi (0 : ℝ), F j x) = (1 / rate j) ^ (n + 1) * n.factorial := by
      simpa only [F, Real.rpow_natCast, hΓ] using h
    rw [h', one_div_pow]
    dsimp only [rate]
    rw [mul_pow]
    have hj : (↑j + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hc.ne', hj]
  have hp : Summable fun j : ℕ => 1 / ((j : ℝ) + 1) ^ (n + 1) := by
    have h := Real.summable_one_div_nat_pow.mpr (show 1 < n + 1 by omega)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  have hS : Summable fun j : ℕ => ∫ x in Ioi (0 : ℝ), ‖F j x‖ := by
    have he (j : ℕ) : (∫ x in Ioi (0 : ℝ), ‖F j x‖) = ∫ x in Ioi (0 : ℝ), F j x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => Real.norm_of_nonneg
        (mul_nonneg (pow_nonneg hx.le _) (Real.exp_pos _).le)
    simp_rw [he, hF]
    exact hp.mul_left _
  change (∫ x in Ioi (0 : ℝ), x ^ n * emissionBose (c * x)) = _
  calc
    _ = ∫ x in Ioi (0 : ℝ), ∑' j, F j x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hR (j : ℕ) : Real.exp (-(rate j * x)) = Real.exp (-(c * x)) ^ (j + 1) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        unfold rate
        ring
      simp_rw [F, hR, tsum_mul_left, bose_geometric_sum (mul_pos hc hx)]
    _ = ∑' j, ∫ x in Ioi (0 : ℝ), F j x := (integral_tsum_of_summable_integral_norm hFi hS).symm
    _ = _ := by simp_rw [hF, tsum_mul_left, c]

theorem limiting_bose_moments_integrable (r : ℕ) :
    IntegrableOn (fun x => x ^ r * limitingBoseDrop x) (Ioi 0) := by
  have h := ((bose_power_integrable (r + 1) (by omega)).add
    (bose_power_integrable (r + 3) (by omega))).const_mul (8 / 3)
  change Integrable (fun x => x ^ r * limitingBoseDrop x) (volume.restrict (Ioi 0))
  convert h using 1
  funext x
  unfold limitingBoseDrop
  simp only [pow_add, Pi.add_apply]
  ring

private theorem zeta_positive_power (n : ℕ) (hn : 1 < n) :
    (∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ n) = (riemannZeta (n : ℂ)).re := by
  let f (j : ℕ) : ℝ := 1 / (j : ℝ) ^ n
  have hf : Summable f := Real.summable_one_div_nat_pow.mpr hn
  have htail : (∑' j, f j) = ∑' j, f (j + 1) := by
    rw [hf.tsum_eq_zero_add]
    have hn0 : n ≠ 0 := by omega
    simp [f, hn0]
  have hz : Complex.ofReal (∑' j, f j) = riemannZeta (n : ℂ) :=
    (Complex.ofReal_tsum f).trans (by
      rw [zeta_nat_eq_tsum_of_gt_one hn]
      simp [f])
  rw [← hz, Complex.ofReal_re, htail]
  simp [f, Nat.cast_add]

/-- First moment of the limiting rate, in the unaltered spectral clock. -/
theorem bose_drop_first_moment :
    (∫ x in Ioi (0 : ℝ), x * limitingBoseDrop x) =
      2 * (riemannZeta 3).re / (3 * Real.pi ^ 3) + 2 * (riemannZeta 5).re / Real.pi ^ 5 := by
  have he (x : ℝ) : x * limitingBoseDrop x = (8 / 3) *
      (x ^ 2 * emissionBose (2 * Real.pi * x) + x ^ 4 * emissionBose (2 * Real.pi * x)) := by
    unfold limitingBoseDrop
    ring
  simp_rw [he, integral_const_mul, integral_add (bose_power_integrable 2 (by decide))
    (bose_power_integrable 4 (by decide)), bose_power_integral 2 (by decide),
    bose_power_integral 4 (by decide), zeta_positive_power 3 (by decide),
    zeta_positive_power 5 (by decide)]
  norm_num [Nat.factorial]
  ring

private theorem normalized_drop_measurable {g : ℝ} (hg : 0 < g) (Φ Ω u : ℝ) :
    Measurable (normalizedDropRate g Φ Ω u) := by
  have he : normalizedDropRate g Φ Ω u = fun x =>
      if x ∈ Ioo 0 u then
        dropPrefactor u x *
          (emissionBose (2 * Real.pi * x) - emissionBose (2 * Real.pi * (2 * u - x))) *
          emissionBath Ω (recoilFrequency Φ u x)
      else 0 := by
    funext x
    by_cases hx : x ∈ Ioo 0 u
    · rw [if_pos hx, normalized_drop_eq hg hx.1 hx.2]
    · have h : ¬ (0 < x ∧ x < u) := hx
      simp [normalizedDropRate, sourceDropRate, hx, h]
  rw [he]
  apply Measurable.ite measurableSet_Ioo _ measurable_const
  unfold dropPrefactor emissionBose emissionBath recoilFrequency
  fun_prop

def normalizedEmissionMoment (g Φ Ω u : ℝ) (r : ℕ) : ℝ :=
  ∫ x in Ioi 0, x ^ r * normalizedDropRate g Φ Ω u x

def limitingEmissionMoment (r : ℕ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), x ^ r * limitingBoseDrop x

theorem limiting_emission_moment_pos (r : ℕ) : 0 < limitingEmissionMoment r := by
  have hpos (x : ℝ) (hx : 0 < x) : 0 < x ^ r * limitingBoseDrop x := by
    have hb := emission_bose_pos (show 0 < 2 * Real.pi * x by positivity)
    unfold limitingBoseDrop
    positivity
  rw [limitingEmissionMoment, setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => (hpos x hx).le))
    (limiting_bose_moments_integrable r)]
  have hmeasure : 0 < volume (Ioi (0 : ℝ)) := by simp
  refine hmeasure.trans_le (measure_mono fun x hx => ?_)
  exact ⟨(hpos x hx).ne', hx⟩

private theorem bose_moment_split (r : ℕ) :
    limitingEmissionMoment r = (8 / 3) *
      ((∫ x in Ioi (0 : ℝ), x ^ (r + 1) * emissionBose (2 * Real.pi * x)) +
       (∫ x in Ioi (0 : ℝ), x ^ (r + 3) * emissionBose (2 * Real.pi * x))) := by
  have he (x : ℝ) : x ^ r * limitingBoseDrop x = (8 / 3) *
      (x ^ (r + 1) * emissionBose (2 * Real.pi * x) +
       x ^ (r + 3) * emissionBose (2 * Real.pi * x)) := by
    unfold limitingBoseDrop
    simp only [pow_add]
    ring
  simp_rw [limitingEmissionMoment, he, integral_const_mul,
    integral_add (bose_power_integrable (r + 1) (by omega))
      (bose_power_integrable (r + 3) (by omega))]

private theorem zeta_shifted_sum {n : ℕ} (hn : 1 < n) :
    (∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ n) = ∑' j : ℕ, 1 / (j : ℝ) ^ n := by
  let f (j : ℕ) : ℝ := 1 / (j : ℝ) ^ n
  have hs : Summable f := Real.summable_one_div_nat_pow.mpr hn
  have h := hs.tsum_eq_zero_add
  simpa [f, show n ≠ 0 by omega] using h.symm

theorem bose_drop_total_moment : limitingEmissionMoment 0 = 11 / 90 := by
  rw [bose_moment_split]
  norm_num only [zero_add]
  rw [bose_power_integral 1 (by decide), bose_power_integral 3 (by decide)]
  simp only [show (1 : ℕ) + 1 = 2 by decide, show (3 : ℕ) + 1 = 4 by decide]
  rw [zeta_shifted_sum (by decide : 1 < 2), zeta_shifted_sum (by decide : 1 < 4),
    hasSum_zeta_two.tsum_eq, hasSum_zeta_four.tsum_eq]
  norm_num [Nat.factorial]
  field_simp [Real.pi_ne_zero]
  ring

theorem bose_drop_second_moment : limitingEmissionMoment 2 = 31 / 1890 := by
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have hB : bernoulli 6 = 1 / 42 := by
    rw [bernoulli, bernoulli'_def 6]
    norm_num [Finset.sum_range_succ, Nat.choose, h5]
  have hz6 : (∑' n : ℕ, 1 / (n : ℝ) ^ 6) = Real.pi ^ 6 / 945 := by
    have h := (hasSum_zeta_nat (k := 3) (by decide)).tsum_eq
    norm_num [hB, Nat.factorial] at h
    rw [show (fun n : ℕ => 1 / (n : ℝ) ^ 6) = (fun n : ℕ => ((n : ℝ) ^ 6)⁻¹) by
      funext n
      simp [one_div], h]
    ring
  rw [bose_moment_split]
  simp only [show (2 : ℕ) + 1 = 3 by decide, show (2 : ℕ) + 3 = 5 by decide]
  rw [bose_power_integral 3 (by decide), bose_power_integral 5 (by decide)]
  simp only [show (3 : ℕ) + 1 = 4 by decide, show (5 : ℕ) + 1 = 6 by decide]
  rw [zeta_shifted_sum (by decide : 1 < 4), zeta_shifted_sum (by decide : 1 < 6),
    hasSum_zeta_four.tsum_eq, hz6]
  norm_num [Nat.factorial]
  field_simp [Real.pi_ne_zero]
  ring

private theorem normalized_emission_moment_integrable {g Φ Ω u : ℝ} (hg : 0 < g)
    (hΩ : 0 < Ω) (hu : 0 < u) (r : ℕ) :
    IntegrableOn (fun x => x ^ r * normalizedDropRate g Φ Ω u x) (Ioi 0) := by
  apply ((limiting_bose_moments_integrable r).const_mul (1 + u⁻¹ ^ 2 / 4)).mono'
    ((measurable_id.pow_const r).mul (normalized_drop_measurable hg Φ Ω u)).aestronglyMeasurable
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with x hx
  have hx0 : 0 < x := hx
  have h := normalized_drop_majorant_positive (Φ := Φ) hg hΩ hu hx0
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx0.le _) h.1)]
  exact (mul_le_mul_of_nonneg_left h.2 (pow_nonneg hx0.le _)).trans_eq (by ring)

theorem source_emission_integrable {g Φ Ω u : ℝ} (hg : 0 < g) (hΩ : 0 < Ω)
    (hu : 0 < u) : IntegrableOn (sourceDropRate g Φ Ω u) (Ioo 0 u) := by
  have h : IntegrableOn (fun x => (g ^ 2 * u ^ 4) * normalizedDropRate g Φ Ω u x) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using
      (normalized_emission_moment_integrable (Φ := Φ) hg hΩ hu 0).const_mul (g ^ 2 * u ^ 4)
  refine (h.mono_set Ioo_subset_Ioi_self).congr_fun (fun x _ => ?_) measurableSet_Ioo
  simp only [normalizedDropRate]
  field_simp [hg.ne', hu.ne']

theorem normalized_emission_moment_bound {g Φ Ω u : ℝ} (hg : 0 < g) (hΩ : 0 < Ω)
    (hu : 1 ≤ u) (r : ℕ) :
    0 ≤ normalizedEmissionMoment g Φ Ω u r ∧
      normalizedEmissionMoment g Φ Ω u r ≤ 5 / 4 * limitingEmissionMoment r := by
  unfold normalizedEmissionMoment limitingEmissionMoment
  have hi := normalized_emission_moment_integrable (Φ := Φ) hg hΩ (zero_lt_one.trans_le hu) r
  constructor
  · apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    exact mul_nonneg (pow_nonneg hx.le _) (normalized_drop_majorant (Φ := Φ) hg hΩ hu hx).1
  · rw [← integral_const_mul]
    apply setIntegral_mono_on hi ((limiting_bose_moments_integrable r).const_mul _) measurableSet_Ioi
    intro x hx
    have h := (normalized_drop_majorant (Φ := Φ) hg hΩ hu hx).2
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg hx.le _)).trans_eq (by ring)

/-- Every fixed monomial-weight L¹ error for the actual finite-energy
rate goes to zero, including the total-rate error with r = 0. -/
theorem normalized_drop_weighted_L1 {g Φ Ω : ℝ} (hg : 0 < g) (hΦ : 0 < Φ) (hΩ : 0 < Ω)
    (r : ℕ) :
    Tendsto (fun u => ∫ x in Ioi (0 : ℝ),
      x ^ r * |normalizedDropRate g Φ Ω u x - limitingBoseDrop x|) atTop (𝓝 0) := by
  have hm : Measurable limitingBoseDrop := by unfold limitingBoseDrop emissionBose; fun_prop
  let F (u x : ℝ) := x ^ r * |normalizedDropRate g Φ Ω u x - limitingBoseDrop x|
  suffices Tendsto (fun u => ∫ x in Ioi (0 : ℝ), F u x) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), (0 : ℝ))) from by simpa [F] using this
  apply tendsto_integral_filter_of_dominated_convergence (F := F)
    (f := fun _ : ℝ => (0 : ℝ))
    (fun x => (9 / 4) * (x ^ r * limitingBoseDrop x))
  · refine Eventually.of_forall fun u => ?_
    have h := ((measurable_id.pow_const r).mul
      ((normalized_drop_measurable hg Φ Ω u).sub hm).norm)
    exact (show Measurable (F u) by simpa only [F, Real.norm_eq_abs] using h).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx0 : 0 < x := hx
    have h := normalized_drop_majorant (Φ := Φ) hg hΩ hu hx0
    have hlim : 0 ≤ limitingBoseDrop x := by
      have hpos := emission_bose_pos (show 0 < 2 * Real.pi * x from
        mul_pos (by positivity) hx0)
      unfold limitingBoseDrop
      positivity
    have habs : |normalizedDropRate g Φ Ω u x - limitingBoseDrop x| ≤
        (9 / 4) * limitingBoseDrop x := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
    change ‖x ^ r * |normalizedDropRate g Φ Ω u x - limitingBoseDrop x|‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx.le _) (abs_nonneg _))]
    calc
      _ ≤ x ^ r * ((9 / 4) * limitingBoseDrop x) :=
        mul_le_mul_of_nonneg_left habs (pow_nonneg hx.le _)
      _ = _ := by ring
  · exact (limiting_bose_moments_integrable r).const_mul _
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    simpa using (((normalized_drop_tendsto_bose hg hΦ hx).sub_const
      (limitingBoseDrop x)).abs.const_mul (x ^ r))

theorem normalized_emission_moment_tendsto {g Φ Ω : ℝ} (hg : 0 < g) (hΦ : 0 < Φ)
    (hΩ : 0 < Ω) (r : ℕ) :
    Tendsto (fun u => normalizedEmissionMoment g Φ Ω u r) atTop (𝓝 (limitingEmissionMoment r)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (normalized_drop_weighted_L1 hg hΦ hΩ r)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  have hi := normalized_emission_moment_integrable (Φ := Φ) hg hΩ (zero_lt_one.trans_le hu) r
  rw [normalizedEmissionMoment, limitingEmissionMoment,
    ← integral_sub hi (limiting_bose_moments_integrable r)]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change ‖x ^ r * normalizedDropRate g Φ Ω u x - x ^ r * limitingBoseDrop x‖ = _
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hx.le _)]

def rescaledDropMoment (g Φ Ω U y : ℝ) (r : ℕ) : ℝ :=
  (∫ x in Ioi 0, x ^ r * sourceDropRate g Φ Ω (U * y) x) / (g ^ 2 * U ^ (3 + r))

/-- In the manuscript's clock, these are the first two jump moments
of the normalized spectral height. -/
theorem emission_rescaled_moments {g Φ Ω U y : ℝ} (hg : 0 < g) (hU : 0 < U) (hy : 0 < y) :
    rescaledDropMoment g Φ Ω U y 1 = y ^ 4 * normalizedEmissionMoment g Φ Ω (U * y) 1 ∧
      rescaledDropMoment g Φ Ω U y 2 = y ^ 4 / U * normalizedEmissionMoment g Φ Ω (U * y) 2 := by
  have hnorm (r : ℕ) : normalizedEmissionMoment g Φ Ω (U * y) r =
      (∫ x in Ioi 0, x ^ r * sourceDropRate g Φ Ω (U * y) x) / (g ^ 2 * (U * y) ^ 4) := by
    rw [normalizedEmissionMoment, ← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    change x ^ r * (sourceDropRate g Φ Ω (U * y) x / (g ^ 2 * (U * y) ^ 4)) =
      (x ^ r * sourceDropRate g Φ Ω (U * y) x) / (g ^ 2 * (U * y) ^ 4)
    rw [mul_div_assoc]
  constructor
  · rw [rescaledDropMoment, hnorm, show (3 : ℕ) + 1 = 4 by decide]
    field_simp [hg.ne', hU.ne', hy.ne']
  · rw [rescaledDropMoment, hnorm, show (3 : ℕ) + 2 = 5 by decide]
    field_simp [hg.ne', hU.ne', hy.ne']

/-- Rate of squared drops in the normalized height on the positive strip. -/
theorem emission_scaled_variation_bound {g Φ Ω U y : ℝ} (hg : 0 < g)
    (hΩ : 0 < Ω) (hU : 0 < U) (hy : y ∈ Ioc 0 1) (hu : 1 ≤ U * y) :
    0 ≤ rescaledDropMoment g Φ Ω U y 2 ∧
      rescaledDropMoment g Φ Ω U y 2 ≤ 5 * (31 / 1890) / (4 * U) := by
  have hm := normalized_emission_moment_bound (Φ := Φ) hg hΩ hu 2
  rw [bose_drop_second_moment] at hm
  rw [(emission_rescaled_moments hg hU hy.1).2]
  refine ⟨mul_nonneg (by positivity) hm.1, ?_⟩
  have hy4 : y ^ 4 ≤ 1 := pow_le_one₀ hy.1.le hy.2
  calc
    _ ≤ (1 / U) * (5 / 4 * (31 / 1890)) :=
      mul_le_mul (div_le_div_of_nonneg_right hy4 hU.le) hm.2 hm.1 (by positivity)
    _ = _ := by ring

/-- The mean rate of downward jumps converges uniformly on each fixed
positive-height region of the normalized trajectory. -/
theorem emission_scaled_first_moment_uniform {g Φ Ω q : ℝ} (hg : 0 < g) (hΦ : 0 < Φ)
    (hΩ : 0 < Ω) (hq : 0 < q) :
    TendstoUniformlyOn (fun U y => rescaledDropMoment g Φ Ω U y 1)
      (fun y => y ^ 4 * limitingEmissionMoment 1) atTop (Icc q 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h := tendsto_iff_norm_sub_tendsto_zero.mp (normalized_emission_moment_tendsto hg hΦ hΩ 1)
  obtain ⟨B, hB⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hε))
  filter_upwards [eventually_ge_atTop (max 1 B / q)] with U hU y hy
  have hU0 : 0 < U := (div_pos (zero_lt_one.trans_le (le_max_left 1 B)) hq).trans_le hU
  have hy0 : 0 < y := hq.trans_le hy.1
  have hB' : B ≤ U * y := (le_max_right 1 B).trans (((div_le_iff₀ hq).mp hU).trans
    (mul_le_mul_of_nonneg_left hy.1 hU0.le))
  have hpow : y ^ 4 ≤ 1 := pow_le_one₀ hy0.le hy.2
  rw [dist_comm, dist_eq_norm, (emission_rescaled_moments hg hU0 hy0).1, ← mul_sub,
    norm_mul, Real.norm_of_nonneg (pow_nonneg hy0.le _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) hpow).trans_lt (hB _ hB')

#print axioms gamma_two_vertical_normSq
#print axioms emission_source_drop_density
#print axioms emission_recoil_identity
#print axioms emitted_frequency_density
#print axioms emission_frequency_pushforward
#print axioms normalized_drop_majorant
#print axioms source_drop_compact_majorant
#print axioms source_drop_joint_measurable
#print axioms normalized_drop_tendsto_bose
#print axioms bose_power_integral
#print axioms bose_drop_first_moment
#print axioms limiting_bose_moments_integrable
#print axioms normalized_drop_weighted_L1
#print axioms source_emission_integrable
#print axioms normalized_emission_moment_bound
#print axioms limiting_emission_moment_pos
#print axioms bose_drop_total_moment
#print axioms bose_drop_second_moment
#print axioms normalized_emission_moment_tendsto
#print axioms emission_rescaled_moments
#print axioms emission_scaled_variation_bound
#print axioms emission_scaled_first_moment_uniform

end SixBirdsBH.Replica.Gravitational
