import SixBirdsBH.Replica.Gravitational.TopologyReadout
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Dominated interchange of ensemble expectation with single-variable, bivariate,
and arbitrary-order independent-variable mixed replica derivatives on the
conditioned Marolf–Maxfield topology law and its Gaussian Wishart representation. -/
noncomputable section
open scoped BigOperators ENNReal Matrix NNReal Topology ComplexOrder Matrix.Norms.L2Operator
open Filter MeasureTheory ProbabilityTheory Set SixBirdsQGGR

namespace SixBirdsBH.Replica.Gravitational

/-! ### 1. Scalar spectral derivative kernels -/

/-- Nonnegative-part spectral derivative kernel `max(x, 0)^n * (log max(x, 0))^k`.
Agrees with `x^n * (log x)^k` on `[0, ∞)` and vanishes identically on `(-∞, 0]` for `n > 0`. -/
def spectralLogFn (k : ℕ) (n x : ℝ) : ℝ :=
  (max x 0) ^ n * (Real.log (max x 0)) ^ k

private theorem spectralLogFn_of_nonpos (k : ℕ) {n x : ℝ} (hn : 0 < n) (hx : x ≤ 0) :
    spectralLogFn k n x = 0 := by
  unfold spectralLogFn
  rw [max_eq_right hx, Real.zero_rpow hn.ne', zero_mul]

private theorem spectralLogFn_of_nonneg (k : ℕ) (n : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    spectralLogFn k n x = x ^ n * (Real.log x) ^ k := by
  unfold spectralLogFn
  rw [max_eq_left hx]

/-- Uniform deterministic bound `|x^n (log x)^k| ≤ (k / (e * δ))^k` for all
`x ∈ [0, 1]`, `n ≥ δ > 0`, and `k : ℕ`. -/
theorem abs_spectralLogFn_le (k : ℕ) {δ n x : ℝ} (hδ : 0 < δ) (hn : δ ≤ n)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |spectralLogFn k n x| ≤ ((k : ℝ) / (Real.exp 1 * δ)) ^ k := by
  have hnpos : 0 < n := lt_of_lt_of_le hδ hn
  rw [spectralLogFn_of_nonneg k n hx0]
  cases k with
  | zero =>
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_div]
    rw [abs_of_nonneg (Real.rpow_nonneg hx0 n)]
    exact Real.rpow_le_one hx0 hx1 hnpos.le
  | succ m =>
    set k' : ℕ := m + 1
    have hkpos : (0 : ℝ) < (k' : ℝ) := by positivity
    rcases eq_or_lt_of_le hx0 with rfl | hxpos
    · rw [Real.zero_rpow hnpos.ne', zero_mul, abs_zero]
      positivity
    · have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos hxpos.le hx1
      have hneglog_nonneg : 0 ≤ -Real.log x := neg_nonneg.mpr hlog_nonpos
      have hxn_le : x ^ n ≤ x ^ δ := Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hn
      have hu : (δ / (k' : ℝ)) * (-Real.log x) ≤
          Real.exp ((δ / (k' : ℝ)) * (-Real.log x) - 1) := by
        have h := Real.add_one_le_exp ((δ / (k' : ℝ)) * (-Real.log x) - 1)
        linarith
      have hpow : ((δ / (k' : ℝ)) * (-Real.log x)) ^ k' ≤
          (Real.exp ((δ / (k' : ℝ)) * (-Real.log x) - 1)) ^ k' :=
        pow_le_pow_left₀ (mul_nonneg (div_nonneg hδ.le hkpos.le) hneglog_nonneg) hu k'
      have hexp_pow : (Real.exp ((δ / (k' : ℝ)) * (-Real.log x) - 1)) ^ k' =
          (Real.exp 1)⁻¹ ^ k' * x ^ (-δ) := by
        rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hxpos, ← Real.exp_neg,
          ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        have hk_ne : (k' : ℝ) ≠ 0 := hkpos.ne'
        field_simp [hk_ne]
        ring
      rw [hexp_pow] at hpow
      have hxd_pos : 0 < x ^ δ := Real.rpow_pos_of_pos hxpos δ
      have hxd_mul : x ^ δ * x ^ (-δ) = 1 := by
        rw [← Real.rpow_add hxpos, add_neg_cancel, Real.rpow_zero]
      have h1 : x ^ δ * ((δ / (k' : ℝ)) ^ k' * (-Real.log x) ^ k') ≤
          x ^ δ * ((Real.exp 1)⁻¹ ^ k' * x ^ (-δ)) := by
        rw [mul_pow] at hpow
        exact mul_le_mul_of_nonneg_left hpow hxd_pos.le
      have h2 : x ^ δ * (-Real.log x) ^ k' ≤ ((k' : ℝ) / (Real.exp 1 * δ)) ^ k' := by
        have hratio_pos : 0 < (δ / (k' : ℝ)) ^ k' := by positivity
        have h1' : (δ / (k' : ℝ)) ^ k' * (x ^ δ * (-Real.log x) ^ k') ≤
            (Real.exp 1)⁻¹ ^ k' := by
          calc
            (δ / (k' : ℝ)) ^ k' * (x ^ δ * (-Real.log x) ^ k')
                = x ^ δ * ((δ / (k' : ℝ)) ^ k' * (-Real.log x) ^ k') := by ring
            _ ≤ x ^ δ * ((Real.exp 1)⁻¹ ^ k' * x ^ (-δ)) := h1
            _ = (Real.exp 1)⁻¹ ^ k' * (x ^ δ * x ^ (-δ)) := by ring
            _ = (Real.exp 1)⁻¹ ^ k' := by rw [hxd_mul, mul_one]
        calc
          x ^ δ * (-Real.log x) ^ k'
              = ((δ / (k' : ℝ)) ^ k')⁻¹ *
                  ((δ / (k' : ℝ)) ^ k' * (x ^ δ * (-Real.log x) ^ k')) := by
                rw [← mul_assoc, inv_mul_cancel₀ hratio_pos.ne', one_mul]
          _ ≤ ((δ / (k' : ℝ)) ^ k')⁻¹ * (Real.exp 1)⁻¹ ^ k' :=
                mul_le_mul_of_nonneg_left h1' (inv_nonneg.mpr hratio_pos.le)
          _ = ((k' : ℝ) / (Real.exp 1 * δ)) ^ k' := by
                rw [← inv_pow, ← mul_pow]
                congr 1
                have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
                field_simp [hδ.ne', hkpos.ne', he_ne]
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hxpos.le n), abs_pow,
        abs_of_nonpos hlog_nonpos]
      exact (mul_le_mul_of_nonneg_right hxn_le (pow_nonneg hneglog_nonneg k')).trans h2

private theorem continuous_spectralLogFn (k : ℕ) {n : ℝ} (hn : 0 < n) :
    Continuous (spectralLogFn k n) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · have hev : spectralLogFn k n =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hxneg] with y hy
      exact spectralLogFn_of_nonpos k hn hy.le
    exact continuousAt_const.congr hev.symm
  · rw [ContinuousAt, spectralLogFn_of_nonpos k hn le_rfl]
    let C : ℝ := ((k : ℝ) / (Real.exp 1 * (n / 2))) ^ k
    have hhalf : 0 < n / 2 := half_pos hn
    have hbound : ∀ᶠ y in 𝓝 (0 : ℝ), ‖spectralLogFn k n y‖ ≤ C * (max y 0) ^ (n / 2) := by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
      rw [Real.norm_eq_abs]
      by_cases hy0 : y ≤ 0
      · rw [spectralLogFn_of_nonpos k hn hy0, abs_zero, max_eq_right hy0,
          Real.zero_rpow hhalf.ne', mul_zero]
      · push_neg at hy0
        have hsplit : spectralLogFn k n y =
            spectralLogFn k (n / 2) y * (max y 0) ^ (n / 2) := by
          rw [spectralLogFn_of_nonneg k n hy0.le, spectralLogFn_of_nonneg k (n / 2) hy0.le,
            max_eq_left hy0.le]
          have hr : y ^ n = y ^ (n / 2) * y ^ (n / 2) := by
            rw [← Real.rpow_add hy0, add_halves]
          rw [hr]
          ring
        rw [hsplit, abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_max_right y 0) (n / 2))]
        exact mul_le_mul_of_nonneg_right
          (abs_spectralLogFn_le k hhalf le_rfl hy0.le hy.le)
          (Real.rpow_nonneg (le_max_right y 0) (n / 2))
    have htend : Tendsto (fun y : ℝ => C * (max y 0) ^ (n / 2)) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun y : ℝ => C * (max y 0) ^ (n / 2)) :=
        continuous_const.mul ((Real.continuous_rpow_const hhalf.le).comp
          (continuous_id.max continuous_const))
      simpa [Real.zero_rpow hhalf.ne'] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    exact squeeze_zero_norm' hbound htend
  · have hev : spectralLogFn k n =ᶠ[𝓝 x] fun y => y ^ n * (Real.log y) ^ k := by
      filter_upwards [Ioi_mem_nhds hxpos] with y hy
      exact spectralLogFn_of_nonneg k n hy.le
    have hc : ContinuousAt (fun y : ℝ => y ^ n * (Real.log y) ^ k) x :=
      ((Real.continuous_rpow_const hn.le).continuousAt).mul
        ((Real.continuousAt_log hxpos.ne').pow k)
    exact hc.congr hev.symm

private theorem hasDerivAt_spectralLogFn (k : ℕ) {n x : ℝ} (hn : 0 < n) (hx : 0 ≤ x) :
    HasDerivAt (fun t : ℝ => spectralLogFn k t x) (spectralLogFn (k + 1) n x) n := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · have hev : (fun t : ℝ => spectralLogFn k t 0) =ᶠ[𝓝 n] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hn] with t ht
      exact spectralLogFn_of_nonpos k ht le_rfl
    rw [spectralLogFn_of_nonpos (k + 1) hn le_rfl]
    exact (hasDerivAt_const n (0 : ℝ)).congr_of_eventuallyEq hev
  · have heq : (fun t : ℝ => spectralLogFn k t x) = fun t => x ^ t * (Real.log x) ^ k :=
      funext fun t => spectralLogFn_of_nonneg k t hx
    rw [heq, spectralLogFn_of_nonneg (k + 1) n hx]
    have h1 : HasDerivAt (fun t : ℝ => x ^ t) (x ^ n * Real.log x) n := by
      simpa [mul_comm] using (hasDerivAt_id n).const_rpow hxpos
    have h2 := h1.mul_const ((Real.log x) ^ k)
    convert h2 using 1
    rw [pow_succ']
    ring

/-! ### 2. Matrix spectral derivative moments and uniform density bounds -/

/-- Matrix observable corresponding to the `k`-th replica derivative of `Tr(M^n)` on PSD matrices. -/
def spectralLogMoment {J : Type*} [Fintype J] [DecidableEq J]
    (k : ℕ) (n : ℝ) (M : Matrix J J ℂ) : ℝ :=
  (Matrix.trace (cfc (spectralLogFn k n) M)).re

local instance interchangeMatrixMeasurable {J : Type*} : MeasurableSpace (Matrix J J ℂ) :=
  inferInstanceAs (MeasurableSpace (J → J → ℂ))

private theorem cfc_continuous_measurable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {f : ℝ → ℝ} (hf : Continuous f) : Measurable (fun M : Matrix J J ℂ => cfc f M) := by
  haveI : BorelSpace (Matrix J J ℂ) := inferInstanceAs (BorelSpace (J → J → ℂ))
  let hermitian : Set (Matrix J J ℂ) := {M | IsSelfAdjoint M}
  have hh : IsClosed hermitian := isClosed_eq continuous_star continuous_id
  let ball (j : ℕ) : Set (Matrix J J ℂ) := hermitian ∩ {M | ‖M‖ ≤ (j : ℝ)}
  have hb (j : ℕ) : IsClosed (ball j) := hh.inter (isClosed_le continuous_norm continuous_const)
  let g : Matrix J J ℂ → Matrix J J ℂ := fun M => cfc f M
  have hc (j : ℕ) : ContinuousOn g (ball j) := by
    letI : CStarAlgebra (Matrix J J ℂ) := {}
    letI : IsometricContinuousFunctionalCalculus ℝ (Matrix J J ℂ) IsSelfAdjoint :=
      IsSelfAdjoint.instIsometricContinuousFunctionalCalculus
    apply (continuousOn_cfc (Matrix J J ℂ) (p := IsSelfAdjoint)
      (s := Icc (-(j : ℝ)) (j : ℝ)) isCompact_Icc f hf.continuousOn).mono
    intro M hM
    refine ⟨hM.1, fun t ht => abs_le.mp ?_⟩
    exact (spectrum.norm_le_norm_of_mem ht).trans hM.2
  intro s hs
  have hbpre (j : ℕ) : MeasurableSet (g ⁻¹' s ∩ ball j) := by
    let e : ball j → Matrix J J ℂ := Subtype.val
    have hp : MeasurableSet ((g ∘ e) ⁻¹' s) :=
      (continuousOn_iff_continuous_restrict.mp (hc j)).measurable hs
    have hi := (MeasurableEmbedding.subtype_coe (hb j).measurableSet).measurableSet_image' hp
    convert hi using 1
    ext M
    simp [e, and_comm]
  have hcover : g ⁻¹' s ∩ hermitian = ⋃ j, (g ⁻¹' s ∩ ball j) := by
    ext M
    simp only [mem_inter_iff, mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨hg, hM⟩
      obtain ⟨j, hj⟩ := exists_nat_ge ‖M‖
      exact ⟨j, hg, hM, hj⟩
    · rintro ⟨j, hg, hM, _⟩
      exact ⟨hg, hM⟩
  have hHerm : MeasurableSet (g ⁻¹' s ∩ hermitian) :=
    hcover ▸ MeasurableSet.iUnion hbpre
  by_cases h0 : (0 : Matrix J J ℂ) ∈ s
  · have he : g ⁻¹' s = (g ⁻¹' s ∩ hermitian) ∪ hermitianᶜ := by
      ext M
      by_cases hM : IsSelfAdjoint M
      · simp [hermitian, hM]
      · simp [hermitian, hM, g, cfc_apply_of_not_predicate M hM, h0]
    exact he ▸ hHerm.union hh.measurableSet.compl
  · have he : g ⁻¹' s = g ⁻¹' s ∩ hermitian := by
      ext M
      by_cases hM : IsSelfAdjoint M
      · simp [hermitian, hM]
      · simp [hermitian, hM, g, cfc_apply_of_not_predicate M hM, h0]
    exact he ▸ hHerm

private theorem trace_re_measurable {J : Type*} [Fintype J] :
    Measurable (fun M : Matrix J J ℂ => M.trace.re) :=
  Complex.continuous_re.measurable.comp
    (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).comp (measurable_pi_apply i))

theorem measurable_spectralLogMoment {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (k : ℕ) {n : ℝ} (hn : 0 < n) :
    Measurable (spectralLogMoment (J := J) k n) :=
  trace_re_measurable.comp (cfc_continuous_measurable (continuous_spectralLogFn k hn))

theorem measurable_powerMoment {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {n : ℝ} (hn : 0 < n) :
    Measurable (powerMoment (ι := J) n) :=
  trace_re_measurable.comp (cfc_continuous_measurable (Real.continuous_rpow_const hn.le))

theorem measurable_vonNeumannEntropy {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] :
    Measurable (vonNeumannEntropy (ι := J)) :=
  (trace_re_measurable.comp (cfc_continuous_measurable Real.continuous_mul_log)).neg

theorem spectralLogMoment_spectral {J : Type*} [Fintype J] [DecidableEq J]
    (k : ℕ) (n : ℝ) (A : Matrix J J ℂ) (hA : A.IsHermitian) :
    spectralLogMoment k n A = ∑ i, spectralLogFn k n (hA.eigenvalues i) := by
  rw [spectralLogMoment, hA.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  simp [Complex.re_sum]

theorem spectralLogMoment_zero_eq_powerMoment {J : Type*} [Fintype J] [DecidableEq J]
    (ρ : Density J) (n : ℝ) :
    spectralLogMoment 0 n ρ.matrix = powerMoment n ρ.matrix := by
  rw [spectralLogMoment_spectral 0 n ρ.matrix ρ.positive.isHermitian,
    powerMoment_spectral n ρ.matrix ρ.positive.isHermitian]
  apply Finset.sum_congr rfl
  intro i _
  rw [spectralLogFn_of_nonneg 0 n (ρ.positive.eigenvalues_nonneg i), pow_zero, mul_one]

theorem spectralLogMoment_one_one_eq_neg_entropy {J : Type*} [Fintype J] [DecidableEq J]
    (ρ : Density J) :
    spectralLogMoment 1 1 ρ.matrix = -vonNeumannEntropy ρ.matrix := by
  rw [spectralLogMoment_spectral 1 1 ρ.matrix ρ.positive.isHermitian,
    vonNeumannEntropy_hermitian ρ.matrix ρ.positive.isHermitian, neg_neg]
  apply Finset.sum_congr rfl
  intro i _
  rw [spectralLogFn_of_nonneg 1 1 (ρ.positive.eigenvalues_nonneg i), Real.rpow_one, pow_one]

private theorem density_eigenvalue_le_one {J : Type*} [Fintype J] [DecidableEq J]
    (ρ : Density J) (i : J) :
    ρ.positive.isHermitian.eigenvalues i ≤ 1 := by
  have hsum := density_eigenvalues_sum_one ρ
  have hle := Finset.single_le_sum (f := fun j => ρ.positive.isHermitian.eigenvalues j)
    (fun j _ => ρ.positive.eigenvalues_nonneg j) (Finset.mem_univ i)
  linarith

/-- Uniform deterministic bound on every spectral derivative order of any density matrix
on `J`, independent of the state. -/
theorem abs_spectralLogMoment_le {J : Type*} [Fintype J] [DecidableEq J]
    (ρ : Density J) (k : ℕ) {δ n : ℝ} (hδ : 0 < δ) (hn : δ ≤ n) :
    |spectralLogMoment k n ρ.matrix| ≤
      (Fintype.card J : ℝ) * ((k : ℝ) / (Real.exp 1 * δ)) ^ k := by
  rw [spectralLogMoment_spectral k n ρ.matrix ρ.positive.isHermitian]
  calc
    |∑ i : J, spectralLogFn k n (ρ.positive.isHermitian.eigenvalues i)|
        ≤ ∑ i : J, |spectralLogFn k n (ρ.positive.isHermitian.eigenvalues i)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : J, ((k : ℝ) / (Real.exp 1 * δ)) ^ k := by
          apply Finset.sum_le_sum
          intro i _
          exact abs_spectralLogFn_le k hδ hn (ρ.positive.eigenvalues_nonneg i)
            (density_eigenvalue_le_one ρ i)
    _ = (Fintype.card J : ℝ) * ((k : ℝ) / (Real.exp 1 * δ)) ^ k := by
          simp [Finset.sum_const, nsmul_eq_mul]

theorem abs_powerMoment_le {J : Type*} [Fintype J] [DecidableEq J]
    (ρ : Density J) {n : ℝ} (hn : 0 < n) :
    |powerMoment n ρ.matrix| ≤ (Fintype.card J : ℝ) := by
  rw [← spectralLogMoment_zero_eq_powerMoment ρ n]
  simpa using abs_spectralLogMoment_le ρ 0 hn le_rfl

theorem abs_vonNeumannEntropy_le {J : Type*} [Fintype J] [DecidableEq J]
    (ρ : Density J) :
    |vonNeumannEntropy ρ.matrix| ≤ (Fintype.card J : ℝ) / Real.exp 1 := by
  have h := abs_spectralLogMoment_le ρ 1 (δ := 1) (n := 1) zero_lt_one le_rfl
  rw [spectralLogMoment_one_one_eq_neg_entropy, abs_neg] at h
  simpa [div_eq_mul_inv] using h

/-- Uniform lower bound `Tr(ρ^n) ≥ |J|^{-2}` on `n ∈ (0, 2]` for every density matrix on `J`. -/
theorem density_powerMoment_ge_inv_card_sq {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (ρ : Density J) {n : ℝ} (hn0 : 0 < n) (hn2 : n ≤ 2) :
    ((Fintype.card J : ℝ) ^ 2)⁻¹ ≤ powerMoment n ρ.matrix := by
  have hcard_pos : (0 : ℝ) < (Fintype.card J : ℝ) := by positivity
  have hex : ∃ i : J, ((Fintype.card J : ℝ))⁻¹ ≤ ρ.positive.isHermitian.eigenvalues i := by
    by_contra! h
    have hlt : ∑ i : J, ρ.positive.isHermitian.eigenvalues i <
        ∑ _i : J, ((Fintype.card J : ℝ))⁻¹ :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
    rw [density_eigenvalues_sum_one ρ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hcard_pos.ne'] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨i, hi⟩ := hex
  have hinv_pos : 0 < ((Fintype.card J : ℝ))⁻¹ := inv_pos.mpr hcard_pos
  have hinv_le1 : ((Fintype.card J : ℝ))⁻¹ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
    exact inv_le_one_of_one_le₀ h1
  rw [powerMoment_spectral n ρ.matrix ρ.positive.isHermitian]
  calc
    ((Fintype.card J : ℝ) ^ 2)⁻¹ = (((Fintype.card J : ℝ))⁻¹) ^ (2 : ℝ) := by
      rw [Real.rpow_two, inv_pow]
    _ ≤ (((Fintype.card J : ℝ))⁻¹) ^ n :=
      Real.rpow_le_rpow_of_exponent_ge hinv_pos hinv_le1 hn2
    _ ≤ (ρ.positive.isHermitian.eigenvalues i) ^ n :=
      Real.rpow_le_rpow hinv_pos.le hi hn0.le
    _ ≤ ∑ j : J, (ρ.positive.isHermitian.eigenvalues j) ^ n :=
      Finset.single_le_sum (fun j _ => Real.rpow_nonneg (ρ.positive.eigenvalues_nonneg j) n)
        (Finset.mem_univ i)

theorem hasDerivAt_spectralLogMoment {J : Type*} [Fintype J] [DecidableEq J]
    (ρ : Density J) (k : ℕ) {n : ℝ} (hn : 0 < n) :
    HasDerivAt (fun t : ℝ => spectralLogMoment k t ρ.matrix)
      (spectralLogMoment (k + 1) n ρ.matrix) n := by
  have heq : (fun t : ℝ => spectralLogMoment k t ρ.matrix) =
      fun t => ∑ i : J, spectralLogFn k t (ρ.positive.isHermitian.eigenvalues i) :=
    funext fun t => spectralLogMoment_spectral k t ρ.matrix ρ.positive.isHermitian
  rw [heq, spectralLogMoment_spectral (k + 1) n ρ.matrix ρ.positive.isHermitian]
  have h := HasDerivAt.sum (u := Finset.univ) fun i _ =>
    hasDerivAt_spectralLogFn k hn (ρ.positive.eigenvalues_nonneg i)
  convert h using 1
  ext t
  simp only [Finset.sum_apply]

theorem iteratedDeriv_powerMoment {J : Type*} [Fintype J] [DecidableEq J]
    (ρ : Density J) (k : ℕ) {n : ℝ} (hn : 0 < n) :
    iteratedDeriv k (fun t : ℝ => powerMoment t ρ.matrix) n =
      spectralLogMoment k n ρ.matrix := by
  induction k generalizing n with
  | zero =>
    rw [iteratedDeriv_zero, spectralLogMoment_zero_eq_powerMoment]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun t : ℝ => powerMoment t ρ.matrix) =ᶠ[𝓝 n]
        fun t => spectralLogMoment m t ρ.matrix := by
      filter_upwards [Ioi_mem_nhds hn] with t ht
      exact ih ht
    exact ((hasDerivAt_spectralLogMoment ρ m hn).congr_of_eventuallyEq hev).deriv

/-! ### 3. General dominated differentiation under probability expectations -/

section GeneralInterchange

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J] [Nonempty J]

/-- Differentiating `n ↦ ∫ ω, w ω * spectralLogMoment k n (ρ ω) ∂μ` under the integral
for any bounded measurable weight `w` and a.e.-density matrix map `ρ`. -/
theorem hasDerivAt_integral_mul_spectralLogMoment {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ : Ω → Matrix J J ℂ} (hρ_meas : Measurable ρ)
    (hρ_dens : ∀ᵐ ω ∂μ, ∃ D : Density J, ρ ω = D.matrix)
    {w : Ω → ℝ} (hw_meas : Measurable w) {C : ℝ} (hw_bound : ∀ᵐ ω ∂μ, |w ω| ≤ C)
    (k : ℕ) {n₀ : ℝ} (hn₀ : 0 < n₀) :
    Integrable (fun ω => w ω * spectralLogMoment (k + 1) n₀ (ρ ω)) μ ∧
    HasDerivAt (fun n : ℝ => ∫ ω, w ω * spectralLogMoment k n (ρ ω) ∂μ)
      (∫ ω, w ω * spectralLogMoment (k + 1) n₀ (ρ ω) ∂μ) n₀ := by
  let δ : ℝ := n₀ / 2
  have hδ : 0 < δ := half_pos hn₀
  let s : Set ℝ := Ioi δ
  have hs : s ∈ 𝓝 n₀ := Ioi_mem_nhds (half_lt_self hn₀)
  let B₀ : ℝ := |C| * ((Fintype.card J : ℝ) * ((k : ℝ) / (Real.exp 1 * δ)) ^ k)
  let B₁ : ℝ := |C| * ((Fintype.card J : ℝ) * (((k + 1 : ℕ) : ℝ) / (Real.exp 1 * δ)) ^ (k + 1))
  have hF_meas : ∀ᶠ n in 𝓝 n₀,
      AEStronglyMeasurable (fun ω => w ω * spectralLogMoment k n (ρ ω)) μ := by
    filter_upwards [Ioi_mem_nhds hn₀] with n hn
    exact (hw_meas.mul ((measurable_spectralLogMoment k hn).comp hρ_meas)).aestronglyMeasurable
  have hF_int : Integrable (fun ω => w ω * spectralLogMoment k n₀ (ρ ω)) μ := by
    refine Integrable.mono' (integrable_const B₀)
      (hw_meas.mul ((measurable_spectralLogMoment k hn₀).comp hρ_meas)).aestronglyMeasurable ?_
    filter_upwards [hw_bound, hρ_dens] with ω hw ⟨D, hD⟩
    rw [Real.norm_eq_abs, abs_mul, hD]
    exact mul_le_mul (hw.trans (le_abs_self C))
      (abs_spectralLogMoment_le D k hδ (half_lt_self hn₀).le) (abs_nonneg _) (abs_nonneg C)
  have hF'_meas : AEStronglyMeasurable
      (fun ω => w ω * spectralLogMoment (k + 1) n₀ (ρ ω)) μ :=
    (hw_meas.mul ((measurable_spectralLogMoment (k + 1) hn₀).comp hρ_meas)).aestronglyMeasurable
  have h_bound : ∀ᵐ ω ∂μ, ∀ n ∈ s,
      ‖w ω * spectralLogMoment (k + 1) n (ρ ω)‖ ≤ B₁ := by
    filter_upwards [hw_bound, hρ_dens] with ω hw ⟨D, hD⟩ n hn
    rw [Real.norm_eq_abs, abs_mul, hD]
    exact mul_le_mul (hw.trans (le_abs_self C))
      (abs_spectralLogMoment_le D (k + 1) hδ (le_of_lt hn)) (abs_nonneg _) (abs_nonneg C)
  have h_diff : ∀ᵐ ω ∂μ, ∀ n ∈ s,
      HasDerivAt (fun t : ℝ => w ω * spectralLogMoment k t (ρ ω))
        (w ω * spectralLogMoment (k + 1) n (ρ ω)) n := by
    filter_upwards [hρ_dens] with ω ⟨D, hD⟩ n hn
    rw [hD]
    exact (hasDerivAt_spectralLogMoment D k (hδ.trans hn)).const_mul (w ω)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound (integrable_const B₁) h_diff

theorem hasDerivAt_integral_mul_powerMoment_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ : Ω → Matrix J J ℂ} (hρ_meas : Measurable ρ)
    (hρ_dens : ∀ᵐ ω ∂μ, ∃ D : Density J, ρ ω = D.matrix)
    {w : Ω → ℝ} (hw_meas : Measurable w) {C : ℝ} (hw_bound : ∀ᵐ ω ∂μ, |w ω| ≤ C) :
    HasDerivAt (fun n : ℝ => ∫ ω, w ω * powerMoment n (ρ ω) ∂μ)
      (-∫ ω, w ω * vonNeumannEntropy (ρ ω) ∂μ) 1 := by
  have h := (hasDerivAt_integral_mul_spectralLogMoment hρ_meas hρ_dens hw_meas hw_bound
    0 zero_lt_one).2
  have hev : (fun n : ℝ => ∫ ω, w ω * powerMoment n (ρ ω) ∂μ) =ᶠ[𝓝 (1 : ℝ)]
      fun n => ∫ ω, w ω * spectralLogMoment 0 n (ρ ω) ∂μ := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with n _
    apply integral_congr_ae
    filter_upwards [hρ_dens] with ω ⟨D, hD⟩
    rw [hD, spectralLogMoment_zero_eq_powerMoment]
  have hval : (∫ ω, w ω * spectralLogMoment 1 1 (ρ ω) ∂μ) =
      -∫ ω, w ω * vonNeumannEntropy (ρ ω) ∂μ := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hρ_dens] with ω ⟨D, hD⟩
    rw [hD, spectralLogMoment_one_one_eq_neg_entropy]
    ring
  rw [← hval]
  exact h.congr_of_eventuallyEq hev

theorem iteratedDeriv_integral_mul_powerMoment {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ : Ω → Matrix J J ℂ} (hρ_meas : Measurable ρ)
    (hρ_dens : ∀ᵐ ω ∂μ, ∃ D : Density J, ρ ω = D.matrix)
    {w : Ω → ℝ} (hw_meas : Measurable w) {C : ℝ} (hw_bound : ∀ᵐ ω ∂μ, |w ω| ≤ C)
    (k : ℕ) {n₀ : ℝ} (hn₀ : 0 < n₀) :
    iteratedDeriv k (fun n : ℝ => ∫ ω, w ω * powerMoment n (ρ ω) ∂μ) n₀ =
      ∫ ω, w ω * spectralLogMoment k n₀ (ρ ω) ∂μ := by
  induction k generalizing n₀ with
  | zero =>
    rw [iteratedDeriv_zero]
    apply integral_congr_ae
    filter_upwards [hρ_dens] with ω ⟨D, hD⟩
    rw [hD, spectralLogMoment_zero_eq_powerMoment]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun n : ℝ => ∫ ω, w ω * powerMoment n (ρ ω) ∂μ) =ᶠ[𝓝 n₀]
        fun n => ∫ ω, w ω * spectralLogMoment m n (ρ ω) ∂μ := by
      filter_upwards [Ioi_mem_nhds hn₀] with n hn
      exact ih hn
    have hd := (hasDerivAt_integral_mul_spectralLogMoment hρ_meas hρ_dens hw_meas hw_bound
      m hn₀).2
    exact (hd.congr_of_eventuallyEq hev).deriv

/-- Ensemble quenched log-moment derivative interchange at `n = 1` using the uniform
spectral floor `Tr(ρ^n) ≥ |J|^{-2}` on `[1/2, 2]`. -/
theorem hasDerivAt_integral_log_powerMoment_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ : Ω → Matrix J J ℂ} (hρ_meas : Measurable ρ)
    (hρ_dens : ∀ᵐ ω ∂μ, ∃ D : Density J, ρ ω = D.matrix) :
    HasDerivAt (fun n : ℝ => ∫ ω, Real.log (powerMoment n (ρ ω)) ∂μ)
      (-∫ ω, vonNeumannEntropy (ρ ω) ∂μ) 1 := by
  let s : Set ℝ := Ioo (1 / 2) 2
  have hs : s ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  let B : ℝ := 2 * (Fintype.card J : ℝ) ^ 3 / Real.exp 1
  have hF_meas : ∀ᶠ n in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun ω => Real.log (powerMoment n (ρ ω))) μ := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with n hn
    exact (Real.measurable_log.comp ((measurable_powerMoment hn).comp hρ_meas)).aestronglyMeasurable
  have hF_int : Integrable (fun ω => Real.log (powerMoment 1 (ρ ω))) μ := by
    have hzero : (fun ω => Real.log (powerMoment 1 (ρ ω))) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [hρ_dens] with ω ⟨D, hD⟩
      rw [hD, density_powerMoment_one, Real.log_one]
    exact (integrable_const (0 : ℝ)).congr hzero.symm
  have hF'_meas : AEStronglyMeasurable
      (fun ω => spectralLogMoment 1 1 (ρ ω) / powerMoment 1 (ρ ω)) μ :=
    (((measurable_spectralLogMoment 1 zero_lt_one).comp hρ_meas).div
      ((measurable_powerMoment zero_lt_one).comp hρ_meas)).aestronglyMeasurable
  have h_bound : ∀ᵐ ω ∂μ, ∀ n ∈ s,
      ‖spectralLogMoment 1 n (ρ ω) / powerMoment n (ρ ω)‖ ≤ B := by
    filter_upwards [hρ_dens] with ω ⟨D, hD⟩ n hn
    rw [hD, Real.norm_eq_abs, abs_div]
    have hnum : |spectralLogMoment 1 n D.matrix| ≤
        (Fintype.card J : ℝ) * (1 / (Real.exp 1 * (1 / 2))) := by
      simpa using abs_spectralLogMoment_le D 1 (δ := 1 / 2) (by norm_num) hn.1.le
    have hden_pos : 0 < powerMoment n D.matrix := powerMoment_pos n D
    have hden_lo : ((Fintype.card J : ℝ) ^ 2)⁻¹ ≤ powerMoment n D.matrix :=
      density_powerMoment_ge_inv_card_sq D (by linarith [hn.1]) hn.2.le
    rw [abs_of_pos hden_pos]
    have hdiv_le : |spectralLogMoment 1 n D.matrix| / powerMoment n D.matrix ≤
        ((Fintype.card J : ℝ) * (1 / (Real.exp 1 * (1 / 2)))) /
          ((Fintype.card J : ℝ) ^ 2)⁻¹ :=
      div_le_div₀ (by positivity) hnum (by positivity) hden_lo
    refine hdiv_le.trans_eq ?_
    have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hcard_ne : (Fintype.card J : ℝ) ≠ 0 := by positivity
    dsimp only [B]
    field_simp [he_ne, hcard_ne]
  have h_diff : ∀ᵐ ω ∂μ, ∀ n ∈ s,
      HasDerivAt (fun t : ℝ => Real.log (powerMoment t (ρ ω)))
        (spectralLogMoment 1 n (ρ ω) / powerMoment n (ρ ω)) n := by
    filter_upwards [hρ_dens] with ω ⟨D, hD⟩ n hn
    rw [hD]
    have hn_pos : 0 < n := by linarith [hn.1]
    have hpm : HasDerivAt (fun t : ℝ => powerMoment t D.matrix)
        (spectralLogMoment 1 n D.matrix) n := by
      have heq : (fun t : ℝ => powerMoment t D.matrix) = fun t => spectralLogMoment 0 t D.matrix :=
        funext fun t => (spectralLogMoment_zero_eq_powerMoment D t).symm
      rw [heq]
      exact hasDerivAt_spectralLogMoment D 0 hn_pos
    exact hpm.log (powerMoment_pos n D).ne'
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound (integrable_const B) h_diff).2
  have hval : (∫ ω, spectralLogMoment 1 1 (ρ ω) / powerMoment 1 (ρ ω) ∂μ) =
      -∫ ω, vonNeumannEntropy (ρ ω) ∂μ := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hρ_dens] with ω ⟨D, hD⟩
    rw [hD, spectralLogMoment_one_one_eq_neg_entropy, density_powerMoment_one, div_one]
  rwa [hval] at hmain

/-- Ensemble annealed log-moment derivative at `n = 1` equals `-∫ S(ρ) ∂μ`. -/
theorem hasDerivAt_log_integral_powerMoment_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ : Ω → Matrix J J ℂ} (hρ_meas : Measurable ρ)
    (hρ_dens : ∀ᵐ ω ∂μ, ∃ D : Density J, ρ ω = D.matrix) :
    HasDerivAt (fun n : ℝ => Real.log (∫ ω, powerMoment n (ρ ω) ∂μ))
      (-∫ ω, vonNeumannEntropy (ρ ω) ∂μ) 1 := by
  have h1 : HasDerivAt (fun n : ℝ => ∫ ω, powerMoment n (ρ ω) ∂μ)
      (-∫ ω, vonNeumannEntropy (ρ ω) ∂μ) 1 := by
    simpa only [one_mul] using hasDerivAt_integral_mul_powerMoment_one hρ_meas hρ_dens
      (w := fun _ => (1 : ℝ)) measurable_const (C := 1) (ae_of_all _ fun _ => by simp)
  have hone : (∫ ω, powerMoment 1 (ρ ω) ∂μ) = 1 := by
    have heq : (fun ω => powerMoment 1 (ρ ω)) =ᵐ[μ] fun _ => (1 : ℝ) := by
      filter_upwards [hρ_dens] with ω ⟨D, hD⟩
      rw [hD, density_powerMoment_one]
    rw [integral_congr_ae heq]
    simp
  have hlog := h1.log (by rw [hone]; norm_num)
  simpa only [hone, div_one] using hlog

/-! ### 4. Independent-variable multi-replica mixed partial derivatives -/

/-- Sequential first partial derivative operator evaluated at `(1, ..., 1)` across
`p` independent replica variables. -/
def evalPartialsAtOne : ∀ (p : ℕ), ((Fin p → ℝ) → ℝ) → ℝ
  | 0, F => F Fin.elim0
  | p + 1, F => deriv (fun t : ℝ => evalPartialsAtOne p (fun u => F (Fin.cons t u))) 1

/-- Inductive witness that every sequential single-variable differentiation at `1`
genuinely exists (`HasDerivAt`, not a `deriv` default value) and evaluates to `val`. -/
def HasPartialsAtOne : ∀ (p : ℕ), ((Fin p → ℝ) → ℝ) → ℝ → Prop
  | 0, F, val => F Fin.elim0 = val
  | p + 1, F, val =>
      (∀ᶠ t in 𝓝 (1 : ℝ), ∃ v, HasPartialsAtOne p (fun u => F (Fin.cons t u)) v) ∧
      HasDerivAt (fun t : ℝ => evalPartialsAtOne p (fun u => F (Fin.cons t u))) val 1

theorem HasPartialsAtOne.eval_eq :
    ∀ {p : ℕ} {F : (Fin p → ℝ) → ℝ} {val : ℝ},
      HasPartialsAtOne p F val → evalPartialsAtOne p F = val
  | 0, _, _, h => h
  | _ + 1, _, _, h => h.2.deriv

/-- Congruence of sequential partial derivatives at `(1, ..., 1)` for functions agreeing on
the positive orthant `(0, ∞)^p`. -/
theorem hasPartialsAtOne_congr_pos :
    ∀ {p : ℕ} {F₁ F₂ : (Fin p → ℝ) → ℝ} {val : ℝ},
      (∀ u : Fin p → ℝ, (∀ r, 0 < u r) → F₁ u = F₂ u) →
      (HasPartialsAtOne p F₁ val ↔ HasPartialsAtOne p F₂ val)
  | 0, F₁, F₂, val, h => by
    simp only [HasPartialsAtOne, h Fin.elim0 (fun r => Fin.elim0 r)]
  | p + 1, F₁, F₂, val, h => by
    have hev_eq : ∀ᶠ t in 𝓝 (1 : ℝ),
        (∀ u : Fin p → ℝ, (∀ r, 0 < u r) → F₁ (Fin.cons t u) = F₂ (Fin.cons t u)) := by
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht u hu
      exact h (Fin.cons t u) (Fin.cases ht hu)
    have hval_eq : (fun t : ℝ => evalPartialsAtOne p (fun u => F₁ (Fin.cons t u))) =ᶠ[𝓝 (1 : ℝ)]
        fun t : ℝ => evalPartialsAtOne p (fun u => F₂ (Fin.cons t u)) := by
      -- Inductively prove evalPartialsAtOne agrees on positive orthant too
      have hcongr_eval : ∀ (m : ℕ) (G₁ G₂ : (Fin m → ℝ) → ℝ),
          (∀ u : Fin m → ℝ, (∀ r, 0 < u r) → G₁ u = G₂ u) →
          evalPartialsAtOne m G₁ = evalPartialsAtOne m G₂ := by
        intro m
        induction m with
        | zero =>
          intro G₁ G₂ hG
          exact hG Fin.elim0 (fun r => Fin.elim0 r)
        | succ k ihk =>
          intro G₁ G₂ hG
          simp only [evalPartialsAtOne]
          apply Filter.EventuallyEq.deriv_eq
          filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs
          exact ihk _ _ (fun v hv => hG (Fin.cons s v) (Fin.cases hs hv))
      filter_upwards [hev_eq] with t ht
      exact hcongr_eval p _ _ ht
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2.congr_of_eventuallyEq hval_eq.symm⟩
      filter_upwards [h1, hev_eq] with t ⟨v, hv⟩ ht
      exact ⟨v, (hasPartialsAtOne_congr_pos ht).mp hv⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2.congr_of_eventuallyEq hval_eq⟩
      filter_upwards [h1, hev_eq] with t ⟨v, hv⟩ ht
      exact ⟨v, (hasPartialsAtOne_congr_pos ht).mpr hv⟩

/-- Independent-variable multi-replica differentiation for a single cut with arbitrary
bounded measurable multiplier `w`. -/
theorem hasPartialsAtOne_integral_prod_powerMoment {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ : Ω → Matrix J J ℂ} (hρ_meas : Measurable ρ)
    (hρ_dens : ∀ᵐ ω ∂μ, ∃ D : Density J, ρ ω = D.matrix) :
    ∀ (p : ℕ) {w : Ω → ℝ} (_hw_meas : Measurable w) {C : ℝ}
      (_hw_bound : ∀ᵐ ω ∂μ, |w ω| ≤ C),
      HasPartialsAtOne p
        (fun u : Fin p → ℝ => ∫ ω, w ω * (∏ r : Fin p, powerMoment (u r) (ρ ω)) ∂μ)
        ((-1 : ℝ) ^ p * ∫ ω, w ω * (vonNeumannEntropy (ρ ω)) ^ p ∂μ)
  | 0, w, _, _, _ => by
    simp [HasPartialsAtOne]
  | p + 1, w, hw_meas, C, hw_bound => by
    have hinner : ∀ t : ℝ, 0 < t →
        HasPartialsAtOne p
          (fun u : Fin p → ℝ =>
            ∫ ω, w ω * (∏ r : Fin (p + 1),
              powerMoment (Fin.cons (α := fun _ => ℝ) t u r) (ρ ω)) ∂μ)
          ((-1 : ℝ) ^ p *
            ∫ ω, (w ω * (vonNeumannEntropy (ρ ω)) ^ p) * powerMoment t (ρ ω) ∂μ) := by
      intro t ht
      let wt : Ω → ℝ := fun ω => w ω * powerMoment t (ρ ω)
      have hwt_meas : Measurable wt := hw_meas.mul ((measurable_powerMoment ht).comp hρ_meas)
      have hwt_bound : ∀ᵐ ω ∂μ, |wt ω| ≤ |C| * (Fintype.card J : ℝ) := by
        filter_upwards [hw_bound, hρ_dens] with ω hw ⟨D, hD⟩
        rw [abs_mul, hD]
        exact mul_le_mul (hw.trans (le_abs_self C)) (abs_powerMoment_le D ht)
          (abs_nonneg _) (abs_nonneg C)
      have hih := hasPartialsAtOne_integral_prod_powerMoment hρ_meas hρ_dens p hwt_meas hwt_bound
      have heq_fn : (fun u : Fin p → ℝ =>
          ∫ ω, w ω * (∏ r : Fin (p + 1),
            powerMoment (Fin.cons (α := fun _ => ℝ) t u r) (ρ ω)) ∂μ) =
          (fun u : Fin p → ℝ => ∫ ω, wt ω * (∏ r : Fin p, powerMoment (u r) (ρ ω)) ∂μ) := by
        funext u
        congr 1
        funext ω
        rw [Fin.prod_univ_succ]
        simp [wt, mul_assoc]
      have heq_val : (-1 : ℝ) ^ p * ∫ ω, wt ω * (vonNeumannEntropy (ρ ω)) ^ p ∂μ =
          (-1 : ℝ) ^ p * ∫ ω, (w ω * (vonNeumannEntropy (ρ ω)) ^ p) * powerMoment t (ρ ω) ∂μ := by
        congr 2
        funext ω
        dsimp only [wt]
        ring
      rw [heq_fn, ← heq_val]
      exact hih
    refine ⟨?_, ?_⟩
    · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
      exact ⟨_, hinner t ht⟩
    · have hev : (fun t : ℝ =>
          evalPartialsAtOne p (fun u =>
            ∫ ω, w ω * (∏ r : Fin (p + 1),
              powerMoment (Fin.cons (α := fun _ => ℝ) t u r) (ρ ω)) ∂μ)) =ᶠ[𝓝 1]
          fun t => (-1 : ℝ) ^ p *
            ∫ ω, (w ω * (vonNeumannEntropy (ρ ω)) ^ p) * powerMoment t (ρ ω) ∂μ := by
        filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
        exact (hinner t ht).eval_eq
      let w' : Ω → ℝ := fun ω => w ω * (vonNeumannEntropy (ρ ω)) ^ p
      have hw'_meas : Measurable w' :=
        hw_meas.mul ((measurable_vonNeumannEntropy.comp hρ_meas).pow_const p)
      have hw'_bound : ∀ᵐ ω ∂μ, |w' ω| ≤ |C| * ((Fintype.card J : ℝ) / Real.exp 1) ^ p := by
        filter_upwards [hw_bound, hρ_dens] with ω hw ⟨D, hD⟩
        rw [abs_mul, abs_pow, hD]
        exact mul_le_mul (hw.trans (le_abs_self C))
          (pow_le_pow_left₀ (abs_nonneg _) (abs_vonNeumannEntropy_le D) p)
          (pow_nonneg (abs_nonneg _) p) (abs_nonneg C)
      have hd := (hasDerivAt_integral_mul_powerMoment_one hρ_meas hρ_dens hw'_meas hw'_bound)
        |>.const_mul ((-1 : ℝ) ^ p)
      have hval : (-1 : ℝ) ^ p * (-∫ ω, w' ω * vonNeumannEntropy (ρ ω) ∂μ) =
          (-1 : ℝ) ^ (p + 1) * ∫ ω, w ω * (vonNeumannEntropy (ρ ω)) ^ (p + 1) ∂μ := by
        have hint : (∫ ω, w' ω * vonNeumannEntropy (ρ ω) ∂μ) =
            ∫ ω, w ω * (vonNeumannEntropy (ρ ω)) ^ (p + 1) ∂μ := by
          congr 1
          funext ω
          dsimp only [w']
          rw [pow_succ]
          ring
        rw [hint, pow_succ]
        ring
      rw [← hval]
      exact hd.congr_of_eventuallyEq hev

/-- Two-cut independent-variable mixed partial differentiation: differentiating `q`
independent replica variables on cut 2 and `p` independent replica variables on cut 1 at
`(1, ..., 1)` returns `(-1)^{p+q} E[S(ρ₁)^p S(ρ₂)^q]` with genuine `HasDerivAt` at every step. -/
theorem hasMixedPartialsAtOne_integral_two_cuts {J₁ J₂ : Type*}
    [Fintype J₁] [DecidableEq J₁] [Nonempty J₁]
    [Fintype J₂] [DecidableEq J₂] [Nonempty J₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ₁ : Ω → Matrix J₁ J₁ ℂ} (hρ₁_meas : Measurable ρ₁)
    (hρ₁_dens : ∀ᵐ ω ∂μ, ∃ D : Density J₁, ρ₁ ω = D.matrix)
    {ρ₂ : Ω → Matrix J₂ J₂ ℂ} (hρ₂_meas : Measurable ρ₂)
    (hρ₂_dens : ∀ᵐ ω ∂μ, ∃ D : Density J₂, ρ₂ ω = D.matrix)
    (p q : ℕ) :
    let F : (Fin p → ℝ) → (Fin q → ℝ) → ℝ := fun u v =>
      ∫ ω, (∏ r : Fin p, powerMoment (u r) (ρ₁ ω)) *
           (∏ s : Fin q, powerMoment (v s) (ρ₂ ω)) ∂μ
    (∀ u : Fin p → ℝ, (∀ r, 0 < u r) →
      HasPartialsAtOne q (fun v => F u v)
        ((-1 : ℝ) ^ q *
          ∫ ω, (∏ r : Fin p, powerMoment (u r) (ρ₁ ω)) *
               (vonNeumannEntropy (ρ₂ ω)) ^ q ∂μ)) ∧
    HasPartialsAtOne p (fun u => evalPartialsAtOne q (fun v => F u v))
      ((-1 : ℝ) ^ (p + q) *
        ∫ ω, (vonNeumannEntropy (ρ₁ ω)) ^ p * (vonNeumannEntropy (ρ₂ ω)) ^ q ∂μ) := by
  dsimp only
  have hinner : ∀ u : Fin p → ℝ, (∀ r, 0 < u r) →
      HasPartialsAtOne q
        (fun v => ∫ ω, (∏ r : Fin p, powerMoment (u r) (ρ₁ ω)) *
            (∏ s : Fin q, powerMoment (v s) (ρ₂ ω)) ∂μ)
        ((-1 : ℝ) ^ q *
          ∫ ω, (∏ r : Fin p, powerMoment (u r) (ρ₁ ω)) *
              (vonNeumannEntropy (ρ₂ ω)) ^ q ∂μ) := by
    intro u hu
    let wu : Ω → ℝ := fun ω => ∏ r : Fin p, powerMoment (u r) (ρ₁ ω)
    have hwu_meas : Measurable wu :=
      Finset.measurable_prod _ fun r _ => (measurable_powerMoment (hu r)).comp hρ₁_meas
    have hwu_bound : ∀ᵐ ω ∂μ, |wu ω| ≤ (Fintype.card J₁ : ℝ) ^ p := by
      filter_upwards [hρ₁_dens] with ω ⟨D₁, hD₁⟩
      rw [Finset.abs_prod]
      calc
        ∏ r : Fin p, |powerMoment (u r) (ρ₁ ω)|
            ≤ ∏ _r : Fin p, (Fintype.card J₁ : ℝ) := by
              apply Finset.prod_le_prod (fun r _ => abs_nonneg _)
              intro r _
              rw [hD₁]
              exact abs_powerMoment_le D₁ (hu r)
        _ = (Fintype.card J₁ : ℝ) ^ p := by simp
    exact hasPartialsAtOne_integral_prod_powerMoment hρ₂_meas hρ₂_dens q hwu_meas hwu_bound
  refine ⟨hinner, ?_⟩
  let w2 : Ω → ℝ := fun ω => (-1 : ℝ) ^ q * (vonNeumannEntropy (ρ₂ ω)) ^ q
  have hw2_meas : Measurable w2 :=
    measurable_const.mul ((measurable_vonNeumannEntropy.comp hρ₂_meas).pow_const q)
  have hw2_bound : ∀ᵐ ω ∂μ, |w2 ω| ≤ ((Fintype.card J₂ : ℝ) / Real.exp 1) ^ q := by
    filter_upwards [hρ₂_dens] with ω ⟨D₂, hD₂⟩
    dsimp only [w2]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, hD₂]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_vonNeumannEntropy_le D₂) q
  have houter := hasPartialsAtOne_integral_prod_powerMoment hρ₁_meas hρ₁_dens p hw2_meas hw2_bound
  have hval : (-1 : ℝ) ^ p * ∫ ω, w2 ω * (vonNeumannEntropy (ρ₁ ω)) ^ p ∂μ =
      (-1 : ℝ) ^ (p + q) *
        ∫ ω, (vonNeumannEntropy (ρ₁ ω)) ^ p * (vonNeumannEntropy (ρ₂ ω)) ^ q ∂μ := by
    have hmul : (fun ω => w2 ω * (vonNeumannEntropy (ρ₁ ω)) ^ p) =
        fun ω => (-1 : ℝ) ^ q *
          ((vonNeumannEntropy (ρ₁ ω)) ^ p * (vonNeumannEntropy (ρ₂ ω)) ^ q) := by
      funext ω
      dsimp only [w2]
      ring
    rw [hmul, integral_const_mul, ← mul_assoc, ← pow_add]
  rw [← hval]
  refine (hasPartialsAtOne_congr_pos ?_).mpr houter
  intro u hu
  rw [(hinner u hu).eval_eq, ← integral_const_mul]
  congr 1
  funext ω
  dsimp only [w2]
  ring

end GeneralInterchange

/-! ### 5. Conditioned genus-cutoff Marolf–Maxfield law instantiation -/

section MMInterchange

variable {I A B L : Type*} [Fintype I] [Fintype A] [Fintype B] [Fintype L]
  [Nonempty A] [Nonempty B] [Nonempty L]
  [DecidableEq A] [DecidableEq B]
  [MeasurableSpace L] [MeasurableSingletonClass L]

/-- The conditioned genus-cutoff Marolf–Maxfield Gram law at positive sector `d` paired
with the independent uniform preparation label. -/
def mmConditionedNestedLaw (G d : ℕ) (S₀ : ℝ) : Measure (Matrix I I ℂ × L) :=
  ((ProbabilityTheory.cond (mmTopologyLaw (I := I) (mmCutoffRate (Fintype.card I) S₀ G))
    ({d} ×ˢ Set.univ)).map Prod.snd).prod ((PMF.uniformOfFintype L).toMeasure)

private instance instIsProbabilityMeasure_mmConditionedNestedLaw (G d : ℕ) (S₀ : ℝ) :
    IsProbabilityMeasure (mmConditionedNestedLaw (I := I) (L := L) G d S₀) := by
  unfold mmConditionedNestedLaw
  rw [mm_conditioned_wishart (mmCutoffRate_pos (Fintype.card I) S₀ G)]
  haveI : IsProbabilityMeasure (eowWishart (I := I) d) :=
    Measure.isProbabilityMeasure_map (eowFullGram_measurable d).aemeasurable
  haveI : IsProbabilityMeasure ((PMF.uniformOfFintype L).toMeasure) :=
    PMF.toMeasure.isProbabilityMeasure _
  infer_instance

omit [Fintype I] [Nonempty A] [Nonempty B] [Nonempty L]
  [DecidableEq A] [DecidableEq B] in
theorem eowNestedMatrices_measurable (blocks : L × (A × B) ↪ I) :
    Measurable (eowNestedMatrices blocks) := by
  have hblock (label : L) : Measurable fun M : Matrix I I ℂ =>
      eowNormalizedGramBlock blocks M label := by
    have hentry (i j : A × B) : Measurable fun M : Matrix I I ℂ =>
        M (blocks (label, i)) (blocks (label, j)) :=
      (measurable_pi_apply _).comp (measurable_pi_apply _)
    have htrace : Measurable fun M : Matrix I I ℂ => (eowGramBlock blocks M label).trace.re := by
      change Measurable fun M : Matrix I I ℂ =>
        (∑ i : A × B, M (blocks (label, i)) (blocks (label, i))).re
      exact Complex.continuous_re.measurable.comp
        (Finset.measurable_sum _ fun i _ => hentry i i)
    apply measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    exact (Complex.continuous_ofReal.measurable.comp htrace).inv.mul (hentry i j)
  have hf (label : L) : Measurable fun M : Matrix I I ℂ =>
      eowNestedMatrices blocks (M, label) := by
    apply Measurable.prodMk _ (hblock label)
    apply measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    exact Finset.measurable_sum _ fun b _ => by
      change Measurable fun M : Matrix I I ℂ =>
        eowNormalizedGramBlock blocks M label (i, b) (j, b)
      exact (measurable_pi_apply (j, b)).comp ((measurable_pi_apply (i, b)).comp (hblock label))
  exact measurable_from_prod_countable_left hf

private theorem isClosed_posSemidef {J : Type*} [Fintype J] :
    IsClosed {M : Matrix J J ℂ | M.PosSemidef} := by
  have hchar : {M : Matrix J J ℂ | M.PosSemidef} =
      {M : Matrix J J ℂ | M.IsHermitian} ∩
        ⋂ (v : J → ℂ), {M : Matrix J J ℂ | 0 ≤ (star v ⬝ᵥ M *ᵥ v).re ∧
          (star v ⬝ᵥ M *ᵥ v).im = 0} := by
    ext M
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨hH, hpos⟩
      refine ⟨hH, fun v => ?_⟩
      have h0 := hpos v
      exact ⟨(Complex.le_def.mp h0).1, ((Complex.le_def.mp h0).2).symm⟩
    · rintro ⟨hH, hpos⟩
      refine ⟨hH, fun v => ?_⟩
      exact Complex.le_def.mpr ⟨(hpos v).1, (hpos v).2.symm⟩
  rw [hchar]
  refine IsClosed.inter ?_ (isClosed_iInter fun v => ?_)
  · exact isClosed_eq (continuous_pi fun i => continuous_pi fun j =>
      Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))) continuous_id
  · have hquad : Continuous (fun M : Matrix J J ℂ => star v ⬝ᵥ M *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec]
      exact continuous_finset_sum _ fun i _ => continuous_const.mul
        (continuous_finset_sum _ fun j _ =>
          (show Continuous fun M : Matrix J J ℂ => M i j from
            (continuous_apply j).comp (continuous_apply i)).mul continuous_const)
    exact (isClosed_le continuous_const (Complex.continuous_re.comp hquad)).inter
      (isClosed_eq (Complex.continuous_im.comp hquad) continuous_const)

theorem mm_conditioned_ae_density (G : ℕ) {d : ℕ} (hd : 0 < d) (S₀ : ℝ)
    (blocks : L × (A × B) ↪ I) :
    ∀ᵐ x ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀,
      (∃ D₁ : Density A, (eowNestedMatrices blocks x).1 = D₁.matrix) ∧
      (∃ D₂ : Density (A × B), (eowNestedMatrices blocks x).2 = D₂.matrix) := by
  haveI : BorelSpace (Matrix (A × B) (A × B) ℂ) :=
    inferInstanceAs (BorelSpace ((A × B) → (A × B) → ℂ))
  let S : Set (Matrix I I ℂ × L) :=
    {x | (eowGramBlock blocks x.1 x.2).PosSemidef ∧ 0 < (eowGramBlock blocks x.1 x.2).trace.re}
  have hS_meas : MeasurableSet S := by
    have hgb (label : L) : Measurable (fun M : Matrix I I ℂ => eowGramBlock blocks M label) :=
      measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
        show Measurable fun M : Matrix I I ℂ => M (blocks (label, i)) (blocks (label, j)) from
          (measurable_pi_apply _).comp (measurable_pi_apply _)
    have h1 : MeasurableSet {x : Matrix I I ℂ × L | (eowGramBlock blocks x.1 x.2).PosSemidef} := by
      have hm : Measurable (fun x : Matrix I I ℂ × L => eowGramBlock blocks x.1 x.2) :=
        measurable_from_prod_countable_left hgb
      exact hm isClosed_posSemidef.measurableSet
    have h2 : MeasurableSet {x : Matrix I I ℂ × L |
        0 < (eowGramBlock blocks x.1 x.2).trace.re} := by
      have hm : Measurable (fun x : Matrix I I ℂ × L => (eowGramBlock blocks x.1 x.2).trace.re) :=
        trace_re_measurable.comp (measurable_from_prod_countable_left hgb)
      exact hm measurableSet_Ioi
    exact h1.inter h2
  have hlaw_eq : mmConditionedNestedLaw (I := I) (L := L) G d S₀ =
      ((Measure.pi fun _ : Fin d × I => standardEowEntry).prod
        ((PMF.uniformOfFintype L).toMeasure)).map (Prod.map (eowFullGram d) id) := by
    unfold mmConditionedNestedLaw
    rw [mm_conditioned_wishart (mmCutoffRate_pos (Fintype.card I) S₀ G), eowWishart]
    have hprod := Measure.map_prod_map
      (Measure.pi fun _ : Fin d × I => standardEowEntry) (PMF.uniformOfFintype L).toMeasure
      (eowFullGram_measurable d) (measurable_id (α := L))
    rw [Measure.map_id] at hprod
    exact hprod
  have hae_S : ∀ᵐ x ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀, x ∈ S := by
    rw [hlaw_eq]
    change ∀ᵐ (x : Matrix I I ℂ × L) ∂_, (eowGramBlock blocks x.1 x.2).PosSemidef ∧
      0 < (eowGramBlock blocks x.1 x.2).trace.re
    rw [ae_map_iff ((eowFullGram_measurable d).prodMap measurable_id).aemeasurable hS_meas]
    have hgauss : ∀ᵐ p ∂((Measure.pi fun _ : Fin d × I => standardEowEntry).prod
        ((PMF.uniformOfFintype L).toMeasure)),
        ∀ label, 0 < coefficientNorm (eowBlockCoefficients blocks p.1 label) :=
      Measure.quasiMeasurePreserving_fst.ae (eow_blocks_ae_normalizable hd blocks)
    filter_upwards [hgauss] with p hp
    have hnorm := hp p.2
    obtain ⟨hAB, _⟩ := eow_nested_from_one_gram blocks p.1 p.2 hnorm
    have htr : (eowGramBlock blocks (eowFullGram d p.1) p.2).trace.re =
        coefficientNorm (eowBlockCoefficients blocks p.1 p.2) := by
      simp [eowGramBlock, eowFullGram, Matrix.trace, Matrix.diag, eowBlockCoefficients,
        coefficientNorm, Complex.re_sum, Complex.mul_conj, Fintype.sum_prod_type]
    have hgram_eq : eowGramBlock blocks (eowFullGram d p.1) p.2 =
        (coefficientNorm (eowBlockCoefficients blocks p.1 p.2) : ℝ) •
          (eowAB (eowBlockCoefficients blocks p.1 p.2) hnorm).matrix := by
      have h1 : eowGramBlock blocks (eowFullGram d p.1) p.2 =
          (coefficientNorm (eowBlockCoefficients blocks p.1 p.2) : ℂ) •
            (eowAB (eowBlockCoefficients blocks p.1 p.2) hnorm).matrix := by
        rw [hAB, eowNormalizedGramBlock, htr, smul_smul,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnorm.ne'), one_smul]
      rw [h1]
      ext i j
      simp [Matrix.smul_apply, Complex.real_smul]
    refine ⟨?_, ?_⟩
    · simp only [Prod.map_fst, Prod.map_snd, id_eq]
      rw [hgram_eq]
      exact (eowAB (eowBlockCoefficients blocks p.1 p.2) hnorm).positive.smul hnorm.le
    · simp only [Prod.map_fst, Prod.map_snd, id_eq]
      rwa [htr]
  filter_upwards [hae_S] with x ⟨hpsd, htr⟩
  let D₂ : Density (A × B) :=
    { matrix := eowNormalizedGramBlock blocks x.1 x.2
      positive := by
        unfold eowNormalizedGramBlock
        have hsmul : (((eowGramBlock blocks x.1 x.2).trace.re : ℝ) : ℂ)⁻¹ •
            eowGramBlock blocks x.1 x.2 =
            ((eowGramBlock blocks x.1 x.2).trace.re)⁻¹ • eowGramBlock blocks x.1 x.2 := by
          ext i j
          simp [Matrix.smul_apply, Complex.real_smul]
        rw [hsmul]
        exact hpsd.smul (inv_nonneg.mpr htr.le)
      trace_one := by
        unfold eowNormalizedGramBlock
        rw [Matrix.trace_smul, smul_eq_mul]
        have htr_real : (eowGramBlock blocks x.1 x.2).trace =
            (((eowGramBlock blocks x.1 x.2).trace.re : ℝ) : ℂ) := by
          apply Complex.ext
          · simp
          · have hH := hpsd.isHermitian
            have hconj : star (eowGramBlock blocks x.1 x.2).trace =
                (eowGramBlock blocks x.1 x.2).trace := by
              rw [← Matrix.trace_conjTranspose, hH.eq]
            have him : -(eowGramBlock blocks x.1 x.2).trace.im =
                (eowGramBlock blocks x.1 x.2).trace.im := by
              simpa [Complex.star_def] using congrArg Complex.im hconj
            simp only [Complex.ofReal_im]
            linarith
        rw [htr_real]
        exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr htr.ne') }
  exact ⟨⟨D₂.marginalRight, rfl⟩, ⟨D₂, rfl⟩⟩

private theorem mm_conditioned_ae_density_fst (G : ℕ) {d : ℕ} (hd : 0 < d) (S₀ : ℝ)
    (blocks : L × (A × B) ↪ I) :
    ∀ᵐ x ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀,
      ∃ D₁ : Density A, (eowNestedMatrices blocks x).1 = D₁.matrix :=
  (mm_conditioned_ae_density G hd S₀ blocks).mono fun _ h => h.1

private theorem mm_conditioned_ae_density_snd (G : ℕ) {d : ℕ} (hd : 0 < d) (S₀ : ℝ)
    (blocks : L × (A × B) ↪ I) :
    ∀ᵐ x ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀,
      ∃ D₂ : Density (A × B), (eowNestedMatrices blocks x).2 = D₂.matrix :=
  (mm_conditioned_ae_density G hd S₀ blocks).mono fun _ h => h.2

/-- Multi-replica expectation of `(p, q)` independent replica orders on the two nested cuts
under the literal conditioned genus-cutoff Marolf–Maxfield law. -/
def mmMultiReplicaMoment (G d : ℕ) (S₀ : ℝ) (blocks : L × (A × B) ↪ I)
    {p q : ℕ} (u : Fin p → ℝ) (v : Fin q → ℝ) : ℝ :=
  ∫ x, (∏ r : Fin p, powerMoment (u r) (eowNestedMatrices blocks x).1) *
       (∏ s : Fin q, powerMoment (v s) (eowNestedMatrices blocks x).2)
    ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀

/-- First replica derivative interchange at `n = 1` on the literal conditioned
genus-cutoff Marolf–Maxfield law for both nested cuts `A` and `A × B`. -/
theorem mm_nested_first_derivative_interchange (G : ℕ) {d : ℕ} (hd : 0 < d) (S₀ : ℝ)
    (blocks : L × (A × B) ↪ I) :
    HasDerivAt (fun n : ℝ => ∫ x, powerMoment n (eowNestedMatrices blocks x).1
        ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀)
      (-∫ x, vonNeumannEntropy (eowNestedMatrices blocks x).1
        ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) 1 ∧
    HasDerivAt (fun n : ℝ => ∫ x, powerMoment n (eowNestedMatrices blocks x).2
        ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀)
      (-∫ x, vonNeumannEntropy (eowNestedMatrices blocks x).2
        ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) 1 := by
  have hm := eowNestedMatrices_measurable blocks
  have hm₁ : Measurable (fun x : Matrix I I ℂ × L => (eowNestedMatrices blocks x).1) :=
    measurable_fst.comp hm
  have hm₂ : Measurable (fun x : Matrix I I ℂ × L => (eowNestedMatrices blocks x).2) :=
    measurable_snd.comp hm
  exact
    ⟨by simpa only [one_mul] using hasDerivAt_integral_mul_powerMoment_one
          hm₁ (mm_conditioned_ae_density_fst G hd S₀ blocks)
          (w := fun _ => (1 : ℝ)) measurable_const (C := 1) (ae_of_all _ fun _ => by simp),
     by simpa only [one_mul] using hasDerivAt_integral_mul_powerMoment_one
          hm₂ (mm_conditioned_ae_density_snd G hd S₀ blocks)
          (w := fun _ => (1 : ℝ)) measurable_const (C := 1) (ae_of_all _ fun _ => by simp)⟩

/-- Annealed and quenched log-replica derivatives both interchange with ensemble
expectation at `n = 1` and agree with `-E[S]` on both nested cuts of the literal
conditioned genus-cutoff Marolf–Maxfield law. -/
theorem mm_nested_annealed_quenched_interchange (G : ℕ) {d : ℕ} (hd : 0 < d) (S₀ : ℝ)
    (blocks : L × (A × B) ↪ I) :
    (HasDerivAt (fun n : ℝ => Real.log (∫ x, powerMoment n (eowNestedMatrices blocks x).1
        ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀))
      (-∫ x, vonNeumannEntropy (eowNestedMatrices blocks x).1
        ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) 1 ∧
     HasDerivAt (fun n : ℝ => ∫ x, Real.log (powerMoment n (eowNestedMatrices blocks x).1)
        ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀)
      (-∫ x, vonNeumannEntropy (eowNestedMatrices blocks x).1
        ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) 1) ∧
    (HasDerivAt (fun n : ℝ => Real.log (∫ x, powerMoment n (eowNestedMatrices blocks x).2
        ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀))
      (-∫ x, vonNeumannEntropy (eowNestedMatrices blocks x).2
        ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) 1 ∧
     HasDerivAt (fun n : ℝ => ∫ x, Real.log (powerMoment n (eowNestedMatrices blocks x).2)
        ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀)
      (-∫ x, vonNeumannEntropy (eowNestedMatrices blocks x).2
        ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) 1) := by
  have hm := eowNestedMatrices_measurable blocks
  exact
    ⟨⟨hasDerivAt_log_integral_powerMoment_one (measurable_fst.comp hm)
        (mm_conditioned_ae_density_fst G hd S₀ blocks),
      hasDerivAt_integral_log_powerMoment_one (measurable_fst.comp hm)
        (mm_conditioned_ae_density_fst G hd S₀ blocks)⟩,
     ⟨hasDerivAt_log_integral_powerMoment_one (measurable_snd.comp hm)
        (mm_conditioned_ae_density_snd G hd S₀ blocks),
      hasDerivAt_integral_log_powerMoment_one (measurable_snd.comp hm)
        (mm_conditioned_ae_density_snd G hd S₀ blocks)⟩⟩

/-- Arbitrary-order `(k₁, k₂)` iterated bivariate spectral derivative interchange on
`E[Tr(ρ_A^{n₁}) Tr(ρ_AB^{n₂})]` under the literal conditioned genus-cutoff Marolf–Maxfield law,
valid in both differentiation orders at all `(n₁, n₂) ∈ (0, ∞)²`. -/
theorem mm_nested_bivariate_iterated_interchange (G : ℕ) {d : ℕ} (hd : 0 < d) (S₀ : ℝ)
    (blocks : L × (A × B) ↪ I) (k₁ k₂ : ℕ) {n₁ n₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    iteratedDeriv k₁ (fun t₁ =>
      iteratedDeriv k₂ (fun t₂ =>
        ∫ x, powerMoment t₁ (eowNestedMatrices blocks x).1 *
             powerMoment t₂ (eowNestedMatrices blocks x).2
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) n₂) n₁ =
      ∫ x, spectralLogMoment k₁ n₁ (eowNestedMatrices blocks x).1 *
           spectralLogMoment k₂ n₂ (eowNestedMatrices blocks x).2
        ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀ ∧
    iteratedDeriv k₂ (fun t₂ =>
      iteratedDeriv k₁ (fun t₁ =>
        ∫ x, powerMoment t₁ (eowNestedMatrices blocks x).1 *
             powerMoment t₂ (eowNestedMatrices blocks x).2
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) n₁) n₂ =
      ∫ x, spectralLogMoment k₁ n₁ (eowNestedMatrices blocks x).1 *
           spectralLogMoment k₂ n₂ (eowNestedMatrices blocks x).2
        ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀ := by
  have hm := eowNestedMatrices_measurable blocks
  have hm₁ : Measurable (fun x : Matrix I I ℂ × L => (eowNestedMatrices blocks x).1) :=
    measurable_fst.comp hm
  have hm₂ : Measurable (fun x : Matrix I I ℂ × L => (eowNestedMatrices blocks x).2) :=
    measurable_snd.comp hm
  have hd₁ := mm_conditioned_ae_density_fst G hd S₀ blocks
  have hd₂ := mm_conditioned_ae_density_snd G hd S₀ blocks
  constructor
  · have hev : (fun t₁ : ℝ => iteratedDeriv k₂ (fun t₂ =>
        ∫ x, powerMoment t₁ (eowNestedMatrices blocks x).1 *
             powerMoment t₂ (eowNestedMatrices blocks x).2
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) n₂) =ᶠ[𝓝 n₁]
        fun t₁ => ∫ x, spectralLogMoment k₂ n₂ (eowNestedMatrices blocks x).2 *
            powerMoment t₁ (eowNestedMatrices blocks x).1
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀ := by
      filter_upwards [Ioi_mem_nhds hn₁] with t₁ ht₁
      have hbd : ∀ᵐ x ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀,
          |powerMoment t₁ (eowNestedMatrices blocks x).1| ≤ (Fintype.card A : ℝ) :=
        hd₁.mono fun x ⟨D₁, hD₁⟩ => by rw [hD₁]; exact abs_powerMoment_le D₁ ht₁
      have hw₁ : Measurable (fun x : Matrix I I ℂ × L =>
          powerMoment t₁ (eowNestedMatrices blocks x).1) :=
        (measurable_powerMoment ht₁).comp hm₁
      rw [iteratedDeriv_integral_mul_powerMoment hm₂ hd₂ hw₁ hbd k₂ hn₂]
      congr 1; funext x; ring
    rw [hev.iteratedDeriv_eq k₁]
    have hbd₂ : ∀ᵐ x ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀,
        |spectralLogMoment k₂ n₂ (eowNestedMatrices blocks x).2| ≤
          (Fintype.card (A × B) : ℝ) * ((k₂ : ℝ) / (Real.exp 1 * n₂)) ^ k₂ :=
      hd₂.mono fun x ⟨D₂, hD₂⟩ => by rw [hD₂]; exact abs_spectralLogMoment_le D₂ k₂ hn₂ le_rfl
    have hw₂ : Measurable (fun x : Matrix I I ℂ × L =>
        spectralLogMoment k₂ n₂ (eowNestedMatrices blocks x).2) :=
      (measurable_spectralLogMoment k₂ hn₂).comp hm₂
    rw [iteratedDeriv_integral_mul_powerMoment hm₁ hd₁ hw₂ hbd₂ k₁ hn₁]
    congr 1; funext x; ring
  · have hev : (fun t₂ : ℝ => iteratedDeriv k₁ (fun t₁ =>
        ∫ x, powerMoment t₁ (eowNestedMatrices blocks x).1 *
             powerMoment t₂ (eowNestedMatrices blocks x).2
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) n₁) =ᶠ[𝓝 n₂]
        fun t₂ => ∫ x, spectralLogMoment k₁ n₁ (eowNestedMatrices blocks x).1 *
            powerMoment t₂ (eowNestedMatrices blocks x).2
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀ := by
      filter_upwards [Ioi_mem_nhds hn₂] with t₂ ht₂
      have hbd : ∀ᵐ x ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀,
          |powerMoment t₂ (eowNestedMatrices blocks x).2| ≤ (Fintype.card (A × B) : ℝ) :=
        hd₂.mono fun x ⟨D₂, hD₂⟩ => by rw [hD₂]; exact abs_powerMoment_le D₂ ht₂
      have hw₂ : Measurable (fun x : Matrix I I ℂ × L =>
          powerMoment t₂ (eowNestedMatrices blocks x).2) :=
        (measurable_powerMoment ht₂).comp hm₂
      have hswap : (fun t₁ => ∫ x, powerMoment t₁ (eowNestedMatrices blocks x).1 *
          powerMoment t₂ (eowNestedMatrices blocks x).2
            ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) =
          fun t₁ => ∫ x, powerMoment t₂ (eowNestedMatrices blocks x).2 *
            powerMoment t₁ (eowNestedMatrices blocks x).1
            ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀ := by
        funext t₁; congr 1; funext x; ring
      rw [hswap, iteratedDeriv_integral_mul_powerMoment hm₁ hd₁ hw₂ hbd k₁ hn₁]
      congr 1; funext x; ring
    rw [hev.iteratedDeriv_eq k₂]
    have hbd₁ : ∀ᵐ x ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀,
        |spectralLogMoment k₁ n₁ (eowNestedMatrices blocks x).1| ≤
          (Fintype.card A : ℝ) * ((k₁ : ℝ) / (Real.exp 1 * n₁)) ^ k₁ :=
      hd₁.mono fun x ⟨D₁, hD₁⟩ => by rw [hD₁]; exact abs_spectralLogMoment_le D₁ k₁ hn₁ le_rfl
    have hw₁ : Measurable (fun x : Matrix I I ℂ × L =>
        spectralLogMoment k₁ n₁ (eowNestedMatrices blocks x).1) :=
      (measurable_spectralLogMoment k₁ hn₁).comp hm₁
    exact iteratedDeriv_integral_mul_powerMoment hm₂ hd₂ hw₁ hbd₁ k₂ hn₂

/-- Explicit mixed second partial derivative at `(1, 1)` returning `E[S(ρ_A) S(ρ_AB)]`
with genuine `HasDerivAt` witnesses for BOTH the inner and outer derivatives in both
differentiation orders. -/
theorem mm_nested_mixed_entropy_covariance_interchange (G : ℕ) {d : ℕ} (hd : 0 < d) (S₀ : ℝ)
    (blocks : L × (A × B) ↪ I) :
    ((∀ n₁ : ℝ, 0 < n₁ →
        HasDerivAt (fun n₂ =>
          ∫ x, powerMoment n₁ (eowNestedMatrices blocks x).1 *
               powerMoment n₂ (eowNestedMatrices blocks x).2
            ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀)
          (-∫ x, powerMoment n₁ (eowNestedMatrices blocks x).1 *
                vonNeumannEntropy (eowNestedMatrices blocks x).2
            ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) 1) ∧
      HasDerivAt (fun n₁ => deriv (fun n₂ =>
          ∫ x, powerMoment n₁ (eowNestedMatrices blocks x).1 *
               powerMoment n₂ (eowNestedMatrices blocks x).2
            ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) 1)
        (∫ x, vonNeumannEntropy (eowNestedMatrices blocks x).1 *
              vonNeumannEntropy (eowNestedMatrices blocks x).2
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) 1) ∧
    ((∀ n₂ : ℝ, 0 < n₂ →
        HasDerivAt (fun n₁ =>
          ∫ x, powerMoment n₁ (eowNestedMatrices blocks x).1 *
               powerMoment n₂ (eowNestedMatrices blocks x).2
            ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀)
          (-∫ x, vonNeumannEntropy (eowNestedMatrices blocks x).1 *
                powerMoment n₂ (eowNestedMatrices blocks x).2
            ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) 1) ∧
      HasDerivAt (fun n₂ => deriv (fun n₁ =>
          ∫ x, powerMoment n₁ (eowNestedMatrices blocks x).1 *
               powerMoment n₂ (eowNestedMatrices blocks x).2
            ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) 1)
        (∫ x, vonNeumannEntropy (eowNestedMatrices blocks x).1 *
              vonNeumannEntropy (eowNestedMatrices blocks x).2
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) 1) := by
  have hm := eowNestedMatrices_measurable blocks
  have hm₁ : Measurable (fun x : Matrix I I ℂ × L => (eowNestedMatrices blocks x).1) :=
    measurable_fst.comp hm
  have hm₂ : Measurable (fun x : Matrix I I ℂ × L => (eowNestedMatrices blocks x).2) :=
    measurable_snd.comp hm
  have hd₁ := mm_conditioned_ae_density_fst G hd S₀ blocks
  have hd₂ := mm_conditioned_ae_density_snd G hd S₀ blocks
  have hinner₁ : ∀ n₁ : ℝ, 0 < n₁ →
      HasDerivAt (fun n₂ =>
        ∫ x, powerMoment n₁ (eowNestedMatrices blocks x).1 *
             powerMoment n₂ (eowNestedMatrices blocks x).2
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀)
        (-∫ x, powerMoment n₁ (eowNestedMatrices blocks x).1 *
              vonNeumannEntropy (eowNestedMatrices blocks x).2
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) 1 := by
    intro n₁ hn₁
    have hbd : ∀ᵐ x ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀,
        |powerMoment n₁ (eowNestedMatrices blocks x).1| ≤ (Fintype.card A : ℝ) :=
      hd₁.mono fun x ⟨D₁, hD₁⟩ => by rw [hD₁]; exact abs_powerMoment_le D₁ hn₁
    have hw₁ : Measurable (fun x : Matrix I I ℂ × L =>
        powerMoment n₁ (eowNestedMatrices blocks x).1) :=
      (measurable_powerMoment hn₁).comp hm₁
    exact hasDerivAt_integral_mul_powerMoment_one hm₂ hd₂ hw₁ hbd
  have hinner₂ : ∀ n₂ : ℝ, 0 < n₂ →
      HasDerivAt (fun n₁ =>
        ∫ x, powerMoment n₁ (eowNestedMatrices blocks x).1 *
             powerMoment n₂ (eowNestedMatrices blocks x).2
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀)
        (-∫ x, vonNeumannEntropy (eowNestedMatrices blocks x).1 *
              powerMoment n₂ (eowNestedMatrices blocks x).2
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) 1 := by
    intro n₂ hn₂
    have hbd : ∀ᵐ x ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀,
        |powerMoment n₂ (eowNestedMatrices blocks x).2| ≤ (Fintype.card (A × B) : ℝ) :=
      hd₂.mono fun x ⟨D₂, hD₂⟩ => by rw [hD₂]; exact abs_powerMoment_le D₂ hn₂
    have hw₂ : Measurable (fun x : Matrix I I ℂ × L =>
        powerMoment n₂ (eowNestedMatrices blocks x).2) :=
      (measurable_powerMoment hn₂).comp hm₂
    have hswap : (fun n₁ => ∫ x, powerMoment n₁ (eowNestedMatrices blocks x).1 *
        powerMoment n₂ (eowNestedMatrices blocks x).2
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) =
        fun n₁ => ∫ x, powerMoment n₂ (eowNestedMatrices blocks x).2 *
          powerMoment n₁ (eowNestedMatrices blocks x).1
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀ := by
      funext n₁; congr 1; funext x; ring
    have hval : (-∫ x, powerMoment n₂ (eowNestedMatrices blocks x).2 *
        vonNeumannEntropy (eowNestedMatrices blocks x).1
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) =
        -∫ x, vonNeumannEntropy (eowNestedMatrices blocks x).1 *
          powerMoment n₂ (eowNestedMatrices blocks x).2
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀ := by
      congr 2; funext x; ring
    rw [hswap, ← hval]
    exact hasDerivAt_integral_mul_powerMoment_one hm₁ hd₁ hw₂ hbd
  constructor
  · refine ⟨hinner₁, ?_⟩
    have hev : (fun n₁ => deriv (fun n₂ =>
        ∫ x, powerMoment n₁ (eowNestedMatrices blocks x).1 *
             powerMoment n₂ (eowNestedMatrices blocks x).2
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) 1) =ᶠ[𝓝 (1 : ℝ)]
        fun n₁ => -∫ x, vonNeumannEntropy (eowNestedMatrices blocks x).2 *
            powerMoment n₁ (eowNestedMatrices blocks x).1
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀ := by
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with n₁ hn₁
      rw [(hinner₁ n₁ hn₁).deriv]
      congr 2; funext x; ring
    have hbd₂ : ∀ᵐ x ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀,
        |vonNeumannEntropy (eowNestedMatrices blocks x).2| ≤
          (Fintype.card (A × B) : ℝ) / Real.exp 1 :=
      hd₂.mono fun x ⟨D₂, hD₂⟩ => by rw [hD₂]; exact abs_vonNeumannEntropy_le D₂
    have hw₂ : Measurable (fun x : Matrix I I ℂ × L =>
        vonNeumannEntropy (eowNestedMatrices blocks x).2) :=
      measurable_vonNeumannEntropy.comp hm₂
    have hder := (hasDerivAt_integral_mul_powerMoment_one hm₁ hd₁ hw₂ hbd₂).neg
    have hval : -(-∫ x, vonNeumannEntropy (eowNestedMatrices blocks x).2 *
        vonNeumannEntropy (eowNestedMatrices blocks x).1
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) =
        ∫ x, vonNeumannEntropy (eowNestedMatrices blocks x).1 *
          vonNeumannEntropy (eowNestedMatrices blocks x).2
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀ := by
      rw [neg_neg]; congr 1; funext x; ring
    rw [← hval]
    exact hder.congr_of_eventuallyEq hev
  · refine ⟨hinner₂, ?_⟩
    have hev : (fun n₂ => deriv (fun n₁ =>
        ∫ x, powerMoment n₁ (eowNestedMatrices blocks x).1 *
             powerMoment n₂ (eowNestedMatrices blocks x).2
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) 1) =ᶠ[𝓝 (1 : ℝ)]
        fun n₂ => -∫ x, vonNeumannEntropy (eowNestedMatrices blocks x).1 *
            powerMoment n₂ (eowNestedMatrices blocks x).2
          ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀ := by
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with n₂ hn₂
      exact (hinner₂ n₂ hn₂).deriv
    have hbd₁ : ∀ᵐ x ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀,
        |vonNeumannEntropy (eowNestedMatrices blocks x).1| ≤ (Fintype.card A : ℝ) / Real.exp 1 :=
      hd₁.mono fun x ⟨D₁, hD₁⟩ => by rw [hD₁]; exact abs_vonNeumannEntropy_le D₁
    have hw₁ : Measurable (fun x : Matrix I I ℂ × L =>
        vonNeumannEntropy (eowNestedMatrices blocks x).1) :=
      measurable_vonNeumannEntropy.comp hm₁
    have hder := (hasDerivAt_integral_mul_powerMoment_one hm₂ hd₂ hw₁ hbd₁).neg
    simpa only [neg_neg] using hder.congr_of_eventuallyEq hev

/-- Full arbitrary-order independent-variable mixed replica derivative interchange on the
literal conditioned genus-cutoff Marolf–Maxfield law: differentiating `p` independent
replica variables on cut `A` and `q` independent replica variables on cut `A × B` at
`(1, ..., 1)` yields `(-1)^{p+q} E[S(ρ_A)^p S(ρ_AB)^q]` in both differentiation orders,
explicitly carrying genuine `HasPartialsAtOne` witnesses for BOTH the inner and outer
partial differentiations at every step. -/
theorem mm_nested_multi_replica_interchange (G : ℕ) {d : ℕ} (hd : 0 < d) (S₀ : ℝ)
    (blocks : L × (A × B) ↪ I) (p q : ℕ) :
    ((∀ u : Fin p → ℝ, (∀ r, 0 < u r) →
        HasPartialsAtOne q (fun v : Fin q → ℝ => mmMultiReplicaMoment G d S₀ blocks u v)
          ((-1 : ℝ) ^ q *
            ∫ x, (∏ r : Fin p, powerMoment (u r) (eowNestedMatrices blocks x).1) *
                 (vonNeumannEntropy (eowNestedMatrices blocks x).2) ^ q
              ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀)) ∧
      HasPartialsAtOne p
        (fun u : Fin p → ℝ => evalPartialsAtOne q (fun v : Fin q → ℝ =>
          mmMultiReplicaMoment G d S₀ blocks u v))
        ((-1 : ℝ) ^ (p + q) *
          ∫ x, (vonNeumannEntropy (eowNestedMatrices blocks x).1) ^ p *
               (vonNeumannEntropy (eowNestedMatrices blocks x).2) ^ q
            ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀)) ∧
    ((∀ v : Fin q → ℝ, (∀ s, 0 < v s) →
        HasPartialsAtOne p (fun u : Fin p → ℝ => mmMultiReplicaMoment G d S₀ blocks u v)
          ((-1 : ℝ) ^ p *
            ∫ x, (vonNeumannEntropy (eowNestedMatrices blocks x).1) ^ p *
                 (∏ s : Fin q, powerMoment (v s) (eowNestedMatrices blocks x).2)
              ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀)) ∧
      HasPartialsAtOne q
        (fun v : Fin q → ℝ => evalPartialsAtOne p (fun u : Fin p → ℝ =>
          mmMultiReplicaMoment G d S₀ blocks u v))
        ((-1 : ℝ) ^ (p + q) *
          ∫ x, (vonNeumannEntropy (eowNestedMatrices blocks x).1) ^ p *
               (vonNeumannEntropy (eowNestedMatrices blocks x).2) ^ q
            ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀)) := by
  have hm := eowNestedMatrices_measurable blocks
  have hm₁ : Measurable (fun x : Matrix I I ℂ × L => (eowNestedMatrices blocks x).1) :=
    measurable_fst.comp hm
  have hm₂ : Measurable (fun x : Matrix I I ℂ × L => (eowNestedMatrices blocks x).2) :=
    measurable_snd.comp hm
  have hd₁ := mm_conditioned_ae_density_fst G hd S₀ blocks
  have hd₂ := mm_conditioned_ae_density_snd G hd S₀ blocks
  constructor
  · exact hasMixedPartialsAtOne_integral_two_cuts hm₁ hd₁ hm₂ hd₂ p q
  · have hswap := hasMixedPartialsAtOne_integral_two_cuts hm₂ hd₂ hm₁ hd₁ q p
    refine ⟨?_, ?_⟩
    · intro v hv
      have hinner := hswap.1 v hv
      have hfn : (fun u : Fin p → ℝ => mmMultiReplicaMoment G d S₀ blocks u v) =
          fun u => ∫ x, (∏ s : Fin q, powerMoment (v s) (eowNestedMatrices blocks x).2) *
               (∏ r : Fin p, powerMoment (u r) (eowNestedMatrices blocks x).1)
            ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀ := by
        funext u; unfold mmMultiReplicaMoment; congr 1; funext x; ring
      have hval : (-1 : ℝ) ^ p *
          ∫ x, (∏ s : Fin q, powerMoment (v s) (eowNestedMatrices blocks x).2) *
               (vonNeumannEntropy (eowNestedMatrices blocks x).1) ^ p
            ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀ =
          (-1 : ℝ) ^ p *
          ∫ x, (vonNeumannEntropy (eowNestedMatrices blocks x).1) ^ p *
               (∏ s : Fin q, powerMoment (v s) (eowNestedMatrices blocks x).2)
            ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀ := by
        congr 2; funext x; ring
      rw [hfn, ← hval]
      exact hinner
    · have hfn : (fun v : Fin q → ℝ => evalPartialsAtOne p (fun u : Fin p → ℝ =>
          mmMultiReplicaMoment G d S₀ blocks u v)) =
          fun v => evalPartialsAtOne p (fun u =>
            ∫ x, (∏ s : Fin q, powerMoment (v s) (eowNestedMatrices blocks x).2) *
                 (∏ r : Fin p, powerMoment (u r) (eowNestedMatrices blocks x).1)
              ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀) := by
        funext v; congr 1; funext u; unfold mmMultiReplicaMoment; congr 1; funext x; ring
      have hval : (-1 : ℝ) ^ (q + p) *
          ∫ x, (vonNeumannEntropy (eowNestedMatrices blocks x).2) ^ q *
               (vonNeumannEntropy (eowNestedMatrices blocks x).1) ^ p
            ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀ =
          (-1 : ℝ) ^ (p + q) *
          ∫ x, (vonNeumannEntropy (eowNestedMatrices blocks x).1) ^ p *
               (vonNeumannEntropy (eowNestedMatrices blocks x).2) ^ q
            ∂mmConditionedNestedLaw (I := I) (L := L) G d S₀ := by
        rw [add_comm q p]
        congr 2; funext x; ring
      rw [hfn, ← hval]
      exact hswap.2

/-- Every multi-replica moment, mixed replica derivative, and joint von Neumann entropy
moment under the conditioned genus-cutoff Marolf–Maxfield law equals its Gaussian Wishart
counterpart and is strictly independent of the componentwise genus cutoff `G`. -/
theorem mm_nested_multi_replica_cutoff_independent [Nonempty I] (G₁ G₂ : ℕ) {d : ℕ} (hd : 0 < d) (S₀ : ℝ)
    (blocks : L × (A × B) ↪ I) (p q : ℕ) :
    (∀ (u : Fin p → ℝ) (v : Fin q → ℝ),
      mmMultiReplicaMoment G₁ d S₀ blocks u v = mmMultiReplicaMoment G₂ d S₀ blocks u v) ∧
    evalPartialsAtOne p (fun u => evalPartialsAtOne q (fun v =>
        mmMultiReplicaMoment G₁ d S₀ blocks u v)) =
      (-1 : ℝ) ^ (p + q) *
        ∫ x, (vonNeumannEntropy (eowNestedMatrices blocks (eowFullGram d x.1, x.2)).1) ^ p *
             (vonNeumannEntropy (eowNestedMatrices blocks (eowFullGram d x.1, x.2)).2) ^ q
          ∂((Measure.pi fun _ : Fin d × I => standardEowEntry).prod
              ((PMF.uniformOfFintype L).toMeasure)) ∧
    evalPartialsAtOne p (fun u => evalPartialsAtOne q (fun v =>
        mmMultiReplicaMoment G₁ d S₀ blocks u v)) =
      evalPartialsAtOne p (fun u => evalPartialsAtOne q (fun v =>
        mmMultiReplicaMoment G₂ d S₀ blocks u v)) := by
  have hlaw_eq (G : ℕ) : mmConditionedNestedLaw (I := I) (L := L) G d S₀ =
      (eowWishart d).prod ((PMF.uniformOfFintype L).toMeasure) := by
    unfold mmConditionedNestedLaw
    rw [mm_conditioned_wishart (mmCutoffRate_pos (Fintype.card I) S₀ G)]
  have hmom_eq : ∀ (u : Fin p → ℝ) (v : Fin q → ℝ),
      mmMultiReplicaMoment G₁ d S₀ blocks u v = mmMultiReplicaMoment G₂ d S₀ blocks u v := by
    intro u v
    unfold mmMultiReplicaMoment
    rw [hlaw_eq G₁, hlaw_eq G₂]
  have hpush : ∫ x, (vonNeumannEntropy (eowNestedMatrices blocks x).1) ^ p *
        (vonNeumannEntropy (eowNestedMatrices blocks x).2) ^ q
        ∂mmConditionedNestedLaw (I := I) (L := L) G₁ d S₀ =
      ∫ x, (vonNeumannEntropy (eowNestedMatrices blocks (eowFullGram d x.1, x.2)).1) ^ p *
           (vonNeumannEntropy (eowNestedMatrices blocks (eowFullGram d x.1, x.2)).2) ^ q
        ∂((Measure.pi fun _ : Fin d × I => standardEowEntry).prod
            ((PMF.uniformOfFintype L).toMeasure)) := by
    have hm := eowNestedMatrices_measurable blocks
    have hf : Measurable (fun y : Matrix A A ℂ × Matrix (A × B) (A × B) ℂ =>
        (vonNeumannEntropy y.1) ^ p * (vonNeumannEntropy y.2) ^ q) :=
      ((measurable_vonNeumannEntropy.comp measurable_fst).pow_const p).mul
        ((measurable_vonNeumannEntropy.comp measurable_snd).pow_const q)
    have hgs : Measurable (fun x : (Fin d × I → ℂ) × L =>
        eowNestedMatrices blocks (eowFullGram d x.1, x.2)) :=
      hm.comp ((eowFullGram_measurable d).prodMap measurable_id)
    have hmap := mm_nested_matrix_law G₁ d S₀ blocks
    calc
      ∫ x, (vonNeumannEntropy (eowNestedMatrices blocks x).1) ^ p *
          (vonNeumannEntropy (eowNestedMatrices blocks x).2) ^ q
          ∂mmConditionedNestedLaw (I := I) (L := L) G₁ d S₀
          = ∫ y, (vonNeumannEntropy y.1) ^ p * (vonNeumannEntropy y.2) ^ q
              ∂(mmConditionedNestedLaw (I := I) (L := L) G₁ d S₀).map
                (eowNestedMatrices blocks) :=
            (integral_map hm.aemeasurable hf.aestronglyMeasurable).symm
      _ = ∫ y, (vonNeumannEntropy y.1) ^ p * (vonNeumannEntropy y.2) ^ q
            ∂(((Measure.pi fun _ : Fin d × I => standardEowEntry).prod
                ((PMF.uniformOfFintype L).toMeasure)).map
                (fun x => eowNestedMatrices blocks (eowFullGram d x.1, x.2))) := by
            rw [mmConditionedNestedLaw, hmap]
      _ = _ := integral_map hgs.aemeasurable hf.aestronglyMeasurable
  refine ⟨hmom_eq, ?_, ?_⟩
  · rw [(mm_nested_multi_replica_interchange G₁ hd S₀ blocks p q).1.2.eval_eq, hpush]
  · simp_rw [hmom_eq]

end MMInterchange

#print axioms abs_spectralLogFn_le
#print axioms measurable_spectralLogMoment
#print axioms abs_spectralLogMoment_le
#print axioms density_powerMoment_ge_inv_card_sq
#print axioms iteratedDeriv_powerMoment
#print axioms hasDerivAt_integral_mul_spectralLogMoment
#print axioms hasDerivAt_integral_log_powerMoment_one
#print axioms hasDerivAt_log_integral_powerMoment_one
#print axioms hasPartialsAtOne_integral_prod_powerMoment
#print axioms hasMixedPartialsAtOne_integral_two_cuts
#print axioms mm_nested_first_derivative_interchange
#print axioms mm_nested_annealed_quenched_interchange
#print axioms mm_nested_bivariate_iterated_interchange
#print axioms mm_nested_mixed_entropy_covariance_interchange
#print axioms mm_nested_multi_replica_interchange
#print axioms mm_nested_multi_replica_cutoff_independent

end SixBirdsBH.Replica.Gravitational
