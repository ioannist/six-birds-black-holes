/-
Copyright (c) 2026 Six Birds Black Hole Program. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SixBirdsBH.Replica.Gravitational.ReplicaCoMovingNoise

/-!
# Finite-Head Positive Density-Deformation Source Law

This module constructs the finite-head positive spectral-density perturbation
family driven by the clipped midpoint inverse-normal scalar law:
1. Actual native mode amplitudes `a_n = (1/2) √(n W_n)` and compactly supported
   Ward density directions `q_n(x) r(x) = -(χ(x) r(x) φ_n(x))'`, with exact
   zero-mean and integration-by-parts identities (zero boundary terms).
2. Source-independent positivity and field-eligibility thresholds
   `positivityThreshold`, `activeThreshold` (chosen strictly from `(I, W, Q_bd, D_doi)`
   prior to any thermal or time query), and prescribed small-`D` base convention
   `μ_{D,ξ} = μ` for `D < activeThreshold`.
3. Everywhere-positive two-sided density enclosure `(1/2) r ≤ r_{D,ξ} ≤ (3/2) r`,
   exact normalization `∫ r_{D,ξ} = 1`, and exact centering `𝔼[r_{D,ξ}] = r`
   for every `D`.
4. Full scalar trace retaining the deterministic high-energy tail above `L_cut`,
   its exact linear decomposition at scale `κ = D / m`, integration-by-parts
   representation of the linear row, and exact zero mean shift
   `𝔼[τ[g(H_{D,ξ})]] = τ[g(H_base)]` for every `D`.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology Set

namespace SixBirdsBH.Replica.Gravitational.ReplicaCoMoving

/-- Native mode amplitude `a_n = (1/2) √(n W_n)` for mode index `n` and weight `W n`. -/
def modeAmplitude (W : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * W n)

lemma modeAmplitude_nonneg (W : ℕ → ℝ) (n : ℕ) : 0 ≤ modeAmplitude W n := by
  unfold modeAmplitude
  positivity

/-- Compactly supported Ward flux density `χ(x) r(x) φ_n(x)`. -/
def wardFlux (χ r φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  χ x * r x * φ x

/-- Fixed finite-head positive density-deformation source data on `[-a_raw, a_raw]`
together with the unchanged deterministic high-energy tail above `L_cut`.
All fields are selected independently of thermal parameters `(β, t, t')`. -/
structure FiniteHeadDensitySource where
  a_raw : ℝ
  m : ℝ
  L_cut : ℝ
  I : Finset ℕ
  W : ℕ → ℝ
  r : ℝ → ℝ
  χ : ℝ → ℝ
  φ : ℕ → ℝ → ℝ
  q : ℕ → ℝ → ℝ
  Q_bd : ℕ → ℝ
  E_q : ℝ → ℝ
  ρ_tail : ℝ → ℝ
  D_doi : ℕ
  ha_raw : 0 < a_raw
  hm : 0 < m
  hL_cut : 0 < L_cut
  hI_pos : ∀ n ∈ I, 1 ≤ n
  hW_nonneg : ∀ n ∈ I, 0 ≤ W n
  hr_cont : ContinuousOn r (Icc (-a_raw) a_raw)
  hr_nonneg : ∀ x ∈ Icc (-a_raw) a_raw, 0 ≤ r x
  hr_int_one : ∫ x in (-a_raw)..a_raw, r x = 1
  hχ_bdry : χ (-a_raw) = 0 ∧ χ a_raw = 0
  hflux_deriv : ∀ n ∈ I, ∀ x ∈ Icc (-a_raw) a_raw,
    HasDerivAt (wardFlux χ r (φ n)) (-(q n x * r x)) x
  hflux_cont : ∀ n ∈ I, ContinuousOn (wardFlux χ r (φ n)) (Icc (-a_raw) a_raw)
  hqr_cont : ∀ n ∈ I, ContinuousOn (fun x => q n x * r x) (Icc (-a_raw) a_raw)
  hQ_bd_nonneg : ∀ n ∈ I, 0 ≤ Q_bd n
  hq_bound : ∀ n ∈ I, ∀ x ∈ Icc (-a_raw) a_raw, |q n x| ≤ Q_bd n
  hρ_tail_nonneg : ∀ E ∈ Ioi L_cut, 0 ≤ ρ_tail E

namespace FiniteHeadDensitySource

/-- Total finite-head amplitude-sup-norm sum `S_head = ∑_{n ∈ I} a_n ‖q_n‖_∞`. -/
def headAmplitudeSum (S : FiniteHeadDensitySource) : ℝ :=
  ∑ n ∈ S.I, modeAmplitude S.W n * S.Q_bd n

lemma headAmplitudeSum_nonneg (S : FiniteHeadDensitySource) :
    0 ≤ S.headAmplitudeSum :=
  Finset.sum_nonneg fun n hn => mul_nonneg (modeAmplitude_nonneg S.W n) (S.hQ_bd_nonneg n hn)

/-- Source-independent positivity threshold `D_pos = max 1 ⌈(2 S_head)²⌉`,
depending solely on `(I, W, Q_bd)`. -/
def positivityThreshold (S : FiniteHeadDensitySource) : ℕ :=
  max 1 (Nat.ceil ((2 * S.headAmplitudeSum) ^ 2))

/-- Combined source-independent active threshold `D₀ = max D_pos D_doi ≥ 1`. -/
def activeThreshold (S : FiniteHeadDensitySource) : ℕ :=
  max S.positivityThreshold S.D_doi

lemma one_le_positivityThreshold (S : FiniteHeadDensitySource) : 1 ≤ S.positivityThreshold :=
  le_max_left _ _

lemma one_le_activeThreshold (S : FiniteHeadDensitySource) : 1 ≤ S.activeThreshold :=
  le_trans S.one_le_positivityThreshold (le_max_left _ _)

/-- Original receiving scale `κ(D) = D / m`. -/
def receivingScale (S : FiniteHeadDensitySource) (D : ℕ) : ℝ :=
  (D : ℝ) / S.m

lemma receivingScale_pos (S : FiniteHeadDensitySource) {D : ℕ} (hD : 1 ≤ D) :
    0 < S.receivingScale D :=
  div_pos (by exact_mod_cast hD) S.hm

/-- Exact zero-mean Ward identity `∫_{-a}^{a} q_n(x) r(x) dx = 0` for every `n ∈ I`. -/
theorem ward_zero_mean (S : FiniteHeadDensitySource) {n : ℕ} (hn : n ∈ S.I) :
    ∫ x in (-S.a_raw)..S.a_raw, S.q n x * S.r x = 0 := by
  have hle : -S.a_raw ≤ S.a_raw := by linarith [S.ha_raw]
  have hftc : ∫ x in (-S.a_raw)..S.a_raw, (-(S.q n x * S.r x)) =
      wardFlux S.χ S.r (S.φ n) S.a_raw - wardFlux S.χ S.r (S.φ n) (-S.a_raw) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx
      rw [Set.uIcc_of_le hle] at hx
      exact S.hflux_deriv n hn x hx
    · exact (S.hqr_cont n hn).neg.intervalIntegrable_of_Icc hle
  have hbdry : wardFlux S.χ S.r (S.φ n) S.a_raw - wardFlux S.χ S.r (S.φ n) (-S.a_raw) = 0 := by
    simp [wardFlux, S.hχ_bdry.1, S.hχ_bdry.2]
  rw [intervalIntegral.integral_neg, hbdry] at hftc
  linarith

/-- Exact Ward integration-by-parts identity `∫ f q_n r = ∫ f' χ φ_n r` on `[-a_raw, a_raw]`
with zero boundary terms. -/
theorem ward_ibp (S : FiniteHeadDensitySource) {n : ℕ} (hn : n ∈ S.I)
    {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (-S.a_raw) S.a_raw, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Icc (-S.a_raw) S.a_raw)) :
    ∫ x in (-S.a_raw)..S.a_raw, f x * (S.q n x * S.r x) =
      ∫ x in (-S.a_raw)..S.a_raw, f' x * wardFlux S.χ S.r (S.φ n) x := by
  have hle : -S.a_raw ≤ S.a_raw := by linarith [S.ha_raw]
  have hf_cont : ContinuousOn f (Icc (-S.a_raw) S.a_raw) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hprod_deriv : ∀ x ∈ uIcc (-S.a_raw) S.a_raw,
      HasDerivAt (fun t => f t * wardFlux S.χ S.r (S.φ n) t)
        (f' x * wardFlux S.χ S.r (S.φ n) x + f x * (-(S.q n x * S.r x))) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    exact (hf x hx).mul (S.hflux_deriv n hn x hx)
  have hint1 : IntervalIntegrable (fun x => f' x * wardFlux S.χ S.r (S.φ n) x)
      volume (-S.a_raw) S.a_raw :=
    (hf'_cont.mul (S.hflux_cont n hn)).intervalIntegrable_of_Icc hle
  have hint2 : IntervalIntegrable (fun x => f x * (-(S.q n x * S.r x)))
      volume (-S.a_raw) S.a_raw :=
    (hf_cont.mul (S.hqr_cont n hn).neg).intervalIntegrable_of_Icc hle
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hint1.add hint2)
  have hbdry : f S.a_raw * wardFlux S.χ S.r (S.φ n) S.a_raw -
      f (-S.a_raw) * wardFlux S.χ S.r (S.φ n) (-S.a_raw) = 0 := by
    simp [wardFlux, S.hχ_bdry.1, S.hχ_bdry.2]
  rw [hbdry, intervalIntegral.integral_add hint1 hint2] at hftc
  have hneg : ∫ x in (-S.a_raw)..S.a_raw, f x * (-(S.q n x * S.r x)) =
      -(∫ x in (-S.a_raw)..S.a_raw, f x * (S.q n x * S.r x)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [hneg] at hftc
  linarith

/-- Relative density perturbation factor with the prescribed small-`D` base convention:
`0` for `D < activeThreshold`, and `D⁻¹ ∑_{n ∈ I} a_n ξ_{n,D} q_n(x)` for `D ≥ activeThreshold`. -/
def densityPerturbation (S : FiniteHeadDensitySource) (D : ℕ) (ω : ModeDraw S.I D) (x : ℝ) : ℝ :=
  if D < S.activeThreshold then 0
  else (D : ℝ)⁻¹ * ∑ n : S.I, modeAmplitude S.W n * midpointNormalVar D (ω n) * S.q n x

/-- Actual finite-head perturbed density `r_{D,ξ}(x) = r(x) (1 + δ_{D,ξ}(x))`. -/
def perturbedDensity (S : FiniteHeadDensitySource) (D : ℕ) (ω : ModeDraw S.I D) (x : ℝ) : ℝ :=
  S.r x * (1 + S.densityPerturbation D ω x)

lemma perturbedDensity_small_D (S : FiniteHeadDensitySource) {D : ℕ}
    (hD : D < S.activeThreshold) (ω : ModeDraw S.I D) (x : ℝ) :
    S.perturbedDensity D ω x = S.r x := by
  simp [perturbedDensity, densityPerturbation, hD]

lemma density_field_eligible (S : FiniteHeadDensitySource) {D : ℕ}
    (hD : S.activeThreshold ≤ D) :
    S.positivityThreshold ≤ D ∧ S.D_doi ≤ D :=
  ⟨le_trans (le_max_left _ _) hD, le_trans (le_max_right _ _) hD⟩

/-- Uniform half-bound `|δ_{D,ξ}(x)| ≤ 1/2` for ALL `D`, ALL draws `ω`,
and ALL `x ∈ [-a_raw, a_raw]`. -/
theorem densityPerturbation_abs_le_half (S : FiniteHeadDensitySource) (D : ℕ)
    (ω : ModeDraw S.I D) {x : ℝ} (hx : x ∈ Icc (-S.a_raw) S.a_raw) :
    |S.densityPerturbation D ω x| ≤ 1 / 2 := by
  unfold densityPerturbation
  split_ifs with hlt
  · norm_num
  · push_neg at hlt
    have hD_pos : S.positivityThreshold ≤ D := le_trans (le_max_left _ _) hlt
    have hD1 : 1 ≤ D := le_trans S.one_le_positivityThreshold hD_pos
    have hD_real_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
    have hD_real_pos : (0 : ℝ) < (D : ℝ) := by linarith
    have hD_ceil : (2 * S.headAmplitudeSum) ^ 2 ≤ (D : ℝ) := by
      have h1 : Nat.ceil ((2 * S.headAmplitudeSum) ^ 2) ≤ D :=
        le_trans (le_max_right _ _) hD_pos
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hsqrt : 2 * S.headAmplitudeSum ≤ Real.sqrt (D : ℝ) :=
      calc 2 * S.headAmplitudeSum
          = Real.sqrt ((2 * S.headAmplitudeSum) ^ 2) :=
            (Real.sqrt_sq (by linarith [S.headAmplitudeSum_nonneg])).symm
        _ ≤ Real.sqrt (D : ℝ) := Real.sqrt_le_sqrt hD_ceil
    have hsum_le : |∑ n : S.I, modeAmplitude S.W n * midpointNormalVar D (ω n) * S.q n x| ≤
        clipThreshold D * S.headAmplitudeSum := by
      calc |∑ n : S.I, modeAmplitude S.W n * midpointNormalVar D (ω n) * S.q n x|
          ≤ ∑ n : S.I, |modeAmplitude S.W n * midpointNormalVar D (ω n) * S.q n x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n : S.I, clipThreshold D * (modeAmplitude S.W n * S.Q_bd n) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (modeAmplitude_nonneg S.W n)]
            have h1 := midpointNormalVar_abs_le D (ω n)
            have h2 := S.hq_bound n n.2 x hx
            calc modeAmplitude S.W n * |midpointNormalVar D (ω n)| * |S.q n x|
                ≤ modeAmplitude S.W n * clipThreshold D * S.Q_bd n := by
                  apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (modeAmplitude_nonneg S.W n)) h2
                    (abs_nonneg _) (mul_nonneg (modeAmplitude_nonneg S.W n) (clipThreshold_nonneg D))
              _ = clipThreshold D * (modeAmplitude S.W n * S.Q_bd n) := by ring
        _ = clipThreshold D * S.headAmplitudeSum := by
            rw [← Finset.mul_sum]
            congr 1
            unfold headAmplitudeSum
            exact Finset.sum_coe_sort S.I (fun n => modeAmplitude S.W n * S.Q_bd n)
    have hpow : (D : ℝ)⁻¹ * clipThreshold D ≤ (Real.sqrt (D : ℝ))⁻¹ := by
      have h1 : (D : ℝ) ^ ((1 : ℝ) / 2) ≤ (D : ℝ) ^ ((7 : ℝ) / 8) :=
        Real.rpow_le_rpow_of_exponent_le hD_real_ge1 (by norm_num)
      have hsqrt_eq : Real.sqrt (D : ℝ) = (D : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (D : ℝ)
      have hprod : (D : ℝ) ^ ((7 : ℝ) / 8) * clipThreshold D = (D : ℝ) := by
        unfold clipThreshold
        rw [← Real.rpow_add hD_real_pos]
        norm_num
      have hpos78 : 0 < (D : ℝ) ^ ((7 : ℝ) / 8) := Real.rpow_pos_of_pos hD_real_pos _
      have hinv_eq : (D : ℝ)⁻¹ * clipThreshold D = ((D : ℝ) ^ ((7 : ℝ) / 8))⁻¹ := by
        field_simp [ne_of_gt hD_real_pos, ne_of_gt hpos78]
        linarith [hprod]
      rw [hinv_eq, hsqrt_eq]
      exact inv_anti₀ (Real.rpow_pos_of_pos hD_real_pos _) h1
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (D : ℝ)⁻¹ * |∑ n : S.I, modeAmplitude S.W n * midpointNormalVar D (ω n) * S.q n x|
        ≤ (D : ℝ)⁻¹ * (clipThreshold D * S.headAmplitudeSum) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((D : ℝ)⁻¹ * clipThreshold D) * S.headAmplitudeSum := by ring
      _ ≤ (Real.sqrt (D : ℝ))⁻¹ * S.headAmplitudeSum :=
          mul_le_mul_of_nonneg_right hpow S.headAmplitudeSum_nonneg
      _ ≤ 1 / 2 := by
          have hsqpos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_real_pos
          rw [inv_mul_eq_div, div_le_iff₀ hsqpos]
          linarith

/-- Two-sided positivity enclosure `(1/2) r(x) ≤ r_{D,ξ}(x) ≤ (3/2) r(x)` for every `D`,
every draw `ω`, and every `x ∈ [-a_raw, a_raw]`. -/
theorem perturbedDensity_bounds (S : FiniteHeadDensitySource) (D : ℕ)
    (ω : ModeDraw S.I D) {x : ℝ} (hx : x ∈ Icc (-S.a_raw) S.a_raw) :
    (1 / 2 : ℝ) * S.r x ≤ S.perturbedDensity D ω x ∧
      S.perturbedDensity D ω x ≤ (3 / 2 : ℝ) * S.r x := by
  have hδ := abs_le.mp (S.densityPerturbation_abs_le_half D ω hx)
  have hr := S.hr_nonneg x hx
  unfold perturbedDensity
  constructor <;> nlinarith

lemma perturbedDensity_nonneg (S : FiniteHeadDensitySource) (D : ℕ)
    (ω : ModeDraw S.I D) {x : ℝ} (hx : x ∈ Icc (-S.a_raw) S.a_raw) :
    0 ≤ S.perturbedDensity D ω x :=
  le_trans (mul_nonneg (by norm_num) (S.hr_nonneg x hx)) (S.perturbedDensity_bounds D ω hx).1

/-- Exact normalization `∫_{-a}^{a} r_{D,ξ}(x) dx = 1` for every `D` and every draw `ω`. -/
theorem perturbedDensity_integral_eq_one (S : FiniteHeadDensitySource) (D : ℕ)
    (ω : ModeDraw S.I D) :
    ∫ x in (-S.a_raw)..S.a_raw, S.perturbedDensity D ω x = 1 := by
  have hle : -S.a_raw ≤ S.a_raw := by linarith [S.ha_raw]
  unfold perturbedDensity densityPerturbation
  split_ifs with hlt
  · simp [S.hr_int_one]
  · have hrew : (fun x => S.r x * (1 + (D : ℝ)⁻¹ *
        ∑ n : S.I, modeAmplitude S.W n * midpointNormalVar D (ω n) * S.q n x)) =
        fun x => S.r x + (D : ℝ)⁻¹ * ∑ n : S.I,
          (modeAmplitude S.W n * midpointNormalVar D (ω n)) * (S.q n x * S.r x) := by
      ext x
      rw [mul_add, mul_one, mul_left_comm, Finset.mul_sum]
      congr 2; refine Finset.sum_congr rfl fun n _ => by ring
    rw [hrew]
    have hint_r : IntervalIntegrable S.r volume (-S.a_raw) S.a_raw :=
      S.hr_cont.intervalIntegrable_of_Icc hle
    have hint_term : ∀ n : S.I, IntervalIntegrable
        (fun x => (modeAmplitude S.W n * midpointNormalVar D (ω n)) * (S.q n x * S.r x))
        volume (-S.a_raw) S.a_raw :=
      fun n => (S.hqr_cont n n.2).intervalIntegrable_of_Icc hle |>.const_mul _
    have hint_sum : IntervalIntegrable (fun x => (D : ℝ)⁻¹ * ∑ n : S.I,
        (modeAmplitude S.W n * midpointNormalVar D (ω n)) * (S.q n x * S.r x))
        volume (-S.a_raw) S.a_raw := by
      simpa [Finset.sum_apply] using
        (IntervalIntegrable.sum (Finset.univ) fun n _ => hint_term n).const_mul ((D : ℝ)⁻¹)
    rw [intervalIntegral.integral_add hint_r hint_sum, S.hr_int_one,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finset_sum fun n _ => hint_term n]
    have hzero : ∑ n : S.I, ∫ x in (-S.a_raw)..S.a_raw,
        (modeAmplitude S.W n * midpointNormalVar D (ω n)) * (S.q n x * S.r x) = 0 := by
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [intervalIntegral.integral_const_mul, S.ward_zero_mean n.2, mul_zero]
    rw [hzero, mul_zero, add_zero]

/-- Exact centering `𝔼[r_{D,ξ}(x)] = r(x)` for EVERY `D` and every `x`. -/
theorem perturbedDensity_expect_eq_base (S : FiniteHeadDensitySource) (D : ℕ) (x : ℝ) :
    modeExpectR S.I D (fun ω => S.perturbedDensity D ω x) = S.r x := by
  have hC : modeExpect S.I D (fun ω => (S.perturbedDensity D ω x : ℂ)) = (S.r x : ℂ) := by
    unfold perturbedDensity densityPerturbation
    split_ifs with hlt
    · simp [modeExpect_const]
    · have hrew : (fun ω : ModeDraw S.I D =>
          ((S.r x * (1 + (D : ℝ)⁻¹ * ∑ n : S.I,
            modeAmplitude S.W n * midpointNormalVar D (ω n) * S.q n x) : ℝ) : ℂ)) =
          fun ω => (S.r x : ℂ) + ∑ n : S.I,
            (((S.r x * (D : ℝ)⁻¹ * modeAmplitude S.W n * S.q n x : ℝ) : ℂ) *
              (midpointNormalVar D (ω n) : ℂ)) := by
        ext ω
        push_cast
        rw [mul_add, mul_one, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun n _ => by ring
      rw [hrew, modeExpect_add, modeExpect_const, modeExpect_linear_eq_zero, add_zero]
  rw [modeExpect_ofReal] at hC
  exact Complex.ofReal_injective hC

/-- Full base scalar trace `τ[g(H_base)] = m ∫_{-a}^{a} g(E_q(x)) r(x) dx + ∫_{L_cut}^∞ ρ_tail g`,
explicitly retaining the deterministic high-energy tail. -/
def baseScalarTrace (S : FiniteHeadDensitySource) (g : ℝ → ℝ) : ℝ :=
  S.m * (∫ x in (-S.a_raw)..S.a_raw, g (S.E_q x) * S.r x) +
    ∫ E in Ioi S.L_cut, S.ρ_tail E * g E

/-- Full perturbed scalar trace `τ[g(H_{D,ξ})]` retaining the unchanged deterministic
high-energy tail above `L_cut`. -/
def scalarTrace (S : FiniteHeadDensitySource) (D : ℕ) (ω : ModeDraw S.I D) (g : ℝ → ℝ) : ℝ :=
  S.m * (∫ x in (-S.a_raw)..S.a_raw, g (S.E_q x) * S.perturbedDensity D ω x) +
    ∫ E in Ioi S.L_cut, S.ρ_tail E * g E

/-- Scaled linear row coefficient `V_n(g) = a_n ∫_{-a}^{a} g(E_q(x)) q_n(x) r(x) dx`
at receiving scale `κ = D / m`. -/
def scaledLinearRow (S : FiniteHeadDensitySource) (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  modeAmplitude S.W n * ∫ x in (-S.a_raw)..S.a_raw, g (S.E_q x) * (S.q n x * S.r x)

/-- Integration-by-parts representation of `scaledLinearRow` via `ward_ibp`. -/
theorem scaledLinearRow_eq_ibp (S : FiniteHeadDensitySource) {g : ℝ → ℝ} {n : ℕ} (hn : n ∈ S.I)
    {h' : ℝ → ℝ}
    (hh : ∀ x ∈ Icc (-S.a_raw) S.a_raw, HasDerivAt (fun t => g (S.E_q t)) (h' x) x)
    (hh'_cont : ContinuousOn h' (Icc (-S.a_raw) S.a_raw)) :
    S.scaledLinearRow g n =
      modeAmplitude S.W n *
        ∫ x in (-S.a_raw)..S.a_raw, h' x * wardFlux S.χ S.r (S.φ n) x := by
  unfold scaledLinearRow
  rw [S.ward_ibp hn hh hh'_cont]

/-- Exact linear decomposition of `scalarTrace` at receiving scale `κ = D / m`
(showing `Z_D = Z_base + κ⁻¹ ∑_I ξ_{n,D} V_n` with zero quadratic term `Z_{nn} = 0`). -/
theorem scalarTrace_exact_linear_decomp (S : FiniteHeadDensitySource) (D : ℕ)
    (ω : ModeDraw S.I D) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn (fun x => g (S.E_q x)) (Icc (-S.a_raw) S.a_raw)) :
    S.scalarTrace D ω g =
      S.baseScalarTrace g +
        if D < S.activeThreshold then 0
        else (S.receivingScale D)⁻¹ *
          ∑ n : S.I, midpointNormalVar D (ω n) * S.scaledLinearRow g n := by
  have hle : -S.a_raw ≤ S.a_raw := by linarith [S.ha_raw]
  unfold scalarTrace baseScalarTrace perturbedDensity densityPerturbation
  split_ifs with hlt
  · simp
  · have hrew : (fun x => g (S.E_q x) * (S.r x * (1 + (D : ℝ)⁻¹ *
        ∑ n : S.I, modeAmplitude S.W n * midpointNormalVar D (ω n) * S.q n x))) =
        fun x => g (S.E_q x) * S.r x + (D : ℝ)⁻¹ * ∑ n : S.I,
          (midpointNormalVar D (ω n) * modeAmplitude S.W n) *
            (g (S.E_q x) * (S.q n x * S.r x)) := by
      ext x
      rw [mul_add, mul_one, mul_add]
      congr 1
      calc g (S.E_q x) * (S.r x * ((D : ℝ)⁻¹ * ∑ n : S.I,
              modeAmplitude S.W n * midpointNormalVar D (ω n) * S.q n x))
          = (D : ℝ)⁻¹ * ((g (S.E_q x) * S.r x) * ∑ n : S.I,
              modeAmplitude S.W n * midpointNormalVar D (ω n) * S.q n x) := by ring
        _ = (D : ℝ)⁻¹ * ∑ n : S.I,
              (midpointNormalVar D (ω n) * modeAmplitude S.W n) *
                (g (S.E_q x) * (S.q n x * S.r x)) := by
            congr 1; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by ring
    rw [hrew]
    have hint_base : IntervalIntegrable (fun x => g (S.E_q x) * S.r x)
        volume (-S.a_raw) S.a_raw :=
      (hg_cont.mul S.hr_cont).intervalIntegrable_of_Icc hle
    have hint_term : ∀ n : S.I, IntervalIntegrable
        (fun x => (midpointNormalVar D (ω n) * modeAmplitude S.W n) *
          (g (S.E_q x) * (S.q n x * S.r x))) volume (-S.a_raw) S.a_raw :=
      fun n => ((hg_cont.mul (S.hqr_cont n n.2)).intervalIntegrable_of_Icc hle).const_mul _
    have hint_sum : IntervalIntegrable (fun x => (D : ℝ)⁻¹ * ∑ n : S.I,
        (midpointNormalVar D (ω n) * modeAmplitude S.W n) *
          (g (S.E_q x) * (S.q n x * S.r x))) volume (-S.a_raw) S.a_raw := by
      simpa [Finset.sum_apply] using
        (IntervalIntegrable.sum Finset.univ fun n _ => hint_term n).const_mul ((D : ℝ)⁻¹)
    rw [intervalIntegral.integral_add hint_base hint_sum,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finset_sum fun n _ => hint_term n]
    have hD_pos : (0 : ℝ) < (D : ℝ) := by
      have h1 : 1 ≤ D := le_trans S.one_le_activeThreshold (not_lt.mp hlt)
      exact_mod_cast h1
    have hscale : S.m * (D : ℝ)⁻¹ = (S.receivingScale D)⁻¹ := by
      unfold receivingScale
      rw [inv_div]
      ring
    have hsum_eq : ∑ n : S.I, ∫ x in (-S.a_raw)..S.a_raw,
        (midpointNormalVar D (ω n) * modeAmplitude S.W n) *
          (g (S.E_q x) * (S.q n x * S.r x)) =
        ∑ n : S.I, midpointNormalVar D (ω n) * S.scaledLinearRow g n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [intervalIntegral.integral_const_mul]
      unfold scaledLinearRow; ring
    rw [hsum_eq, mul_add, ← mul_assoc, hscale]
    ring

/-- Exact zero mean shift `𝔼[τ[g(H_{D,ξ})]] = τ[g(H_base)]` for EVERY `D`
(retaining the deterministic high-energy tail and small-`D` convention). -/
theorem scalarTrace_expect_eq_base (S : FiniteHeadDensitySource) (D : ℕ) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn (fun x => g (S.E_q x)) (Icc (-S.a_raw) S.a_raw)) :
    modeExpectR S.I D (fun ω => S.scalarTrace D ω g) = S.baseScalarTrace g := by
  have hC : modeExpect S.I D (fun ω => (S.scalarTrace D ω g : ℂ)) = (S.baseScalarTrace g : ℂ) := by
    have hrew : (fun ω : ModeDraw S.I D => (S.scalarTrace D ω g : ℂ)) =
        fun ω => (S.baseScalarTrace g : ℂ) +
          if D < S.activeThreshold then 0
          else ∑ n : S.I,
            ((((S.receivingScale D)⁻¹ * S.scaledLinearRow g n : ℝ) : ℂ) *
              (midpointNormalVar D (ω n) : ℂ)) := by
      ext ω
      rw [S.scalarTrace_exact_linear_decomp D ω hg_cont]
      split_ifs with hlt
      · simp
      · push_cast
        rw [Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun n _ => by ring
    rw [hrew, modeExpect_add, modeExpect_const]
    split_ifs with hlt
    · rw [modeExpect_const, add_zero]
    · rw [modeExpect_linear_eq_zero, add_zero]
  rw [modeExpect_ofReal] at hC
  exact Complex.ofReal_injective hC

end FiniteHeadDensitySource

end SixBirdsBH.Replica.Gravitational.ReplicaCoMoving
