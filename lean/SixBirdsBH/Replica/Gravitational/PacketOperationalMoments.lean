import SixBirdsBH.Replica.Gravitational.PacketOperationalFrame
import SixBirdsBH.Replica.Gravitational.PacketEulerReturn

/-!
# Family-Independent Eighth-Moment Bound, Both Packet Instantiations, and Thresholds

Derives the uniform centered eighth-moment bound `E[(L_w - κ)^8] ≤ B_w` for any compact
nonnegative `C^{24}` weight `w` normalized to `∫_1^2 w E * disk E = 1`, directly from
`tilted_laplace_bridge`, `one_sided_laplace_centered_moment` (at `c = κ`, `n = 8`), and
`cauchy_iteratedDeriv_zero_le` on the fixed circle `ρ_w = r_w / 2` (with zero new
continuum premises and zero unpaid positive exponential moments).

Instantiates the bound separately on:
1. the `1/(4N)` operational packet family (`opWeights`, producing `M_{8,N}` and threshold
   `1024 * M_{8,N} ≤ κ^8`), and
2. the `1/(2N)` canonical eight-packet family (`weights (N := 8)`, producing `M_{8,8}` and
   threshold `512 * M_{8,8} ≤ d_N * κ^8`).
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.PacketOperational

open MeasureTheory Set Filter Real
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame
open SixBirdsBH.Replica.Gravitational.PacketNative
open SixBirdsBH.Replica.Gravitational.PacketBG
open SixBirdsBH.Replica.Gravitational.PacketEuler
open scoped Topology BigOperators

set_option maxHeartbeats 1600000

/-- **Family-Independent Centered Eighth-Moment Theorem:**
For any nonnegative compact `C^{24}` weight `w` on `[1, 2]` with `∫_1^2 w E * disk E = 1`,
there is a finite constant `B ≥ 0` independent of `κ` such that for every `κ ≥ ci.κ₀`,
`E[(linearStat w - κ)^8] ≤ B`. Uses only the existing tilted contour expansion and
one-sided centered moment identity at `n = 8` on the fixed circle `ρ = td.r / 2`. -/
theorem normalized_weight_eighth_moment
    {K_src : ℝ} {dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ}
    {rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl}
    (ci : LimitingContourInterface dpp rh)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 24 w) (hnn : ∀ E, 0 ≤ w E)
    (hsupp : ∀ E ∉ Icc (1 : ℝ) 2, w E = 0)
    (hnorm : (∫ E in (1 : ℝ)..2, w E * disk E) = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ), ci.κ₀ ≤ κ →
      Integrable (fun s => (linearStat w s - κ) ^ 8) (dpp hκ hsrc).μ ∧
      (∫ s, (linearStat w s - κ) ^ 8 ∂(dpp hκ hsrc).μ) ≤ B := by
  let td := ci.tilted w hw hnn hsupp
  let ρ : ℝ := td.r / 2
  have hρ : 0 < ρ := half_pos td.hr
  have hρr : ρ < td.r := half_lt_self td.hr
  let A : ℝ := (1 / 2 : ℝ) * |td.C0| * ρ ^ 2 + td.B_G1 + td.B_rem + td.B_wall
  let B : ℝ := ((8 : ℕ).factorial : ℝ) * Real.exp A / ρ ^ 8
  refine ⟨B, by dsimp only [B]; positivity, fun {κ} hκ hsrc hκ₀ => ?_⟩
  have hκ1 : 1 ≤ κ := (ci.hK_src.trans ci.hκ₀).trans hκ₀
  have hκ_inv_le : κ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hκ1
  obtain ⟨hdiff, hlap⟩ := tilted_laplace_bridge hw hnn hsupp td hκ hsrc hκ₀
  have hcm := one_sided_laplace_centered_moment (linearStat_measurable hw.continuous)
    (linearStat_nonneg hnn) td.hr hdiff hlap κ 8
  refine ⟨hcm.1, ?_⟩
  rw [hcm.2]
  let H : ℂ → ℂ := fun z => Complex.exp (td.logDet κ z - (κ : ℂ) * z)
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 td.r) :=
    Complex.differentiable_exp.differentiableOn.comp
      (hdiff.sub (differentiableOn_id.const_mul (κ : ℂ))) (mapsTo_univ _ _)
  have hH_sph : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖H z‖ ≤ Real.exp A := fun z hz => by
    have hzn : ‖z‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hzb : z ∈ Metric.ball (0 : ℂ) td.r :=
      Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hρr) hz
    have hexp_eq : td.logDet κ z - (κ : ℂ) * z =
        (1 / 2 : ℂ) * (td.C0 : ℂ) * z ^ 2 + (κ : ℂ)⁻¹ * td.G1 z + td.rem κ z := by
      rw [td.hExpand κ hκ₀ z hzb, hnorm]; push_cast; ring
    have hterm1 : ‖(1 / 2 : ℂ) * (td.C0 : ℂ) * z ^ 2‖ = (1 / 2 : ℝ) * |td.C0| * ρ ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow, hzn, Complex.norm_real, Real.norm_eq_abs,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hterm2 : ‖(κ : ℂ)⁻¹ * td.G1 z‖ ≤ td.B_G1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hκ.le]
      calc κ⁻¹ * ‖td.G1 z‖ ≤ 1 * td.B_G1 :=
            mul_le_mul hκ_inv_le (td.hG1_bound z hzb) (norm_nonneg _) zero_le_one
        _ = td.B_G1 := one_mul _
    have hterm3 : ‖td.rem κ z‖ ≤ td.B_rem + td.B_wall := by
      have h1 := td.hRem_bound κ hκ₀ z hzb
      have hsq : κ⁻¹ ^ 2 ≤ 1 := by
        rw [sq]; exact (mul_le_mul hκ_inv_le hκ_inv_le (inv_nonneg.mpr hκ.le) zero_le_one).trans_eq (one_mul _)
      have hexp1 : Real.exp (-ci.c_wall * κ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ci.hc_wall, hκ])
      have hb1 : td.B_rem * κ⁻¹ ^ 2 ≤ td.B_rem :=
        (mul_le_mul_of_nonneg_left hsq td.hB_rem).trans_eq (mul_one _)
      have hb2 : td.B_wall * Real.exp (-ci.c_wall * κ) ≤ td.B_wall :=
        (mul_le_mul_of_nonneg_left hexp1 td.hB_wall).trans_eq (mul_one _)
      linarith
    have harg : ‖td.logDet κ z - (κ : ℂ) * z‖ ≤ A := by
      rw [hexp_eq]
      have h1 := norm_add_le ((1 / 2 : ℂ) * (td.C0 : ℂ) * z ^ 2 + (κ : ℂ)⁻¹ * td.G1 z) (td.rem κ z)
      have h2 := norm_add_le ((1 / 2 : ℂ) * (td.C0 : ℂ) * z ^ 2) ((κ : ℂ)⁻¹ * td.G1 z)
      dsimp only [A]; linarith
    dsimp only [H]
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans harg)
  have hcauchy := cauchy_iteratedDeriv_zero_le hρ hρr hH_diff hH_sph 8
  exact (Complex.re_le_norm _).trans hcauchy

/-- **Normalized Sum-of-Eighth-Powers Moment Bound for Any Fixed Finite Packet Family:**
Sums `normalized_weight_eighth_moment` over `j : Fin N` and factors out `κ^(-8 : ℤ)`. -/
theorem normalized_family_eighth_moment (N : ℕ)
    {K_src : ℝ} {dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ}
    {rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl}
    (ci : LimitingContourInterface dpp rh)
    (w : Fin N → ℝ → ℝ)
    (hw : ∀ j, ContDiff ℝ 24 (w j))
    (hnn : ∀ j E, 0 ≤ w j E)
    (hsupp : ∀ j, ∀ E ∉ Icc (1 : ℝ) 2, w j E = 0)
    (hnorm : ∀ j, (∫ E in (1 : ℝ)..2, w j E * disk E) = 1) :
    ∃ M8 : ℝ, 0 ≤ M8 ∧ ∀ {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ), ci.κ₀ ≤ κ →
      Integrable (fun s => ∑ j : Fin N, (κ⁻¹ * linearStat (w j) s - 1) ^ 8) (dpp hκ hsrc).μ ∧
      (∫ s, (∑ j : Fin N, (κ⁻¹ * linearStat (w j) s - 1) ^ 8) ∂(dpp hκ hsrc).μ) ≤
        M8 * κ ^ (-8 : ℤ) := by
  have heach : ∀ j : Fin N, ∃ B : ℝ, 0 ≤ B ∧ ∀ {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ), ci.κ₀ ≤ κ →
      Integrable (fun s => (linearStat (w j) s - κ) ^ 8) (dpp hκ hsrc).μ ∧
      (∫ s, (linearStat (w j) s - κ) ^ 8 ∂(dpp hκ hsrc).μ) ≤ B :=
    fun j => normalized_weight_eighth_moment ci (hw j) (hnn j) (hsupp j) (hnorm j)
  choose Bj hBj_nn hBj using heach
  let M8 : ℝ := ∑ j : Fin N, Bj j
  refine ⟨M8, Finset.sum_nonneg fun j _ => hBj_nn j, fun {κ} hκ hsrc hκ₀ => ?_⟩
  have hpow8 : κ ^ (-8 : ℤ) = κ⁻¹ ^ 8 := by rw [zpow_neg, zpow_ofNat, inv_pow]
  have hterm_eq : ∀ j : Fin N, (fun s => (κ⁻¹ * linearStat (w j) s - 1) ^ 8) =
      fun s => κ⁻¹ ^ 8 * (linearStat (w j) s - κ) ^ 8 := fun j => funext fun s => by
    have h1 : κ⁻¹ * linearStat (w j) s - 1 = κ⁻¹ * (linearStat (w j) s - κ) := by field_simp [hκ.ne']
    rw [h1, mul_pow]
  have hint_j : ∀ j : Fin N, Integrable (fun s => (κ⁻¹ * linearStat (w j) s - 1) ^ 8) (dpp hκ hsrc).μ :=
    fun j => by rw [hterm_eq j]; exact (hBj j hκ hsrc hκ₀).1.const_mul _
  refine ⟨integrable_finset_sum _ fun j _ => hint_j j, ?_⟩
  rw [integral_finset_sum _ fun j _ => hint_j j, hpow8]
  calc ∑ j : Fin N, ∫ s, (κ⁻¹ * linearStat (w j) s - 1) ^ 8 ∂(dpp hκ hsrc).μ
      = ∑ j : Fin N, κ⁻¹ ^ 8 * ∫ s, (linearStat (w j) s - κ) ^ 8 ∂(dpp hκ hsrc).μ :=
        Finset.sum_congr rfl fun j _ => by rw [hterm_eq j, integral_const_mul]
    _ ≤ ∑ j : Fin N, κ⁻¹ ^ 8 * Bj j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hBj j hκ hsrc hκ₀).2 (by positivity)
    _ = M8 * κ⁻¹ ^ 8 := by rw [← Finset.mul_sum, mul_comm]

/-- **Instantiation 1 (`1/(4N)` Operational Packet Family):**
Fixed-`N` eighth-moment budget `M_{8,N}` for `opWeights`. -/
theorem operational_family_eighth_moment (N : ℕ)
    {K_src : ℝ} {dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ}
    {rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl}
    (ci : LimitingContourInterface dpp rh) :
    ∃ M8 : ℝ, 0 ≤ M8 ∧ ∀ {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ), ci.κ₀ ≤ κ →
      Integrable (fun s => ∑ j : Fin N, (opWeights κ s j - 1) ^ 8) (dpp hκ hsrc).μ ∧
      (∫ s, (∑ j : Fin N, (opWeights κ s j - 1) ^ 8) ∂(dpp hκ hsrc).μ) ≤ M8 * κ ^ (-8 : ℤ) := by
  simpa only [opWeights, PacketEuler.linearStat] using
    normalized_family_eighth_moment N ci (opWeight (N := N))
      opWeight_contDiff24 opWeight_nonneg opWeight_supp opWeight_disk_integral

/-- **Instantiation 2 (`1/(2N)` Canonical Eight-Packet Family):**
Separate eighth-moment budget `M_{8,8}` for `CanonicalPacketFrame.weights (N := 8)`. -/
theorem canonical_eight_packet_eighth_moment
    {K_src : ℝ} {dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ}
    {rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl}
    (ci : LimitingContourInterface dpp rh) :
    ∃ M8 : ℝ, 0 ≤ M8 ∧ ∀ {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ), ci.κ₀ ≤ κ →
      Integrable (fun s => ∑ j : Fin 8, (weights (N := 8) κ s j - 1) ^ 8) (dpp hκ hsrc).μ ∧
      (∫ s, (∑ j : Fin 8, (weights (N := 8) κ s j - 1) ^ 8) ∂(dpp hκ hsrc).μ) ≤ M8 * κ ^ (-8 : ℤ) := by
  simpa only [weights, eightPacketWeight, PacketEuler.linearStat] using
    normalized_family_eighth_moment 8 ci eightPacketWeight
      eightPacketWeight_contDiff24 eightPacketWeight_nonneg eightPacketWeight_supp
      eightPacketWeight_disk_integral

/-- **Operational Box Threshold Arithmetic (`1024 * M_{8,N} ≤ κ^8`):**
Distinct from the master denominator threshold `512 * M_{8,8} ≤ d_N * κ^8`. -/
theorem threshold_operational_box {M8 κ : ℝ} (hκ : max 1 (1024 * M8) ≤ κ) :
    1024 * M8 ≤ κ ^ (8 : ℕ) := by
  have h1 : 1 ≤ κ := (le_max_left _ _).trans hκ
  have h2 : 1024 * M8 ≤ κ := (le_max_right _ _).trans hκ
  have hle : κ ≤ κ ^ (8 : ℕ) := by
    calc κ = κ ^ (1 : ℕ) := (pow_one κ).symm
      _ ≤ κ ^ (8 : ℕ) := pow_le_pow_right₀ h1 (by norm_num)
  exact h2.trans hle

/-- **Master Boxed-Euler Threshold Arithmetic (`512 * M_{8,8} ≤ d_N * κ^8`):**
Distinct from the operational Haar threshold `1024 * M_{8,N} ≤ κ^8`. -/
theorem threshold_master_box {M8 d_N κ : ℝ} (hdN : 0 < d_N)
    (hκ : max 1 (512 * M8 / d_N) ≤ κ) :
    512 * M8 ≤ d_N * κ ^ (8 : ℕ) := by
  have h1 : 1 ≤ κ := (le_max_left _ _).trans hκ
  have h2 : 512 * M8 / d_N ≤ κ := (le_max_right _ _).trans hκ
  have hle : κ ≤ κ ^ (8 : ℕ) := by
    calc κ = κ ^ (1 : ℕ) := (pow_one κ).symm
      _ ≤ κ ^ (8 : ℕ) := pow_le_pow_right₀ h1 (by norm_num)
  exact (div_le_iff₀ hdN).mp (h2.trans hle) |> fun h => by linarith

end SixBirdsBH.Replica.Gravitational.PacketOperational
