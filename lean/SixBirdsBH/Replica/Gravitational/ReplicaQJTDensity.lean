import SixBirdsBH.Replica.Gravitational.BohrSpectralQuantiles
import SixBirdsBH.Replica.Gravitational.ThermalUVDensity
import SixBirdsBH.Replica.Gravitational.ReplicaPhysicalSourceSpec

/-!
# Literal Prescribed `q`-JT Scalar Density, Pullback Calibration, and Uniform Bounds

Supplies the literal raw `q`-Hermite density `r_k = bohrRawQDensity (mesh k)`, smooth positive
profile `h_k = bohrRawQProfile (mesh k)`, and one-bank edge mass `m_k = (canonicalHeatEdgeFactor (mesh k))⁻¹`
for `PrescribedQJTData`, proving:
1. Continuity, nonnegativity, unit integral, open-interval positivity, `C¹` regularity, and exact
   angle factorization `hr_fac`.
2. Exact calibrated angle pullback `m_k r_k(a_k cos(ℓ_k s)) a_k ℓ_k sin(ℓ_k s) = canonicalQEdgeDensity ℓ_k s`.
3. Divergence `m_k → ∞`, uniform small-`s` lower bound `(8 / π³) s² ≤ ρ_k(s)` on `(0, 1]`,
   uniform upper bounds `ρ_k(s) ≤ e² ρ(s)` and `ρ_k(s) ≤ C_hi s²` on `(0, 1]`,
   exponential envelope `ρ_k(s) ≤ e² (1 + s) exp(2π s)`, and pointwise limit `ρ_k(s) → diracRhoS s`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.ReplicaCoMoving

open Filter Topology MeasureTheory Set
open SixBirdsBH.Replica SixBirdsBH.Replica.Gravitational
open scoped BigOperators

/-! ### Section 1: Literal Definitions and Identity Checks -/

/-- Mesh sequence `ℓ_k = 1 / (k + 1)` shared with `PhysicalSourceSequence.mesh`. -/
abbrev qjtMesh (k : ℕ) : ℝ := PhysicalSourceSequence.mesh k

lemma qjtMesh_pos (k : ℕ) : 0 < qjtMesh k := PhysicalSourceSequence.mesh_pos k

lemma qjtMesh_le_one (k : ℕ) : qjtMesh k ≤ 1 := by
  unfold qjtMesh PhysicalSourceSequence.mesh
  rw [div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  linarith

lemma qjtMesh_tendsto_nhdsWithin : Tendsto qjtMesh atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · unfold qjtMesh PhysicalSourceSequence.mesh
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · exact Eventually.of_forall fun k => qjtMesh_pos k

lemma qjtQ_eq_canonicalHeatQ (k : ℕ) : qjtQ k = canonicalHeatQ (qjtMesh k) := rfl

lemma qjtARaw_eq_bohrRawRadius (k : ℕ) : qjtARaw k = bohrRawRadius (qjtMesh k) := rfl

lemma canonicalEdgeDensity_eq_diracRhoS (s : ℝ) : canonicalEdgeDensity s = diracRhoS s := rfl

/-- Literal raw `q`-Hermite equilibrium density `r_k` at mesh `ℓ_k`. -/
def qjtRawR (k : ℕ) (x : ℝ) : ℝ := bohrRawQDensity (qjtMesh k) x

/-- Literal smooth raw `q`-Hermite profile `h_k` at mesh `ℓ_k`. -/
def qjtRawH (k : ℕ) (x : ℝ) : ℝ := bohrRawQProfile (qjtMesh k) x

/-- Literal one-bank edge mass `m_k = B_k⁻¹ = (ℓ_k (q_k; q_k)_∞³ (1 - q_k)²)⁻¹`. -/
def qjtEdgeMass (k : ℕ) : ℝ := (canonicalHeatEdgeFactor (qjtMesh k))⁻¹

/-! ### Section 2: Continuity, Positivity, Normalization, Regularity, and Factorization -/

theorem qjtRawR_continuous (k : ℕ) : Continuous (qjtRawR k) := by
  unfold qjtRawR bohrRawQDensity
  exact ((bohr_raw_q_profile_smooth (qjtMesh_pos k)).continuous.mul
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).div_const _

theorem qjtRawR_cont (k : ℕ) :
    ContinuousOn (qjtRawR k) (Icc (-(qjtARaw k)) (qjtARaw k)) :=
  (qjtRawR_continuous k).continuousOn

theorem qjtRawR_nonneg_all (k : ℕ) (x : ℝ) : 0 ≤ qjtRawR k x := by
  by_cases hx : |x| < bohrRawRadius (qjtMesh k)
  · exact ((bohr_raw_q_density_support (qjtMesh_pos k)).1.mpr hx).le
  · rw [qjtRawR, (bohr_raw_q_density_support (qjtMesh_pos k)).2 (le_of_not_gt hx)]

theorem qjtRawR_nonneg (k : ℕ) {x : ℝ} (_hx : x ∈ Icc (-(qjtARaw k)) (qjtARaw k)) :
    0 ≤ qjtRawR k x :=
  qjtRawR_nonneg_all k x

theorem qjtRawR_pos_open (k : ℕ) {x : ℝ} (hx : x ∈ Ioo (-(qjtARaw k)) (qjtARaw k)) :
    0 < qjtRawR k x :=
  (bohr_raw_q_density_support (qjtMesh_pos k)).1.mpr (abs_lt.mpr ⟨hx.1, hx.2⟩)

theorem qjtRawH_pos_open (k : ℕ) {x : ℝ} (hx : x ∈ Ioo (-(qjtARaw k)) (qjtARaw k)) :
    0 < qjtRawH k x :=
  bohr_raw_q_profile_positive (qjtMesh_pos k) (abs_lt.mpr ⟨hx.1, hx.2⟩).le

theorem qjtRawH_C1 (k : ℕ) :
    ContDiffOn ℝ 1 (qjtRawH k) (Ioo (-(qjtARaw k)) (qjtARaw k)) :=
  ((bohr_raw_q_profile_smooth (qjtMesh_pos k)).of_le (by simp)).contDiffOn

theorem qjtRawR_C1 (k : ℕ) :
    ContDiffOn ℝ 1 (qjtRawR k) (Ioo (-(qjtARaw k)) (qjtARaw k)) := by
  unfold qjtRawR bohrRawQDensity
  have hsq_pos : ∀ x ∈ Ioo (-(qjtARaw k)) (qjtARaw k), (bohrRawRadius (qjtMesh k)) ^ 2 - x ^ 2 ≠ 0 := by
    intro x hx
    have habs : |x| < bohrRawRadius (qjtMesh k) := abs_lt.mpr ⟨hx.1, hx.2⟩
    have hlt : x ^ 2 < (bohrRawRadius (qjtMesh k)) ^ 2 :=
      sq_lt_sq.mpr (by simpa [abs_of_pos (show 0 < bohrRawRadius (qjtMesh k) from qjtARaw_pos k)] using habs)
    linarith
  have hsqrt : ContDiffOn ℝ 1 (fun x : ℝ => Real.sqrt ((bohrRawRadius (qjtMesh k)) ^ 2 - x ^ 2))
      (Ioo (-(qjtARaw k)) (qjtARaw k)) :=
    (contDiffOn_const.sub (contDiffOn_id.pow 2)).sqrt hsq_pos
  exact ((qjtRawH_C1 k).mul hsqrt).div_const _

theorem qjtRawR_int_one (k : ℕ) :
    ∫ x in (-(qjtARaw k))..(qjtARaw k), qjtRawR k x = 1 :=
  (BohrSpectralQuantiles.cumulative_geometry (qjtMesh_pos k)).2.2.2

theorem qjtRawR_fac (k : ℕ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (Real.pi / qjtMesh k)) :
    qjtRawR k (qjtARaw k * Real.cos (qjtMesh k * s)) =
      (qjtARaw k / (2 * Real.pi)) * qjtRawH k (qjtARaw k * Real.cos (qjtMesh k * s)) *
        Real.sin (qjtMesh k * s) := by
  have hm := qjtMesh_pos k
  have ha := qjtARaw_pos k
  have hθ0 : 0 ≤ qjtMesh k * s := mul_nonneg hm.le hs.1.le
  have hθpi : qjtMesh k * s ≤ Real.pi := by
    have := (mul_lt_mul_of_pos_left hs.2 hm).le
    rwa [mul_div_cancel₀ _ hm.ne'] at this
  have hsin : 0 ≤ Real.sin (qjtMesh k * s) := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
  have hsq : (qjtARaw k) ^ 2 - (qjtARaw k * Real.cos (qjtMesh k * s)) ^ 2 =
      (qjtARaw k * Real.sin (qjtMesh k * s)) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (qjtMesh k * s)]
  unfold qjtRawR qjtRawH bohrRawQDensity
  rw [← qjtARaw_eq_bohrRawRadius k, hsq, Real.sqrt_sq (mul_nonneg ha.le hsin)]
  ring

/-! ### Section 3: Exact Calibrated Pullback, Mass Divergence, and Uniform Density Bounds -/

theorem qjtEdgeMass_pos (k : ℕ) : 0 < qjtEdgeMass k :=
  inv_pos.mpr (canonical_heat_edge_factor_range (qjtMesh k) (qjtMesh_pos k) (qjtMesh_le_one k)).1

theorem canonicalHeatEdgeFactor_le_cube {lam : ℝ} (hl : 0 < lam) :
    canonicalHeatEdgeFactor lam ≤ lam ^ 3 := by
  unfold canonicalHeatEdgeFactor
  have hP := canonical_heat_pochhammer_range lam hl
  have hq_nn : 0 ≤ 1 - canonicalHeatQ lam :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl.le))
  have hq_le : 1 - canonicalHeatQ lam ≤ lam := by
    unfold canonicalHeatQ; linarith [Real.add_one_le_exp (-lam)]
  have hP3 : canonicalHeatPochhammer lam ^ 3 ≤ 1 := pow_le_one₀ hP.1.le hP.2
  have hq2 : (1 - canonicalHeatQ lam) ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hq_nn hq_le 2
  calc lam * canonicalHeatPochhammer lam ^ 3 * (1 - canonicalHeatQ lam) ^ 2
      ≤ lam * 1 * lam ^ 2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hP3 hl.le) hq2 (sq_nonneg _) (by positivity)
    _ = lam ^ 3 := by ring

theorem qjtEdgeMass_ge_cube (k : ℕ) : ((k : ℝ) + 1) ^ 3 ≤ qjtEdgeMass k := by
  unfold qjtEdgeMass
  have hpos := (canonical_heat_edge_factor_range (qjtMesh k) (qjtMesh_pos k) (qjtMesh_le_one k)).1
  have hle := canonicalHeatEdgeFactor_le_cube (qjtMesh_pos k)
  calc ((k : ℝ) + 1) ^ 3 = (qjtMesh k ^ 3)⁻¹ := by
        unfold qjtMesh PhysicalSourceSequence.mesh; rw [one_div, inv_pow, inv_inv]
    _ ≤ (canonicalHeatEdgeFactor (qjtMesh k))⁻¹ := inv_anti₀ hpos hle

theorem qjtEdgeMass_tendsto_atTop : Tendsto qjtEdgeMass atTop atTop := by
  refine tendsto_atTop_mono qjtEdgeMass_ge_cube ?_
  have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp h1

/-- Exact calibrated angle-coordinate pullback onto `canonicalQEdgeDensity (qjtMesh k) s`. -/
theorem qjtRawR_pullback_eq (k : ℕ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (Real.pi / qjtMesh k)) :
    qjtEdgeMass k * qjtRawR k (qjtARaw k * Real.cos (qjtMesh k * s)) *
        qjtARaw k * qjtMesh k * Real.sin (qjtMesh k * s) =
      canonicalQEdgeDensity (qjtMesh k) s := by
  have hm := qjtMesh_pos k
  have hθ0 : 0 ≤ qjtMesh k * s := mul_nonneg hm.le hs.1.le
  have hθpi : qjtMesh k * s ≤ Real.pi := by
    have := (mul_lt_mul_of_pos_left hs.2 hm).le
    rwa [mul_div_cancel₀ _ hm.ne'] at this
  have hpull := bohr_raw_q_density_angle_pullback (qjtMesh k) s hm hθ0 hθpi
  have hcal := canonical_q_edge_density_calibration (qjtMesh k) s hm
  have hB : canonicalHeatEdgeFactor (qjtMesh k) ≠ 0 :=
    (canonical_heat_edge_factor_range (qjtMesh k) hm (qjtMesh_le_one k)).1.ne'
  calc qjtEdgeMass k * qjtRawR k (qjtARaw k * Real.cos (qjtMesh k * s)) *
          qjtARaw k * qjtMesh k * Real.sin (qjtMesh k * s)
      = qjtEdgeMass k * (bohrRawQDensity (qjtMesh k) (bohrRawRadius (qjtMesh k) * Real.cos (qjtMesh k * s)) *
          (bohrRawRadius (qjtMesh k) * qjtMesh k * Real.sin (qjtMesh k * s))) := by
        unfold qjtRawR; rw [← qjtARaw_eq_bohrRawRadius k]; ring
    _ = qjtEdgeMass k * canonicalQEdgeProbabilityDensity (qjtMesh k) s := by rw [hpull]
    _ = qjtEdgeMass k * (canonicalHeatEdgeFactor (qjtMesh k) * canonicalQEdgeDensity (qjtMesh k) s) := by rw [hcal]
    _ = canonicalQEdgeDensity (qjtMesh k) s := by unfold qjtEdgeMass; field_simp [hB]

lemma canonicalQGammaModSq_one_le_one {lam : ℝ} (hl : 0 < lam) (t : ℝ) :
    canonicalQGammaModSq lam 1 t ≤ 1 := by
  unfold canonicalQGammaModSq
  rw [canonical_log_q_gamma_one, mul_zero, zero_sub, Real.exp_le_one_iff]
  refine neg_nonpos.mpr (tsum_nonneg fun n => ?_)
  exact (ThermalUV.comparison lam t hl n).1

lemma canonicalQGammaModSq_one_pos (lam t : ℝ) :
    0 < canonicalQGammaModSq lam 1 t := by
  unfold canonicalQGammaModSq; exact Real.exp_pos _

/-- **Discriminating uniform small-`s` lower bound:**
for `0 < lam ≤ 1` and `0 < s ≤ 1`, `(8 / π³) s² ≤ canonicalQEdgeDensity lam s`. -/
theorem canonicalQEdgeDensity_ge_on_Ioc {lam s : ℝ}
    (hl : 0 < lam) (hl1 : lam ≤ 1) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (8 / Real.pi ^ 3) * s ^ 2 ≤ canonicalQEdgeDensity lam s := by
  have h1q_pos : 0 < 1 - canonicalHeatQ lam :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))
  have h1q_le : 1 - canonicalHeatQ lam ≤ lam := by
    unfold canonicalHeatQ; linarith [Real.add_one_le_exp (-lam)]
  have hls_le : lam * s ≤ Real.pi / 2 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hsin_lb : (2 / Real.pi) * (lam * s) ≤ Real.sin (lam * s) :=
    Real.mul_le_sin (mul_nonneg hl.le hs0.le) hls_le
  have hnum_lb : (4 / Real.pi) * s ≤ 2 * Real.sin (lam * s) / (1 - canonicalHeatQ lam) := by
    rw [le_div_iff₀ h1q_pos]
    calc (4 / Real.pi) * s * (1 - canonicalHeatQ lam)
        ≤ (4 / Real.pi) * s * lam := mul_le_mul_of_nonneg_left h1q_le (by positivity)
      _ = 2 * ((2 / Real.pi) * (lam * s)) := by ring
      _ ≤ 2 * Real.sin (lam * s) := mul_le_mul_of_nonneg_left hsin_lb zero_le_two
  have hnum_sq : ((4 / Real.pi) * s) ^ 2 ≤ (2 * Real.sin (lam * s) / (1 - canonicalHeatQ lam)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hnum_lb 2
  have hgam_pos := canonicalQGammaModSq_one_pos lam (2 * s)
  have hgam_le := canonicalQGammaModSq_one_le_one hl (2 * s)
  unfold canonicalQEdgeDensity
  calc (8 / Real.pi ^ 3) * s ^ 2
      = ((4 / Real.pi) * s) ^ 2 / (2 * Real.pi * 1) := by field_simp [Real.pi_pos.ne']; ring
    _ ≤ (2 * Real.sin (lam * s) / (1 - canonicalHeatQ lam)) ^ 2 / (2 * Real.pi * canonicalQGammaModSq lam 1 (2 * s)) :=
        div_le_div₀ (sq_nonneg _) hnum_sq (by positivity)
          (mul_le_mul_of_nonneg_left hgam_le (by positivity))

/-- Uniform upper bound `canonicalQEdgeDensity lam s ≤ e² diracRhoS s` for `0 < lam ≤ 1, s > 0`. -/
theorem canonicalQEdgeDensity_le_exp_two {lam s : ℝ}
    (hl : 0 < lam) (hl1 : lam ≤ 1) (hs : 0 < s) :
    canonicalQEdgeDensity lam s ≤ Real.exp 2 * diracRhoS s :=
  ThermalUV.density_le hl hl1 hs

lemma diracRhoS_le_sq_on_Icc {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    diracRhoS s ≤ (2 * Real.exp (2 * Real.pi) / Real.pi) * s ^ 2 := by
  have hsinh : Real.sinh (2 * Real.pi * s) ≤ 2 * Real.pi * s * Real.exp (2 * Real.pi) := by
    -- `sinh x = (e^x - e^{-x})/2 ≤ x * e^x` for `x ≥ 0`, and `e^{2π s} ≤ e^{2π}` for `s ≤ 1`.
    have hx0 : 0 ≤ 2 * Real.pi * s := by positivity
    have hx_le : 2 * Real.pi * s ≤ 2 * Real.pi := by nlinarith [Real.pi_pos]
    have h1 : Real.sinh (2 * Real.pi * s) ≤ (2 * Real.pi * s) * Real.exp (2 * Real.pi * s) := by
      have h2 : Real.exp (2 * Real.pi * s) - Real.exp (-(2 * Real.pi * s)) ≤
          2 * (2 * Real.pi * s) * Real.exp (2 * Real.pi * s) := by
        have h2x : 1 - 2 * (2 * Real.pi * s) ≤ Real.exp (-(2 * (2 * Real.pi * s))) := by
          linarith [Real.add_one_le_exp (-(2 * (2 * Real.pi * s)))]
        have hmul2 : (1 - 2 * (2 * Real.pi * s)) * Real.exp (2 * Real.pi * s) ≤ Real.exp (-(2 * Real.pi * s)) := by
          calc (1 - 2 * (2 * Real.pi * s)) * Real.exp (2 * Real.pi * s)
              ≤ Real.exp (-(2 * (2 * Real.pi * s))) * Real.exp (2 * Real.pi * s) :=
                mul_le_mul_of_nonneg_right h2x (Real.exp_pos _).le
            _ = Real.exp (-(2 * Real.pi * s)) := by rw [← Real.exp_add]; congr 1; ring
        linarith
      rw [Real.sinh_eq]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx_le) hx0)
  unfold diracRhoS
  calc s * Real.sinh (2 * Real.pi * s) / Real.pi ^ 2
      ≤ s * (2 * Real.pi * s * Real.exp (2 * Real.pi)) / Real.pi ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsinh hs0) (by positivity)
    _ = (2 * Real.exp (2 * Real.pi) / Real.pi) * s ^ 2 := by
        field_simp [Real.pi_pos.ne']

/-- Uniform small-`s` quadratic upper bound on `(0, 1]`. -/
theorem canonicalQEdgeDensity_le_sq_on_Ioc {lam s : ℝ}
    (hl : 0 < lam) (hl1 : lam ≤ 1) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    canonicalQEdgeDensity lam s ≤ (2 * Real.exp (2 + 2 * Real.pi) / Real.pi) * s ^ 2 := by
  calc canonicalQEdgeDensity lam s
      ≤ Real.exp 2 * diracRhoS s := canonicalQEdgeDensity_le_exp_two hl hl1 hs0
    _ ≤ Real.exp 2 * ((2 * Real.exp (2 * Real.pi) / Real.pi) * s ^ 2) :=
        mul_le_mul_of_nonneg_left (diracRhoS_le_sq_on_Icc hs0.le hs1) (Real.exp_pos _).le
    _ = (2 * Real.exp (2 + 2 * Real.pi) / Real.pi) * s ^ 2 := by
        rw [Real.exp_add]; ring

/-- Exponential envelope for `diracRhoS` and `canonicalQEdgeDensity`. -/
theorem diracRhoS_le_exp_envelope {s : ℝ} (hs : 0 ≤ s) :
    diracRhoS s ≤ (1 + s) * Real.exp (2 * Real.pi * s) := by
  have hsinh : Real.sinh (2 * Real.pi * s) ≤ Real.exp (2 * Real.pi * s) := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (2 * Real.pi * s), Real.exp_pos (-(2 * Real.pi * s))]
  have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  unfold diracRhoS
  calc s * Real.sinh (2 * Real.pi * s) / Real.pi ^ 2
      ≤ s * Real.exp (2 * Real.pi * s) / 1 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsinh hs) zero_lt_one hpi2
    _ = s * Real.exp (2 * Real.pi * s) := div_one _
    _ ≤ (1 + s) * Real.exp (2 * Real.pi * s) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem canonicalQEdgeDensity_le_exp_envelope {lam s : ℝ}
    (hl : 0 < lam) (hl1 : lam ≤ 1) (hs : 0 < s) :
    canonicalQEdgeDensity lam s ≤ Real.exp 2 * (1 + s) * Real.exp (2 * Real.pi * s) := by
  calc canonicalQEdgeDensity lam s
      ≤ Real.exp 2 * diracRhoS s := canonicalQEdgeDensity_le_exp_two hl hl1 hs
    _ ≤ Real.exp 2 * ((1 + s) * Real.exp (2 * Real.pi * s)) :=
        mul_le_mul_of_nonneg_left (diracRhoS_le_exp_envelope hs.le) (Real.exp_pos _).le
    _ = Real.exp 2 * (1 + s) * Real.exp (2 * Real.pi * s) := by ring

theorem canonicalQEdgeDensity_tendsto_diracRhoS {s : ℝ} (hs : 0 < s) :
    Tendsto (fun k : ℕ => canonicalQEdgeDensity (qjtMesh k) s) atTop (𝓝 (diracRhoS s)) :=
  (canonical_q_edge_density_tendsto s hs).comp qjtMesh_tendsto_nhdsWithin

/-- Continuity of `s ↦ canonicalQEdgeDensity (qjtMesh k) s` on `(0, π / qjtMesh k)`. -/
theorem continuousOn_canonicalQEdgeDensity_Ioo (k : ℕ) :
    ContinuousOn (fun s => canonicalQEdgeDensity (qjtMesh k) s) (Ioo (0 : ℝ) (Real.pi / qjtMesh k)) := by
  have hc : ContinuousOn (fun s => qjtEdgeMass k * qjtRawR k (qjtARaw k * Real.cos (qjtMesh k * s)) *
      qjtARaw k * qjtMesh k * Real.sin (qjtMesh k * s)) (Ioo (0 : ℝ) (Real.pi / qjtMesh k)) := by
    have h1 : Continuous (fun s => qjtEdgeMass k * qjtRawR k (qjtARaw k * Real.cos (qjtMesh k * s)) *
        qjtARaw k * qjtMesh k * Real.sin (qjtMesh k * s)) :=
      (((continuous_const.mul ((qjtRawR_continuous k).comp (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).mul
        continuous_const).mul continuous_const).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    exact h1.continuousOn
  exact hc.congr fun s hs => (qjtRawR_pullback_eq k hs).symm

end SixBirdsBH.Replica.Gravitational.ReplicaCoMoving
