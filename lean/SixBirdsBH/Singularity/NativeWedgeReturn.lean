import SixBirdsBH.Singularity.NativeWedgeDrift
import SixBirdsBH.Closure.Smoothness.UnifiedFourDMatchedHistory

/-! Entering wedge on the actual variable-lapse segments. The
positive decay and duration estimates are independent of the mean.
No endpoint sign, inverse integral estimate or dominance inequality
is required as an input. -/
noncomputable section
open MeasureTheory Set
namespace SixBirdsBH.Singularity.NativeWedge
set_option maxHeartbeats 1300000

open SixBirdsBH.Closure.Smoothness.UnifiedFourD

def threshold (c B D I ε : ℝ) :=
  typeAEnteringWedgeKMin c B 0 D (1/16) (7/4) ε I 1

theorem uniform_threshold {c B D I ε : ℝ} (hc : 0 < c) (hb : 0 ≤ B)
    (hd : 0 ≤ D) (hi : 0 < I) (he : ε ≤ 1/4) :
    threshold c B D I ε ≤ threshold c B D I (1/4) := by
  have hk : 0 ≤ K B := le_trans (by positivity) (seed_price hb)
  have hy : 0 < 7/4-(1+ε) := by linarith
  have hx : 0 < (7/4)*((7/4)-(1+ε)) := by positivity
  have hw : D*K B / ((7/4)*((7/4)-(1+ε))) ≤
      D*K B / ((7/4)*((7/4)-(1+1/4))) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  unfold threshold typeAEnteringWedgeKMin
  simp only [add_zero,mul_one]
  unfold K at hk hw
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add_right hw _) hi.le) (by positivity)) _

theorem supported (g v dv fσ L_cf N_cf P_cf w_cf K_cf A_cf E_cf driftτ driftσ : ℝ → ℝ)
    (T ell k_star k_s M r R_rad c₀ ε B C_D A R_coframe C_R D_inf c_I K_aff f_end δ : ℝ)
    (hT : 0 < T) (hell : 0 < ell) (hell1 : ell ≤ 1) (hM : 0 ≤ M) (hr : 0 < r)
    (hR_rad : 0 < R_rad) (hc₀ : 0 < c₀) (hK_aff : 0 < K_aff) (hcI : 0 < c_I)
    (hB : 0 ≤ B) (hCD : 0 ≤ C_D) (hCR : 0 ≤ C_R) (hA : 0 ≤ A)
    (hR : 0 ≤ R_coframe) (hD : 0 ≤ D_inf)
    (he : 0 ≤ ε) (he' : ε ≤ 1/4) (hslow : ε*T ≤ 1/2)
    (hδ : 0 < δ) (hδ' : δ ≤ 3/2) (hD_le : D_inf ≤ C_D * ell ^ δ)
    (hk_domM : typeADomConst c₀ C_R * M ≤ k_star)
    (hks_ge : threshold c₀ B C_D c_I (1/4) ≤ k_s)
    (hk_ge_ks : k_s ≤ k_star)
    (hell_small : ell ≤ typeASmallEllMax c_I k_s)
    (hduration : 4*(c_I * ell⁻¹ * Real.sqrt k_star) ≤ Real.exp T)
    (hmean : ∀ t ∈ Icc 0 T, |g t| ≤ B)
    (hL_cf : ∀ t ∈ Icc 0 T, 0 ≤ L_cf t)
    (hN_cf : ∀ t ∈ Icc 0 T, 0 ≤ N_cf t)
    (hw_cf : ∀ t ∈ Icc 0 T, 0 < w_cf t)
    (hK_cf : ∀ t ∈ Icc 0 T, 0 < K_cf t)
    (hcoframe : ∀ t ∈ Icc 0 T, 0 ≤ P_cf t + Real.sqrt (L_cf t * N_cf t))
    (hbalance : ∀ t ∈ Icc 0 T,
      P_cf t + (w_cf t * L_cf t + N_cf t / w_cf t) / 2 =
        -K_cf t * (dv t + driftτ t * v t + driftσ t * fσ t) - A_cf t + E_cf t)
    (hforcing_cf : ∀ t ∈ Icc 0 T,
      (E_cf t - A_cf t) / K_cf t ≤ -(c₀ * ell * k_star) * Real.exp (2 * (t - T)) + R_coframe)
    (hdriftσ : ∀ t ∈ Icc 0 T, |driftσ t| ≤ D_inf)
    (hseg : ∀ t ∈ Icc 0 T, Segment t B A (v t + fσ t) ∧ Segment t B A (v t - fσ t))
    (ha_cont : Continuous (fun t => driftτ t + |driftσ t|))
    (hdrift : ∀ t ∈ Icc 0 T, 1-ε ≤ driftτ t + |driftσ t| ∧ driftτ t + |driftσ t| ≤ 1+ε)
    (hg : ∀ t ∈ Icc 0 T, HasDerivAt g (v t) t)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt v (dv t) t)
    (hR_le : R_coframe + D_inf*(4*A) ≤ C_R * M * ell)
    (hradius : r ≤ R_rad * ell ^ (3 / 2 : ℝ))
    (w u response affine dr : Fin 2 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    (hmatch : ∑ i, w i * u i ≤ v T)
    (haffine : ∀ i, K_aff * k_star * ell ^ (-(13 / 2) : ℝ) ≤ affine i)
    (hresponse : ∀ i, response i ≤ ((c₀ / 12) * ell * k_star) / 2)
    (hradiusTerm : ∀ i, 2 * dr i * f_end ≤
      ((c₀ / 12) * K_aff / 4) * k_star ^ 2 * ell ^ (-(11 / 2) : ℝ) * r) :
    v T ≤ -(c₀ / 12) * ell * k_star ∧
    ∃ i : Fin 2,
      let slope := affine i * (u i + response i)
      let current := (r ^ 2 * slope + 2 * r * dr i * f_end) / r ^ 4
      slope ≤ -(c₀ * K_aff / 24) * k_star ^ 2 * ell ^ (-(11 / 2) : ℝ) ∧
      current ≤ -(c₀ * K_aff / (48 * R_rad ^ 2)) * k_star ^ 2 * ell ^ (-(17 / 2) : ℝ) ∧
      (∀ c_cap : ℝ, 0 < c_cap → k_star = c_cap * ell⁻¹ →
        slope ≤ -(c₀ * K_aff * c_cap ^ 2 / 24) * ell ^ (-(15 / 2) : ℝ) ∧
        current ≤ -(c₀ * K_aff * c_cap ^ 2 / (48 * R_rad ^ 2)) * ell ^ (-(21 / 2) : ℝ)) := by
  have hu := (uniform_threshold hc₀ hB hCD hcI he').trans hks_ge
  have hel : (1:ℝ)*ell^δ ≤ 1 := by rw [one_mul]; exact Real.rpow_le_one hell.le hell1 hδ.le
  have hl : (1:ℝ)/2 ≤ 1-ε := by linarith
  obtain ⟨⟨hks,hk⟩,hm,hi⟩ := typeA_entering_wedge_dominance_discharge
    ell k_star k_s M c₀ (1-ε) ε (7/4) B 0 C_D 1 (1/16) C_R D_inf c_I δ 1
    hell hM hc₀ hcI hB le_rfl hCD hCR (by norm_num) hl he (by linarith)
    hδ hδ' (by norm_num) le_rfl le_rfl hel hD_le hk_domM hu hk_ge_ks hell_small
  have hj : 1 ≤ c_I * ell⁻¹ * Real.sqrt k_star := by
    have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk_ge_ks) hcI.le
    unfold typeASmallEllMax at hell_small
    rw [show c_I * ell⁻¹ * Real.sqrt k_star = c_I * Real.sqrt k_star / ell by ring,
      le_div_iff₀ hell]
    linarith
  let R := R_coframe + D_inf*(4*A)
  let a := fun t => driftτ t + |driftσ t|
  have hv : ContinuousOn v (Icc 0 T) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hh : g T - g 0 ≤ 2*B := by
    linarith [(abs_le.mp (hmean T ⟨hT.le,le_rfl⟩)).2,(abs_le.mp (hmean 0 ⟨le_rfl,hT.le⟩)).1]
  have hf (t : ℝ) (ht : t ∈ Icc 0 T) : dv t + a t * v t ≤
      -(c₀ * ell * k_star) * Real.exp (2 * (t - T)) + R +
        D_inf * K B * Real.exp (-(7/4)*t) :=
    mixed hB hA (hL_cf t ht) (hN_cf t ht) (hw_cf t ht) (hK_cf t ht) (hcoframe t ht)
      (hbalance t ht) (hforcing_cf t ht) (hdriftσ t ht) (hseg t ht).1 (hseg t ht).2
  obtain ⟨hJ,hcost,hode⟩ := drift g v dv a hT he he' hslow hj hduration
    (by positivity : 0 ≤ c₀*ell*k_star) (by unfold R; positivity : 0 ≤ R)
    hB hD ha_cont hv hdrift hg hderiv hf hh
  simp only [zero_mul,add_zero] at hi
  have hvT := (typeA_entering_wedge_forcing_dominance (v T) ell k_star M c₀ (1-ε) ε R C_R
    (invIntegral a T) c_I (cost B (c₀*ell*k_star) D_inf ε) hell hk hc₀ hl he
    (by linarith) hR_le hcI hcost hJ hode).2 hm hi
  have hline : ∑ i, w i * u i ≤ -((c₀ / 12) * ell * k_star) := by linarith
  obtain ⟨i, hslope, hcurr⟩ := typeA_entering_wedge_same_ray_slope_and_current ell k_star r R_rad
    (c₀ / 12) K_aff f_end hell hk hr hR_rad (by positivity) hK_aff hradius
    w u response affine dr hw hwsum hline haffine hresponse hradiusTerm
  refine ⟨hvT, i, ?_, ?_, ?_⟩
  · linarith [show -((c₀ / 12) * K_aff / 2) * k_star ^ 2 * ell ^ (-(11 / 2) : ℝ) =
      -(c₀ * K_aff / 24) * k_star ^ 2 * ell ^ (-(11 / 2) : ℝ) by ring]
  · linarith [show -((c₀ / 12) * K_aff / (4 * R_rad ^ 2)) * k_star ^ 2 * ell ^ (-(17 / 2) : ℝ) =
      -(c₀ * K_aff / (48 * R_rad ^ 2)) * k_star ^ 2 * ell ^ (-(17 / 2) : ℝ) by ring]
  · intro c_cap hcap hk_eq
    subst hk_eq
    have hpow15 : (c_cap * ell⁻¹) ^ 2 * ell ^ (-(11 / 2) : ℝ) =
        c_cap ^ 2 * ell ^ (-(15 / 2) : ℝ) := by
      rw [mul_pow, mul_assoc, inv_pow, ← Real.rpow_natCast ell 2, ← Real.rpow_neg hell.le,
        ← Real.rpow_add hell]
      norm_num
    have hpow21 : (c_cap * ell⁻¹) ^ 2 * ell ^ (-(17 / 2) : ℝ) =
        c_cap ^ 2 * ell ^ (-(21 / 2) : ℝ) := by
      rw [mul_pow, mul_assoc, inv_pow, ← Real.rpow_natCast ell 2, ← Real.rpow_neg hell.le,
        ← Real.rpow_add hell]
      norm_num
    constructor
    · calc affine i * (u i + response i)
          ≤ -((c₀ / 12) * K_aff / 2) * (c_cap * ell⁻¹) ^ 2 * ell ^ (-(11 / 2) : ℝ) := hslope
        _ = -((c₀ / 12) * K_aff / 2) * ((c_cap * ell⁻¹) ^ 2 * ell ^ (-(11 / 2) : ℝ)) := by ring
        _ = -((c₀ / 12) * K_aff / 2) * (c_cap ^ 2 * ell ^ (-(15 / 2) : ℝ)) := by rw [hpow15]
        _ = -(c₀ * K_aff * c_cap ^ 2 / 24) * ell ^ (-(15 / 2) : ℝ) := by ring
    · calc (r ^ 2 * (affine i * (u i + response i)) + 2 * r * dr i * f_end) / r ^ 4
          ≤ -((c₀ / 12) * K_aff / (4 * R_rad ^ 2)) * (c_cap * ell⁻¹) ^ 2 * ell ^ (-(17 / 2) : ℝ) := hcurr
        _ = -((c₀ / 12) * K_aff / (4 * R_rad ^ 2)) * ((c_cap * ell⁻¹) ^ 2 * ell ^ (-(17 / 2) : ℝ)) := by ring
        _ = -((c₀ / 12) * K_aff / (4 * R_rad ^ 2)) * (c_cap ^ 2 * ell ^ (-(21 / 2) : ℝ)) := by rw [hpow21]
        _ = -(c₀ * K_aff * c_cap ^ 2 / (48 * R_rad ^ 2)) * ell ^ (-(21 / 2) : ℝ) := by ring

#print axioms uniform_threshold
#print axioms supported
end SixBirdsBH.Singularity.NativeWedge
