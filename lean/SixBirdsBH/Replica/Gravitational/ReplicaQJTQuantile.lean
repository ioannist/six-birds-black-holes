/-
Copyright (c) 2026 Six Birds Black Hole Program. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SixBirdsBH.Replica.Gravitational.ReplicaQJTDensity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Literal Prescribed `q`-JT Canonical Quantile Map and Derivative Bounds

Constructs the literal canonical cumulative mass inverse `qjtCanonInv C = F_C⁻¹` on `[0, ∞)`
(differentiating strictly on `(0, ∞)` and never at `0`), the literal cutoff `L_k = F_C⁻¹(m_k)`,
the literal canonical energy map `e_k(x) = F_C⁻¹(m_k ∫_x^{a_k} r_k(y) dy)`, and its angular
pullback `R_k(s) = e_k(a_k cos(ℓ_k s))`.

Proves:
1. Cumulative conservation `F_C(R_k(s)) = ∫_0^s ρ_k(v) dv` and exact derivatives `e_k'(x)` and `R_k'(s)`.
2. The discriminating cumulative lower bound `ρ_C(R_k(s)) ≥ c_* s` on `(0, 1]` and `≥ c_*` on `[1, π/ℓ_k)`.
3. Uniform piecewise angular derivative bounds `|R_k'(s)| ≤ A₀ s` (`s ≤ 1`), `|R_k'(s)| ≤ A₀ ρ(s)` (`s ≥ 1`),
   and density envelope `ρ_k(s) ≤ A₀ (1 + s) exp(2π s)`.
4. Fixed-`k` raw-coordinate Lipschitz bound `|e_k'(x)| ≤ G_lip C k` on `(-a_k, a_k)` via the two-region
   split `s ≤ 1` vs `s ≥ 1`.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology Set

namespace SixBirdsBH.Replica.Gravitational.ReplicaCoMoving

/-! ### Section 1: Canonical Cumulative Mass `F_C` and Positive-Ray Inverse `F_C⁻¹` -/

lemma diracRho_strictMonoOn {C : ℝ} (hC : 0 < C) : StrictMonoOn (diracRho C) (Ici (0 : ℝ)) := by
  intro E₁ hE₁ E₂ hE₂ hlt
  have hE₁' : 0 ≤ E₁ := hE₁
  unfold diracRho
  have hsq : Real.sqrt (2 * C * E₁) < Real.sqrt (2 * C * E₂) :=
    Real.sqrt_lt_sqrt (mul_nonneg (mul_nonneg zero_le_two hC.le) hE₁') (by nlinarith)
  have hsh : Real.sinh (2 * Real.pi * Real.sqrt (2 * C * E₁)) <
      Real.sinh (2 * Real.pi * Real.sqrt (2 * C * E₂)) :=
    Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hsq (by positivity))
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsh hC) (by positivity)

lemma le_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hmono : MonotoneOn (fun t : ℝ => Real.sinh t - t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop : Continuous _).continuousOn
      (by fun_prop : Differentiable ℝ _).differentiableOn ?_
    intro t _
    have hd : HasDerivAt (fun u : ℝ => Real.sinh u - u) (Real.cosh t - 1) t :=
      (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
    rw [hd.deriv]
    have hc : 1 ≤ Real.cosh t := by
      rw [Real.cosh_eq]
      have hmul : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos t, sq_nonneg (Real.exp t - 1),
        show Real.exp t * (Real.exp t + Real.exp (-t) - 2) = (Real.exp t - 1) ^ 2 by linear_combination hmul]
    linarith
  have h0 := hmono self_mem_Ici hx hx
  simp only [Real.sinh_zero, sub_zero] at h0
  linarith

/-- Lower-bound coefficient `c_C = 2 C √(2 C) / π` for `ρ_C(E) ≥ c_C √E`. -/
def qjtCanonCoeff (C : ℝ) : ℝ := 2 * C * Real.sqrt (2 * C) / Real.pi

lemma qjtCanonCoeff_pos {C : ℝ} (hC : 0 < C) : 0 < qjtCanonCoeff C := by
  unfold qjtCanonCoeff; positivity

theorem diracRho_ge_sqrt {C E : ℝ} (hC : 0 < C) (_hE : 0 ≤ E) :
    qjtCanonCoeff C * Real.sqrt E ≤ diracRho C E := by
  have hsh : 2 * Real.pi * Real.sqrt (2 * C * E) ≤ Real.sinh (2 * Real.pi * Real.sqrt (2 * C * E)) :=
    le_sinh_of_nonneg (by positivity)
  have hrt : Real.sqrt (2 * C * E) = Real.sqrt (2 * C) * Real.sqrt E :=
    Real.sqrt_mul (by positivity) E
  unfold qjtCanonCoeff diracRho
  calc 2 * C * Real.sqrt (2 * C) / Real.pi * Real.sqrt E
      = C * (2 * Real.pi * (Real.sqrt (2 * C) * Real.sqrt E)) / Real.pi ^ 2 := by
        field_simp [Real.pi_pos.ne']
    _ = C * (2 * Real.pi * Real.sqrt (2 * C * E)) / Real.pi ^ 2 := by rw [hrt]
    _ ≤ C * Real.sinh (2 * Real.pi * Real.sqrt (2 * C * E)) / Real.pi ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsh hC.le) (by positivity)

theorem qjtMass_zero (C : ℝ) : qjtMass C 0 = 0 := by
  unfold qjtMass; exact intervalIntegral.integral_same

theorem hasDerivAt_qjtMass (C E : ℝ) : HasDerivAt (qjtMass C) (diracRho C E) E := by
  unfold qjtMass
  have hc : Continuous (diracRho C) := continuous_diracRho
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 E)
    (hc.stronglyMeasurableAtFilter _ _)
    hc.continuousAt

theorem continuous_qjtMass (C : ℝ) : Continuous (qjtMass C) :=
  continuous_iff_continuousAt.mpr fun E => (hasDerivAt_qjtMass C E).continuousAt

theorem qjtMass_strictMonoOn {C : ℝ} (hC : 0 < C) : StrictMonoOn (qjtMass C) (Ici (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_qjtMass C).continuousOn ?_
  intro E hE
  rw [interior_Ici] at hE
  rw [(hasDerivAt_qjtMass C E).deriv]
  exact diracRho_pos hC hE

/-- Cumulative upper bound `F_C(E) ≤ E * ρ_C(E) ≤ ρ_C(E)³ / c_C²` for `E ≥ 0`. -/
theorem qjtMass_le_mul_diracRho {C E : ℝ} (hC : 0 < C) (hE : 0 ≤ E) :
    qjtMass C E ≤ E * diracRho C E := by
  unfold qjtMass
  have hc : Continuous (diracRho C) := continuous_diracRho
  have h1 : ∫ v in (0 : ℝ)..E, diracRho C v ≤ ∫ _ in (0 : ℝ)..E, diracRho C E := by
    refine intervalIntegral.integral_mono_on hE (hc.intervalIntegrable 0 E)
      intervalIntegrable_const fun v hv => ?_
    exact (diracRho_strictMonoOn hC).monotoneOn hv.1 hE hv.2
  simpa [intervalIntegral.integral_const, smul_eq_mul] using h1

theorem qjtMass_le_cube_div {C E : ℝ} (hC : 0 < C) (hE : 0 ≤ E) :
    qjtMass C E ≤ (diracRho C E) ^ 3 / (qjtCanonCoeff C) ^ 2 := by
  have hc := qjtCanonCoeff_pos hC
  have hge := diracRho_ge_sqrt hC hE
  have hsq : (qjtCanonCoeff C) ^ 2 * E ≤ (diracRho C E) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hge 2
    rw [mul_pow, Real.sq_sqrt hE] at h1
    exact h1
  have hE_le : E ≤ (diracRho C E) ^ 2 / (qjtCanonCoeff C) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hc)]; linarith
  calc qjtMass C E
      ≤ E * diracRho C E := qjtMass_le_mul_diracRho hC hE
    _ ≤ ((diracRho C E) ^ 2 / (qjtCanonCoeff C) ^ 2) * diracRho C E :=
        mul_le_mul_of_nonneg_right hE_le (diracRho_nonneg hC.le)
    _ = (diracRho C E) ^ 3 / (qjtCanonCoeff C) ^ 2 := by ring

/-- Lower growth bound `qjtMass C E ≥ (c_C / 2) * E` for `E ≥ 2`, giving `F_C(E) → ∞`. -/
lemma qjtMass_ge_linear {C E : ℝ} (hC : 0 < C) (hE : 2 ≤ E) :
    (qjtCanonCoeff C / 2) * E ≤ qjtMass C E := by
  have hE0 : 0 ≤ E := by linarith
  have hhalf : 0 ≤ E / 2 := by linarith
  have hc : Continuous (diracRho C) := continuous_diracRho
  have hsplit : qjtMass C E = (∫ v in (0 : ℝ)..(E / 2), diracRho C v) +
      (∫ v in (E / 2)..E, diracRho C v) := by
    unfold qjtMass
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (E / 2))
      (hc.intervalIntegrable (E / 2) E)).symm
  have h1 : 0 ≤ ∫ v in (0 : ℝ)..(E / 2), diracRho C v :=
    intervalIntegral.integral_nonneg hhalf fun v _ => diracRho_nonneg hC.le
  have h2 : (E / 2) * diracRho C (E / 2) ≤ ∫ v in (E / 2)..E, diracRho C v := by
    have hle : ∫ _ in (E / 2)..E, diracRho C (E / 2) ≤ ∫ v in (E / 2)..E, diracRho C v := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hc.intervalIntegrable (E / 2) E) fun v hv => ?_
      have hv1 : E / 2 ≤ v := hv.1
      exact (diracRho_strictMonoOn hC).monotoneOn hhalf (hhalf.trans hv1) hv1
    simpa [intervalIntegral.integral_const, smul_eq_mul, show E - E / 2 = E / 2 by ring] using hle
  have hsqrt : 1 ≤ Real.sqrt (E / 2) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hrho : qjtCanonCoeff C ≤ diracRho C (E / 2) := by
    calc qjtCanonCoeff C = qjtCanonCoeff C * 1 := (mul_one _).symm
      _ ≤ qjtCanonCoeff C * Real.sqrt (E / 2) :=
          mul_le_mul_of_nonneg_left hsqrt (qjtCanonCoeff_pos hC).le
      _ ≤ diracRho C (E / 2) := diracRho_ge_sqrt hC hhalf
  calc (qjtCanonCoeff C / 2) * E = (E / 2) * qjtCanonCoeff C := by ring
    _ ≤ (E / 2) * diracRho C (E / 2) := mul_le_mul_of_nonneg_left hrho hhalf
    _ ≤ ∫ v in (E / 2)..E, diracRho C v := h2
    _ ≤ qjtMass C E := by linarith

theorem qjtMass_tendsto_atTop {C : ℝ} (hC : 0 < C) : Tendsto (qjtMass C) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (div_pos (qjtCanonCoeff_pos hC) two_pos))
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with E hE
  exact qjtMass_ge_linear hC hE

theorem qjtMass_surjOn_Ici {C : ℝ} (hC : 0 < C) : SurjOn (qjtMass C) (Ici (0 : ℝ)) (Ici (0 : ℝ)) := by
  intro y hy
  have hy' : 0 ≤ y := hy
  obtain ⟨E₀, hE₀⟩ := (tendsto_atTop.mp (qjtMass_tendsto_atTop hC) y).exists_forall_of_atTop
  set E : ℝ := max E₀ 0
  have hE0 : 0 ≤ E := le_max_right E₀ 0
  have hEy : y ≤ qjtMass C E := hE₀ E (le_max_left E₀ 0)
  have hmem : y ∈ Icc (qjtMass C 0) (qjtMass C E) := ⟨by rw [qjtMass_zero]; exact hy', hEy⟩
  obtain ⟨E', hE'_mem, hE'_eq⟩ := intermediate_value_Icc hE0 (continuous_qjtMass C).continuousOn hmem
  exact ⟨E', hE'_mem.1, hE'_eq⟩

/-- Positive-ray inverse `F_C⁻¹ : [0, ∞) → [0, ∞)` of `qjtMass C`. -/
def qjtCanonInv (C : ℝ) : ℝ → ℝ := Function.invFunOn (qjtMass C) (Ici (0 : ℝ))

theorem qjtCanonInv_nonneg {C y : ℝ} (hC : 0 < C) (hy : 0 ≤ y) : 0 ≤ qjtCanonInv C y :=
  Function.invFunOn_mem (qjtMass_surjOn_Ici hC hy)

theorem qjtMass_qjtCanonInv {C y : ℝ} (hC : 0 < C) (hy : 0 ≤ y) :
    qjtMass C (qjtCanonInv C y) = y :=
  Function.invFunOn_eq (qjtMass_surjOn_Ici hC hy)

theorem qjtCanonInv_qjtMass {C E : ℝ} (hC : 0 < C) (hE : 0 ≤ E) :
    qjtCanonInv C (qjtMass C E) = E := by
  have hy : 0 ≤ qjtMass C E := by
    rw [← qjtMass_zero C]; exact (qjtMass_strictMonoOn hC).monotoneOn self_mem_Ici hE hE
  exact (qjtMass_strictMonoOn hC).injOn (qjtCanonInv_nonneg hC hy) hE (qjtMass_qjtCanonInv hC hy)

theorem qjtCanonInv_zero {C : ℝ} (hC : 0 < C) : qjtCanonInv C 0 = 0 := by
  have h := qjtCanonInv_qjtMass hC (le_refl (0 : ℝ))
  rwa [qjtMass_zero] at h

theorem qjtCanonInv_strictMonoOn {C : ℝ} (hC : 0 < C) : StrictMonoOn (qjtCanonInv C) (Ici (0 : ℝ)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hnot
  have hge : qjtCanonInv C y₂ ≤ qjtCanonInv C y₁ := le_of_not_gt hnot
  have hm := (qjtMass_strictMonoOn hC).monotoneOn (qjtCanonInv_nonneg hC hy₂)
    (qjtCanonInv_nonneg hC hy₁) hge
  rw [qjtMass_qjtCanonInv hC hy₂, qjtMass_qjtCanonInv hC hy₁] at hm
  linarith

theorem qjtCanonInv_pos {C y : ℝ} (hC : 0 < C) (hy : 0 < y) : 0 < qjtCanonInv C y := by
  rw [← qjtCanonInv_zero hC]
  exact qjtCanonInv_strictMonoOn hC self_mem_Ici hy.le hy

theorem qjtCanonInv_tendsto_atTop {C : ℝ} (hC : 0 < C) : Tendsto (qjtCanonInv C) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  set E₀ : ℝ := max M 0
  have hE₀ : 0 ≤ E₀ := le_max_right M 0
  have hY0 : 0 ≤ qjtMass C E₀ := by
    rw [← qjtMass_zero C]; exact (qjtMass_strictMonoOn hC).monotoneOn self_mem_Ici hE₀ hE₀
  refine ⟨qjtMass C E₀, fun y hy => ?_⟩
  have hm := (qjtCanonInv_strictMonoOn hC).monotoneOn hY0 (hY0.trans hy) hy
  rw [qjtCanonInv_qjtMass hC hE₀] at hm
  exact (le_max_left M 0).trans hm

theorem qjtCanonInv_continuousOn {C : ℝ} (hC : 0 < C) : ContinuousOn (qjtCanonInv C) (Ici (0 : ℝ)) := by
  intro y₀ hy₀
  have hy₀' : 0 ≤ y₀ := hy₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set E₀ : ℝ := qjtCanonInv C y₀
  have hE₀ : 0 ≤ E₀ := qjtCanonInv_nonneg hC hy₀'
  have hhi_gt : y₀ < qjtMass C (E₀ + ε) := by
    rw [← qjtMass_qjtCanonInv hC hy₀']
    exact qjtMass_strictMonoOn hC hE₀ (show 0 ≤ E₀ + ε by linarith) (by linarith)
  by_cases hE0_eq : E₀ = 0
  · refine ⟨qjtMass C (E₀ + ε) - y₀, sub_pos.mpr hhi_gt, fun y hy hdist => ?_⟩
    have hy' : 0 ≤ y := hy
    rw [Real.dist_eq] at hdist ⊢
    have hlt_y : y < qjtMass C (E₀ + ε) := by linarith [(abs_lt.mp hdist).2]
    have hlt_E : qjtCanonInv C y < E₀ + ε := by
      have hY : 0 ≤ qjtMass C (E₀ + ε) := by linarith
      have := qjtCanonInv_strictMonoOn hC hy' hY hlt_y
      rwa [qjtCanonInv_qjtMass hC (by linarith)] at this
    have hnn_E : 0 ≤ qjtCanonInv C y := qjtCanonInv_nonneg hC hy'
    rw [abs_lt]; constructor <;> linarith
  · have hE0_pos : 0 < E₀ := lt_of_le_of_ne hE₀ (Ne.symm hE0_eq)
    set δE : ℝ := min ε (E₀ / 2)
    have hδE_pos : 0 < δE := lt_min hε (half_pos hE0_pos)
    have hE_lo : 0 ≤ E₀ - δE := by linarith [min_le_right ε (E₀ / 2)]
    have hlo_lt : qjtMass C (E₀ - δE) < y₀ := by
      rw [← qjtMass_qjtCanonInv hC hy₀']
      exact qjtMass_strictMonoOn hC hE_lo hE₀ (by linarith)
    have hhi_gt' : y₀ < qjtMass C (E₀ + δE) := by
      rw [← qjtMass_qjtCanonInv hC hy₀']
      exact qjtMass_strictMonoOn hC hE₀ (show 0 ≤ E₀ + δE by linarith) (by linarith)
    set δ : ℝ := min (y₀ - qjtMass C (E₀ - δE)) (qjtMass C (E₀ + δE) - y₀)
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hlo_lt) (sub_pos.mpr hhi_gt')
    refine ⟨δ, hδ_pos, fun y hy hdist => ?_⟩
    have hy' : 0 ≤ y := hy
    rw [Real.dist_eq] at hdist ⊢
    have h1 : qjtMass C (E₀ - δE) < y := by
      linarith [(abs_lt.mp hdist).1, min_le_left (y₀ - qjtMass C (E₀ - δE)) (qjtMass C (E₀ + δE) - y₀)]
    have h2 : y < qjtMass C (E₀ + δE) := by
      linarith [(abs_lt.mp hdist).2, min_le_right (y₀ - qjtMass C (E₀ - δE)) (qjtMass C (E₀ + δE) - y₀)]
    have hYlo : 0 ≤ qjtMass C (E₀ - δE) := by
      rw [← qjtMass_zero C]; exact (qjtMass_strictMonoOn hC).monotoneOn self_mem_Ici hE_lo hE_lo
    have hYhi : 0 ≤ qjtMass C (E₀ + δE) := by linarith
    have hE1 : E₀ - δE < qjtCanonInv C y := by
      have := qjtCanonInv_strictMonoOn hC hYlo hy' h1
      rwa [qjtCanonInv_qjtMass hC hE_lo] at this
    have hE2 : qjtCanonInv C y < E₀ + δE := by
      have := qjtCanonInv_strictMonoOn hC hy' hYhi h2
      rwa [qjtCanonInv_qjtMass hC (by linarith)] at this
    have hδE_le : δE ≤ ε := min_le_left ε (E₀ / 2)
    rw [abs_lt]; constructor <;> linarith

/-- Exact inverse derivative of `qjtCanonInv C` strictly on `(0, ∞)` (never invoked at `0`). -/
theorem hasDerivAt_qjtCanonInv {C y : ℝ} (hC : 0 < C) (hy : 0 < y) :
    HasDerivAt (qjtCanonInv C) (diracRho C (qjtCanonInv C y))⁻¹ y := by
  have hE : 0 < qjtCanonInv C y := qjtCanonInv_pos hC hy
  have hcont : ContinuousAt (qjtCanonInv C) y :=
    (qjtCanonInv_continuousOn hC).continuousAt (mem_nhds_iff.mpr ⟨Ioi 0, Ioi_subset_Ici_self, isOpen_Ioi, hy⟩)
  have hleft : ∀ᶠ z in 𝓝 y, qjtMass C (qjtCanonInv C z) = z := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with z (hz : 0 < z)
    exact qjtMass_qjtCanonInv hC hz.le
  exact (hasDerivAt_qjtMass C (qjtCanonInv C y)).of_local_left_inverse hcont
    (diracRho_pos hC hE).ne' hleft

theorem contDiffOn_qjtCanonInv_Ioi {C : ℝ} (hC : 0 < C) :
    ContDiffOn ℝ 1 (qjtCanonInv C) (Ioi (0 : ℝ)) := by
  change ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) (qjtCanonInv C) (Ioi (0 : ℝ))
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun y hy => (hasDerivAt_qjtCanonInv hC hy).differentiableAt.differentiableWithinAt,
    ⟨by simp, by
      rw [contDiffOn_zero]
      have hcd : Continuous (diracRho C) := continuous_diracRho
      have hcont : ContinuousOn (fun y => (diracRho C (qjtCanonInv C y))⁻¹) (Ioi 0) :=
        (hcd.continuousOn.comp
          ((qjtCanonInv_continuousOn hC).mono Ioi_subset_Ici_self) (mapsTo_univ _ _)).inv₀
          fun y hy => (diracRho_pos hC (qjtCanonInv_pos hC hy)).ne'
      exact hcont.congr fun y hy => (hasDerivAt_qjtCanonInv hC hy).deriv⟩⟩

/-! ### Section 2: Literal Cutoff `L_k`, Canonical Energy `e_k(x)`, and Pullback `R_k(s)` -/

/-- Literal prescribed canonical cutoff `L_k = F_C⁻¹(m_k)`. -/
def qjtLCut (C : ℝ) (k : ℕ) : ℝ := qjtCanonInv C (qjtEdgeMass k)

/-- Calibrated upper tail mass `m_k ∫_x^{a_k} r_k(y) dy`. -/
def qjtTailMass (k : ℕ) (x : ℝ) : ℝ := qjtEdgeMass k * ∫ y in x..(qjtARaw k), qjtRawR k y

/-- Literal prescribed canonical energy map `e_k(x) = F_C⁻¹(m_k ∫_x^{a_k} r_k(y) dy)`. -/
def qjtECanon (C : ℝ) (k : ℕ) (x : ℝ) : ℝ := qjtCanonInv C (qjtTailMass k x)

/-- Angular pullback `R_k(s) = e_k(a_k cos(ℓ_k s))`. -/
def qjtR (C : ℝ) (k : ℕ) (s : ℝ) : ℝ := qjtECanon C k (qjtARaw k * Real.cos (qjtMesh k * s))

theorem qjtLCut_pos {C : ℝ} (hC : 0 < C) (k : ℕ) : 0 < qjtLCut C k :=
  qjtCanonInv_pos hC (qjtEdgeMass_pos k)

theorem qjtMass_qjtLCut {C : ℝ} (hC : 0 < C) (k : ℕ) :
    qjtMass C (qjtLCut C k) = qjtEdgeMass k :=
  qjtMass_qjtCanonInv hC (qjtEdgeMass_pos k).le

theorem qjtLCut_tendsto_atTop {C : ℝ} (hC : 0 < C) : Tendsto (qjtLCut C) atTop atTop :=
  (qjtCanonInv_tendsto_atTop hC).comp qjtEdgeMass_tendsto_atTop

theorem qjtTailMass_nonneg (k : ℕ) {x : ℝ} (hx : x ∈ Icc (-(qjtARaw k)) (qjtARaw k)) :
    0 ≤ qjtTailMass k x := by
  unfold qjtTailMass
  refine mul_nonneg (qjtEdgeMass_pos k).le ?_
  refine intervalIntegral.integral_nonneg hx.2 fun y hy => ?_
  exact qjtRawR_nonneg k ⟨hx.1.trans hy.1, hy.2⟩

theorem qjtTailMass_pos_open (k : ℕ) {x : ℝ} (hx : x ∈ Ioo (-(qjtARaw k)) (qjtARaw k)) :
    0 < qjtTailMass k x := by
  unfold qjtTailMass
  refine mul_pos (qjtEdgeMass_pos k) ?_
  have hle : x ≤ qjtARaw k := hx.2.le
  rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hint : IntegrableOn (qjtRawR k) (Ioo x (qjtARaw k)) volume :=
    ((qjtRawR_continuous k).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun y hy =>
      (qjtRawR_pos_open k ⟨hx.1.trans hy.1, hy.2⟩).le)) hint]
  have hsub : Ioo x (qjtARaw k) ⊆ Function.support (qjtRawR k) ∩ Ioo x (qjtARaw k) :=
    fun y hy => ⟨(qjtRawR_pos_open k ⟨hx.1.trans hy.1, hy.2⟩).ne', hy⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hx.2)

theorem qjtTailMass_right (k : ℕ) : qjtTailMass k (qjtARaw k) = 0 := by
  unfold qjtTailMass; rw [intervalIntegral.integral_same, mul_zero]

theorem qjtTailMass_left (k : ℕ) : qjtTailMass k (-(qjtARaw k)) = qjtEdgeMass k := by
  unfold qjtTailMass; rw [qjtRawR_int_one k, mul_one]

theorem hasDerivAt_qjtTailMass (k : ℕ) (x : ℝ) :
    HasDerivAt (qjtTailMass k) (-(qjtEdgeMass k * qjtRawR k x)) x := by
  unfold qjtTailMass
  have hd : HasDerivAt (fun t => ∫ y in t..(qjtARaw k), qjtRawR k y) (-qjtRawR k x) x :=
    intervalIntegral.integral_hasDerivAt_left
      ((qjtRawR_continuous k).intervalIntegrable x (qjtARaw k))
      ((qjtRawR_continuous k).stronglyMeasurableAtFilter _ _)
      (qjtRawR_continuous k).continuousAt
  simpa [mul_neg] using hd.const_mul (qjtEdgeMass k)

theorem continuous_qjtTailMass (k : ℕ) : Continuous (qjtTailMass k) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_qjtTailMass k x).continuousAt

theorem qjtECanon_continuousOn {C : ℝ} (hC : 0 < C) (k : ℕ) :
    ContinuousOn (qjtECanon C k) (Icc (-(qjtARaw k)) (qjtARaw k)) :=
  (qjtCanonInv_continuousOn hC).comp (continuous_qjtTailMass k).continuousOn
    fun _ hx => qjtTailMass_nonneg k hx

theorem qjtECanon_right_zero {C : ℝ} (hC : 0 < C) (k : ℕ) :
    qjtECanon C k (qjtARaw k) = 0 := by
  unfold qjtECanon; rw [qjtTailMass_right, qjtCanonInv_zero hC]

theorem qjtECanon_left_Lcut (C : ℝ) (k : ℕ) :
    qjtECanon C k (-(qjtARaw k)) = qjtLCut C k := by
  unfold qjtECanon qjtLCut; rw [qjtTailMass_left]

theorem qjtECanon_pos_open {C : ℝ} (hC : 0 < C) (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-(qjtARaw k)) (qjtARaw k)) : 0 < qjtECanon C k x :=
  qjtCanonInv_pos hC (qjtTailMass_pos_open k hx)

theorem hasDerivAt_qjtECanon {C : ℝ} (hC : 0 < C) (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-(qjtARaw k)) (qjtARaw k)) :
    HasDerivAt (qjtECanon C k) (-(qjtEdgeMass k * qjtRawR k x / diracRho C (qjtECanon C k x))) x := by
  unfold qjtECanon
  have h1 := (hasDerivAt_qjtCanonInv hC (qjtTailMass_pos_open k hx)).comp x (hasDerivAt_qjtTailMass k x)
  convert h1 using 1
  ring

theorem qjtECanon_C1 {C : ℝ} (hC : 0 < C) (k : ℕ) :
    ContDiffOn ℝ 1 (qjtECanon C k) (Ioo (-(qjtARaw k)) (qjtARaw k)) := by
  have htm_C1 : ContDiffOn ℝ 1 (qjtTailMass k) (Ioo (-(qjtARaw k)) (qjtARaw k)) := by
    change ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) (qjtTailMass k) (Ioo (-(qjtARaw k)) (qjtARaw k))
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun x _ => (hasDerivAt_qjtTailMass k x).differentiableAt.differentiableWithinAt,
      ⟨by simp, by
        rw [contDiffOn_zero]
        have hc : Continuous (fun x => -(qjtEdgeMass k * qjtRawR k x)) :=
          (continuous_const.mul (qjtRawR_continuous k)).neg
        exact hc.continuousOn.congr fun x _ => (hasDerivAt_qjtTailMass k x).deriv⟩⟩
  exact (contDiffOn_qjtCanonInv_Ioi hC).comp htm_C1 fun _ hx => qjtTailMass_pos_open k hx

/-! ### Section 3: Angle-Pullback Cumulative Conservation and Exact `R_k'(s)` -/

lemma qjtAngle_mem_Ioo (k : ℕ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (Real.pi / qjtMesh k)) :
    qjtARaw k * Real.cos (qjtMesh k * s) ∈ Ioo (-(qjtARaw k)) (qjtARaw k) := by
  have hm := qjtMesh_pos k
  have ha := qjtARaw_pos k
  have hθ0 : 0 < qjtMesh k * s := mul_pos hm hs.1
  have hθpi : qjtMesh k * s < Real.pi := by
    have := mul_lt_mul_of_pos_left hs.2 hm
    rwa [mul_div_cancel₀ _ hm.ne'] at this
  have hc_lt : Real.cos (qjtMesh k * s) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hθ0.le, hθpi.le⟩ hθ0
  have hc_gt : -1 < Real.cos (qjtMesh k * s) := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hθ0.le, hθpi.le⟩ ⟨Real.pi_pos.le, le_refl _⟩ hθpi
  exact ⟨by nlinarith, by nlinarith⟩

/-- Exact cumulative conservation: `qjtTailMass k (a_k cos(ℓ_k s)) = ∫ v in 0..s, ρ_k(v) dv`
for `s ∈ (0, π / ℓ_k)`. -/
theorem qjtTailMass_pull_eq_integral (k : ℕ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (Real.pi / qjtMesh k)) :
    qjtTailMass k (qjtARaw k * Real.cos (qjtMesh k * s)) =
      ∫ v in (0 : ℝ)..s, canonicalQEdgeDensity (qjtMesh k) v := by
  set g : ℝ → ℝ := fun v => qjtARaw k * Real.cos (qjtMesh k * v)
  set g' : ℝ → ℝ := fun v => -(qjtARaw k * qjtMesh k * Real.sin (qjtMesh k * v))
  have hgd : ∀ v ∈ uIcc (0 : ℝ) s, HasDerivAt g (g' v) v := fun v _ => by
    dsimp only [g, g']
    have h1 : HasDerivAt (fun u => Real.cos (qjtMesh k * u))
        (-Real.sin (qjtMesh k * v) * qjtMesh k) v :=
      (Real.hasDerivAt_cos (qjtMesh k * v)).comp v
        (by simpa using (hasDerivAt_id v).const_mul (qjtMesh k))
    convert h1.const_mul (qjtARaw k) using 1; ring
  have hg'_cont : ContinuousOn g' (uIcc (0 : ℝ) s) := by
    dsimp only [g']; fun_prop
  have hsub := intervalIntegral.integral_comp_mul_deriv' hgd hg'_cont (qjtRawR_continuous k).continuousOn
  have hg0 : g 0 = qjtARaw k := by simp [g]
  rw [hg0, intervalIntegral.integral_symm (g s) (qjtARaw k)] at hsub
  have htm : qjtTailMass k (g s) =
      ∫ v in (0 : ℝ)..s, qjtEdgeMass k * qjtRawR k (g v) * qjtARaw k * qjtMesh k * Real.sin (qjtMesh k * v) := by
    unfold qjtTailMass
    have hneg : ∫ y in (g s)..(qjtARaw k), qjtRawR k y = -(∫ v in (0 : ℝ)..s, qjtRawR k (g v) * g' v) := by
      simp only [Function.comp_apply] at hsub
      linarith [hsub]
    rw [hneg, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    dsimp only [g']; ring
  rw [htm, intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le hs.1.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun v hv =>
    qjtRawR_pullback_eq k ⟨hv.1, hv.2.trans hs.2⟩

/-- Canonical cumulative conservation `F_C(R_k(s)) = ∫_0^s ρ_k(v) dv` for `s ∈ (0, π / ℓ_k)`. -/
theorem qjtMass_qjtR_eq_integral {C : ℝ} (hC : 0 < C) (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (Real.pi / qjtMesh k)) :
    qjtMass C (qjtR C k s) = ∫ v in (0 : ℝ)..s, canonicalQEdgeDensity (qjtMesh k) v := by
  unfold qjtR qjtECanon
  have hnn : 0 ≤ qjtTailMass k (qjtARaw k * Real.cos (qjtMesh k * s)) :=
    (qjtTailMass_pos_open k (qjtAngle_mem_Ioo k hs)).le
  rw [qjtMass_qjtCanonInv hC hnn, qjtTailMass_pull_eq_integral k hs]

/-- Exact derivative of the angular pullback `R_k'(s) = ρ_k(s) / ρ_C(R_k(s))`. -/
theorem hasDerivAt_qjtR {C : ℝ} (hC : 0 < C) (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (Real.pi / qjtMesh k)) :
    HasDerivAt (qjtR C k) (canonicalQEdgeDensity (qjtMesh k) s / diracRho C (qjtR C k s)) s := by
  unfold qjtR
  have hx := qjtAngle_mem_Ioo k hs
  have h1 := hasDerivAt_qjtECanon hC k hx
  have h2 : HasDerivAt (fun u => qjtARaw k * Real.cos (qjtMesh k * u))
      (-(qjtARaw k * qjtMesh k * Real.sin (qjtMesh k * s))) s := by
    have hc : HasDerivAt (fun u => Real.cos (qjtMesh k * u))
        (-Real.sin (qjtMesh k * s) * qjtMesh k) s :=
      (Real.hasDerivAt_cos (qjtMesh k * s)).comp s
        (by simpa using (hasDerivAt_id s).const_mul (qjtMesh k))
    convert hc.const_mul (qjtARaw k) using 1; ring
  have h3 := h1.comp s h2
  convert h3 using 1
  rw [← qjtRawR_pullback_eq k hs]
  ring

/-! ### Section 4: Discriminating Cumulative Lower Bound & Uniform/Fixed-`k` Derivative Bounds -/

/-- Uniform small-`s` denominator slope `c_* = ((8 / (3π³)) c_C²)^{1/3} > 0`. -/
def qjtDenomFloor (C : ℝ) : ℝ :=
  ((8 / (3 * Real.pi ^ 3)) * (qjtCanonCoeff C) ^ 2) ^ ((1 : ℝ) / 3)

lemma qjtDenomFloor_pos {C : ℝ} (hC : 0 < C) : 0 < qjtDenomFloor C := by
  unfold qjtDenomFloor
  exact Real.rpow_pos_of_pos (mul_pos (by positivity) (sq_pos_of_pos (qjtCanonCoeff_pos hC))) _

lemma qjtDenomFloor_cube (C : ℝ) :
    (qjtDenomFloor C) ^ 3 = (8 / (3 * Real.pi ^ 3)) * (qjtCanonCoeff C) ^ 2 := by
  unfold qjtDenomFloor
  have hnn : 0 ≤ (8 / (3 * Real.pi ^ 3)) * (qjtCanonCoeff C) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

/-- **Discriminating uniform denominator lower bound on `(0, 1]`:**
`qjtDenomFloor C * s ≤ diracRho C (qjtR C k s)` for all `k` and `s ∈ (0, 1]`. -/
theorem diracRho_qjtR_ge_on_Ioc {C : ℝ} (hC : 0 < C) (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (Real.pi / qjtMesh k)) (hs1 : s ≤ 1) :
    qjtDenomFloor C * s ≤ diracRho C (qjtR C k s) := by
  have hF_lb : (8 / (3 * Real.pi ^ 3)) * s ^ 3 ≤ qjtMass C (qjtR C k s) := by
    rw [qjtMass_qjtR_eq_integral hC k hs]
    have hpoly : ∫ v in (0 : ℝ)..s, (8 / Real.pi ^ 3) * v ^ 2 = (8 / (3 * Real.pi ^ 3)) * s ^ 3 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]; ring
    rw [← hpoly, intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le hs.1.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hint1 : IntegrableOn (fun v => (8 / Real.pi ^ 3) * v ^ 2) (Ioo 0 s) volume :=
      ((by fun_prop : Continuous _).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hint2 : IntegrableOn (fun v => canonicalQEdgeDensity (qjtMesh k) v) (Ioo 0 s) volume := by
      have hcont_pull : Continuous (fun v => qjtEdgeMass k * qjtRawR k (qjtARaw k * Real.cos (qjtMesh k * v)) *
          qjtARaw k * qjtMesh k * Real.sin (qjtMesh k * v)) :=
        (((continuous_const.mul ((qjtRawR_continuous k).comp (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).mul
          continuous_const).mul continuous_const).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
      exact ((hcont_pull.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).congr_fun
        (fun v hv => qjtRawR_pullback_eq k ⟨hv.1, hv.2.trans hs.2⟩) measurableSet_Ioo
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioo fun v hv => ?_
    exact canonicalQEdgeDensity_ge_on_Ioc (qjtMesh_pos k) (qjtMesh_le_one k) hv.1 (hv.2.le.trans hs1)
  have hR_nn : 0 ≤ qjtR C k s := (qjtECanon_pos_open hC k (qjtAngle_mem_Ioo k hs)).le
  have hF_ub := qjtMass_le_cube_div hC hR_nn
  have hc := qjtCanonCoeff_pos hC
  have hcube : (qjtDenomFloor C * s) ^ 3 ≤ (diracRho C (qjtR C k s)) ^ 3 := by
    rw [mul_pow, qjtDenomFloor_cube C]
    have h1 : (8 / (3 * Real.pi ^ 3)) * s ^ 3 * (qjtCanonCoeff C) ^ 2 ≤ (diracRho C (qjtR C k s)) ^ 3 := by
      have := hF_lb.trans hF_ub
      rwa [le_div_iff₀ (sq_pos_of_pos hc)] at this
    linarith
  exact (pow_le_pow_iff_left₀ (mul_nonneg (qjtDenomFloor_pos hC).le hs.1.le)
    (diracRho_nonneg hC.le) (by decide : 3 ≠ 0)).mp hcube

lemma one_mem_qjtAngle_Ioo (k : ℕ) : (1 : ℝ) ∈ Ioo (0 : ℝ) (Real.pi / qjtMesh k) := by
  refine ⟨zero_lt_one, ?_⟩
  rw [lt_div_iff₀ (qjtMesh_pos k)]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  linarith [qjtMesh_le_one k]

/-- Uniform denominator floor `qjtDenomFloor C ≤ diracRho C (qjtR C k s)` for all `s ≥ 1`. -/
theorem diracRho_qjtR_ge_one {C : ℝ} (hC : 0 < C) (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (Real.pi / qjtMesh k)) (hs1 : 1 ≤ s) :
    qjtDenomFloor C ≤ diracRho C (qjtR C k s) := by
  have h1mem := one_mem_qjtAngle_Ioo k
  have h1_lb : qjtDenomFloor C ≤ diracRho C (qjtR C k 1) := by
    simpa using diracRho_qjtR_ge_on_Ioc hC k h1mem (le_refl 1)
  have hR_mono : qjtR C k 1 ≤ qjtR C k s := by
    have hF1 := qjtMass_qjtR_eq_integral hC k h1mem
    have hFs := qjtMass_qjtR_eq_integral hC k hs
    have hle_int : ∫ v in (0 : ℝ)..1, canonicalQEdgeDensity (qjtMesh k) v ≤
        ∫ v in (0 : ℝ)..s, canonicalQEdgeDensity (qjtMesh k) v := by
      have hcont_pull : Continuous (fun v => qjtEdgeMass k * qjtRawR k (qjtARaw k * Real.cos (qjtMesh k * v)) *
          qjtARaw k * qjtMesh k * Real.sin (qjtMesh k * v)) :=
        (((continuous_const.mul ((qjtRawR_continuous k).comp (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).mul
          continuous_const).mul continuous_const).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
      have hint_s : IntegrableOn (fun v => canonicalQEdgeDensity (qjtMesh k) v) (Ioo 0 s) volume :=
        ((hcont_pull.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).congr_fun
          (fun v hv => qjtRawR_pullback_eq k ⟨hv.1, hv.2.trans hs.2⟩) measurableSet_Ioo
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hs.1.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_set hint_s ?_ (Eventually.of_forall (Ioo_subset_Ioo_right hs1))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      rw [← qjtRawR_pullback_eq k ⟨hv.1, hv.2.trans hs.2⟩]
      have hθ0 : 0 ≤ qjtMesh k * v := mul_nonneg (qjtMesh_pos k).le hv.1.le
      have hθpi : qjtMesh k * v ≤ Real.pi := by
        have := (mul_lt_mul_of_pos_left (hv.2.trans hs.2) (qjtMesh_pos k)).le
        rwa [mul_div_cancel₀ _ (qjtMesh_pos k).ne'] at this
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (qjtEdgeMass_pos k).le
        (qjtRawR_pos_open k (qjtAngle_mem_Ioo k ⟨hv.1, hv.2.trans hs.2⟩)).le)
        (qjtARaw_pos k).le) (qjtMesh_pos k).le)
        (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi)
    have hF_le : qjtMass C (qjtR C k 1) ≤ qjtMass C (qjtR C k s) := by linarith
    have hR1_nn : 0 ≤ qjtR C k 1 := (qjtECanon_pos_open hC k (qjtAngle_mem_Ioo k h1mem)).le
    have hRs_nn : 0 ≤ qjtR C k s := (qjtECanon_pos_open hC k (qjtAngle_mem_Ioo k hs)).le
    have hF1_nn : 0 ≤ qjtMass C (qjtR C k 1) := by
      rw [← qjtMass_zero C]; exact (qjtMass_strictMonoOn hC).monotoneOn self_mem_Ici hR1_nn hR1_nn
    have hFs_nn : 0 ≤ qjtMass C (qjtR C k s) := hF1_nn.trans hF_le
    have := (qjtCanonInv_strictMonoOn hC).monotoneOn hF1_nn hFs_nn hF_le
    rwa [qjtCanonInv_qjtMass hC hR1_nn, qjtCanonInv_qjtMass hC hRs_nn] at this
  have hR1_nn : 0 ≤ qjtR C k 1 := (qjtECanon_pos_open hC k (qjtAngle_mem_Ioo k h1mem)).le
  exact h1_lb.trans ((diracRho_strictMonoOn hC).monotoneOn hR1_nn (hR1_nn.trans hR_mono) hR_mono)

/-- Single uniform envelope constant `A₀(C)` covering small-`s` derivative, large-`s` derivative,
and the density exponential envelope. -/
def qjtUniformA0 (C : ℝ) : ℝ :=
  max (Real.exp 2)
    (max ((2 * Real.exp (2 + 2 * Real.pi) / Real.pi) / qjtDenomFloor C)
      (Real.exp 2 / qjtDenomFloor C))

lemma qjtUniformA0_pos (C : ℝ) : 0 < qjtUniformA0 C :=
  lt_of_lt_of_le (Real.exp_pos 2) (le_max_left _ _)

theorem abs_deriv_qjtR_small {C : ℝ} (hC : 0 < C) (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (Real.pi / qjtMesh k)) (hs1 : s ≤ 1) :
    |deriv (qjtR C k) s| ≤ qjtUniformA0 C * s := by
  rw [(hasDerivAt_qjtR hC k hs).deriv]
  have hden_lb := diracRho_qjtR_ge_on_Ioc hC k hs hs1
  have hden_pos : 0 < diracRho C (qjtR C k s) :=
    lt_of_lt_of_le (mul_pos (qjtDenomFloor_pos hC) hs.1) hden_lb
  have hnum_nn : 0 ≤ canonicalQEdgeDensity (qjtMesh k) s :=
    (by positivity : (0 : ℝ) ≤ (8 / Real.pi ^ 3) * s ^ 2).trans
      (canonicalQEdgeDensity_ge_on_Ioc (qjtMesh_pos k) (qjtMesh_le_one k) hs.1 hs1)
  rw [abs_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
  have hnum_ub := canonicalQEdgeDensity_le_sq_on_Ioc (qjtMesh_pos k) (qjtMesh_le_one k) hs.1 hs1
  calc canonicalQEdgeDensity (qjtMesh k) s / diracRho C (qjtR C k s)
      ≤ ((2 * Real.exp (2 + 2 * Real.pi) / Real.pi) * s ^ 2) / (qjtDenomFloor C * s) :=
        div_le_div₀ (by positivity) hnum_ub (mul_pos (qjtDenomFloor_pos hC) hs.1) hden_lb
    _ = ((2 * Real.exp (2 + 2 * Real.pi) / Real.pi) / qjtDenomFloor C) * s := by
        field_simp [hs.1.ne', (qjtDenomFloor_pos hC).ne']
    _ ≤ qjtUniformA0 C * s :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hs.1.le

theorem abs_deriv_qjtR_large {C : ℝ} (hC : 0 < C) (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (Real.pi / qjtMesh k)) (hs1 : 1 ≤ s) :
    |deriv (qjtR C k) s| ≤ qjtUniformA0 C * diracRhoS s := by
  rw [(hasDerivAt_qjtR hC k hs).deriv]
  have hden_lb := diracRho_qjtR_ge_one hC k hs hs1
  have hden_pos : 0 < diracRho C (qjtR C k s) := lt_of_lt_of_le (qjtDenomFloor_pos hC) hden_lb
  have hnum_nn : 0 ≤ canonicalQEdgeDensity (qjtMesh k) s := by
    rw [← qjtRawR_pullback_eq k hs]
    have hθ0 : 0 ≤ qjtMesh k * s := mul_nonneg (qjtMesh_pos k).le hs.1.le
    have hθpi : qjtMesh k * s ≤ Real.pi := by
      have := (mul_lt_mul_of_pos_left hs.2 (qjtMesh_pos k)).le
      rwa [mul_div_cancel₀ _ (qjtMesh_pos k).ne'] at this
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (qjtEdgeMass_pos k).le
      (qjtRawR_pos_open k (qjtAngle_mem_Ioo k hs)).le)
      (qjtARaw_pos k).le) (qjtMesh_pos k).le)
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi)
  rw [abs_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
  have hnum_ub := canonicalQEdgeDensity_le_exp_two (qjtMesh_pos k) (qjtMesh_le_one k) hs.1
  calc canonicalQEdgeDensity (qjtMesh k) s / diracRho C (qjtR C k s)
      ≤ (Real.exp 2 * diracRhoS s) / qjtDenomFloor C :=
        div_le_div₀ (mul_nonneg (Real.exp_pos 2).le (diracRhoS_nonneg hs.1.le)) hnum_ub (qjtDenomFloor_pos hC) hden_lb
    _ = (Real.exp 2 / qjtDenomFloor C) * diracRhoS s := by ring
    _ ≤ qjtUniformA0 C * diracRhoS s :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (diracRhoS_nonneg hs.1.le)

theorem qjtRho_le_envelope {C : ℝ} (hC : 0 < C) (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (Real.pi / qjtMesh k)) :
    qjtMass C (qjtLCut C k) * qjtRawR k (qjtARaw k * Real.cos (qjtMesh k * s)) *
        qjtARaw k * qjtMesh k * Real.sin (qjtMesh k * s) ≤
      qjtUniformA0 C * (1 + s) * Real.exp (2 * Real.pi * s) := by
  rw [qjtMass_qjtLCut hC k, qjtRawR_pullback_eq k hs]
  have h1 := canonicalQEdgeDensity_le_exp_envelope (qjtMesh_pos k) (qjtMesh_le_one k) hs.1
  have h2 : Real.exp 2 ≤ qjtUniformA0 C := le_max_left _ _
  calc canonicalQEdgeDensity (qjtMesh k) s
      ≤ Real.exp 2 * (1 + s) * Real.exp (2 * Real.pi * s) := h1
    _ ≤ qjtUniformA0 C * (1 + s) * Real.exp (2 * Real.pi * s) := by
        have hpos : 0 ≤ (1 + s) * Real.exp (2 * Real.pi * s) :=
          mul_nonneg (by linarith [hs.1]) (Real.exp_pos _).le
        nlinarith

/-- Compact sup bound on `qjtRawR k` over `[-a_k, a_k]`. -/
def qjtRawRSup (k : ℕ) : ℝ :=
  sSup ((qjtRawR k) '' Icc (-(qjtARaw k)) (qjtARaw k))

lemma qjtRawR_le_sup (k : ℕ) {x : ℝ} (hx : x ∈ Icc (-(qjtARaw k)) (qjtARaw k)) :
    qjtRawR k x ≤ qjtRawRSup k :=
  le_csSup (isCompact_Icc.image_of_continuousOn (qjtRawR_continuous k).continuousOn).bddAbove ⟨x, hx, rfl⟩

lemma qjtRawRSup_nonneg (k : ℕ) : 0 ≤ qjtRawRSup k :=
  (qjtRawR_nonneg k ⟨by linarith [qjtARaw_pos k], by linarith [qjtARaw_pos k]⟩).trans
    (qjtRawR_le_sup k ⟨by linarith [qjtARaw_pos k], by linarith [qjtARaw_pos k]⟩)

/-- Fixed-`k` raw-coordinate Lipschitz bound `G_lip(C, k)` via the two-region split `s ≤ 1` vs `s ≥ 1`. -/
def qjtRawGLip (C : ℝ) (k : ℕ) : ℝ :=
  max (Real.pi * qjtUniformA0 C / (2 * qjtARaw k * (qjtMesh k) ^ 2))
    (qjtEdgeMass k * qjtRawRSup k / qjtDenomFloor C)

lemma qjtRawGLip_nonneg (C : ℝ) (k : ℕ) : 0 ≤ qjtRawGLip C k := by
  have h1 : 0 ≤ Real.pi * qjtUniformA0 C / (2 * qjtARaw k * (qjtMesh k) ^ 2) :=
    div_nonneg (mul_nonneg Real.pi_pos.le (qjtUniformA0_pos C).le)
      (mul_nonneg (mul_nonneg zero_le_two (qjtARaw_pos k).le) (sq_nonneg _))
  exact h1.trans (le_max_left _ _)

private lemma exists_angle_of_mem_Ioo (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-(qjtARaw k)) (qjtARaw k)) :
    ∃ s ∈ Ioo (0 : ℝ) (Real.pi / qjtMesh k), qjtARaw k * Real.cos (qjtMesh k * s) = x := by
  have ha := qjtARaw_pos k
  have hm := qjtMesh_pos k
  set u : ℝ := x / qjtARaw k
  have hu1 : -1 < u := by dsimp only [u]; rw [lt_div_iff₀ ha]; linarith [hx.1]
  have hu2 : u < 1 := by dsimp only [u]; rw [div_lt_iff₀ ha]; linarith [hx.2]
  set θ : ℝ := Real.arccos u
  have hcos : Real.cos θ = u := Real.cos_arccos hu1.le hu2.le
  have hθ0 : 0 < θ := lt_of_le_of_ne (Real.arccos_nonneg u) fun h0 => by
    rw [← h0, Real.cos_zero] at hcos; linarith
  have hθpi : θ < Real.pi := lt_of_le_of_ne (Real.arccos_le_pi u) fun hpi => by
    rw [hpi, Real.cos_pi] at hcos; linarith
  refine ⟨θ / qjtMesh k, ⟨div_pos hθ0 hm, div_lt_div_of_pos_right hθpi hm⟩, ?_⟩
  rw [mul_div_cancel₀ _ hm.ne', hcos]; dsimp only [u]; exact mul_div_cancel₀ x ha.ne'

/-- **Raw-coordinate Lipschitz bound:** `|e_k'(x)| ≤ qjtRawGLip C k` on `(-a_k, a_k)`. -/
theorem abs_deriv_qjtECanon_le {C : ℝ} (hC : 0 < C) (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-(qjtARaw k)) (qjtARaw k)) :
    |deriv (qjtECanon C k) x| ≤ qjtRawGLip C k := by
  rcases exists_angle_of_mem_Ioo k hx with ⟨s, hs, hcos⟩
  rw [(hasDerivAt_qjtECanon hC k hx).deriv, abs_neg]
  have hden_pos : 0 < diracRho C (qjtECanon C k x) := diracRho_pos hC (qjtECanon_pos_open hC k hx)
  have hnum_pos : 0 < qjtEdgeMass k * qjtRawR k x := mul_pos (qjtEdgeMass_pos k) (qjtRawR_pos_open k hx)
  rw [abs_of_pos (div_pos hnum_pos hden_pos)]
  by_cases hs1 : s ≤ 1
  · -- Near `x = a_k` (`0 < s ≤ 1`): use `|e_k'(x)| = |R_k'(s)| / (a_k ℓ_k sin(ℓ_k s))`
    have hm := qjtMesh_pos k
    have ha := qjtARaw_pos k
    have hls_le : qjtMesh k * s ≤ Real.pi / 2 := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith [qjtMesh_le_one k]
    have hsin_lb : (2 / Real.pi) * (qjtMesh k * s) ≤ Real.sin (qjtMesh k * s) :=
      Real.mul_le_sin (mul_nonneg hm.le hs.1.le) hls_le
    have hsin_pos : 0 < Real.sin (qjtMesh k * s) :=
      lt_of_lt_of_le (mul_pos (div_pos two_pos Real.pi_pos) (mul_pos hm hs.1)) hsin_lb
    have hid : qjtEdgeMass k * qjtRawR k x / diracRho C (qjtECanon C k x) =
        |deriv (qjtR C k) s| / (qjtARaw k * qjtMesh k * Real.sin (qjtMesh k * s)) := by
      rw [(hasDerivAt_qjtR hC k hs).deriv]
      have hR_eq : qjtR C k s = qjtECanon C k x := by unfold qjtR; rw [hcos]
      have hpull := qjtRawR_pullback_eq k hs
      rw [hcos] at hpull
      rw [hR_eq, ← hpull, abs_of_pos (div_pos (mul_pos (mul_pos (mul_pos hnum_pos ha) hm) hsin_pos) hden_pos)]
      field_simp [hden_pos.ne', ha.ne', hm.ne', hsin_pos.ne']
    rw [hid]
    have hR_ub := abs_deriv_qjtR_small hC k hs hs1
    calc |deriv (qjtR C k) s| / (qjtARaw k * qjtMesh k * Real.sin (qjtMesh k * s))
        ≤ (qjtUniformA0 C * s) / (qjtARaw k * qjtMesh k * ((2 / Real.pi) * (qjtMesh k * s))) :=
          div_le_div₀ (mul_nonneg (qjtUniformA0_pos C).le hs.1.le) hR_ub
            (mul_pos (mul_pos ha hm) (mul_pos (div_pos two_pos Real.pi_pos) (mul_pos hm hs.1)))
            (mul_le_mul_of_nonneg_left hsin_lb (mul_pos ha hm).le)
      _ = Real.pi * qjtUniformA0 C / (2 * qjtARaw k * (qjtMesh k) ^ 2) := by
          field_simp [Real.pi_pos.ne', ha.ne', hm.ne', hs.1.ne']
      _ ≤ qjtRawGLip C k := le_max_left _ _
  · -- Away from `x = a_k` (`s ≥ 1`): use compact bound on `r_k` and uniform floor `qjtDenomFloor C`
    have hs1' : 1 ≤ s := le_of_not_ge hs1
    have hR_eq : qjtR C k s = qjtECanon C k x := by unfold qjtR; rw [hcos]
    have hden_lb : qjtDenomFloor C ≤ diracRho C (qjtECanon C k x) := by
      rw [← hR_eq]; exact diracRho_qjtR_ge_one hC k hs hs1'
    have hr_ub : qjtRawR k x ≤ qjtRawRSup k := qjtRawR_le_sup k ⟨hx.1.le, hx.2.le⟩
    calc qjtEdgeMass k * qjtRawR k x / diracRho C (qjtECanon C k x)
        ≤ (qjtEdgeMass k * qjtRawRSup k) / qjtDenomFloor C :=
          div_le_div₀ (mul_nonneg (qjtEdgeMass_pos k).le (qjtRawRSup_nonneg k))
            (mul_le_mul_of_nonneg_left hr_ub (qjtEdgeMass_pos k).le)
            (qjtDenomFloor_pos hC) hden_lb
      _ ≤ qjtRawGLip C k := le_max_right _ _

end SixBirdsBH.Replica.Gravitational.ReplicaCoMoving
