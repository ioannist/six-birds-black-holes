import SixBirdsBH.Replica.Gravitational.WallRootContraction
import SixBirdsBH.Replica.Gravitational.WallChartFullExport

/-!
# M4B.4 Mean Root: Exact Full-Ensemble Physical Mean Root `ξ_b`

Applies `banach_closed_ball_two_point_root` to the complete physical residual map
`F_D(ξ) = physFullMeanMap ... i ξ` supplied by `m4b3br_full_physical_response_package`:
- produces a deterministic sequence `ξ_b : ∀ i, HsHead s (hSeq i)` (equal to `0` before the
  eventual contraction threshold, avoiding any postselection);
- proves `‖ξ_b i‖ → 0`, eventually `‖ξ_b i‖ ≤ r_phys / 2` and `F_D(ξ_b i) = 0`;
- perturbs the zero-parameter inverse `‖A_0⁻¹‖ ≤ 4 I_s` via `continuousLinearEquiv_of_pert`
  to obtain a uniform inverse bound `‖A_b⁻¹‖ ≤ 8 I_s` for the actual Jacobian `A_b = DF_D(ξ_b)`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallRoot

open Classical Metric Filter Set Real
open SixBirdsBH.Replica.Gravitational SixBirdsBH.Replica.Gravitational.WallChart
open SixBirdsBH.Replica.Gravitational.WallInverse WallFactory WallCoarse
open scoped Topology

/-- Exact deterministic full-ensemble physical mean root `ξ_b` with vanishing norm and
uniform inverse bound `‖DF_D(ξ_b)⁻¹‖ ≤ 8 I_s`, derived directly from `FullPhysicalResponseProp`. -/
theorem full_mean_root_of_package {lam b₀ c : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    {s : ℕ}
    (P : ℕ → ℝ → ℝ → ℝ) (wSpec : ∀ D, (Fin D → ℝ) → Fin D → ℝ)
    {r_phys C_phys I_s : ℝ} (hr : 0 < r_phys) (hC : 0 < C_phys) (hI : 0 < I_s)
    (A_star G_star : ℝ)
    (hr_half : r_phys ≤ chartFixedRadius A_star G_star / 2)
    (L : ComplexLaboratory lam) (hSeq : ℕ → ℕ)
    (c_target : ∀ i, HsHead s (hSeq i))
    (hc2_ev : ∀ᶠ i in atTop,
      ∀ ξ ∈ ball (0 : HsHead s (hSeq i)) (chartFixedRadius A_star G_star),
        HasFDerivAt (physFullMeanMap (c := c) hl h₀ P wSpec L s hSeq A_star G_star c_target i)
          (physFullMeanMapDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i ξ) ξ ∧
        HasFDerivAt (physFullMeanMapDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i)
          (physFullMeanMapDeriv2 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i ξ) ξ)
    (hzero : Tendsto (fun i => ‖physFullMeanMap (c := c) hl h₀ P wSpec L s hSeq A_star G_star c_target i 0‖)
      atTop (𝓝 0))
    (hinv0 : ∀ᶠ i in atTop, ∃ e : HsHead s (hSeq i) ≃L[ℝ] HsHead s (hSeq i),
      e.toContinuousLinearMap = physFullMeanMapDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i 0 ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ 4 * I_s)
    (hhess : ∀ᶠ i in atTop, ∀ ξ : HsHead s (hSeq i), ‖ξ‖ ≤ r_phys →
      ‖physFullMeanMapDeriv2 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i ξ‖ ≤ C_phys) :
    let ρ : ℝ := min (r_phys / 2) ((16 * I_s * C_phys)⁻¹)
    ∃ ξ_b : ∀ i, HsHead s (hSeq i),
      (∀ i, ‖ξ_b i‖ ≤ r_phys / 2) ∧
      Tendsto (fun i => ‖ξ_b i‖) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop,
        ‖ξ_b i‖ ≤ ρ ∧
        physFullMeanMap (c := c) hl h₀ P wSpec L s hSeq A_star G_star c_target i (ξ_b i) = 0 ∧
        (∀ w : HsHead s (hSeq i), ‖w‖ ≤ ρ →
          physFullMeanMap (c := c) hl h₀ P wSpec L s hSeq A_star G_star c_target i w = 0 →
          w = ξ_b i) ∧
        ∃ e_b : HsHead s (hSeq i) ≃L[ℝ] HsHead s (hSeq i),
          e_b.toContinuousLinearMap =
            physFullMeanMapDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i (ξ_b i) ∧
          ‖e_b.symm.toContinuousLinearMap‖ ≤ 8 * I_s := by
  let ρ : ℝ := min (r_phys / 2) ((16 * I_s * C_phys)⁻¹)
  have hρ_pos : 0 < ρ := lt_min (half_pos hr) (by positivity)
  have hρ_half : ρ ≤ r_phys / 2 := min_le_left _ _
  have hρ_r : ρ ≤ r_phys := hρ_half.trans (by linarith)
  have hρ_inv : ρ ≤ (16 * I_s * C_phys)⁻¹ := min_le_right _ _
  have hρ_ball : ρ < chartFixedRadius A_star G_star := by linarith
  have hcon : (4 * I_s) * (C_phys * ρ) ≤ 1 / 2 := by
    have h1 : (4 * I_s * C_phys) * ρ ≤ (4 * I_s * C_phys) * (16 * I_s * C_phys)⁻¹ :=
      mul_le_mul_of_nonneg_left hρ_inv (by positivity)
    have h2 : (4 * I_s * C_phys) * (16 * I_s * C_phys)⁻¹ = 1 / 4 := by
      field_simp [hI.ne', hC.ne']; ring
    linarith
  let Good (i : ℕ) : Prop :=
    ∃ v : HsHead s (hSeq i),
      ‖v‖ ≤ ρ ∧
      ‖v‖ ≤ 8 * I_s * ‖physFullMeanMap (c := c) hl h₀ P wSpec L s hSeq A_star G_star c_target i 0‖ ∧
      physFullMeanMap (c := c) hl h₀ P wSpec L s hSeq A_star G_star c_target i v = 0 ∧
      (∀ w : HsHead s (hSeq i), ‖w‖ ≤ ρ →
        physFullMeanMap (c := c) hl h₀ P wSpec L s hSeq A_star G_star c_target i w = 0 → w = v) ∧
      ∃ e_b : HsHead s (hSeq i) ≃L[ℝ] HsHead s (hSeq i),
        e_b.toContinuousLinearMap =
          physFullMeanMapDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i v ∧
        ‖e_b.symm.toContinuousLinearMap‖ ≤ 8 * I_s
  have hgood_ev : ∀ᶠ i in atTop, Good i := by
    filter_upwards [hc2_ev, hinv0, hhess,
      hzero.eventually (Iic_mem_nhds (show (0 : ℝ) < ρ / (8 * I_s) by positivity))] with
      i hc2 ⟨e₀, he₀_eq, he₀_inv⟩ hh hz0
    let F := physFullMeanMap (c := c) hl h₀ P wSpec L s hSeq A_star G_star c_target i
    let F' := physFullMeanMapDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i
    let F'' := physFullMeanMapDeriv2 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i
    have hsub_ball : ∀ z : HsHead s (hSeq i), z ∈ closedBall 0 ρ →
        z ∈ ball 0 (chartFixedRadius A_star G_star) := fun z hz => by
      rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hz; linarith
    obtain ⟨hdiff, hlip⟩ := fderiv_and_two_point_of_hess_le F F' F'' (x₀ := 0) (r := ρ) (C := C_phys) hC.le
      (fun z hz => (hc2 z (hsub_ball z hz)).1)
      (fun z hz => (hc2 z (hsub_ball z hz)).2)
      (fun z hz => hh z ((mem_closedBall_zero_iff.mp hz).trans hρ_r))
    have hlip' : ∀ v ∈ closedBall (0 : HsHead s (hSeq i)) ρ,
        ∀ w ∈ closedBall (0 : HsHead s (hSeq i)) ρ,
        ‖F v - F w - e₀ (v - w)‖ ≤ (C_phys * ρ) * ‖v - w‖ := fun v hv w hw => by
      have : e₀ (v - w) = F' 0 (v - w) := congrArg (fun T => T (v - w)) he₀_eq
      rw [this]; exact hlip v hv w hw
    have hr0_bd : ‖e₀.symm (F 0)‖ ≤ ρ / 2 := by
      calc ‖e₀.symm (F 0)‖ ≤ ‖e₀.symm.toContinuousLinearMap‖ * ‖F 0‖ :=
            e₀.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ (4 * I_s) * (ρ / (8 * I_s)) := mul_le_mul he₀_inv hz0 (norm_nonneg _) (by positivity)
        _ = ρ / 2 := by field_simp [hI.ne']; ring
    obtain ⟨v, hv_mem, hvF, hv_norm, hv_uniq⟩ :=
      banach_closed_ball_two_point_root F e₀ (B := 4 * I_s) (ε := C_phys * ρ) (r := ρ)
        (by positivity) (by positivity) hρ_pos.le he₀_inv hlip' hcon hr0_bd
    have hv_le : ‖v‖ ≤ 8 * I_s * ‖F 0‖ := by
      calc ‖v‖ ≤ 2 * ‖e₀.symm (F 0)‖ := hv_norm
        _ ≤ 2 * (‖e₀.symm.toContinuousLinearMap‖ * ‖F 0‖) :=
            mul_le_mul_of_nonneg_left (e₀.symm.toContinuousLinearMap.le_opNorm _) (by norm_num)
        _ ≤ 2 * ((4 * I_s) * ‖F 0‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he₀_inv (norm_nonneg _)) (by norm_num)
        _ = 8 * I_s * ‖F 0‖ := by ring
    have hpert : ‖F' v - e₀.toContinuousLinearMap‖ ≤ (2 * (4 * I_s))⁻¹ := by
      rw [he₀_eq]
      have h1 : ‖F' v - F' 0‖ ≤ C_phys * ρ := by
        calc ‖F' v - F' 0‖ ≤ C_phys * ‖v - 0‖ := hdiff v hv_mem
          _ = C_phys * ‖v‖ := by simp
          _ ≤ C_phys * ρ := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hv_mem) hC.le
      have h2 : C_phys * ρ ≤ (2 * (4 * I_s))⁻¹ := by
        calc C_phys * ρ ≤ C_phys * (16 * I_s * C_phys)⁻¹ := mul_le_mul_of_nonneg_left hρ_inv hC.le
          _ = (16 * I_s)⁻¹ := by field_simp [hI.ne', hC.ne']
          _ ≤ (2 * (4 * I_s))⁻¹ := by
              rw [inv_le_inv₀ (by positivity) (by positivity)]; linarith
      exact h1.trans h2
    obtain ⟨e_b, heb_eq, heb_inv⟩ :=
      continuousLinearEquiv_of_pert e₀ (by positivity : 0 < 4 * I_s) he₀_inv hpert
    exact ⟨v, mem_closedBall_zero_iff.mp hv_mem, hv_le, hvF,
      fun w hw hFw => hv_uniq w (mem_closedBall_zero_iff.mpr hw) hFw,
      e_b, heb_eq, heb_inv.trans_eq (by ring)⟩
  let ξ_b : ∀ i, HsHead s (hSeq i) := fun i => if h : Good i then Classical.choose h else 0
  have hξ_all : ∀ i, ‖ξ_b i‖ ≤ r_phys / 2 := fun i => by
    dsimp only [ξ_b]
    split_ifs with h
    · exact (Classical.choose_spec h).1.trans hρ_half
    · simp only [norm_zero]; linarith
  have hξ_lim : Tendsto (fun i => ‖ξ_b i‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hgood_ev.mono fun i h => by
        dsimp only [ξ_b]; rw [dif_pos h]; exact (Classical.choose_spec h).2.1)
      (by simpa using hzero.const_mul (8 * I_s))
  refine ⟨ξ_b, hξ_all, hξ_lim, hgood_ev.mono fun i h => ?_⟩
  dsimp only [ξ_b]; rw [dif_pos h]
  have hs' := Classical.choose_spec h
  exact ⟨hs'.1, hs'.2.2.1, hs'.2.2.2.1, hs'.2.2.2.2⟩

end SixBirdsBH.Replica.Gravitational.WallRoot
