import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Deterministic displacement and derivative of the same clipped-mode
pushforward, before the final spectral wall clip. -/
noncomputable section
open Set Filter
open scoped Topology

namespace SixBirdsBH.Replica.Gravitational

def bohrScalarModeClip (b x : ℝ) : ℝ := max (-b) (min b x)

private theorem bohr_scalar_mode_clip_abs (b x : ℝ) (hb : 0 ≤ b) :
    |bohrScalarModeClip b x| ≤ b := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

def bohrLatentScale (D : ℕ) : ℝ := (D : ℝ)^(1/8 : ℝ) / (D : ℝ)

/-- The centered Chebyshev modes enter after the same dimension-dependent
clip at every spatial point. `φ m` denotes the actual spatial mode with
positive index `m+1`. -/
def bohrLatentCorrection (D : ℕ) (A L X : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' m, (A m * bohrScalarModeClip ((D : ℝ)^(1/8 : ℝ) * (m+1 : ℝ)^2 * L m) (X m) /
    (D : ℝ)) * φ m x

set_option maxHeartbeats 1000000 in
/-- For the exact clipped series, summability of the spatial envelope and
the derivative envelope gives the displacement and slope on one common
spatial interval. The mode means and draws are shared across its points. -/
theorem bohr_clipped_latent_series_prices {D : ℕ} (hD : 0 < D)
    (A L X B₀ B₁ : ℕ → ℝ) (φ φ' : ℕ → ℝ → ℝ) (hL : ∀ m, 0 ≤ L m)
    (u v : ℝ)
    (hφ : ∀ m x, x ∈ Ioo u v → HasDerivAt (φ m) (φ' m x) x)
    (h₀ : ∀ m x, x ∈ Ioo u v → |φ m x| ≤ B₀ m)
    (h₁ : ∀ m x, x ∈ Ioo u v → |φ' m x| ≤ B₁ m)
    (hs₀ : Summable (fun m => |A m| * (m+1 : ℝ)^2*L m*B₀ m))
    (hs₁ : Summable (fun m => |A m| * (m+1 : ℝ)^2*L m*B₁ m)) :
    ∀ x ∈ Ioo u v,
      |bohrLatentCorrection D A L X φ x| ≤
        bohrLatentScale D * (∑' m, |A m| * (m+1 : ℝ)^2*L m*B₀ m) ∧
      DifferentiableAt ℝ (bohrLatentCorrection D A L X φ) x ∧
      |deriv (bohrLatentCorrection D A L X φ) x| ≤
        bohrLatentScale D * (∑' m, |A m| * (m+1 : ℝ)^2*L m*B₁ m) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  let c (m : ℕ) : ℝ := A m * bohrScalarModeClip ((D : ℝ)^(1/8 : ℝ) * (m+1 : ℝ)^2 * L m) (X m) / D
  let b₀ (m : ℕ) : ℝ := |A m| * (m+1 : ℝ)^2*L m*B₀ m
  let b₁ (m : ℕ) : ℝ := |A m| * (m+1 : ℝ)^2*L m*B₁ m
  have hscale : 0 ≤ bohrLatentScale D := by unfold bohrLatentScale; positivity
  have hc (m : ℕ) : |c m| ≤ bohrLatentScale D * (|A m| * (m+1 : ℝ)^2*L m) := by
    dsimp [c]
    rw [abs_div, abs_mul, abs_of_nonneg hD'.le]
    have hclip := bohr_scalar_mode_clip_abs _ (X m)
      (by have := hL m; positivity : 0 ≤ (D : ℝ)^(1/8 : ℝ) * (m+1 : ℝ)^2 * L m)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hclip (abs_nonneg _)) hD'.le).trans_eq ?_
    unfold bohrLatentScale
    ring
  have hb (B : ℕ → ℝ) (g : ℕ → ℝ → ℝ) (hB : ∀ m x, x ∈ Ioo u v → |g m x| ≤ B m)
      (m : ℕ) (x : ℝ) (hx : x ∈ Ioo u v) :
      ‖c m * g m x‖ ≤ bohrLatentScale D * (|A m| * (m+1 : ℝ)^2*L m*B m) := by
    rw [Real.norm_eq_abs, abs_mul]
    have hB₀ : 0 ≤ B m := (abs_nonneg _).trans (hB m x hx)
    have hc₀ : 0 ≤ bohrLatentScale D * (|A m| * (m+1 : ℝ)^2*L m) := by
      have := hL m
      positivity
    exact (mul_le_mul (hc m) (hB m x hx) (abs_nonneg _) hc₀).trans_eq (by ring)
  have hp₀ : Summable (fun m => bohrLatentScale D * b₀ m) := hs₀.mul_left _
  have hp₁ : Summable (fun m => bohrLatentScale D * b₁ m) := hs₁.mul_left _
  intro x hx
  have h₀x : Summable (fun m => c m * φ m x) := Summable.of_norm_bounded hp₀ (fun m => hb B₀ φ h₀ m x hx)
  have hDx : HasDerivAt (bohrLatentCorrection D A L X φ) (∑' m, c m * φ' m x) x := by
    exact hasDerivAt_tsum_of_isPreconnected hp₁ isOpen_Ioo isPreconnected_Ioo
      (fun m y hy => (hφ m y hy).const_mul (c m)) (hb B₁ φ' h₁) hx h₀x hx
  have hprice (B : ℕ → ℝ) (g : ℕ → ℝ → ℝ) (hB : ∀ m x, x ∈ Ioo u v → |g m x| ≤ B m)
      (hs : Summable (fun m => |A m| * (m+1 : ℝ)^2*L m*B m)) :
      |∑' m, c m * g m x| ≤ bohrLatentScale D * (∑' m, |A m| * (m+1 : ℝ)^2*L m*B m) := by
    let b (m : ℕ) := bohrLatentScale D * (|A m| * (m+1 : ℝ)^2*L m*B m)
    have hbs : Summable b := hs.mul_left _
    have hg : Summable (fun m => ‖c m * g m x‖) := hbs.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun m => hb B g hB m x hx)
    rw [← Real.norm_eq_abs, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hg).trans (hg.tsum_le_tsum (fun m => hb B g hB m x hx) hbs)
  exact ⟨hprice B₀ φ h₀ hs₀, hDx.differentiableAt, hDx.deriv ▸ hprice B₁ φ' h₁ hs₁⟩

theorem bohr_latent_scale_exact {D : ℕ} (hD : 0 < D) :
    bohrLatentScale D = (D : ℝ)^(-7/8 : ℝ) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  unfold bohrLatentScale
  calc
    _ = (D : ℝ)^(1/8 : ℝ)/(D : ℝ)^(1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_sub hD']; norm_num

theorem bohr_latent_scale_small (S : ℝ) :
    ∀ᶠ (D : ℕ) in atTop, bohrLatentScale D * S ≤ 1/2 := by
  have h : Tendsto (fun D : ℕ => (D : ℝ)^(-7/8 : ℝ)) atTop (𝓝 0) :=
    by simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7/8)).comp tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun D : ℕ => (D : ℝ)^(-7/8 : ℝ)*S) atTop (𝓝 0) := by
    simpa only [zero_mul] using h.mul_const S
  filter_upwards [h'.eventually_le_const (by norm_num : (0 : ℝ) < 1/2), eventually_gt_atTop 0]
    with D hd hD
  simpa only [bohr_latent_scale_exact hD] using hd

/-- The value and slope prices return on the same latent map. In
particular the fixed slope margin follows whenever its derivative price
is at most one half, as happens eventually for a fixed summable envelope. -/
theorem bohr_latent_positive_slope (Δ : ℝ → ℝ) (x S₀ S₁ : ℝ)
    (hd : DifferentiableAt ℝ Δ x) (h₀ : |Δ x| ≤ S₀) (h₁ : |deriv Δ x| ≤ S₁) (hs : S₁ ≤ 1/2) :
    |(x+Δ x)-x| ≤ S₀ ∧ 1/2 ≤ deriv (fun t => t + Δ t) x := by
  refine ⟨by simpa only [add_sub_cancel_left] using h₀, ?_⟩
  have h : HasDerivAt (fun t => t + Δ t) (1 + deriv Δ x) x := (hasDerivAt_id x).add hd.hasDerivAt
  rw [h.deriv]
  linarith [(abs_le.mp h₁).1]

#print axioms bohr_clipped_latent_series_prices
#print axioms bohr_latent_scale_exact
#print axioms bohr_latent_scale_small
#print axioms bohr_latent_positive_slope

end SixBirdsBH.Replica.Gravitational
