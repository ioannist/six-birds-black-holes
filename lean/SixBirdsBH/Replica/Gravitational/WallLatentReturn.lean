import SixBirdsBH.Replica.Gravitational.WallLatentLimit

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)


variable {b₀ : ℝ} (hb₀ : 0 < b₀) (m : ℕ)

variable {vD : ℕ → ℝ → ℝ} {S : ℝ} {x y z : ℝ}

variable (hf : ContDiff ℝ 2 f) (hr : Row b K (deriv f))

variable (hv : driftSmall lam vD) {F G F' G' : ℝ → ℝ → ℝ}


variable (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
  (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)

include bey hb₀ hv hΦ hΩ h₁ h₂ in
theorem physical_displaced : ratioLimits hl p (displaced lam b₀ vD) := by
  have hi : Smooth (fun _ _ => 1) := contDiff_const
  have h := (pre_smooth hl p hΩ h₁).falling hl
  have k := (post_smooth hl p hΩ h₂).rising hl
  have hu := h.warped hl bey hb₀ hv (hi.project hl) (thermal_reg p lam) (thermal_pos p lam)
  have hv' := h.warped hl bey hb₀ hv k (thermal_reg p lam) (thermal_pos p lam)
  have he := pre_matches hl p hΦ hΩ
  have ha := warped_congr hl hb₀ hv he (G' := fun _ _ => 1) (fun _ _ _ _ => rfl)
    (window_large hl) hu
  have hb := warped_congr hl hb₀ hv he (post_matches hl p hΦ hΩ) (window_large hl) hv'
  unfold warpedGoal avgRate at ha hb
  refine ⟨ha.congr' ?_,hb.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with d hD
    simp only [one_population,one_sum p hD]
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with d hD
    simp only [two_population,two_sum p hD]

#print axioms physical_displaced
end SixBirdsBH.Replica.Gravitational.WallInverse
