import SixBirdsBH.Replica.Gravitational.WallLatentDecay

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


variable (hv : driftSmall lam vD)

include bey hb₀ hv hf in
theorem displaced_variation :
    Tendsto (fun d : ℕ => (d:ℝ)*variation hl (displaced lam b₀ vD d) f) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := smooth_row (by
    have hf' : ContDiff ℝ ((1:ℕ)+1 : ℕ) f := by simpa using hf
    exact hf'.deriv' : ContDiff ℝ 1 (deriv f)) (wall lam + 1)
  obtain ⟨S,hS⟩ := spatial_exists hl hb₀
  obtain ⟨U,hU⟩ := control_exists hl hb₀
  have he := grain_fits (lam := lam) (b := wall lam+1) S (by linarith)
  have ht := (((grain_square S).add (distance_paid hl bey)).const_mul (6*K)).add
    (((clip_budget hl bey).mul_const (∑' m, U m)).const_mul K)
  simp only [add_zero,mul_zero,zero_mul] at ht
  have ha : Tendsto (fun d : ℕ =>
      (d:ℝ)*(variation hl (displaced lam b₀ vD d) f - bias hl d f)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_ge_atTop (2:ℕ),he,hv] with d hd hg hu
    rw [Real.norm_eq_abs]
    exact scaled_variation hl hf hK hS hu.2 hg.1 hU hd hg.2 hu.1
  have hh := ha.add (raw_two hl bey hf)
  rw [zero_add] at hh
  exact hh.congr fun _ => by ring

include hl hb₀ hv in
theorem displaced_fits (hw : wall lam < b) :
    ∀ᶠ d : ℕ in atTop, ∀ᵐ X ∂law lam d, ∀ i, |displaced lam b₀ vD d X i| ≤ b := by
  obtain ⟨S,hS⟩ := spatial_exists hl hb₀
  filter_upwards [eventually_gt_atTop (0:ℕ),grain_fits S hw,hv] with d hd hg hu
  exact (inside lam d).mono fun _ hx => shift_inside hd hS hu.2 hg.1 hx hg.2

#print axioms displaced_variation
#print axioms displaced_fits
end SixBirdsBH.Replica.Gravitational.WallInverse
