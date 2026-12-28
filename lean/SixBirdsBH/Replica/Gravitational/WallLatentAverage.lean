import SixBirdsBH.Replica.Gravitational.WallLatentFrozen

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

variable (hS : spatial lam b₀ S) (hv : ∀ x, |x| ≤ wall lam → |vD D x| ≤ (D:ℝ)^(1/4:ℝ))
  (hg : grain D S ≤ 1) (hx : order lam X)


variable {U : ℕ → ℝ} (hU : control lam b₀ U)
include hf hr hS hv hg hU in
theorem scaled_variation (hD : 2 ≤ D) (hm : wall lam + 2*grain D S ≤ b)
    (hz : Measurable (vD D)) :
    |(D:ℝ)*(variation hl (displaced lam b₀ vD D) f - bias hl D f)| ≤
      6*K*((D:ℝ)*grain D S^2+(D:ℝ)*meanDistance hl D) +
        K*(latentBill hl D*∑' m, U m) := by
  haveI := probability hl hD
  have hd : 0 < D := by omega
  have hp : (D:ℝ) ≠ 0 := by positivity
  have hw : wall lam ≤ b := by linarith [grain_nn hS.1 D]
  have hu := (inside lam D).mono fun _ hx => shift_inside hd hS hv hg hx hm
  have hi := delta_int hl hD (displaced_measurable hl b₀ hz) hu hf.continuous
  have hj := wall_int hl hD (error_cont hl D hf.continuous)
  have hs : Integrable (fun X => delta hl (displaced lam b₀ vD D X) f - delta hl X f)
      (law lam D) := hi.sub hj
  have hk := wall_int hl hD (frozen_cont hl hU f D)
  have ht := ((integrable_const (grain D S ^ 2)).add
    (wall_int hl hD (distance_cont hl))).const_mul (6*K)
  have hc : |variation hl (displaced lam b₀ vD D) f - bias hl D f -
      ∫ X, frozen hl b₀ f X ∂law lam D| ≤ 6*K*(grain D S^2 + meanDistance hl D) := by
    unfold variation bias meanDistance
    rw [←integral_sub hi hj,←integral_sub hs hk,←Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ht
      ((inside lam D).mono fun X hx => frozen_price hl hd hf hr hS hv hg hx hm)).trans_eq ?_
    change (∫ X, 6*K * (grain D S^2 + distance2 hl X) ∂law lam D) = _
    rw [integral_const_mul,integral_add (integrable_const _) (wall_int hl hD (distance_cont hl)),
      integral_const,probReal_univ,one_smul]
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have he := abs_add_le (variation hl (displaced lam b₀ vD D) f - bias hl D f -
    ∫ X, frozen hl b₀ f X ∂law lam D) (∫ X, frozen hl b₀ f X ∂law lam D)
  rw [sub_add_cancel] at he
  refine (mul_le_mul_of_nonneg_left (he.trans (add_le_add hc (frozen_mean hl hr hU hD hw)))
    (Nat.cast_nonneg D)).trans_eq ?_
  field_simp <;> ring

#print axioms scaled_variation
end SixBirdsBH.Replica.Gravitational.WallInverse
