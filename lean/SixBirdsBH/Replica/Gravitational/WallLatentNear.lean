import SixBirdsBH.Replica.Gravitational.WallLatentChord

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


include hS hv hx
theorem drift_residual (i : Fin D) :
    |displaced lam b₀ vD D X i - X i - shiftField lam b₀ X (X i)| ≤ grain D S^2 := by
  convert correction_price hS.1 D (hv _ (hx i)) using 2
  unfold displaced;ring

include hg hd

theorem shift_size (i : Fin D) : |displaced lam b₀ vD D X i - X i| ≤ 2*grain D S := by
  have hh := drift_residual hS hv hx i
  have hb : |shiftField lam b₀ X (X i)| ≤ grain D S := (hS.2 D hd X).1 _ (hx i)
  have he := abs_add_le (displaced lam b₀ vD D X i-X i-shiftField lam b₀ X (X i))
    (shiftField lam b₀ X (X i))
  rw [sub_add_cancel] at he
  exact he.trans ((add_le_add hh hb).trans (by nlinarith [grain_nn hS.1 D]))

theorem shift_inside (hm : wall lam + 2*grain D S ≤ b) (i : Fin D) :
    |displaced lam b₀ vD D X i| ≤ b := by
  refine le_trans ?_ hm
  have he := shift_size hd hS hv hg hx i
  have h := abs_add_le (displaced lam b₀ vD D X i - X i) (X i)
  rw [sub_add_cancel] at h
  exact h.trans ((add_le_add he (hx i)).trans_eq (add_comm _ _))

include hl in
theorem shift_close :
    close hl (displaced lam b₀ vD D X) ((2*S+1)*√(fee hl X)) := by
  have ha := radius_pos hl
  have ht : bohrLatentScale D ≤ √(fee hl X) := by
    rw [bohr_latent_scale_exact hd]
    have h₁ : (D:ℝ)^(-7/8:ℝ) ≤ (D:ℝ)^(-5/8:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num)
    refine h₁.trans ((le_mul_of_one_le_left (by positivity)
      (show 1 ≤ 1+2*bohrRawRadius lam by linarith)).trans ?_)
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right
      (indicator_nonneg (fun _ _ => sq_nonneg _) _))
  intro i
  refine (abs_sub_le _ (X i) _).trans ((add_le_add (shift_size hd hS hv hg hx i)
    (radius_fee hl hx i)).trans ?_)
  unfold grain
  have hs : 0 ≤ S := zero_le_one.trans hS.1
  nlinarith

#print axioms drift_residual
#print axioms shift_size
#print axioms shift_inside
#print axioms shift_close
end SixBirdsBH.Replica.Gravitational.WallInverse
