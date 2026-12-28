import SixBirdsBH.Replica.Gravitational.WallWidthCells

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium BohrSpectralQuantiles
variable {lam b₀ B R x y z S K A L m a c t J : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
variable {d : ℕ} {X Y : Fin d → ℝ}

variable (hm : 0 < m) (hf : ∀ x, |x| ≤ bohrRawRadius lam → m ≤ bohrRawQProfile lam x)
variable (hx : |x| ≤ bohrRawRadius lam) (hy : |y| ≤ bohrRawRadius lam)

variable {j : ℕ} {u v : Fin d}
variable {C : Type*} {E : C → Type*} {σ : (Σ k, E k) ≃ Fin d}

variable (p : Tags) (hΦ : 0 < p.Φ) (hd : 0 < d)
variable {vD : ℕ → ℝ → ℝ} (hv : driftSmall lam vD)

include hl

theorem good_distance (hd : 0 < d) (h : X ∉ bad hl d) :
    √(fee hl X) ≤ (1+2*bohrRawRadius lam)*(d:ℝ)^(-7/12:ℝ) := by
  have ha := radius_pos hl
  have ht := Real.rpow_le_rpow_of_exponent_le (x := (d:ℝ)) (by exact_mod_cast hd)
    (by norm_num : (-5/8:ℝ) ≤ -7/12)
  rw [fee,indicator_of_notMem h,add_zero,Real.sqrt_sq (by unfold bound; positivity)]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

include hm hf in
theorem spread (hj : 0 < j) (hjd : j ≤ d) (he : newSlot j u = newSlot j v)
    (hc : close hl Y (L*√(fee hl X))) (h : X ∉ bad hl d) (hL : 0 ≤ L) :
    |Y u - Y v| ≤ Joint.diameter
      (((lowerScale lam m)⁻¹)^(2/3:ℝ) + 2*L*(1+2*bohrRawRadius lam)) j d := by
  have ha := radius_pos hl
  have := lowerScale_pos hl hm
  let R := ((lowerScale lam m)⁻¹)^(2/3:ℝ)
  let W := 2*L*(1+2*bohrRawRadius lam)
  have he₁ := mul_le_mul_of_nonneg_left (good_distance hl (hj.trans_le hjd) h) hL
  have he₂ := rank_spread hl hm hf hj hjd he
  have he₃ := (abs_sub_le (Y u) (classicalLocation hl u) (Y v)).trans
    (add_le_add (hc u) ((abs_sub_le _ (classicalLocation hl v) _).trans
      (add_le_add he₂ ((abs_sub_comm _ _).le.trans (hc v)))))
  refine he₃.trans ?_
  have h₁ : 0 ≤ R*(d:ℝ)^(-7/12:ℝ) := by unfold R; positivity
  have h₂ : 0 ≤ W*(j:ℝ)^((-2:ℝ)/3) := by unfold W; positivity
  unfold Joint.diameter
  unfold R at h₁
  unfold W at h₂
  linarith only [h₁,h₂,he₁]

#print axioms good_distance
#print axioms spread
end SixBirdsBH.Replica.Gravitational.WallInverse
