import SixBirdsBH.Replica.Gravitational.WallOrbitVolume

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

variable {P Q : ℕ → ℝ} {R T : ℝ}

open Metric
variable {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L) {e : ℕ → ℝ}


open ProbabilityTheory
variable {M : Type*} [MeasurableSpace M] (w : Kernel ℝ M) (l : M → ℕ → ℝ)
  (hm : Measurable l) (hv : ∀ L, B ≤ L → w L univ = ENNReal.ofReal (wpVolume L))
  (hg : ∀ L, B ≤ L → ∀ᵐ X ∂w L, (∀ i, B ≤ l X i) → marked B L (l X))


include hB hv hg

theorem wp_price (L : ℝ) (hL : 0 ≤ L) :
    |wpProfile w l B L| ≤ profilePrice B * exp ((packingConstant B+3)*L) := by
  unfold wpProfile
  by_cases hu : L ∈ Ici B
  · haveI : IsFiniteMeasure (w L) := ⟨by rw [hv L hu];exact ENNReal.ofReal_lt_top⟩
    have hb := norm_integral_le_of_norm_le_const (wp_det_bound hB w l hg hu)
    rw [measureReal_def,hv L hu,ENNReal.toReal_ofReal (by unfold wpVolume;positivity),
      Real.norm_eq_abs] at hb
    rw [indicator_of_mem hu,integral_congr_ae (wp_product hB w l hg hu),abs_mul,abs_of_nonneg hL]
    refine (mul_le_mul_of_nonneg_left hb hL).trans ?_
    rw [mul_comm _ (wpVolume L),←mul_assoc]
    refine (mul_le_mul_of_nonneg_right (volume_charge hL) (exp_pos _).le).trans_eq ?_
    unfold profilePrice
    rw [mul_add,mul_one,add_mul,exp_add,exp_add]
    ring
  rw [indicator_of_notMem hu,abs_zero]
  unfold profilePrice;positivity

variable (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
  (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)

include hm bey hΦ hΩ h₁ h₂ in
theorem geometric_return :
    ratioLimits hl p (torusSpectrum hl B (wpProfile w l B)) ∧
      ∀ᶠ d : ℕ in atTop, ∀ᵐ X ∂law lam d,
        StrictMono (torusSpectrum hl B (wpProfile w l B) d X) :=
  torus_return hl bey hB p hΦ hΩ h₁ h₂ (wp_meas hB w l hm hg)
    (add_nonneg (packing_pos hB).le (by norm_num : (0:ℝ) ≤ 3)) (wp_price hB w l hv hg)

#print axioms wp_price
#print axioms geometric_return
end SixBirdsBH.Replica.Gravitational.WallInverse
