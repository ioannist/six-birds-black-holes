import SixBirdsBH.Replica.Gravitational.WallMehlerSums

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

variable {q d R u x y L : ℝ} {z : Plane}

variable (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
  (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
  {χ : ℝ → ℝ}

def leadingOne :=
  (∫ y, ∫ x, thermal p lam x * weightTag p lam p.χ₁ x y ∂prob hl ∂prob hl) / cap hl (thermal p lam)

def leadingTwo :=
  (∫ y, (∫ x, thermal p lam x * weightTag p lam p.χ₁ x y ∂prob hl) *
    (∫ z, weightTag p lam p.χ₂ y z ∂prob hl) ∂prob hl) / cap hl (thermal p lam)

theorem one_population :
    population hl (incoming p lam) (fun _ _ => 1) (thermal p lam) = leadingOne hl p := by
  simp only [population,target,center,traceRow,integral_const,probReal_univ,one_smul,
    mul_one,leadingOne,incoming]

theorem two_population :
    population hl (incoming p lam) (outgoing p lam) (thermal p lam) = leadingTwo hl p := rfl

def ratioLimits (chart : ∀ d : ℕ, (Fin d → ℝ) → (Fin d → ℝ)) :=
  Tendsto (fun d : ℕ => (d:ℝ)*((∫ X, oneTag p lam (chart d X) ∂law lam d)-leadingOne hl p))
    atTop (𝓝 0) ∧
  Tendsto (fun d : ℕ => (d:ℝ)*((∫ X, twoTags p lam (chart d X) ∂law lam d)-leadingTwo hl p))
    atTop (𝓝 0)

include hΦ hΩ h₁ h₂ bey in
theorem physical_raw : ratioLimits hl p (fun _ => id) := by
  obtain ⟨hu,hv⟩ := both_raw hl bey (pre_smooth hl p hΩ h₁) (post_smooth hl p hΩ h₂)
    (thermal_reg p lam) (thermal_pos p lam)
  have he := pre_matches hl p hΦ hΩ
  have ha := raw_congr hl he (G' := fun _ _ => 1) (fun _ _ _ _ => rfl)
    (window_large hl).le hu
  have hb := raw_congr hl he (post_matches hl p hΦ hΩ) (window_large hl).le hv
  unfold rawGoal avgRate at ha hb
  refine ⟨ha.congr' ?_,hb.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with d hD
    simp only [one_population,one_sum p hD]
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with d hD
    simp only [two_population,two_sum p hD]

#print axioms leadingOne
#print axioms leadingTwo
#print axioms one_population
#print axioms two_population
#print axioms ratioLimits
#print axioms physical_raw
end SixBirdsBH.Replica.Gravitational.WallInverse
