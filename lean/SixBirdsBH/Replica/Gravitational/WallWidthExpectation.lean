import SixBirdsBH.Replica.Gravitational.WallWidthOutput

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium BohrSpectralQuantiles
variable {lam b₀ B R x y z S K A L m a c t J : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
variable {d : ℕ} {X Y : Fin d → ℝ}

open Joint Matrix SoftClock SixBirdsBH.Replica.Scrambling
open scoped Matrix Matrix.Norms.L2Operator
local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
variable {C : Type*} [Fintype C] [DecidableEq C] {j : ℕ} {M : ℝ}
variable (p : Tags) (P : ℕ → ℝ → ℝ → ℝ) (X Y : Fin d → ℝ)
variable (s : Fin d → C) (Q : Matrix (Fin d) (Fin d) ℂ)

variable {W : Type*} [MeasurableSpace W]
variable {U V : W → ℝ} {raw chart : W → Fin d → ℝ}
variable {q0 : W → Matrix (Fin d) (Fin d) ℂ}
variable (hr : Measurable raw) (hy : Measurable chart) (hq : Measurable q0)
variable (hP : ∀ n, Measurable (Function.uncurry (P n)))
variable (h₁ : Measurable p.χ₁) (h₂ : Measurable p.χ₂)

variable [MeasurableSpace C] [MeasurableSingletonClass C]
variable {slot : W → Fin d → C} (hs : Measurable slot)

variable (μ : Measure W) [IsProbabilityMeasure μ]
variable (g : (Fin d → ℝ) → Fin d → ℝ)

variable (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω) (hS : 0 ≤ S) (hp : BareBound lam p A R m)
variable (h : PairBudget hl b₀ P S d)
variable (hraw : MeasurePreserving raw μ (law lam d))
variable (hQ : ∀ᵐ w ∂μ, chartCore (slot w) (q0 w) j M)
variable (hg : Measurable g)
variable (hY : ∀ᵐ X ∂law lam d, ∀ i, |g X i| ≤ chamber lam)
variable (hw : ∀ᵐ X ∂law lam d, X ∉ bad hl d → WidthOn lam p (g X) L)
variable (hj : 0 < j) (hjd : j ≤ d) (hK : size C ≤ d) (hL : 0 ≤ L)

include hq hP h₁ h₂ hs hΦ hΩ hS hp h hraw hQ hg hY hw hj hjd hK hL

theorem expect_rates (hd : 2 ≤ d)
    (hi : Integrable (fun X => affineFirst p lam (sourceImage lam b₀) X (g X)) (law lam d))
    (ht : Integrable (fun X => affineSecond p lam (sourceImage lam b₀) X (g X)) (law lam d)) :
    |avgFirst hl h₀ p P μ g raw slot q0 -
      ∫ X, affineFirst p lam (sourceImage lam b₀) X (g X) ∂law lam d| ≤
        billing A R m * (100*grain d S^2) ∧
    |avgSecond hl h₀ p P μ g raw slot q0 - avgTrace p μ g lam raw slot q0 / (d:ℝ) -
      ∫ X, affineSecond p lam (sourceImage lam b₀) X (g X) ∂law lam d| ≤
        twiceBill d M (billing A R m) p.Ω (diameter L j d) (size C) (grain d S) +
          rareConstant lam p M (billing A R m) * meanFee hl d := by
  let f (w : W) := rateA hl h₀ p P (raw w) (g (raw w)) (slot w) (q0 w)
  let t (w : W) := rateQ hl h₀ p P (raw w) (g (raw w)) (slot w) (q0 w)
  let z (w : W) := rateC p (g (raw w)) (slot w) (q0 w) lam
  have he := (hraw.quasiMeasurePreserving.ae (hY.and hw)).and hQ
  have hlaw := he.mono (fun w h₁ => compare_draw hl h₀ p P (raw w) (g (raw w))
    (slot w) (q0 w) hΦ hΩ hS hp h₁.1.1 h hj hjd hK hL h₁.1.2 h₁.2)
  obtain ⟨hf,hu,hz⟩ := measurable_rates hl h₀ p P hraw.measurable
    (hg.comp hraw.measurable) hq hP h₁ h₂ hs
  have hn : Integrable z μ :=
    (integrable_const (size C * (billing A R m * (1+M)))).mono' hz.aestronglyMeasurable
      (hlaw.mono fun w h => (Real.norm_eq_abs _).le.trans h.2.2)
  constructor
  · have hh := return_average hl hraw hd hi (F := f) hf.aestronglyMeasurable
      (A := billing A R m * (100*grain d S^2)) (B := 0)
      (hlaw.mono fun w h => by rw [zero_mul,add_zero];exact h.1)
    simpa only [zero_mul,add_zero] using hh.2
  · have hh := return_average hl hraw hd ht (F := fun w => t w - z w/(d:ℝ))
      (hu.sub (hz.div_const _)).aestronglyMeasurable
      (A := twiceBill d M (billing A R m) p.Ω (diameter L j d) (size C) (grain d S))
      (B := rareConstant lam p M (billing A R m)) (hlaw.mono fun w h => h.2.1)
    rw [avg_subtract μ hh.1 hn] at hh
    exact hh.2

#print axioms expect_rates
end SixBirdsBH.Replica.Gravitational.WallInverse
