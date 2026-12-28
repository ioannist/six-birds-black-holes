import SixBirdsBH.Replica.Gravitational.WallWidthRandom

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

def avgFirst (raw : W → Fin d → ℝ) (slot : W → Fin d → C)
    (q0 : W → Matrix (Fin d) (Fin d) ℂ) :=
  ∫ w, rateA hl h₀ p P (raw w) (g (raw w)) (slot w) (q0 w) ∂μ

def avgSecond (raw : W → Fin d → ℝ) (slot : W → Fin d → C)
    (q0 : W → Matrix (Fin d) (Fin d) ℂ) :=
  ∫ w, rateQ hl h₀ p P (raw w) (g (raw w)) (slot w) (q0 w) ∂μ

def avgTrace (lam : ℝ) (raw : W → Fin d → ℝ) (slot : W → Fin d → C)
    (q0 : W → Matrix (Fin d) (Fin d) ℂ) :=
  ∫ w, rateC p (g (raw w)) (slot w) (q0 w) lam ∂μ

theorem avg_subtract {F U : W → ℝ} {a : ℝ}
    (hi : Integrable (fun w => F w - U w / a) μ) (ht : Integrable U μ) :
    (∫ w, F w - U w / a ∂μ) = (∫ w, F w ∂μ) - (∫ w, U w ∂μ) / a := by
  have he := ht.div_const a
  have hf : Integrable F μ := by
    refine (hi.add he).congr (ae_of_all _ fun w => ?_)
    exact sub_add_cancel _ _
  rw [integral_sub hf he,integral_div]

#print axioms avgFirst
#print axioms avgSecond
#print axioms avgTrace
#print axioms avg_subtract
end SixBirdsBH.Replica.Gravitational.WallInverse
