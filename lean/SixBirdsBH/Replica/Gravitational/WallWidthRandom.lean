import SixBirdsBH.Replica.Gravitational.WallWidthThird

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

include hs in
theorem chart_select {F : W → (Fin d → C) → ℝ} (h : ∀ s, Measurable fun w => F w s) :
    Measurable (fun w => F w (slot w)) := by
  have he : Measurable fun q : W × (Fin d → C) => F q.1 q.2 :=
    measurable_from_prod_countable_left h
  exact he.comp (measurable_id.prodMk hs)

include hr hy hq hs hP h₁ h₂ in
theorem measurable_rates :
    Measurable (fun w => rateA hl h₀ p P (raw w) (chart w) (slot w) (q0 w)) ∧
    Measurable (fun w => rateQ hl h₀ p P (raw w) (chart w) (slot w) (q0 w)) ∧
    Measurable (fun w => rateC p (chart w) (slot w) (q0 w) lam) :=
  ⟨chart_select (F := fun w s => rateA hl h₀ p P (raw w) (chart w) s (q0 w)) hs
      (fun s => rateA_meas hl h₀ p P s hr hy hq hP h₁),
    chart_select (F := fun w s => rateQ hl h₀ p P (raw w) (chart w) s (q0 w)) hs
      (fun s => rateQ_meas hl h₀ p P s hr hy hq hP h₁ h₂),
    chart_select (F := fun w s => rateC p (chart w) s (q0 w) lam) hs
      (fun s => rateC_meas hl p s hy hq h₁ h₂)⟩

#print axioms chart_select
#print axioms measurable_rates
end SixBirdsBH.Replica.Gravitational.WallInverse
