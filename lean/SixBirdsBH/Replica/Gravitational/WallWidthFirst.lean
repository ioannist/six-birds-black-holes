import SixBirdsBH.Replica.Gravitational.WallWidthMatrix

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

local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar

include hq h₁ hl hr hy hP

theorem single_measurable {Z : W → Fin d × Fin d → ℝ} (hz : Measurable Z)
    {V : W → Frames (FibreOf s)} (hV : Measurable V) :
    Measurable fun w => placedSingle hl h₀ p P (raw w) (chart w) s (q0 w) (Z w,V w) := by
  unfold placedSingle
  iterate 4
    refine Finset.measurable_sum _ fun _ _ => ?_
  exact ((chart_single_meas hl p s hy h₁ _ _ _ _).mul
    (placed_meas hl h₀ P hr hy hP hz _ _)).mul (intensity_meas s hq hV _ _ _ _)

theorem rateA_meas :
    Measurable fun w => rateA hl h₀ p P (raw w) (chart w) s (q0 w) := by
  let R := (Fin d × Fin d → ℝ) × Frames (FibreOf s)
  let ν := (iid (Fin d × Fin d)).prod (joint (FibreOf s))
  have hk : Measurable fun w : W × R =>
      placedSingle hl h₀ p P (raw w.1) (chart w.1) s (q0 w.1) w.2 :=
    single_measurable hl h₀ p P s (hr.comp measurable_fst) (hy.comp measurable_fst)
      (hq.comp measurable_fst) hP h₁ (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd)
  exact ((hk.div_const (d:ℝ)).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

#print axioms single_measurable
#print axioms rateA_meas
end SixBirdsBH.Replica.Gravitational.WallInverse
