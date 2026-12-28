import SixBirdsBH.Replica.Gravitational.WallWidthMehler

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

include hr hy hl

theorem wind_raw_meas (b₀ : ℝ) (i j : Fin d) :
    Measurable fun w => wind lam (sourceImage lam b₀) (raw w) (chart w i) (chart w j) := by
  apply Measurable.const_mul
  refine countable_measurable_sum (fun n w =>
    windTerm lam (sourceImage lam b₀) (chart w i) (chart w j) n (raw w)) (fun n => ?_)
  exact (image_measurable hl b₀ n ((measurable_pi_apply i).comp hy)
    ((measurable_pi_apply j).comp hy)).mul ((clip_cont n lam d).measurable.comp hr)

include hP in
theorem placed_meas {Z : W → Fin d × Fin d → ℝ} (hz : Measurable Z) (i j : Fin d) :
    Measurable fun w => placedSquare hl h₀ P (raw w) (chart w) i j (Z w) := by
  have ha : Measurable fun w => nativeLocations (chart w) := measurable_pi_lambda _ fun k =>
    ((measurable_pi_apply k.1).comp hy).prodMk ((measurable_pi_apply k.2).comp hy)
  have he := wind_raw_meas hl hr hy b₀ i j
  have hf : Measurable fun w => P (pairHead d) (chart w i) (chart w j) :=
    (hP _).comp (((measurable_pi_apply i).comp hy).prodMk ((measurable_pi_apply j).comp hy))
  have hv := sample_variance_meas hl h₀ ha (i,j)
  have hn := (sample_meas hl h₀ ha (i,j)).comp (measurable_id.prodMk hz)
  dsimp only [Function.comp_def,id_eq] at hn
  unfold placedSquare squareField
  exact (((hf.div_const _).exp.mul
    ((measurable_const.add (hv.div_const _)).sqrt.inv)).mul
    ((measurable_const.add he).add (hn.div_const _))).pow_const _

#print axioms wind_raw_meas
#print axioms placed_meas
end SixBirdsBH.Replica.Gravitational.WallInverse
