import SixBirdsBH.Replica.Gravitational.WallWidthField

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

theorem energy_meas (lam : ℝ) (hu : Measurable U) :
    Measurable fun w => energy p lam (U w) := by
  unfold energy bohrSpectralEnergy;fun_prop

theorem heat_meas (lam : ℝ) (hu : Measurable U) :
    Measurable fun w => thermal p lam (U w) :=
  ((energy_meas p lam hu).const_mul _).exp

include hl in
theorem bare_meas {χ : ℝ → ℝ} (hc : Measurable χ) (hu : Measurable U) (hv : Measurable V) :
    Measurable fun w => bareEntry p lam χ (U w) (V w) :=
  (measurable_const.mul (mehler_meas hl hu hv)).mul
    (hc.comp ((energy_meas p lam hu).sub (energy_meas p lam hv)))

theorem bath_meas (lam : ℝ) (hu : Measurable U) (hv : Measurable V) :
    Measurable fun w => response p.Ω (fun _ => 1) (energy p lam (U w) - energy p lam (V w)) := by
  have hh := (energy_meas p lam hu).sub (energy_meas p lam hv)
  unfold response emissionBath
  fun_prop

include hy

theorem average_heat_meas (lam : ℝ) :
    Measurable fun w => sample (chart w) (thermal p lam) :=
  (Finset.measurable_sum _ fun i _ =>
    heat_meas p lam ((measurable_pi_apply i).comp hy)).const_mul _

include h₁ hl

theorem chart_single_meas (a b : C) (i : FibreOf s a) (j : FibreOf s b) :
    Measurable fun w => chartSingle (chart w) p (rankEquiv s) lam a b i j := by
  have hu := (measurable_pi_apply i.1).comp hy
  have hv := (measurable_pi_apply j.1).comp hy
  simp only [chartSingle,incoming_factor,firstBare]
  exact (((heat_meas p lam hu).mul (bare_meas hl p h₁ hu hv)).mul
    (bath_meas p lam hu hv)).mul (average_heat_meas p hy lam).inv

include h₂ in
theorem chart_bare_meas (b : C) (j : FibreOf s b) (a c : C)
    (i : FibreOf s a) (k : FibreOf s c) :
    Measurable fun w => chartBare (chart w) p (rankEquiv s) lam b j a c i k := by
  have hu := (measurable_pi_apply i.1).comp hy
  have hv := (measurable_pi_apply j.1).comp hy
  have ht := (measurable_pi_apply k.1).comp hy
  exact (((heat_meas p lam hu).mul (bare_meas hl p h₁ hu hv)).mul
    (bare_meas hl p h₂ hv ht)).mul (average_heat_meas p hy lam).inv

#print axioms energy_meas
#print axioms heat_meas
#print axioms bare_meas
#print axioms bath_meas
#print axioms average_heat_meas
#print axioms chart_single_meas
#print axioms chart_bare_meas
end SixBirdsBH.Replica.Gravitational.WallInverse
