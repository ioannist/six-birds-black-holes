import SixBirdsBH.Replica.Gravitational.WallWidthSecond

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

include hl hy h₁ h₂

theorem triple_meas (b : C) (j : FibreOf s b) (a c : C)
    (i : FibreOf s a) (k : FibreOf s c) :
    Measurable fun w => chartTriple (chart w) p (rankEquiv s) lam b j a c i k := by
  have hi := (measurable_pi_apply i.1).comp hy
  have hj := (measurable_pi_apply j.1).comp hy
  have hk := (measurable_pi_apply k.1).comp hy
  exact (chart_bare_meas hl p s hy h₁ h₂ b j a c i k).mul
    ((bath_meas p lam hi hj).mul (bath_meas p lam hj hk))

include hq in
theorem rateC_meas :
    Measurable fun w => rateC p (chart w) s (q0 w) lam := by
  unfold rateC weightedTrace Joint.gamma
  refine Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun a _ =>
    Finset.measurable_sum _ fun c _ => ?_
  split
  · refine (Measurable.mul ?_ (cumulant_meas s hq b a c)).div_const _
    unfold weightMean
    refine Measurable.div_const ?_ _
    exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun k _ => triple_meas hl p s hy h₁ h₂ b j a c i k
  · exact measurable_const

#print axioms triple_meas
#print axioms rateC_meas
end SixBirdsBH.Replica.Gravitational.WallInverse
