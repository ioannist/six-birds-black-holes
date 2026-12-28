import SixBirdsBH.Replica.Gravitational.CenteredEditFingerprint

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.CenteredEdit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}

open MarkedLimit
variable {P Q G U V : ℝ} {X Y Z : Coupling D}


variable {s : Setup} {I : Type*} {F G : I → RV} {K : I → I → ℂ}

/-- The extra draw in PLUS is not present in the original law. -/
def original (s : Setup) (f : Action) (d : ℕ) (w : Sample) :=
  (f d (s.E d w) (Bp s.h s.ha (s.R d) w)).trace

theorem base_value (s : Setup) (f : Action) (d : ℕ) (w : World) :
    value s f .base d w = original s f d w.1 := rfl

theorem pullback (s : Setup) (d : ℕ) (f : Sample → ℂ) :
    (∫ w, f w.1 ∂μ s d) = ∫ w, f w ∂s.μ d := by
  change (∫ w, f w.1 ∂(s.μ d).prod plusBohrSplitMeasure) = _
  rw [integral_fun_fst]
  simp

theorem base_mean (s : Setup) (f : Action) (d : ℕ) :
    (∫ w, value s f .base d w ∂μ s d) = ∫ w, original s f d w ∂s.μ d :=
  pullback s d (original s f d)

theorem base_cov (s : Setup) (f g : Action) (d : ℕ) :
    cov s (value s f .base) (value s g .base) d =
      exactCenteredCovC (s.μ d) (original s f d) (original s g d) := by
  rw [cov,exactCenteredCovC,base_mean,base_mean]
  exact pullback s d (fun w => center (s.μ d) (original s f d) w *
    star (center (s.μ d) (original s g d) w))

theorem base_bilinear (s : Setup) (f g : Action) (d : ℕ) :
    cov s (value s f .base) (conjugate (value s g .base)) d =
      ∫ w, center (s.μ d) (original s f d) w * center (s.μ d) (original s g d) w ∂s.μ d := by
  have he := bilinear s (fun a : Bool => if a then value s g .base else value s f .base)
    d false true
  change cov s (value s f .base) (conjugate (value s g .base)) d =
    ∫ w, center (μ s d) (value s f .base d) w * center (μ s d) (value s g .base d) w ∂μ s d at he
  rw [he]
  simp only [center,base_mean]
  exact pullback s d (fun w => center (s.μ d) (original s f d) w *
    center (s.μ d) (original s g d) w)

#print axioms original
#print axioms base_value
#print axioms pullback
#print axioms base_mean
#print axioms base_cov
#print axioms base_bilinear
end SixBirdsBH.Replica.Gravitational.CenteredEdit
