import SixBirdsBH.Replica.Gravitational.MarkedAverages

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

structure Jump (Y : Type*) [TopologicalSpace Y] [MeasurableSpace Y] where
  μ : Measure Y
  finite : IsFiniteMeasure μ
  kernel : C(Y × Y, ℝ)
  positive : ∀ x y, 0 ≤ kernel (x,y)
  en : C(Y, ℝ)

attribute [instance] Jump.finite

/-- Write a measured mark and its actual time with k emissions still due
after it. Neither of the microscopic indices is available to this memory. -/
abbrev Writer (H : Type*) [MetricSpace H] := ℕ → C(ℝ × ℝ × H, H)
abbrev Score (H Y : Type*) [MetricSpace H] [TopologicalSpace Y] := C((ℝ × H) × Y, ℝ)

namespace Jump
variable (A : Jump Y)

def hazard : C(Y, ℝ) := by
  refine ⟨fun x => ∫ y, A.kernel (x,y) ∂A.μ,?_⟩
  have hc := continuous_parametric_integral_of_continuous (μ := A.μ)
    (f := fun x y => A.kernel (x,y)) A.kernel.continuous isCompact_univ
  simpa only [Measure.restrict_univ] using hc

theorem haz_nn (x : Y) : 0 ≤ A.hazard x := integral_nonneg (A.positive x)

variable (T : ℝ) (W : Writer H)

/-- The only new datum is the frequency in the original outgoing register. -/
def next (k : ℕ) (V : Score H Y) : C((ℝ × H) × Y × Y, ℝ) :=
  ⟨fun p => V ((p.1.1,W k (T-p.1.1, A.en p.2.1 - A.en p.2.2,p.1.2)),p.2.2),by fun_prop⟩

def transfer (k : ℕ) (V : Score H Y) : Score H Y := by
  refine ⟨fun p => ∫ y, A.kernel (p.2,y) * A.next T W k V (p.1,p.2,y) ∂A.μ,?_⟩
  have hc := continuous_parametric_integral_of_continuous (μ := A.μ)
    (f := fun (p : (ℝ × H) × Y) y => A.kernel (p.2,y) * A.next T W k V (p.1,p.2,y))
    (by unfold Function.uncurry; fun_prop) isCompact_univ
  simpa only [Measure.restrict_univ] using hc

def evolve (J : Score H Y) : Score H Y := by
  refine ⟨fun p => ∫ s in 0..p.1.1,
    Real.exp (-(p.1.1-s)*A.hazard p.2) * J ((s,p.1.2),p.2),?_⟩
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : (ℝ × H) × Y) s => Real.exp (-(p.1.1-s)*A.hazard p.2) *
      J ((s,p.1.2),p.2)) (by unfold Function.uncurry; fun_prop) (by fun_prop)

/-- First-event expansion with exactly k emissions in the remaining time. -/
def head (f : C(H, ℝ)) : ℕ → Score H Y
  | 0 => ⟨fun p => Real.exp (-p.1.1 * A.hazard p.2) * f p.1.2,by fun_prop⟩
  | k+1 => A.evolve (A.transfer T W k (head f k))

theorem start (f : C(H, ℝ)) (k : ℕ) (p : H) (x : Y) :
    A.head T W f k ((0,p),x) = if k = 0 then f p else 0 := by
  cases k <;> simp [head,evolve]

end Jump

#print axioms Jump.haz_nn
#print axioms Jump.start
end SixBirdsBH.Replica.Gravitational.MarkedLimit
