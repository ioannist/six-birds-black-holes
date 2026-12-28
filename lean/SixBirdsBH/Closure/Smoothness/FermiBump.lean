import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

/-- Only the inner strip is used. Here the shoulder cutoff equals one. -/
structure Profile where
  φ : ℝ → ℝ
  regular : Continuous φ
  range : ∀ t, φ t ∈ Icc (0:ℝ) 1
  top : φ 0 = 1

namespace Profile
variable (p : Profile) {δ : ℝ}
def bend (δ z : ℝ) := p.φ (z/δ)
def slope (δ y : ℝ) := ∫ z in (0:ℝ)..y, p.bend δ z
def f (δ x : ℝ) := ∫ z in (0:ℝ)..x, p.slope δ z

theorem near : ∃ η ∈ Ioo (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) η, 1/2 ≤ p.φ z := by
  have ht := p.regular.continuousAt (x:=0)
  obtain ⟨ε,he,h⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (lt_mem_nhds (show (1:ℝ)/2 < p.φ 0 by rw [p.top]; norm_num)))
  refine ⟨min (ε/2) (1/2),⟨by positivity,by linarith [min_le_right (ε/2) (1/2)]⟩,?_⟩
  intro z hz
  apply le_of_lt (h ?_)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hz.1]
  linarith [hz.2,min_le_left (ε/2) (1/2)]

theorem primitive {g : ℝ → ℝ} (h : Continuous g) (x : ℝ) :
    HasDerivAt (fun y => ∫ z in (0:ℝ)..y, g z) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem curve (δ x : ℝ) : HasDerivAt (p.slope δ) (p.bend δ x) x :=
  primitive (p.regular.comp (continuous_id.div_const δ)) x

theorem sc (δ : ℝ) : Continuous (p.slope δ) :=
  continuous_iff_continuousAt.mpr fun x => (p.curve δ x).continuousAt

theorem first (δ x : ℝ) : HasDerivAt (p.f δ) (p.slope δ x) x :=
  primitive (p.sc δ) x

theorem axis (δ : ℝ) :
    p.f δ 0 = 0 ∧ HasDerivAt (p.f δ) 0 0 ∧ HasDerivAt (p.slope δ) 1 0 := by
  refine ⟨by simp [f],?_,?_⟩
  · simpa only [slope,intervalIntegral.integral_same] using p.first δ 0
  · simpa only [bend,zero_div,p.top] using p.curve δ 0
end Profile

#print axioms Profile.near
#print axioms Profile.primitive
#print axioms Profile.curve
#print axioms Profile.sc
#print axioms Profile.first
#print axioms Profile.axis
end SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
