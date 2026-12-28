import SixBirdsBH.Closure.Approximate.ReceiverCellPulse
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
namespace SixBirdsBH.Closure.Approximate.ReceiverClock
open Filter Set Real
open scoped Topology ContDiff
set_option maxHeartbeats 1300000
variable {M T t x y s V w u v d : ℝ}

open scoped Matrix Matrix.Norms.L2Operator
open MeasureTheory
variable {I : Type} [Fintype I] [DecidableEq I]

def evol (X : Matrix I I ℂ) (t d u : ℝ) :=
  NormedSpace.exp ((∫ z in t..u, drive t d z) • X)

/-- Use X = -i times the selected occupied-cell generator. The
proper rate is converted by the actual lapse, pointwise. -/
theorem driven (X : Matrix I I ℂ) (N : ℝ → ℝ)
    (t : ℝ) (hd : 0 < d) (hn : ∀ u ∈ Icc t (t+d), 0 < N u) :
    evol X t d t = 1 ∧ evol X t d (t+d) = NormedSpace.exp X ∧
    ∀ u ∈ Icc t (t+d), HasDerivAt (evol X t d)
      ((rate N t d u * N u) • (X * evol X t d u)) u := by
  refine ⟨by simp [evol],by rw [evol,normalized t hd,one_smul],?_⟩
  intro u hu
  rw [rate,div_mul_cancel₀ _ (hn u hu).ne']
  have hc := (smooth t d).continuous
  have hh := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable t u)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact (hasDerivAt_exp_smul_const' X (∫ z in t..u, drive t d z)).scomp u hh

theorem on_owner (X : Matrix I I ℂ) (hm : 0 < M) (ht : 0 ≤ t) (hd : 0 < d)
    (hu : t+d ≤ M/40) :
    evol X t d t = 1 ∧ evol X t d (t+d) = NormedSpace.exp X ∧
    ∀ u ∈ Icc t (t+d), HasDerivAt (evol X t d)
      ((rate (A M) t d u * A M u) • (X * evol X t d u)) u :=
  driven X (A M) t hd fun _ hy => zero_lt_one.trans_le
    (actual hm (ht.trans hy.1) (hy.2.trans hu)).1

#print axioms driven
#print axioms on_owner
end SixBirdsBH.Closure.Approximate.ReceiverClock
