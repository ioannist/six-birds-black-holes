import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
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
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

/-- Retain the derivative along the *moving* evaluation date.
The weight selects the stationary density coefficient. -/
structure Jet (k : ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop where
  value : Tendsto f atTop (𝓝 a)
  smooth : ∀ᶠ x in atTop, DifferentiableAt ℝ f x
  rate : Tendsto (fun r => r^(1+k)*deriv f r) atTop (𝓝 b)

namespace Jet
variable {k a b c d : ℝ} {f g : ℝ → ℝ}

theorem const (a : ℝ) : Jet k (fun _ => a) a 0 :=
  ⟨tendsto_const_nhds,Eventually.of_forall (fun _ => differentiableAt_const _),
   by simp [deriv_const,tendsto_const_nhds]⟩

theorem add (h : Jet k f a b) (j : Jet k g c d) :
    Jet k (fun x => f x+g x) (a+c) (b+d) := by
  refine ⟨h.value.add j.value,?_,(h.rate.add j.rate).congr' ?_⟩
  · filter_upwards [h.smooth,j.smooth] with x hx hy
    exact hx.add hy
  filter_upwards [h.smooth,j.smooth] with x hx hy
  have he : HasDerivAt (fun x => f x+g x) (deriv f x+deriv g x) x :=
    hx.hasDerivAt.add hy.hasDerivAt
  simp only [Pi.add_apply,he.deriv,mul_add]

theorem sub (h : Jet k f a b) (j : Jet k g c d) :
    Jet k (fun x => f x-g x) (a-c) (b-d) := by
  refine ⟨h.value.sub j.value,?_,(h.rate.sub j.rate).congr' ?_⟩
  · filter_upwards [h.smooth,j.smooth] with x hx hy
    exact hx.sub hy
  filter_upwards [h.smooth,j.smooth] with x hx hy
  have he : HasDerivAt (fun x => f x-g x) (deriv f x-deriv g x) x :=
    hx.hasDerivAt.sub hy.hasDerivAt
  simp only [Pi.sub_apply,he.deriv,mul_sub]

theorem mul (h : Jet k f a b) (j : Jet k g c d) :
    Jet k (fun x => f x*g x) (a*c) (b*c+a*d) := by
  refine ⟨h.value.mul j.value,?_,((h.rate.mul j.value).add (h.value.mul j.rate)).congr' ?_⟩
  · filter_upwards [h.smooth,j.smooth] with x hx hy
    exact hx.mul hy
  filter_upwards [h.smooth,j.smooth] with x hx hy
  have he : HasDerivAt (fun x => f x*g x) (deriv f x*g x+f x*deriv g x) x :=
    hx.hasDerivAt.mul hy.hasDerivAt
  simp only [Pi.add_apply,Pi.mul_apply,he.deriv]
  ring

theorem div (h : Jet k f a b) (j : Jet k g c d) (hc : 0 < c) :
    Jet k (fun x => f x/g x) (a/c) ((b*c-a*d)/c^2) := by
  have hn := j.value.eventually (lt_mem_nhds hc)
  refine ⟨h.value.div j.value hc.ne',?_,
    (((h.rate.mul j.value).sub (h.value.mul j.rate)).div (j.value.pow 2)
      (by positivity)).congr' ?_⟩
  · filter_upwards [h.smooth,j.smooth,hn] with x hx hy he
    exact hx.div hy (ne_of_gt he)
  filter_upwards [h.smooth,j.smooth,hn] with x hx hy he
  have hd : HasDerivAt (fun x => f x/g x) ((deriv f x*g x-f x*deriv g x)/g x^2) x :=
    hx.hasDerivAt.div hy.hasDerivAt (ne_of_gt he)
  simp only [Pi.div_apply,Pi.sub_apply,Pi.mul_apply,hd.deriv]
  ring
end Jet

#print axioms Jet.const
#print axioms Jet.add
#print axioms Jet.sub
#print axioms Jet.mul
#print axioms Jet.div
end SixBirdsBH.Singularity.Retirement
