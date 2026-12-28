import SixBirdsBH.Singularity.RetirementJetPowers

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1300000

/-- This extra requirement will give actual continuous entries of the
    compact profile rather than limits at infinity alone. -/
structure CJet (k : ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop extends Jet k f a b where
  cont : ∀ᶠ x in atTop, ContinuousAt (deriv f) x

variable {k a b c d : ℝ} {f g : ℝ → ℝ}

theorem on_tail {P : ℝ → Prop} (h : ∀ᶠ x in atTop, P x) :
    ∀ᶠ x in atTop, ∀ᶠ y in 𝓝 x, P y := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop R] with x hx
  exact (eventually_gt_nhds hx).mono fun y hy => hR _ hy.le

theorem swap_tail (h : f =ᶠ[atTop] g) :
    deriv f =ᶠ[atTop] deriv g :=
  (on_tail h).mono fun _ e => Filter.EventuallyEq.deriv_eq e

theorem keep_cont (h : f =ᶠ[atTop] g) (hf : ∀ᶠ x in atTop, ContinuousAt f x) :
    ∀ᶠ x in atTop, ContinuousAt g x := by
  filter_upwards [on_tail h,hf] with x e hx
  exact hx.congr e

theorem Jet.swap (h : Jet k f a b) (he : f =ᶠ[atTop] g) : Jet k g a b := by
  refine ⟨h.value.congr' he,?_,h.rate.congr' ?_⟩
  · filter_upwards [on_tail he,h.smooth] with x e hx
    exact hx.congr_of_eventuallyEq (EventuallyEq.symm e)
  filter_upwards [swap_tail he] with x e
  rw [e]

namespace CJet
theorem swap (h : CJet k f a b) (he : f =ᶠ[atTop] g) : CJet k g a b :=
  ⟨h.toJet.swap he,keep_cont (swap_tail he) h.cont⟩

theorem const (a : ℝ) : CJet k (fun _ => a) a 0 :=
  ⟨Jet.const a,by simp [deriv_const,continuousAt_const]⟩

theorem add (h : CJet k f a b) (j : CJet k g c d) :
    CJet k (fun x => f x+g x) (a+c) (b+d) := by
  refine ⟨h.toJet.add j.toJet,keep_cont (f:=fun t => deriv f t+deriv g t) ?_ ?_⟩
  · filter_upwards [h.smooth,j.smooth] with x hx hy
    exact (hx.hasDerivAt.add hy.hasDerivAt).deriv.symm
  filter_upwards [h.cont,j.cont] with x hx hy
  exact hx.add hy

theorem sub (h : CJet k f a b) (j : CJet k g c d) :
    CJet k (fun x => f x-g x) (a-c) (b-d) := by
  refine ⟨h.toJet.sub j.toJet,keep_cont (f:=fun t => deriv f t-deriv g t) ?_ ?_⟩
  · filter_upwards [h.smooth,j.smooth] with x hx hy
    exact (hx.hasDerivAt.sub hy.hasDerivAt).deriv.symm
  filter_upwards [h.cont,j.cont] with x hx hy
  exact hx.sub hy

theorem mul (h : CJet k f a b) (j : CJet k g c d) :
    CJet k (fun x => f x*g x) (a*c) (b*c+a*d) := by
  refine ⟨h.toJet.mul j.toJet,keep_cont (f:=fun t => deriv f t*g t+f t*deriv g t) ?_ ?_⟩
  · filter_upwards [h.smooth,j.smooth] with x hx hy
    exact (hx.hasDerivAt.mul hy.hasDerivAt).deriv.symm
  filter_upwards [h.smooth,j.smooth,h.cont,j.cont] with x hx hy i l
  exact (i.mul hy.continuousAt).add (hx.continuousAt.mul l)

theorem div (h : CJet k f a b) (j : CJet k g c d) (hc : 0 < c) :
    CJet k (fun x => f x/g x) (a/c) ((b*c-a*d)/c^2) := by
  have hn := j.value.eventually (lt_mem_nhds hc)
  refine ⟨h.toJet.div j.toJet hc,keep_cont
    (f:=fun t => (deriv f t*g t-f t*deriv g t)/g t^2) ?_ ?_⟩
  · filter_upwards [h.smooth,j.smooth,hn] with x hx hy e
    exact (hx.hasDerivAt.div hy.hasDerivAt (ne_of_gt e)).deriv.symm
  filter_upwards [h.smooth,j.smooth,h.cont,j.cont,hn] with x hx hy i l e
  exact ((i.mul hy.continuousAt).sub (hx.continuousAt.mul l)).div
    (hy.continuousAt.pow 2) (pow_ne_zero _ (ne_of_gt e))

theorem square (h : CJet k f a b) :
    CJet k (fun x => f x ^ 2) (a^2) (b*a+a*b) := by
  simpa only [sq] using h.mul h

end CJet

#print axioms on_tail
#print axioms swap_tail
#print axioms keep_cont
#print axioms Jet.swap
#print axioms CJet.swap
#print axioms CJet.const
#print axioms CJet.add
#print axioms CJet.sub
#print axioms CJet.mul
#print axioms CJet.div
#print axioms CJet.square
end SixBirdsBH.Singularity.Retirement
