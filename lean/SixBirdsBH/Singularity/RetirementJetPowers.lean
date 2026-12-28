import SixBirdsBH.Singularity.RetirementJet

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Jet
variable {k a b c d : ℝ} {f g : ℝ → ℝ}

theorem exp (h : Jet k f a b) :
    Jet k (fun x => Real.exp (f x)) (Real.exp a) (Real.exp a*b) := by
  refine ⟨h.value.rexp,?_,(h.value.rexp.mul h.rate).congr' ?_⟩
  · filter_upwards [h.smooth] with x hx
    exact hx.exp
  filter_upwards [h.smooth] with x hx
  simp only [Pi.mul_apply,hx.hasDerivAt.exp.deriv]
  ring

theorem rpow (h : Jet k f a b) (ha : 0 < a) (s : ℝ) :
    Jet k (fun x => f x ^ s) (a^s) (b*s*a^(s-1)) := by
  have hn := h.value.eventually (lt_mem_nhds ha)
  have he := h.value.rpow_const (p:=s-1) (Or.inl ha.ne')
  refine ⟨h.value.rpow_const (Or.inl ha.ne'),?_,((h.rate.mul_const s).mul he).congr' ?_⟩
  · filter_upwards [h.smooth,hn] with x hx hp
    exact (hx.hasDerivAt.rpow_const (Or.inl (ne_of_gt hp))).differentiableAt
  filter_upwards [h.smooth,hn] with x hx hp
  simp only [Pi.mul_apply,(hx.hasDerivAt.rpow_const (p:=s) (Or.inl (ne_of_gt hp))).deriv]
  ring

theorem square (h : Jet k f a b) :
    Jet k (fun x => f x ^ 2) (a^2) (b*a+a*b) := by
  simpa only [sq] using h.mul h

theorem rule (h : Jet k f a b) {u v : ℝ} (hu : a = u) (hv : b = v) : Jet k f u v :=
  hu ▸ hv ▸ h

theorem weight {s r : ℝ} (hr : 0 < r) :
    r^(1+k)*deriv (fun x : ℝ => x^(-s)) r = -s*r^(k-s) := by
  rw [(Real.hasDerivAt_rpow_const (p:=-s) (Or.inl hr.ne')).deriv,
    mul_left_comm,← Real.rpow_add hr,show 1+k+(-s-1)=k-s by ring]

theorem slow (hk : 0 < k) : Jet k (fun r : ℝ => r^(-k)) 0 (-k) := by
  refine ⟨tendsto_rpow_neg_atTop hk,?_,tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).differentiableAt
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [weight hx,sub_self,Real.rpow_zero,mul_one]

theorem fast {s : ℝ} (hk : 0 < k) (hs : k < s) : Jet k (fun r : ℝ => r^(-s)) 0 0 := by
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).const_mul (-s)
  rw [mul_zero] at ht
  refine ⟨tendsto_rpow_neg_atTop (hk.trans hs),?_,ht.congr' ?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).differentiableAt
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [weight hx,neg_sub]
end Jet

#print axioms Jet.exp
#print axioms Jet.rpow
#print axioms Jet.square
#print axioms Jet.rule
#print axioms Jet.weight
#print axioms Jet.slow
#print axioms Jet.fast
end SixBirdsBH.Singularity.Retirement
