import SixBirdsBH.Singularity.RetirementJetEuler

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1300000

variable {k a b c d : ℝ} {f g : ℝ → ℝ}

theorem CJet.rule (h : CJet k f a b) {u v : ℝ} (hu : a = u) (hv : b = v) :
    CJet k f u v := hu ▸ hv ▸ h

namespace Second
theorem add (h : Second k f a b) (j : Second k g c d) :
    Second k (fun x => f x+g x) (a+c) (b+d) := by
  refine ⟨h.first.add j.first,((h.next.add j.next).rule (by ring) (by ring)).swap ?_⟩
  filter_upwards [h.first.smooth,j.first.smooth] with x hx hy
  unfold euler
  change _ = x * deriv (f + g) x
  rw [(hx.hasDerivAt.add hy.hasDerivAt).deriv,mul_add]

theorem sub (h : Second k f a b) (j : Second k g c d) :
    Second k (fun x => f x-g x) (a-c) (b-d) := by
  refine ⟨h.first.sub j.first,((h.next.sub j.next).rule (by ring) (by ring)).swap ?_⟩
  filter_upwards [h.first.smooth,j.first.smooth] with x hx hy
  unfold euler
  change _ = x * deriv (f - g) x
  rw [(hx.hasDerivAt.sub hy.hasDerivAt).deriv,mul_sub]

theorem mul (h : Second k f a b) (j : Second k g c d) :
    Second k (fun x => f x*g x) (a*c) (b*c+a*d) := by
  have hh := (h.next.mul j.one).add (h.one.mul j.next)
  refine ⟨h.first.mul j.first,(hh.rule (by ring) (by ring)).swap ?_⟩
  filter_upwards [h.first.smooth,j.first.smooth] with x hx hy
  unfold euler
  change _ = x * deriv (f * g) x
  rw [(hx.hasDerivAt.mul hy.hasDerivAt).deriv]
  ring

theorem square (h : Second k f a b) :
    Second k (fun x => f x ^ 2) (a^2) (b*a+a*b) := by
  simpa only [sq] using h.mul h

theorem div (h : Second k f a b) (j : Second k g c d) (hc : 0 < c) :
    Second k (fun x => f x/g x) (a/c) ((b*c-a*d)/c^2) := by
  have hn := j.first.value.eventually (lt_mem_nhds hc)
  have hh := ((h.next.mul j.one).sub (h.one.mul j.next)).div j.one.square (by positivity)
  refine ⟨h.first.div j.first hc,(hh.rule (by ring) (by field_simp; ring)).swap ?_⟩
  filter_upwards [h.first.smooth,j.first.smooth,hn] with x hx hy e
  unfold euler
  change _ = x * deriv (f / g) x
  rw [(hx.hasDerivAt.div hy.hasDerivAt (ne_of_gt e)).deriv]
  ring

theorem rpow (h : Second k f a b) (ha : 0 < a) (s : ℝ) :
    Second k (fun x => f x ^ s) (a^s) (b*s*a^(s-1)) := by
  have hh := (h.next.mul (CJet.const s)).mul (h.one.rpow ha (s-1))
  refine ⟨h.first.rpow ha s,(hh.rule (by ring) (by ring)).swap ?_⟩
  filter_upwards [h.first.smooth,h.first.value.eventually (lt_mem_nhds ha)] with x hx e
  unfold euler
  rw [(hx.hasDerivAt.rpow_const (p:=s) (Or.inl (ne_of_gt e))).deriv]
  ring

theorem exp (h : Second k f a b) :
    Second k (fun x => Real.exp (f x)) (Real.exp a) (Real.exp a*b) := by
  have hh := h.one.exp.mul h.next
  refine ⟨h.first.exp,(hh.rule (by ring) (by ring)).swap ?_⟩
  filter_upwards [h.first.smooth] with x hx
  unfold euler
  rw [hx.hasDerivAt.exp.deriv]
  ring
end Second

#print axioms CJet.rule
#print axioms Second.add
#print axioms Second.sub
#print axioms Second.mul
#print axioms Second.square
#print axioms Second.div
#print axioms Second.rpow
#print axioms Second.exp
end SixBirdsBH.Singularity.Retirement
