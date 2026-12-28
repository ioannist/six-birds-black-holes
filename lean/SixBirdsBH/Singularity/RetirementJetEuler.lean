import SixBirdsBH.Singularity.RetirementJetContinuous

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1300000

variable {k a b c d : ℝ} {f g : ℝ → ℝ}

namespace CJet
theorem exp (h : CJet k f a b) :
    CJet k (fun x => Real.exp (f x)) (Real.exp a) (Real.exp a*b) := by
  refine ⟨h.toJet.exp,keep_cont (f:=fun t => Real.exp (f t) * deriv f t) ?_ ?_⟩
  · filter_upwards [h.smooth] with x hx
    exact hx.hasDerivAt.exp.deriv.symm
  filter_upwards [h.smooth,h.cont] with x hx i
  exact hx.continuousAt.rexp.mul i

theorem rpow (h : CJet k f a b) (ha : 0 < a) (s : ℝ) :
    CJet k (fun x => f x ^ s) (a^s) (b*s*a^(s-1)) := by
  have hn := h.value.eventually (lt_mem_nhds ha)
  refine ⟨h.toJet.rpow ha s,keep_cont
    (f:=fun t => deriv f t*s*f t^(s-1)) ?_ ?_⟩
  · filter_upwards [h.smooth,hn] with x hx e
    rw [(hx.hasDerivAt.rpow_const (p:=s) (Or.inl (ne_of_gt e))).deriv]
  filter_upwards [h.smooth,h.cont,hn] with x hx i e
  exact (i.mul continuousAt_const).mul (hx.continuousAt.rpow_const (Or.inl (ne_of_gt e)))

theorem power {s : ℝ} (j : Jet k (fun r : ℝ => r^s) a b) :
    CJet k (fun r : ℝ => r^s) a b := by
  refine ⟨j,keep_cont (f:=fun t : ℝ => s*t^(s-1)) ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (Real.hasDerivAt_rpow_const (p:=s) (Or.inl hx.ne')).deriv.symm
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hx.ne'))
end CJet

def euler (f : ℝ → ℝ) (r : ℝ) := r * deriv f r

/-- Differentiate the normalized derivative as a single quantity.
    No unquantified remainder is differentiated. -/
structure Second (k : ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop where
  first : Jet k f a b
  next : CJet k (euler f) 0 (-k*b)

theorem Jet.recover (h : Jet k f a b) {u v : ℝ} (he : Jet k (euler f) u v) :
    CJet k f a b := by
  refine ⟨h,keep_cont (f:=fun t => euler f t/t) ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact mul_div_cancel_left₀ _ ht.ne'
  filter_upwards [he.smooth,eventually_gt_atTop (0:ℝ)] with t h₁ ht
  exact h₁.continuousAt.div continuousAt_id ht.ne'

namespace Second
theorem one (h : Second k f a b) : CJet k f a b :=
  h.first.recover h.next.toJet

theorem const (a : ℝ) : Second k (fun _ => a) a 0 := by
  refine ⟨Jet.const a,?_⟩
  rw [show euler (fun _ => a) = fun _ => 0 by funext x; simp [euler],mul_zero]
  exact CJet.const 0

theorem power {s : ℝ} (j : Jet k (fun r : ℝ => r^s) a b)
    (ha : s*a = 0) (hb : s*b = -k*b) : Second k (fun r : ℝ => r^s) a b := by
  have he := (CJet.const s).mul (CJet.power j)
  rw [ha,zero_mul,zero_add,hb] at he
  refine ⟨j,he.swap ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [euler,(Real.hasDerivAt_rpow_const (p:=s) (Or.inl ht.ne')).deriv,
    mul_left_comm,mul_comm t,← Real.rpow_add_one ht.ne',sub_add_cancel]

theorem slow (hk : 0 < k) : Second k (fun r : ℝ => r^(-k)) 0 (-k) :=
  power (Jet.slow hk) (by ring) rfl

theorem fast {s : ℝ} (hk : 0 < k) (hs : k < s) :
    Second k (fun r : ℝ => r^(-s)) 0 0 :=
  power (Jet.fast hk hs) (by ring) (by ring)
end Second

#print axioms CJet.exp
#print axioms CJet.rpow
#print axioms CJet.power
#print axioms Jet.recover
#print axioms Second.one
#print axioms Second.const
#print axioms Second.power
#print axioms Second.slow
#print axioms Second.fast
end SixBirdsBH.Singularity.Retirement
