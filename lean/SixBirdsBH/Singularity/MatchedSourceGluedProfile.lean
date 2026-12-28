import SixBirdsBH.Singularity.MatchedSourceGluedRate

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Calendar
variable (p : Calendar)
def prim (f : ℝ → ℝ) (v : ℝ) := ∫ z in p.v₀..v, f z
def a := p.prim (fun z => -p.H z)
def c := p.prim p.a
def b := p.prim (fun z => 2*p.a z-p.ν z)
def d := p.prim p.b

theorem primitive {f : ℝ → ℝ} (h : Continuous f) (v : ℝ) :
    HasDerivAt (p.prim f) (f v) v :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem da (v : ℝ) : HasDerivAt p.a (-p.H v) v := p.primitive p.cont.neg v
theorem ca : Continuous p.a := continuous_iff_continuousAt.mpr fun v => (p.da v).continuousAt
theorem dc (v : ℝ) : HasDerivAt p.c (p.a v) v := p.primitive p.ca v
theorem cc : Continuous p.c := continuous_iff_continuousAt.mpr fun v => (p.dc v).continuousAt
theorem cr : Continuous (fun z => 2*p.a z-p.ν z) :=
  (continuous_const.mul p.ca).sub p.cont_rate
theorem db (v : ℝ) : HasDerivAt p.b (2*p.a v-p.ν v) v := p.primitive p.cr v
theorem cb : Continuous p.b := continuous_iff_continuousAt.mpr fun v => (p.db v).continuousAt
theorem dd (v : ℝ) : HasDerivAt p.d (p.b v) v := p.primitive p.cb v
theorem cd : Continuous p.d := continuous_iff_continuousAt.mpr fun v => (p.dd v).continuousAt

variable {v : ℝ}

theorem nopulse (hv : v ≤ p.edge) : p.a v = 0 := by
  have he : ∀ z ∈ uIcc p.v₀ v, -p.H z = 0 := by
    intro z hz
    rw [p.before z (hz.2.trans (max_le (p.times.1.trans p.times.2.1).le hv)),neg_zero]
  unfold a prim
  rw [intervalIntegral.integral_congr he]
  simp

theorem velocity_eq (hv : v ≤ p.edge) : p.b v = p.first v := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=p.first)
    (a:=p.v₀) (b:=v) (f':=fun z => 2*p.a z-p.ν z) (by
      intro z hz
      have hh := hz.2.trans (max_le (p.times.1.trans p.times.2.1).le hv)
      simpa only [p.nopulse hh,p.start hh,mul_zero,zero_sub,neg_neg] using p.dfirst z)
        (p.cr.intervalIntegrable _ _)
  exact he.trans (by rw [(p.fixed le_rfl).2.1,sub_zero])

theorem profile_eq (hv : v ≤ p.edge) : p.d v = p.flat v := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=p.flat)
    (a:=p.v₀) (b:=v) (f':=p.b) (by
      intro z hz
      rw [p.velocity_eq (hz.2.trans (max_le (p.times.1.trans p.times.2.1).le hv))]
      exact p.dflat z) (p.cb.intervalIntegrable _ _)
  exact he.trans (by rw [(p.fixed le_rfl).1,sub_zero])

end Calendar
end Weyl

#print axioms Weyl.Calendar.primitive
#print axioms Weyl.Calendar.da
#print axioms Weyl.Calendar.ca
#print axioms Weyl.Calendar.dc
#print axioms Weyl.Calendar.cc
#print axioms Weyl.Calendar.cr
#print axioms Weyl.Calendar.db
#print axioms Weyl.Calendar.cb
#print axioms Weyl.Calendar.dd
#print axioms Weyl.Calendar.cd
#print axioms Weyl.Calendar.nopulse
#print axioms Weyl.Calendar.velocity_eq
#print axioms Weyl.Calendar.profile_eq
end SixBirdsBH.Singularity.MatchedSource
