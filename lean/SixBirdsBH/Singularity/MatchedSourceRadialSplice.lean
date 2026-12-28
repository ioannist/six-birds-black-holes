import SixBirdsBH.Singularity.MatchedSourceRadialNormalization
import SixBirdsBH.Singularity.MatchedSourceRadialBlend

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Radial
open Calendar
/-- The area chart is needed on the power tail only. The clamp
below 4 serves to integrate a continuous function on ℝ. -/
structure Splice (p : Calendar) (v : ℝ) where
  date : v ∈ p.clock
  X : ℝ → ℝ
  χ : ℝ → ℝ
  radial : ∀ r ≥ 4, DifferentiableAt ℝ X r
  valid : ∀ r ≥ 4, 0 < X r
  area : ∀ r ≥ 4, r = X r*(1-(-p.c v)/(X r)^2-(-p.d v)/(X r)^3)
  smooth : Continuous χ
  bounds : ∀ r ≥ 4, χ r ∈ Icc 0 1

namespace Splice
variable {p : Calendar} {v : ℝ} (s : Splice p v)

def part (r : ℝ) : Slice :=
  ⟨max 4 r,s.X (max 4 r),-p.c v,-p.d v,le_max_of_le_left (by norm_num),
    s.valid _ (le_max_left _ _),neg_nonneg.mpr (p.signs s.date.1).1,
    neg_nonneg.mpr (p.signs s.date.1).2,s.area _ (le_max_left _ _)⟩

def f (a k r : ℝ) := (s.part r).blend (s.χ (max 4 r)) a k
theorem cx : Continuous (fun r => (s.part r).x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (s.radial _ (le_max_left 4 x)).continuousAt.comp
    (continuous_const.max continuous_id').continuousAt

theorem cf (a k : ℝ) : Continuous (s.f a k) := by
  have hr : Continuous (fun r => (s.part r).r) := continuous_const.max continuous_id'
  have hc : Continuous (fun r => (s.part r).C) := continuous_const
  have hd : Continuous (fun r => (s.part r).D) := continuous_const
  have ht := s.cx
  have hi : Continuous (fun r => s.χ (max 4 r)) := s.smooth.comp hr
  have hω : Continuous (fun r => (s.part r).ω) := hr.div ht (fun r => (s.part r).valid.ne')
  have hj : Continuous (fun r => (s.part r).j) := by
    refine Continuous.inv₀ (f:=fun r => (s.part r).J) ?_
      (fun r => (zero_lt_one.trans_le (s.part r).jac).ne')
    unfold Slice.J
    fun_prop (disch:=exact fun x => pow_ne_zero _ (s.part x).valid.ne')
  have hx : Continuous (fun r => (s.part r).grow) := by
    unfold Slice.grow
    fun_prop (disch:=exact fun x => pow_ne_zero _ (s.part x).valid.ne')
  have hy : Continuous (fun r => (s.part r).drop) := by
    unfold Slice.drop
    fun_prop (disch:=exact fun x => pow_ne_zero _ (s.part x).valid.ne')
  have hb : ContinuousOn (base a k) (Ioi 0) := by
    refine continuousOn_const.div ((continuousOn_id.pow 2).mul
      (continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx)))) ?_
    intro x h
    have hh : 0 < x := h
    dsimp; positivity
  have hu : Continuous (fun r => base a k (s.part r).r) :=
    hb.comp_continuous hr (fun r => (s.part r).pos)
  have hv : Continuous (fun r => base a k (s.part r).x) :=
    hb.comp_continuous ht (fun r => (s.part r).valid)
  unfold f Slice.blend Slice.slope
  fun_prop (disch:=exact fun x => (s.part x).op.1.ne')

end Splice

end Radial
end Weyl

#print axioms Weyl.Radial.Splice.cx
#print axioms Weyl.Radial.Splice.cf
end SixBirdsBH.Singularity.MatchedSource
