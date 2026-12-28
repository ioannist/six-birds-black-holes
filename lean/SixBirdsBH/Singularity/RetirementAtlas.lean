import SixBirdsBH.Singularity.RetirementExteriorPath

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Pre
open Real
variable {r t u X : ℝ → ℝ} {s l R L : ℝ}
open Wide
variable {p : Frozen} {b a K : ℝ} {w : Clock} (h : Wide p b)
variable (hw : w.Fits) (hp : Priced p b) (ha : 0 ≤ a) (hk : a < p.k) (hs : MaxSlope K)

/-- Actual coordinate relations and affine data before the
late lower future set. The only assumed upper date is inside
the originally fixed compact tube, through its final overlap. -/
structure Approach (p : Frozen) (b a : ℝ) (w : Clock) (s L : ℝ) where
  start : s < L
  Q : ℝ → ℝ
  V : ℝ → ℝ
  X : ℝ → ℝ
  v₀ : ℝ
  t_d : ℝ
  u_d : ℝ
  Qshape : Clamps Q p.q
  joined : p.Joined Q V v₀
  primitive : p.Optical X
  continuous : ContinuousOn X (Ici b)
  r : ℝ → ℝ
  t : ℝ → ℝ
  v : ℝ → ℝ
  u : ℝ → ℝ
  E : ℝ → ℝ
  radius : ContinuousOn r (Ico s L)
  forward : MonotoneOn t (Ico s L)
  core : ∀ x ∈ Ico s L, r x ≤ b → t x ≤ t_d
  far : ∀ x ∈ Ico s L, b ≤ r x → t x = V (v x)-X (r x)
  settled : ∀ x ∈ Ico s L, b ≤ r x → 3 < (v x-v₀)/(r x)^p.α →
    t x = u x+X (r x) ∧ u x ≤ u_d ∧ Nonempty (Leg p b a w r u E x)

namespace Approach
variable (g : Approach p b a w s L)

include g in
theorem first : s ∈ Ico s L := left_mem_Ico.mpr g.start

theorem beyond :
    ∀ᶠ R in atTop, b ≤ R ∧ g.r s ≤ R ∧ Frozen.Rising g.X R ∧
      ∀ x ∈ Ico s L, R ≤ g.r x →
        g.t x = g.u x+g.X (g.r x) ∧ g.u x ≤ g.u_d ∧
        Nonempty (Leg p b a w g.r g.u g.E x) := by
  obtain ⟨D,hD⟩ := eventually_atTop.mp (p.far g.Qshape g.joined g.primitive (g.t s))
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop b,eventually_ge_atTop (g.r s),
    p.rising g.primitive] with R hd hb hr hx
  refine ⟨hb,hr,hx,fun x hit hxr => g.settled x hit (hb.trans hxr)
    (hD _ (hd.trans hxr) _ ?_)⟩
  rw [← g.far x hit (hb.trans hxr)]
  exact g.forward g.first hit hit.1

include h in
theorem finite_date {R : ℝ} (hb : b ≤ R) :
    ∃ T, ∀ x ∈ Ico s L, g.r x ≤ R → g.t x ≤ T := by
  obtain ⟨D,hD⟩ := isCompact_Icc.bddAbove_image
    (g.continuous.mono (show Icc b R ⊆ Ici b from fun _ hx => hx.1)).abs
  refine ⟨max g.t_d (max (g.u_d+D) (g.V (g.v₀+3*R^p.α)+D)),?_⟩
  intro x hx hr
  rcases le_total (g.r x) b with ht|ht
  · exact (g.core x hx ht).trans (le_max_left _ _)
  have he : |g.X (g.r x)| ≤ D := hD ⟨g.r x,⟨ht,hr⟩,rfl⟩
  refine le_trans ?_ (le_max_right _ _)
  rcases lt_or_ge 3 ((g.v x-g.v₀)/(g.r x)^p.α) with hv|hv
  · obtain ⟨heq,hu,_⟩ := g.settled _ hx ht hv
    exact (heq.trans_le (add_le_add hu (abs_le.mp he).2)).trans (le_max_left _ _)
  have hp := h.t.pos.trans_le ht
  have hh := (div_le_iff₀ (rpow_pos_of_pos hp _)).mp hv
  have hc := rpow_le_rpow hp.le hr p.α_range.1.le
  have hu := g.joined.1 (show g.v x ≤ g.v₀+3*R^p.α by linarith)
  rw [g.far _ hx ht,sub_eq_add_neg]
  exact (add_le_add hu (neg_le.mpr (abs_le.mp he).1)).trans (le_max_right _ _)
end Approach
end Pre

#print axioms Pre.Approach.first
#print axioms Pre.Approach.beyond
#print axioms Pre.Approach.finite_date
end SixBirdsBH.Singularity.Retirement
