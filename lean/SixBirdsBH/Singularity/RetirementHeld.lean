import SixBirdsBH.Singularity.RetirementVariation

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Held
open Real Wide
variable {p : Frozen} {b r a u K : ℝ} {w : Clock} (h : Wide p b)
variable (hw : w.Fits) (hp : Priced p b) (ha : 0 ≤ a) (hk : a < p.k) (hs : MaxSlope K)

/-- Restriction of the regular static core metric and its logarithmic
lapse derivative. No positivity or bound on its two changes. -/
structure Core where
  c : ℝ → ℝ
  l : ℝ → ℝ
  f : ℝ → ℝ

namespace Core
variable (j : Core)
def Regular (b : ℝ) :=
  ContinuousOn j.c (Icc 0 b) ∧ j.c 0 = 1 ∧
  ContinuousOn j.f (Icc 0 b) ∧ ∀ x ∈ Icc 0 b, HasDerivAt j.l (j.f x) x
def mass (r : ℝ) := r*(1-j.c r)/2
def change (b r : ℝ) := j.l r-j.l b

theorem primitive (hj : j.Regular b) (hr : r ∈ Icc 0 b) :
    j.change b r = -(∫ s in r..b, j.f s) := by
  have hh : uIcc r b ⊆ Icc (0:ℝ) b := by
    rw [uIcc_of_le hr.2]
    exact Icc_subset_Icc_left hr.1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hj.2.2.2 x (hh hx)) (hj.2.2.1.mono hh).intervalIntegrable
  rw [change,he,neg_sub]

theorem mass_ratio (hj : j.Regular b) (r : ℝ) : 1-j.c r = 2*j.mass r/r := by
  by_cases hr : r = 0
  · rw [hr,hj.2.1,sub_self,div_zero]
  unfold mass
  field_simp

def Bound (b P : ℝ) :=
  1 ≤ P ∧ ∀ r ∈ Icc 0 b, |1-j.c r| ≤ P ∧ |j.change b r| ≤ P

theorem price (hj : j.Regular b) : ∃ P, j.Bound b P := by
  have hh : ContinuousOn j.l (Icc 0 b) :=
    fun x hx => (hj.2.2.2 x hx).continuousAt.continuousWithinAt
  have he : ContinuousOn (fun r => |1-j.c r| + |j.change b r|) (Icc 0 b) :=
    (continuousOn_const.sub hj.1).abs.add (hh.sub continuousOn_const).abs
  obtain ⟨D,hD⟩ := isCompact_Icc.bddAbove_image he
  refine ⟨max 1 D,le_max_left _ _,fun r hr => ?_⟩
  have hu : |1-j.c r|+|j.change b r| ≤ max 1 D :=
    (hD ⟨r,hr,rfl⟩).trans (le_max_right _ _)
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hu,
    (le_add_of_nonneg_left (abs_nonneg _)).trans hu⟩
end Core

def Ready (w : Clock) (P u : ℝ) :=
  w.u₂ < u ∧ w.q u < 1/2 ∧ w.q u * P < 1/2

theorem ready (w : Clock) (P : ℝ) :
    ∀ᶠ u in atTop, ∀ v ≥ u, Ready w P v := by
  have ht := w.q_zero.mul_const P
  rw [zero_mul] at ht
  have he := (eventually_gt_atTop w.u₂).and ((w.q_zero.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))))
  obtain ⟨U,hU⟩ := eventually_atTop.mp he
  exact (eventually_ge_atTop U).mono fun _ hu _ hv => hU _ (hu.trans hv)
end Held

#print axioms Held.Core.primitive
#print axioms Held.Core.mass_ratio
#print axioms Held.Core.price
#print axioms Held.ready
end SixBirdsBH.Singularity.Retirement
