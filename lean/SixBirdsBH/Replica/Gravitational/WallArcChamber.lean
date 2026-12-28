import SixBirdsBH.Replica.Gravitational.WallArcInverse

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {v V : ℝ → ℝ} {D : ℕ} {l r t : ℝ}

def walk (v : ℝ → ℝ) (t x : ℝ) := x+t*v x
def move (v : ℝ → ℝ) (t : ℝ) (x : Fin D → ℝ) (i : Fin D) := walk v t (x i)
def factor (v : ℝ → ℝ) (t x y : ℝ) := 1 + t * chord v x y

structure Field (l r : ℝ) (v : ℝ → ℝ) : Prop where
  regular : ContDiff ℝ 1 v
  order : l ≤ r
  low : v l = 0
  high : v r = 0

def Positive (l r : ℝ) (v : ℝ → ℝ) (t : ℝ) :=
  ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, 0 < factor v t x y

namespace Field
variable (h : Field l r v)
include h

theorem small : ∀ᶠ t in 𝓝 0, Positive l r v t := by
  obtain ⟨B,hb⟩ := ((isCompact_Icc (a := l) (b := r)).prod
    (isCompact_Icc (a := l) (b := r))).exists_bound_of_continuousOn
    (chord_cont h.regular).continuousOn
  have he : Continuous (fun t : ℝ => |t| * B) := by fun_prop
  filter_upwards [he.continuousAt.eventually (gt_mem_nhds
    (by norm_num : |(0:ℝ)| * B < 1))] with t ht x hx y hy
  have hh : |t * chord v x y| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hb (x,y) ⟨hx,hy⟩) (abs_nonneg t)) ht
  unfold factor
  linarith [(abs_lt.mp hh).1]

theorem difference (t x y : ℝ) :
    walk v t x - walk v t y = factor v t x y * (x-y) := by
  unfold walk factor
  linear_combination -t * chord_mul h.regular x y

theorem monotone (hp : Positive l r v t) : StrictMonoOn (walk v t) (Icc l r) := by
  intro x hx y hy hxy
  rw [←sub_pos,h.difference]
  exact mul_pos (hp y hy x hx) (sub_pos.mpr hxy)

theorem onto : SurjOn (walk v t) (Icc l r) (Icc l r) := by
  have hv := h.regular.continuous
  simpa [walk,h.low,h.high] using
    (intermediate_value_Icc h.order (show ContinuousOn (walk v t) (Icc l r) from
      (show Continuous (walk v t) by unfold walk;fun_prop).continuousOn))

theorem inside (hp : Positive l r v t) {x : ℝ} (hx : x ∈ Icc l r) : walk v t x ∈ Icc l r := by
  have hm := (h.monotone hp).monotoneOn
  have hn := hm (left_mem_Icc.mpr h.order) hx hx.1
  have hh := hm hx (right_mem_Icc.mpr h.order) hx.2
  simpa [walk,h.low,h.high] using And.intro hn hh
end Field

#print axioms walk
#print axioms move
#print axioms factor
#print axioms Field.small
#print axioms Field.difference
#print axioms Field.monotone
#print axioms Field.onto
#print axioms Field.inside
end SixBirdsBH.Replica.Gravitational.WallInverse
