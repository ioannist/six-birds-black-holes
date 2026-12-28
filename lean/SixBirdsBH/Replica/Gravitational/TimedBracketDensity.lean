import SixBirdsBH.Replica.Gravitational.TimedBracketPartial

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

namespace Run

variable (A : Run)

def Rated (w : World) : Prop := ∀ i, A.rate*A.v i w ∈ Icc 0 (A.scale*(V/A.U))

theorem rated : ∀ᵐ w ∂A.law, A.Rated w := by
  apply ae_all_iff.2
  intro i
  filter_upwards [A.pull (A.moments i).2,A.second i] with w hw he
  exact ⟨mul_nonneg A.rate_pos.le hw.1,he⟩

theorem Vpos : 0 < A.scale*(V/A.U) := by
  have := A.scale_pos
  have := A.hU
  unfold V
  positivity

theorem Q_zero (w : World) : A.Q 0 w = 0 := by
  rw [A.Q_fixed (time_nonneg 0 w)]
  simp [cum]

variable {A} {w : World}

theorem Rated.pair (h : A.Rated w) (n : ℕ) {s t : ℝ} (hst : s ≤ t) (hs : 0 ≤ s) :
    A.cum n t w - A.cum n s w ∈ Icc 0 (A.scale*(V/A.U)*(min t (time n w)-min s (time n w))) := by
  have hm (i : ℕ) : 0 ≤ W i t w-W i s w := by
    apply sub_nonneg.2
    unfold W elapsed left
    gcongr
  rw [cum,cum,← Finset.sum_sub_distrib,← ticks n (hs.trans hst),← ticks n hs,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [charge,← mul_sub]
  exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg (h i).1 (hm i),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).2 (hm i)⟩

theorem Rated.price (h : A.Rated w) (n : ℕ) (t : ℝ) :
    A.cum n t w ∈ Icc 0 (A.scale*(V/A.U)*max t 0) := by
  have hz {s : ℝ} (hs : s ≤ 0) : A.cum n s w = 0 := by
    exact Finset.sum_eq_zero fun i _ => by
      rw [charge,(empty i (hs.trans (time_nonneg i w))).2,mul_zero]
  rcases le_total 0 t with ht|ht
  · have hh := h.pair n ht le_rfl
    rw [hz le_rfl,sub_zero,min_eq_left (time_nonneg n w),sub_zero] at hh
    exact ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_left
      ((min_le_left _ _).trans (le_max_left _ _)) A.Vpos.le)⟩
  · simp [hz ht,max_eq_right ht]

theorem Live.density (h : A.Live w) (hr : A.Rated w) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    A.Q (t/A.scale) w - A.Q (s/A.scale) w ∈ Icc 0 (V/A.U*(t-s)) := by
  obtain ⟨n,hn⟩ := (h.diverges.eventually (eventually_ge_atTop (t/A.scale))).exists
  have hl := div_le_div_of_nonneg_right hst A.scale_pos.le
  have he := hr.pair n hl (div_nonneg hs A.scale_pos.le)
  rw [min_eq_left hn,min_eq_left (hl.trans hn)] at he
  rw [A.Q_fixed hn,A.Q_fixed (hl.trans hn)]
  have := A.hU
  have := A.scale_pos
  exact ⟨he.1,he.2.trans_eq (by field_simp)⟩

end Run

#print axioms Run.rated
#print axioms Run.Vpos
#print axioms Run.Q_zero
#print axioms Run.Rated.pair
#print axioms Run.Rated.price
#print axioms Run.Live.density
end SixBirdsBH.Replica.Gravitational.TimedDrops
