import SixBirdsBH.Replica.Gravitational.TimedFirstExit

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

namespace Run

variable {A : Run} {w : World} {s : ℝ}

theorem Live.right_path (h : A.Live w) (hs : 0 ≤ s) :
    ContinuousWithinAt (fun z => A.deviation z w) (Ici s) s := by
  apply ContinuousWithinAt.sub _ (cooling_height_ode a_pos hs).continuousAt.continuousWithinAt
  have he := h.timed hs
  have hl := (div_lt_iff₀ A.scale_pos).1 he.2
  apply (continuousWithinAt_const (b := A.x (A.current s w) w)).congr_of_eventuallyEq_of_mem
    _ self_mem_Ici
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)] with z hz hz'
  have hu : A.current z w = A.current s w :=
    h.unique (hs.trans hz) ⟨he.1.trans (div_le_div_of_nonneg_right hz A.scale_pos.le),
      (div_lt_iff₀ A.scale_pos).2 hz'⟩
  exact congrArg (fun i => A.x i w) hu

theorem Live.right_halted (h : A.Live w) (hs : 0 ≤ s) :
    ContinuousWithinAt (fun z => A.halted z w) (Ici s) s := by
  classical
  by_cases he : w ∈ A.exitBy s
  · apply (continuousWithinAt_const (b := A.halted s w)).congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [halted,if_pos he,if_pos (A.exit_mono hz he)]
  · apply (h.right_path hs).congr_of_eventuallyEq_of_mem _ self_mem_Ici
    by_cases hw : w ∈ A.hit
    · have hlt : s < A.stamp w := lt_of_not_ge fun e => he ⟨hw,e⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)] with z hz
      exact if_neg (show w ∉ A.exitBy z from fun e => (not_le_of_gt hz) e.2)
    · filter_upwards with z
      exact if_neg (show w ∉ A.exitBy z from fun e => hw e.1)

theorem Live.dev_le (h : A.Live w) (hs : 0 ≤ s) : |A.deviation s w| ≤ 1 := by
  have hx := h.height (A.current s w)
  have hy := cooling_height_bounds a_pos hs
  rw [deviation,A.normalized,x,abs_le]
  constructor <;> linarith [hx.1,hx.2]

theorem Live.halt_le (h : A.Live w) (hs : 0 ≤ s) : |A.halted s w| ≤ 1 := by
  rw [h.stopped]
  apply h.dev_le
  unfold clamp
  split
  · exact A.stamp_pos _
  · exact hs

variable (A)

theorem measured (s : ℝ) : Test A.law (A.deviation s) ∧ Test A.law (A.halted s) := by
  have he : ∀ᵐ w ∂A.law, |A.deviation s w| ≤ 1+|coolingHeight a s| := by
    filter_upwards [A.live] with w hw
    have hh := hw.height (A.current s w)
    rw [deviation,A.normalized,x]
    exact (abs_sub _ _).trans (add_le_add_left ((abs_of_nonneg hh.1).trans_le hh.2) _)
  refine ⟨⟨A.deviation_meas s,_, he⟩,A.halted_meas s,1+|coolingHeight a s|,?_⟩
  filter_upwards [A.live,he] with w hw hs
  rcases le_total 0 s with hp|hp
  · exact (hw.halt_le hp).trans (le_add_of_nonneg_right (abs_nonneg _))
  · by_cases hx : w ∈ A.exitBy s
    · exact (hw.halt_le ((A.stamp_pos w).trans hx.2)).trans (le_add_of_nonneg_right (abs_nonneg _))
    · rwa [halted,if_neg hx]

theorem path_good (T : ℝ) : ∀ᵐ w ∂A.law, Good A.deviation T 1 w ∧ Good A.halted T 1 w := by
  filter_upwards [A.live] with w hw
  exact ⟨fun _ hs => ⟨hw.dev_le hs.1,hw.right_path hs.1⟩,
    fun _ hs => ⟨hw.halt_le hs.1,hw.right_halted hs.1⟩⟩

theorem finite_prices {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun w => (worst A.deviation T w)^2) A.law ∧
    Integrable (fun w => (worst A.halted T w)^2) A.law :=
  ⟨integrable_worst (fun t => (A.measured t).1) hT ((A.path_good T).mono fun _ e => e.1),
   integrable_worst (fun t => (A.measured t).2) hT ((A.path_good T).mono fun _ e => e.2)⟩

end Run

#print axioms Run.Live.right_path
#print axioms Run.Live.right_halted
#print axioms Run.Live.dev_le
#print axioms Run.Live.halt_le
#print axioms Run.measured
#print axioms Run.path_good
#print axioms Run.finite_prices
end SixBirdsBH.Replica.Gravitational.TimedDrops
