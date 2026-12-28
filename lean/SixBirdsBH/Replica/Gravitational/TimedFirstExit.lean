import SixBirdsBH.Replica.Gravitational.TimedThreshold

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

namespace Run

variable (A : Run)

def current (s : ℝ) (w : World) := emissionCompletedTrials w.2 (s/A.scale)

theorem normalized (s : ℝ) (w : World) :
    emissionHeightAt A.g A.U w s = A.x (A.current s w) w := rfl

theorem correct_time (s : ℝ) : A.y (s/A.scale) = coolingHeight a s := by
  rw [y, mul_div_cancel₀ _ A.scale_pos.ne']

variable {A} {w : World} {s : ℝ}

theorem Live.timed (h : A.Live w) (hs : 0 ≤ s) :
    s/A.scale ∈ Ico (time (A.current s w) w) (time (A.current s w + 1) w) := by
  rw [h.clock, h.clock]
  exact emission_completed_trials_correct (div_nonneg hs A.scale_pos.le) h.unbounded

theorem Live.unique (h : A.Live w) (hs : 0 ≤ s) {n : ℕ}
    (ht : s/A.scale ∈ Ico (time n w) (time (n+1) w)) :
    A.current s w = n := by
  have he := h.timed hs
  rcases lt_trichotomy (A.current s w) n with hl|hl|hl
  · exact False.elim ((not_le_of_gt he.2) ((time_mono w hl).trans ht.1))
  · exact hl
  · exact False.elim ((not_le_of_gt ht.2) ((time_mono w hl).trans he.1))

theorem Live.at_stamp (h : A.Live w) : A.current (A.stamp w) w = A.index w := by
  apply h.unique (A.stamp_pos w)
  rw [stamp,mul_div_cancel_left₀ _ A.scale_pos.ne']
  exact ⟨le_rfl,h.next _⟩

theorem Live.stopped (h : A.Live w) (s : ℝ) :
    A.halted s w = A.deviation (A.clamp s w) w := by
  classical
  by_cases he : w ∈ A.exitBy s
  · rw [halted,clamp,if_pos he,if_pos he,deviation,A.normalized,h.at_stamp]
  · rw [halted,clamp,if_neg he,if_neg he]

theorem Live.still (h : A.Live w) (hs : 0 ≤ s) (he : w ∉ A.exitBy s)
    (i : ℕ) (hi : i ≤ A.current s w) : A.q ≤ A.x i w := by
  by_contra! hlt
  apply he
  refine ⟨⟨i,hlt⟩,?_⟩
  have hl := (time_mono w ((A.earlier hlt).trans hi)).trans (h.timed hs).1
  exact (le_div_iff₀' A.scale_pos).1 hl

theorem Live.exact_event (h : A.Live w) (s : ℝ) :
    w ∈ A.exitBy s ↔ ∃ z ∈ Icc 0 s, emissionHeightAt A.g A.U w z < A.q := by
  refine ⟨fun he => ⟨A.stamp w, ⟨A.stamp_pos w, he.2⟩,?_⟩,?_⟩
  · rw [A.normalized,h.at_stamp]
    exact A.below he.1
  · rintro ⟨z,hz,hz'⟩
    by_contra hn
    rw [A.normalized] at hz'
    exact (not_le_of_gt hz') (h.still hz.1 (fun e => hn (A.exit_mono hz.2 e)) _ le_rfl)

end Run

#print axioms Run.normalized
#print axioms Run.correct_time
#print axioms Run.Live.timed
#print axioms Run.Live.unique
#print axioms Run.Live.at_stamp
#print axioms Run.Live.stopped
#print axioms Run.Live.still
#print axioms Run.Live.exact_event
end SixBirdsBH.Replica.Gravitational.TimedDrops
