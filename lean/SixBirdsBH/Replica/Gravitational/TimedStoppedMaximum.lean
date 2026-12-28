import SixBirdsBH.Replica.Gravitational.TimedMartingale
import SixBirdsBH.Replica.Gravitational.TimedMaximumLimit

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

namespace Run

variable (A : Run)

theorem jump_continuous (w : World) (i : ℕ) (s : ℝ) :
    ContinuousWithinAt (fun t => J i t w) (Ici s) s := by
  apply (continuousWithinAt_const (b := J i s w)).congr_of_eventuallyEq_of_mem _ self_mem_Ici
  rcases le_or_gt (time (i+1) w) s with hs|hs
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (past i (hs.trans ht)).1.trans (past i hs).1.symm
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)] with t ht
    exact (before i ht).1.trans (before i hs).1.symm

theorem upto_continuous (w : World) (n : ℕ) (s : ℝ) :
    ContinuousWithinAt (fun t => A.upto n t w) (Ici s) s := by
  induction n with
  | zero => simp [upto, continuousWithinAt_const]
  | succ n ih =>
    have hw : ContinuousWithinAt (fun t => W n t w) (Ici s) s := by
      unfold W elapsed left
      fun_prop
    simp only [upto_succ, piece]
    exact ih.add ((continuousWithinAt_const.mul hw).sub
      ((jump_continuous w n s).mul continuousWithinAt_const))

variable {A} {w : World}

theorem Live.right (h : A.Live w) (s : ℝ) :
    ContinuousWithinAt (fun t => A.M t w) (Ici s) s := by
  obtain ⟨n,hn⟩ := (h.diverges.eventually (eventually_gt_atTop s)).exists
  apply (A.upto_continuous w n s).congr_of_eventuallyEq_of_mem _ self_mem_Ici
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hn)] with t ht
  exact A.ends (le_of_lt ht)

theorem Live.good (h : A.Live w) (H : ℝ) : Good A.M H (1+A.rate*H) w :=
  fun s hs => ⟨(h.bounded hs.1).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hs.2 A.rate_pos.le) _),h.right s⟩

variable (A)

theorem live_good (H : ℝ) : ∀ᵐ w ∂A.law, Good A.M H (1+A.rate*H) w :=
  A.live.mono fun _ hw => hw.good H

theorem worst_integrable {H : ℝ} (hH : 0 ≤ H) :
    Integrable (fun w => (worst A.M H w)^2) A.law :=
  integrable_worst A.finite hH (A.live_good H)

/-- The supremum includes the part of the unfinished wait at every real time,
and the crossing jump. No deterministic cut on the number of trials is imposed. -/
theorem noise {T : ℝ} (hT : 0 ≤ T) :
    (∫ w, (worst A.M (T/A.scale) w)^2 ∂A.law) ≤ 4 * V * T / A.U := by
  have hh := div_nonneg hT A.scale_pos.le
  refine (maximal A.martingale A.finite hh (A.live_good _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (A.quadratic hh) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  have := A.scale_pos
  have := A.hU
  apply le_of_eq
  field_simp

end Run

#print axioms Run.jump_continuous
#print axioms Run.upto_continuous
#print axioms Run.Live.right
#print axioms Run.Live.good
#print axioms Run.live_good
#print axioms Run.worst_integrable
#print axioms Run.noise
end SixBirdsBH.Replica.Gravitational.TimedDrops
