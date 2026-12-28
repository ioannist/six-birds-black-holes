import SixBirdsBH.Replica.Gravitational.TimedGronwall

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

namespace Run

variable (A : Run)

def a := limitingEmissionMoment 1

theorem a_pos : 0 < a := limiting_emission_moment_pos 1

def y (t : ℝ) := coolingHeight a (A.scale*t)

def x (i : ℕ) (w : World) := w.1 i/A.U

def arc (i : ℕ) (w : World) (t : ℝ) :=
  A.x i w - (A.M (time i w) w + A.rate*A.m i w*(t-time i w)) - A.y t

theorem settled {w : World} {n : ℕ} {t : ℝ} (ht : time n w ≤ t) :
    A.upto n t w = A.M (time n w) w := by
  rw [A.ends (le_refl (time n w)),upto,upto]
  apply Finset.sum_congr rfl
  intro i hi
  have he : time (i+1) w ≤ time n w := time_mono w (Finset.mem_range.1 hi)
  rw [piece,piece,(past i he).1,(past i he).2,
    (past i (he.trans ht)).1,(past i (he.trans ht)).2]

theorem between {w : World} {n : ℕ} {t : ℝ} (ht : t ∈ Ico (time n w) (time (n+1) w)) :
    A.M t w = A.M (time n w) w + A.rate*A.m n w*(t-time n w) := by
  rw [A.ends ht.2.le,upto_succ,settled _ ht.1,piece,(before _ ht.2).1,
    (before _ ht.2).2,left,max_eq_left (sub_nonneg.2 ht.1),zero_mul,sub_zero]

theorem arc_eq {w : World} {n : ℕ} {t : ℝ} (ht : t ∈ Ico (time n w) (time (n+1) w)) :
    A.arc n w t = A.x n w - A.M t w - A.y t := by
  rw [arc, A.between ht]

variable {A} {w : World}

/-- The corrected height is continuous at the jump, including at the first
jump which takes the height below the threshold. -/
theorem Live.joins (h : A.Live w) {n : ℕ} (hq : A.q ≤ A.x n w) :
    A.arc n w (time (n+1) w) = A.x (n+1) w - A.M (time (n+1) w) w - A.y (time (n+1) w) := by
  have he : time n w ≤ time (n+1) w := time_mono w (Nat.le_succ n)
  have he' := past n (le_refl (time (n+1) w))
  unfold x at hq
  rw [arc,A.ends (le_refl (time (n+1) w)), upto_succ, A.settled he,
    piece,he'.1,he'.2, if_pos (h.pos n),D, drop, emissionStoppedDrop, if_pos hq,
    x,x,time_succ]
  ring

theorem Live.next (h : A.Live w) (i : ℕ) : time i w < time (i+1) w := by
  rw [h.clock, h.clock]
  exact h.waits i.lt_succ_self

theorem Live.origin (h : A.Live w) : A.x 0 w - A.M (time 0 w) w - A.y (time 0 w) = 0 := by
  rw [show time 0 w = 0 by simp [time], A.at_zero le_rfl,x,h.start,div_self A.hU.ne',
    y,mul_zero,cooling_height_starts_at_one]
  norm_num

end Run

#print axioms Run.a_pos
#print axioms Run.settled
#print axioms Run.between
#print axioms Run.arc_eq
#print axioms Run.Live.joins
#print axioms Run.Live.next
#print axioms Run.Live.origin
end SixBirdsBH.Replica.Gravitational.TimedDrops
