import SixBirdsBH.Replica.Gravitational.WallEndpointVariation

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {x y t s z a b u v lam L K : ℝ}
theorem left_turn (hu : -(9/64) ≤ u) (hv : -(9/64) ≤ v)
    (hu' : u ≤ 0) (hv' : v ≤ 0) (ht : 0 ≤ t) :
    |evenPhase u t-evenPhase v t| ≤ (256*cosh t)*|u-v| := by
  rw [phase_neg hu',phase_neg hv']
  have hh := hyperbolic_turn (neg_nonneg.mpr hu') (neg_nonneg.mpr hv')
    (by linarith) (by linarith) ht
  rwa [show -u - -v = -(u-v) by ring,abs_neg] at hh

theorem ordered_turn (hu : -(9/64) ≤ u) (ho : u ≤ v) (ht : 0 ≤ t) :
    |evenPhase u t-evenPhase v t| ≤ (256*cosh t)*|u-v| := by
  rcases le_total 0 u with h|h
  · exact cosine_turn h (h.trans ho) ht
  rcases le_total v 0 with k|k
  · exact left_turn hu (hu.trans ho) h k ht
  refine (abs_sub_le _ (evenPhase 0 t) _).trans ?_
  refine (add_le_add (left_turn hu (by norm_num) h le_rfl ht)
    (cosine_turn le_rfl k ht)).trans_eq ?_
  rw [sub_zero,_root_.zero_sub v,abs_neg,abs_of_nonpos h,abs_of_nonneg k,abs_of_nonpos (sub_nonpos.mpr ho)]
  ring

theorem phase_motion (hu : -(9/64) ≤ u) (hv : -(9/64) ≤ v) (ht : 0 ≤ t) :
    |evenPhase u t-evenPhase v t| ≤ (256*cosh t)*|u-v| := by
  rcases le_total u v with h|h
  · exact ordered_turn hu h ht
  rw [abs_sub_comm,abs_sub_comm u]
  exact ordered_turn hv h ht

#print axioms left_turn
#print axioms ordered_turn
#print axioms phase_motion
end SixBirdsBH.Replica.Gravitational.WallInverse
