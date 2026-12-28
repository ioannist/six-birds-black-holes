import SixBirdsBH.Replica.Gravitational.TimedStoppedEstimate

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

namespace Run

variable {A : Run} {T : ℝ} {w : World}

theorem gap_at_exit (hT : 0 ≤ T) (hq : A.q = coolingHeight a T/4)
    (he : w ∈ A.exitBy T) (hgood : Good A.halted T 1 w) :
    3*coolingHeight a T/4 ≤ worst A.halted T w := by
  have hh : coolingHeight a T ≤ coolingHeight a (A.stamp w) := by
    have hu := (cooling_energy_strictAnti a_pos).antitoneOn
      (show A.stamp w ∈ Ici 0 from A.stamp_pos w) (show T ∈ Ici 0 from hT) he.2
    rw [cooling_energy_eq_height_sq a_pos hT,
      cooling_energy_eq_height_sq a_pos (A.stamp_pos w)] at hu
    exact le_of_sq_le_sq hu (cooling_height_bounds a_pos (A.stamp_pos w)).1.le
  refine le_trans ?_ (hgood.controls ⟨hT,le_rfl⟩)
  rw [halted,if_pos he]
  exact (show 3*coolingHeight a T/4 ≤ -(A.x (A.index w) w - coolingHeight a (A.stamp w))
    by linarith [A.below he.1]).trans (neg_le_abs _)

theorem same_until (h : w ∉ A.exitBy T) :
    worst A.deviation T w = worst A.halted T w := by
  classical
  unfold worst
  congr 1
  apply Set.image_congr
  intro t ht
  rw [halted,if_neg (show w ∉ A.exitBy t from fun e => h (A.exit_mono ht.2 e))]

variable (A)

theorem exit_probability (hT : 0 ≤ T) (hu : 1 ≤ A.U)
    (hq : A.q = coolingHeight a T/4) :
    A.law.real (A.exitBy T) ≤ 16*A.stopPrice T/(9*(coolingHeight a T)^2*A.U) := by
  have hm := A.exit_meas T
  have hb : (∫ w, (A.exitBy T).indicator (fun _ => (3*coolingHeight a T/4)^2) w ∂A.law)
      ≤ A.stopPrice T/A.U := by
    refine le_trans (integral_mono_ae ((integrable_const _).indicator hm)
      (A.finite_prices hT).2 ?_) (A.stopped_mean hT hu)
    filter_upwards [A.path_good T] with w hw
    by_cases he : w ∈ A.exitBy T
    · rw [indicator_of_mem he]
      have := (cooling_height_bounds a_pos hT).1
      exact pow_le_pow_left₀ (by positivity) (gap_at_exit hT hq he hw.2) _
    · rw [indicator_of_notMem he]
      exact sq_nonneg _
  rw [integral_indicator_const _ hm,smul_eq_mul] at hb
  have hp := (cooling_height_bounds a_pos hT).1
  have := A.hU
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ A.hU] at hb
  linarith

theorem original_mean (hT : 0 ≤ T) (hu : 1 ≤ A.U)
    (hq : A.q = coolingHeight a T/4) :
    (∫ w, (worst A.deviation T w)^2 ∂A.law) ≤ A.finalPrice T/A.U := by
  have hm := A.exit_meas T
  have hi := A.finite_prices hT
  have hb : (∫ w, (worst A.deviation T w)^2 ∂A.law) ≤
      (∫ w, (worst A.halted T w)^2 + (A.exitBy T).indicator (fun _ => (1:ℝ)) w ∂A.law) := by
    refine integral_mono_ae hi.1 (hi.2.add ((integrable_const _).indicator hm)) ?_
    filter_upwards [A.path_good T] with w hw
    by_cases he : w ∈ A.exitBy T
    · rw [indicator_of_mem he]
      have hp := hw.1.range hT
      nlinarith [hp.1,hp.2,sq_nonneg (worst A.halted T w)]
    · rw [indicator_of_notMem he, same_until he,add_zero]
  rw [integral_add hi.2 ((integrable_const _).indicator hm),
    integral_indicator_const _ hm,smul_eq_mul,mul_one] at hb
  refine hb.trans ((add_le_add (A.stopped_mean hT hu) (A.exit_probability hT hu hq)).trans_eq ?_)
  unfold finalPrice
  ring

end Run

#print axioms Run.gap_at_exit
#print axioms Run.same_until
#print axioms Run.exit_probability
#print axioms Run.original_mean
end SixBirdsBH.Replica.Gravitational.TimedDrops
