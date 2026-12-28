import SixBirdsBH.Replica.Gravitational.TimedTrialIncrement

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

namespace Run

variable (A : Run)

/-- The clock contribution to the cross term pays exactly the
second waiting-time moment. Only the conditional mark square remains. -/
theorem square (i : ℕ) (t : ℝ) :
    (∫ w, (A.piece i t w)^2 ∂A.law) = ∫ w, A.rate*A.v i w*W i t w ∂A.law := by
  let H (w : World) := A.rate * A.m i w * (2*W i t w*J i t w)
  have hj := J_test A.law i t
  have hw := W_test A.law i t
  have hm := A.m_test i
  have hd := A.D_test i
  have hh : Test A.law H := (hm.cmul A.rate).mul ((hw.cmul 2).mul hj)
  have hh' : Measurable[marked i] H :=
    (measurable_const.mul ((A.m_seen i).mono (more i) le_rfl)).mul
      ((measurable_const.mul (W_meas i t)).mul (J_meas i t))
  have hi := A.cross t (measurable_const.mul ((A.m_seen i).pow_const 2)) (hm.sq.cmul A.rate)
  have hcross : (∫ w, H w*A.D i w ∂A.law) =
      ∫ w, A.rate*(A.m i w)^2 * (A.rate*(W i t w)^2) ∂A.law := by
    rw [A.paid hh' hh,← hi]
    apply integral_congr_ae
    filter_upwards with w
    unfold H
    ring
  have he : (∫ w, J i t w*(A.D i w)^2 ∂A.law) =
      ∫ w, A.rate*A.v i w*W i t w ∂A.law := by
    rw [A.paid_sq (J_meas i t) hj]
    calc
      _ = ∫ w, A.v i w*J i t w ∂A.law := by
        apply integral_congr_ae; filter_upwards with w; ring
      _ = _ := A.jump t (A.v_seen i) (A.v_test i)
      _ = _ := by apply integral_congr_ae; filter_upwards with w; ring
  calc
    _ = ∫ w, (J i t w*(A.D i w)^2 - H w*A.D i w) +
        A.rate*(A.m i w)^2 * (A.rate*(W i t w)^2) ∂A.law := by
      apply integral_congr_ae
      filter_upwards with w
      unfold piece H J arrived
      split <;> ring
    _ = _ := by
      rw [integral_add ((hj.mul hd.sq).sub (hh.mul hd)).integrable
        ((hm.sq.cmul A.rate).mul (hw.sq.cmul A.rate)).integrable,
        integral_sub (hj.mul hd.sq).integrable (hh.mul hd).integrable,
        hcross,he,sub_add_cancel]

theorem square_le (i : ℕ) (t : ℝ) :
    (∫ w, (A.piece i t w)^2 ∂A.law) ≤ ∫ w, A.scale*(V/A.U)*W i t w ∂A.law := by
  rw [A.square]
  apply integral_mono_ae (((A.v_test i).cmul A.rate).mul (W_test A.law i t)).integrable
    ((W_test A.law i t).cmul _).integrable
  filter_upwards [A.second i] with w hw
  exact mul_le_mul_of_nonneg_right hw (bounds i t w).2.1

end Run

#print axioms Run.square
#print axioms Run.square_le
end SixBirdsBH.Replica.Gravitational.TimedDrops
