import SixBirdsBH.Replica.Gravitational.TimedBoundedTests
import SixBirdsBH.Replica.Gravitational.TimedExperiment

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

namespace Run

variable (A : Run)

def D (i : ℕ) (w : World) := A.drop i w.1
def m (i : ℕ) (w : World) := A.mean i w.1
def v (i : ℕ) (w : World) := A.moment i w.1
def piece (i : ℕ) (t : ℝ) (w : World) := A.rate*A.m i w * W i t w - J i t w*A.D i w

theorem D_seen (i : ℕ) : Measurable[known (i+1)] (A.D i) :=
  (A.drop_known i).comp (states _)
theorem m_seen (i : ℕ) : Measurable[known i] (A.m i) :=
  (A.mean_known i).comp (states _)
theorem v_seen (i : ℕ) : Measurable[known i] (A.v i) :=
  (A.moment_known i).comp (states _)

theorem piece_seen (i : ℕ) (t : ℝ) : Measurable[known (i+1)] (A.piece i t) := by
  have hx := (gap_at (Nat.lt_succ_self i)).comp (gaps (i+1))
  have hl := (left_meas i t).mono (known_mono (Nat.le_succ i)) le_rfl
  have hw : Measurable[known (i+1)] (W i t) := hl.min (hx.max measurable_const)
  have hj : Measurable[known (i+1)] (J i t) := @arrived_meas World (known (i+1)) _ _ hl hx
  exact ((measurable_const.mul ((A.m_seen i).mono (known_mono (Nat.le_succ i)) le_rfl)).mul hw).sub
    (hj.mul (A.D_seen i))

theorem D_test (i : ℕ) : Test A.law (A.D i) :=
  Test.unit ((A.D_seen i).mono (known_le _) le_rfl) (A.pull (A.drops i))
theorem m_test (i : ℕ) : Test A.law (A.m i) :=
  Test.unit ((A.m_seen i).mono (known_le _) le_rfl) (A.pull (A.means i).2)
theorem v_test (i : ℕ) : Test A.law (A.v i) :=
  Test.unit ((A.v_seen i).mono (known_le _) le_rfl) (A.pull (A.moments i).2)
theorem piece_test (i : ℕ) (t : ℝ) : Test A.law (A.piece i t) :=
  (((A.m_test i).cmul A.rate).mul (W_test A.law i t)).sub
    ((J_test A.law i t).mul (A.D_test i))

variable {H : World → ℝ} {i : ℕ}

theorem paid (hh : Measurable[marked i] H) (hH : Test A.law H) :
    (∫ w, H w*A.D i w ∂A.law) = ∫ w, H w*A.m i w ∂A.law :=
  mark_zero A.μ A.ν i H (A.drop i) hh (A.means i).1
    (hH.mul (A.D_test i)).integrable (hH.mul (A.m_test i)).integrable

theorem paid_sq (hh : Measurable[marked i] H) (hH : Test A.law H) :
    (∫ w, H w*(A.D i w)^2 ∂A.law) = ∫ w, H w*A.v i w ∂A.law :=
  mark_zero A.μ A.ν i H (A.drop i^2) hh (A.moments i).1
    (hH.mul (A.D_test i).sq).integrable (hH.mul (A.v_test i)).integrable

theorem jump (t : ℝ) (hh : Measurable[known i] H) (hH : Test A.law H) :
    (∫ w, H w*J i t w ∂A.law) = ∫ w, H w*(A.rate*W i t w) ∂A.law := by
  rw [← sub_eq_zero,← integral_sub (hH.mul (J_test A.law i t)).integrable
      (hH.mul ((W_test A.law i t).cmul A.rate)).integrable]
  simp_rw [← mul_sub]
  exact gap_zero A.μ A.rate_pos i t hh (bias A.rate)
    (by unfold Function.uncurry bias elapsed; fun_prop) (fun _ => bias_cancel A.rate_pos)

theorem cross (t : ℝ) (hh : Measurable[known i] H) (hH : Test A.law H) :
    (∫ w, H w*(2*W i t w*J i t w) ∂A.law) =
      ∫ w, H w*(A.rate*(W i t w)^2) ∂A.law := by
  have hw := W_test A.law i t
  rw [← sub_eq_zero,← integral_sub (hH.mul ((hw.cmul 2).mul (J_test A.law i t))).integrable
      (hH.mul (hw.sq.cmul A.rate)).integrable]
  simp_rw [← mul_sub]
  exact gap_zero A.μ A.rate_pos i t hh (mixed A.rate)
    (by unfold Function.uncurry mixed elapsed; fun_prop) (fun _ => mixed_cancel A.rate_pos)

theorem fair (t : ℝ) (hh : Measurable[known i] H) (hH : Test A.law H) :
    ∫ w, H w*A.piece i t w ∂A.law = 0 := by
  have hj := J_test A.law i t
  have hw := W_test A.law i t
  have hm := A.m_test i
  simp_rw [piece,mul_sub]
  rw [integral_sub (hH.mul ((hm.cmul A.rate).mul hw)).integrable
    (hH.mul (hj.mul (A.D_test i))).integrable,sub_eq_zero]
  have h1 := A.paid ((hh.mono (more i) le_rfl).mul (J_meas i t)) (hH.mul hj)
  have h2 := A.jump t (hh.mul (A.m_seen i)) (hH.mul hm)
  calc
    _ = ∫ w, H w*A.m i w*(A.rate*W i t w) ∂A.law := by
      apply integral_congr_ae; filter_upwards with w; ring
    _ = _ := h2.symm
    _ = ∫ w, H w*J i t w*A.m i w ∂A.law := by
      apply integral_congr_ae; filter_upwards with w; ring
    _ = _ := h1.symm
    _ = _ := by apply integral_congr_ae; filter_upwards with w; ring

end Run

#print axioms Run.D_seen
#print axioms Run.m_seen
#print axioms Run.v_seen
#print axioms Run.piece_seen
#print axioms Run.D_test
#print axioms Run.m_test
#print axioms Run.v_test
#print axioms Run.piece_test
#print axioms Run.paid
#print axioms Run.paid_sq
#print axioms Run.jump
#print axioms Run.cross
#print axioms Run.fair
end SixBirdsBH.Replica.Gravitational.TimedDrops
