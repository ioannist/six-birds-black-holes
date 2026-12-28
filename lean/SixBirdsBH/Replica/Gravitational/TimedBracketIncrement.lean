import SixBirdsBH.Replica.Gravitational.TimedCompensation

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

namespace Run

variable (A : Run)

def charge (i : ℕ) (t : ℝ) (w : World) := A.rate*A.v i w*W i t w

theorem charge_test (i : ℕ) (t : ℝ) : Test A.law (A.charge i t) :=
  ((A.v_test i).cmul A.rate).mul (W_test A.law i t)

theorem weighted (i : ℕ) (t : ℝ) {B : World → ℝ} (hb : Measurable[known i] B) (hB : Test A.law B) :
    (∫ w, B w*(A.piece i t w)^2 ∂A.law) = ∫ w, B w*A.charge i t w ∂A.law := by
  let H (w : World) := B w*(A.rate * A.m i w * (2*W i t w*J i t w))
  have hj := J_test A.law i t
  have hw := W_test A.law i t
  have hm := A.m_test i
  have hd := A.D_test i
  have hh : Test A.law H := hB.mul ((hm.cmul A.rate).mul ((hw.cmul 2).mul hj))
  have hh' : Measurable[marked i] H :=
    (hb.mono (more i) le_rfl).mul ((measurable_const.mul ((A.m_seen i).mono (more i) le_rfl)).mul
      ((measurable_const.mul (W_meas i t)).mul (J_meas i t)))
  have hi := A.cross t (hb.mul (measurable_const.mul ((A.m_seen i).pow_const 2)))
    (hB.mul (hm.sq.cmul A.rate))
  have hcross : (∫ w, H w*A.D i w ∂A.law) =
      ∫ w, B w*(A.rate*(A.m i w)^2) * (A.rate*(W i t w)^2) ∂A.law := by
    rw [A.paid hh' hh,← hi]
    apply integral_congr_ae
    filter_upwards with w
    unfold H
    ring
  have he : (∫ w, B w*J i t w*(A.D i w)^2 ∂A.law) =
      ∫ w, B w*A.charge i t w ∂A.law := by
    rw [A.paid_sq ((hb.mono (more i) le_rfl).mul (J_meas i t)) (hB.mul hj)]
    calc
      _ = ∫ w, B w*A.v i w*J i t w ∂A.law := by
        apply integral_congr_ae; filter_upwards with w; ring
      _ = _ := A.jump t (hb.mul (A.v_seen i)) (hB.mul (A.v_test i))
      _ = _ := by apply integral_congr_ae; filter_upwards with w; unfold charge; ring
  calc
    _ = ∫ w, (B w*J i t w*(A.D i w)^2 - H w*A.D i w) +
        B w*(A.rate*(A.m i w)^2) * (A.rate*(W i t w)^2) ∂A.law := by
      apply integral_congr_ae
      filter_upwards with w
      unfold piece H J arrived
      split <;> ring
    _ = _ := by
      rw [integral_add (((hB.mul hj).mul hd.sq).sub (hh.mul hd)).integrable
        ((hB.mul (hm.sq.cmul A.rate)).mul (hw.sq.cmul A.rate)).integrable,
        integral_sub ((hB.mul hj).mul hd.sq).integrable (hh.mul hd).integrable,
        hcross,he,sub_add_cancel]

def changeSq (i : ℕ) (t : ℝ) (w : World) :=
  2*A.upto i t w*A.piece i t w + (A.piece i t w)^2 - A.charge i t w

theorem change_test (i : ℕ) (t : ℝ) : Test A.law (A.changeSq i t) :=
  ((((A.upto_test i t).cmul 2).mul (A.piece_test i t)).add
    (A.piece_test i t).sq).sub (A.charge_test i t)

theorem change_fair (i : ℕ) (t : ℝ) {B : World → ℝ} (hb : Measurable[known i] B) (hB : Test A.law B) :
    (∫ w, B w*A.changeSq i t w ∂A.law) = 0 := by
  have hx := (A.upto_test i t).cmul 2
  have hp := A.piece_test i t
  simp only [changeSq,mul_sub,mul_add]
  rw [integral_sub ((hB.mul (hx.mul hp)).add (hB.mul hp.sq)).integrable
      (hB.mul (A.charge_test i t)).integrable,
    integral_add (hB.mul (hx.mul hp)).integrable (hB.mul hp.sq).integrable, A.weighted i t hb hB]
  have he := A.fair t (hb.mul (measurable_const.mul (A.upto_seen i t))) (hB.mul hx)
  simp only [← mul_assoc] at he ⊢
  rw [he,zero_add,sub_self]

end Run

#print axioms Run.charge_test
#print axioms Run.weighted
#print axioms Run.change_test
#print axioms Run.change_fair
end SixBirdsBH.Replica.Gravitational.TimedDrops
