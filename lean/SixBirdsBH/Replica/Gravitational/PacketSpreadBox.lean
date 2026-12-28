import SixBirdsBH.Replica.Gravitational.PacketSpreadWhole

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.PacketSpread
open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
set_option maxHeartbeats 1300000

open CanonicalPacketFrame CanonicalPacketTilt BohrThermalEmissionContinuumReturn

structure Gas where
  q : ℝ
  M : ℕ
  h0 : 0 < q
  h1 : q < 1
  hm : 0 < M

namespace Gas

variable (d : Gas) (j : Fin 8)

abbrev law := nativeWallLaw d.q d.M
abbrev X := observed (M := d.M) d.q j
def avg := ∫ x, d.X j x ∂d.law
def spread := var d.law (d.X j)

instance : IsProbabilityMeasure d.law := native_wall_probability d.h0 d.h1 d.hm

theorem continuous_X : Continuous (d.X j) := native_cont _ _ _
theorem nonneg_X (x) : 0 ≤ d.X j x :=
  Finset.sum_nonneg fun _ _ => (test_range _ _ _).1

theorem cont_int {F : ℝ → ℝ} (h : Continuous F) :
    Integrable (fun x => F (d.X j x)) d.law :=
  native_integrable d.h0 d.h1 d.hm (h.comp (d.continuous_X j))

theorem avg_nn : 0 ≤ d.avg j := integral_nonneg (d.nonneg_X j)

theorem spread_le : d.spread j ≤ bound * d.avg j :=
  native_variance d.h0 d.h1 d.hm j

theorem raw {t : ℝ} (ht : |t| * bound ≤ 1) :
    (∫ x, Real.exp (t * d.X j x) ∂d.law) ≤ Real.exp (t*d.avg j + t^2*d.spread j) := by
  have he (x) : Real.exp (t*d.X j x) =
      Real.exp (t*d.avg j) * Real.exp (t*centered d.law (d.X j) x) := by
    rw [← Real.exp_add,centered,avg]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (native_spread d.h0 d.h1 d.hm j ht) (Real.exp_pos _).le

theorem radius_mul : radius * bound ≤ 1 := by
  simpa only [one_mul,abs_of_pos radius_pos] using radius_ok (s := 1) (by simp)

theorem negative :
    (∫ x, Real.exp (-(radius/2) * d.X j x) ∂d.law) ≤ Real.exp (-(radius/4)*d.avg j) := by
  have hr := radius_pos
  refine (d.raw j ?_).trans (Real.exp_le_exp.mpr ?_)
  · rw [abs_neg,abs_of_pos (by positivity)]
    nlinarith [radius_mul]
  · have hs := mul_le_mul_of_nonneg_left (d.spread_le j) (sq_nonneg radius)
    have ht := mul_le_mul_of_nonneg_right radius_mul (mul_nonneg hr.le (d.avg_nn j))
    linarith

theorem positive :
    (∫ x, Real.exp (radius * d.X j x) ∂d.law) ≤ Real.exp (2*radius*d.avg j) := by
  refine (d.raw j (by rw [abs_of_pos radius_pos]; exact radius_mul)).trans
    (Real.exp_le_exp.mpr ?_)
  have hs := mul_le_mul_of_nonneg_left (d.spread_le j) (sq_nonneg radius)
  have ht := mul_le_mul_of_nonneg_right radius_mul (mul_nonneg radius_pos.le (d.avg_nn j))
  linarith

end Gas

#print axioms Gas.continuous_X
#print axioms Gas.nonneg_X
#print axioms Gas.cont_int
#print axioms Gas.avg_nn
#print axioms Gas.spread_le
#print axioms Gas.raw
#print axioms Gas.negative
#print axioms Gas.positive
end SixBirdsBH.Replica.Gravitational.PacketSpread
