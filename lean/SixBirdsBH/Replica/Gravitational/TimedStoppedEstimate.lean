import SixBirdsBH.Replica.Gravitational.TimedDeviation

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

namespace Run

variable (A : Run)

def stopPrice (T : ℝ) :=
  Real.exp (8*a*T) * (8*V*T + 2*(HawkingRate.C₁ A.Φ A.Ω)^2*T^2)

def finalPrice (T : ℝ) := A.stopPrice T * (1+16/(9*(coolingHeight a T)^2))

theorem pay_scaled (T B : ℝ) :
    A.pay B (T/A.scale) =
      (B+HawkingRate.C₁ A.Φ A.Ω*T/A.U)*Real.exp (4*a*T) := by
  have := A.scale_pos
  have := A.hU
  unfold pay cost K
  congr 2 <;> field_simp

variable {A} {w : World} {s T : ℝ}

theorem Live.max_price (h : A.Live w) (hs : s ∈ Icc 0 T) :
    |A.halted s w| ≤ A.pay (worst A.M (T/A.scale) w) (T/A.scale) := by
  classical
  by_cases he : w ∈ A.exitBy s
  · rw [halted,if_pos he]
    exact h.endpoint (A.prior (w := w)) ((le_div_iff₀' A.scale_pos).2 (le_trans he.2 hs.2))
  · rw [halted,if_neg he,deviation,A.normalized,← A.correct_time]
    exact h.inside (h.still hs.1 he) (h.timed hs.1) (div_le_div_of_nonneg_right hs.2 A.scale_pos.le)

theorem Live.max_paid (h : A.Live w) (hT : 0 ≤ T) :
    worst A.halted T w ≤ (worst A.M (T/A.scale) w+HawkingRate.C₁ A.Φ A.Ω*T/A.U)*Real.exp (4*a*T) := by
  rw [← A.pay_scaled]
  refine csSup_le ⟨_, mem_image_of_mem _ (show T ∈ Icc 0 T from ⟨hT,le_rfl⟩)⟩ ?_
  rintro _ ⟨t,ht,rfl⟩
  exact h.max_price ht

theorem Live.max_squared (h : A.Live w) (hT : 0 ≤ T) :
    (worst A.halted T w)^2 ≤ Real.exp (8*a*T) *
      (2*(worst A.M (T/A.scale) w)^2 + 2*(HawkingRate.C₁ A.Φ A.Ω*T/A.U)^2) := by
  have hp : Good A.halted T 1 w := fun _ hz => ⟨h.halt_le hz.1,h.right_halted hz.1⟩
  refine (pow_le_pow_left₀ (hp.range hT).1 (h.max_paid hT) 2).trans ?_
  rw [mul_pow, sq (Real.exp _),← Real.exp_add,show 4*a*T+4*a*T=8*a*T by ring,mul_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (worst A.M (T/A.scale) w - HawkingRate.C₁ A.Φ A.Ω*T/A.U)]) (Real.exp_pos _).le

variable (A)

theorem stopped_mean (hT : 0 ≤ T) (hu : 1 ≤ A.U) :
    (∫ w, (worst A.halted T w)^2 ∂A.law) ≤ A.stopPrice T/A.U := by
  have hu' := A.hU
  have hi := A.worst_integrable (div_nonneg hT A.scale_pos.le)
  let d := HawkingRate.C₁ A.Φ A.Ω*T/A.U
  have hv : Integrable (fun w => Real.exp (8*a*T) *
      (2*(worst A.M (T/A.scale) w)^2 + 2*d^2)) A.law :=
    ((hi.const_mul 2).add (integrable_const (2*d^2))).const_mul _
  refine (integral_mono_ae (A.finite_prices hT).2 hv
    (A.live.mono fun _ hw => hw.max_squared hT)).trans ?_
  rw [integral_const_mul,integral_add (hi.const_mul 2) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul,stopPrice,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hd : d^2 ≤ d^2*A.U := le_mul_of_one_le_right (sq_nonneg _) hu
  have he : d^2*A.U = (HawkingRate.C₁ A.Φ A.Ω)^2*T^2/A.U := by
    unfold d
    field_simp
  rw [he] at hd
  have hn := A.noise hT
  simp only [div_eq_mul_inv] at hn hd ⊢
  linarith

end Run

#print axioms Run.pay_scaled
#print axioms Run.Live.max_price
#print axioms Run.Live.max_paid
#print axioms Run.Live.max_squared
#print axioms Run.stopped_mean
end SixBirdsBH.Replica.Gravitational.TimedDrops
