import SixBirdsBH.Singularity.RetirementFixedClockChoice
import SixBirdsBH.Singularity.RetirementChanging

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1300000

open SixBirdsBH.Closure.Smoothness.NarrowStation
namespace Wide
open Real
variable {b K a r : ℝ} {w : Clock} {p : Frozen}

theorem slower (p : Frozen) : ∃ a K : ℝ, 0 < a ∧ a < p.k ∧ MaxSlope K ∧ K*a ≤ 1/4 := by
  obtain ⟨K,hK⟩ := max_slope
  have hp : 0 < K := zero_lt_one.trans_le hK.1
  refine ⟨min (p.k/2) (1/4/K),K,lt_min (half_pos p.small.1) (by positivity),
    (min_le_left _ _).trans_lt (half_lt_self p.small.1),hK,?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hp).mp (min_le_right _ _)

theorem weight_rate (hb : 0 < b) (hr : b ≤ r) (a : ℝ) :
    HasDerivAt (W b a) (W b a r*(a*(cut (r/b)/r))) r := by
  have hc : Continuous fun s : ℝ => cut (s/b)/max b s :=
    (Readout.cut_cont.comp (continuous_id.div_const b)).div (continuous_const.max continuous_id)
      fun s => ne_of_gt (hb.trans_le (le_max_left b s))
  have hd := ((primitive hc b r).const_mul a).exp
  rw [max_eq_right hr] at hd
  exact hd

theorem sat_charge (hK : MaxSlope K) {x : ℝ} (hx : 0 < x) :
    0 < sat x ∧ deriv sat x*x ≤ K*sat x := by
  rcases le_or_gt x 1 with h|h
  · have he : x ≤ sat x := le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr h) (smoothTransition.nonneg _))
    exact ⟨hx.trans_le he,mul_le_mul ((le_abs_self _).trans (hK.2 x)) he hx.le
      (zero_le_one.trans hK.1)⟩
  have hf : sat =ᶠ[𝓝 x] fun _ => 1 := (eventually_gt_nhds h).mono fun _ hz => right hz.le
  rw [hf.deriv_eq,deriv_const',right h.le,zero_mul,mul_one]
  exact ⟨zero_lt_one,zero_le_one.trans hK.1⟩

theorem taper_rate (hK : MaxSlope K) (hk : K*a ≤ 1/4) (ha : 0 ≤ a)
    (hb : 0 < b) (hr : b ≤ r) (w : Clock) (u : ℝ) :
    let S := share b a w u
    0 < S r ∧ DifferentiableAt ℝ S r ∧ 0 ≤ deriv S r ∧ r*deriv S r ≤ S r/4 := by
  intro S
  let x := w.q u*W b a r
  have hx : 0 < x := mul_pos (w.q_pos u) (W_pos _ _ _)
  have he := (sat_deriv x).comp r ((weight_rate hb hr a).const_mul (w.q u))
  have hj : 0 < r := hb.trans_le hr
  have hd : HasDerivAt S (deriv sat x*(w.q u*(W b a r*(a*(cut (r/b)/r))))) r := he
  have hform : r*deriv S r = deriv sat x*x*a*cut (r/b) := by
    rw [hd.deriv]
    dsimp only [x]
    field_simp
  have hh := sat_charge hK hx
  have hp := mul_nonneg (mul_nonneg (Shield.slope hx) hx.le) ha
  refine ⟨hh.1,hd.differentiableAt,?_,?_⟩
  · apply (mul_nonneg_iff_of_pos_left hj).mp
    rw [hform]
    exact mul_nonneg hp (cut_range _).1
  rw [hform]
  refine (mul_le_of_le_one_right hp (cut_range _).2).trans
    ((mul_le_mul_of_nonneg_right hh.2 ha).trans ?_)
  change K*sat x*a ≤ sat x/4
  linarith [mul_le_mul_of_nonneg_left hk hh.1.le]

end Wide

#print axioms Wide.slower
#print axioms Wide.weight_rate
#print axioms Wide.sat_charge
#print axioms Wide.taper_rate
end SixBirdsBH.Singularity.Retirement
