import SixBirdsBH.Singularity.RetirementAdvance

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

open Real
def clampDate (x : ℝ) := x-E (x-1)
def Clamps (Q : ℝ → ℝ) (level : ℝ) :=
  Monotone Q ∧ (∀ x ≤ 1, Q x = x) ∧ (∀ x ≥ 2, Q x = level)

theorem clamp_shape : Clamps clampDate (2-E 1) ∧ 0 < 2-E 1 := by
  have hd (x : ℝ) : HasDerivAt clampDate (1-smoothTransition (x-1)) x := by
    simpa only [one_mul,mul_one] using (hasDerivAt_id' x).sub
      ((E_deriv (x-1)).comp x ((hasDerivAt_id' x).sub_const 1))
  refine ⟨⟨monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    (fun x => by rw [(hd x).deriv]; exact sub_nonneg.mpr (smoothTransition.le_one _)),
    fun x hx => ?_,fun x hx => ?_⟩,by linarith [E_small zero_le_one]⟩
  · rw [clampDate,E_before (by linarith : x-1 ≤ 0),sub_zero]
  · rw [clampDate,E_late (by linarith : 1 ≤ x-1)]
    ring

open MatchedHistoryCoframeAndStock
namespace Frozen
open Real
variable (p : Frozen) {r v b τ : ℝ}
variable {Q : ℝ → ℝ}
def held (Q : ℝ → ℝ) (r τ : ℝ) := r^p.α * Q (τ/r^p.α)
def oldB (Q : ℝ → ℝ) (b τ : ℝ) := exp (-(∫ x in Ioi b, p.f x (p.held Q x τ)))

theorem held_large (hQ : Clamps Q p.q) (hr : 0 < r)
    {d : ℝ} (hd : d ≤ r^p.α) (ht : d ≤ τ) : d ≤ p.held Q r τ := by
  have hp := rpow_pos_of_pos hr p.α
  rw [held,← div_le_iff₀' hp]
  exact ((hQ.2.1 _ ((div_le_one hp).mpr hd)).symm.le.trans
    (hQ.1 (div_le_div_of_nonneg_right ht hp.le)))

theorem old_bound (hQ : Clamps Q p.q) :
    ∀ᶠ b in atTop, ∀ᶠ τ in atTop, p.oldB Q b τ ≤ 1 := by
  obtain ⟨d,hd⟩ := eventually_atTop.mp (p.quad_pos.and (eventually_ge_atTop (0:ℝ)))
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop p.α_range.1).eventually_ge_atTop d] with b hb hh
  filter_upwards [eventually_ge_atTop d] with τ ht
  rw [oldB,exp_le_one_iff,neg_nonpos]
  apply setIntegral_nonneg measurableSet_Ioi
  intro r hr
  have he := p.held_large hQ (hb.trans hr)
    (hh.trans (rpow_le_rpow hb.le hr.le p.α_range.1.le)) ht
  exact (p.f_pos (hb.trans hr) (hd _ he).2 (hd _ he).1).le
end Frozen

#print axioms clamp_shape
#print axioms Frozen.held_large
#print axioms Frozen.old_bound
end SixBirdsBH.Singularity.Retirement
