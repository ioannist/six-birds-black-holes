import SixBirdsBH.Singularity.RetirementClock

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Clock
variable (p : Clock)
open Real
variable {u : ℝ}

def pad := p.u₁+p.L
def intercept := 1+E 1
theorem int_pos : 0 < intercept := by
  unfold intercept
  linarith [E_range 1]

theorem affine (hu : p.pad ≤ u) : p.base u = intercept + p.L⁻¹*(u-p.pad) := by
  unfold pad at hu
  have hh : 1 ≤ p.s u := (one_le_div p.scale).mpr (by linarith)
  rw [base,E_late hh,intercept,s,pad]
  have h := p.scale
  field_simp
  <;> ring

theorem q_zero : Tendsto p.q atTop (𝓝 0) := by
  have hb : Tendsto p.base atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_ge_atTop p.pad,
      eventually_ge_atTop (p.pad+p.L*(a-intercept))] with x hx h
    rw [p.affine hx,← div_eq_inv_mul]
    exact sub_le_iff_le_add'.mp ((le_div_iff₀ p.scale).mpr (by linarith))
  exact (tendsto_rpow_neg_atTop p.power).comp hb

theorem retained (hL : (1+1/p.L)^(-p.σ) ≥ (1:ℝ)/2) (hu : u ≤ p.u₂) :
    1/2 ≤ p.q u := by
  refine le_trans hL (rpow_le_rpow_of_nonpos (p.pos u) ?_ (neg_nonpos.mpr p.power.le))
  unfold base
  apply add_le_add_right
  rcases le_or_gt (p.s u) 0 with h|h
  · rw [E_before h]
    exact div_nonneg zero_le_one p.scale.le
  refine le_trans (E_small h.le) (div_le_div_of_nonneg_right ?_ p.scale.le)
  unfold u₁
  unfold u₂ at hu
  linarith
end Clock

#print axioms Clock.int_pos
#print axioms Clock.affine
#print axioms Clock.q_zero
#print axioms Clock.retained
end SixBirdsBH.Singularity.Retirement
