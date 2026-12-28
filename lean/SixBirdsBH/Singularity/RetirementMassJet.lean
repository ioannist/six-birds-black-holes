import SixBirdsBH.Singularity.RetirementFrozen

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Frozen
variable (p : Frozen) {r : ℝ}
theorem x_jet : Jet p.k p.x 0 0 := by
  simpa [x] using p.HA_jet.div p.X_jet.square (by norm_num)
theorem y_jet : Jet p.k p.y 0 0 := by
  simpa [y] using p.HD_jet.div (p.X_jet.square.mul p.X_jet) (by norm_num)
theorem J_jet : Jet p.k p.J 1 0 := by
  simpa [J] using ((Jet.const 1).add p.x_jet).add ((Jet.const 2).mul p.y_jet)
theorem W_jet : Jet p.k p.W 0 0 := by
  simpa [W] using (((Jet.const 2).mul p.A_jet).div p.X_jet zero_lt_one).add
    (((Jet.const 3).mul p.D_jet).div p.X_jet.square (by norm_num))
theorem m_jet : Jet p.k p.m p.Ms (p.d*p.k) := by
  simpa [m] using (Jet.const p.Ms).sub ((Jet.const p.d).mul
    (p.z_jet.mul (p.X_jet.rpow zero_lt_one (-p.k))))
theorem E_jet : Jet p.k p.E 1 0 := by
  unfold E
  simpa using ((Jet.const (p.a/(1+p.k))).mul
    ((p.H_jet.mul p.z_jet).mul (p.X_jet.rpow zero_lt_one (-(1+p.k))))).exp
theorem mass_jet : Jet p.k p.mass p.μ (p.d*p.k) := by
  have h₀ := (p.m_jet.mul p.X_jet).mul p.J_jet.square
  have h₁ := (p.E_jet.mul (((Jet.const p.M).mul p.X_jet).add p.V_jet)).mul p.J_jet
  have h₂ := (p.W_jet.mul ((Jet.const 1).add (p.X_jet.mul p.J_jet))).div (Jet.const 2)
    (by norm_num)
  simpa [mass,μ] using (h₀.add h₁).sub h₂

def density (r : ℝ) := deriv p.mass r
theorem density_limit :
    Tendsto (fun r : ℝ => r^(1+p.k)*p.density r) atTop (𝓝 (p.d*p.k)) := p.mass_jet.rate

theorem tail : ∀ᶠ r in atTop, 0 < p.density r ∧
    p.density r ≤ (2*p.d*p.k)*r^(-1-p.k) := by
  have hk := mul_pos p.deficit p.small.1
  filter_upwards [p.density_limit.eventually
    (Ioo_mem_nhds hk (show p.d*p.k < 2*p.d*p.k by linarith)),eventually_gt_atTop (0:ℝ)]
    with r hh hr
  have hp := Real.rpow_pos_of_pos hr (1+p.k)
  refine ⟨pos_of_mul_pos_right hh.1 hp.le,?_⟩
  rw [show -1-p.k = -(1+p.k) by ring,Real.rpow_neg hr.le,← div_eq_mul_inv]
  exact (le_div_iff₀ hp).mpr ((mul_comm _ _).le.trans hh.2.le)

end Frozen

#print axioms Frozen.x_jet
#print axioms Frozen.y_jet
#print axioms Frozen.J_jet
#print axioms Frozen.W_jet
#print axioms Frozen.m_jet
#print axioms Frozen.E_jet
#print axioms Frozen.mass_jet
#print axioms Frozen.density_limit
#print axioms Frozen.tail
end SixBirdsBH.Singularity.Retirement
