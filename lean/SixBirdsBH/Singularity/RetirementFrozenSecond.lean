import SixBirdsBH.Singularity.RetirementAreaSecond
import SixBirdsBH.Singularity.RetirementMassJet

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1300000

namespace Frozen
variable (p : Frozen)
theorem z_second : Second p.k p.z 0 (-p.k) := Second.slow p.small.1
theorem T_second : Second p.k p.T 0 0 :=
  Second.fast p.small.1 (by linarith [p.small.2])
theorem H_second : Second p.k H 0 0 := by
  simpa only [Real.rpow_neg_one,H] using
    (Second.fast p.small.1 (s:=1) (by linarith [p.small.2]))

theorem A_second : Second p.k p.A 0 0 := by
  simpa [A] using (Second.const (p.M*p.q)).mul p.z_second.square
theorem poly_second : Second p.k p.poly p.B₀ 0 := by
  simpa [poly] using ((Second.const p.B₀).sub
    ((Second.const (p.d₁*p.q)).mul p.T_second)).sub ((Second.const p.d₀).mul p.T_second.square)
theorem D_second : Second p.k p.D 0 0 := by
  simpa [D] using p.z_second.square.square.mul p.poly_second
theorem V_second : Second p.k p.V 0 0 := by
  simpa [V] using ((Second.const ((2*p.M+p.ν)*p.q)).mul p.z_second.square).sub
    ((Second.const p.d₁).mul p.H_second)

theorem HA_second : Second p.k p.HA 0 0 := by
  simpa [HA] using p.H_second.mul p.A_second
theorem HD_second : Second p.k p.HD 0 0 := by
  simpa [HD] using p.H_second.mul p.D_second

theorem X_second : Second p.k p.X 1 0 :=
  Area.second p.HA_second p.HD_second p.both

theorem x_second : Second p.k p.x 0 0 := by
  simpa [x] using p.HA_second.div p.X_second.square (by norm_num)
theorem y_second : Second p.k p.y 0 0 := by
  simpa [y] using p.HD_second.div (p.X_second.square.mul p.X_second) (by norm_num)
theorem J_second : Second p.k p.J 1 0 := by
  simpa [J] using ((Second.const 1).add p.x_second).add ((Second.const 2).mul p.y_second)
theorem W_second : Second p.k p.W 0 0 := by
  simpa [W] using (((Second.const 2).mul p.A_second).div p.X_second zero_lt_one).add
    (((Second.const 3).mul p.D_second).div p.X_second.square (by norm_num))
theorem m_second : Second p.k p.m p.Ms (p.d*p.k) := by
  simpa [m] using (Second.const p.Ms).sub ((Second.const p.d).mul
    (p.z_second.mul (p.X_second.rpow zero_lt_one (-p.k))))
theorem E_second : Second p.k p.E 1 0 := by
  unfold E
  simpa using ((Second.const (p.a/(1+p.k))).mul
    ((p.H_second.mul p.z_second).mul (p.X_second.rpow zero_lt_one (-(1+p.k))))).exp
theorem mass_second : Second p.k p.mass p.μ (p.d*p.k) := by
  have h₀ := (p.m_second.mul p.X_second).mul p.J_second.square
  have h₁ := (p.E_second.mul (((Second.const p.M).mul p.X_second).add p.V_second)).mul p.J_second
  have h₂ := (p.W_second.mul ((Second.const 1).add (p.X_second.mul p.J_second))).div (Second.const 2)
    (by norm_num)
  simpa [mass,μ] using (h₀.add h₁).sub h₂

end Frozen

#print axioms Frozen.z_second
#print axioms Frozen.T_second
#print axioms Frozen.H_second
#print axioms Frozen.A_second
#print axioms Frozen.poly_second
#print axioms Frozen.D_second
#print axioms Frozen.V_second
#print axioms Frozen.HA_second
#print axioms Frozen.HD_second
#print axioms Frozen.X_second
#print axioms Frozen.x_second
#print axioms Frozen.y_second
#print axioms Frozen.J_second
#print axioms Frozen.W_second
#print axioms Frozen.m_second
#print axioms Frozen.E_second
#print axioms Frozen.mass_second
end SixBirdsBH.Singularity.Retirement
