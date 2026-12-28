import SixBirdsBH.Singularity.RetirementFrozenDate

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Frozen
variable (p : Frozen) {r : ℝ}
theorem seed_mass (hr : 0 < r) (hb : Area.At (p.HA r) (p.HD r) (p.X r)) :
    p.m r = p.Ms-p.d*(p.s r)^(-p.k) := by
  rw [m,z,s,Real.mul_rpow hr.le (zero_le_one.trans hb.1)]

theorem seed_lapse (hr : 0 < r) (hb : Area.At (p.HA r) (p.HD r) (p.X r)) :
    p.E r = (Real.exp (-p.a*(p.s r)^(-1-p.k)/(1+p.k)))⁻¹ := by
  rw [E,← Real.exp_neg]
  congr 1
  have he : r^(-1-p.k) = H r*p.z r := by
    rw [sub_eq_add_neg,Real.rpow_add hr,Real.rpow_neg_one]
    rfl
  rw [s,Real.mul_rpow hr.le (zero_le_one.trans hb.1),he,show -1-p.k = -(1+p.k) by ring]
  ring

theorem cancel (hb : Area.At (p.HA r) (p.HD r) (p.X r)) :
    p.X r*p.J r = 1+H r*p.W r := by
  have hx := zero_lt_one.trans_le hb.1
  calc
    _ = p.X r+(p.HA r/p.X r+2*p.HD r/p.X r^2) := by
      unfold J x y
      field_simp
      <;> ring
    _ = 1+H r*p.W r := by
      conv_lhs => lhs; rw [hb.2]
      unfold HA HD W
      ring

/-- Literal advanced Weyl equation (1801) on the frozen time surface. -/
def compact (r : ℝ) :=
  (p.s r/r)^2*((1-2*(p.Ms-p.d*(p.s r)^(-p.k))/p.s r)*p.J r^2 +
    2*(Real.exp (-p.a*(p.s r)^(-1-p.k)/(1+p.k)))⁻¹*
      (-p.M/p.s r+p.vW r/p.s r^2)*p.J r)

theorem measured (hr : 0 < r) (hb : Area.At (p.HA r) (p.HD r) (p.X r)) :
    p.mass r = r/2*(1-p.compact r) := by
  obtain ⟨_,_,hv⟩ := p.normalize hr
  have hx := zero_lt_one.trans_le hb.1
  have he : r*(p.X r*p.J r-1) = p.W r := by
    rw [p.cancel hb,H,add_sub_cancel_left,mul_inv_cancel_left₀ hr.ne']
  rw [compact,← p.seed_mass hr hb,← p.seed_lapse hr hb,hv,mass,← he,s]
  field_simp
  <;> ring

end Frozen

#print axioms Frozen.seed_mass
#print axioms Frozen.seed_lapse
#print axioms Frozen.cancel
#print axioms Frozen.measured
end SixBirdsBH.Singularity.Retirement
