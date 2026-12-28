import SixBirdsBH.Replica.Gravitational.ThermalWindowHartleHawking

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

def cg := √(Real.log 3/2)
theorem cg_pos : 0 < cg := Real.sqrt_pos_of_pos
  (div_pos (Real.log_pos (by norm_num)) (by norm_num))

theorem smear : cg^2 = ∫ ω in (1:ℝ)..3, (1/√2)^2/ω := by
  rw [thermal_bath_profile_cg_sq,cg,Real.sq_sqrt]
  exact (div_pos (Real.log_pos (by norm_num)) (by norm_num)).le

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Actual form pairing, annihilation bound, and conservation on
the propagated source graph. The bath starts in its vacuum. -/
structure Work {f : Flow H} (m : Meter f) where
  A : ℝ → f.vac → H
  form : ℝ → f.vac → ℝ
  body : ℝ → f.vac → ℝ
  pair : ∀ t x, form t x = 2 * (⟪f.B (f.U t x), A t x⟫_ℂ).re
  field : ∀ t x, ‖A t x‖ ≤ cg * ‖m.energy t x‖
  total : ∀ t x, body t x + m.heat t x + f.η * form t x = body 0 x

namespace Work
variable {f : Flow H} {m : Meter f} (w : Work m)
omit [CompleteSpace H] in
theorem dominate (t : ℝ) (x : f.vac) (hx : ‖x‖ = 1) :
    |f.η * w.form t x| ≤ 2 * |f.η| * cg * √(m.heat t x) := by
  have hn := f.contract (f.U t x)
  rw [(f.U t).norm_map,show ‖(x:H)‖ = 1 from hx] at hn
  have hi := (Complex.abs_re_le_norm ⟪f.B (f.U t x), w.A t x⟫_ℂ).trans
    (norm_inner_le_norm _ _)
  have he := hi.trans (mul_le_mul hn (w.field t x) (norm_nonneg _) zero_le_one)
  rw [one_mul] at he
  rw [Meter.heat,Real.sqrt_sq (norm_nonneg _),w.pair,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith [mul_le_mul_of_nonneg_left he (abs_nonneg f.η)]
end Work

#print axioms cg
#print axioms cg_pos
#print axioms smear
#print axioms Work
#print axioms Work.dominate
end SixBirdsBH.Replica.Gravitational.ThermalWindow
