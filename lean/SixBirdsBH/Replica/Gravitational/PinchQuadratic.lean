import SixBirdsBH.Replica.CanonicalQHalfAngleHeat
import SixBirdsBH.Replica.Gravitational.BohrMehlerSchur

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open AddCircle
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

theorem cast_prod (f : ℕ → ℝ) {a : ℂ} (ha : HasProd (fun j => (f j : ℂ)) a) :
    a = ((∏' j, f j : ℝ) : ℂ) := by
  have hh : HasProd f a.re := by
    have hc := (Complex.continuous_re.tendsto a).comp ha
    simpa only [HasProd,Function.comp_def,← Complex.ofReal_prod,Complex.ofReal_re] using hc
  rw [hh.tprod_eq]
  exact ha.unique (hh.map Complex.ofRealHom Complex.continuous_ofReal)

theorem unit_pair (x : CanonicalHalfAngle) : fourier (-1) x * fourier 1 x = 1 := by
  rw [← fourier_add,neg_add_cancel,fourier_zero]

theorem quadratic (u a b : ℝ) (z z' w w' : ℂ)
    (hz : z*z'=1) (hw : w*w'=1)
    (ha : (a:ℂ) = (z+z')/2) (hb : (b:ℂ) = (w+w')/2) :
    (1-u*z*w)*(1-u*z*w')*((1-u*z'*w)*(1-u*z'*w')) =
      (bohrMehlerDenomFactor u a b : ℂ) := by
  have h₁ : z ≠ 0 := left_ne_zero_of_mul_eq_one hz
  have h₂ : w ≠ 0 := left_ne_zero_of_mul_eq_one hw
  unfold bohrMehlerDenomFactor
  push_cast
  rw [ha,hb,← inv_eq_of_mul_eq_one_right hz,← inv_eq_of_mul_eq_one_right hw]
  field_simp
  ring

#print axioms cast_prod
#print axioms unit_pair
#print axioms quadratic
end SixBirdsBH.Replica.Gravitational.Pinch
