import SixBirdsBH.Replica.Gravitational.PinchDenominator

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open Set AddCircle SourceLimit BohrThermalEmissionContinuumReturn
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩
variable {l : ℝ} (h : 0 < l)

include h in
theorem numerator (r : ℝ) :
    let q := canonicalHeatQ l
    canonicalComplexQPochhammer q ((r : ℂ)^2) =
      ((∏' n : ℕ, (1-r^2*q^n) : ℝ) : ℂ) := by
  intro q
  have h₀ : 0 ≤ q := (Real.exp_pos _).le
  have h₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  apply cast_prod
  exact (canonical_complex_q_multipliable h₀ h₁ ((r : ℂ)^2)).hasProd.congr_fun
    (by intro j;push_cast;rfl)

theorem kernel (x y : CanonicalHalfAngle) :
    canonicalQCircleMehler l ((canonicalHeatQ l)^2) x y =
      (bohrMehlerKernel l (coord h x).val (coord h y).val : ℂ) := by
  simp only [canonicalQCircleMehler,canonicalQCircleGenerator,bohrMehlerKernel,
    Complex.ofReal_div,numerator h,← denom h]
  simp only [div_eq_mul_inv,mul_inv,mul_assoc]

#print axioms numerator
#print axioms kernel
end SixBirdsBH.Replica.Gravitational.Pinch
