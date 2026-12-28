import SixBirdsBH.Replica.Gravitational.PinchQuadratic
import SixBirdsBH.Replica.Gravitational.PinchCircle

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open Set AddCircle SourceLimit BohrThermalEmissionContinuumReturn
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩
variable {l : ℝ} (h : 0 < l)

theorem radius_quotient (x : CanonicalHalfAngle) :
    (((coord h x).val / bohrRawRadius l : ℝ) : ℂ) = (fourier (-1) x + fourier 1 x)/2 := by
  have hp : (0 : ℝ) < Real.sqrt (1-canonicalHeatQ l) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hz : (Real.sqrt (1-canonicalHeatQ l) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Complex.ofReal_div,coord_cast,canonicalQBankCoordinate,canonicalCircleQPosition,bohrRawRadius]
  push_cast
  field_simp
  ring

theorem denom (x y : CanonicalHalfAngle) (r : ℝ) :
    let q := canonicalHeatQ l
    let a := (coord h x).val / bohrRawRadius l
    let b := (coord h y).val / bohrRawRadius l
    let P (i j : ℤ) := canonicalComplexQPochhammer q ((r : ℂ)*fourier i x*fourier j y)
    (P (-1) (-1) * P (-1) 1) * (P 1 (-1) * P 1 1) =
      ((∏' j : ℕ, bohrMehlerDenomFactor (r*q^j) a b : ℝ) : ℂ) := by
  intro q a b P
  have h₀ : 0 ≤ q := (Real.exp_pos _).le
  have h₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hc (i j : ℤ) : HasProd (fun n : ℕ =>
      1-(r:ℂ)*fourier i x*fourier j y*(q:ℂ)^n) (P i j) :=
    (canonical_complex_q_multipliable h₀ h₁ _).hasProd
  apply cast_prod
  have hpr := ((hc (-1) (-1)).mul (hc (-1) 1)).mul ((hc 1 (-1)).mul (hc 1 1))
  refine hpr.congr_fun (fun n => ?_)
  dsimp only
  rw [← quadratic (r*q^n) a b _ _ _ _ (unit_pair x) (unit_pair y)
    (radius_quotient h x) (radius_quotient h y)]
  push_cast
  ring

#print axioms radius_quotient
#print axioms denom
end SixBirdsBH.Replica.Gravitational.Pinch
