import SixBirdsBH.Replica.Gravitational.ThermalMarkGamma

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open Probability
variable {x y u h s a b d : ℝ}

def diag (u h y x : ℝ) := max (u+y) (h+x)
def factors (u h y x t : ℝ) :=
  let A := (u+y)/2
  halfLine (t-A+h) * halfLine (t-A-h) * halfLine (t+A+x) * halfLine (t+A-x)

theorem four_roots (u h y x t : ℝ) :
    2 * diag u h y x ≤
      |t-(u+y)/2+h| + |t-(u+y)/2-h| + |t+(u+y)/2+x| + |t+(u+y)/2-x| := by
  let A := (u+y)/2
  have ha := neg_le_abs (t-A+h)
  have hb := neg_le_abs (t-A-h)
  have hc := le_abs_self (t+A+x)
  have hd := le_abs_self (t+A-x)
  have he := le_abs_self (t-A+h)
  have hf := neg_le_abs (t+A-x)
  unfold diag
  rcases le_total (u+y) (h+x) with h₁|h₁
  · rw [max_eq_right h₁];unfold A at *;linarith
  · rw [max_eq_left h₁];unfold A at *;linarith

theorem factors_bound (u h y x t : ℝ) :
    ‖factors u h y x t‖ ≤ (2*π)^2 * exp (-π*diag u h y x) := by
  let A := (u+y)/2
  let a := t-A+h
  let b := t-A-h
  let c := t+A+x
  let d := t+A-x
  have h₀ : 2*diag u h y x ≤ |a| + |b| + |c| + |d| := four_roots u h y x t
  change ‖halfLine a * halfLine b * halfLine c * halfLine d‖ ≤ _
  refine le_of_sq_le_sq ?_ (by positivity)
  simp only [norm_mul,mul_pow]
  calc
    _ ≤ (2*π*exp (-π*|a|)) * (2*π*exp (-π*|b|)) *
          (2*π*exp (-π*|c|)) * (2*π*exp (-π*|d|)) := by gcongr <;> apply half_bound
    _ = ((2*π)^2)^2 * exp (-π*(|a| +|b| +|c| +|d|)) := by
      simp only [mul_add,exp_add]
      ring
    _ ≤ ((2*π)^2)^2 * exp (-π*diag u h y x)^2 := by
      rw [sq (exp _),← exp_add]
      gcongr; nlinarith [mul_le_mul_of_nonneg_left h₀ pi_pos.le]
    _ = _ := by ring

def density (b t : ℝ) := ((t-b)^2+1)⁻¹
theorem cauchy (b : ℝ) : Integrable (density b) ∧ ∫ t : ℝ, density b t = π := by
  have he : density b = (fun t => π * cauchyPDFReal b 1 t) := by
    funext t
    rw [density,cauchyPDFReal_def,NNReal.coe_one,one_pow,mul_one,
      ← mul_assoc,mul_inv_cancel₀ pi_pos.ne',one_mul]
  rw [he]
  refine ⟨(integrable_cauchyPDFReal b).const_mul _,?_⟩
  rw [integral_const_mul,integral_cauchyPDFReal b one_ne_zero,mul_one]

theorem pair_bound (ha : 2 ≤ a) (b t : ℝ) :
    ‖ratio 2 (t+b) * ratio a (t-b)‖ ≤ (density (-b) t + density b t)/2 := by
  have hi := quotient (a := 2) le_rfl (t+b)
  have hj := quotient ha (t-b)
  rw [norm_mul,density,density,sub_neg_eq_add]
  nlinarith [sq_nonneg (‖ratio 2 (t+b)‖ - ‖ratio a (t-b)‖)]

#print axioms diag
#print axioms factors
#print axioms four_roots
#print axioms factors_bound
#print axioms density
#print axioms cauchy
#print axioms pair_bound
end SixBirdsBH.Replica.Gravitational.ThermalMark
