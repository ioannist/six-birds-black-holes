import SixBirdsBH.Replica.Gravitational.ControlledMMModes
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ControlledMM
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open SixBirdsBH.Closure.NativeEvolution
open scoped Matrix Matrix.Norms.L2Operator Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1500000
variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

def g := (Real.sqrt 2)⁻¹
def h (ω : ℝ) := Real.sqrt 3 * (ω-2) * g

theorem g_sq : g*g = 1/2 := by rw [g,← mul_inv,← sq,Real.sq_sqrt (by norm_num)]; norm_num

theorem expand (ω : ℝ) : ω*g = 2*g + (Real.sqrt 3)⁻¹ * h ω := by
  have e : Real.sqrt 3 ≠ 0 := by positivity
  unfold h
  field_simp
  ring

theorem polynomials (a b c d : ℝ) :
    (∫ x in (1:ℝ)..3, a+b*x+c*x^2+d*x^3) = 2*a+4*b+26/3*c+20*d := by
  have ht : Continuous (fun x : ℝ => a+b*x+c*x^2+d*x^3) := by fun_prop
  have hh (x : ℝ) : HasDerivAt
      (fun y => a*y+b*(y^2/2)+c*(y^3/3)+d*(y^4/4))
      (a+b*x+c*x^2+d*x^3) x := by
    have e := hasDerivAt_id' x
    convert (((e.const_mul a).add (((e.pow 2).div_const 2).const_mul b)).add
      (((e.pow 3).div_const 3).const_mul c)).add (((e.pow 4).div_const 4).const_mul d) using 1
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hh x) (ht.intervalIntegrable _ _)]
  ring

theorem packet_moments :
    (∫ _ω in (1:ℝ)..3, g*g) = 1 ∧
    (∫ ω in (1:ℝ)..3, ω*(g*g)) = 2 ∧
    (∫ ω in (1:ℝ)..3, ω^2*(g*g)) = 13/3 ∧
    (∫ ω in (1:ℝ)..3, h ω*g) = 0 ∧
    (∫ ω in (1:ℝ)..3, h ω*h ω) = 1 ∧
    (∫ ω in (1:ℝ)..3, ω*(h ω*h ω)) = 2 := by
  have ha (ω : ℝ) : h ω*g = Real.sqrt 3*(ω-2)/2 := by
    rw [h,mul_assoc _ g g,g_sq]; ring
  have hb (ω : ℝ) : h ω*h ω = 3*(ω-2)^2/2 := by
    rw [h,mul_mul_mul_comm,g_sq,← sq,mul_pow,Real.sq_sqrt (by norm_num)]; ring
  simp_rw [g_sq,ha,hb]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · convert polynomials (1/2) 0 0 0 using 1 <;> first | ring1 | congr 1; funext; ring
  · convert polynomials 0 (1/2) 0 0 using 1 <;> first | ring1 | congr 1; funext; ring
  · convert polynomials 0 0 (1/2) 0 using 1 <;> first | ring1 | congr 1; funext; ring
  · convert polynomials (-Real.sqrt 3) (Real.sqrt 3/2) 0 0 using 1 <;> first | ring1 | congr 1; funext; ring
  · convert polynomials 6 (-6) (3/2) 0 using 1 <;> first | ring1 | congr 1; funext; ring
  · convert polynomials 0 6 (-6) (3/2) using 1 <;> first | ring1 | congr 1; funext; ring

#print axioms g
#print axioms h
#print axioms g_sq
#print axioms expand
#print axioms polynomials
#print axioms packet_moments
end SixBirdsBH.Replica.Gravitational.ControlledMM
