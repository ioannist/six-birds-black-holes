import SixBirdsBH.Replica.Gravitational.ThermalMarkContour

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

def kernel (a u h y x t : ℝ) :=
  factors u h y x t * (ratio 2 (t+(u-y)/2) * ratio a (t-(u-y)/2))
def Racah (a u h y x φ : ℝ) :=
  Complex.exp ((φ:ℂ)*Complex.I) * ((∫ t, kernel a u h y x t) / (2*(π:ℂ)))

theorem regular {z : ℂ} (hz : 0 < z.re) : ContinuousAt Complex.Gamma z := by
  apply Complex.continuousAt_Gamma
  intro n hn
  rw [hn,Complex.neg_re,Complex.natCast_re] at hz
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem half_cont : Continuous halfLine := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let f (t : ℝ) := 1/2+(t:ℂ)*Complex.I
  exact (regular (show 0 < (f x).re by simp [f])).comp (by fun_prop : ContinuousAt f x)

theorem ratio_cont (ha : 2 ≤ a) : Continuous (ratio a) := by
  let z (x : ℝ) := (a:ℂ)-1/2+(x:ℂ)*Complex.I
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hi : 0 < (conj (z x)).re := by simp [z];linarith
  have hj : 0 < (z x+1).re := by simp [z];linarith
  have h₁ : ContinuousAt (fun t => Complex.Gamma (conj (z t))) x :=
    (regular hi).comp (f := fun t => conj (z t)) (x := x) (by unfold z; fun_prop)
  have h₂ : ContinuousAt (fun t => Complex.Gamma (z t+1)) x :=
    (regular hj).comp (f := fun t => z t+1) (x := x) (by unfold z; fun_prop)
  exact h₁.div h₂ (Complex.Gamma_ne_zero_of_re_pos (s := z x+1) hj)

/-- Full exponent without a polynomial loss. Keep both denominators
and integrate the two translated Cauchy kernels. -/
theorem whole (ha : 2 ≤ a) (u h y x φ : ℝ) :
    Integrable (kernel a u h y x) ∧
    ‖Racah a u h y x φ‖ ≤ 2*π^2*exp (-π*diag u h y x) := by
  let b := (u-y)/2
  let c := (2*π)^2 * exp (-π*diag u h y x)
  let maj := fun t => c*((density (-b) t + density b t)/2)
  have hc : Continuous (kernel a u h y x) := by
    have h₀ := half_cont
    have h₁ := ratio_cont ha
    have h₂ := ratio_cont (a := 2) le_rfl
    unfold kernel factors
    dsimp only
    fun_prop
  have hi : Integrable maj :=
    (((cauchy (-b)).1.add (cauchy b).1).div_const 2).const_mul c
  have he : ∀ᵐ t : ℝ, ‖kernel a u h y x t‖ ≤ maj t := by
    refine Eventually.of_forall fun t => ?_
    rw [kernel,norm_mul]
    exact mul_le_mul (factors_bound _ _ _ _ _) (pair_bound ha b t) (norm_nonneg _) (by positivity)
  have hh := norm_integral_le_of_norm_le hi he
  refine ⟨hi.mono' hc.aestronglyMeasurable he,?_⟩
  unfold maj at hh
  rw [integral_const_mul,integral_div,integral_add (cauchy (-b)).1 (cauchy b).1,
    (cauchy (-b)).2,(cauchy b).2] at hh
  rw [Racah,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_div,norm_mul,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,div_le_iff₀ (by positivity)]
  exact hh.trans (le_of_eq (by unfold c; ring))

#print axioms kernel
#print axioms Racah
#print axioms regular
#print axioms half_cont
#print axioms ratio_cont
#print axioms whole
end SixBirdsBH.Replica.Gravitational.ThermalMark
