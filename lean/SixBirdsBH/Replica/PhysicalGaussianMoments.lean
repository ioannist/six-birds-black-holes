import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! Scalar moment formula used by the finite Gaussian source. It holds
also for a zero variance, as required for an absent coupling bank. -/
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal

namespace SixBirdsBH.Replica

private def centralGaussianMGF (v x : ℝ) : ℝ := Real.exp (v * x^2 / 2)

private theorem central_gaussian_mgf_deriv (v : ℝ) :
    deriv (centralGaussianMGF v) = fun x => x * (centralGaussianMGF v x * v) := by
  funext x
  have h : HasDerivAt (centralGaussianMGF v) (Real.exp (v * x^2 / 2) * (v * (2 * x) / 2)) x := by
    simpa [centralGaussianMGF, Pi.pow_apply] using ((((hasDerivAt_id x).pow 2).const_mul v).div_const 2).exp
  rw [h.deriv]
  unfold centralGaussianMGF
  ring

private theorem central_gaussian_mgf_recurrence (v : ℝ) (n : ℕ) :
    iteratedDeriv (n+2) (centralGaussianMGF v) 0 =
      (n+1 : ℝ) * v * iteratedDeriv n (centralGaussianMGF v) 0 := by
  rw [iteratedDeriv_succ', central_gaussian_mgf_deriv,
    iteratedDeriv_fun_mul (f := fun x : ℝ => x) (g := fun x => centralGaussianMGF v x * v)]
  · simp only [iteratedDeriv_fun_id_zero]
    rw [Finset.sum_eq_single 1]
    · simp [Nat.choose_one_right]
      ring
    · intro i _ hi
      simp [hi]
    · simp
  · fun_prop
  · unfold centralGaussianMGF
    fun_prop

private theorem central_gaussian_mgf_even (v : ℝ) (k : ℕ) :
    iteratedDeriv (2*k) (centralGaussianMGF v) 0 = (Nat.doubleFactorial (2*k-1) : ℝ) * v^k := by
  induction k with
  | zero => simp [centralGaussianMGF]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega, central_gaussian_mgf_recurrence, ih,
      show 2*k+2-1 = 2*k+1 by omega, Nat.doubleFactorial_add_one, Nat.cast_mul, pow_succ]
    push_cast
    ring

private theorem central_gaussian_mgf_odd (v : ℝ) (k : ℕ) :
    iteratedDeriv (2*k+1) (centralGaussianMGF v) 0 = 0 := by
  induction k with
  | zero => simp [iteratedDeriv_succ', central_gaussian_mgf_deriv]
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, central_gaussian_mgf_recurrence, ih, mul_zero]

private theorem centered_gaussian_moment_eq_derivative (v : ℝ≥0) (k : ℕ) :
    (∫ x : ℝ, x^k ∂gaussianReal 0 v) = iteratedDeriv k (centralGaussianMGF v) 0 := by
  have ht : 0 ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by simp
  change (∫ x : ℝ, (id^k) x ∂gaussianReal 0 v) = _
  rw [← iteratedDeriv_mgf_zero ht k, mgf_id_gaussianReal]
  simp only [zero_mul, zero_add]
  rfl

theorem centered_gaussian_even_moment (v : ℝ≥0) (k : ℕ) :
    (∫ x : ℝ, x^(2*k) ∂gaussianReal 0 v) = (Nat.doubleFactorial (2*k-1) : ℝ) * (v : ℝ)^k := by
  rw [centered_gaussian_moment_eq_derivative, central_gaussian_mgf_even]

theorem centered_gaussian_odd_moment (v : ℝ≥0) (k : ℕ) :
    (∫ x : ℝ, x^(2*k+1) ∂gaussianReal 0 v) = 0 := by
  rw [centered_gaussian_moment_eq_derivative, central_gaussian_mgf_odd]

theorem centered_gaussian_moment_recurrence (v : ℝ≥0) (k : ℕ) :
    (∫ x : ℝ, x^(k+2) ∂gaussianReal 0 v) = (k+1 : ℝ) * (v : ℝ) *
      (∫ x : ℝ, x^k ∂gaussianReal 0 v) := by
  rw [centered_gaussian_moment_eq_derivative, centered_gaussian_moment_eq_derivative, central_gaussian_mgf_recurrence]

theorem centered_gaussian_moment_nonneg (v : ℝ≥0) (k : ℕ) :
    0 ≤ ∫ x : ℝ, x^k ∂gaussianReal 0 v := by
  rcases Nat.even_or_odd k with ⟨j,h⟩ | ⟨j,h⟩
  · rw [show k = 2*j by omega, centered_gaussian_even_moment]
    positivity
  · rw [show k = 2*j+1 by omega, centered_gaussian_odd_moment]

theorem centered_gaussian_power_integrable (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ => x^k) (gaussianReal 0 v) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := id) (by simp) k

/-- This scalar comparison uses the same standard Gaussians and
coefficients as the actual matrix sum. -/
theorem centered_gaussian_pi_sum_even_moment {I : Type*} [Fintype I] (σ : I → ℝ) (k : ℕ) :
    (∫ g : I → ℝ, (∑ i, σ i * g i)^(2*k) ∂Measure.pi (fun _ => gaussianReal 0 1)) =
      (Nat.doubleFactorial (2*k-1) : ℝ) * (∑ i, (σ i)^2)^k := by
  let μ : Measure (I → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
  let X (i : I) (g : I → ℝ) := σ i * g i
  have hXi (i : I) : Measurable (X i) := (measurable_pi_apply i).const_mul _
  have hI : iIndepFun X μ := iIndepFun_pi (X := fun i x => σ i * x) (fun _ => by fun_prop)
  have hmap (i : I) : μ.map (X i) = gaussianReal 0 ⟨(σ i)^2, sq_nonneg _⟩ := by
    change μ.map ((fun x : ℝ => σ i * x) ∘ fun g => g i) = _
    have hc : Measurable (fun x : ℝ => σ i * x) := measurable_id.const_mul _
    rw [← Measure.map_map hc (measurable_pi_apply i), (measurePreserving_eval _ i).map_eq,
      gaussianReal_map_const_mul, mul_zero, mul_one]
  let Y (g : I → ℝ) := ∑ i, X i g
  have hY : Y = ∑ i, X i := by ext g; simp [Y, Finset.sum_apply]
  have hm : mgf Y μ = centralGaussianMGF (∑ i, (σ i)^2) := by
    funext t
    rw [hY, hI.mgf_sum hXi]
    simp_rw [fun i => mgf_gaussianReal (hmap i) t]
    simp only [zero_mul, zero_add, NNReal.coe_mk]
    rw [← Real.exp_sum, centralGaussianMGF, ← Finset.sum_div, ← Finset.sum_mul]
  have ht : 0 ∈ interior (integrableExpSet Y μ) := by
    have hset : integrableExpSet Y μ = Set.univ := by
      ext t
      change Integrable (fun g => Real.exp (t * Y g)) μ ↔ _
      rw [← mgf_pos_iff, hm]
      simp [centralGaussianMGF, Real.exp_pos]
    simp [hset]
  change (∫ g : I → ℝ, (Y^(2*k)) g ∂μ) = _
  rw [← iteratedDeriv_mgf_zero ht, hm, central_gaussian_mgf_even]

#print axioms centered_gaussian_even_moment
#print axioms centered_gaussian_odd_moment
#print axioms centered_gaussian_moment_recurrence
#print axioms centered_gaussian_moment_nonneg
#print axioms centered_gaussian_power_integrable
#print axioms centered_gaussian_pi_sum_even_moment

end SixBirdsBH.Replica
