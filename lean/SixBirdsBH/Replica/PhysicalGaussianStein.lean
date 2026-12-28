import SixBirdsBH.Replica.PhysicalGaussianMoments
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-! Polynomial integration by parts on the original Gaussian marginal.
The moment recurrence pays the boundary term directly. -/
noncomputable section
open Polynomial MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SixBirdsBH.Replica

theorem gaussian_polynomial_integrable (v : ℝ≥0) (p : ℝ[X]) :
    Integrable (fun x : ℝ => p.eval x) (gaussianReal 0 v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial n a => simpa only [eval_monomial] using (centered_gaussian_power_integrable v n).const_mul a

/-- Stein's identity for every polynomial, including the zero-variance
marginal. It follows degree by degree from the exact Gaussian moments. -/
theorem centered_gaussian_polynomial_stein (v : ℝ≥0) (p : ℝ[X]) :
    (∫ x : ℝ, (X*p).eval x ∂gaussianReal 0 v) =
      (v : ℝ) * (∫ x : ℝ, p.derivative.eval x ∂gaussianReal 0 v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [mul_add, derivative_add, eval_add]
    rw [integral_add (gaussian_polynomial_integrable v (X*p))
      (gaussian_polynomial_integrable v (X*q)),
      integral_add (gaussian_polynomial_integrable v p.derivative)
        (gaussian_polynomial_integrable v q.derivative), hp, hq, mul_add]
  | monomial k a =>
    cases k with
    | zero =>
      simp only [eval_mul, eval_X, eval_monomial, pow_zero, mul_one, derivative_monomial,
        Nat.cast_zero, mul_zero, monomial_zero_right, eval_zero, integral_zero]
      rw [integral_mul_const]
      rw [show (∫ x : ℝ, x ∂gaussianReal 0 v) = 0 by simpa using centered_gaussian_odd_moment v 0,
        zero_mul]
    | succ k =>
      simp only [eval_mul, eval_X, eval_monomial, derivative_monomial, Nat.succ_sub_one]
      calc
        _ = a * (∫ x : ℝ, x^(k+2) ∂gaussianReal 0 v) := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with x
          rw [pow_succ']
          ring
        _ = _ := by
          rw [centered_gaussian_moment_recurrence, integral_const_mul, Nat.cast_succ]
          ring

private def realHermite (n : ℕ) : ℝ[X] := (hermite n).map (Int.castRingHom ℝ)

private theorem real_hermite_succ (n : ℕ) :
    realHermite (n+1) = X * realHermite n - (realHermite n).derivative := by
  simp [realHermite, derivative_map]

private theorem real_hermite_derivative (n : ℕ) :
    (realHermite (n+1)).derivative = C (n+1 : ℝ) * realHermite n := by
  induction n with
  | zero => simp [realHermite]
  | succ n ih =>
    rw [real_hermite_succ, derivative_sub, derivative_mul, derivative_X, one_mul, ih,
      derivative_mul, derivative_C, zero_mul, zero_add]
    calc
      _ = realHermite (n+1) + C (n+1 : ℝ) * (X * realHermite n - (realHermite n).derivative) := by ring
      _ = (C 1 + C (n+1 : ℝ)) * realHermite (n+1) := by
        rw [← real_hermite_succ, add_mul, C_1, one_mul]
      _ = _ := by rw [← C_add, Nat.cast_succ]; congr 2; ring

theorem standard_gaussian_hermite_adjoint (n : ℕ) (p : ℝ[X]) :
    (∫ x : ℝ, ((realHermite (n+1))*p).eval x ∂gaussianReal 0 1) =
      (∫ x : ℝ, (realHermite n * p.derivative).eval x ∂gaussianReal 0 1) := by
  rw [real_hermite_succ, sub_mul, mul_assoc]
  simp only [eval_sub]
  rw [integral_sub (gaussian_polynomial_integrable 1 _) (gaussian_polynomial_integrable 1 _),
    centered_gaussian_polynomial_stein, NNReal.coe_one, one_mul, derivative_mul]
  simp only [eval_add]
  rw [integral_add (gaussian_polynomial_integrable 1 _) (gaussian_polynomial_integrable 1 _)]
  exact add_sub_cancel_left _ _

theorem standard_gaussian_hermite_orthogonal (n m : ℕ) :
    (∫ x : ℝ, (realHermite n * realHermite m).eval x ∂gaussianReal 0 1) =
      if n = m then (n.factorial : ℝ) else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [realHermite]
    | succ m =>
      rw [mul_comm, standard_gaussian_hermite_adjoint]
      simp [realHermite]
  | succ n ih =>
    rw [standard_gaussian_hermite_adjoint]
    cases m with
    | zero => simp [realHermite]
    | succ m =>
      rw [real_hermite_derivative, show realHermite n * (C (m+1 : ℝ) * realHermite m) =
        C (m+1 : ℝ) * (realHermite n * realHermite m) by ring]
      simp only [eval_mul, eval_C]
      rw [integral_const_mul]
      simp_rw [← eval_mul, ih]
      by_cases h : n=m
      · subst m
        simp [Nat.factorial_succ]
      · simp [h]

private def hermiteSequence : Polynomial.Sequence ℝ where
  elems' := realHermite
  degree_eq' n := by
    rw [realHermite, degree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℝ) from Int.cast_injective),
      degree_hermite]

private def realHermiteBasis : Module.Basis ℕ ℝ ℝ[X] :=
  hermiteSequence.basis fun n => by
    change IsUnit ((realHermite n).leadingCoeff)
    rw [realHermite, leadingCoeff_map_of_injective (show Function.Injective (Int.castRingHom ℝ) from Int.cast_injective),
      leadingCoeff_hermite, map_one]
    exact isUnit_one

private theorem eval_hermite_expansion (p : ℝ[X]) :
    (∑ n ∈ (realHermiteBasis.repr p).support, C (realHermiteBasis.repr p n) * realHermite n) = p := by
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_C_mul, realHermiteBasis,
    Polynomial.Sequence.basis_eq_self, hermiteSequence] using realHermiteBasis.linearCombination_repr p

private def gaussianPolynomialEnergy (p : ℝ[X]) : ℝ[X] := X * p.derivative - p.derivative.derivative

private theorem energy_hermite (n : ℕ) : gaussianPolynomialEnergy (realHermite n) =
    C (n : ℝ) * realHermite n := by
  cases n with
  | zero => simp [gaussianPolynomialEnergy, realHermite]
  | succ n =>
    rw [gaussianPolynomialEnergy, real_hermite_derivative, derivative_mul, derivative_C, zero_mul,
      zero_add, ← mul_assoc, mul_comm X (C _), mul_assoc, ← mul_sub, ← real_hermite_succ]
    rw [Nat.cast_succ]

private theorem energy_sum (s : Finset ℕ) (c : ℕ → ℝ) :
    gaussianPolynomialEnergy (∑ n ∈ s, C (c n) * realHermite n) =
      ∑ n ∈ s, C ((n : ℝ) * c n) * realHermite n := by
  simp only [gaussianPolynomialEnergy, derivative_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  simp only [derivative_mul, derivative_C, zero_mul, zero_add]
  have h := energy_hermite n
  unfold gaussianPolynomialEnergy at h
  calc
    _ = C (c n) * (X * (realHermite n).derivative - (realHermite n).derivative.derivative) := by ring
    _ = _ := by rw [h, C_mul]; ring

private theorem polynomial_dirichlet_identity (p : ℝ[X]) :
    (∫ x : ℝ, (p * gaussianPolynomialEnergy p).eval x ∂gaussianReal 0 1) =
      (∫ x : ℝ, (p.derivative * p.derivative).eval x ∂gaussianReal 0 1) := by
  rw [gaussianPolynomialEnergy, mul_sub, ← mul_assoc, mul_comm p X, mul_assoc]
  simp only [eval_sub]
  rw [integral_sub (gaussian_polynomial_integrable 1 _) (gaussian_polynomial_integrable 1 _),
    centered_gaussian_polynomial_stein, NNReal.coe_one, one_mul, derivative_mul]
  simp only [eval_add]
  rw [integral_add (gaussian_polynomial_integrable 1 _) (gaussian_polynomial_integrable 1 _), add_sub_cancel_right]

private theorem gaussian_hermite_pair_sum (s : Finset ℕ) (c d : ℕ → ℝ) :
    (∫ x : ℝ, ((∑ i ∈ s, C (c i) * realHermite i) *
      (∑ i ∈ s, C (d i) * realHermite i)).eval x ∂gaussianReal 0 1) =
      ∑ i ∈ s, c i * d i * (i.factorial : ℝ) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, eval_finset_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum s
    (fun j _ => gaussian_polynomial_integrable 1 _))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finset_sum _ (fun j _ => gaussian_polynomial_integrable 1 _)]
  calc
    _ = ∑ j ∈ s, c i * d j * (if i=j then (i.factorial : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show (C (c i) * realHermite i) * (C (d j) * realHermite j) =
        C (c i * d j) * (realHermite i * realHermite j) by rw [C_mul]; ring]
      rw [show (fun x : ℝ => (C (c i * d j) * (realHermite i * realHermite j)).eval x) =
        (fun x : ℝ => (c i * d j) * (realHermite i * realHermite j).eval x) by simp]
      rw [integral_const_mul, standard_gaussian_hermite_orthogonal]
    _ = _ := by simp [mul_ite, Finset.sum_ite_eq',hi]

theorem standard_gaussian_polynomial_poincare_centered (p : ℝ[X])
    (h : (∫ x : ℝ, p.eval x ∂gaussianReal 0 1) = 0) :
    (∫ x : ℝ, (p*p).eval x ∂gaussianReal 0 1) ≤
      (∫ x : ℝ, (p.derivative*p.derivative).eval x ∂gaussianReal 0 1) := by
  classical
  let c := realHermiteBasis.repr p
  let s := c.support
  have hp : (∑ n ∈ s, C (c n) * realHermite n) = p := eval_hermite_expansion p
  have h0 : c 0 = 0 := by
    by_contra hc
    have hs : 0 ∈ s := Finsupp.mem_support_iff.mpr hc
    rw [← hp] at h
    simp only [eval_finset_sum] at h
    have hmean (i : ℕ) : (∫ x : ℝ, (C (c i) * realHermite i).eval x ∂gaussianReal 0 1) =
        if i=0 then c i else 0 := by
      have h := standard_gaussian_hermite_orthogonal i 0
      have hzero : realHermite 0 = 1 := by simp [realHermite]
      rw [hzero, mul_one] at h
      simp only [eval_mul, eval_C]
      rw [integral_const_mul, h]
      split <;> simp_all
    rw [integral_finset_sum _ (fun i _ => gaussian_polynomial_integrable 1 _)] at h
    simp only [hmean, Finset.sum_ite_eq', hs, if_true] at h
    exact hc h
  rw [← polynomial_dirichlet_identity, ← hp, energy_sum, gaussian_hermite_pair_sum, gaussian_hermite_pair_sum]
  apply Finset.sum_le_sum
  intro n _
  by_cases hn : n=0
  · subst n
    simp [h0]
  · have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    calc
      c n * c n * (n.factorial : ℝ) ≤
          (n : ℝ) * (c n * c n * (n.factorial : ℝ)) := by
        nth_rw 1 [← one_mul (c n * c n * (n.factorial : ℝ))]
        exact mul_le_mul_of_nonneg_right hn' (mul_nonneg (mul_self_nonneg _) (by positivity))
      _ = _ := by ring

theorem standard_gaussian_polynomial_poincare (p : ℝ[X]) :
    (∫ x : ℝ, (p.eval x - ∫ y : ℝ, p.eval y ∂gaussianReal 0 1)^2 ∂gaussianReal 0 1) ≤
      ∫ x : ℝ, (p.derivative.eval x)^2 ∂gaussianReal 0 1 := by
  let c := ∫ y : ℝ, p.eval y ∂gaussianReal 0 1
  let q := p - C c
  have h : (∫ x : ℝ, q.eval x ∂gaussianReal 0 1) = 0 := by
    change (∫ x : ℝ, (p - C c).eval x ∂gaussianReal 0 1) = 0
    simp only [eval_sub]
    rw [integral_sub (gaussian_polynomial_integrable 1 _) (gaussian_polynomial_integrable 1 _)]
    simp [c]
  simpa only [q, c, eval_mul, eval_sub, eval_C, derivative_sub, derivative_C, sub_zero, pow_two]
    using standard_gaussian_polynomial_poincare_centered q h

def gaussianHermiteTensor {I : Type*} [Fintype I] (a : I → ℕ) (x : I → ℝ) : ℝ :=
  ∏ i, (realHermite (a i)).eval (x i)

theorem gaussian_hermite_tensor_orthogonal {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I → ℕ) :
    (∫ x, gaussianHermiteTensor a x * gaussianHermiteTensor b x
      ∂Measure.pi (fun _ : I => gaussianReal 0 1)) =
      if a=b then ∏ i, ((a i).factorial : ℝ) else 0 := by
  classical
  simp_rw [gaussianHermiteTensor, ← Finset.prod_mul_distrib, ← eval_mul]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => (realHermite (a i) * realHermite (b i)).eval x)]
  simp_rw [standard_gaussian_hermite_orthogonal]
  by_cases h : a=b
  · subst b
    simp
  · rw [if_neg h]
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! h'
      exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem gaussian_hermite_tensor_mean {I : Type*} [Fintype I] [DecidableEq I] (a : I → ℕ) :
    (∫ x, gaussianHermiteTensor a x ∂Measure.pi (fun _ : I => gaussianReal 0 1)) =
      if a=(fun _ => 0) then 1 else 0 := by
  have h := gaussian_hermite_tensor_orthogonal a (fun _ => 0)
  have hunit (x : I → ℝ) : gaussianHermiteTensor (fun _ => 0) x = 1 := by
    simp [gaussianHermiteTensor, realHermite]
  simp_rw [hunit, mul_one] at h
  rw [h]
  split
  · rename_i h
    subst a
    simp
  · simp

/-- Coordinate derivative of a tensor Hermite basis function. All other
coordinates retain their own ordinary one-variable polynomial. -/
def gaussianHermiteTensorDerivative {I : Type*} [Fintype I] [DecidableEq I]
    (j : I) (a : I → ℕ) (x : I → ℝ) : ℝ :=
  ∏ i, (if i=j then (realHermite (a i)).derivative else realHermite (a i)).eval (x i)

private theorem gaussian_hermite_derivative_pair (n m : ℕ) :
    (∫ x : ℝ, ((realHermite n).derivative * (realHermite m).derivative).eval x ∂gaussianReal 0 1) =
      if n=m then (n : ℝ) * n.factorial else 0 := by
  rcases n with _ | n <;> rcases m with _ | m
  · simp [realHermite]
  · simp [realHermite]
  · simp [realHermite]
  · rw [real_hermite_derivative, real_hermite_derivative,
      show C (n+1 : ℝ) * realHermite n * (C (m+1 : ℝ) * realHermite m) =
        C ((n+1 : ℝ) * (m+1 : ℝ)) * (realHermite n * realHermite m) by rw [C_mul]; ring]
    simp only [eval_mul, eval_C]
    rw [integral_const_mul]
    simp_rw [← eval_mul, standard_gaussian_hermite_orthogonal]
    by_cases h : n=m
    · subst m
      simp [Nat.factorial_succ]
      ring
    · simp [h]

theorem gaussian_hermite_tensor_derivative_orthogonal {I : Type*} [Fintype I] [DecidableEq I]
    (j : I) (a b : I → ℕ) :
    (∫ x, gaussianHermiteTensorDerivative j a x * gaussianHermiteTensorDerivative j b x
      ∂Measure.pi (fun _ : I => gaussianReal 0 1)) =
      if a=b then (a j : ℝ) * ∏ i, ((a i).factorial : ℝ) else 0 := by
  classical
  simp_rw [gaussianHermiteTensorDerivative, ← Finset.prod_mul_distrib, ← eval_mul]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) =>
    ((if i=j then (realHermite (a i)).derivative else realHermite (a i)) *
      (if i=j then (realHermite (b i)).derivative else realHermite (b i))).eval x)]
  have H (i : I) :
      (∫ x : ℝ, ((if i=j then (realHermite (a i)).derivative else realHermite (a i)) *
        (if i=j then (realHermite (b i)).derivative else realHermite (b i))).eval x ∂gaussianReal 0 1) =
          if a i=b i then (if i=j then (a i : ℝ) else 1) * (a i).factorial else 0 := by
    by_cases h : i=j
    · simp only [h, if_true]
      exact gaussian_hermite_derivative_pair (a j) (b j)
    · simp only [h, if_false, one_mul]
      exact standard_gaussian_hermite_orthogonal (a i) (b i)
  simp_rw [H]
  by_cases h : a=b
  · subst b
    simp only [if_true, Finset.prod_mul_distrib]
    rw [Fintype.prod_eq_single j (fun i hi => if_neg hi), if_pos rfl]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! h'
      exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem gaussian_tensor_product_integrable {I : Type*} [Fintype I]
    (p q : I → ℝ[X]) :
    Integrable (fun x : I → ℝ => (∏ i, (p i).eval (x i)) * ∏ i, (q i).eval (x i))
      (Measure.pi (fun _ : I => gaussianReal 0 1)) := by
  simp_rw [← Finset.prod_mul_distrib, ← eval_mul]
  exact Integrable.fintype_prod (f := fun i x => (p i * q i).eval x)
    (fun i => gaussian_polynomial_integrable 1 (p i * q i))

private theorem orthogonal_square_integral {X J : Type*} [MeasurableSpace X] [DecidableEq J]
    (μ : Measure X) (s : Finset J) (c w : J → ℝ) (F : J → X → ℝ)
    (hi : ∀ a b, Integrable (fun x => F a x * F b x) μ)
    (ho : ∀ a b, (∫ x, F a x * F b x ∂μ) = if a=b then w a else 0) :
    (∫ x, (∑ a ∈ s, c a * F a x)^2 ∂μ) = ∑ a ∈ s, (c a)^2 * w a := by
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  have hr (a b : J) (x : X) : c a * F a x * (c b * F b x) =
      (c a * c b) * (F a x * F b x) := by ring
  simp_rw [hr]
  rw [integral_finset_sum _ (fun a _ => integrable_finset_sum s
    (fun b _ => (hi a b).const_mul (c a * c b)))]
  apply Finset.sum_congr rfl
  intro a ha
  rw [integral_finset_sum _ (fun b _ => (hi a b).const_mul (c a * c b))]
  simp_rw [integral_const_mul, ho, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, if_pos ha]

/-- The finite-dimensional Gaussian Poincaré bound on a centered tensor
Hermite expansion. Each coordinate uses its original standard Gaussian
marginal. The only omitted coefficient is the constant tensor. -/
theorem gaussian_hermite_tensor_poincare {I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset (I → ℕ)) (c : (I → ℕ) → ℝ) (h0 : c (fun _ => 0) = 0) :
    (∫ x, (∑ a ∈ s, c a * gaussianHermiteTensor a x)^2
      ∂Measure.pi (fun _ : I => gaussianReal 0 1)) ≤
      ∑ j : I, ∫ x, (∑ a ∈ s, c a * gaussianHermiteTensorDerivative j a x)^2
        ∂Measure.pi (fun _ : I => gaussianReal 0 1) := by
  classical
  let μ := Measure.pi (fun _ : I => gaussianReal 0 1)
  let w (a : I → ℕ) : ℝ := ∏ i, ((a i).factorial : ℝ)
  have hL : (∫ x, (∑ a ∈ s, c a * gaussianHermiteTensor a x)^2 ∂μ) =
      ∑ a ∈ s, (c a)^2 * w a :=
    orthogonal_square_integral μ s c w gaussianHermiteTensor
      (fun a b => gaussian_tensor_product_integrable _ _) gaussian_hermite_tensor_orthogonal
  have hR (j : I) : (∫ x, (∑ a ∈ s, c a * gaussianHermiteTensorDerivative j a x)^2 ∂μ) =
      ∑ a ∈ s, (c a)^2 * ((a j : ℝ) * w a) :=
    orthogonal_square_integral μ s c (fun a => (a j : ℝ) * w a) (gaussianHermiteTensorDerivative j)
      (fun a b => gaussian_tensor_product_integrable _ _) (gaussian_hermite_tensor_derivative_orthogonal j)
  change (∫ x, (∑ a ∈ s, c a * gaussianHermiteTensor a x)^2 ∂μ) ≤
    ∑ j : I, ∫ x, (∑ a ∈ s, c a * gaussianHermiteTensorDerivative j a x)^2 ∂μ
  simp_rw [hL,hR]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : a = fun _ => 0
  · subst a
    simp [h0]
  · obtain ⟨j,hj⟩ : ∃ j, a j ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    have hnonneg (i) : 0 ≤ (c a)^2 * ((a i : ℝ) * w a) := by dsimp [w]; positivity
    have hdeg : (1 : ℝ) ≤ a j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
    calc
      _ ≤ (c a)^2 * ((a j : ℝ) * w a) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact (one_mul (w a)).symm.le.trans (mul_le_mul_of_nonneg_right hdeg (by dsimp [w]; positivity))
      _ ≤ _ := Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ j)

private def hermiteInVariable {I : Type*} (i : I) (n : ℕ) : MvPolynomial I ℝ :=
  Polynomial.aeval (MvPolynomial.X i) (realHermite n)

private def hermiteMvTensor {I : Type*} [Fintype I] (a : I → ℕ) : MvPolynomial I ℝ :=
  ∏ i, hermiteInVariable i (a i)

private theorem eval_aeval_variable {I : Type*} (x : I → ℝ) (i : I) (p : ℝ[X]) :
    MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X i) p) = p.eval (x i) := by
  change MvPolynomial.aeval x (Polynomial.aeval (MvPolynomial.X i) p) = _
  rw [← Polynomial.aeval_algHom_apply (MvPolynomial.aeval x), MvPolynomial.aeval_X,
    Polynomial.aeval_def]
  rfl

private theorem eval_hermiteMvTensor {I : Type*} [Fintype I] (a : I → ℕ) (x : I → ℝ) :
    MvPolynomial.eval x (hermiteMvTensor a) = gaussianHermiteTensor a x := by
  simp [hermiteMvTensor, hermiteInVariable, gaussianHermiteTensor, eval_aeval_variable]

private theorem eval_derivative_hermiteMvTensor {I : Type*} [Fintype I] [DecidableEq I]
    (j : I) (a : I → ℕ) (x : I → ℝ) :
    MvPolynomial.eval x (MvPolynomial.pderiv j (hermiteMvTensor a)) =
      gaussianHermiteTensorDerivative j a x := by
  have hzero (s : Finset I) (hs : j ∉ s) :
      MvPolynomial.pderiv j (∏ i ∈ s, hermiteInVariable i (a i)) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have hji : i ≠ j := by
        intro h
        exact hs (h ▸ Finset.mem_insert_self _ _)
      rw [Finset.prod_insert hi, MvPolynomial.pderiv_mul, ih (fun h => hs (Finset.mem_insert_of_mem h))]
      simp [hermiteInVariable, MvPolynomial.pderiv_X_of_ne hji]
  unfold hermiteMvTensor gaussianHermiteTensorDerivative
  rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ j),
    Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ j), MvPolynomial.pderiv_mul]
  have hrest := hzero (Finset.univ.erase j) (Finset.notMem_erase j Finset.univ)
  rw [Finset.erase_eq] at hrest
  rw [hrest, mul_zero, add_zero]
  simp only [hermiteInVariable, Derivation.map_aeval, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one,
    map_mul, map_prod, eval_aeval_variable, if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [if_neg (by simpa using (Finset.mem_sdiff.mp hi).2)]

private theorem hermiteMvTensor_span {I : Type*} [Fintype I] [DecidableEq I]
    (p : MvPolynomial I ℝ) : p ∈ Submodule.span ℝ (Set.range hermiteMvTensor) := by
  let W := Submodule.span ℝ (Set.range (@hermiteMvTensor I _))
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => exact W.add_mem hp hq
  | monomial d z =>
    let c (i : I) := realHermiteBasis.repr (Polynomial.X ^ d i)
    have hX (i : I) : (MvPolynomial.X i : MvPolynomial I ℝ) ^ d i =
        ∑ n ∈ (c i).support, MvPolynomial.C (c i n) * hermiteInVariable i n := by
      have h := congrArg (Polynomial.aeval (MvPolynomial.X i : MvPolynomial I ℝ))
        (eval_hermite_expansion (Polynomial.X ^ d i))
      simpa only [c, map_sum, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
        MvPolynomial.algebraMap_eq, hermiteInVariable] using h.symm
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    have hprod : ∏ i ∈ d.support, (MvPolynomial.X i : MvPolynomial I ℝ)^d i =
        ∏ i, (MvPolynomial.X i : MvPolynomial I ℝ)^d i := by
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ hi
      simp [Finsupp.notMem_support_iff.mp hi]
    rw [hprod]
    simp_rw [hX]
    rw [Finset.prod_univ_sum, Finset.mul_sum]
    apply W.sum_mem
    intro a _
    rw [Finset.prod_mul_distrib, ← map_prod, ← mul_assoc, ← map_mul]
    rw [← MvPolynomial.smul_eq_C_mul]
    change (z * ∏ i, c i (a i)) • hermiteMvTensor a ∈ W
    exact W.smul_mem _ (Submodule.subset_span (Set.mem_range_self a))

theorem gaussian_mv_polynomial_poincare_centered {I : Type*} [Fintype I] [DecidableEq I]
    (p : MvPolynomial I ℝ)
    (h : (∫ x, MvPolynomial.eval x p ∂Measure.pi (fun _ : I => gaussianReal 0 1)) = 0) :
    (∫ x, (MvPolynomial.eval x p)^2 ∂Measure.pi (fun _ : I => gaussianReal 0 1)) ≤
      ∑ j : I, ∫ x, (MvPolynomial.eval x (MvPolynomial.pderiv j p))^2
        ∂Measure.pi (fun _ : I => gaussianReal 0 1) := by
  classical
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hermiteMvTensor_span p)
  have hp : (∑ a ∈ c.support, MvPolynomial.C (c a) * hermiteMvTensor a) = p := by
    simpa only [Finsupp.sum, MvPolynomial.smul_eq_C_mul] using hc
  have hm (x : I → ℝ) : MvPolynomial.eval x p =
      ∑ a ∈ c.support, c a * gaussianHermiteTensor a x := by
    rw [← hp]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_hermiteMvTensor]
  have hdiff (j : I) (x : I → ℝ) : MvPolynomial.eval x (MvPolynomial.pderiv j p) =
      ∑ a ∈ c.support, c a * gaussianHermiteTensorDerivative j a x := by
    rw [← hp]
    simp only [map_sum, MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C, eval_derivative_hermiteMvTensor]
  have h0 : c (fun _ => 0) = 0 := by
    by_contra hn
    have hmem : (fun _ => 0) ∈ c.support := Finsupp.mem_support_iff.mpr hn
    simp_rw [hm] at h
    have hi (a : I → ℕ) : Integrable (fun x => c a * gaussianHermiteTensor a x)
        (Measure.pi (fun _ : I => gaussianReal 0 1)) := by
      apply Integrable.const_mul
      exact Integrable.fintype_prod (f := fun i x => (realHermite (a i)).eval x)
        (fun i => gaussian_polynomial_integrable 1 (realHermite (a i)))
    rw [integral_finset_sum _ (fun a _ => hi a)] at h
    simp_rw [integral_const_mul, gaussian_hermite_tensor_mean, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', if_pos hmem] at h
    exact hn h
  simpa only [hm, hdiff] using
    gaussian_hermite_tensor_poincare c.support c h0

theorem gaussian_mv_polynomial_integrable {I : Type*} [Fintype I] [DecidableEq I]
    (p : MvPolynomial I ℝ) :
    Integrable (fun x => MvPolynomial.eval x p) (Measure.pi (fun _ : I => gaussianReal 0 1)) := by
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hermiteMvTensor_span p)
  have hp : (∑ a ∈ c.support, MvPolynomial.C (c a) * hermiteMvTensor a) = p := by
    simpa only [Finsupp.sum, MvPolynomial.smul_eq_C_mul] using hc
  rw [← hp]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_hermiteMvTensor]
  apply integrable_finset_sum
  intro a _
  apply Integrable.const_mul
  exact Integrable.fintype_prod (f := fun i x => (realHermite (a i)).eval x)
    (fun i => gaussian_polynomial_integrable 1 (realHermite (a i)))

theorem gaussian_mv_polynomial_poincare {I : Type*} [Fintype I] [DecidableEq I]
    (p : MvPolynomial I ℝ) :
    let μ := Measure.pi (fun _ : I => gaussianReal 0 1)
    (∫ x, (MvPolynomial.eval x p - ∫ y, MvPolynomial.eval y p ∂μ)^2 ∂μ) ≤
      ∑ j : I, ∫ x, (MvPolynomial.eval x (MvPolynomial.pderiv j p))^2 ∂μ := by
  let μ := Measure.pi (fun _ : I => gaussianReal 0 1)
  let c := ∫ y, MvPolynomial.eval y p ∂μ
  let q := p - MvPolynomial.C c
  have h : (∫ x, MvPolynomial.eval x q ∂μ) = 0 := by
    simp only [q, map_sub, MvPolynomial.eval_C]
    rw [integral_sub (gaussian_mv_polynomial_integrable p) (integrable_const c)]
    simpa only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
      c, μ] using sub_self c
  simpa only [q,c, map_sub, MvPolynomial.eval_C, MvPolynomial.pderiv_C, sub_zero]
    using gaussian_mv_polynomial_poincare_centered q h

#print axioms centered_gaussian_polynomial_stein
#print axioms standard_gaussian_hermite_adjoint
#print axioms standard_gaussian_hermite_orthogonal
#print axioms standard_gaussian_polynomial_poincare_centered
#print axioms standard_gaussian_polynomial_poincare
#print axioms gaussian_hermite_tensor_orthogonal
#print axioms gaussian_hermite_tensor_mean
#print axioms gaussian_hermite_tensor_derivative_orthogonal
#print axioms gaussian_hermite_tensor_poincare
#print axioms gaussian_mv_polynomial_poincare_centered
#print axioms gaussian_mv_polynomial_poincare

end SixBirdsBH.Replica
