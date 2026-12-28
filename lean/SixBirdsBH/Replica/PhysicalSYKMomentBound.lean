import SixBirdsBH.Replica.PhysicalSYKSource
import SixBirdsBH.Replica.PhysicalGaussianMoments
import Mathlib.MeasureTheory.Integral.Pi

/-! The even-moment upper bound uses the normalized physical trace.
The comparison scalar sum carries the same coefficients and the same
Gaussian product measure. -/
noncomputable section
open Matrix Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal

namespace SixBirdsBH.Replica

private def orderedProduct {I R : Type*} [Monoid R] (f : I → R) {k : ℕ} (w : Fin k → I) : R :=
  (List.ofFn (f ∘ w)).prod

private theorem sum_pow_orderedProduct {I R : Type*} [Fintype I] [Semiring R] (f : I → R) (k : ℕ) :
    (∑ i, f i)^k = ∑ w : Fin k → I, orderedProduct f w := by
  induction k with
  | zero =>
    letI : Unique (Fin 0 → I) := ⟨⟨Fin.elim0⟩, fun w => funext (fun j => Fin.elim0 j)⟩
    simp [orderedProduct]
  | succ k ih =>
    rw [pow_succ', ih, Finset.sum_mul, ← (Fin.consEquiv fun _ : Fin (k+1) => I).sum_comp,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    change f i * orderedProduct f w = orderedProduct f (Fin.cons i w)
    simp only [orderedProduct]
    conv_rhs => rw [List.ofFn_succ]
    simp [Function.comp_def]

private theorem orderedProduct_smul {I R : Type*} [Monoid R] [MulAction ℝ R]
    [IsScalarTower ℝ R R] [SMulCommClass ℝ R R] (c : I → ℝ) (f : I → R) :
    ∀ {k : ℕ} (w : Fin k → I), orderedProduct (fun i => c i • f i) w =
      orderedProduct c w • orderedProduct f w := by
  intro k
  induction k with
  | zero => intro w; simp [orderedProduct]
  | succ k ih =>
    intro w
    rw [← Fin.cons_self_tail w]
    simp only [orderedProduct, List.ofFn_succ, Function.comp_apply, Fin.cons_zero, Fin.cons_succ,
      List.prod_cons]
    change (c (w 0) • f (w 0)) * orderedProduct (fun i => c i • f i) (Fin.tail w) =
      (c (w 0) * orderedProduct c (Fin.tail w)) • (f (w 0) * orderedProduct f (Fin.tail w))
    rw [ih, smul_mul_assoc, mul_smul_comm, smul_smul]

private theorem orderedProduct_isometry {I D : Type*} [Fintype D] [DecidableEq D]
    (f : I → Matrix D D ℂ) (hf : ∀ i, (f i)ᴴ * f i = 1) :
    ∀ {k : ℕ} (w : Fin k → I), (orderedProduct f w)ᴴ * orderedProduct f w = 1 := by
  intro k
  induction k with
  | zero => intro w; simp [orderedProduct]
  | succ k ih =>
    intro w
    have h : orderedProduct f w = f (w 0) * orderedProduct f (Fin.tail w) := by
      simp [orderedProduct, List.ofFn_succ, Function.comp_def, Fin.tail]
    rw [h, Matrix.conjTranspose_mul, ← mul_assoc, mul_assoc (orderedProduct f (Fin.tail w))ᴴ,
      hf, mul_one, ih]

private theorem trace_isometry_re_le_card {D : Type*} [Fintype D] [DecidableEq D] (U : Matrix D D ℂ)
    (hU : Uᴴ * U = 1) : U.trace.re ≤ Fintype.card D := by
  have hentry (i : D) : (U i i).re ≤ 1 := by
    have hs := congrArg (fun M : Matrix D D ℂ => (M i i).re) hU
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.star_def,
      Complex.re_sum, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.one_re] at hs
    have h := Finset.single_le_sum (f := fun j => Complex.normSq (U j i))
      (fun j (_ : j ∈ Finset.univ) => Complex.normSq_nonneg _) (Finset.mem_univ i)
    rw [hs] at h
    change Complex.normSq (U i i) ≤ 1 at h
    rw [← Complex.sq_norm] at h
    refine (Complex.re_le_norm _).trans ?_
    nlinarith [norm_nonneg (U i i)]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  exact (Finset.sum_le_sum (fun i _ => hentry i)).trans_eq (by simp)

private theorem orderedProduct_gaussian_coefficient {I : Type*} [Fintype I] {k : ℕ}
    (σ : I → ℝ) (w : Fin k → I) :
    Integrable (fun g : I → ℝ => orderedProduct (fun i => σ i * g i) w)
        (Measure.pi (fun _ => gaussianReal 0 1)) ∧
      0 ≤ ∫ g : I → ℝ, orderedProduct (fun i => σ i * g i) w ∂Measure.pi (fun _ => gaussianReal 0 1) := by
  classical
  let l := List.ofFn w
  have h (g : I → ℝ) :
      orderedProduct (fun i => σ i * g i) w = ∏ i, (σ i)^(l.count i) * (g i)^(l.count i) := by
    unfold orderedProduct
    rw [← List.map_ofFn, Finset.prod_list_map_count]
    rw [Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => by
      rw [List.count_eq_zero_of_not_mem (fun h => hi (List.mem_toFinset.mpr h)), pow_zero])]
    simp_rw [mul_pow]
    rfl
  simp_rw [h]
  constructor
  · exact Integrable.fintype_prod (fun i => (centered_gaussian_power_integrable 1 (l.count i)).const_mul _)
  · rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => (σ i)^(l.count i) * x^(l.count i))]
    refine Finset.prod_nonneg (fun i _ => ?_)
    rw [integral_const_mul]
    by_cases he : Even (l.count i)
    · exact mul_nonneg (he.pow_nonneg _) (centered_gaussian_moment_nonneg 1 _)
    · obtain ⟨j,hj⟩ := (Nat.even_or_odd (l.count i)).resolve_left he
      rw [hj, centered_gaussian_odd_moment, mul_zero]

private theorem matrix_gaussian_trace_comparison {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D]
    (σ : I → ℝ) (f : I → Matrix D D ℂ) (hf : ∀ i, (f i)ᴴ * f i = 1) (k : ℕ) :
    Integrable (fun g : I → ℝ => (((∑ i, (σ i * g i) • f i)^k).trace).re)
      (Measure.pi (fun _ => gaussianReal 0 1)) ∧
      (∫ g : I → ℝ, (((∑ i, (σ i * g i) • f i)^k).trace).re
        ∂Measure.pi (fun _ => gaussianReal 0 1)) ≤
      (Fintype.card D : ℝ) * (∫ g : I → ℝ, (∑ i, σ i * g i)^k ∂Measure.pi (fun _ => gaussianReal 0 1)) := by
  let μ : Measure (I → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
  let S (w : Fin k → I) (g : I → ℝ) := orderedProduct (fun i => σ i * g i) w
  let T (w : Fin k → I) := (orderedProduct f w).trace.re
  have hT (w : Fin k → I) : T w ≤ Fintype.card D :=
    trace_isometry_re_le_card _ (orderedProduct_isometry f hf w)
  have hS (w : Fin k → I) : Integrable (S w) μ ∧ 0 ≤ ∫ g, S w g ∂μ :=
    orderedProduct_gaussian_coefficient σ w
  have hmatrix (g : I → ℝ) :
      (((∑ i, (σ i * g i) • f i)^k).trace).re = ∑ w, T w * S w g := by
    rw [sum_pow_orderedProduct, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [orderedProduct_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    exact mul_comm _ _
  constructor
  · simp_rw [hmatrix]
    exact integrable_finset_sum _ (fun w _ => (hS w).1.const_mul (T w))
  · simp_rw [hmatrix, sum_pow_orderedProduct (fun i => σ i * _) k]
    rw [integral_finset_sum _ (fun w _ => (hS w).1.const_mul (T w)),
      integral_finset_sum _ (fun w _ => (hS w).1), Finset.mul_sum]
    simp_rw [integral_const_mul]
    exact Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_right (hT w) (hS w).2)

theorem physical_syk_trace_power_integrable {n m : ℕ} (J Jhat : ℝ) (k : ℕ) :
    Integrable (fun g => (((physicalSYKHamiltonian J Jhat g)^k).trace).re) (physicalSYKDraw n m) :=
  (matrix_gaussian_trace_comparison (fun w => Real.sqrt (physicalSYKVariance J Jhat w)) physicalSYKOperator
    (fun w => by rw [(physical_syk_operator_hermitian w).eq, physical_syk_operator_square]) k).1

/-- Every even moment of the physical Hamiltonian in its full normalized
trace has the asserted double-factorial bound for the stated variance. -/
theorem physical_syk_even_trace_moment {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (J Jhat : ℝ) (k : ℕ) :
    (∫ g, (((physicalSYKHamiltonian J Jhat g)^(2*k)).trace).re / (2 : ℝ)^(n+m)
       ∂physicalSYKDraw n m) ≤ (Nat.doubleFactorial (2*k-1) : ℝ) * (J^2/32 + Jhat^2/64)^k := by
  let σ (w : physicalSYKLabels n m) := Real.sqrt (physicalSYKVariance J Jhat w)
  have hvar (w : physicalSYKLabels n m) : 0 ≤ physicalSYKVariance J Jhat w := by
    rcases w with s | s | ⟨s,t⟩ <;> unfold physicalSYKVariance <;> positivity
  have hvar' : (∑ w, (σ w)^2) ≤ J^2/32 + Jhat^2/64 := by
    simp_rw [σ, Real.sq_sqrt (hvar _)]
    exact physical_syk_total_variance hn hm J Jhat
  have hmatrix := (matrix_gaussian_trace_comparison σ physicalSYKOperator (fun w => by
    rw [(physical_syk_operator_hermitian w).eq, physical_syk_operator_square]) (2*k)).2
  change (∫ g, (((physicalSYKHamiltonian J Jhat g)^(2*k)).trace).re ∂physicalSYKDraw n m) ≤ _ at hmatrix
  rw [centered_gaussian_pi_sum_even_moment] at hmatrix
  have hD : (Fintype.card (PhysicalSYKBasis n m) : ℝ) = 2^(n+m) := by
    simp [PhysicalSYKBasis, SixBirdsBH.Evaporation.Basis, SixBirdsBH.Evaporation.Qubit, Fintype.card_pi, pow_add]
  rw [hD] at hmatrix
  rw [integral_div]
  refine (div_le_div_of_nonneg_right hmatrix (by positivity)).trans ?_
  rw [mul_comm, mul_div_cancel_right₀ _ (by positivity : (2 : ℝ)^(n+m) ≠ 0)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hvar' k) (by positivity)

#print axioms physical_syk_even_trace_moment
#print axioms physical_syk_trace_power_integrable

end SixBirdsBH.Replica
