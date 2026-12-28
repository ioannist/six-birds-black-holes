import SixBirdsBH.Replica.PhysicalReplicaDisjoint
import SixBirdsBH.Replica.PhysicalGaussianStein
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Probability.Moments.Variance

/-! Polynomial coordinates for the fluctuations of the same Gaussian
draw used by the physical replica trace. -/
noncomputable section
open Matrix Finset MeasureTheory
open scoped BigOperators

namespace SixBirdsBH.Replica

def physicalSYKTraceRealPolynomial {n m r k : ℕ} (J Jhat : ℝ)
    (colours : Fin k → PhysicalReplicaWordPlacement r) (readout : ℂ →ₗ[ℝ] ℝ) :
    MvPolynomial (physicalSYKLabels n m) ℝ :=
  ∑ w : Fin k → physicalSYKLabels n m,
    MvPolynomial.C (readout (orderedFactors (fun j => physicalSYKWordMonomial (colours j) (w j))).trace) *
      ∏ j : Fin k, MvPolynomial.C (Real.sqrt (physicalSYKVariance J Jhat (w j))) * MvPolynomial.X (w j)

theorem physical_syk_trace_real_polynomial_eval {n m r k : ℕ} (J Jhat : ℝ)
    (colours : Fin k → PhysicalReplicaWordPlacement r) (readout : ℂ →ₗ[ℝ] ℝ)
    (g : physicalSYKLabels n m → ℝ) :
    MvPolynomial.eval g (physicalSYKTraceRealPolynomial J Jhat colours readout) =
      readout (orderedFactors (fun j => physicalSYKWordField J Jhat g (colours j))).trace := by
  unfold physicalSYKTraceRealPolynomial physicalSYKWordField
  rw [ordered_matrix_trace_expand]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_prod]
  apply Finset.sum_congr rfl
  intro w _
  rw [List.map_ofFn, List.prod_ofFn, mul_comm ((orderedFactors
    (fun j => physicalSYKWordMonomial (colours j) (w j))).trace), ← Complex.real_smul,
    map_smul, smul_eq_mul]
  exact mul_comm _ _

private theorem pderiv_prod_finset {I T : Type*} [DecidableEq T] (i : I)
    (s : Finset T) (F : T → MvPolynomial I ℝ) :
    MvPolynomial.pderiv i (∏ j ∈ s, F j) =
      ∑ j ∈ s, MvPolynomial.pderiv i (F j) * ∏ l ∈ s.erase j, F l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, MvPolynomial.pderiv_mul, ih, Finset.sum_insert hj,
      Finset.erase_insert hj, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    have hlj : l ≠ j := fun h => hj (h ▸ hl)
    rw [Finset.erase_insert_of_ne hlj.symm, Finset.prod_insert (fun h => hj (Finset.mem_erase.mp h).2)]
    ring

def physicalSYKTraceInsertion {n m r k : ℕ} (J Jhat : ℝ)
    (colours : Fin k → PhysicalReplicaWordPlacement r) (g : physicalSYKLabels n m → ℝ)
    (j : Fin k) (i : physicalSYKLabels n m) : ℂ :=
  (orderedFactors (Function.update (fun l => physicalSYKWordField J Jhat g (colours l)) j
    (physicalSYKWordMonomial (colours j) i))).trace

set_option maxHeartbeats 1000000 in
theorem physical_syk_trace_polynomial_derivative {n m r k : ℕ} (J Jhat : ℝ)
    (colours : Fin k → PhysicalReplicaWordPlacement r) (readout : ℂ →ₗ[ℝ] ℝ)
    (g : physicalSYKLabels n m → ℝ) (i : physicalSYKLabels n m) :
    MvPolynomial.eval g (MvPolynomial.pderiv i (physicalSYKTraceRealPolynomial J Jhat colours readout)) =
      Real.sqrt (physicalSYKVariance J Jhat i) * ∑ j : Fin k,
        readout (physicalSYKTraceInsertion J Jhat colours g j i) := by
  classical
  unfold physicalSYKTraceRealPolynomial
  simp only [map_sum, MvPolynomial.pderiv_C_mul, pderiv_prod_finset, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, map_prod, MvPolynomial.pderiv_X]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let F (l : Fin k) (u : physicalSYKLabels n m) := physicalSYKWordMonomial (colours l) u
  let coeff (l : Fin k) (u : physicalSYKLabels n m) : ℝ :=
    if l=j then if u=i then 1 else 0 else physicalSYKCoefficients J Jhat g u
  have hseq (l : Fin k) :
      (∑ u, coeff l u • F l u) =
        Function.update (fun l => physicalSYKWordField J Jhat g (colours l)) j (F j i) l := by
    by_cases h : l=j
    · subst l
      simp [coeff, F, Finset.sum_ite_eq']
    · simp [coeff, F, h, physicalSYKWordField, Function.update_of_ne]
  have hword :
      (orderedFactors (fun l => ∑ u, coeff l u • F l u)).trace =
        ∑ w : Fin k → physicalSYKLabels n m,
          (orderedFactors (fun l => F l (w l))).trace * (∏ l, coeff l (w l) : ℝ) :=
    ordered_matrix_trace_expand_position F coeff
  simp_rw [hseq] at hword
  unfold physicalSYKTraceInsertion
  rw [hword, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [mul_comm ((orderedFactors (fun l => F l (w l))).trace),
    ← Complex.real_smul, map_smul, smul_eq_mul]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hg (l : Fin k) (hl : l ∈ Finset.univ.erase j) : coeff l (w l) =
      Real.sqrt (physicalSYKVariance J Jhat (w l)) * g (w l) := by
    simp [coeff, (Finset.mem_erase.mp hl).1, physicalSYKCoefficients]
  rw [Finset.prod_congr rfl hg]
  by_cases h : w j=i <;> simp [h, coeff, F, Pi.single_apply, mul_assoc, mul_comm, mul_left_comm]

/-- On the original shared product draw, a real quadrature of the trace
has variance controlled by the original variance of each label times
the square of its sum of ordered insertions. -/
theorem physical_syk_trace_insertion_variance {n m r k : ℕ} (J Jhat : ℝ)
    (colours : Fin k → PhysicalReplicaWordPlacement r) (readout : ℂ →ₗ[ℝ] ℝ) :
    let μ := physicalSYKDraw n m
    let F (g : physicalSYKLabels n m → ℝ) :=
      readout (orderedFactors (fun j => physicalSYKWordField J Jhat g (colours j))).trace
    (∫ g, (F g - ∫ g', F g' ∂μ)^2 ∂μ) ≤
      ∑ i : physicalSYKLabels n m, ∫ g,
        physicalSYKVariance J Jhat i * (∑ j, readout (physicalSYKTraceInsertion J Jhat colours g j i))^2 ∂μ := by
  classical
  let p := physicalSYKTraceRealPolynomial (n := n) (m := m) J Jhat colours readout
  have h := gaussian_mv_polynomial_poincare p
  have hs (i : physicalSYKLabels n m) (x : ℝ) :
      (Real.sqrt (physicalSYKVariance J Jhat i) * x)^2 = physicalSYKVariance J Jhat i * x^2 := by
    have h : 0 ≤ physicalSYKVariance J Jhat i := (physicalSYKNonnegativeVariance J Jhat i).coe_nonneg
    rw [mul_pow, Real.sq_sqrt h]
  simpa only [p, physicalSYKDraw, physical_syk_trace_real_polynomial_eval,
    physical_syk_trace_polynomial_derivative, hs] using h

private theorem physical_syk_readout_integrable {n m r k : ℕ} (J Jhat : ℝ)
    (colours : Fin k → PhysicalReplicaWordPlacement r) (readout : ℂ →ₗ[ℝ] ℝ) :
    Integrable (fun g : physicalSYKLabels n m → ℝ =>
      readout (orderedFactors (fun j => physicalSYKWordField J Jhat g (colours j))).trace)
      (physicalSYKDraw n m) := by
  classical
  simpa only [physical_syk_trace_real_polynomial_eval, physicalSYKDraw] using
    gaussian_mv_polynomial_integrable
      (physicalSYKTraceRealPolynomial (n := n) (m := m) J Jhat colours readout)

theorem physical_syk_coloured_word_integrable {n m r k : ℕ} (J Jhat : ℝ)
    (colours : Fin k → PhysicalReplicaWordPlacement r) :
    Integrable (fun g : physicalSYKLabels n m → ℝ =>
      (orderedFactors (fun j => physicalSYKWordField J Jhat g (colours j))).trace)
      (physicalSYKDraw n m) := by
  have hre := physical_syk_readout_integrable (n := n) (m := m) J Jhat colours Complex.reCLM.toLinearMap
  have him := physical_syk_readout_integrable (n := n) (m := m) J Jhat colours Complex.imCLM.toLinearMap
  simp only [ContinuousLinearMap.coe_coe, Complex.reCLM_apply, Complex.imCLM_apply] at hre him
  have h := (Complex.ofRealCLM.integrable_comp hre).add
    ((Complex.ofRealCLM.integrable_comp him).mul_const Complex.I)
  refine h.congr (Filter.Eventually.of_forall (fun g => ?_))
  exact Complex.re_add_im _

private theorem physical_syk_readout_insertions_integrable {n m r k : ℕ} (J Jhat : ℝ)
    (colours : Fin k → PhysicalReplicaWordPlacement r) (i : physicalSYKLabels n m) (L : ℂ →ₗ[ℝ] ℝ) :
    Integrable (fun g : physicalSYKLabels n m → ℝ =>
      physicalSYKVariance J Jhat i * (L (∑ j, physicalSYKTraceInsertion J Jhat colours g j i))^2)
      (physicalSYKDraw n m) := by
  classical
  have h := gaussian_mv_polynomial_integrable
    ((MvPolynomial.pderiv i (physicalSYKTraceRealPolynomial (n := n) (m := m) J Jhat colours L))^2)
  have hv : 0 ≤ physicalSYKVariance J Jhat i := (physicalSYKNonnegativeVariance J Jhat i).coe_nonneg
  simpa only [map_pow, physical_syk_trace_polynomial_derivative, mul_pow, ← map_sum,
    Real.sq_sqrt hv, physicalSYKDraw] using h

private theorem complex_squared_norm_eq (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem physical_syk_insertions_integrable {n m r k : ℕ} (J Jhat : ℝ)
    (colours : Fin k → PhysicalReplicaWordPlacement r) (i : physicalSYKLabels n m) :
    Integrable (fun g : physicalSYKLabels n m → ℝ =>
      physicalSYKVariance J Jhat i * ‖∑ j, physicalSYKTraceInsertion J Jhat colours g j i‖^2)
      (physicalSYKDraw n m) := by
  simp_rw [complex_squared_norm_eq, mul_add]
  exact (physical_syk_readout_insertions_integrable J Jhat colours i Complex.reCLM.toLinearMap).add
    (physical_syk_readout_insertions_integrable J Jhat colours i Complex.imCLM.toLinearMap)

set_option maxHeartbeats 1000000 in
theorem physical_syk_complex_insertion_variance {n m r k : ℕ} (J Jhat : ℝ)
    (colours : Fin k → PhysicalReplicaWordPlacement r) :
    let μ := physicalSYKDraw n m
    let M (g : physicalSYKLabels n m → ℝ) :=
      (orderedFactors (fun j => physicalSYKWordField J Jhat g (colours j))).trace
    (∫ g, ‖M g - ∫ g', M g' ∂μ‖^2 ∂μ) ≤
      ∑ i : physicalSYKLabels n m, ∫ g,
        physicalSYKVariance J Jhat i * ‖∑ j, physicalSYKTraceInsertion J Jhat colours g j i‖^2 ∂μ := by
  classical
  let μ := physicalSYKDraw n m
  let M (g : physicalSYKLabels n m → ℝ) :=
    (orderedFactors (fun j => physicalSYKWordField J Jhat g (colours j))).trace
  let T := ∫ g, M g ∂μ
  let v := physicalSYKVariance (n := n) (m := m) J Jhat
  let U (i : physicalSYKLabels n m) (g : physicalSYKLabels n m → ℝ) :=
    ∑ j, physicalSYKTraceInsertion J Jhat colours g j i
  let Lr := Complex.reCLM.toLinearMap
  let Li := Complex.imCLM.toLinearMap
  have hM : Integrable M μ := physical_syk_coloured_word_integrable J Jhat colours
  have hint (L : ℂ →ₗ[ℝ] ℝ) :
      Integrable (fun g => (L (M g) - L T)^2) μ := by
    have h := gaussian_mv_polynomial_integrable
      ((physicalSYKTraceRealPolynomial (n := n) (m := m) J Jhat colours L - MvPolynomial.C (L T))^2)
    simpa only [map_pow, map_sub, MvPolynomial.eval_C, physical_syk_trace_real_polynomial_eval, M, μ,
      physicalSYKDraw] using h
  have hderiv (i : physicalSYKLabels n m) (L : ℂ →ₗ[ℝ] ℝ) :
      Integrable (fun g => v i * (L (U i g))^2) μ :=
    physical_syk_readout_insertions_integrable J Jhat colours i L
  have hre : (∫ g, (Lr (M g) - Lr T)^2 ∂μ) ≤
      ∑ i, ∫ g, v i * (Lr (U i g))^2 ∂μ := by
    have h := physical_syk_trace_insertion_variance (n := n) (m := m) J Jhat colours Lr
    have hh := integral_re (𝕜 := ℂ) hM
    change (∫ g, Lr (M g) ∂μ) = Lr T at hh
    change (∫ g, (Lr (M g) - ∫ g', Lr (M g') ∂μ)^2 ∂μ) ≤
      ∑ i, ∫ g, v i * (∑ j, Lr (physicalSYKTraceInsertion J Jhat colours g j i))^2 ∂μ at h
    simpa only [← map_sum, U, hh] using h
  have him : (∫ g, (Li (M g) - Li T)^2 ∂μ) ≤
      ∑ i, ∫ g, v i * (Li (U i g))^2 ∂μ := by
    have h := physical_syk_trace_insertion_variance (n := n) (m := m) J Jhat colours Li
    have hh := integral_im (𝕜 := ℂ) hM
    change (∫ g, Li (M g) ∂μ) = Li T at hh
    change (∫ g, (Li (M g) - ∫ g', Li (M g') ∂μ)^2 ∂μ) ≤
      ∑ i, ∫ g, v i * (∑ j, Li (physicalSYKTraceInsertion J Jhat colours g j i))^2 ∂μ at h
    simpa only [← map_sum, U, hh] using h
  have hnorm (z : ℂ) : ‖z‖^2 = (Lr z)^2 + (Li z)^2 := by
    exact complex_squared_norm_eq z
  change (∫ g, ‖M g - T‖^2 ∂μ) ≤ ∑ i, ∫ g, v i * ‖U i g‖^2 ∂μ
  simp_rw [hnorm, map_sub, mul_add]
  rw [integral_add (hint Lr) (hint Li)]
  simp_rw [integral_add (hderiv _ Lr) (hderiv _ Li)]
  rw [Finset.sum_add_distrib]
  exact add_le_add hre him

private def matrixFlat {D : Type*} [Fintype D] (A : Matrix D D ℂ) : EuclideanSpace ℂ (D × D) :=
  WithLp.toLp 2 (fun p => A p.1 p.2)

private theorem flat_inner_matrix {D : Type*} [Fintype D] (A B : Matrix D D ℂ) :
    inner ℂ (matrixFlat A) (matrixFlat B) = (Aᴴ * B).trace := by
  simp only [matrixFlat, PiLp.inner_apply, WithLp.ofLp_toLp, RCLike.inner_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, mul_comm]
  exact Finset.sum_comm

private theorem trace_orthogonal_bessel {I D : Type*} [Fintype I] [Fintype D] [DecidableEq I]
    (A : I → Matrix D D ℂ) (B : Matrix D D ℂ) (C : ℝ) (hC : 0 < C)
    (hA : ∀ i j, ((A i)ᴴ * A j).trace = if i=j then (C : ℂ) else 0) :
    ∑ i, ‖((A i)ᴴ * B).trace‖^2 ≤ C * ((Bᴴ * B).trace).re := by
  let t : ℝ := (Real.sqrt C)⁻¹
  let U (i : I) := (t : ℂ) • matrixFlat (A i)
  have ht : t^2 * C = 1 := by
    rw [inv_pow, Real.sq_sqrt hC.le, inv_mul_cancel₀ hC.ne']
  have hU : Orthonormal ℂ U := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [U, inner_smul_left, inner_smul_right, Complex.conj_ofReal, flat_inner_matrix, hA]
    by_cases h : i=j
    · rw [if_pos h, if_pos h]
      have h' : ((t^2*C : ℝ) : ℂ) = 1 := by exact_mod_cast ht
      push_cast at h'
      linear_combination h'
    · rw [if_neg h, if_neg h, mul_zero, mul_zero]
  have hb := hU.sum_inner_products_le (matrixFlat B) (s := Finset.univ)
  simp only [U, inner_smul_left, Complex.conj_ofReal, flat_inner_matrix, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs] at hb
  rw [← Finset.mul_sum, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), flat_inner_matrix] at hb
  calc
    _ = C * (t^2 * ∑ i, ‖((A i)ᴴ * B).trace‖^2) := by
      rw [← mul_assoc, mul_comm C, ht, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hC.le

theorem physical_syk_placed_bessel {n m r : ℕ} (a b : Fin r)
    (B : Matrix (Fin r → PhysicalSYKBasis n m) (Fin r → PhysicalSYKBasis n m) ℂ) :
    ∑ u : physicalSYKLabels n m, ‖(physicalSYKPlacedOperator (a,b,u) * B).trace‖^2 ≤
      (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ) * ((Bᴴ * B).trace).re := by
  classical
  let A (u : physicalSYKLabels n m) := physicalSYKPlacedOperator (n := n) (m := m) (a,b,u)
  have hH (u) : (A u)ᴴ = A u := by
    have h := congrArg (fun P => P * A u) (physical_syk_placed_isometry (a,b,u))
    change (A u)ᴴ * A u * A u = 1 * A u at h
    rw [mul_assoc, show A u * A u = 1 from physical_syk_placed_square (a,b,u), mul_one, one_mul] at h
    exact h
  have hD : 0 < (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin r → PhysicalSYKBasis n m))
  have h := trace_orthogonal_bessel A B _ hD (fun u v => by
    rw [hH]
    exact physical_syk_placed_trace_pair a b u v)
  simpa only [hH,A] using h

theorem physical_syk_coloured_bessel {n m r : ℕ} (c : PhysicalGaussianColours r)
    (B : Matrix (Fin r → PhysicalSYKBasis n m) (Fin r → PhysicalSYKBasis n m) ℂ) :
    ∑ u : physicalSYKLabels n m, ‖(physicalSYKColourMonomial c u * B).trace‖^2 ≤
      (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ) * ((Bᴴ * B).trace).re := by
  let a : Fin r := match c with | .inl a => a | .inr (.inl b) => b | .inr (.inr (a,_)) => a
  let b : Fin r := match c with | .inl a => a | .inr (.inl b) => b | .inr (.inr (_,b)) => b
  refine (Finset.sum_le_sum (g := fun u : physicalSYKLabels n m =>
    ‖(physicalSYKPlacedOperator (n := n) (m := m) (a,b,u) * B).trace‖^2) ?_).trans
      (physical_syk_placed_bessel a b B)
  intro u _
  rcases c with c | c | ⟨c,d⟩ <;> rcases u with u | u | ⟨u,v⟩ <;>
    simp [physicalSYKColourMonomial, physicalSYKColourPlacement, a,b]
    <;> positivity

private theorem physical_syk_placement_bessel {n m r : ℕ} (p : PhysicalReplicaWordPlacement r)
    (B : Matrix (Fin r → PhysicalSYKBasis n m) (Fin r → PhysicalSYKBasis n m) ℂ) :
    ∑ u : physicalSYKLabels n m, ‖(physicalSYKWordMonomial p u * B).trace‖^2 ≤
      (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ) * ((Bᴴ * B).trace).re := by
  rcases p with c | ⟨a,b⟩
  · exact physical_syk_coloured_bessel c B
  · exact physical_syk_placed_bessel a b B

private theorem orderedFactors_trace_update {D : Type*} [Fintype D] [DecidableEq D] {k : ℕ}
    (f : Fin k → Matrix D D ℂ) (j : Fin k) (U : Matrix D D ℂ) :
    (orderedFactors (Function.update f j U)).trace =
      (U * ((List.ofFn f).drop (j.val+1)).prod * ((List.ofFn f).take j.val).prod).trace := by
  have hset : List.ofFn (Function.update f j U) = (List.ofFn f).set j.val U := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_ofFn, List.getElem_set]
      by_cases h : i = j.val
      · subst i
        rw [if_pos rfl]
        exact Function.update_self j U f
      · rw [if_neg (Ne.symm h), Function.update_of_ne (by exact fun he => h (congrArg Fin.val he))]
  unfold orderedFactors
  rw [hset, List.set_eq_take_append_cons_drop, if_pos (by simpa using j.isLt),
    List.prod_append, List.prod_cons, Matrix.trace_mul_comm]

def physicalSYKTraceRemainder {n m r k : ℕ} (J Jhat : ℝ)
    (colours : Fin k → PhysicalReplicaWordPlacement r) (g : physicalSYKLabels n m → ℝ) (j : Fin k) :
    Matrix (Fin r → PhysicalSYKBasis n m) (Fin r → PhysicalSYKBasis n m) ℂ :=
  let f := List.ofFn (fun l => physicalSYKWordField J Jhat g (colours l))
  (f.drop (j.val+1)).prod * (f.take j.val).prod

theorem physical_syk_insertion_bessel {n m r k : ℕ} (J Jhat : ℝ)
    (colours : Fin k → PhysicalReplicaWordPlacement r) (g : physicalSYKLabels n m → ℝ) (j : Fin k) :
    let R := physicalSYKTraceRemainder J Jhat colours g j
    ∑ u : physicalSYKLabels n m, ‖physicalSYKTraceInsertion J Jhat colours g j u‖^2 ≤
      (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ) * ((Rᴴ * R).trace).re := by
  let R := physicalSYKTraceRemainder J Jhat colours g j
  have h (u : physicalSYKLabels n m) : physicalSYKTraceInsertion J Jhat colours g j u =
      (physicalSYKWordMonomial (colours j) u * R).trace := by
    unfold physicalSYKTraceInsertion
    rw [orderedFactors_trace_update]
    simp only [R, physicalSYKTraceRemainder, mul_assoc]
  simpa only [h] using physical_syk_placement_bessel (colours j) R

private theorem physical_colour_monomial_hermitian {n m r : ℕ}
    (c : PhysicalGaussianColours r) (u : physicalSYKLabels n m) :
    (physicalSYKColourMonomial c u)ᴴ = physicalSYKColourMonomial c u := by
  unfold physicalSYKColourMonomial
  cases physicalSYKColourPlacement c u with
  | none => exact Matrix.conjTranspose_zero
  | some p =>
    let M := physicalSYKPlacedOperator p
    change Mᴴ = M
    have h := congrArg (fun A => A * M) (physical_syk_placed_isometry p)
    change Mᴴ * M * M = 1 * M at h
    rwa [mul_assoc, show M*M=1 from physical_syk_placed_square p, mul_one, one_mul] at h

theorem physical_colour_field_hermitian {n m r : ℕ} (J Jhat : ℝ)
    (g : physicalSYKLabels n m → ℝ) (c : PhysicalGaussianColours r) :
    (physicalSYKColourField J Jhat g c)ᴴ = physicalSYKColourField J Jhat g c := by
  unfold physicalSYKColourField
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp [physical_colour_monomial_hermitian]

private theorem physical_word_field_hermitian {n m r : ℕ} (J Jhat : ℝ)
    (g : physicalSYKLabels n m → ℝ) (p : PhysicalReplicaWordPlacement r) :
    (physicalSYKWordField J Jhat g p)ᴴ = physicalSYKWordField J Jhat g p := by
  rcases p with c | ⟨a,b⟩
  · exact physical_colour_field_hermitian J Jhat g c
  · unfold physicalSYKWordField
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro w _
    have h := congrArg (fun A => A * physicalSYKPlacedOperator (a,b,w))
      (physical_syk_placed_isometry (a,b,w))
    change (physicalSYKPlacedOperator (a,b,w))ᴴ * physicalSYKPlacedOperator (a,b,w) *
      physicalSYKPlacedOperator (a,b,w) = 1 * physicalSYKPlacedOperator (a,b,w) at h
    rw [mul_assoc, physical_syk_placed_square, mul_one, one_mul] at h
    simpa only [physicalSYKWordMonomial, Matrix.conjTranspose_smul, star_trivial, h]

private theorem trace_re_le_norm (z : ℂ) : z.re ≤ ‖z‖ := Complex.re_le_norm z

set_option maxHeartbeats 1000000 in
private theorem physical_syk_remainder_second_moment {n m r d : ℕ} (J Jhat : ℝ)
    (colours : Fin (d+1) → PhysicalReplicaWordPlacement r) (j : Fin (d+1)) :
    let V := ∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b
    let R g := physicalSYKTraceRemainder J Jhat colours g j
    Integrable (fun g => ((R g)ᴴ * R g).trace.re) (physicalSYKDraw n m) ∧
      (∫ g, ((R g)ᴴ * R g).trace.re ∂physicalSYKDraw n m) ≤
        ((2*d-1).doubleFactorial : ℝ) * (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ) * V^d := by
  classical
  let l := List.ofFn colours
  let path := l.drop (j.val+1) ++ l.take j.val
  have hl : path.length = d := by
    simp only [path, l, List.length_append, List.length_drop, List.length_take, List.length_ofFn]
    have hj := j.isLt
    omega
  let word := path.reverse ++ path
  have hword : word.length = 2*d := by simp [word, hl]; omega
  let c (i : Fin (2*d)) := word.get (Fin.cast hword.symm i)
  have hc : List.ofFn c = word :=
    (List.ofFn_congr hword word.get).symm.trans (List.ofFn_get word)
  have H (g : physicalSYKLabels n m → ℝ) :
      let R := physicalSYKTraceRemainder J Jhat colours g j
      (Rᴴ * R).trace = (orderedFactors (fun u => physicalSYKWordField J Jhat g (c u))).trace := by
    let F := physicalSYKWordField (r := r) J Jhat g
    have hp : physicalSYKTraceRemainder J Jhat colours g j = (path.map F).prod := by
      simp [physicalSYKTraceRemainder, path, l, F, List.map_ofFn, Function.comp_def]
    dsimp only
    rw [hp, Matrix.conjTranspose_list_prod, ← List.map_reverse]
    unfold orderedFactors
    change ((List.map Matrix.conjTranspose (path.map F).reverse).prod * (path.map F).prod).trace =
      (List.ofFn (F ∘ c)).prod.trace
    rw [← List.map_ofFn, hc]
    have hcomp : Matrix.conjTranspose ∘ F = F :=
      funext (fun z => physical_word_field_hermitian J Jhat g z)
    simp only [word, List.map_append, List.prod_append, ← List.map_reverse, List.map_map, hcomp]
  have hI := physical_syk_coloured_word_integrable (n := n) (m := m) J Jhat c
  dsimp only
  simp_rw [H]
  refine ⟨?_,?_⟩
  · exact Complex.reCLM.integrable_comp hI
  have hr := integral_re (𝕜 := ℂ) hI
  change (∫ g, (orderedFactors (fun u => physicalSYKWordField J Jhat g (c u))).trace.re
    ∂physicalSYKDraw n m) = _ at hr
  rw [hr]
  apply (trace_re_le_norm _).trans
  exact physical_syk_placement_even_word_mean_bound (n := n) (m := m) J Jhat c

theorem physical_syk_remainder_squared_moment {n m r d : ℕ} (J Jhat : ℝ)
    (colours : Fin (d+1) → PhysicalReplicaWordPlacement r) (j : Fin (d+1)) :
    let V := ∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b
    let R g := physicalSYKTraceRemainder J Jhat colours g j
    (∫ g, ((R g)ᴴ * R g).trace.re ∂physicalSYKDraw n m) ≤
      ((2*d-1).doubleFactorial : ℝ) * (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ) * V^d :=
  (physical_syk_remainder_second_moment (n := n) (m := m) J Jhat colours j).2

private theorem squared_norm_sum_le {I : Type*} [Fintype I] (f : I → ℂ) :
    ‖∑ i, f i‖^2 ≤ (Fintype.card I : ℝ) * ∑ i, ‖f i‖^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I)
    (fun i => ‖f i‖) (fun _ => (1 : ℝ))
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa [mul_comm] using h

set_option maxHeartbeats 1000000 in
/-- The mean-square fluctuation of an ordered physical replica trace.
Bessel is applied at each insertion separately, before summing over
positions. The Gaussian law is the original common source law. -/
theorem physical_syk_placement_word_squared_fluctuation {n m r d : ℕ} (J Jhat Q : ℝ) (hQ : 0 ≤ Q)
    (hvariance : ∀ i : physicalSYKLabels n m, physicalSYKVariance J Jhat i ≤ Q)
    (colours : Fin (d+1) → PhysicalReplicaWordPlacement r) :
    let μ := physicalSYKDraw n m
    let V := ∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b
    let M (g : physicalSYKLabels n m → ℝ) :=
      (orderedFactors (fun j => physicalSYKWordField J Jhat g (colours j))).trace
    (∫ g, ‖M g - ∫ g', M g' ∂μ‖^2 ∂μ) ≤
      ((d+1 : ℕ) : ℝ)^2 * Q * (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ)^2 *
        ((2*d-1).doubleFactorial : ℝ) * V^d := by
  classical
  let μ := physicalSYKDraw n m
  let D := (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ)
  let K := ((d+1 : ℕ) : ℝ)
  let v := physicalSYKVariance (n := n) (m := m) J Jhat
  let V := ∑ b, v b
  let S (g : physicalSYKLabels n m → ℝ) (j : Fin (d+1)) (i : physicalSYKLabels n m) :=
    physicalSYKTraceInsertion J Jhat colours g j i
  let A (g : physicalSYKLabels n m → ℝ) (i : physicalSYKLabels n m) := v i * ‖∑ j, S g j i‖^2
  let B (g : physicalSYKLabels n m → ℝ) (j : Fin (d+1)) :=
    let R := physicalSYKTraceRemainder J Jhat colours g j
    ((Rᴴ * R).trace).re
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hinA (i) : Integrable (fun g => A g i) μ := physical_syk_insertions_integrable J Jhat colours i
  have hinB (j) : Integrable (fun g => B g j) μ :=
    (physical_syk_remainder_second_moment (n := n) (m := m) J Jhat colours j).1
  have hpoint (g) : (∑ i, A g i) ≤ (K * Q * D) * ∑ j, B g j := by
    calc
      _ ≤ ∑ i, Q * (K * ∑ j, ‖S g j i‖^2) := by
        apply Finset.sum_le_sum
        intro i _
        have h := squared_norm_sum_le (fun j => S g j i)
        simp only [Fintype.card_fin] at h
        exact (mul_le_mul_of_nonneg_right (hvariance i) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left h hQ)
      _ = Q * (K * ∑ j, ∑ i, ‖S g j i‖^2) := by
        simp_rw [← Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ Q * (K * ∑ j, D * B g j) := by
        apply mul_le_mul_of_nonneg_left _ hQ
        apply mul_le_mul_of_nonneg_left _ hK
        apply Finset.sum_le_sum
        intro j _
        exact physical_syk_insertion_bessel J Jhat colours g j
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hI : (∫ g, ∑ i, A g i ∂μ) ≤ ∫ g, (K * Q * D) * ∑ j, B g j ∂μ :=
    integral_mono (integrable_finset_sum _ (fun i _ => hinA i))
      ((integrable_finset_sum _ (fun j _ => hinB j)).const_mul _) hpoint
  have hB (j : Fin (d+1)) : (∫ g, B g j ∂μ) ≤ ((2*d-1).doubleFactorial : ℝ) * D * V^d :=
    physical_syk_remainder_squared_moment (n := n) (m := m) J Jhat colours j
  have hsum : (∑ j : Fin (d+1), ∫ g, B g j ∂μ) ≤
      K * (((2*d-1).doubleFactorial : ℝ) * D * V^d) := by
    refine (Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (d+1)))) => hB j)).trans_eq ?_
    simp [K]
  refine (physical_syk_complex_insertion_variance (n := n) (m := m) J Jhat colours).trans ?_
  change (∑ i, ∫ g, A g i ∂μ) ≤ _
  rw [← integral_finset_sum _ (fun i _ => hinA i)]
  refine hI.trans ?_
  rw [integral_const_mul, integral_finset_sum _ (fun j _ => hinB j)]
  refine (mul_le_mul_of_nonneg_left hsum (mul_nonneg (mul_nonneg hK hQ) hD)).trans_eq ?_
  change K * Q * D * (K * (((2*d-1).doubleFactorial : ℝ) * D * V^d)) = _
  dsimp only [K,D,V,v]
  ring

theorem physical_syk_word_squared_fluctuation {n m r d : ℕ} (J Jhat Q : ℝ) (hQ : 0 ≤ Q)
    (hvariance : ∀ i : physicalSYKLabels n m, physicalSYKVariance J Jhat i ≤ Q)
    (colours : Fin (d+1) → PhysicalGaussianColours r) :
    let μ := physicalSYKDraw n m
    let V := ∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b
    let M (g : physicalSYKLabels n m → ℝ) :=
      (orderedFactors (fun j => physicalSYKColourField J Jhat g (colours j))).trace
    (∫ g, ‖M g - ∫ g', M g' ∂μ‖^2 ∂μ) ≤
      ((d+1 : ℕ) : ℝ)^2 * Q * (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ)^2 *
        ((2*d-1).doubleFactorial : ℝ) * V^d :=
  physical_syk_placement_word_squared_fluctuation J Jhat Q hQ hvariance (Sum.inl ∘ colours)

theorem physical_syk_placement_word_absolute_fluctuation {n m r d : ℕ} (J Jhat Q : ℝ)
    (hQ : 0 ≤ Q) (hvariance : ∀ i : physicalSYKLabels n m, physicalSYKVariance J Jhat i ≤ Q)
    (p : Fin (d+1) → PhysicalReplicaWordPlacement r) :
    let μ := physicalSYKDraw n m
    let V := ∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b
    let M (g : physicalSYKLabels n m → ℝ) :=
      (orderedFactors (fun j => physicalSYKWordField J Jhat g (p j))).trace
    (∫ g, ‖M g - ∫ g', M g' ∂μ‖ ∂μ) ≤
      ((d+1 : ℕ) : ℝ) * (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ) *
        Real.sqrt (Q * ((2*d-1).doubleFactorial : ℝ) * V^d) := by
  classical
  let μ := physicalSYKDraw n m
  letI : IsProbabilityMeasure μ := by
    dsimp [μ, physicalSYKDraw]
    infer_instance
  let M (g : physicalSYKLabels n m → ℝ) :=
    (orderedFactors (fun j => physicalSYKWordField J Jhat g (p j))).trace
  let c := ∫ g, M g ∂μ
  let V := ∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b
  let K := ((d+1 : ℕ) : ℝ) * (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ)
  let B := Q * ((2*d-1).doubleFactorial : ℝ) * V^d
  have hV : 0 ≤ V := Finset.sum_nonneg fun b _ => (physicalSYKNonnegativeVariance J Jhat b).coe_nonneg
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let f (g : physicalSYKLabels n m → ℝ) := ‖M g-c‖
  have hf : Integrable f μ :=
    ((physical_syk_coloured_word_integrable J Jhat p).sub (integrable_const (μ := μ) c)).norm
  have hsq : Integrable (fun g => f g ^ 2) μ := by
    simp only [f, complex_squared_norm_eq, Complex.sub_re, Complex.sub_im]
    have integrable_proj (L : ℂ →ₗ[ℝ] ℝ) :
        Integrable (fun g => (L (M g) - L c)^2) μ := by
      let P := physicalSYKTraceRealPolynomial (n := n) (m := m) J Jhat p L
      have h := gaussian_mv_polynomial_integrable ((P - MvPolynomial.C (L c))^2)
      simpa only [map_pow, map_sub, MvPolynomial.eval_C,
        P, physical_syk_trace_real_polynomial_eval, M, μ, physicalSYKDraw] using h
    exact (integrable_proj Complex.reCLM.toLinearMap).add (integrable_proj Complex.imCLM.toLinearMap)
  have hlp := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hsq
  have hc := ProbabilityTheory.variance_nonneg f μ
  rw [ProbabilityTheory.variance_eq_sub hlp] at hc
  have h := physical_syk_placement_word_squared_fluctuation J Jhat Q hQ hvariance p
  change (∫ g, f g ^ 2 ∂μ) ≤ _ at h
  have hsqbound : (∫ g, f g ∂μ)^2 ≤ (K * Real.sqrt B)^2 := by
    rw [mul_pow, Real.sq_sqrt hB]
    change 0 ≤ (∫ g, f g ^ 2 ∂μ) - (∫ g, f g ∂μ)^2 at hc
    calc
      _ ≤ ∫ g, f g ^ 2 ∂μ := by linarith
      _ ≤ _ := h.trans_eq (by dsimp only [K,B,V]; ring)
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) hsqbound

#print axioms physical_syk_trace_real_polynomial_eval
#print axioms physical_syk_trace_polynomial_derivative
#print axioms physical_syk_trace_insertion_variance
#print axioms physical_syk_complex_insertion_variance
#print axioms physical_syk_placed_bessel
#print axioms physical_syk_insertion_bessel
#print axioms physical_colour_field_hermitian
#print axioms physical_syk_remainder_squared_moment
#print axioms physical_syk_word_squared_fluctuation
#print axioms physical_syk_placement_word_absolute_fluctuation

end SixBirdsBH.Replica
