import SixBirdsBH.Replica.SynchronizedReplicaMoments
import Mathlib.Algebra.Star.Free

/-! The synchronized Wick functional is a positive tracial state on
the free star algebra. All test polynomials are evaluated on a single
finite source before the limit. -/
noncomputable section
open Matrix Finset MeasureTheory ProbabilityTheory SixBirdsBH.Evaporation Filter
open scoped BigOperators Matrix NNReal Topology MonoidAlgebra

namespace SixBirdsBH.Replica

abbrev SynchronizedAlgebra (c : ℕ) := FreeAlgebra ℝ (Fin c)

def synchronizedWordFunctional (c : ℕ) (M : ∀ {k}, (Fin k → Fin c) → ℝ) :
    SynchronizedAlgebra c →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (fun w : FreeMonoid (Fin c) => M (FreeMonoid.toList w).get)).comp
    FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearMap

def synchronizedTrace {c : ℕ} (Q : Fin c → Fin c → ℝ) : SynchronizedAlgebra c →ₗ[ℝ] ℝ :=
  synchronizedWordFunctional c (synchronizedMixedMoment Q)

private def synchronizedSpinPolynomialMoment {c : ℕ} (n : ℕ) (Q : Fin c → Fin c → ℝ) :
    SynchronizedAlgebra c →ₗ[ℝ] ℝ :=
  synchronizedWordFunctional c (synchronizedSpinGaussianMoment (n := n) Q)

private theorem synchronized_poly_tendsto {c : ℕ} (Q : Fin c → Fin c → ℝ)
    (hQ : ∀ i j, Q i j ∈ Set.Icc (0 : ℝ) 1) (hs : ∀ i j, Q i j = Q j i)
    (p : SynchronizedAlgebra c) :
    Tendsto (fun n : ℕ => synchronizedSpinPolynomialMoment n Q p) atTop (𝓝 (synchronizedTrace Q p)) := by
  let a := FreeAlgebra.equivMonoidAlgebraFreeMonoid p
  change Tendsto (fun n : ℕ => Finsupp.linearCombination ℝ
    (fun w : FreeMonoid (Fin c) => synchronizedSpinGaussianMoment (n := n) Q (FreeMonoid.toList w).get) a)
    atTop (𝓝 (Finsupp.linearCombination ℝ
      (fun w : FreeMonoid (Fin c) => synchronizedMixedMoment Q (FreeMonoid.toList w).get) a))
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
  exact tendsto_finset_sum _ (fun w _ =>
    (synchronized_spin_word_tendsto Q hQ hs (FreeMonoid.toList w).get).const_mul (a w))

private def synchronizedSpinEval {c n : ℕ} (s : Fin (c*n) × Fin (c*n) → Bool)
    (g : Fin (c*n) → ℝ) : SynchronizedAlgebra c →ₐ[ℝ]
      Matrix (Basis (Fin (c*n))) (Basis (Fin (c*n))) ℂ :=
  FreeAlgebra.lift ℝ (synchronizedSpinField s g)

private theorem synchronized_spin_eval_basis {c n : ℕ} (s : Fin (c*n) × Fin (c*n) → Bool)
    (g : Fin (c*n) → ℝ) (w : FreeMonoid (Fin c)) (r : ℝ) :
    synchronizedSpinEval s g (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.single w r)) =
      r • orderedFactors (fun j => synchronizedSpinField s g ((FreeMonoid.toList w).get j)) := by
  change synchronizedSpinEval s g
    (MonoidAlgebra.lift ℝ (SynchronizedAlgebra c) _ (FreeMonoid.lift (FreeAlgebra.ι ℝ))
      (MonoidAlgebra.single w r)) = _
  rw [MonoidAlgebra.lift_single,map_smul,FreeMonoid.lift_apply,map_list_prod,List.map_map]
  simp [synchronizedSpinEval,orderedFactors,Function.comp_def]

private theorem synchronized_spin_gaussian_word_integrable {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℝ≥0) (l : List I) (z : ℂ) :
    Integrable (fun g : I → ℝ => z * ((l.map g).prod : ℝ))
      (Measure.pi (fun i => gaussianReal 0 (v i))) := by
  classical
  have hl (g : I → ℝ) : (l.map g).prod = ∏ i, g i^(l.count i) := by
    rw [Finset.prod_list_map_count]
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    rw [List.count_eq_zero_of_not_mem (fun h => hi (List.mem_toFinset.mpr h)),pow_zero]
  simp_rw [hl,Complex.ofReal_prod,Complex.ofReal_pow]
  apply Integrable.const_mul
  exact Integrable.fintype_prod (f := fun i (x : ℝ) => ((x : ℂ)^(l.count i)))
    (fun i => by
      have h := centered_gaussian_power_integrable (v i) (l.count i)
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_pow] using (Complex.ofRealCLM.integrable_comp h))

private theorem synchronized_spin_word_integrable {c n : ℕ}
    (s : Fin (c*n) × Fin (c*n) → Bool) (w : FreeMonoid (Fin c)) :
    Integrable (fun g : Fin (c*n) → ℝ =>
      (orderedFactors (fun j => synchronizedSpinField s g ((FreeMonoid.toList w).get j))).trace)
      (synchronizedSpinGaussian (c := c) (n := n)) := by
  unfold synchronizedSpinField synchronizedSpinGaussian
  simp_rw [ordered_matrix_trace_expand]
  exact integrable_finset_sum _ (fun a _ => synchronized_spin_gaussian_word_integrable _ _ _)

private theorem synchronized_spin_eval_trace_integrable {c n : ℕ}
    (s : Fin (c*n) × Fin (c*n) → Bool) (p : SynchronizedAlgebra c) :
    Integrable (fun g => (synchronizedSpinEval s g p).trace) synchronizedSpinGaussian := by
  let e : SynchronizedAlgebra c ≃ₐ[ℝ] ℝ[FreeMonoid (Fin c)] := FreeAlgebra.equivMonoidAlgebraFreeMonoid
  rw [← e.symm_apply_apply p]
  induction e p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq =>
    simp only [map_add,Matrix.trace_add] at *
    exact hp.add hq
  | single w r =>
    change Integrable (fun g => (synchronizedSpinEval s g
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.single w r))).trace) _
    simp_rw [synchronized_spin_eval_basis, Matrix.trace_smul]
    exact (synchronized_spin_word_integrable s w).smul r

private theorem synchronized_spin_eval_moment {c n : ℕ} (Q : Fin c → Fin c → ℝ)
    (p : SynchronizedAlgebra c) :
    synchronizedSpinPolynomialMoment n Q p =
      ∑ s : Fin (c*n) × Fin (c*n) → Bool, synchronizedSpinWeights Q s *
        (∫ g, (synchronizedSpinEval s g p).trace ∂synchronizedSpinGaussian).re /
          (Fintype.card (Basis (Fin (c*n))) : ℝ) := by
  classical
  let e : SynchronizedAlgebra c ≃ₐ[ℝ] ℝ[FreeMonoid (Fin c)] := FreeAlgebra.equivMonoidAlgebraFreeMonoid
  rw [← e.symm_apply_apply p]
  induction e p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq =>
    simp only [map_add, Matrix.trace_add,
      integral_add (synchronized_spin_eval_trace_integrable _ _) (synchronized_spin_eval_trace_integrable _ _),
      Complex.add_re,mul_add,add_div,Finset.sum_add_distrib] at *
    rw [hp,hq]
  | single w r =>
    unfold synchronizedSpinPolynomialMoment synchronizedWordFunctional
    change (Finsupp.linearCombination ℝ (fun v : FreeMonoid (Fin c) =>
      synchronizedSpinGaussianMoment (n := n) Q (FreeMonoid.toList v).get)) (e (e.symm (MonoidAlgebra.single w r))) = _
    rw [e.apply_symm_apply]
    rw [Finsupp.linearCombination_single]
    dsimp only [e]
    simp_rw [synchronized_spin_eval_basis,Matrix.trace_smul,integral_smul,
      Complex.real_smul,Complex.re_ofReal_mul]
    change r * (∑ s : Fin (c*n) × Fin (c*n) → Bool, synchronizedSpinWeights Q s * _ / _) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring

private theorem synchronized_spin_field_hermitian {c n : ℕ}
    (s : Fin (c*n) × Fin (c*n) → Bool) (g : Fin (c*n) → ℝ) (a : Fin c) :
    (synchronizedSpinField s g a).IsHermitian := by
  unfold Matrix.IsHermitian synchronizedSpinField synchronizedSpinMonomial
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Matrix.conjTranspose_smul,star_trivial]
  split
  · rw [show (synchronizedSpinMatrix (fun i j => s (i,j)) w)ᴴ = _ from synchronized_spin_hermitian _ _]
  · rw [Matrix.conjTranspose_zero]

private theorem synchronized_spin_eval_star {c n : ℕ}
    (s : Fin (c*n) × Fin (c*n) → Bool) (g : Fin (c*n) → ℝ) (p : SynchronizedAlgebra c) :
    synchronizedSpinEval s g (star p) = (synchronizedSpinEval s g p)ᴴ := by
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    simp only [FreeAlgebra.star_algebraMap,AlgHom.commutes]
    rw [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul,Matrix.conjTranspose_one,star_trivial]
  | grade1 i =>
    simp only [FreeAlgebra.star_ι,synchronizedSpinEval,FreeAlgebra.lift_ι_apply]
    exact (synchronized_spin_field_hermitian s g i).symm
  | mul p q hp hq => simp [StarMul.star_mul,Matrix.conjTranspose_mul,hp,hq]
  | add p q hp hq => simp [star_add,Matrix.conjTranspose_add,hp,hq]

/-- Positivity of the synchronized Wick state for every polynomial on
the original joint colour law. -/
theorem synchronized_trace_positive {c : ℕ} (Q : Fin c → Fin c → ℝ)
    (hQ : ∀ i j, Q i j ∈ Set.Icc (0 : ℝ) 1) (hs : ∀ i j, Q i j = Q j i)
    (p : SynchronizedAlgebra c) : 0 ≤ synchronizedTrace Q (star p * p) := by
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds (synchronized_poly_tendsto Q hQ hs (star p*p))
  intro n
  rw [synchronized_spin_eval_moment]
  apply Finset.sum_nonneg
  intro s _
  apply div_nonneg _ (by positivity)
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro a _
    apply synchronized_sign_weight_nonneg
    exact ⟨le_trans (by norm_num) (hQ _ _).1,(hQ _ _).2⟩
  · have hr := integral_re (synchronized_spin_eval_trace_integrable s (star p*p))
    rw [RCLike.re_eq_complex_re] at hr
    rw [← hr]
    apply integral_nonneg
    intro g
    change 0 ≤ ((synchronizedSpinEval s g) (star p*p)).trace.re
    rw [map_mul,synchronized_spin_eval_star]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,Complex.re_sum]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_nonneg _

theorem synchronized_trace_cyclic {c : ℕ} (Q : Fin c → Fin c → ℝ)
    (hQ : ∀ i j, Q i j ∈ Set.Icc (0 : ℝ) 1) (hs : ∀ i j, Q i j = Q j i)
    (p q : SynchronizedAlgebra c) : synchronizedTrace Q (p*q) = synchronizedTrace Q (q*p) := by
  have h₁ := synchronized_poly_tendsto Q hQ hs (p*q)
  have h₂ := synchronized_poly_tendsto Q hQ hs (q*p)
  apply tendsto_nhds_unique h₁ (h₂.congr ?_)
  intro n
  simp only [synchronized_spin_eval_moment,map_mul]
  simp_rw [Matrix.trace_mul_comm (synchronizedSpinEval _ _ q) (synchronizedSpinEval _ _ p)]

theorem synchronized_trace_star {c : ℕ} (Q : Fin c → Fin c → ℝ)
    (hQ : ∀ i j, Q i j ∈ Set.Icc (0 : ℝ) 1) (hs : ∀ i j, Q i j = Q j i)
    (p : SynchronizedAlgebra c) : synchronizedTrace Q (star p) = synchronizedTrace Q p := by
  have h₁ := synchronized_poly_tendsto Q hQ hs (star p)
  have h₂ := synchronized_poly_tendsto Q hQ hs p
  apply tendsto_nhds_unique h₁ (h₂.congr ?_)
  intro n
  simp_rw [synchronized_spin_eval_moment,synchronized_spin_eval_star,Matrix.trace_conjTranspose,
    Complex.star_def,integral_conj,Complex.conj_re]

def synchronizedPolynomialWord {c : ℕ} (l : List (Fin c)) : SynchronizedAlgebra c :=
  (l.map (FreeAlgebra.ι ℝ)).prod

theorem synchronized_trace_word {c : ℕ} (Q : Fin c → Fin c → ℝ) (l : List (Fin c)) :
    synchronizedTrace Q (synchronizedPolynomialWord l) = synchronizedMixedMoment Q l.get := by
  let e : SynchronizedAlgebra c ≃ₐ[ℝ] ℝ[FreeMonoid (Fin c)] := FreeAlgebra.equivMonoidAlgebraFreeMonoid
  have he : synchronizedPolynomialWord l = e.symm (MonoidAlgebra.single (FreeMonoid.ofList l) 1) := by
    change synchronizedPolynomialWord l = MonoidAlgebra.lift ℝ (SynchronizedAlgebra c) _
      (FreeMonoid.lift (FreeAlgebra.ι ℝ)) (MonoidAlgebra.single (FreeMonoid.ofList l) 1)
    rw [MonoidAlgebra.lift_single,FreeMonoid.lift_ofList,one_smul]
    rfl
  rw [he]
  change Finsupp.linearCombination ℝ (fun w : FreeMonoid (Fin c) =>
    synchronizedMixedMoment Q (FreeMonoid.toList w).get)
      (e (e.symm (MonoidAlgebra.single (FreeMonoid.ofList l) 1))) = _
  rw [e.apply_symm_apply,Finsupp.linearCombination_single,one_smul,FreeMonoid.toList_ofList]

theorem synchronized_trace_one {c : ℕ} (Q : Fin c → Fin c → ℝ) :
    synchronizedTrace Q 1 = 1 := by
  have h := synchronized_trace_word Q []
  simp only [synchronizedPolynomialWord,List.map_nil,List.prod_nil] at h
  rw [h]
  have hg (p : SynchronizedPairing 0) :
      (if synchronizedPairMatches p ([ ] : List (Fin c)).get then
        ∏ e ∈ synchronizedCrossings (List.ofFn (synchronizedPairAt p)),
          Q (synchronizedPairColour p ([ ] : List (Fin c)).get e.1)
            (synchronizedPairColour p ([ ] : List (Fin c)).get e.2)
      else 0) = 1 := by
    have hm : synchronizedPairMatches p ([ ] : List (Fin c)).get := fun j => Fin.elim0 j
    rw [if_pos hm]
    have hl := replica_pairing_size p.val p.property (show 0 = 2*0 by rfl)
    haveI : IsEmpty (Fin p.val.length × Fin p.val.length) := by rw [hl]; infer_instance
    rw [Finset.eq_empty_of_isEmpty (synchronizedCrossings _),Finset.prod_empty]
  have hr : List.finRange 0 = [] := rfl
  unfold synchronizedMixedMoment
  simp_rw [hg]
  simp [hr,replicaPairings]

theorem synchronized_trace_word_nonneg {c : ℕ} (Q : Fin c → Fin c → ℝ)
    (hQ : ∀ i j, 0 ≤ Q i j) (l : List (Fin c)) :
    0 ≤ synchronizedTrace Q (synchronizedPolynomialWord l) := by
  rw [synchronized_trace_word]
  unfold synchronizedMixedMoment
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  split
  · exact Finset.prod_nonneg (fun _ _ => hQ _ _)
  · exact le_rfl

theorem synchronized_trace_word_odd {c : ℕ} (Q : Fin c → Fin c → ℝ)
    (l : List (Fin c)) (a : Fin c) (h : Odd (l.count a)) :
    synchronizedTrace Q (synchronizedPolynomialWord l) = 0 := by
  rw [synchronized_trace_word]
  unfold synchronizedMixedMoment
  have hm (p : SynchronizedPairing l.length) : ¬ synchronizedPairMatches p l.get := by
    intro hp
    have he := synchronized_pair_matched_even p l.get hp a
    rw [List.ofFn_get] at he
    exact (Nat.not_even_iff_odd.mpr h) he
  simp [hm]

theorem synchronized_weighted_word {c : ℕ} (w : Fin c → ℝ) (l : List (Fin c)) :
    (l.map (fun a => w a • FreeAlgebra.ι ℝ a)).prod =
      (l.map w).prod • synchronizedPolynomialWord l := by
  induction l with
  | nil => simp [synchronizedPolynomialWord]
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,ih,synchronizedPolynomialWord]
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]

/-- Every word contributing to a power of a real linear combination of
the fields is nonnegative after tracing. An odd count of any colour
kills the entire word, even if its coefficient is negative. -/
theorem synchronized_trace_weighted_word_nonneg {c : ℕ} (Q : Fin c → Fin c → ℝ)
    (hQ : ∀ i j, 0 ≤ Q i j) (w : Fin c → ℝ) (l : List (Fin c)) :
    0 ≤ synchronizedTrace Q ((l.map (fun a => w a • FreeAlgebra.ι ℝ a)).prod) := by
  rw [synchronized_weighted_word,map_smul,smul_eq_mul]
  classical
  by_cases h : ∀ a, Even (l.count a)
  · apply mul_nonneg _ (synchronized_trace_word_nonneg Q hQ l)
    rw [Finset.prod_list_map_count]
    exact Finset.prod_nonneg fun a _ => (h a).pow_nonneg _
  · push_neg at h
    obtain ⟨a,ha⟩ := h
    rw [synchronized_trace_word_odd Q l a (Nat.not_even_iff_odd.mp ha),mul_zero]

theorem synchronized_trace_weighted_power_as_words {c : ℕ} (Q : Fin c → Fin c → ℝ)
    (w : Fin c → ℝ) (k : ℕ) :
    synchronizedTrace Q ((∑ a, w a • FreeAlgebra.ι ℝ a)^k) =
      ∑ l : Fin k → Fin c, synchronizedTrace Q (((List.ofFn l).map (fun a =>
        w a • FreeAlgebra.ι ℝ a)).prod) := by
  classical
  have he : (∑ a, w a • FreeAlgebra.ι ℝ a)^k =
      orderedFactors (fun _ : Fin k => ∑ a, w a • FreeAlgebra.ι ℝ a) := by
    simp [orderedFactors]
  rw [he,product_of_position_sums,map_sum]
  simp_rw [orderedFactors,List.map_ofFn,Function.comp_def]

theorem synchronized_trace_weighted_power_nonneg {c : ℕ} (Q : Fin c → Fin c → ℝ)
    (hQ : ∀ i j, 0 ≤ Q i j) (w : Fin c → ℝ) (k : ℕ) :
    0 ≤ synchronizedTrace Q ((∑ a, w a • FreeAlgebra.ι ℝ a)^k) := by
  rw [synchronized_trace_weighted_power_as_words]
  apply Finset.sum_nonneg
  intro l _
  exact synchronized_trace_weighted_word_nonneg Q hQ w (List.ofFn l)

#print axioms synchronized_trace_positive
#print axioms synchronized_trace_cyclic
#print axioms synchronized_trace_star
#print axioms synchronized_trace_word
#print axioms synchronized_trace_one
#print axioms synchronized_trace_word_nonneg
#print axioms synchronized_trace_word_odd
#print axioms synchronized_trace_weighted_word_nonneg
#print axioms synchronized_trace_weighted_power_nonneg

end SixBirdsBH.Replica
