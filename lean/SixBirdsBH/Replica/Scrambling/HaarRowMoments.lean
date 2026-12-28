import SixBirdsBH.Replica.Scrambling.GaussianFrames
import SixBirdsBH.Replica.Gravitational.BohrStreamingCompression

/-! Coordinate moments of a single normalized Haar row. These use the actual
compact-group measure on the source's finite-dimensional unitary factor. -/
noncomputable section
open Matrix Finset MeasureTheory MeasureTheory.Measure SixBirdsBH.Replica.Gravitational
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexInnerProductSpace

namespace SixBirdsBH.Replica.Scrambling

variable {I : Type*} [Fintype I] [DecidableEq I]

local instance : MeasurableSpace (Matrix I I ℂ) := borel _
local instance : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance : CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance : IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance : IsHaarMeasure (frameHaar (I := I)) := by
  unfold frameHaar
  infer_instance

private theorem frameHaar_row_invariant {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Matrix.unitaryGroup I ℂ → F)
    (V : Matrix.unitaryGroup I ℂ) :
    (∫ U, f (U * V) ∂(frameHaar (I := I))) = ∫ U, f U ∂(frameHaar (I := I)) := by
  let μ := frameHaar (I := I)
  let ν := μ.map (fun U : Matrix.unitaryGroup I ℂ => U * V)
  haveI : IsHaarMeasure ν := isHaarMeasure_map_mul_right μ V
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (measurable_mul_const V).aemeasurable
  have hm : ν = μ := isHaarMeasure_eq_of_isProbabilityMeasure ν μ
  have hp : MeasurePreserving (MeasurableEquiv.mulRight V) μ μ :=
    ⟨(MeasurableEquiv.mulRight V).measurable, hm⟩
  exact hp.integral_comp' f

private theorem frameHaar_row_continuous (k i : I) :
    Continuous (fun U : Matrix.unitaryGroup I ℂ => U.val k i) :=
  continuous_subtype_val.matrix_elem k i

private theorem frameHaar_row_integrable {f : Matrix.unitaryGroup I ℂ → ℝ} (hf : Continuous f) :
    Integrable f (frameHaar (I := I)) := hf.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace f)

private theorem unitary_with_column (i : I) (v : EuclideanSpace ℂ I) (hv : ‖v‖ = 1) :
    ∃ V : Matrix.unitaryGroup I ℂ, ∀ j, V.val j i = v j := by
  let e : Unit ↪ I := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  have ho : Orthonormal ℂ (fun _ : Unit => v) := by
    rw [orthonormal_iff_ite]
    intro a b
    have hab : a = b := Subsingleton.elim _ _
    simp [hab, hv]
  obtain ⟨basis, hbasis⟩ := bohr_extend_register_basis e (fun _ => v) ho
  let M : Matrix I I ℂ := fun j l => basis l j
  have hm : Mᴴ * M = 1 := by
    ext j l
    have h := (orthonormal_iff_ite.mp basis.orthonormal) j l
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro p _
    rw [Matrix.conjTranspose_apply, mul_comm]
    rfl
  exact ⟨⟨M, Matrix.mem_unitaryGroup_iff'.mpr hm⟩, fun j =>
    congrArg (fun x : EuclideanSpace ℂ I => x j) (hbasis ())⟩

private theorem frameHaar_row_norm_sum (k : I) (U : Matrix.unitaryGroup I ℂ) :
    ∑ i, Complex.normSq (U.val k i) = 1 := by
  have h := congrArg (fun A : Matrix I I ℂ => A k k)
    (Matrix.mem_unitaryGroup_iff.mp U.property)
  change (U.val * U.valᴴ) k k = (1 : Matrix I I ℂ) k k at h
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have he : (∑ i, (Complex.normSq (U.val k i) : ℂ)) = (1 : ℂ) := by
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_eq_conj_mul_self, mul_comm]
  exact_mod_cast he

private theorem frameHaar_row_coordinate_integral (k i j : I) (f : ℂ → ℝ) :
    (∫ U, f (U.val k i) ∂(frameHaar (I := I))) =
      ∫ U, f (U.val k j) ∂(frameHaar (I := I)) := by
  obtain ⟨V, hV⟩ := unitary_with_column j (EuclideanSpace.single i 1) (by simp)
  have h (U : Matrix.unitaryGroup I ℂ) : (U * V).val k j = U.val k i := by
    change (U.val * V.val) k j = _
    simp [Matrix.mul_apply, hV, EuclideanSpace.single_apply, eq_comm]
  simpa only [h] using frameHaar_row_invariant (fun U => f (U.val k j)) V

/-- Every fixed entry of the normalized Haar row has mean squared modulus
equal to the reciprocal of its actual cell dimension. -/
theorem frameHaar_row_second_moment (k i : I) :
    (∫ U, Complex.normSq (U.val k i) ∂(frameHaar (I := I))) = 1 / (Fintype.card I : ℝ) := by
  have hpos : (0 : ℝ) < Fintype.card I := by
    letI : Nonempty I := ⟨k⟩
    exact_mod_cast Fintype.card_pos
  apply (eq_div_iff hpos.ne').mpr
  calc
    _ = ∑ j : I, ∫ U, Complex.normSq (U.val k j) ∂(frameHaar (I := I)) := by
      simp_rw [frameHaar_row_coordinate_integral k _ i Complex.normSq]
      simp [mul_comm]
    _ = _ := by
      have hint (j : I) : Integrable (fun U : Matrix.unitaryGroup I ℂ =>
          Complex.normSq (U.val k j)) (frameHaar (I := I)) :=
        frameHaar_row_integrable (Complex.continuous_normSq.comp (frameHaar_row_continuous k j))
      have hsum := integral_finset_sum (μ := frameHaar (I := I)) (univ : Finset I)
        (f := fun j U => Complex.normSq (U.val k j)) (fun j _ => hint j)
      rw [← hsum]
      simp [frameHaar_row_norm_sum]

private theorem frameHaar_row_rotated_fourth (k i j : I) (hij : i ≠ j) (c : ℂ)
    (hc : Complex.normSq c = 1) :
    (∫ U, (Complex.normSq (U.val k i + c * U.val k j)) ^ 2 ∂(frameHaar (I := I))) =
      4 * (∫ U, (Complex.normSq (U.val k i)) ^ 2 ∂(frameHaar (I := I))) := by
  let r : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℂ)
  have hr : Complex.normSq r = 1 / 2 := by
    change Complex.normSq (Real.sqrt (1 / 2 : ℝ) : ℂ) = _
    rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (by norm_num)]
  let v : EuclideanSpace ℂ I := WithLp.toLp 2
    (fun p => (if p = i then r else 0) + (if p = j then c * r else 0))
  have hnorm : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    simp only [Complex.sq_norm]
    rw [← Finset.sum_subset (s₁ := ({i, j} : Finset I)) (Finset.subset_univ _)]
    · rw [Finset.sum_insert (by simpa using hij), Finset.sum_singleton]
      norm_num [v, hij, Ne.symm hij, Complex.normSq_mul, hc, hr]
    · intro p _ hp
      have hpi : p ≠ i := fun h => hp (by simp [h])
      have hpj : p ≠ j := fun h => hp (by simp [h])
      simp [v, hpi, hpj]
  obtain ⟨V, hV⟩ := unitary_with_column i v hnorm
  have hcoord (U : Matrix.unitaryGroup I ℂ) :
      (U * V).val k i = r * (U.val k i + c * U.val k j) := by
    change (U.val * V.val) k i = _
    simp only [Matrix.mul_apply, hV, v, mul_add, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hinv := frameHaar_row_invariant (fun U => Complex.normSq (U.val k i) ^ 2) V
  simp_rw [hcoord, Complex.normSq_mul, hr, mul_pow, integral_const_mul] at hinv
  linarith

private theorem four_phase_sum (x y : ℂ) :
    Complex.normSq (x + (1 : ℂ) * y) ^ 2 +
      Complex.normSq (x + (-1 : ℂ) * y) ^ 2 +
      Complex.normSq (x + Complex.I * y) ^ 2 +
      Complex.normSq (x + (-Complex.I) * y) ^ 2 =
    4 * (Complex.normSq x ^ 2 + Complex.normSq y ^ 2 +
      4 * (Complex.normSq x * Complex.normSq y)) := by
  simp only [one_mul, neg_mul, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.I_mul_re, Complex.I_mul_im]
  ring

private theorem frameHaar_row_fourth_relation (k i j : I) (hij : i ≠ j) :
    (∫ U, (Complex.normSq (U.val k i)) ^ 2 ∂(frameHaar (I := I))) =
      2 * (∫ U, Complex.normSq (U.val k i) * Complex.normSq (U.val k j) ∂(frameHaar (I := I))) := by
  let μ := frameHaar (I := I)
  let z (p : I) (U : Matrix.unitaryGroup I ℂ) := Complex.normSq (U.val k p)
  let f (c : ℂ) (U : Matrix.unitaryGroup I ℂ) := Complex.normSq (U.val k i + c * U.val k j) ^ 2
  have hz (p : I) : Continuous (z p) := Complex.continuous_normSq.comp (frameHaar_row_continuous k p)
  have hf (c : ℂ) : Integrable (f c) μ := frameHaar_row_integrable
    ((Complex.continuous_normSq.comp ((frameHaar_row_continuous k i).add
      (continuous_const.mul (frameHaar_row_continuous k j)))).pow 2)
  have h := calc
    (∫ U, f 1 U ∂μ) + (∫ U, f (-1) U ∂μ) + (∫ U, f Complex.I U ∂μ) +
        (∫ U, f (-Complex.I) U ∂μ) =
        ∫ U, f 1 U + f (-1) U + f Complex.I U + f (-Complex.I) U ∂μ := by
          have h₁ := integral_add (hf 1) (hf (-1))
          have h₂ := integral_add ((hf 1).add (hf (-1))) (hf Complex.I)
          have h₃ := integral_add (((hf 1).add (hf (-1))).add (hf Complex.I)) (hf (-Complex.I))
          simp only [Pi.add_apply] at h₂ h₃
          rw [h₃, h₂, h₁]
    _ = ∫ U, 4 * (z i U ^ 2 + z j U ^ 2 + 4 * (z i U * z j U)) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun U => four_phase_sum (U.val k i) (U.val k j))
    _ = 4 * ((∫ U, z i U ^ 2 ∂μ) + (∫ U, z j U ^ 2 ∂μ) +
        4 * (∫ U, z i U * z j U ∂μ)) := by
      have ha : Integrable (fun U => z i U ^ 2) μ := frameHaar_row_integrable ((hz i).pow 2)
      have hb : Integrable (fun U => z j U ^ 2) μ := frameHaar_row_integrable ((hz j).pow 2)
      have hc : Integrable (fun U => z i U * z j U) μ := frameHaar_row_integrable ((hz i).mul (hz j))
      have h₁ := integral_add ha hb
      have h₂ := integral_add (ha.add hb) (hc.const_mul 4)
      simp only [Pi.add_apply] at h₂
      rw [integral_const_mul, h₂, h₁, integral_const_mul]
  have hf' (c : ℂ) (hc : Complex.normSq c = 1) :
      (∫ U, f c U ∂μ) = 4 * (∫ U, z i U ^ 2 ∂μ) :=
    frameHaar_row_rotated_fourth k i j hij c hc
  rw [hf' 1 Complex.normSq_one, hf' (-1) (by simp), hf' Complex.I Complex.normSq_I,
    hf' (-Complex.I) (by simp)] at h
  have he : (∫ U, z j U ^ 2 ∂μ) = ∫ U, z i U ^ 2 ∂μ :=
    frameHaar_row_coordinate_integral k j i (fun x => Complex.normSq x ^ 2)
  rw [he] at h
  linarith

/-- Diagonal and distinct-coordinate fourth moments on the same row.
The single-dimensional case is included. -/
theorem frameHaar_row_fourth_moment (k i j : I) :
    (∫ U, Complex.normSq (U.val k i) * Complex.normSq (U.val k j) ∂(frameHaar (I := I))) =
      (if i = j then 2 else 1) / ((Fintype.card I : ℝ) * (Fintype.card I + 1)) := by
  let μ := frameHaar (I := I)
  let z (p : I) (U : Matrix.unitaryGroup I ℂ) := Complex.normSq (U.val k p)
  let A := ∫ U, z i U ^ 2 ∂μ
  let n : ℝ := Fintype.card I
  letI : Nonempty I := ⟨k⟩
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast (Fintype.card_pos (α := I))
  have hm (p : I) : Integrable (fun U => z i U * z p U) μ :=
    frameHaar_row_integrable ((Complex.continuous_normSq.comp (frameHaar_row_continuous k i)).mul
      (Complex.continuous_normSq.comp (frameHaar_row_continuous k p)))
  have he (p : I) : (∫ U, z i U * z p U ∂μ) = if i = p then A else A / 2 := by
    split_ifs with hp
    · subst p
      simp [A, pow_two]
    · have h : A = 2 * (∫ U, z i U * z p U ∂μ) := frameHaar_row_fourth_relation k i p hp
      linarith
  have hsum : (∑ p : I, ∫ U, z i U * z p U ∂μ) = 1 / n := by
    rw [← integral_finset_sum _ (fun j _ => hm j)]
    have hpt (U : Matrix.unitaryGroup I ℂ) : (∑ p : I, z i U * z p U) = z i U := by
      rw [← Finset.mul_sum, frameHaar_row_norm_sum k U, mul_one]
    simp_rw [hpt]
    exact frameHaar_row_second_moment k i
  have hsum' : (n + 1) * (A / 2) = 1 / n := by
    simp_rw [he, show ∀ p : I, (if i = p then A else A / 2) =
        A / 2 + (if i = p then A / 2 else 0) by intro p; split_ifs <;> ring,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    simpa [n, add_mul] using hsum
  have hA : A = 2 / (n * (n + 1)) := by
    apply (eq_div_iff (by positivity : n * (n + 1) ≠ 0)).mpr
    have hp := (eq_div_iff hn.ne').mp hsum'
    linarith only [show A * (n * (n + 1)) = 2 * ((n + 1) * (A / 2) * n) by ring, hp]
  change (∫ U, z i U * z j U ∂μ) = _ / (n * (n + 1))
  rw [he, hA]
  split_ifs <;> ring

private theorem frameHaar_phase_change (k a b c d : I) (α : I → ℂ)
    (hα : ∀ i, Complex.normSq (α i) = 1) :
    let m (U : Matrix.unitaryGroup I ℂ) :=
      U.val k a * star (U.val k b) * U.val k c * star (U.val k d)
    (α a * star (α b) * α c * star (α d)) *
        (∫ U, m U ∂(frameHaar (I := I))) = ∫ U, m U ∂(frameHaar (I := I)) := by
  intro m
  let D := Matrix.diagonal α
  have hD : Dᴴ * D = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    simpa [Pi.star_apply, Complex.star_def, Complex.normSq_eq_conj_mul_self] using
      congrArg Complex.ofReal (hα i)
  let V : Matrix.unitaryGroup I ℂ := ⟨D, Matrix.mem_unitaryGroup_iff'.mpr hD⟩
  have hV (U : Matrix.unitaryGroup I ℂ) (i : I) : (U * V).val k i = U.val k i * α i := by
    change (U.val * D) k i = _
    simp [D]
  have he (U : Matrix.unitaryGroup I ℂ) :
      m (U * V) = (α a * star (α b) * α c * star (α d)) * m U := by
    dsimp only [m]
    simp only [hV, StarMul.star_mul]
    ring
  have h := frameHaar_row_invariant m V
  simpa only [he, integral_const_mul] using h

private theorem frameHaar_unmatched_positive (k a b c d : I) (hab : a ≠ b) (had : a ≠ d) :
    (∫ U, U.val k a * star (U.val k b) * U.val k c * star (U.val k d)
      ∂(frameHaar (I := I))) = 0 := by
  let α (i : I) := if i = a then Complex.I else 1
  have hα (i : I) : Complex.normSq (α i) = 1 := by
    unfold α
    split_ifs <;> simp
  have h := frameHaar_phase_change k a b c d α hα
  dsimp only at h
  let M := ∫ U : Matrix.unitaryGroup I ℂ,
    U.val k a * star (U.val k b) * U.val k c * star (U.val k d) ∂(frameHaar (I := I))
  change (α a * star (α b) * α c * star (α d)) * M = M at h
  have hn : α a * star (α b) * α c * star (α d) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    by_cases hca : c = a
    · norm_num [α, hca, Ne.symm hab, Ne.symm had, Complex.I_mul_I]
    · intro he
      have hi := congrArg Complex.im he
      simp [α, hca, Ne.symm hab, Ne.symm had] at hi
  exact (mul_eq_zero.mp (show
    (α a * star (α b) * α c * star (α d) - 1) * M = 0 by
      rw [sub_mul, one_mul, h, _root_.sub_self])).resolve_left hn

private theorem frameHaar_unmatched_negative (k a b c d : I) (hba : b ≠ a) (hbc : b ≠ c) :
    (∫ U, U.val k a * star (U.val k b) * U.val k c * star (U.val k d)
      ∂(frameHaar (I := I))) = 0 := by
  let μ := frameHaar (I := I)
  let f (U : Matrix.unitaryGroup I ℂ) :=
    U.val k b * star (U.val k a) * U.val k d * star (U.val k c)
  have hf : (∫ U, f U ∂μ) = 0 := frameHaar_unmatched_positive k b a d c hba hbc
  have he (U : Matrix.unitaryGroup I ℂ) :
      U.val k a * star (U.val k b) * U.val k c * star (U.val k d) =
        star (f U) := by simp only [f, StarMul.star_mul, star_star]; ring
  have hcont : Continuous f := by
    exact (((frameHaar_row_continuous k b).mul
      (continuous_star.comp (frameHaar_row_continuous k a))).mul
      (frameHaar_row_continuous k d)).mul
      (continuous_star.comp (frameHaar_row_continuous k c))
  have hint : Integrable f μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hc := (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.integral_comp_comm hint
  change (∫ U, star (f U) ∂μ) = star (∫ U, f U ∂μ) at hc
  simp_rw [he]
  rw [hc, hf, star_zero]

private theorem frameHaar_matched (k a c : I) :
    (∫ U, (Complex.normSq (U.val k a) : ℂ) * (Complex.normSq (U.val k c) : ℂ)
      ∂(frameHaar (I := I))) =
      (if a = c then 2 else 1) / ((Fintype.card I : ℂ) * (Fintype.card I + 1)) := by
  have h (U : Matrix.unitaryGroup I ℂ) :
      (Complex.normSq (U.val k a) : ℂ) * (Complex.normSq (U.val k c) : ℂ) =
        ((Complex.normSq (U.val k a) * Complex.normSq (U.val k c) : ℝ) : ℂ) :=
    (Complex.ofReal_mul _ _).symm
  simp_rw [h]
  refine (integral_ofReal (𝕜 := ℂ) (μ := frameHaar (I := I))
    (f := fun U => Complex.normSq (U.val k a) * Complex.normSq (U.val k c))).trans ?_
  rw [frameHaar_row_fourth_moment]
  by_cases h : a = c <;> simp [h]

/-- The two surviving pairings of four entries on the same Haar row.
The coincident pairings are both counted. -/
theorem frameHaar_row_monomial_fourth (k a b c d : I) :
    (∫ U, U.val k a * star (U.val k b) * U.val k c * star (U.val k d)
      ∂(frameHaar (I := I))) =
      ((if a = b ∧ c = d then 1 else 0) + (if a = d ∧ c = b then 1 else 0)) /
        ((Fintype.card I : ℂ) * (Fintype.card I + 1)) := by
  by_cases hp : a = b ∧ c = d
  · obtain ⟨rfl, rfl⟩ := hp
    have he (U : Matrix.unitaryGroup I ℂ) :
        U.val k a * star (U.val k a) * U.val k c * star (U.val k c) =
          (Complex.normSq (U.val k a) : ℂ) * (Complex.normSq (U.val k c) : ℂ) := by
      simp only [Complex.normSq_eq_conj_mul_self, Complex.star_def]
      ring
    simp_rw [he, frameHaar_matched]
    by_cases h : a = c
    · subst c; norm_num
    · simp [h]
  · by_cases hq : a = d ∧ c = b
    · obtain ⟨rfl, rfl⟩ := hq
      have h : a ≠ c := fun he => hp ⟨he, he.symm⟩
      have he (U : Matrix.unitaryGroup I ℂ) :
          U.val k a * star (U.val k c) * U.val k c * star (U.val k a) =
            (Complex.normSq (U.val k a) : ℂ) * (Complex.normSq (U.val k c) : ℂ) := by
        simp only [Complex.normSq_eq_conj_mul_self, Complex.star_def]
        ring
      simp_rw [he, frameHaar_matched]
      simp [h]
    · simp only [if_neg hp, if_neg hq, add_zero, zero_div]
      by_cases hab : a = b
      · by_cases hcb : c = b
        · have had : d ≠ a := fun h => hp ⟨hab, hcb.trans (hab.symm.trans h.symm)⟩
          have hdc : d ≠ c := fun h => hp ⟨hab, h.symm⟩
          rw [show (fun U : Matrix.unitaryGroup I ℂ =>
            U.val k a * star (U.val k b) * U.val k c * star (U.val k d)) =
            (fun U => U.val k a * star (U.val k d) * U.val k c * star (U.val k b)) by
              funext U; ring]
          exact frameHaar_unmatched_negative k a d c b had hdc
        · have hcd : c ≠ d := fun h => hp ⟨hab, h⟩
          rw [show (fun U : Matrix.unitaryGroup I ℂ =>
            U.val k a * star (U.val k b) * U.val k c * star (U.val k d)) =
            (fun U => U.val k c * star (U.val k b) * U.val k a * star (U.val k d)) by
              funext U; ring]
          exact frameHaar_unmatched_positive k c b a d hcb hcd
      · by_cases had : a = d
        · have hcb : c ≠ b := fun h => hq ⟨had, h⟩
          exact frameHaar_unmatched_negative k a b c d (Ne.symm hab) (Ne.symm hcb)
        · exact frameHaar_unmatched_positive k a b c d hab had

/-- Two quadratic tests on a single shared row contract to the product
of the two traces and the trace of their product. -/
theorem frameHaar_row_quadratic_product (k : I) (A B : Matrix I I ℂ) :
    (∫ U, (U.val * A * U.valᴴ) k k * (U.val * B * U.valᴴ) k k ∂(frameHaar (I := I))) =
      (A.trace * B.trace + (A * B).trace) / ((Fintype.card I : ℂ) * (Fintype.card I + 1)) := by
  let μ := frameHaar (I := I)
  let n : ℂ := (Fintype.card I : ℂ) * (Fintype.card I + 1)
  let f (U : Matrix.unitaryGroup I ℂ) (a b c d : I) :=
    U.val k a * star (U.val k b) * U.val k c * star (U.val k d)
  have hentry (M : Matrix I I ℂ) (U : Matrix.unitaryGroup I ℂ) :
      (U.val * M * U.valᴴ) k k = ∑ a, ∑ b, M a b * (U.val k a * star (U.val k b)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  let g (j : (I × I) × (I × I)) (U : Matrix.unitaryGroup I ℂ) :=
    (A j.1.1 j.1.2 * B j.2.1 j.2.2) * f U j.1.1 j.1.2 j.2.1 j.2.2
  have hpt (U : Matrix.unitaryGroup I ℂ) :
      (U.val * A * U.valᴴ) k k * (U.val * B * U.valᴴ) k k = ∑ j, g j U := by
    simp only [hentry, Fintype.sum_prod_type, g, f]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have hg (j : (I × I) × (I × I)) : Integrable (g j) μ :=
    (show Continuous (g j) from continuous_const.mul
      ((((frameHaar_row_continuous k j.1.1).mul
        (continuous_star.comp (frameHaar_row_continuous k j.1.2))).mul
        (frameHaar_row_continuous k j.2.1)).mul
        (continuous_star.comp (frameHaar_row_continuous k j.2.2)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgint (a b c d : I) :
      (∫ U, g ((a, b), (c, d)) U ∂μ) =
        ((if a = b ∧ c = d then A a b * B c d else 0) +
          (if a = d ∧ c = b then A a b * B c d else 0)) / n := by
    dsimp only [g, f]
    rw [integral_const_mul, frameHaar_row_monomial_fourth]
    dsimp only [n]
    split_ifs <;> ring
  have hstraight (a b c : I) :
      (∑ d : I, if a = b ∧ c = d then A a b * B c d else 0) =
        if a = b then A a b * B c c else 0 := by
    by_cases h : a = b
    · simp [h, Finset.sum_ite_eq]
    · simp [h]
  have hswap (a b c : I) :
      (∑ d : I, if a = d ∧ c = b then A a b * B c d else 0) =
        if c = b then A a b * B c a else 0 := by
    by_cases h : c = b
    · simp [h, Finset.sum_ite_eq]
    · simp [h]
  calc
    _ = ∑ j, ∫ U, g j U ∂μ := by
      simp_rw [hpt]
      exact integral_finset_sum _ (fun j _ => hg j)
    _ = (A.trace * B.trace + (A * B).trace) / n := by
      simp only [Fintype.sum_prod_type, hgint, ← Finset.sum_div, Finset.sum_add_distrib,
        hstraight, hswap]
      congr 1
      simp_rw [show ∀ a b : I, (∑ c : I, if a = b then A a b * B c c else 0) =
        if a = b then A a b * B.trace else 0 by
          intro a b
          by_cases h : a = b <;> simp [h, Matrix.trace, Matrix.diag, Finset.mul_sum]]
      simp [Finset.sum_ite_eq, eq_comm, Matrix.trace, Matrix.diag, Finset.sum_mul, Matrix.mul_apply]

/-- The first quadratic moment, obtained from the two-test formula by
taking the other test to be the identity on the same row. -/
theorem frameHaar_row_quadratic (k : I) (A : Matrix I I ℂ) :
    (∫ U, (U.val * A * U.valᴴ) k k ∂(frameHaar (I := I))) = A.trace / (Fintype.card I : ℂ) := by
  have h := frameHaar_row_quadratic_product k A (1 : Matrix I I ℂ)
  have hunit (U : Matrix.unitaryGroup I ℂ) : (U.val * U.valᴴ) k k = 1 := by
    change (U.val * star U.val) k k = 1
    rw [Matrix.mem_unitaryGroup_iff.mp U.property, Matrix.one_apply_eq]
  simp only [Matrix.mul_one, hunit, mul_one, Matrix.trace_one] at h
  rw [h]
  letI : Nonempty I := ⟨k⟩
  have hn : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := I)).ne'
  have hn₁ : (Fintype.card I : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Fintype.card I)
  field_simp [hn, hn₁]

/-- Averaging the squared entry of a rectangular block over its
left Haar row yields the exact column Gram divided by that row's size. -/
theorem frameHaar_row_rectangular_rate {J : Type*} [Fintype J] [DecidableEq J]
    (k : I) (j : J) (M : Matrix I J ℂ) :
    (∫ U, (Complex.normSq ((U.val * M) k j) : ℂ) ∂(frameHaar (I := I))) =
      (Mᴴ * M) j j / (Fintype.card I : ℂ) := by
  let P := Matrix.single j j (1 : ℂ)
  have hentry (T : Matrix I J ℂ) :
      ((T * P) * Tᴴ) k k = (Complex.normSq (T k j) : ℂ) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [P, Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self, mul_comm]
    · intro l _ hl
      simp [P, hl]
    · simp
  have h (U : Matrix.unitaryGroup I ℂ) :
      (Complex.normSq ((U.val * M) k j) : ℂ) =
        (U.val * (M * P * Mᴴ) * U.valᴴ) k k := by
    rw [← hentry (U.val * M), Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp_rw [h]
  rw [frameHaar_row_quadratic, Matrix.trace_mul_cycle, Matrix.trace_mul_single]
  simp

#print axioms frameHaar_row_second_moment
#print axioms frameHaar_row_fourth_moment
#print axioms frameHaar_row_monomial_fourth
#print axioms frameHaar_row_quadratic_product
#print axioms frameHaar_row_quadratic
#print axioms frameHaar_row_rectangular_rate

end SixBirdsBH.Replica.Scrambling
