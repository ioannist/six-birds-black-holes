import SixBirdsBH.Replica.Scrambling.HaarAngularLaw

/-! Average over unitaries fixing the first column. This preserves the
original Haar input while giving an exact unitary action on its orthogonal
complement. -/
noncomputable section
open scoped ENNReal BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace
open Set MeasureTheory MeasureTheory.Measure Metric WithLp

namespace SixBirdsBH.Replica.Scrambling
open SixBirdsQGGR SixBirdsBH.Evaporation

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev GroupOn (I : Type*) [Fintype I] [DecidableEq I] := Matrix.unitaryGroup I ℂ
private abbrev PairIndex (i : I) := {k : I // k ≠ i}
private abbrev FixedIndex (i : I) := {k : I // k = i}

local instance {J : Type*} : MeasurableSpace (CMatrix J J) := borel _
local instance {J : Type*} : BorelSpace (CMatrix J J) := ⟨rfl⟩
local instance {J : Type*} [Fintype J] [DecidableEq J] : IsProbabilityMeasure (frameHaar (I:=J)) :=
  isProbabilityMeasure_frameHaar

private def blockIndex (i : I) : FixedIndex i ⊕ PairIndex i ≃ I := Equiv.sumCompl (· = i)

private def extensionMatrix (i : I) (V : GroupOn (PairIndex i)) : CMatrix I I :=
  relocate (blockIndex i) (Matrix.fromBlocks (1 : CMatrix (FixedIndex i) (FixedIndex i)) 0 0 V.val)

private def extension (i : I) (V : GroupOn (PairIndex i)) : GroupOn I :=
  ⟨extensionMatrix i V,by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    apply relocate_isometry
    change (Matrix.fromBlocks (1 : CMatrix (FixedIndex i) (FixedIndex i)) 0 0 V.val)ᴴ *
      Matrix.fromBlocks (1 : CMatrix (FixedIndex i) (FixedIndex i)) 0 0 V.val = 1
    have hV : V.valᴴ * V.val = 1 := V.property.1
    simp [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,hV,Matrix.fromBlocks_one]⟩

private theorem fixed_chart (i : I) : (blockIndex i).symm i = .inl ⟨i,rfl⟩ := by
  apply (blockIndex i).injective
  simp [blockIndex]

private theorem other_chart (i : I) (j : PairIndex i) : (blockIndex i).symm j.val = .inr j := by
  apply (blockIndex i).injective
  simp [blockIndex]

private theorem fixed_column (i : I) (V : GroupOn (PairIndex i)) (k : I) :
    (extension i V).val k i = if k = i then 1 else 0 := by
  change extensionMatrix i V k i = _
  unfold extensionMatrix relocate
  rw [Matrix.submatrix_apply]
  rw [fixed_chart]
  by_cases hk : k = i
  · subst k
    rw [fixed_chart]
    simp
  · rw [show (blockIndex i).symm k = .inr ⟨k,hk⟩ from other_chart i ⟨k,hk⟩]
    simp [hk]

private theorem fixed_row (i : I) (V : GroupOn (PairIndex i)) (j : PairIndex i) :
    (extension i V).val i j.val = 0 := by
  change extensionMatrix i V i j.val = _
  unfold extensionMatrix relocate
  rw [Matrix.submatrix_apply]
  rw [fixed_chart,other_chart]
  rfl

private theorem other_columns (i : I) (V : GroupOn (PairIndex i)) (j k : PairIndex i) :
    (extension i V).val k.val j.val = V.val k j := by
  change extensionMatrix i V k.val j.val = _
  unfold extensionMatrix relocate
  rw [Matrix.submatrix_apply]
  rw [other_chart,other_chart]
  rfl

set_option maxHeartbeats 600000 in
private theorem extension_continuous (i : I) : Continuous (extension i) := by
  apply continuous_induced_rng.2
  apply continuous_matrix
  intro a b
  change Continuous (fun V : GroupOn (PairIndex i) =>
    Matrix.fromBlocks (1 : CMatrix (FixedIndex i) (FixedIndex i)) 0 0 V.val
      ((blockIndex i).symm a) ((blockIndex i).symm b))
  generalize (blockIndex i).symm a = a'
  generalize (blockIndex i).symm b = b'
  rcases a' with a' | a' <;> rcases b' with b' | b'
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_subtype_val.matrix_elem a' b'

private theorem split_sum {M : Type*} [AddCommMonoid M] (i : I) (f : I → M) :
    ∑ k, f k = f i + ∑ k : PairIndex i, f k.val := by
  letI : Unique (FixedIndex i) := ⟨⟨⟨i,rfl⟩⟩,fun j => Subtype.ext j.property⟩
  rw [← (blockIndex i).sum_comp f,Fintype.sum_sum_type,Fintype.sum_unique]
  rfl

private def projected (i : I) (A : CMatrix I I) : EuclideanSpace ℂ (PairIndex i) :=
  toLp 2 (fun j => A j.val i)

private theorem projected_norm_sq (i : I) (A : CMatrix I I)
    (hH : A.IsHermitian) (hU : IsEncoding A) :
    ‖projected i A‖^2 = 1 - (A i i).re^2 := by
  have he := congrArg (fun B : CMatrix I I => (B i i).re) hU
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq] at he
  rw [split_sum i] at he
  simp only [Complex.add_re,Complex.re_sum,Complex.one_re] at he
  have hv (z : ℂ) : (star z * z).re = ‖z‖^2 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp_rw [hv] at he
  have hi := congrArg Complex.im (hH.apply i i)
  have hz : (A i i).im = 0 := by simp at hi; linarith
  have hr : ‖A i i‖^2 = (A i i).re^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,hz]
    ring
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ j : PairIndex i, ‖A j.val i‖^2) = _
  rw [hr] at he
  linarith

private theorem conjugated_first_row (i : I) (V : GroupOn (PairIndex i)) (A : CMatrix I I) (j : I) :
    ((extension i V).valᴴ * A * (extension i V).val) i j = (A * (extension i V).val) i j := by
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp [Matrix.conjTranspose_apply,fixed_column,apply_ite,ite_mul]

private theorem fixed_diagonal (i : I) (V : GroupOn (PairIndex i)) (A : CMatrix I I) :
    ((extension i V).valᴴ * A * (extension i V).val) i i = A i i := by
  rw [conjugated_first_row,Matrix.mul_apply]
  simp [fixed_column,mul_ite]

private theorem rotated_off_diagonal (i : I) (j : PairIndex i) (V : GroupOn (PairIndex i))
    (A : CMatrix I I) (hA : A.IsHermitian) :
    (((extension i V).valᴴ * A * (extension i V).val) i j.val).re =
      inner ℝ (projected i A) (haarColumn j V) := by
  rw [conjugated_first_row,Matrix.mul_apply,split_sum i]
  simp only [fixed_row, mul_zero, zero_add]
  rw [PiLp.inner_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [other_columns,← hA.apply i k.val]
  change _ = (inner ℂ (A k.val i) (V.val k j)).re
  rw [RCLike.inner_apply,mul_comm]
  rfl

private def conjugation (D : CMatrix I I) (U : GroupOn I) : CMatrix I I := U.valᴴ * D * U.val

private theorem conjugation_hermitian (D : CMatrix I I) (hD : D.IsHermitian) (U : GroupOn I) :
    (conjugation D U).IsHermitian := by
  change (U.valᴴ * D * U.val)ᴴ = _
  simp [conjugation,Matrix.conjTranspose_mul,Matrix.mul_assoc,hD.eq]

private theorem conjugation_isometry (D : CMatrix I I) (hD : D.IsHermitian) (hSq : D*D = 1)
    (U : GroupOn I) : IsEncoding (conjugation D U) := by
  have hU : U.valᴴ * U.val = 1 := U.property.1
  have hU' : U.val * U.valᴴ = 1 := U.property.2
  change (conjugation D U)ᴴ * conjugation D U = 1
  rw [(conjugation_hermitian D hD U).eq]
  calc
    _ = (U.valᴴ*D)*(U.val*U.valᴴ)*D*U.val := by simp only [conjugation,Matrix.mul_assoc]
    _ = _ := by rw [hU',Matrix.mul_one,Matrix.mul_assoc U.valᴴ D D,hSq,Matrix.mul_one,hU]

private theorem conjugation_mul (D : CMatrix I I) (U V : GroupOn I) :
    conjugation D (U*V) = V.valᴴ * conjugation D U * V.val := by
  change (U.val*V.val)ᴴ*D*(U.val*V.val) = _
  simp [conjugation,Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem conjugation_continuous (D : CMatrix I I) : Continuous (conjugation D) :=
  (continuous_subtype_val.matrix_conjTranspose.mul continuous_const).mul continuous_subtype_val

private theorem projected_large (i : I) (A : CMatrix I I) (hA : A.IsHermitian) (hU : IsEncoding A)
    (hz : |(A i i).re| ≤ 1/2) : Real.sqrt 3 / 2 ≤ ‖projected i A‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (projected i A)),projected_norm_sq i A hA hU]
  apply Real.le_sqrt_of_sq_le
  have hs := pow_le_pow_left₀ (abs_nonneg (A i i).re) hz 2
  rw [sq_abs] at hs
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

set_option maxHeartbeats 900000 in
/-- Average over the compact group fixing column i. The two columns retain
their orthogonality and the actual Haar law throughout the small-ball proof. -/
theorem haar_off_diagonal_small_ball [Nonempty I] (D : CMatrix I I) (hD : D.IsHermitian)
    (htrace : D.trace = 0) (hSq : D*D = 1) (i : I) (j : PairIndex i) (ε : ℝ) (hε : 0 ≤ ε) :
    (frameHaar (I:=I)).real {U | |2*(conjugation D U i j.val).re| ≤ ε} ≤
      (2*ε/Real.sqrt 3)*Real.sqrt (Fintype.card (PairIndex i) : ℝ) + 4/(Fintype.card I + 1) := by
  letI : Nonempty (PairIndex i) := ⟨j⟩
  let μ := frameHaar (I:=I)
  let ν := frameHaar (I:=PairIndex i)
  let E : Set (GroupOn I) := {U | |2*(conjugation D U i j.val).re| ≤ ε}
  let H : Set (GroupOn I) := {U | 1/2 < |haarColumnExpectation D i U|}
  let B : Set (GroupOn I) := E \ H
  let S : Set (GroupOn I × GroupOn (PairIndex i)) :=
    {p | p.1 * extension i p.2 ∈ B}
  let c : ℝ := (2*ε/Real.sqrt 3)*Real.sqrt (Fintype.card (PairIndex i) : ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hEntry (k : I) : Continuous (fun U : GroupOn I => (conjugation D U i k).re) :=
    Complex.continuous_re.comp ((conjugation_continuous D).matrix_elem i k)
  have hB : MeasurableSet B :=
    (measurableSet_le (continuous_const.mul (hEntry j.val)).abs.measurable measurable_const).diff
      (measurableSet_lt measurable_const (hEntry i).abs.measurable)
  have hS : MeasurableSet S := (continuous_fst.mul ((extension_continuous i).comp continuous_snd)).measurable hB
  have hfixed (V : GroupOn (PairIndex i)) : μ ((fun U => (U,V)) ⁻¹' S) = μ B :=
    (frameHaar_right_mul (extension i V)).measure_preimage hB.nullMeasurableSet
  have hprob (U : GroupOn I) : ν.real (Prod.mk U ⁻¹' S) ≤ c := by
    let A := conjugation D U
    by_cases hz : 1/2 < |(A i i).re|
    · have he : Prod.mk U ⁻¹' S = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro V hV
        apply hV.2
        change (1/2 : ℝ) < |(conjugation D (U*extension i V) i i).re|
        rw [conjugation_mul,fixed_diagonal]
        exact hz
      rw [he,measureReal_empty]
      exact hc
    · let g := projected i A
      let r : ℝ := ‖g‖
      have hA := conjugation_hermitian D hD U
      have hr := projected_large i A hA (conjugation_isometry D hD hSq U) (le_of_not_gt hz)
      have hr0 : 0 < r := (div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num)).trans_le hr
      let u := r⁻¹ • g
      have hu : ‖u‖ = 1 := by
        change ‖r⁻¹ • g‖ = 1
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
        exact inv_mul_cancel₀ hr0.ne'
      have hsub : Prod.mk U ⁻¹' S ⊆ {V | |inner ℝ u (haarColumn j V)| ≤ ε/(2*r)} := by
        intro V hV
        have h := hV.1
        change |2*(conjugation D (U*extension i V) i j.val).re| ≤ ε at h
        rw [conjugation_mul,rotated_off_diagonal i j V A hA,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at h
        change |inner ℝ (r⁻¹ • g) (haarColumn j V)| ≤ ε/(2*r)
        rw [real_inner_smul_left,abs_mul,abs_of_nonneg (inv_nonneg.mpr hr0.le),
          show ε/(2*r) = r⁻¹*(ε/2) by field_simp [hr0.ne']]
        exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by linarith))
          (inv_nonneg.mpr hr0.le)
      refine (measureReal_mono hsub).trans ((haar_column_real_small_ball j u hu _ (by positivity)).trans ?_)
      have hh : Real.sqrt 3 ≤ 2*r := by linarith
      have hb := div_le_div_of_nonneg_left hε (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3)) hh
      unfold c
      rw [mul_div_assoc]
      gcongr
  have hmass : (μ.prod ν) S = μ B := by
    rw [Measure.prod_apply_symm hS]
    simp [hfixed,lintegral_const,ν]
  have hgood : μ.real B ≤ c := by
    have hprod : (μ.prod ν) S ≤ ENNReal.ofReal c := by
      rw [Measure.prod_apply hS]
      calc
        _ ≤ ∫⁻ _ : GroupOn I, ENNReal.ofReal c ∂μ := by
          apply lintegral_mono
          intro U
          have h := ENNReal.ofReal_le_ofReal (hprob U)
          rwa [Measure.real,ENNReal.ofReal_toReal (measure_ne_top ν _)] at h
        _ = _ := by simp [lintegral_const,μ]
    rw [hmass] at hprod
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod).trans_eq (ENNReal.toReal_ofReal hc)
  have hbad : μ.real H ≤ 4/(Fintype.card I + 1) := haar_column_large_bias D hD htrace hSq i
  have hsub : E ⊆ B ∪ H := by
    intro U hU
    by_cases h : U ∈ H
    · exact Or.inr h
    · exact Or.inl ⟨hU,h⟩
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hgood hbad))

#print axioms haar_off_diagonal_small_ball

end SixBirdsBH.Replica.Scrambling
