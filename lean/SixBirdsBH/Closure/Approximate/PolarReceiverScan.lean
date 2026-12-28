import SixBirdsQGGR.Foundation.BasisEncoding
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Sort

/-! Complete a prescribed frame by scanning the computational basis. Keep
the given columns, skip zero residuals and fix the phase of added columns. -/
noncomputable section
open scoped BigOperators Matrix InnerProductSpace
open InnerProductSpace

namespace SixBirdsBH.Closure.Approximate.PolarReceiverScan
open SixBirdsQGGR

private abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)

private def col {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) (i : Fin p) : Vec n :=
  WithLp.toLp 2 (fun j => Q j i)

private theorem col_orthonormal {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) (hQ : IsEncoding Q) :
    Orthonormal ℂ (col Q) := by
  rw [orthonormal_iff_ite]
  intro i j
  have h := congrArg (fun M : CMatrix (Fin p) (Fin p) => M i j) hQ
  simpa only [col,PiLp.inner_apply,Complex.inner,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.one_apply,starRingEnd_apply,mul_comm] using h

/-- The scan starts with the supplied frame and then processes the computational
vectors in order from zero. The order refers to the given basis chart. -/
def scanInput {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) : Fin (p+n) → Vec n :=
  Fin.addCases (col Q) (EuclideanSpace.basisFun (Fin n) ℂ)

private theorem scanInput_span {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) :
    Submodule.span ℂ (Set.range (scanInput Q)) = ⊤ := by
  apply top_unique
  rw [← (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.natAdd p,by simp [scanInput]⟩

private theorem gramSchmidt_prefix {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) (hQ : IsEncoding Q)
    (j : Fin (p+n)) (hj : j.val < p) :
    gramSchmidt ℂ (scanInput Q) j = col Q ⟨j.val,hj⟩ := by
  revert hj
  refine WellFounded.induction (C := fun i : Fin (p+n) => ∀ hi : i.val < p,
    gramSchmidt ℂ (scanInput Q) i = col Q ⟨i.val,hi⟩) wellFounded_lt j ?_
  intro j ih hj
  have hj' : Fin.castAdd n ⟨j.val,hj⟩ = j := Fin.ext rfl
  have hjInput : scanInput Q j = col Q ⟨j.val,hj⟩ := calc
    _ = scanInput Q (Fin.castAdd n ⟨j.val,hj⟩) := congrArg (scanInput Q) hj'.symm
    _ = _ := Fin.addCases_left _
  rw [gramSchmidt_def,hjInput]
  apply sub_eq_self.mpr
  apply Finset.sum_eq_zero
  intro i hi
  have hij := Finset.mem_Iio.mp hi
  have hi' : i.val < p := (show i.val < j.val from hij).trans hj
  rw [ih i hij hi',Submodule.starProjection_singleton]
  have hne : (⟨i.val,hi'⟩ : Fin p) ≠ ⟨j.val,hj⟩ := by
    intro h
    exact (ne_of_lt hij) (Fin.ext (congrArg (fun k : Fin p => k.val) h))
  rw [(col_orthonormal Q hQ).2 hne]
  simp

private def nonzeroCoordinates {n : ℕ} (v : Vec n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => v i ≠ 0)

private theorem nonzeroCoordinates_nonempty {n : ℕ} (v : Vec n) (hv : v ≠ 0) :
    (nonzeroCoordinates v).Nonempty := by
  classical
  by_contra! h
  apply hv
  ext i
  by_contra! hvi
  change (v i : ℂ) ≠ 0 at hvi
  have hi : i ∈ nonzeroCoordinates v := by simp [nonzeroCoordinates,hvi]
  rw [h] at hi
  exact Finset.notMem_empty i hi

/-- The phase of a new column is chosen using its least nonzero coordinate. -/
def positivePhase {n : ℕ} (v : Vec n) : ℂ := by
  classical
  exact if h : (nonzeroCoordinates v).Nonempty then
    let z := v ((nonzeroCoordinates v).min' h)
    star z / (‖z‖ : ℂ)
  else 1

private theorem positivePhase_norm {n : ℕ} (v : Vec n) : ‖positivePhase v‖ = 1 := by
  classical
  unfold positivePhase
  split
  · rename_i h
    let i := (nonzeroCoordinates v).min' h
    have hi : v i ≠ 0 := by
      simpa [nonzeroCoordinates] using (nonzeroCoordinates v).min'_mem h
    change ‖star (v i) / (‖v i‖ : ℂ)‖ = 1
    rw [norm_div,norm_star,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hi)]
  · exact norm_one

/-- The selected coordinate really is the first nonzero coordinate, and becomes
strictly positive real after the phase is applied. -/
theorem first_coordinate_positive {n : ℕ} (v : Vec n) (hv : v ≠ 0) :
    let i := (nonzeroCoordinates v).min' (nonzeroCoordinates_nonempty v hv)
    (∀ j < i, v j = 0) ∧ (positivePhase v • v) i = (‖v i‖ : ℂ) ∧ 0 < ‖v i‖ := by
  classical
  intro i
  let h := nonzeroCoordinates_nonempty v hv
  have hi : v i ≠ 0 := by
    simpa [i,nonzeroCoordinates] using (nonzeroCoordinates v).min'_mem h
  refine ⟨?_,?_,norm_pos_iff.mpr hi⟩
  · intro j hj
    by_contra! hne
    exact (not_le_of_gt hj) ((nonzeroCoordinates v).min'_le j (by simp [nonzeroCoordinates,hne]))
  · have hnorm : (‖v i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hi
    have hz : (star (v i)) * v i = (‖v i‖ : ℂ)^2 := by
      rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
    simp only [positivePhase,dif_pos h,PiLp.smul_apply,smul_eq_mul]
    change star (v i) / (‖v i‖ : ℂ) * v i = _
    rw [div_mul_eq_mul_div,hz,pow_two,mul_div_cancel_right₀ _ hnorm]

private def normalized {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) : Fin (p+n) → Vec n :=
  gramSchmidtNormed ℂ (scanInput Q)

/-- The scan makes no phase change to the original frame columns. -/
def scanColumn {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) (j : Fin (p+n)) : Vec n :=
  if j.val < p then normalized Q j else positivePhase (normalized Q j) • normalized Q j

theorem scanColumn_prefix {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) (hQ : IsEncoding Q)
    (i : Fin p) : scanColumn Q (i.castAdd n) = col Q i := by
  have hi : (i.castAdd n).val < p := i.isLt
  have ho := (col_orthonormal Q hQ).1 i
  simp only [scanColumn,if_pos hi,normalized,gramSchmidtNormed,gramSchmidt_prefix Q hQ _ hi,
    show (⟨(i.castAdd n).val,hi⟩ : Fin p) = i from Fin.ext rfl,ho,RCLike.ofReal_one,inv_one,one_smul]

private def pivots {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) : Finset (Fin (p+n)) := by
  classical
  exact Finset.univ.filter (fun i => normalized Q i ≠ 0)

private theorem mem_pivots {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) (j : Fin (p+n)) :
    j ∈ pivots Q ↔ normalized Q j ≠ 0 := by
  classical
  simp [pivots]

private def scale {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) (j : Fin (p+n)) : ℂ :=
  if j.val < p then 1 else positivePhase (normalized Q j)

private theorem scale_norm {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) (j : Fin (p+n)) :
    ‖scale Q j‖ = 1 := by
  unfold scale
  split
  · exact norm_one
  · exact positivePhase_norm _

private theorem scanColumn_smul {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) (j : Fin (p+n)) :
    scanColumn Q j = scale Q j • normalized Q j := by
  unfold scanColumn scale
  split <;> simp_all

private theorem scanColumn_line {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) (j : Fin (p+n)) :
    (ℂ ∙ scanColumn Q j) = ℂ ∙ gramSchmidt ℂ (scanInput Q) j := by
  have hs : IsUnit (scale Q j) := isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [scale_norm]; exact one_ne_zero))
  rw [scanColumn_smul,Submodule.span_singleton_smul_eq hs,normalized,gramSchmidtNormed]
  by_cases h : gramSchmidt ℂ (scanInput Q) j = 0
  · simp [h]
  · have hn : algebraMap ℝ ℂ ‖gramSchmidt ℂ (scanInput Q) j‖ ≠ 0 :=
      (RCLike.ofReal_ne_zero (K:=ℂ)).2 (norm_ne_zero_iff.mpr h)
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hn)) _

/-- Normalization and phase fixing preserve each projection. A zero residual
contributes the zero projection, so dropping it gives the same scan. -/
theorem scan_residual {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) (j : Fin (p+n)) :
    gramSchmidt ℂ (scanInput Q) j =
      scanInput Q j - ∑ i ∈ Finset.Iio j, (ℂ ∙ scanColumn Q i).starProjection (scanInput Q j) := by
  simp only [scanColumn_line,gramSchmidt_def ℂ (scanInput Q) j]

private theorem scan_orthonormal {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) :
    Orthonormal ℂ (fun j : pivots Q => scanColumn Q j) := by
  let f (j : pivots Q) : Vec n := normalized Q j
  let e (j : pivots Q) : { i : Fin (p+n) // normalized Q i ≠ 0 } :=
    ⟨j.val,(mem_pivots Q j.val).mp j.property⟩
  have he : Function.Injective e := by
    intro a b h
    exact Subtype.ext (congrArg (fun j : { i : Fin (p+n) // normalized Q i ≠ 0 } => j.val) h)
  have ho : Orthonormal ℂ f := (gramSchmidtNormed_orthonormal' (𝕜:=ℂ) (scanInput Q)).comp e he
  constructor
  · intro j
    change ‖scanColumn Q j.val‖ = 1
    rw [scanColumn_smul,norm_smul,scale_norm,one_mul]
    exact ho.1 j
  · intro i j hij
    change ⟪scanColumn Q i.val, scanColumn Q j.val⟫_ℂ = 0
    rw [scanColumn_smul Q i,scanColumn_smul Q j,inner_smul_left,inner_smul_right]
    change _ * (_ * inner ℂ (f i) (f j)) = _
    rw [ho.2 hij,mul_zero,mul_zero]

private theorem scan_spans {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) :
    ⊤ ≤ Submodule.span ℂ (Set.range (fun j : pivots Q => scanColumn Q j)) := by
  have hs : Submodule.span ℂ (Set.range (normalized Q)) = ⊤ :=
    (span_gramSchmidtNormed_range (𝕜:=ℂ) (scanInput Q)).trans
      ((span_gramSchmidt ℂ (scanInput Q)).trans (scanInput_span Q))
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  by_cases hj : normalized Q j = 0
  · change normalized Q j ∈ _
    rw [hj]
    exact Submodule.zero_mem _
  · let i : pivots Q := ⟨j,(mem_pivots Q j).mpr hj⟩
    have hmem : scanColumn Q i ∈ Submodule.span ℂ (Set.range (fun j : pivots Q => scanColumn Q j)) :=
      Submodule.subset_span (Set.mem_range_self i)
    have hne : scale Q j ≠ 0 := by
      intro h
      have hn := scale_norm Q j
      rw [h,norm_zero] at hn
      exact zero_ne_one hn
    rw [scanColumn_smul] at hmem
    change normalized Q j ∈ _
    simpa only [i,inv_smul_smul₀ hne] using Submodule.smul_mem _ (scale Q j)⁻¹ hmem

private def survivorBasis {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) : OrthonormalBasis (pivots Q) ℂ (Vec n) :=
  OrthonormalBasis.mk (scan_orthonormal Q) (scan_spans Q)

private theorem card_pivots {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) : (pivots Q).card = n := by
  have h := Module.finrank_eq_card_basis (survivorBasis Q).toBasis
  simpa [finrank_euclideanSpace] using h.symm

private theorem prefix_pivot {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) (hQ : IsEncoding Q)
    (j : Fin (p+n)) (hj : j.val < p) : j ∈ pivots Q := by
  let i : Fin p := ⟨j.val,hj⟩
  have he : i.castAdd n = j := Fin.ext rfl
  have h := scanColumn_prefix Q hQ i
  rw [he,scanColumn,if_pos hj] at h
  rw [mem_pivots,h]
  exact norm_ne_zero_iff.mp (by rw [(col_orthonormal Q hQ).1 i]; exact one_ne_zero)

private def pivotOrder {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) : Fin n ≃o pivots Q :=
  (pivots Q).orderIsoOfFin (card_pivots Q)

/-- No prefix position is removed by zero filtering. Counting the indices
strictly before a given original column recovers that column's original rank. -/
private theorem pivotOrder_prefix {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) (hQ : IsEncoding Q)
    (hp : p ≤ n) (i : Fin p) : (pivotOrder Q (i.castLE hp)).val = i.castAdd n := by
  let t : pivots Q := ⟨i.castAdd n,prefix_pivot Q hQ _ i.isLt⟩
  let r := (pivotOrder Q).symm t
  let e : Fin i.val ≃ Set.Iio t :=
    { toFun := fun k =>
        let j : Fin (p+n) := ⟨k.val,by omega⟩
        ⟨⟨j,prefix_pivot Q hQ j (k.isLt.trans i.isLt)⟩,k.isLt⟩
      invFun := fun k => ⟨k.val.val.val,k.property⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext (Fin.ext rfl)) }
  let o : Set.Iio r ≃ Set.Iio t := (pivotOrder Q).toEquiv.subtypeEquiv (fun j => by
    have ht : pivotOrder Q r = t := (pivotOrder Q).apply_symm_apply t
    change j < r ↔ pivotOrder Q j < t
    rw [← ht,OrderIso.lt_iff_lt])
  have hc := Fintype.card_congr (e.trans o.symm)
  rw [Fintype.card_fin,Fintype.card_Iio,Fin.card_Iio] at hc
  have hr : r = i.castLE hp := Fin.ext hc.symm
  rw [← hr]
  exact congrArg Subtype.val ((pivotOrder Q).apply_symm_apply t)

/-- The unitary frame retains the input columns and orders the surviving
computational-basis residuals by their original scan positions. -/
def completedFrame {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) : Matrix.unitaryGroup (Fin n) ℂ :=
  let a := EuclideanSpace.basisFun (Fin n) ℂ
  let b := (survivorBasis Q).reindex (pivotOrder Q).symm.toEquiv
  ⟨a.toBasis.toMatrix b,a.toMatrix_orthonormalBasis_mem_unitary b⟩

theorem completed_frame_prefix {p n : ℕ} (Q : CMatrix (Fin n) (Fin p)) (hQ : IsEncoding Q)
    (hp : p ≤ n) : (completedFrame Q).val * basisEncoding (fun i : Fin p => i.castLE hp) = Q := by
  ext j i
  rw [mul_basisEncoding]
  change ((EuclideanSpace.basisFun (Fin n) ℂ).repr
    ((survivorBasis Q).reindex (pivotOrder Q).symm.toEquiv (i.castLE hp))) j = _
  rw [OrthonormalBasis.reindex_apply,survivorBasis,OrthonormalBasis.coe_mk]
  change ((EuclideanSpace.basisFun (Fin n) ℂ).repr
    (scanColumn Q (pivotOrder Q (i.castLE hp)).val)) j = _
  rw [pivotOrder_prefix Q hQ hp,scanColumn_prefix Q hQ]
  rfl

/-- The prescribed unitary is completed_target times adjoint completed_source. -/
def scanAlignment {p n : ℕ} (Q E : CMatrix (Fin n) (Fin p)) : Matrix.unitaryGroup (Fin n) ℂ :=
  completedFrame E * (completedFrame Q)⁻¹

theorem scan_alignment_columns {p n : ℕ} (Q E : CMatrix (Fin n) (Fin p)) (hp : p ≤ n)
    (hQ : IsEncoding Q) (hE : IsEncoding E) : (scanAlignment Q E).val * Q = E := by
  let U := completedFrame Q
  let V := completedFrame E
  have hU : U.valᴴ * U.val = 1 := U.property.1
  change (V.val * U.valᴴ) * Q = E
  rw [← completed_frame_prefix Q hQ hp]
  change (V.val * U.valᴴ) * (U.val * basisEncoding (fun i : Fin p => i.castLE hp)) = E
  rw [Matrix.mul_assoc V.val,← Matrix.mul_assoc U.valᴴ,hU,Matrix.one_mul]
  exact completed_frame_prefix E hE hp

#print axioms first_coordinate_positive
#print axioms scan_residual
#print axioms completed_frame_prefix
#print axioms scan_alignment_columns

end SixBirdsBH.Closure.Approximate.PolarReceiverScan
