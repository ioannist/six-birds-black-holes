import SixBirdsBH.Replica.Gravitational.BohrStreamingDecoder

/-! A same-space unitary extension for the final decoder's Stinespring
columns, with its input memory in the fresh-zero coordinates. -/
noncomputable section
open Matrix Finset SixBirdsQGGR SixBirdsBH.Recovery
open scoped BigOperators Matrix ComplexInnerProductSpace Kronecker

namespace SixBirdsBH.Replica.Gravitational

/-- The columns of the literal matrix encoding form an orthonormal family.
This keeps the actual complex amplitudes when the input is padded. -/
theorem bohr_encoding_columns_orthonormal {I L : Type*}
    [Fintype L] [DecidableEq I] (A : Matrix L I ℂ) (hA : IsEncoding A) :
    Orthonormal ℂ (fun i => (WithLp.toLp 2 (fun p => A p i) : EuclideanSpace ℂ L)) := by
  rw [orthonormal_iff_ite]
  intro i j
  have h := congrArg (fun M : Matrix I I ℂ => M i j) (show Aᴴ * A = 1 from hA)
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply, Matrix.one_apply,
    mul_comm] using h

/-- Padding the input with a zero register and padding the output and
environment only changes their named coordinate embeddings. If the
physical input and output layouts have the same size, an actual unitary
on the full input layout realizes the displayed Stinespring columns. -/
theorem bohr_stinespring_unitary_completion {I O K L : Type*}
    [Fintype I] [Fintype O] [Fintype K] [Fintype L] [DecidableEq I] [DecidableEq L]
    (D : KrausFamily I O K) (placeInput : I ↪ L) (placeOutput : (O × K) ↪ L) :
    ∃ U : EuclideanSpace ℂ L ≃ₗᵢ[ℂ] EuclideanSpace ℂ L,
      (∀ i o k, U (EuclideanSpace.single (placeInput i) 1) (placeOutput (o, k)) = D.op k o i) ∧
      ∀ i p, p ∉ Set.range placeOutput → U (EuclideanSpace.single (placeInput i) 1) p = 0 := by
  classical
  let col (i : I) : EuclideanSpace ℂ L :=
    WithLp.toLp 2 (fun p => ∑ t : O × K, if placeOutput t = p then D.op t.2 t.1 i else 0)
  have hcol (i : I) (o : O) (k : K) :
      col i (placeOutput (o, k)) = D.op k o i := by
    simp [col, placeOutput.injective.eq_iff]
  have hzero (i : I) (p : L) (hp : p ∉ univ.map placeOutput) : col i p = 0 := by
    have hne (t : O × K) : placeOutput t ≠ p := fun h =>
      hp (Finset.mem_map.mpr ⟨t, mem_univ _, h⟩)
    simp only [col, hne, if_false, Finset.sum_const_zero]
  have hOrtho : Orthonormal ℂ col := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (univ.map placeOutput))]
    · rw [Finset.sum_map, Fintype.sum_prod_type_right]
      simp only [hcol]
      have h := congrArg (fun M : Matrix I I ℂ => M i j) D.complete
      simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, mul_comm] using h
    · intro p _ hp
      simp [hzero i p hp]
  obtain ⟨basis, hbasis⟩ := bohr_extend_register_basis placeInput col hOrtho
  have hU (i : I) : basis.repr.symm (EuclideanSpace.single (placeInput i) 1) = col i := by
    rw [basis.repr_symm_single, hbasis]
  refine ⟨basis.repr.symm, fun i o k => ?_, fun i p hp => ?_⟩
  · rw [hU, hcol]
  · rw [hU]
    exact hzero i p (by simpa using hp)

private theorem bohr_kraus_reference_block {I O K R : Type*}
    [Fintype I] [Fintype O] [Fintype K] [Fintype R] [DecidableEq R]
    (A : K → Matrix O I ℂ) (X : Matrix (R × I) (R × I) ℂ)
    (r s : R) (o p : O) :
    krausMap (fun k => (1 : Matrix R R ℂ) ⊗ₖ A k) X (r, o) (s, p) =
      krausMap A (X.submatrix (fun i => (r, i)) (fun i => (s, i))) o p := by
  have hr :
      krausMap (fun k => (1 : Matrix R R ℂ) ⊗ₖ A k) X (r, o) (s, p) =
        ∑ k, ∑ a, ∑ b, A k o a * X (r, a) (s, b) * star (A k p b) := by
    unfold krausMap
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, mul_ite]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    exact Finset.sum_comm
  rw [hr]
  simp only [krausMap, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  exact Finset.sum_comm

/-- Two Kraus presentations that agree on all matrix inputs also
agree on every finite reference, including its off-diagonal blocks. -/
theorem bohr_equal_kraus_with_reference {I O K L R : Type*}
    [Fintype I] [Fintype O] [Fintype K] [Fintype L] [Fintype R] [DecidableEq R]
    (A : K → Matrix O I ℂ) (B : L → Matrix O I ℂ)
    (h : ∀ X, krausMap A X = krausMap B X) (X : Matrix (R × I) (R × I) ℂ) :
    krausMap (fun k => (1 : Matrix R R ℂ) ⊗ₖ A k) X =
      krausMap (fun k => (1 : Matrix R R ℂ) ⊗ₖ B k) X := by
  ext ⟨r, o⟩ ⟨s, p⟩
  rw [bohr_kraus_reference_block, bohr_kraus_reference_block, h]

#print axioms bohr_encoding_columns_orthonormal
#print axioms bohr_stinespring_unitary_completion
#print axioms bohr_equal_kraus_with_reference

end SixBirdsBH.Replica.Gravitational
