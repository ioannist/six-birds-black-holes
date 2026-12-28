import SixBirdsBH.Replica.Scrambling.MatrixTraceNorm
import SixBirdsBH.Replica.Scrambling.MomentNorm

/-! A normalized isometry overlap bounds the induced trace norm of the
channel comparison, uniformly over every finite reference. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace SixBirdsBH.Closure.Approximate.PolarReceiverMetric
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling

variable {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

private theorem opNorm_le_trace_of_pos (A : CMatrix I I) (hA : A.PosSemidef) :
    ‖A‖ ≤ (Matrix.trace A).re := by
  let U := hA.isHermitian.eigenvectorUnitary
  let eval : I → ℝ := hA.isHermitian.eigenvalues
  let D := Matrix.diagonal (fun i => (eval i : ℂ))
  have hspec : A = U.val * D * U.valᴴ := hA.isHermitian.spectral_theorem
  have htrace : (Matrix.trace A).re = ∑ i, eval i := by
    simpa only [eval,Complex.re_sum,Complex.ofReal_re] using
      congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues
  have hD : ‖D‖ ≤ ∑ i, eval i := by
    unfold D
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hA.eigenvalues_nonneg i)).mpr
    intro i
    rw [Complex.norm_real,Real.norm_of_nonneg (hA.eigenvalues_nonneg i)]
    exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hU : ‖U.val‖ ≤ 1 := matrix_unitary_norm_le_one U
  rw [htrace]
  calc
    _ = ‖U.val * D * U.valᴴ‖ := congrArg norm hspec
    _ ≤ ‖U.val * D‖ := by
      rw [← Matrix.l2_opNorm_conjTranspose] at hU
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hU)
    _ ≤ ‖D‖ := (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hU)
    _ ≤ _ := hD

omit [DecidableEq O] in
private theorem isometry_norm_le_one (F : CMatrix O I) (hF : IsEncoding F) : ‖F‖ ≤ 1 := by
  have h := matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup I ℂ)
  change ‖(1 : CMatrix I I)‖ ≤ 1 at h
  have hFF : Fᴴ*F=1 := hF
  rw [← hFF,Matrix.l2_opNorm_conjTranspose_mul_self] at h
  nlinarith [norm_nonneg F]

omit [DecidableEq O] in
/-- In the Hilbert-space norm, the two isometries differ by at most
`sqrt (dim * x)` if their normalized Choi overlap is at least `1 - x/2`. -/
theorem isometry_opNorm_of_overlap (F G : CMatrix O I) (hF : IsEncoding F) (hG : IsEncoding G)
    {x : ℝ}
    (hoverlap : (Fintype.card I : ℝ) * (1 - x/2) ≤ (Matrix.trace (Gᴴ*F)).re) :
    ‖F-G‖ ≤ Real.sqrt ((Fintype.card I : ℝ)*x) := by
  have hX : (Matrix.trace (Fᴴ*G)).re = (Matrix.trace (Gᴴ*F)).re := by
    have he : Matrix.trace (Fᴴ*G) = star (Matrix.trace (Gᴴ*F)) := by
      rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    rw [he,Complex.star_def,Complex.conj_re]
  have hf : Fᴴ*F=1 := hF
  have hg : Gᴴ*G=1 := hG
  have ht := opNorm_le_trace_of_pos _ (Matrix.posSemidef_conjTranspose_mul_self (F-G))
  rw [Matrix.l2_opNorm_conjTranspose_mul_self,Matrix.conjTranspose_sub,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,
    hf,hg,Matrix.trace_one,Complex.sub_re,Complex.sub_re,Complex.sub_re,Complex.natCast_re,hX] at ht
  apply Real.le_sqrt_of_sq_le
  nlinarith only [hoverlap,ht]

private theorem trace_comparison (A B : CMatrix O I) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (X : CMatrix I I) : traceNorm (A*X*Aᴴ - B*X*Bᴴ) ≤ 2*‖A-B‖*traceNorm X := by
  obtain ⟨T,hT,htr⟩ := traceNorm_attained (A*X*Aᴴ - B*X*Bᴴ)
  have hDel (M N : CMatrix O I) (hN : ‖N‖ ≤ 1) :
      ‖Mᴴ*T*N‖ ≤ ‖M‖ := by
    calc
      _ ≤ ‖Mᴴ*T‖*‖N‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖Mᴴ*T‖ := mul_le_of_le_one_right (norm_nonneg _) hN
      _ ≤ ‖M‖ := by
        rw [← Matrix.l2_opNorm_conjTranspose M]
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hT)
  have hD : ‖Aᴴ*T*A - Bᴴ*T*B‖ ≤ 2*‖A-B‖ := by
    have hsplit : Aᴴ*T*A - Bᴴ*T*B = (A-B)ᴴ*T*A + Bᴴ*T*(A-B) := by
      simp only [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub]
      abel
    rw [hsplit,two_mul]
    apply (norm_add_le _ _).trans
    refine add_le_add (hDel (A-B) A hA) ?_
    calc
      _ ≤ ‖Bᴴ*T‖*‖A-B‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖A-B‖ := by
        apply mul_le_of_le_one_left (norm_nonneg _)
        have hB' : ‖Bᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_one₀ hB' (norm_nonneg _) hT)
  rw [← htr,Matrix.mul_sub,Matrix.trace_sub,trace_encoded_pairing,trace_encoded_pairing,
    ← Matrix.trace_sub,← Matrix.sub_mul]
  exact (trace_pair_le_traceNorm _ _).trans
    (mul_le_mul_of_nonneg_right hD (traceNorm_nonneg_all X))

omit [DecidableEq O] in
private theorem reference_norm_le {R : Type*} [Fintype R] [DecidableEq R]
    (F : CMatrix O I) : ‖F ⊗ₖ (1 : CMatrix R R)‖ ≤ ‖F‖ := by
  have hI : ‖(1 : CMatrix R R)‖ ≤ 1 :=
    matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup R ℂ)
  let A : CMatrix (O × R) (I × R) := F ⊗ₖ (1 : CMatrix R R)
  have he : Aᴴ*A = (Fᴴ*F) ⊗ₖ (1 : CMatrix R R) := by
    change (F ⊗ₖ (1 : CMatrix R R))ᴴ * (F ⊗ₖ (1 : CMatrix R R)) = _
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,Matrix.conjTranspose_one,Matrix.one_mul]
  have h := (matrix_kronecker_opNorm_le (Fᴴ*F) (1 : CMatrix R R)).trans
    (mul_le_of_le_one_right (norm_nonneg _) hI)
  rw [← he,Matrix.l2_opNorm_conjTranspose_mul_self,Matrix.l2_opNorm_conjTranspose_mul_self] at h
  by_contra! hlt
  have hpos : 0 < ‖A‖ + ‖F‖ := by linarith [norm_nonneg F]
  nlinarith [mul_pos (sub_pos.mpr hlt) hpos]

/-- The full induced trace-norm bound, with no restriction on the finite
reference dimension, includes the normalized channel error bound. -/
theorem reference_trace_comparison {R : Type*} [Fintype R] [DecidableEq R]
    (F G : CMatrix O I) (hF : IsEncoding F) (hG : IsEncoding G) (X : CMatrix (I × R) (I × R)) :
    traceNorm (((F ⊗ₖ (1 : CMatrix R R)) * X * (F ⊗ₖ (1 : CMatrix R R))ᴴ) -
        ((G ⊗ₖ (1 : CMatrix R R)) * X * (G ⊗ₖ (1 : CMatrix R R))ᴴ)) ≤
      2*‖F-G‖*traceNorm X := by
  let A : CMatrix (O × R) (I × R) := F ⊗ₖ (1 : CMatrix R R)
  let B : CMatrix (O × R) (I × R) := G ⊗ₖ (1 : CMatrix R R)
  have hF' := isometry_norm_le_one F hF
  have hG' := isometry_norm_le_one G hG
  have hA : ‖A‖ ≤ 1 := (reference_norm_le (R:=R) F).trans hF'
  have hB : ‖B‖ ≤ 1 := (reference_norm_le (R:=R) G).trans hG'
  have hd : ‖A-B‖ ≤ ‖F-G‖ := by
    have he : A-B = (F-G) ⊗ₖ (1 : CMatrix R R) := by
      ext i j
      simp [A,B,Matrix.kroneckerMap_apply,sub_mul]
    rw [he]
    exact reference_norm_le (R:=R) (F-G)
  exact (trace_comparison A B hA hB X).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (traceNorm_nonneg_all X))

/-- Half trace distance after the two operators act with the reference idle. -/
def referenceDistance {R : Type*} [Fintype R] [DecidableEq R]
    (F G : CMatrix O I) (X : CMatrix (I × R) (I × R)) : ℝ :=
  let A := F ⊗ₖ (1 : CMatrix R R)
  let B := G ⊗ₖ (1 : CMatrix R R)
  traceNorm (A*X*Aᴴ - B*X*Bᴴ) / 2

theorem reference_distance_le {R : Type*} [Fintype R] [DecidableEq R]
    (F G : CMatrix O I) (hF : IsEncoding F) (hG : IsEncoding G) (X : CMatrix (I × R) (I × R)) :
    referenceDistance F G X ≤ ‖F-G‖ * traceNorm X := by
  have h := reference_trace_comparison F G hF hG X
  unfold referenceDistance
  linarith only [h]

#print axioms isometry_opNorm_of_overlap
#print axioms reference_trace_comparison

end SixBirdsBH.Closure.Approximate.PolarReceiverMetric
