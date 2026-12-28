import SixBirdsBH.Replica.Gravitational.BohrStreamingPolarRank

/-! Error accounting for replacement of exact unitary streaming blocks
by physical circuit words, before the final trace over garbage. -/
noncomputable section
open Matrix Finset SixBirdsBH.Replica.Scrambling SixBirdsQGGR SixBirdsBH.Recovery
open scoped BigOperators Matrix Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem bohr_mul_unitary_difference (A B C D : Matrix.unitaryGroup I ℂ) :
    ‖(A * C : Matrix.unitaryGroup I ℂ).val - (B * D : Matrix.unitaryGroup I ℂ).val‖ ≤
      ‖A.val - B.val‖ + ‖C.val - D.val‖ := by
  have h : (A * C : Matrix.unitaryGroup I ℂ).val - (B * D : Matrix.unitaryGroup I ℂ).val =
      (A.val - B.val) * C.val + B.val * (C.val - D.val) := by
    change A.val * C.val - B.val * D.val = _
    noncomm_ring
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (matrix_unitary_norm_le_one C))
  · exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (matrix_unitary_norm_le_one B))

set_option maxHeartbeats 600000 in
/-- Every block is compared on the whole charged layout. In particular
the bound does not require the work qubits of preceding approximate
blocks to have returned exactly to zero. -/
theorem bohr_streaming_sequence_operator_error
    (blocks : List (Matrix.unitaryGroup I ℂ × Matrix.unitaryGroup I ℂ)) :
    ‖(blocks.map Prod.fst).prod.val - (blocks.map Prod.snd).prod.val‖ ≤
      (blocks.map (fun p => ‖p.1.val - p.2.val‖)).sum := by
  induction blocks with
  | nil => simp
  | cons p blocks ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have h := bohr_mul_unitary_difference p.1 p.2 (blocks.map Prod.fst).prod
      (blocks.map Prod.snd).prod
    exact h.trans (add_le_add (le_refl ‖p.1.val - p.2.val‖) ih)

private theorem bohr_conjugation_trace_error (U V X : Matrix I I ℂ)
    (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    traceNorm (U * X * Uᴴ - V * X * Vᴴ) ≤ 2 * ‖U - V‖ * traceNorm X := by
  have h : U * X * Uᴴ - V * X * Vᴴ = (U - V) * X * Uᴴ + V * X * (U - V)ᴴ := by
    rw [Matrix.conjTranspose_sub]
    noncomm_ring
  have hu : ‖Uᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have h₁ : traceNorm ((U - V) * X * Uᴴ) ≤ ‖U - V‖ * traceNorm X :=
    ((traceNorm_mul_right _ _).trans (mul_le_of_le_one_right (traceNorm_nonneg_all _) hu)).trans
      (traceNorm_mul_left _ _)
  have h₂ : traceNorm (V * X * (U - V)ᴴ) ≤ ‖U - V‖ * traceNorm X := by
    calc
      _ ≤ traceNorm (V * X) * ‖(U - V)ᴴ‖ := traceNorm_mul_right _ _
      _ ≤ traceNorm X * ‖(U - V)ᴴ‖ := mul_le_mul_of_nonneg_right
        ((traceNorm_mul_left _ _).trans (mul_le_of_le_one_left (traceNorm_nonneg_all X) hV))
          (norm_nonneg _)
      _ = _ := by rw [Matrix.l2_opNorm_conjTranspose, mul_comm]
  rw [h]
  exact (traceNorm_add_le _ _).trans (by linarith)

/-- The unitary operator bound gives twice the error in trace norm
on all matrices and with any finite reference. -/
theorem bohr_streaming_sequence_reference_error {R : Type*} [Fintype R] [DecidableEq R]
    (blocks : List (Matrix.unitaryGroup I ℂ × Matrix.unitaryGroup I ℂ))
    (X : Matrix (R × I) (R × I) ℂ) :
    let U := (1 : Matrix R R ℂ) ⊗ₖ (blocks.map Prod.fst).prod.val
    let V := (1 : Matrix R R ℂ) ⊗ₖ (blocks.map Prod.snd).prod.val
    traceNorm (U * X * Uᴴ - V * X * Vᴴ) ≤
      2 * (blocks.map (fun p => ‖p.1.val - p.2.val‖)).sum * traceNorm X := by
  let A := (blocks.map Prod.fst).prod
  let B := (blocks.map Prod.snd).prod
  let Q : Matrix R R ℂ := 1
  have hQ : ‖Q‖ ≤ 1 := matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup R ℂ)
  have hKronecker (Z : Matrix I I ℂ) : ‖Q ⊗ₖ Z‖ ≤ ‖Z‖ :=
    (matrix_kronecker_opNorm_le Q Z).trans (mul_le_of_le_one_left (norm_nonneg _) hQ)
  have hab : ‖Q ⊗ₖ A.val - Q ⊗ₖ B.val‖ ≤ ‖A.val - B.val‖ := by
    rw [show Q ⊗ₖ A.val - Q ⊗ₖ B.val = Q ⊗ₖ (A.val - B.val) by
      ext ⟨r, i⟩ ⟨s, j⟩
      simp [mul_sub]]
    exact hKronecker _
  refine (bohr_conjugation_trace_error (Q ⊗ₖ A.val) (Q ⊗ₖ B.val) X
    ((hKronecker _).trans (matrix_unitary_norm_le_one A))
    ((hKronecker _).trans (matrix_unitary_norm_le_one B))).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hab.trans (bohr_streaming_sequence_operator_error blocks))
      (by norm_num)) (traceNorm_nonneg_all X)

/-- Discarding the charged garbage registers maintains the same
approximation allowance with the original reference retained. -/
theorem bohr_streaming_sequence_discard_error {R J K : Type*}
    [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (blocks : List (Matrix.unitaryGroup I ℂ × Matrix.unitaryGroup I ℂ))
    (discard : KrausFamily I J K) (X : Matrix (R × I) (R × I) ℂ) :
    let U := (1 : Matrix R R ℂ) ⊗ₖ (blocks.map Prod.fst).prod.val
    let V := (1 : Matrix R R ℂ) ⊗ₖ (blocks.map Prod.snd).prod.val
    traceNorm (krausMap (discard.withReference R).op (U * X * Uᴴ - V * X * Vᴴ)) ≤
      2 * (blocks.map (fun p => ‖p.1.val - p.2.val‖)).sum * traceNorm X := by
  intro U V
  have hGram : (∑ k, ((discard.withReference R).op k)ᴴ * (discard.withReference R).op k) ≤
      (1 : ℝ) • (1 : Matrix (R × I) (R × I) ℂ) := by
    rw [(discard.withReference R).complete, one_smul]
  have h := bohr_rectangular_kraus_trace_norm_bound (discard.withReference R).op
    (by norm_num : (0 : ℝ) ≤ 1) hGram (U * X * Uᴴ - V * X * Vᴴ)
  exact (by simpa only [one_mul] using h : _ ≤ traceNorm (U * X * Uᴴ - V * X * Vᴴ)).trans
    (bohr_streaming_sequence_reference_error blocks X)

#print axioms bohr_streaming_sequence_operator_error
#print axioms bohr_streaming_sequence_reference_error
#print axioms bohr_streaming_sequence_discard_error

end SixBirdsBH.Replica.Gravitational
