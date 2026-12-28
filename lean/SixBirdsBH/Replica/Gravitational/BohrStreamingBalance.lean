import SixBirdsBH.Replica.Gravitational.BohrStreamingCommutator
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! A balanced two-factor decomposition of every special unitary
on one qubit, using real square roots and unitary conjugation. -/
noncomputable section
open Matrix NormedSpace SixBirdsBH.Replica.Scrambling
open scoped Matrix Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

private abbrev OneQubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
private abbrev OneQubitUnitary := Matrix.unitaryGroup (Fin 2) ℂ

private theorem bohr_one_qubit_diagonalize (U : OneQubitUnitary) :
    ∃ (V : OneQubitUnitary) (d : Fin 2 → ℂ),
      U.val = V.val * diagonal d * V.valᴴ := by
  letI : NormedAlgebra ℚ OneQubitMatrix := NormedAlgebra.restrictScalars ℚ ℂ _
  obtain ⟨X, hX, hU⟩ := matrix_unitary_exponential U
  let H : OneQubitMatrix := (-Complex.I) • X
  have hH : H.IsHermitian := by
    change star ((-Complex.I) • X) = (-Complex.I) • X
    rw [star_smul, hX]
    simp [smul_neg]
  have hx : X = Complex.I • H := by
    change X = Complex.I • ((-Complex.I) • X)
    rw [smul_smul, mul_neg, ← pow_two, Complex.I_sq, neg_neg, one_smul]
  let V := hH.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ OneQubitMatrix V
  let a : Fin 2 → ℂ := Complex.ofReal ∘ hH.eigenvalues
  have hH' : H = e (diagonal a) := hH.spectral_theorem
  have he : Continuous e := by
    change Continuous (fun X => V.val * X * V.valᴴ)
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hd : Complex.I • diagonal a = diagonal (fun i => Complex.I * a i) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, h]
  refine ⟨V, exp (fun i => Complex.I * a i), ?_⟩
  rw [← hU, hx, hH', ← map_smul e, hd, ← NormedSpace.map_exp e he, Matrix.exp_diagonal]
  exact Unitary.conjStarAlgAut_apply (S := ℂ) V _

private theorem bohr_unitary_star_mul (A : OneQubitUnitary) : A.valᴴ * A.val = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp A.property

private theorem bohr_unitary_mul_star (A : OneQubitUnitary) : A.val * A.valᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp A.property

private theorem bohr_one_qubit_conj_diagonal (U : OneQubitUnitary) (d : Fin 2 → ℂ) :
    (U.val * diagonal d * U.valᴴ).det = d 0 * d 1 ∧
    (U.val * diagonal d * U.valᴴ).trace = d 0 + d 1 := by
  have hdet := congrArg Matrix.det (bohr_unitary_star_mul U)
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  constructor
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two]
    linear_combination (d 0 * d 1) * hdet
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, bohr_unitary_star_mul, one_mul]
    simp [Matrix.trace, Fin.sum_univ_two]

private theorem bohr_conj_diagonal_swap (d : Fin 2 → ℂ) :
    let P := (Equiv.swap (0 : Fin 2) 1).permMatrix ℂ
    P * diagonal d * Pᴴ = diagonal (fun i => d ((Equiv.swap (0 : Fin 2) 1) i)) := by
  intro P
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, Matrix.mul_apply, Fin.sum_univ_two, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Matrix.diagonal]

private theorem bohr_qubit_trace_det_conjugate (U V : OneQubitUnitary)
    (htr : U.val.trace = V.val.trace) (hdet : U.val.det = V.val.det) :
    ∃ W : OneQubitUnitary, U.val = W.val * V.val * W.valᴴ := by
  obtain ⟨A, a, hU⟩ := bohr_one_qubit_diagonalize U
  obtain ⟨B, b, hV⟩ := bohr_one_qubit_diagonalize V
  rw [hU, hV, (bohr_one_qubit_conj_diagonal A a).2,
    (bohr_one_qubit_conj_diagonal B b).2] at htr
  rw [hU, hV, (bohr_one_qubit_conj_diagonal A a).1,
    (bohr_one_qubit_conj_diagonal B b).1] at hdet
  have hs : (a 0 - b 0) * (a 0 - b 1) = 0 := by
    linear_combination a 0 * htr - hdet
  have join (P : OneQubitUnitary) (hP : P.val * diagonal b * P.valᴴ = diagonal a) :
      ∃ W : OneQubitUnitary, U.val = W.val * V.val * W.valᴴ := by
    refine ⟨A * P * B⁻¹, ?_⟩
    have hW : (A * P * B⁻¹ : OneQubitUnitary).val = A.val * P.val * B.valᴴ := rfl
    rw [hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hU, hV, ← hP]
    have hB := bohr_unitary_star_mul B
    simp only [Matrix.mul_assoc]
    repeat rw [← Matrix.mul_assoc B.valᴴ B.val, hB, one_mul]
  rcases mul_eq_zero.mp hs with h | h
  · have h0 := sub_eq_zero.mp h
    have h1 : a 1 = b 1 := by linear_combination htr - h0
    have hab : a = b := by funext i; fin_cases i <;> assumption
    subst a
    exact join 1 (by simp)
  · have h0 := sub_eq_zero.mp h
    have h1 : a 1 = b 0 := by linear_combination htr - h0
    let P : OneQubitMatrix := (Equiv.swap (0 : Fin 2) 1).permMatrix ℂ
    have hP : Pᴴ * P = 1 := by
      simp [P, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    refine join ⟨P, Matrix.mem_unitaryGroup_iff'.mpr hP⟩ ?_
    refine (bohr_conj_diagonal_swap b).trans (congrArg Matrix.diagonal ?_)
    funext i
    fin_cases i
    · simpa using h0.symm
    · simpa using h1.symm

private theorem bohr_special_unitary_trace (U : OneQubitUnitary) (hU : U.val.det = 1) :
    U.val.trace = ((2 - ‖U.val - 1‖^2 : ℝ) : ℂ) := by
  let A := U.val
  have hg := bohr_unitary_star_mul U
  have hadj : adjugate A = Aᴴ := by
    calc
      adjugate A = adjugate A * (A * Aᴴ) := by rw [bohr_unitary_mul_star U, mul_one]
      _ = Aᴴ := by rw [← Matrix.mul_assoc, adjugate_mul, hU, one_smul, one_mul]
  have hsum : A + Aᴴ = A.trace • (1 : OneQubitMatrix) := by
    rw [← hadj, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.trace, Fin.sum_univ_two, add_comm]
  let C := (A-1)ᴴ * (A-1)
  have hC : C = (2 - A.trace) • (1 : OneQubitMatrix) := by
    dsimp [C]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    calc
      _ = Aᴴ * A + 1 - (A + Aᴴ) := by noncomm_ring
      _ = _ := by
        rw [hg, hsum, sub_smul, two_smul]
  let r := ∑ k : Fin 2, Complex.normSq ((A-1) k 0)
  have hr : 0 ≤ r := Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  have hdiag : C 0 0 = (r : ℂ) := by
    simp only [C, r, Matrix.mul_apply, Complex.ofReal_sum, Matrix.conjTranspose_apply]
    exact Finset.sum_congr rfl (fun k _ => Complex.normSq_eq_conj_mul_self.symm)
  have hprice : 2 - A.trace = (r : ℂ) := by simpa [hC] using hdiag
  have hop : ‖A-1‖^2 = r := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self]
    change ‖C‖ = r
    rw [hC, hprice, norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]
  change A.trace = _
  rw [← show A = U.val from rfl, hop, Complex.ofReal_sub, Complex.ofReal_ofNat]
  linear_combination -hprice

private def bohr_real_qubit_rotation (x y : ℝ) : OneQubitMatrix :=
  !![(x : ℂ), (y : ℂ); -(y : ℂ), (x : ℂ)]

private def bohr_imaginary_qubit_rotation (x y : ℝ) : OneQubitMatrix :=
  !![(x : ℂ), Complex.I * (y : ℂ); Complex.I * (y : ℂ), (x : ℂ)]

private theorem bohr_rotation_pair (x y : ℝ) (hxy : x^2 + y^2 = 1) :
    ∃ (A B : OneQubitUnitary),
      A.val.det = 1 ∧ B.val.det = 1 ∧
      (bohrUnitaryCommutator A B).val.det = 1 ∧
      (bohrUnitaryCommutator A B).val.trace = ((2 - 4*y^4 : ℝ) : ℂ) ∧
      (A.val-1)ᴴ * (A.val-1) = ((2*(1-x) : ℝ) : ℂ) • (1 : OneQubitMatrix) ∧
      (B.val-1)ᴴ * (B.val-1) = ((2*(1-x) : ℝ) : ℂ) • (1 : OneQubitMatrix) := by
  let a := bohr_real_qubit_rotation x y
  let b := bohr_imaginary_qubit_rotation x y
  have hc : (x : ℂ)^2 + (y : ℂ)^2 = 1 := by exact_mod_cast hxy
  have ha : aᴴ * a = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [a, bohr_real_qubit_rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hc | ring
  have hb : bᴴ * b = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [b, bohr_imaginary_qubit_rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hc - (y : ℂ)^2 * Complex.I_sq | ring
  let A : OneQubitUnitary := ⟨a, Matrix.mem_unitaryGroup_iff'.mpr ha⟩
  let B : OneQubitUnitary := ⟨b, Matrix.mem_unitaryGroup_iff'.mpr hb⟩
  have hda : a.det = 1 := by
    simp [a, bohr_real_qubit_rotation, Matrix.det_fin_two]
    linear_combination hc
  have hdb : b.det = 1 := by
    simp [b, bohr_imaginary_qubit_rotation, Matrix.det_fin_two]
    linear_combination hc - (y : ℂ)^2 * Complex.I_sq
  refine ⟨A, B, hda, hdb, ?_, ?_, ?_, ?_⟩
  · change (a * b * aᴴ * bᴴ).det = 1
    simp [Matrix.det_mul, Matrix.det_conjTranspose, hda, hdb]
  · change (a * b * aᴴ * bᴴ).trace = _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]
    simp [a, b, bohr_real_qubit_rotation, bohr_imaginary_qubit_rotation, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination 2 * ((x : ℂ)^2 + (y : ℂ)^2 + 1) * hc +
      (2*(y : ℂ)^4 - 2*(x : ℂ)^2*(y : ℂ)^2) * Complex.I_sq
  · change (a-1)ᴴ * (a-1) = _
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [a, bohr_real_qubit_rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hc | ring
  · change (b-1)ᴴ * (b-1) = _
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [b, bohr_imaginary_qubit_rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hc - (y : ℂ)^2 * Complex.I_sq | ring

private theorem bohr_one_qubit_norm_conjugate (W A : OneQubitUnitary) :
    ‖(W * A * W⁻¹ : OneQubitUnitary).val - 1‖ ≤ ‖A.val - 1‖ := by
  have h : (W * A * W⁻¹ : OneQubitUnitary).val - 1 = W.val * (A.val-1) * W.valᴴ := by
    change W.val * A.val * W.valᴴ - 1 = _
    rw [Matrix.mul_sub, sub_mul, mul_one, bohr_unitary_mul_star W]
  rw [h]
  have hw := matrix_unitary_norm_le_one W
  have ht : ‖W.valᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  calc
    _ ≤ ‖W.val * (A.val-1)‖ * ‖W.valᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖W.val * (A.val-1)‖ := mul_le_of_le_one_right (norm_nonneg _) ht
    _ ≤ ‖W.val‖ * ‖A.val-1‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hw

set_option maxHeartbeats 1000000 in
/-- The factors are within `sqrt ‖U - 1‖` of the identity on the same
qubit, and their commutator is exactly the target, including its phase. -/
theorem bohr_one_qubit_balanced_commutator (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (hU : U.val.det = 1) :
    ∃ (A B : Matrix.unitaryGroup (Fin 2) ℂ),
      A.val.det = 1 ∧ B.val.det = 1 ∧ bohrUnitaryCommutator A B = U ∧
      ‖A.val - 1‖ ≤ Real.sqrt ‖U.val - 1‖ ∧ ‖B.val - 1‖ ≤ Real.sqrt ‖U.val - 1‖ := by
  let d := ‖U.val - 1‖
  have hd : 0 ≤ d := norm_nonneg _
  have hle : d ≤ 2 := (norm_sub_le _ _).trans (by
    rw [norm_one]; linarith [matrix_unitary_norm_le_one U])
  let x := Real.sqrt (1-d/2)
  let y := Real.sqrt (d/2)
  have hx : x^2 = 1-d/2 := Real.sq_sqrt (by linarith)
  have hy : y^2 = d/2 := Real.sq_sqrt (by positivity)
  have hxy : x^2 + y^2 = 1 := by rw [hx, hy]; ring
  obtain ⟨A, B, hda, hdb, hdet, htr, ha, hb⟩ := bohr_rotation_pair x y hxy
  have hmatch : U.val.trace = (bohrUnitaryCommutator A B).val.trace := by
    rw [htr, bohr_special_unitary_trace U hU]
    apply Complex.ofReal_injective.eq_iff.mpr
    change 2-d^2 = 2-4*y^4
    rw [show y^4 = (y^2)^2 by ring, hy]
    ring
  obtain ⟨W, hw⟩ := bohr_qubit_trace_det_conjugate U (bohrUnitaryCommutator A B) hmatch
    (hU.trans hdet.symm)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg (x-1)]
  have hprice : 2*(1-x) ≤ d := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  have hnorm (C : OneQubitUnitary)
      (hc : (C.val-1)ᴴ * (C.val-1) = ((2*(1-x) : ℝ) : ℂ) • (1 : OneQubitMatrix)) :
      ‖C.val-1‖ ≤ Real.sqrt d := by
    have hsq : ‖C.val-1‖^2 = 2*(1-x) := by
      rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, hc, norm_smul, norm_one,
        mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith [Real.sq_sqrt hd, norm_nonneg (C.val-1), Real.sqrt_nonneg d]
  have hdconj (C : OneQubitUnitary) (hc : C.val.det = 1) :
      (W * C * W⁻¹ : OneQubitUnitary).val.det = 1 := by
    change (W.val * C.val * W.valᴴ).det = 1
    rw [Matrix.det_mul, Matrix.det_mul, hc, mul_one, ← Matrix.det_mul,
      bohr_unitary_mul_star, Matrix.det_one]
  refine ⟨W * A * W⁻¹, W * B * W⁻¹, hdconj A hda, hdconj B hdb, ?_, ?_, ?_⟩
  · have hgrp : bohrUnitaryCommutator (W * A * W⁻¹) (W * B * W⁻¹) =
        W * bohrUnitaryCommutator A B * W⁻¹ := by
      simp [bohrUnitaryCommutator, mul_assoc]
    rw [hgrp]
    apply Subtype.ext
    exact hw.symm
  · exact (bohr_one_qubit_norm_conjugate W A).trans (hnorm A ha)
  · exact (bohr_one_qubit_norm_conjugate W B).trans (hnorm B hb)

#print axioms bohr_one_qubit_balanced_commutator

def bohr_flip_qubit : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], Matrix.mem_unitaryGroup_iff'.mpr (by
    change (!![0, 1; 1, 0] : OneQubitMatrix)ᴴ * !![0, 1; 1, 0] = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])⟩

/-- Exact ABC factorization for every special unitary, including diagonal
and degenerate cases. The same three factors act as the identity on the
other branch of a controlled operation. -/
theorem bohr_controlled_special_unitary_factors (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (hU : U.val.det = 1) : ∃ A B C : OneQubitUnitary,
      A*B*C = 1 ∧ A*bohr_flip_qubit*B*bohr_flip_qubit*C = U := by
  obtain ⟨V, d, hdiag⟩ := bohr_one_qubit_diagonalize U
  let F := bohr_flip_qubit
  let T : OneQubitUnitary := V * F * V⁻¹
  let S : OneQubitUnitary := U * T
  have hF : F*F = 1 := by
    apply Subtype.ext
    change (!![0, 1; 1, 0] : OneQubitMatrix) * !![0, 1; 1, 0] = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hFF : T*T = 1 := by
    change V*F*V⁻¹*(V*F*V⁻¹) = 1
    simp only [mul_assoc, ← mul_assoc V⁻¹ V, inv_mul_cancel, one_mul,
      ← mul_assoc F F, hF, mul_inv_cancel]
  have hSdet : S.val.det = F.val.det := by
    change (U.val * (V.val*F.val*V.valᴴ)).det = _
    simp only [Matrix.det_mul, hU, one_mul]
    rw [mul_comm V.val.det F.val.det, mul_assoc, ← Matrix.det_mul, bohr_unitary_mul_star, Matrix.det_one, mul_one]
  have hTval : S.val = V.val * (diagonal d * F.val) * V.valᴴ := by
    change U.val * (V.val * F.val * V.valᴴ) = _
    rw [hdiag]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.valᴴ V.val, bohr_unitary_star_mul, one_mul]
  have htr : S.val.trace = F.val.trace := by
    rw [hTval, Matrix.trace_mul_comm, ← Matrix.mul_assoc, bohr_unitary_star_mul, one_mul]
    change (diagonal d * (!![0, 1; 1, 0] : OneQubitMatrix)).trace = (!![0, 1; 1, 0] : OneQubitMatrix).trace
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨W, hW⟩ := bohr_qubit_trace_det_conjugate S F htr hSdet
  have hS : W * F * W⁻¹ = S := Subtype.ext hW.symm
  refine ⟨W, W⁻¹ * V, V⁻¹, by simp [← mul_assoc], ?_⟩
  calc
    W*F*(W⁻¹*V)*F*V⁻¹ = (W*F*W⁻¹)*(V*F*V⁻¹) := by simp only [mul_assoc]
    _ = U := by rw [hS]; change U*T*T = U; rw [mul_assoc, hFF, mul_one]

#print axioms bohr_controlled_special_unitary_factors

end SixBirdsBH.Replica.Gravitational
