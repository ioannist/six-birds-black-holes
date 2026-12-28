import SixBirdsBH.Replica.Scrambling.MatrixTraceNorm
import SixBirdsQGGR.Foundation.BasisEncoding

/-! A trace-norm lower bound on the overlap of canonical purifications.
The polar alignment also works when the marginal has zero eigenvalues. -/
noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace SixBirdsBH.Closure.Approximate.PurificationOverlap
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling

private theorem conjugated_product {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) (X Y : CMatrix I I) :
    (U.valᴴ*X*U.val)*(U.valᴴ*Y*U.val) = U.valᴴ*(X*Y)*U.val := by
  have hU : U.val*U.valᴴ = 1 := U.property.2
  calc
    _ = U.valᴴ*X*(U.val*U.valᴴ)*Y*U.val := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU,Matrix.mul_one,Matrix.mul_assoc U.valᴴ X Y]

private theorem conjugated_trace {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) (X : CMatrix I I) :
    Matrix.trace (U.valᴴ*X*U.val) = Matrix.trace X := by
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,show U.val*U.valᴴ = 1 from U.property.2,Matrix.one_mul]

set_option maxHeartbeats 800000 in
/-- The squared Hilbert–Schmidt distance of the positive square roots is
at most the trace norm of the density difference. -/
theorem sqrt_difference_trace_le {I : Type*} [Fintype I] [DecidableEq I]
    (P Q : CMatrix I I) (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    let D := CFC.sqrt P - CFC.sqrt Q
    (Matrix.trace (D*D)).re ≤ traceNorm (P-Q) := by
  let X := CFC.sqrt P
  let Y := CFC.sqrt Q
  intro D
  have hx : X.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hy : Y.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)
  have hxx : X*X = P := CFC.sqrt_mul_sqrt_self _ hP.nonneg
  have hyy : Y*Y = Q := CFC.sqrt_mul_sqrt_self _ hQ.nonneg
  have hd : D.IsHermitian := hx.isHermitian.sub hy.isHermitian
  let U := hd.eigenvectorUnitary
  let eig (i : I) := hd.eigenvalues i
  let Z : CMatrix I I := Matrix.diagonal (fun i => (eig i : ℂ))
  let A := U.valᴴ*X*U.val
  let B := U.valᴴ*Y*U.val
  let sign (i : I) : ℝ := if 0 ≤ eig i then 1 else -1
  let S : CMatrix I I := Matrix.diagonal (fun i => (sign i : ℂ))
  let T := U.val*S*U.valᴴ
  have hs : ‖S‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    by_cases h : 0 ≤ eig i <;> simp [sign,h]
  have ht : ‖T‖ ≤ 1 := by
    unfold T
    have hU := matrix_unitary_norm_le_one U
    have hU' : ‖U.valᴴ‖ ≤ 1 := by simpa only [Matrix.l2_opNorm_conjTranspose] using hU
    exact (norm_mul_le _ _).trans (mul_le_one₀ ((norm_mul_le _ _).trans
      (mul_le_one₀ hU (norm_nonneg _) hs)) (norm_nonneg _) hU')
  have hU : U.valᴴ * U.val = 1 := U.property.1
  have hz : U.valᴴ*D*U.val = Z := by
    have hdiag : D = U.val*Z*U.valᴴ := hd.spectral_theorem
    rw [hdiag]
    calc
      _ = (U.valᴴ*U.val)*Z*(U.valᴴ*U.val) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU,Matrix.one_mul,Matrix.mul_one]
  have hab : A-B = Z := by
    rw [← hz]
    change A-B = U.valᴴ*(X-Y)*U.val
    simp only [A,B,Matrix.mul_sub,Matrix.sub_mul]
  have hA : A.PosSemidef := hx.conjTranspose_mul_mul_same U.val
  have hB : B.PosSemidef := hy.conjTranspose_mul_mul_same U.val
  have hdiff : U.valᴴ*(P-Q)*U.val = A*Z + Z*B := by
    rw [← hxx,← hyy,Matrix.mul_sub,Matrix.sub_mul]
    change U.valᴴ*(X*X)*U.val - U.valᴴ*(Y*Y)*U.val = _
    rw [← conjugated_product U X X,← conjugated_product U Y Y]
    change A*A - B*B = _
    rw [← hab]
    simp only [Matrix.mul_sub,Matrix.sub_mul]
    abel
  have htrace : Matrix.trace (T*(P-Q)) = Matrix.trace (S*(A*Z + Z*B)) := by
    rw [← hdiff]
    calc
      _ = Matrix.trace (U.val*(S*(U.valᴴ*(P-Q)))) := by simp only [T,Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.trace_mul_comm U.val]
        simp only [Matrix.mul_assoc]
  have hleft : (Matrix.trace (D*D)).re = ∑ i, (eig i)^2 := by
    rw [← conjugated_trace U (D*D),← conjugated_product U D D,hz]
    simp [Z,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum,pow_two,Complex.mul_re]
  have hright : (Matrix.trace (S*(A*Z + Z*B))).re =
      ∑ i, |eig i| * ((A i i).re + (B i i).re) := by
    simp only [S,Z, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.add_apply, Complex.re_sum, Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,mul_zero,sub_zero]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ eig i
    · simp [sign,hi,abs_of_nonneg hi]
      ring
    · simp [sign,hi,abs_of_nonpos (le_of_not_ge hi)]
      ring
  have hsum : (∑ i, (eig i)^2) ≤ ∑ i, |eig i| * ((A i i).re+(B i i).re) := by
    apply Finset.sum_le_sum
    intro i _
    have ha : 0 ≤ (A i i).re := (RCLike.nonneg_iff.mp hA.diag_nonneg).1
    have hb : 0 ≤ (B i i).re := (RCLike.nonneg_iff.mp hB.diag_nonneg).1
    have hi := congrArg (fun M : CMatrix I I => (M i i).re) hab
    have hd' : (A i i).re - (B i i).re = eig i := by simpa [Z,Complex.sub_re] using hi
    by_cases h : 0 ≤ eig i
    · rw [abs_of_nonneg h]
      nlinarith [mul_nonneg h hb]
    · have h' : eig i ≤ 0 := le_of_not_ge h
      rw [abs_of_nonpos h']
      nlinarith [mul_nonneg (neg_nonneg.mpr h') ha]
  rw [← hleft,← hright,← htrace] at hsum
  exact hsum.trans ((trace_pair_le_traceNorm T _).trans
    (mul_le_of_le_one_left (traceNorm_nonneg_all _) ht))

/-- Real overlap of the two canonical purifications of normalized densities. -/
theorem canonical_overlap_lower {I : Type*} [Fintype I] [DecidableEq I] (ρ σ : Density I) :
    1 - traceNorm (ρ.matrix-σ.matrix)/2 ≤ (Matrix.trace (CFC.sqrt σ.matrix*CFC.sqrt ρ.matrix)).re := by
  have h := sqrt_difference_trace_le ρ.matrix σ.matrix ρ.positive σ.positive
  dsimp only at h
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,
    CFC.sqrt_mul_sqrt_self _ ρ.positive.nonneg,CFC.sqrt_mul_sqrt_self _ σ.positive.nonneg,
    ρ.trace_one,σ.trace_one,Matrix.trace_mul_comm (CFC.sqrt ρ.matrix) (CFC.sqrt σ.matrix)] at h
  simp only [Complex.sub_re,Complex.one_re] at h
  linarith

/-- Put a rectangular purification into canonical square-root form using
only a unitary on its purifier. The basis embedding fixes the output chart. -/
theorem rectangular_purifier_alignment {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (f : I → J) (hf : Function.Injective f) (W : CMatrix J I) :
    ∃ U : Matrix.unitaryGroup J ℂ, U.valᴴ*W = basisEncoding f * CFC.sqrt (Wᴴ*W) := by
  let E := basisEncoding f
  let T := W * Eᴴ
  let S := CFC.sqrt (Wᴴ*W)
  have he : Eᴴ*E = 1 := basisEncoding_isometry f hf
  have hw := Matrix.posSemidef_conjTranspose_mul_self W
  have hs : S*S = Wᴴ*W := CFC.sqrt_mul_sqrt_self _ hw.nonneg
  have hpos : (E*S*Eᴴ).PosSemidef :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Wᴴ*W))).mul_mul_conjTranspose_same E
  have hroot : CFC.abs T = E*S*Eᴴ := by
    change CFC.sqrt (Tᴴ*T) = E*S*Eᴴ
    apply (CFC.sqrt_eq_iff _ _ (Matrix.posSemidef_conjTranspose_mul_self T).nonneg hpos.nonneg).mpr
    have heq : (E*S*Eᴴ)*(E*S*Eᴴ) = E*(S*(Eᴴ*E)*S)*Eᴴ := by simp only [Matrix.mul_assoc]
    rw [heq,he,Matrix.mul_one,hs]
    simp only [T,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  obtain ⟨U,hU⟩ := matrix_polar_exists T
  have hW : W = U.val*(E*S) := by
    have h := congrArg (fun M => M*E) hU
    rw [hroot] at h
    have h₁ : T*E = W := by rw [show T = W*Eᴴ from rfl,Matrix.mul_assoc,he,Matrix.mul_one]
    have h₂ : (U.val*(E*S*Eᴴ))*E = U.val*(E*S) := by
      rw [Matrix.mul_assoc U.val,Matrix.mul_assoc (E*S),he,Matrix.mul_one]
    change (U.val*(E*S*Eᴴ))*E = T*E at h
    rw [h₁,h₂] at h
    exact h.symm
  refine ⟨U,?_⟩
  change U.valᴴ*W = E*S
  rw [hW,← Matrix.mul_assoc,show U.valᴴ*U.val = 1 from U.property.1,Matrix.one_mul]

#print axioms sqrt_difference_trace_le
#print axioms canonical_overlap_lower
#print axioms rectangular_purifier_alignment

end SixBirdsBH.Closure.Approximate.PurificationOverlap
