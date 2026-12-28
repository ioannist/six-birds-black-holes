import SixBirdsBH.Limits.NativeCutPolynomials

/-! Actual real-coordinate substitution for fixed complex left multiplication.
The coefficients are the entries of the retained suffix matrix. Evaluation,
degree preservation, and properness transfer are derived from the explicit
substitution; no escape estimate or success predicate is supplied as a field. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Limits.NativePolynomialTranslate
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsQGGR SixBirdsBH.Limits.NativeCutPolynomials

variable {ι A B : Type*} [Fintype ι] [Fintype A] [Fintype B]

/-- The real coordinate of T*U as a linear polynomial in U's coordinates. -/
def leftReal (T : Matrix ι ι ℂ) (i j : ι) : Polynomial ι :=
  ∑ k, (MvPolynomial.C (T i k).re * realVariable k j -
    MvPolynomial.C (T i k).im * imagVariable k j)

/-- The imaginary coordinate of T*U as a linear polynomial in U's coordinates. -/
def leftImag (T : Matrix ι ι ℂ) (i j : ι) : Polynomial ι :=
  ∑ k, (MvPolynomial.C (T i k).re * imagVariable k j +
    MvPolynomial.C (T i k).im * realVariable k j)

/-- False selects the real coordinate; true selects the imaginary coordinate,
using exactly the original coordinate convention. -/
def leftCoordinate (T : Matrix ι ι ℂ) (v : Variables ι) : Polynomial ι :=
  if v.2.2 then leftImag T v.1 v.2.1 else leftReal T v.1 v.2.1

@[simp] theorem eval_leftReal (T U : Matrix ι ι ℂ) (i j : ι) :
    MvPolynomial.eval (coordinates U) (leftReal T i j)=((T*U) i j).re := by
  simp [leftReal,realVariable,imagVariable,coordinates,Matrix.mul_apply,Complex.mul_re]

@[simp] theorem eval_leftImag (T U : Matrix ι ι ℂ) (i j : ι) :
    MvPolynomial.eval (coordinates U) (leftImag T i j)=((T*U) i j).im := by
  simp [leftImag,realVariable,imagVariable,coordinates,Matrix.mul_apply,Complex.mul_im]

@[simp] theorem eval_leftCoordinate (T U : Matrix ι ι ℂ) (v : Variables ι) :
    MvPolynomial.eval (coordinates U) (leftCoordinate T v)=coordinates (T*U) v := by
  rcases v with ⟨i,j,b⟩
  cases b <;> simp [leftCoordinate,coordinates]

private theorem constant_variable_degree (a : ℝ) (v : Variables ι) :
    (MvPolynomial.C a * MvPolynomial.X v : Polynomial ι).totalDegree ≤ 1 := by
  simpa only [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X,zero_add] using
    MvPolynomial.totalDegree_mul (MvPolynomial.C a : Polynomial ι) (MvPolynomial.X v)

theorem leftReal_degree (T : Matrix ι ι ℂ) (i j : ι) : (leftReal T i j).totalDegree ≤ 1 := by
  unfold leftReal
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k _
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · exact constant_variable_degree _ _
  · exact constant_variable_degree _ _

theorem leftImag_degree (T : Matrix ι ι ℂ) (i j : ι) : (leftImag T i j).totalDegree ≤ 1 := by
  unfold leftImag
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k _
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · exact constant_variable_degree _ _
  · exact constant_variable_degree _ _

theorem leftCoordinate_degree (T : Matrix ι ι ℂ) (v : Variables ι) :
    (leftCoordinate T v).totalDegree ≤ 1 := by
  unfold leftCoordinate
  split
  · exact leftImag_degree _ _ _
  · exact leftReal_degree _ _ _

/-- The actual substitution, preserving scalar coefficients. -/
def leftTranslate (T : Matrix ι ι ℂ) : Polynomial ι →+* Polynomial ι :=
  MvPolynomial.eval₂Hom MvPolynomial.C (leftCoordinate T)

/-- Exact evaluation after substitution for arbitrary matrices and arbitrary
real polynomials, including the original operational/descriptive quartics. -/
theorem eval_leftTranslate (T U : Matrix ι ι ℂ) (p : Polynomial ι) :
    MvPolynomial.eval (coordinates U) (leftTranslate T p)=
      MvPolynomial.eval (coordinates (T*U)) p := by
  have h : (MvPolynomial.eval (coordinates U)).comp (leftTranslate T)=
      MvPolynomial.eval (coordinates (T*U)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [leftTranslate]
    · intro v
      simp only [RingHom.comp_apply,leftTranslate,MvPolynomial.eval₂Hom_X',MvPolynomial.eval_X]
      exact eval_leftCoordinate T U v
  exact congrArg (fun φ : Polynomial ι →+* ℝ => φ p) h

private theorem substituted_monomial_degree (T : Matrix ι ι ℂ)
    (m : Variables ι →₀ ℕ) (a : ℝ) :
    (leftTranslate T (MvPolynomial.monomial m a)).totalDegree ≤ m.sum (fun _ e => e) := by
  have hp : (m.prod (fun v e => leftCoordinate T v ^ e)).totalDegree ≤ 
      m.sum (fun _ e => e) := by
    unfold Finsupp.prod Finsupp.sum
    apply (MvPolynomial.totalDegree_finset_prod _ _).trans
    apply Finset.sum_le_sum
    intro v _
    apply (MvPolynomial.totalDegree_pow _ _).trans
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (m v) (leftCoordinate_degree T v)
  unfold leftTranslate
  rw [MvPolynomial.eval₂Hom_monomial]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    simpa only [MvPolynomial.totalDegree_C,zero_add] using hp)

/-- A fixed left translate does not increase the actual total degree. This is
uniform in every entry of the retained suffix matrix. -/
theorem leftTranslate_degree (T : Matrix ι ι ℂ) (p : Polynomial ι) :
    (leftTranslate T p).totalDegree ≤ p.totalDegree := by
  have he : leftTranslate T p=
      ∑ m∈p.support,leftTranslate T (MvPolynomial.monomial m (MvPolynomial.coeff m p)) := by
    conv_lhs => rw [p.as_sum]
    simp only [map_sum]
  rw [he]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  exact (substituted_monomial_degree T m _).trans (MvPolynomial.le_totalDegree hm)

/-- The operational cut polynomial remains quartic under the fixed suffix. -/
theorem translated_overlap_degree (T : Matrix ι ι ℂ) (e : ι ≃ (A × B)) (x y : ι) :
    (leftTranslate T (overlapPolynomial e x y)).totalDegree ≤ 4 :=
  (leftTranslate_degree _ _).trans (overlapPolynomial_degree e x y)

/-- The descriptive cut polynomial remains quartic under the fixed suffix. -/
theorem translated_collision_degree (T : Matrix ι ι ℂ) (e : ι ≃ (A × B)) (x y : ι) :
    (leftTranslate T (collisionPolynomial e x y)).totalDegree ≤ 4 :=
  (leftTranslate_degree _ _).trans (collisionPolynomial_degree e x y)

theorem eval_translated_overlap (T U : Matrix ι ι ℂ) (e : ι ≃ (A × B)) (x y : ι) :
    MvPolynomial.eval (coordinates U) (leftTranslate T (overlapPolynomial e x y))=
      overlap e (T*U) x y := by
  rw [eval_leftTranslate,eval_overlapPolynomial]

theorem eval_translated_collision (T U : Matrix ι ι ℂ) (e : ι ≃ (A × B)) (x y : ι) :
    MvPolynomial.eval (coordinates U) (leftTranslate T (collisionPolynomial e x y))=
      collision e (T*U) x y := by
  rw [eval_leftTranslate,eval_collisionPolynomial]

variable [DecidableEq ι]

/-- A right inverse returns the original nonvanishing witness exactly. -/
theorem leftTranslate_inverse_witness (T V W : Matrix ι ι ℂ) (p : Polynomial ι)
    (hTV : T*V=1) :
    MvPolynomial.eval (coordinates (V*W)) (leftTranslate T p)=
      MvPolynomial.eval (coordinates W) p := by
  rw [eval_leftTranslate,←Matrix.mul_assoc,hTV,Matrix.one_mul]

/-- The actual witness for an isometric retained suffix is Tᴴ*W. -/
theorem leftTranslate_adjoint_witness (T W : Matrix ι ι ℂ) (p : Polynomial ι)
    (hT : IsEncoding T) :
    MvPolynomial.eval (coordinates (Tᴴ*W)) (leftTranslate T p)=
      MvPolynomial.eval (coordinates W) p :=
  leftTranslate_inverse_witness T Tᴴ W p (mul_eq_one_comm.mp hT)

/-- The pulled-back witness remains an actual square isometry. -/
theorem adjoint_witness_isometry (T W : Matrix ι ι ℂ)
    (hT : IsEncoding T) (hW : IsEncoding W) : IsEncoding (Tᴴ*W) := by
  have hr : T*Tᴴ=1 := mul_eq_one_comm.mp hT
  change (Tᴴ*W)ᴴ*(Tᴴ*W)=1
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc,←Matrix.mul_assoc T,hr,Matrix.one_mul]
  exact hW

/-- Determinant one is preserved by this explicit pullback. -/
theorem adjoint_witness_determinant (T W : Matrix ι ι ℂ)
    (hT : Matrix.det T=1) (hW : Matrix.det W=1) : Matrix.det (Tᴴ*W)=1 := by
  rw [Matrix.det_mul,Matrix.det_conjTranspose,hT,hW,star_one,mul_one]

/-- Nonvanishing is transferred by an actual witness, rather than by assuming
that the translated polynomial or its zero locus is proper. -/
theorem translated_nonzero_at_adjoint (T W : Matrix ι ι ℂ) (p : Polynomial ι)
    (hT : IsEncoding T) (hp : MvPolynomial.eval (coordinates W) p≠0) :
    MvPolynomial.eval (coordinates (Tᴴ*W)) (leftTranslate T p)≠0 := by
  rw [leftTranslate_adjoint_witness T W p hT]
  exact hp

theorem translated_polynomial_nonzero (T W : Matrix ι ι ℂ) (p : Polynomial ι)
    (hT : IsEncoding T) (hp : MvPolynomial.eval (coordinates W) p≠0) :
    leftTranslate T p≠0 := by
  intro hz
  have hn := translated_nonzero_at_adjoint T W p hT hp
  rw [hz,map_zero] at hn
  exact hn rfl

/-- A proper original zero locus on square isometries stays proper under the
actual fixed left multiplication. The returned witness is displayed. -/
theorem translated_proper_on_isometries (T W : Matrix ι ι ℂ) (p : Polynomial ι)
    (hT : IsEncoding T) (hW : IsEncoding W)
    (hp : MvPolynomial.eval (coordinates W) p≠0) :
    ∃ U : Matrix ι ι ℂ,IsEncoding U ∧
      MvPolynomial.eval (coordinates U) (leftTranslate T p)≠0 :=
  ⟨Tᴴ*W,adjoint_witness_isometry T W hT hW,
    translated_nonzero_at_adjoint T W p hT hp⟩

/-- The stronger properness return on the determinant-one isometry carrier.
All structural conditions are proved for the explicit pulled-back witness. -/
theorem translated_proper_on_special_isometries (T W : Matrix ι ι ℂ) (p : Polynomial ι)
    (hT : IsEncoding T) (hW : IsEncoding W)
    (hdetT : Matrix.det T=1) (hdetW : Matrix.det W=1)
    (hp : MvPolynomial.eval (coordinates W) p≠0) :
    ∃ U : Matrix ι ι ℂ,IsEncoding U ∧ Matrix.det U=1 ∧
      MvPolynomial.eval (coordinates U) (leftTranslate T p)≠0 :=
  ⟨Tᴴ*W,adjoint_witness_isometry T W hT hW,
    adjoint_witness_determinant T W hdetT hdetW,
    translated_nonzero_at_adjoint T W p hT hp⟩

#print axioms eval_leftReal
#print axioms eval_leftImag
#print axioms eval_leftCoordinate
#print axioms leftReal_degree
#print axioms leftImag_degree
#print axioms leftCoordinate_degree
#print axioms eval_leftTranslate
#print axioms leftTranslate_degree
#print axioms translated_overlap_degree
#print axioms translated_collision_degree
#print axioms eval_translated_overlap
#print axioms eval_translated_collision
#print axioms leftTranslate_inverse_witness
#print axioms leftTranslate_adjoint_witness
#print axioms adjoint_witness_isometry
#print axioms adjoint_witness_determinant
#print axioms translated_nonzero_at_adjoint
#print axioms translated_polynomial_nonzero
#print axioms translated_proper_on_isometries
#print axioms translated_proper_on_special_isometries
end SixBirdsBH.Limits.NativePolynomialTranslate
