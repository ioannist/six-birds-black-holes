import SixBirdsBH.Replica.Gravitational.ReplicaDiskOverlap

/-!
# Graded Klein Ordering, Vertex Phases, Heated Words, Parity Selection, and CFH Closing Seams

Establishes the finite graded-algebra and heated-word identities for the coupled two-JT
thermofield double preparation:
1. `oppositeTwist_odd_left1`, `oppositeTwist_odd_left2`, `oppositeTwist_even_fixed`:
   applying the opposite-boundary twist `Z = (1/√2)(1 + i Γ₁ ⊗ₖ Γ₂)` maps the untwisted odd
   opposite action `a ⊗ₖ Γ₂` to `(i Γ₁ a) ⊗ₖ 1`, placing both physical boundaries `1R` and `1L`
   in the first standard factor `A`.
2. `vertexPhase` (`σ_n = (-i)^n (-1)^{n(n-1)/2}`): exact even/odd values (`1` / `-i`), unit norm,
   and cancellation `star (vertexPhase m) * vertexPhase n = 1` on matching parities `m % 2 = n % 2`.
3. `heatedWord_leftFactor_eq_vertexPhase`: exact Klein factorization of heated hopping words
   `W₁^Klein(w) = (λ^k σ_k) • W₁^raw(w) * Γ₁^k` without deleting odd-length words.
4. `heatedWord_overlap_parity_zero`, `heatedWord_leftFactor_overlap_eq_raw`, and
   `all_odd_cycle_branch_witness`: exact trace parity selection (`m % 2 = n % 2`), phase and
   grading cancellation on every surviving pair (including all-odd branches), and a concrete
   nonzero all-odd witness.
5. `cfhClosingSign` (`(-1)^{n+1}`), `cfhSeamMatrix2_sq` (`T₂² = -I`), and
   `physicalPartialCycle_pow_eq_one` (`S_{A,n+1}^{n+1} = I`), keeping fermionic field seam
   holonomy and ordinary Hilbert cycle permutations cleanly separated.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.ReplicaSewing

open Matrix Finset SixBirdsBH.Replica SixBirdsBH.Replica.Gravitational.JtCoupledTfdReplica
open SixBirdsBH.Replica.Gravitational.JtDysonAndEnsembleReturn
open SixBirdsBH.Replica.Gravitational.GradedTfdInteraction
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator

/-! ### Section 1: Grading Parity and Physical Opposite-Boundary Twist -/

section GradingTwist

/-- Operator `M` is even under grading `Γ` when `Γ * M = M * Γ`. -/
def IsEvenOp {P : Type*} [Fintype P] [DecidableEq P] (Γ M : Matrix P P ℂ) : Prop :=
  Γ * M = M * Γ

/-- Operator `M` is odd under grading `Γ` when `Γ * M = -(M * Γ)`. -/
def IsOddOp {P : Type*} [Fintype P] [DecidableEq P] (Γ M : Matrix P P ℂ) : Prop :=
  Γ * M = -(M * Γ)

private theorem grade_hermitian' {P : Type*} [Fintype P] [DecidableEq P] (parity : P → Bool) :
    (GradedTfdInteraction.grade parity).IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  funext i
  change star (if parity i then (-1 : ℂ) else 1) = _
  split <;> simp

/-- Diagonal `±1` grading squares to the identity. -/
theorem grade_mul_self {P : Type*} [Fintype P] [DecidableEq P] (parity : P → Bool) :
    GradedTfdInteraction.grade parity * GradedTfdInteraction.grade parity = 1 := by
  rw [GradedTfdInteraction.grade, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    split <;> norm_num
  · simp [h]

/-- Powers of a diagonal `±1` grading depend only on parity: `(GradedTfdInteraction.grade p)^(2*m) = 1`. -/
theorem grade_pow_two_mul {P : Type*} [Fintype P] [DecidableEq P] (parity : P → Bool) (m : ℕ) :
    GradedTfdInteraction.grade parity ^ (2 * m) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, ih, one_mul, sq, grade_mul_self]

/-- Odd powers of a diagonal `±1` grading equal `GradedTfdInteraction.grade p`. -/
theorem grade_pow_two_mul_add_one {P : Type*} [Fintype P] [DecidableEq P] (parity : P → Bool) (m : ℕ) :
    GradedTfdInteraction.grade parity ^ (2 * m + 1) = GradedTfdInteraction.grade parity := by
  rw [pow_succ, grade_pow_two_mul, one_mul]

/-- Matching parities satisfy `(GradedTfdInteraction.grade p)^(m + n) = 1`. -/
theorem grade_pow_add_eq_one {P : Type*} [Fintype P] [DecidableEq P] (parity : P → Bool)
    {m n : ℕ} (hpar : m % 2 = n % 2) :
    GradedTfdInteraction.grade parity ^ (m + n) = 1 := by
  have heven : 2 ∣ (m + n) := by omega
  rcases heven with ⟨k, hk⟩
  rw [hk]
  exact grade_pow_two_mul parity k

/-- The adjoint of an odd operator under a Hermitian grading is odd. -/
theorem isOddOp_conjTranspose {P : Type*} [Fintype P] [DecidableEq P] {Γ M : Matrix P P ℂ}
    (hΓ : Γ.IsHermitian) (hM : IsOddOp Γ M) : IsOddOp Γ Mᴴ := by
  unfold IsOddOp at hM ⊢
  have h := congrArg Matrix.conjTranspose hM
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, hΓ.eq] at h
  rw [← neg_neg (Γ * Mᴴ), ← h]

/-- Evenness is preserved by the matrix exponential `exp (c • H)`. -/
theorem isEvenOp_exp {P : Type*} [Fintype P] [DecidableEq P] (parity : P → Bool)
    {H : Matrix P P ℂ} (hH : IsEvenOp (GradedTfdInteraction.grade parity) H) (c : ℂ) :
    IsEvenOp (GradedTfdInteraction.grade parity) (NormedSpace.exp (c • H)) := by
  letI : NormedAlgebra ℚ (Matrix P P ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let g : (Matrix P P ℂ)ˣ :=
    ⟨GradedTfdInteraction.grade parity, GradedTfdInteraction.grade parity, grade_mul_self parity, grade_mul_self parity⟩
  have hconj : (g : Matrix P P ℂ) * (c • H) * ((g⁻¹ : (Matrix P P ℂ)ˣ) : Matrix P P ℂ) = c • H := by
    change GradedTfdInteraction.grade parity * (c • H) * GradedTfdInteraction.grade parity = c • H
    rw [Matrix.mul_smul, hH, Matrix.smul_mul, Matrix.mul_assoc, grade_mul_self, Matrix.mul_one]
  have hexp := NormedSpace.exp_units_conj g (c • H)
  rw [hconj] at hexp
  have hmul := congrArg (· * (g : Matrix P P ℂ)) hexp.symm
  change GradedTfdInteraction.grade parity * NormedSpace.exp (c • H) * GradedTfdInteraction.grade parity * GradedTfdInteraction.grade parity =
    NormedSpace.exp (c • H) * GradedTfdInteraction.grade parity at hmul
  rw [Matrix.mul_assoc _ (GradedTfdInteraction.grade parity) (GradedTfdInteraction.grade parity), grade_mul_self, Matrix.mul_one] at hmul
  exact hmul

/-- Physical opposite-boundary twist `Z₁₂ = (1/√2)(1 + i Γ₁ ⊗ₖ Γ₂) = exp((i π / 4) Γ₁₂)`. -/
def oppositeTwist {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (p₁ : A → Bool) (p₂ : B → Bool) : Matrix (A × B) (A × B) ℂ :=
  (((1 / Real.sqrt 2 : ℝ) : ℂ)) •
    ((1 : Matrix (A × B) (A × B) ℂ) + Complex.I • Matrix.kroneckerMap (· * ·) (GradedTfdInteraction.grade p₁) (GradedTfdInteraction.grade p₂))

/-- The opposite-boundary twist is unitary: `Z₁₂ * Z₁₂ᴴ = 1` and `Z₁₂ᴴ * Z₁₂ = 1`. -/
theorem oppositeTwist_unitary {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (p₁ : A → Bool) (p₂ : B → Bool) :
    oppositeTwist p₁ p₂ * (oppositeTwist p₁ p₂)ᴴ = 1 ∧
    (oppositeTwist p₁ p₂)ᴴ * oppositeTwist p₁ p₂ = 1 := by
  set Γ₁₂ : Matrix (A × B) (A × B) ℂ := Matrix.kroneckerMap (· * ·) (GradedTfdInteraction.grade p₁) (GradedTfdInteraction.grade p₂)
  have hΓ₁₂_herm : Γ₁₂ᴴ = Γ₁₂ := by
    simp only [Γ₁₂, Matrix.conjTranspose_kronecker, (grade_hermitian' p₁).eq, (grade_hermitian' p₂).eq]
  have hΓ₁₂_sq : Γ₁₂ * Γ₁₂ = 1 := by
    rw [show Γ₁₂ * Γ₁₂ = Matrix.kroneckerMap (· * ·) (GradedTfdInteraction.grade p₁ * GradedTfdInteraction.grade p₁) (GradedTfdInteraction.grade p₂ * GradedTfdInteraction.grade p₂) from
      (Matrix.mul_kronecker_mul _ _ _ _).symm, grade_mul_self, grade_mul_self]
    exact Matrix.one_kronecker_one
  have hs2 : (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [hr]; push_cast; rfl
  have hct : (oppositeTwist p₁ p₂)ᴴ =
      (((1 / Real.sqrt 2 : ℝ) : ℂ)) • (1 - Complex.I • Γ₁₂) := by
    unfold oppositeTwist
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, hΓ₁₂_herm]
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hprod1 : (1 + Complex.I • Γ₁₂) * (1 - Complex.I • Γ₁₂) = (2 : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_smul, smul_smul, hΓ₁₂_sq,
      Complex.I_mul_I]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hprod2 : (1 - Complex.I • Γ₁₂) * (1 + Complex.I • Γ₁₂) = (2 : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_smul, smul_smul, hΓ₁₂_sq,
      Complex.I_mul_I]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  constructor
  · rw [hct]; unfold oppositeTwist
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2, hprod1, smul_smul]
    norm_num
  · rw [hct]; unfold oppositeTwist
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2, hprod2, smul_smul]
    norm_num

/-- **Physical `1L` boundary locality:** the opposite-boundary twist maps the untwisted odd
opposite action `a ⊗ₖ Γ₂` to `(i Γ₁ a) ⊗ₖ 1`, placing both `1R` and `1L` strictly in factor `A`. -/
theorem oppositeTwist_odd_left1 {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (p₁ : A → Bool) (p₂ : B → Bool) {a : Matrix A A ℂ} (ha : IsOddOp (GradedTfdInteraction.grade p₁) a) :
    oppositeTwist p₁ p₂ * Matrix.kroneckerMap (· * ·) a (GradedTfdInteraction.grade p₂) * (oppositeTwist p₁ p₂)ᴴ =
      Matrix.kroneckerMap (· * ·) (Complex.I • (GradedTfdInteraction.grade p₁ * a)) (1 : Matrix B B ℂ) := by
  set Γ₁₂ : Matrix (A × B) (A × B) ℂ := Matrix.kroneckerMap (· * ·) (GradedTfdInteraction.grade p₁) (GradedTfdInteraction.grade p₂)
  set X : Matrix (A × B) (A × B) ℂ := Matrix.kroneckerMap (· * ·) a (GradedTfdInteraction.grade p₂)
  have hΓ₁₂_herm : Γ₁₂ᴴ = Γ₁₂ := by
    simp only [Γ₁₂, Matrix.conjTranspose_kronecker, (grade_hermitian' p₁).eq, (grade_hermitian' p₂).eq]
  have hΓ₁₂_sq : Γ₁₂ * Γ₁₂ = 1 := by
    rw [show Γ₁₂ * Γ₁₂ = Matrix.kroneckerMap (· * ·) (GradedTfdInteraction.grade p₁ * GradedTfdInteraction.grade p₁) (GradedTfdInteraction.grade p₂ * GradedTfdInteraction.grade p₂) from
      (Matrix.mul_kronecker_mul _ _ _ _).symm, grade_mul_self, grade_mul_self]
    exact Matrix.one_kronecker_one
  have hanti : Γ₁₂ * X = -(X * Γ₁₂) := by
    have hl : Γ₁₂ * X = Matrix.kroneckerMap (· * ·) (GradedTfdInteraction.grade p₁ * a) (1 : Matrix B B ℂ) := by
      rw [show Γ₁₂ * X = Matrix.kroneckerMap (· * ·) (GradedTfdInteraction.grade p₁ * a) (GradedTfdInteraction.grade p₂ * GradedTfdInteraction.grade p₂) from
        (Matrix.mul_kronecker_mul _ _ _ _).symm, grade_mul_self]
    have hr : X * Γ₁₂ = Matrix.kroneckerMap (· * ·) (a * GradedTfdInteraction.grade p₁) (1 : Matrix B B ℂ) := by
      rw [show X * Γ₁₂ = Matrix.kroneckerMap (· * ·) (a * GradedTfdInteraction.grade p₁) (GradedTfdInteraction.grade p₂ * GradedTfdInteraction.grade p₂) from
        (Matrix.mul_kronecker_mul _ _ _ _).symm, grade_mul_self]
    rw [hl, hr, ha]
    ext ⟨i1, j1⟩ ⟨i2, j2⟩; simp [Matrix.kroneckerMap_apply]
  have hl_val : Γ₁₂ * X = Matrix.kroneckerMap (· * ·) (GradedTfdInteraction.grade p₁ * a) (1 : Matrix B B ℂ) := by
    rw [show Γ₁₂ * X = Matrix.kroneckerMap (· * ·) (GradedTfdInteraction.grade p₁ * a) (GradedTfdInteraction.grade p₂ * GradedTfdInteraction.grade p₂) from
      (Matrix.mul_kronecker_mul _ _ _ _).symm, grade_mul_self]
  have hct : (oppositeTwist p₁ p₂)ᴴ =
      (((1 / Real.sqrt 2 : ℝ) : ℂ)) • (1 - Complex.I • Γ₁₂) := by
    unfold oppositeTwist
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, hΓ₁₂_herm]
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hs2 : (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [hr]; push_cast; rfl
  have hmid : (1 + Complex.I • Γ₁₂) * X * (1 - Complex.I • Γ₁₂) = (2 * Complex.I) • (Γ₁₂ * X) := by
    have hXΓ : X * Γ₁₂ = -(Γ₁₂ * X) := by rw [← neg_neg (X * Γ₁₂), ← hanti]
    have hΓXΓ : Γ₁₂ * X * Γ₁₂ = -X := by
      rw [Matrix.mul_assoc, hXΓ, Matrix.mul_neg, ← Matrix.mul_assoc, hΓ₁₂_sq, Matrix.one_mul]
    calc (1 + Complex.I • Γ₁₂) * X * (1 - Complex.I • Γ₁₂)
        = (X + Complex.I • (Γ₁₂ * X)) * (1 - Complex.I • Γ₁₂) := by
            rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
      _ = X - Complex.I • (X * Γ₁₂) + Complex.I • (Γ₁₂ * X) -
            (Complex.I * Complex.I) • (Γ₁₂ * X * Γ₁₂) := by
            rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_one,
              Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; abel
      _ = (2 * Complex.I) • (Γ₁₂ * X) := by
            rw [hXΓ, hΓXΓ, Complex.I_mul_I]
            ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
              Matrix.smul_apply, smul_eq_mul]; ring
  rw [hct]
  unfold oppositeTwist
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hs2, hmid, smul_smul, hl_val,
    show (1 / 2 : ℂ) * (2 * Complex.I) = Complex.I by ring, Matrix.smul_kronecker]

/-- **Physical `2L` boundary action:** the same twist maps `1 ⊗ₖ b` (odd `b`) to
`Γ₁ ⊗ₖ (i Γ₂ b)`, preserving the Klein string on the second physical system. -/
theorem oppositeTwist_odd_left2 {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (p₁ : A → Bool) (p₂ : B → Bool) {b : Matrix B B ℂ} (hb : IsOddOp (GradedTfdInteraction.grade p₂) b) :
    oppositeTwist p₁ p₂ * Matrix.kroneckerMap (· * ·) (1 : Matrix A A ℂ) b * (oppositeTwist p₁ p₂)ᴴ =
      Matrix.kroneckerMap (· * ·) (GradedTfdInteraction.grade p₁) (Complex.I • (GradedTfdInteraction.grade p₂ * b)) := by
  set Γ₁₂ : Matrix (A × B) (A × B) ℂ := Matrix.kroneckerMap (· * ·) (GradedTfdInteraction.grade p₁) (GradedTfdInteraction.grade p₂)
  set Y : Matrix (A × B) (A × B) ℂ := Matrix.kroneckerMap (· * ·) (1 : Matrix A A ℂ) b
  have hΓ₁₂_herm : Γ₁₂ᴴ = Γ₁₂ := by
    simp only [Γ₁₂, Matrix.conjTranspose_kronecker, (grade_hermitian' p₁).eq, (grade_hermitian' p₂).eq]
  have hΓ₁₂_sq : Γ₁₂ * Γ₁₂ = 1 := by
    rw [show Γ₁₂ * Γ₁₂ = Matrix.kroneckerMap (· * ·) (GradedTfdInteraction.grade p₁ * GradedTfdInteraction.grade p₁) (GradedTfdInteraction.grade p₂ * GradedTfdInteraction.grade p₂) from
      (Matrix.mul_kronecker_mul _ _ _ _).symm, grade_mul_self, grade_mul_self]
    exact Matrix.one_kronecker_one
  have hl_val : Γ₁₂ * Y = Matrix.kroneckerMap (· * ·) (GradedTfdInteraction.grade p₁) (GradedTfdInteraction.grade p₂ * b) := by
    rw [show Γ₁₂ * Y = Matrix.kroneckerMap (· * ·) (GradedTfdInteraction.grade p₁ * 1) (GradedTfdInteraction.grade p₂ * b) from
      (Matrix.mul_kronecker_mul _ _ _ _).symm, Matrix.mul_one]
  have hanti : Γ₁₂ * Y = -(Y * Γ₁₂) := by
    have hr : Y * Γ₁₂ = Matrix.kroneckerMap (· * ·) (GradedTfdInteraction.grade p₁) (b * GradedTfdInteraction.grade p₂) := by
      rw [show Y * Γ₁₂ = Matrix.kroneckerMap (· * ·) (1 * GradedTfdInteraction.grade p₁) (b * GradedTfdInteraction.grade p₂) from
        (Matrix.mul_kronecker_mul _ _ _ _).symm, Matrix.one_mul]
    rw [hl_val, hr, hb]
    ext ⟨i1, j1⟩ ⟨i2, j2⟩; simp [Matrix.kroneckerMap_apply]
  have hct : (oppositeTwist p₁ p₂)ᴴ =
      (((1 / Real.sqrt 2 : ℝ) : ℂ)) • (1 - Complex.I • Γ₁₂) := by
    unfold oppositeTwist
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, hΓ₁₂_herm]
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hs2 : (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [hr]; push_cast; rfl
  have hmid : (1 + Complex.I • Γ₁₂) * Y * (1 - Complex.I • Γ₁₂) = (2 * Complex.I) • (Γ₁₂ * Y) := by
    have hYΓ : Y * Γ₁₂ = -(Γ₁₂ * Y) := by rw [← neg_neg (Y * Γ₁₂), ← hanti]
    have hΓYΓ : Γ₁₂ * Y * Γ₁₂ = -Y := by
      rw [Matrix.mul_assoc, hYΓ, Matrix.mul_neg, ← Matrix.mul_assoc, hΓ₁₂_sq, Matrix.one_mul]
    calc (1 + Complex.I • Γ₁₂) * Y * (1 - Complex.I • Γ₁₂)
        = (Y + Complex.I • (Γ₁₂ * Y)) * (1 - Complex.I • Γ₁₂) := by
            rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
      _ = Y - Complex.I • (Y * Γ₁₂) + Complex.I • (Γ₁₂ * Y) -
            (Complex.I * Complex.I) • (Γ₁₂ * Y * Γ₁₂) := by
            rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_one,
              Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; abel
      _ = (2 * Complex.I) • (Γ₁₂ * Y) := by
            rw [hYΓ, hΓYΓ, Complex.I_mul_I]
            ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
              Matrix.smul_apply, smul_eq_mul]; ring
  rw [hct]
  unfold oppositeTwist
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hs2, hmid, smul_smul, hl_val,
    show (1 / 2 : ℂ) * (2 * Complex.I) = Complex.I by ring, Matrix.kronecker_smul]

/-- Even first-factor operators are fixed by the opposite-boundary twist. -/
theorem oppositeTwist_even_fixed {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (p₁ : A → Bool) (p₂ : B → Bool) {a : Matrix A A ℂ} (ha : IsEvenOp (GradedTfdInteraction.grade p₁) a) :
    oppositeTwist p₁ p₂ * Matrix.kroneckerMap (· * ·) a (1 : Matrix B B ℂ) * (oppositeTwist p₁ p₂)ᴴ =
      Matrix.kroneckerMap (· * ·) a (1 : Matrix B B ℂ) := by
  have hcomm : oppositeTwist p₁ p₂ * Matrix.kroneckerMap (· * ·) a (1 : Matrix B B ℂ) =
      Matrix.kroneckerMap (· * ·) a (1 : Matrix B B ℂ) * oppositeTwist p₁ p₂ := by
    unfold oppositeTwist
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
    congr 2
    rw [show Matrix.kroneckerMap (· * ·) (GradedTfdInteraction.grade p₁) (GradedTfdInteraction.grade p₂) * Matrix.kroneckerMap (· * ·) a 1 =
        Matrix.kroneckerMap (· * ·) (GradedTfdInteraction.grade p₁ * a) (GradedTfdInteraction.grade p₂ * 1) from
        (Matrix.mul_kronecker_mul _ _ _ _).symm,
      show Matrix.kroneckerMap (· * ·) a 1 * Matrix.kroneckerMap (· * ·) (GradedTfdInteraction.grade p₁) (GradedTfdInteraction.grade p₂) =
        Matrix.kroneckerMap (· * ·) (a * GradedTfdInteraction.grade p₁) (1 * GradedTfdInteraction.grade p₂) from
        (Matrix.mul_kronecker_mul _ _ _ _).symm, ha, Matrix.mul_one, Matrix.one_mul]
  rw [hcomm, Matrix.mul_assoc, (oppositeTwist_unitary p₁ p₂).1, Matrix.mul_one]

end GradingTwist

/-! ### Section 2: Source-First Vertex Phases and Heated-Word Klein Factorization -/

section VertexPhasesAndWords

/-- Source-first graded vertex phase `σ_n = (-i)^n (-1)^{n(n-1)/2}`. -/
def vertexPhase (n : ℕ) : ℂ :=
  (-Complex.I) ^ n * (-1 : ℂ) ^ (n * (n - 1) / 2)

theorem vertexPhase_zero : vertexPhase 0 = 1 := by
  simp [vertexPhase]

theorem vertexPhase_succ (n : ℕ) :
    vertexPhase (n + 1) = (-Complex.I) * (-1 : ℂ) ^ n * vertexPhase n := by
  unfold vertexPhase
  have htri : (n + 1) * n / 2 = n + n * (n - 1) / 2 := by
    cases n with
    | zero => simp
    | succ m =>
      have hev : 2 ∣ (m + 1) * m := Nat.even_mul_pred_self (m + 1) |>.two_dvd
      rcases hev with ⟨k, hk⟩
      have h1 : (m + 2) * (m + 1) = 2 * ((m + 1) + k) := by nlinarith
      simp only [Nat.add_sub_cancel]
      rw [hk, h1, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
  simp only [Nat.add_sub_cancel]
  rw [htri, pow_succ', pow_add]
  ring

theorem vertexPhase_even (m : ℕ) : vertexPhase (2 * m) = 1 := by
  induction m with
  | zero => exact vertexPhase_zero
  | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, vertexPhase_succ, vertexPhase_succ, ih]
      simp [pow_add, pow_mul]

theorem vertexPhase_odd (m : ℕ) : vertexPhase (2 * m + 1) = -Complex.I := by
  rw [vertexPhase_succ, vertexPhase_even]
  simp [pow_mul]

theorem vertexPhase_norm (n : ℕ) : ‖vertexPhase n‖ = 1 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega, vertexPhase_even]; simp
  · rw [vertexPhase_odd]; simp

/-- On matching parities `m % 2 = n % 2`, `star (vertexPhase m) * vertexPhase n = 1`
(including odd-odd pairs where `star (-i) * (-i) = i * (-i) = 1`). -/
theorem vertexPhase_star_mul_eq_one {m n : ℕ} (hpar : m % 2 = n % 2) :
    star (vertexPhase m) * vertexPhase n = 1 := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hn : Even n := Nat.even_iff.mpr (by omega)
    rcases hn with ⟨l, rfl⟩
    rw [show k + k = 2 * k by omega, show l + l = 2 * l by omega,
      vertexPhase_even, vertexPhase_even]
    simp
  · have hn : Odd n := Nat.odd_iff.mpr (by omega)
    rcases hn with ⟨l, rfl⟩
    rw [vertexPhase_odd, vertexPhase_odd]
    simp [Complex.star_def]

/-- Ungraded first-factor hopping event operators `Q₁(false, j) = T₁ j`, `Q₁(true, j) = (T₁ j)ᴴ`. -/
def rawLeftEvent {A J : Type*} (T₁ : J → Matrix A A ℂ) : Bool × J → Matrix A A ℂ
  | (false, j) => T₁ j
  | (true, j) => (T₁ j)ᴴ

/-- Klein relation between `GradedTfdInteraction.leftFactor` and right-multiplied `rawLeftEvent * Γ`:
both `false` and `true` events carry the identical `-i` sign when `Γ` is moved to the right. -/
theorem leftFactor_eq_neg_I_right_grade {A J : Type*} [Fintype A] [DecidableEq A]
    (p₁ : A → Bool) (T₁ : J → Matrix A A ℂ) (hodd : ∀ j, IsOddOp (GradedTfdInteraction.grade p₁) (T₁ j))
    (lam : ℝ) (e : Bool × J) :
    leftFactor (GradedTfdInteraction.grade p₁) T₁ lam e =
      ((lam : ℂ) * (-Complex.I)) • (rawLeftEvent T₁ e * GradedTfdInteraction.grade p₁) := by
  cases e with
  | mk b j =>
      cases b
      · rw [leftFactor, rawLeftEvent, hodd j, smul_neg, ← neg_smul, mul_neg]
      · simp only [leftFactor, rawLeftEvent, Matrix.conjTranspose_mul, (grade_hermitian' p₁).eq,
          mul_neg]

/-- Heated Dyson word of order `k` along simplex times `s : Fin k → ℝ` ending at `u : ℝ`. -/
def heatedWord {P α : Type*} [Fintype P] [DecidableEq P]
    (H : Matrix P P ℂ) (Q : α → Matrix P P ℂ) (z : ℂ) :
    (k : ℕ) → (Fin k → α) → ℝ → (Fin k → ℝ) → Matrix P P ℂ
  | 0, _, u, _ => NormedSpace.exp (((-(u : ℂ)) * z) • H)
  | k + 1, w, u, s =>
      NormedSpace.exp (((-((u - s 0 : ℝ) : ℂ)) * z) • H) * Q (w 0) *
        heatedWord H Q z k (fun i => w i.succ) (s 0) (fun i => s i.succ)

/-- Heated word parity: if `H` is even and every `Q e` is odd under `GradedTfdInteraction.grade p`, then a word of
length `k` satisfies `Γ * W = (-1)^k • (W * Γ)`. -/
theorem heatedWord_parity {P α : Type*} [Fintype P] [DecidableEq P]
    (p : P → Bool) {H : Matrix P P ℂ} (hH : IsEvenOp (GradedTfdInteraction.grade p) H)
    {Q : α → Matrix P P ℂ} (hQ : ∀ e, IsOddOp (GradedTfdInteraction.grade p) (Q e)) (z : ℂ) :
    ∀ (k : ℕ) (w : Fin k → α) (u : ℝ) (s : Fin k → ℝ),
      GradedTfdInteraction.grade p * heatedWord H Q z k w u s =
        (-1 : ℂ) ^ k • (heatedWord H Q z k w u s * GradedTfdInteraction.grade p)
  | 0, w, u, s => by
      simp only [heatedWord, pow_zero, one_smul]
      exact isEvenOp_exp p hH _
  | k + 1, w, u, s => by
      simp only [heatedWord]
      have hE := isEvenOp_exp p hH (((-((u - s 0 : ℝ) : ℂ)) * z))
      have hW := heatedWord_parity p hH hQ z k (fun i => w i.succ) (s 0) (fun i => s i.succ)
      calc GradedTfdInteraction.grade p * (NormedSpace.exp (((-((u - s 0 : ℝ) : ℂ)) * z) • H) * Q (w 0) *
              heatedWord H Q z k (fun i => w i.succ) (s 0) (fun i => s i.succ))
          = (GradedTfdInteraction.grade p * NormedSpace.exp (((-((u - s 0 : ℝ) : ℂ)) * z) • H)) * Q (w 0) *
              heatedWord H Q z k (fun i => w i.succ) (s 0) (fun i => s i.succ) := by
              simp only [Matrix.mul_assoc]
        _ = NormedSpace.exp (((-((u - s 0 : ℝ) : ℂ)) * z) • H) * (GradedTfdInteraction.grade p * Q (w 0)) *
              heatedWord H Q z k (fun i => w i.succ) (s 0) (fun i => s i.succ) := by
              rw [hE]; simp only [Matrix.mul_assoc]
        _ = -(NormedSpace.exp (((-((u - s 0 : ℝ) : ℂ)) * z) • H) * Q (w 0) *
              (GradedTfdInteraction.grade p * heatedWord H Q z k (fun i => w i.succ) (s 0) (fun i => s i.succ))) := by
              rw [hQ (w 0)]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = (-1 : ℂ) ^ (k + 1) •
              (NormedSpace.exp (((-((u - s 0 : ℝ) : ℂ)) * z) • H) * Q (w 0) *
                heatedWord H Q z k (fun i => w i.succ) (s 0) (fun i => s i.succ) * GradedTfdInteraction.grade p) := by
              rw [hW, Matrix.mul_smul, ← neg_smul, pow_succ', neg_one_mul]
              simp only [Matrix.mul_assoc]

/-- **Exact Klein Factorization of Heated Hopping Words:**
`heatedWord H₁ (leftFactor (GradedTfdInteraction.grade p₁) T₁ lam) z k w u s = (lam^k * σ_k) • (heatedWord H₁ (rawLeftEvent T₁) z k w u s * Γ₁^k)`. -/
theorem heatedWord_leftFactor_eq_vertexPhase {A J : Type*} [Fintype A] [DecidableEq A]
    (p₁ : A → Bool) {H₁ : Matrix A A ℂ} (hH₁ : IsEvenOp (GradedTfdInteraction.grade p₁) H₁)
    (T₁ : J → Matrix A A ℂ) (hodd : ∀ j, IsOddOp (GradedTfdInteraction.grade p₁) (T₁ j)) (lam : ℝ) (z : ℂ) :
    ∀ (k : ℕ) (w : Fin k → Bool × J) (u : ℝ) (s : Fin k → ℝ),
      heatedWord H₁ (leftFactor (GradedTfdInteraction.grade p₁) T₁ lam) z k w u s =
        ((lam : ℂ) ^ k * vertexPhase k) •
          (heatedWord H₁ (rawLeftEvent T₁) z k w u s * GradedTfdInteraction.grade p₁ ^ k)
  | 0, w, u, s => by
      simp [heatedWord, vertexPhase_zero]
  | k + 1, w, u, s => by
      have hraw_odd : ∀ e, IsOddOp (GradedTfdInteraction.grade p₁) (rawLeftEvent T₁ e) := by
        rintro ⟨b, j⟩
        cases b
        · exact hodd j
        · exact isOddOp_conjTranspose (grade_hermitian' p₁) (hodd j)
      have ih := heatedWord_leftFactor_eq_vertexPhase p₁ hH₁ T₁ hodd lam z k
        (fun i => w i.succ) (s 0) (fun i => s i.succ)
      have hpar := heatedWord_parity p₁ hH₁ hraw_odd z k
        (fun i => w i.succ) (s 0) (fun i => s i.succ)
      simp only [heatedWord]
      rw [leftFactor_eq_neg_I_right_grade p₁ T₁ hodd lam (w 0), ih]
      set E := NormedSpace.exp (((-((u - s 0 : ℝ) : ℂ)) * z) • H₁)
      set Q₀ := rawLeftEvent T₁ (w 0)
      set Wk := heatedWord H₁ (rawLeftEvent T₁) z k (fun i => w i.succ) (s 0) (fun i => s i.succ)
      calc E * (((lam : ℂ) * -Complex.I) • (Q₀ * GradedTfdInteraction.grade p₁)) *
              (((lam : ℂ) ^ k * vertexPhase k) • (Wk * GradedTfdInteraction.grade p₁ ^ k))
          = (((lam : ℂ) * -Complex.I) * ((lam : ℂ) ^ k * vertexPhase k)) •
              (E * Q₀ * ((GradedTfdInteraction.grade p₁ * Wk) * GradedTfdInteraction.grade p₁ ^ k)) := by
              rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
              refine congrArg₂ (· • ·) (by ring) ?_
              simp only [Matrix.mul_assoc]
        _ = (((lam : ℂ) * -Complex.I) * ((lam : ℂ) ^ k * vertexPhase k) * (-1 : ℂ) ^ k) •
              (E * Q₀ * Wk * GradedTfdInteraction.grade p₁ ^ (k + 1)) := by
              rw [hpar, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
              refine congrArg₂ (· • ·) (by ring) ?_
              rw [Matrix.mul_assoc Wk (GradedTfdInteraction.grade p₁) (GradedTfdInteraction.grade p₁ ^ k),
                ← pow_succ']
              simp only [Matrix.mul_assoc]
        _ = ((lam : ℂ) ^ (k + 1) * vertexPhase (k + 1)) • (E * Q₀ * Wk * GradedTfdInteraction.grade p₁ ^ (k + 1)) := by
              rw [vertexPhase_succ, pow_succ']
              congr 1; ring

end VertexPhasesAndWords

/-! ### Section 3: Parity Selection Rule, Phase Cancellation, and All-Odd Branch Legality -/

section ParitySelection

/-- Any operator that anticommutes with a diagonal `±1` grading has trace zero. -/
theorem odd_parity_trace_zero {P : Type*} [Fintype P] [DecidableEq P]
    (p : P → Bool) {M : Matrix P P ℂ} (hM : IsOddOp (GradedTfdInteraction.grade p) M) :
    M.trace = 0 := by
  have h1 : (GradedTfdInteraction.grade p * M * GradedTfdInteraction.grade p).trace = M.trace := by
    rw [Matrix.trace_mul_cycle, grade_mul_self, Matrix.one_mul]
  have h2 : GradedTfdInteraction.grade p * M * GradedTfdInteraction.grade p = -M := by
    rw [hM, Matrix.neg_mul, Matrix.mul_assoc, grade_mul_self, Matrix.mul_one]
  rw [h2, Matrix.trace_neg] at h1
  have h3 : (2 : ℂ) * M.trace = 0 := by linear_combination -h1
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

/-- Trace parity selection rule: the overlap `Tr(W(m)ᴴ * W(n))` vanishes whenever `m % 2 ≠ n % 2`. -/
theorem heatedWord_overlap_parity_zero {P α : Type*} [Fintype P] [DecidableEq P]
    (p : P → Bool) {H : Matrix P P ℂ} (hH : IsEvenOp (GradedTfdInteraction.grade p) H)
    {Q : α → Matrix P P ℂ} (hQ : ∀ e, IsOddOp (GradedTfdInteraction.grade p) (Q e))
    (z₁ z₂ : ℂ) {m n : ℕ} (hpar : m % 2 ≠ n % 2)
    (w₁ : Fin m → α) (w₂ : Fin n → α) (u₁ u₂ : ℝ) (s₁ : Fin m → ℝ) (s₂ : Fin n → ℝ) :
    ((heatedWord H Q z₁ m w₁ u₁ s₁)ᴴ * heatedWord H Q z₂ n w₂ u₂ s₂).trace = 0 := by
  set W₁ := heatedWord H Q z₁ m w₁ u₁ s₁
  set W₂ := heatedWord H Q z₂ n w₂ u₂ s₂
  have h1 := heatedWord_parity p hH hQ z₁ m w₁ u₁ s₁
  have h2 := heatedWord_parity p hH hQ z₂ n w₂ u₂ s₂
  have h1ct : GradedTfdInteraction.grade p * W₁ᴴ = (-1 : ℂ) ^ m • (W₁ᴴ * GradedTfdInteraction.grade p) := by
    have h := congrArg Matrix.conjTranspose h1
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, (grade_hermitian' p).eq,
      star_pow, star_neg, star_one] at h
    have hmul := congrArg (fun M => (-1 : ℂ) ^ m • M) h.symm
    dsimp only at hmul
    rw [smul_smul, ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_smul] at hmul
    exact hmul
  have hodd_prod : IsOddOp (GradedTfdInteraction.grade p) (W₁ᴴ * W₂) := by
    unfold IsOddOp
    rw [← Matrix.mul_assoc, h1ct, Matrix.smul_mul, Matrix.mul_assoc, h2, Matrix.mul_smul,
      smul_smul, ← pow_add, ← Matrix.mul_assoc]
    have hodd_sum : Odd (m + n) := Nat.odd_iff.mpr (by omega)
    rw [hodd_sum.neg_one_pow, neg_one_smul]
  exact odd_parity_trace_zero p hodd_prod

/-- **Exact Klein-to-Raw Disk Overlap Identity (all parities, including odd-odd):**
for EVERY `m, n : ℕ`, the graded Klein hopping overlap equals `lam^(m+n)` times the pure ungraded
disk overlap `Tr((W₁^raw(m))ᴴ * W₁^raw(n))` (both vanish when `m % 2 ≠ n % 2`, and both `σ_m, σ_n`
and `Γ₁^m, Γ₁^n` cancel identically when `m % 2 = n % 2`, explicitly preserving odd-odd terms). -/
theorem heatedWord_leftFactor_overlap_eq_raw {A J : Type*} [Fintype A] [DecidableEq A]
    (p₁ : A → Bool) {H₁ : Matrix A A ℂ} (hH₁ : IsEvenOp (GradedTfdInteraction.grade p₁) H₁)
    (T₁ : J → Matrix A A ℂ) (hodd : ∀ j, IsOddOp (GradedTfdInteraction.grade p₁) (T₁ j)) (lam : ℝ)
    (z₁ z₂ : ℂ) (m n : ℕ)
    (w₁ : Fin m → Bool × J) (w₂ : Fin n → Bool × J)
    (u₁ u₂ : ℝ) (s₁ : Fin m → ℝ) (s₂ : Fin n → ℝ) :
    ((heatedWord H₁ (leftFactor (GradedTfdInteraction.grade p₁) T₁ lam) z₁ m w₁ u₁ s₁)ᴴ *
      heatedWord H₁ (leftFactor (GradedTfdInteraction.grade p₁) T₁ lam) z₂ n w₂ u₂ s₂).trace =
      (lam : ℂ) ^ (m + n) *
      ((heatedWord H₁ (rawLeftEvent T₁) z₁ m w₁ u₁ s₁)ᴴ *
        heatedWord H₁ (rawLeftEvent T₁) z₂ n w₂ u₂ s₂).trace := by
  have hraw_odd : ∀ e, IsOddOp (GradedTfdInteraction.grade p₁) (rawLeftEvent T₁ e) := by
    rintro ⟨b, j⟩; cases b
    · exact hodd j
    · exact isOddOp_conjTranspose (grade_hermitian' p₁) (hodd j)
  rw [heatedWord_leftFactor_eq_vertexPhase p₁ hH₁ T₁ hodd lam z₁ m w₁ u₁ s₁,
    heatedWord_leftFactor_eq_vertexPhase p₁ hH₁ T₁ hodd lam z₂ n w₂ u₂ s₂]
  set W₁ := heatedWord H₁ (rawLeftEvent T₁) z₁ m w₁ u₁ s₁
  set W₂ := heatedWord H₁ (rawLeftEvent T₁) z₂ n w₂ u₂ s₂
  have hΓ_pow_herm (k : ℕ) : (GradedTfdInteraction.grade p₁ ^ k)ᴴ = GradedTfdInteraction.grade p₁ ^ k := by
    rw [Matrix.conjTranspose_pow, (grade_hermitian' p₁).eq]
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hΓ_pow_herm m,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  have htr_cyc :
      ((GradedTfdInteraction.grade p₁ ^ m * W₁ᴴ) * (W₂ * GradedTfdInteraction.grade p₁ ^ n)).trace =
      (GradedTfdInteraction.grade p₁ ^ (n + m) * (W₁ᴴ * W₂)).trace := by
    rw [Matrix.mul_assoc (GradedTfdInteraction.grade p₁ ^ m), ← Matrix.mul_assoc W₁ᴴ W₂,
      ← Matrix.mul_assoc (GradedTfdInteraction.grade p₁ ^ m), Matrix.trace_mul_cycle, ← pow_add]
  rw [htr_cyc]
  by_cases hpar : m % 2 = n % 2
  · have hΓ1 : GradedTfdInteraction.grade p₁ ^ (n + m) = 1 := grade_pow_add_eq_one p₁ hpar.symm
    rw [hΓ1, Matrix.one_mul]
    have hcoeff :
        star ((lam : ℂ) ^ m * vertexPhase m) * ((lam : ℂ) ^ n * vertexPhase n) =
          (lam : ℂ) ^ (m + n) := by
      simp only [star_mul', star_pow, Complex.star_def, Complex.conj_ofReal]
      calc (lam : ℂ) ^ m * (starRingEnd ℂ) (vertexPhase m) * ((lam : ℂ) ^ n * vertexPhase n)
          = ((lam : ℂ) ^ m * (lam : ℂ) ^ n) * (star (vertexPhase m) * vertexPhase n) := by
              simp only [Complex.star_def]; ring
        _ = (lam : ℂ) ^ (m + n) := by
              rw [← pow_add, vertexPhase_star_mul_eq_one hpar, mul_one]
    rw [hcoeff]
  · have hzero := heatedWord_overlap_parity_zero p₁ hH₁ hraw_odd z₁ z₂ hpar w₁ w₂ u₁ u₂ s₁ s₂
    have hzero_l : (GradedTfdInteraction.grade p₁ ^ (n + m) * (W₁ᴴ * W₂)).trace = 0 := by
      have hodd_sum : Odd (n + m) := Nat.odd_iff.mpr (by omega)
      rcases hodd_sum with ⟨k, hk⟩
      rw [hk, grade_pow_two_mul_add_one]
      have h1 := heatedWord_parity p₁ hH₁ hraw_odd z₁ m w₁ u₁ s₁
      have h2 := heatedWord_parity p₁ hH₁ hraw_odd z₂ n w₂ u₂ s₂
      have h1ct : GradedTfdInteraction.grade p₁ * W₁ᴴ = (-1 : ℂ) ^ m • (W₁ᴴ * GradedTfdInteraction.grade p₁) := by
        have h := congrArg Matrix.conjTranspose h1
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, (grade_hermitian' p₁).eq,
          star_pow, star_neg, star_one] at h
        have hmul := congrArg (fun M => (-1 : ℂ) ^ m • M) h.symm
        dsimp only at hmul
        rw [smul_smul, ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_smul] at hmul
        exact hmul
      have hodd12 : GradedTfdInteraction.grade p₁ * (W₁ᴴ * W₂) =
          -(W₁ᴴ * W₂ * GradedTfdInteraction.grade p₁) := by
        rw [← Matrix.mul_assoc, h1ct, Matrix.smul_mul, Matrix.mul_assoc, h2, Matrix.mul_smul,
          smul_smul, ← pow_add, ← Matrix.mul_assoc,
          show m + n = 2 * k + 1 by omega, Odd.neg_one_pow ⟨k, rfl⟩, neg_one_smul]
      have hodd_M : IsOddOp (GradedTfdInteraction.grade p₁)
          (GradedTfdInteraction.grade p₁ * (W₁ᴴ * W₂)) := by
        unfold IsOddOp
        rw [← Matrix.mul_assoc, grade_mul_self, Matrix.one_mul, hodd12, Matrix.neg_mul, neg_neg,
          Matrix.mul_assoc, grade_mul_self, Matrix.mul_one]
      exact odd_parity_trace_zero p₁ hodd_M
    rw [hzero, hzero_l, mul_zero, mul_zero]

/-- Explicit nonzero witness certifying that an **all-odd** (`m = n = 1`) branch survives with
positive weight `2 * lam^2` under `heatedWord_leftFactor_overlap_eq_raw`. -/
theorem all_odd_cycle_branch_witness (lam : ℝ) (hlam : lam ≠ 0) :
    let p₁ : Fin 2 → Bool := ![false, true]
    let H₁ : Matrix (Fin 2) (Fin 2) ℂ := 0
    let T₁ : Unit → Matrix (Fin 2) (Fin 2) ℂ := fun _ => !![0, 1; 1, 0]
    let w : Fin 1 → Bool × Unit := fun _ => (false, ())
    let s : Fin 1 → ℝ := fun _ => 0
    ((heatedWord H₁ (leftFactor (GradedTfdInteraction.grade p₁) T₁ lam) 1 1 w 1 s)ᴴ *
      heatedWord H₁ (leftFactor (GradedTfdInteraction.grade p₁) T₁ lam) 1 1 w 1 s).trace = 2 * (lam : ℂ) ^ 2 ∧
    ((heatedWord H₁ (leftFactor (GradedTfdInteraction.grade p₁) T₁ lam) 1 1 w 1 s)ᴴ *
      heatedWord H₁ (leftFactor (GradedTfdInteraction.grade p₁) T₁ lam) 1 1 w 1 s).trace ≠ 0 := by
  dsimp only
  let p₁ : Fin 2 → Bool := ![false, true]
  let H₁ : Matrix (Fin 2) (Fin 2) ℂ := 0
  let T₁ : Unit → Matrix (Fin 2) (Fin 2) ℂ := fun _ => !![0, 1; 1, 0]
  have hH₁ : IsEvenOp (GradedTfdInteraction.grade p₁) H₁ := by simp [IsEvenOp, H₁]
  have hodd : ∀ j : Unit, IsOddOp (GradedTfdInteraction.grade p₁) (T₁ j) := by
    intro _; unfold IsOddOp
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [p₁, T₁, GradedTfdInteraction.grade, Matrix.vecMul_diagonal, Matrix.diagonal_mul]
  have heq := heatedWord_leftFactor_overlap_eq_raw p₁ hH₁ T₁ hodd lam 1 1 1 1
    (fun _ => (false, ())) (fun _ => (false, ())) 1 1 (fun _ => 0) (fun _ => 0)
  have hraw :
      ((heatedWord H₁ (rawLeftEvent T₁) 1 1 (fun _ => (false, ())) 1 (fun _ => 0))ᴴ *
        heatedWord H₁ (rawLeftEvent T₁) 1 1 (fun _ => (false, ())) 1 (fun _ => 0)).trace = 2 := by
    simp only [heatedWord, H₁, smul_zero, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one,
      rawLeftEvent]
    simp [T₁, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]
    norm_num
  rw [hraw] at heq
  have hval :
      ((heatedWord H₁ (leftFactor (GradedTfdInteraction.grade p₁) T₁ lam) 1 1 (fun _ => (false, ())) 1 (fun _ => 0))ᴴ *
        heatedWord H₁ (leftFactor (GradedTfdInteraction.grade p₁) T₁ lam) 1 1 (fun _ => (false, ())) 1 (fun _ => 0)).trace =
        2 * (lam : ℂ) ^ 2 := by
    rw [heq]; ring
  refine ⟨hval, ?_⟩
  rw [hval]
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hlamC)

end ParitySelection

/-! ### Section 4: Relative CFH Closing Sign `(-1)^(n+1)` vs. Ordinary Hilbert Cycles -/

section CfhSeam

/-- Relative fermionic CFH field closing sign `(-1)^(n+1)` joining `n` NS closures into one. -/
def cfhClosingSign (n : ℕ) : ℂ := (-1 : ℂ) ^ (n + 1)

theorem cfhClosingSign_ns_composition (n : ℕ) :
    (-1 : ℂ) ^ n * cfhClosingSign n = -1 := by
  unfold cfhClosingSign
  rw [← pow_add, show n + (n + 1) = 2 * n + 1 by omega]
  exact Odd.neg_one_pow ⟨n, rfl⟩

theorem cfhClosingSign_one : cfhClosingSign 1 = 1 := by
  simp [cfhClosingSign]

theorem cfhClosingSign_two : cfhClosingSign 2 = -1 := by
  simp [cfhClosingSign]; norm_num

/-- Two-cycle fermionic field seam matrix `T₂ = !![0, 1; -1, 0]` obeying NS holonomy `T₂² = -I`. -/
def cfhSeamMatrix2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

theorem cfhSeamMatrix2_sq : cfhSeamMatrix2 ^ 2 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cfhSeamMatrix2, sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- Ordinary Hilbert `(n + 1)`-cycle satisfies `S_{A,n+1}^{n+1} = I` (distinct in type from
fermionic spin holonomy `T₂² = -I`). -/
theorem physicalPartialCycle_pow_eq_one (A B : Type*) (n : ℕ) :
    (physicalPartialCycle A B (n + 1)) ^ (n + 1) = 1 := by
  have hpow : ∀ (k : ℕ) (x : Fin (n + 1) → A × B) (r : Fin (n + 1)),
      ((physicalPartialCycle A B (n + 1)) ^ k) x r =
        ((x ((finRotate (n + 1) ^ k) r)).1, (x r).2) := by
    intro k
    induction k with
    | zero => intro x r; simp
    | succ k ih =>
        intro x r
        rw [pow_succ', Equiv.Perm.mul_apply]
        change (((physicalPartialCycle A B (n + 1) ^ k) x (finRotate (n + 1) r)).1,
          ((physicalPartialCycle A B (n + 1) ^ k) x r).2) = _
        rw [ih, ih, pow_succ, Equiv.Perm.mul_apply]
  have hrot_val : ∀ (k : ℕ) (r : Fin (n + 1)),
      ((finRotate (n + 1) ^ k) r : ℕ) = (r.val + k) % (n + 1) := by
    intro k
    induction k with
    | zero => intro r; simp [Nat.mod_eq_of_lt r.isLt]
    | succ k ih =>
        intro r
        rw [pow_succ', Equiv.Perm.mul_apply]
        have h1 : (finRotate (n + 1) ((finRotate (n + 1) ^ k) r) : ℕ) =
            (((finRotate (n + 1) ^ k) r : ℕ) + 1) % (n + 1) := by
          set q := (finRotate (n + 1) ^ k) r
          by_cases hq : (q : ℕ) < n
          · rw [finRotate_of_lt hq]
            exact (Nat.mod_eq_of_lt (by omega)).symm
          · have hql : q = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := q.isLt; omega)
            rw [hql, finRotate_last]
            simp [Nat.mod_self]
        rw [h1, ih r, Nat.mod_add_mod, add_assoc]
  have hrot_id : (finRotate (n + 1)) ^ (n + 1) = 1 := by
    ext r
    simp only [Equiv.Perm.one_apply]
    rw [hrot_val (n + 1) r, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  ext x r : 3
  · change (((physicalPartialCycle A B (n + 1) ^ (n + 1)) x r).1) = (x r).1
    rw [hpow (n + 1) x r, hrot_id]; rfl
  · change (((physicalPartialCycle A B (n + 1) ^ (n + 1)) x r).2) = (x r).2
    rw [hpow (n + 1) x r]

end CfhSeam

end SixBirdsBH.Replica.Gravitational.ReplicaSewing
