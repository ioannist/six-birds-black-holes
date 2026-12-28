import SixBirdsBH.Replica.Gravitational.BohrStreamingGray
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-! Exact complex row elimination for the streaming decoder's QR step. -/
noncomputable section
open Matrix
open scoped Matrix BigOperators

namespace SixBirdsBH.Replica.Gravitational

def bohrGivensLength (a b : ℂ) : ℝ := Real.sqrt (Complex.normSq a + Complex.normSq b)

def bohrGivensMatrix (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let r := bohrGivensLength a b
  if r = 0 then 1 else
    !![star a / (r : ℂ), star b / (r : ℂ); -b / (r : ℂ), a / (r : ℂ)]

/-- The literal two-row complex Givens step is unitary and annihilates
the second entry, including the zero pair. -/
theorem bohr_givens_annihilation (a b : ℂ) :
    (bohrGivensMatrix a b)ᴴ * bohrGivensMatrix a b = 1 ∧
      bohrGivensMatrix a b *ᵥ ![a, b] = ![(bohrGivensLength a b : ℂ), 0] := by
  let r := bohrGivensLength a b
  have hr₂ : r ^ 2 = Complex.normSq a + Complex.normSq b :=
    Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  by_cases hr : r = 0
  · have hs : Complex.normSq a + Complex.normSq b = 0 := by simpa [hr] using hr₂.symm
    have ha := Complex.normSq_eq_zero.mp
      (by linarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b] : Complex.normSq a = 0)
    have hb := Complex.normSq_eq_zero.mp
      (by linarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b] : Complex.normSq b = 0)
    simp [bohrGivensMatrix, bohrGivensLength, ha, hb]
  · have hr₀ : (r : ℂ) ≠ 0 := by exact_mod_cast hr
    have hR : (r : ℂ) ^ 2 = star a * a + star b * b := by
      have h := congrArg Complex.ofReal hr₂
      simpa only [Complex.ofReal_pow, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self,
        Complex.star_def] using h
    simp only [Complex.star_def] at hR
    simp only [bohrGivensMatrix, ← show r = bohrGivensLength a b from rfl, if_neg hr]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          map_div₀] <;> field_simp [hr₀]
      all_goals (try rw [hR]) <;> ring
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp [hr₀]
      all_goals (try rw [hR]) <;> ring

variable {B J : Type*} [Fintype B] [DecidableEq B]

private theorem bohr_two_level_mul_left (x y : B) (hxy : x ≠ y)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix B J ℂ) (j : J) :
    (bohrGrayTwoLevel x y U * A) x j = U 0 0 * A x j + U 0 1 * A y j := by
  have h (i : B) : bohrGrayTwoLevel x y U x i =
      (if i = x then U 0 0 else 0) + (if i = y then U 0 1 else 0) := by
    by_cases h : i = x <;> by_cases h' : i = y <;> simp_all [bohrGrayTwoLevel]
  simp [Matrix.mul_apply, h, add_mul, ite_mul, Finset.sum_add_distrib, Finset.sum_ite_eq']

private theorem bohr_two_level_mul_right (x y : B) (hxy : x ≠ y)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix B J ℂ) (j : J) :
    (bohrGrayTwoLevel x y U * A) y j = U 1 0 * A x j + U 1 1 * A y j := by
  have h (i : B) : bohrGrayTwoLevel x y U y i =
      (if i = x then U 1 0 else 0) + (if i = y then U 1 1 else 0) := by
    by_cases h : i = x <;> by_cases h' : i = y <;> simp_all [bohrGrayTwoLevel, hxy.symm]
  simp [Matrix.mul_apply, h, add_mul, ite_mul, Finset.sum_add_distrib, Finset.sum_ite_eq']

private theorem bohr_two_level_mul_outside (x y i : B) (hix : i ≠ x) (hiy : i ≠ y)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix B J ℂ) (j : J) :
    (bohrGrayTwoLevel x y U * A) i j = A i j := by
  simp [Matrix.mul_apply, bohrGrayTwoLevel, hix, hiy, ite_mul, Finset.sum_ite_eq]

omit [Fintype B] in
theorem bohr_two_level_adjoint (x y : B) (hxy : x ≠ y)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (bohrGrayTwoLevel x y U)ᴴ = bohrGrayTwoLevel x y Uᴴ := by
  ext i j
  by_cases hi : i = x <;> by_cases hi' : i = y <;>
    by_cases hj : j = x <;> by_cases hj' : j = y <;>
    simp_all [bohrGrayTwoLevel, Matrix.conjTranspose_apply, eq_comm]

/-- Insertion into the whole data register preserves exact unitarity
of the two-dimensional block. -/
theorem bohr_two_level_unitary (x y : B) (hxy : x ≠ y)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) :
    (bohrGrayTwoLevel x y U)ᴴ * bohrGrayTwoLevel x y U = 1 := by
  ext i j
  rw [bohr_two_level_adjoint x y hxy]
  have hentry (r s : Fin 2) :
      Uᴴ r 0 * U 0 s + Uᴴ r 1 * U 1 s = if r = s then 1 else 0 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A r s) hU
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using h
  by_cases hi : i = x
  · subst i
    rw [bohr_two_level_mul_left x y hxy]
    by_cases hj : j = x
    · subst j
      simpa [bohrGrayTwoLevel, hxy.symm] using hentry 0 0
    · by_cases hj' : j = y
      · subst j
        simpa [bohrGrayTwoLevel, hxy, hxy.symm, Matrix.one_apply] using hentry 0 1
      · simp [bohrGrayTwoLevel, hj, hj', hxy.symm, Ne.symm hj]
  · by_cases hi' : i = y
    · subst i
      rw [bohr_two_level_mul_right x y hxy]
      by_cases hj : j = x
      · subst j
        simpa [bohrGrayTwoLevel, hxy.symm, Matrix.one_apply] using hentry 1 0
      · by_cases hj' : j = y
        · subst j
          simpa [bohrGrayTwoLevel, hxy, hxy.symm] using hentry 1 1
        · simp [bohrGrayTwoLevel, hj, hj', hxy.symm, Ne.symm hj']
    · rw [bohr_two_level_mul_outside x y i hi hi']
      simp [bohrGrayTwoLevel, hi, hi', Matrix.one_apply]

/-- One actual two-level gate eliminates the chosen matrix entry and
leaves every other row outside the active pair unchanged. -/
theorem bohr_givens_eliminate (x y : B) (hxy : x ≠ y) (A : Matrix B J ℂ) (j : J) :
    let L := bohrGrayTwoLevel x y (bohrGivensMatrix (A x j) (A y j))
    Lᴴ * L = 1 ∧ (L * A) x j = (bohrGivensLength (A x j) (A y j) : ℂ) ∧
      (L * A) y j = 0 ∧ ∀ i, i ≠ x → i ≠ y → ∀ k, (L * A) i k = A i k := by
  intro L
  let U := bohrGivensMatrix (A x j) (A y j)
  have h := bohr_givens_annihilation (A x j) (A y j)
  refine ⟨bohr_two_level_unitary x y hxy U h.1, ?_, ?_, ?_⟩
  · change (bohrGrayTwoLevel x y U * A) x j = _
    rw [bohr_two_level_mul_left x y hxy]
    have h₀ := congrFun h.2 (0 : Fin 2)
    simpa [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h₀
  · change (bohrGrayTwoLevel x y U * A) y j = _
    rw [bohr_two_level_mul_right x y hxy]
    have h₁ := congrFun h.2 (1 : Fin 2)
    simpa [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h₁
  · exact fun i hi hi' k => bohr_two_level_mul_outside x y i hi hi' U A k

abbrev BohrTwoLevelInstruction (B : Type*) := B × B × Matrix (Fin 2) (Fin 2) ℂ

def bohrTwoLevelOperator (L : BohrTwoLevelInstruction B) : Matrix B B ℂ :=
  bohrGrayTwoLevel L.1 L.2.1 L.2.2

def bohrTwoLevelProgram (word : List (BohrTwoLevelInstruction B)) (A : Matrix B J ℂ) :
    Matrix B J ℂ := word.foldl (fun M L => bohrTwoLevelOperator L * M) A

def bohrGivensColumn (x : B) (j : J) : List B → Matrix B J ℂ → List (BohrTwoLevelInstruction B)
  | [], _ => []
  | y :: ys, A =>
    let L : BohrTwoLevelInstruction B := (x, y, bohrGivensMatrix (A x j) (A y j))
    L :: bohrGivensColumn x j ys (bohrTwoLevelOperator L * A)

private theorem bohr_givens_preserves_zero_pair (x y : B) (hxy : x ≠ y)
    (A : Matrix B J ℂ) (j k : J) (hx : A x k = 0) (hy : A y k = 0) (i : B) :
    (bohrGrayTwoLevel x y (bohrGivensMatrix (A x j) (A y j)) * A) i k = A i k := by
  by_cases hi : i = x
  · subst i
    rw [bohr_two_level_mul_left x y hxy]
    simp [hx, hy]
  · by_cases hi' : i = y
    · subst i
      rw [bohr_two_level_mul_right x y hxy]
      simp [hx, hy]
    · exact bohr_two_level_mul_outside x y i hi hi' _ A k

/-- The literal Givens instruction list clears the chosen column below
its pivot. It acts trivially on every previously cleared column that
vanishes on the active rows. Each visited row charges one instruction. -/
theorem bohr_givens_column_program (x : B) (j : J) (rows : List B) (hx : x ∉ rows)
    (A : Matrix B J ℂ) :
    let word := bohrGivensColumn x j rows A
    let R := bohrTwoLevelProgram word A
    word.length = rows.length ∧
      (∀ L ∈ word, (bohrTwoLevelOperator L)ᴴ * bohrTwoLevelOperator L = 1) ∧
      (∀ y ∈ rows, R y j = 0) ∧
      (∀ i, i ≠ x → i ∉ rows → ∀ k, R i k = A i k) ∧
      (∀ k, A x k = 0 → (∀ y ∈ rows, A y k = 0) → ∀ i, R i k = A i k) := by
  induction rows generalizing A with
  | nil => simp [bohrGivensColumn, bohrTwoLevelProgram]
  | cons y ys ih =>
    have hxy : x ≠ y := fun h => hx (by simp [h])
    have hx' : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    let L : BohrTwoLevelInstruction B := (x, y, bohrGivensMatrix (A x j) (A y j))
    let A' := bohrTwoLevelOperator L * A
    let word := bohrGivensColumn x j ys A'
    let R := bohrTwoLevelProgram word A'
    have h := bohr_givens_eliminate x y hxy A j
    change (bohrTwoLevelOperator L)ᴴ * bohrTwoLevelOperator L = 1 ∧
      A' x j = _ ∧ A' y j = 0 ∧ ∀ i, i ≠ x → i ≠ y → ∀ k, A' i k = A i k at h
    obtain ⟨hl, hu, hc, ho, hp⟩ := ih hx' A'
    change word.length = ys.length at hl
    change (L :: word).length = (y :: ys).length ∧
      (∀ M ∈ L :: word, (bohrTwoLevelOperator M)ᴴ * bohrTwoLevelOperator M = 1) ∧
      (∀ i ∈ y :: ys, R i j = 0) ∧
      (∀ i, i ≠ x → i ∉ y :: ys → ∀ k, R i k = A i k) ∧
      (∀ k, A x k = 0 → (∀ i ∈ y :: ys, A i k = 0) → ∀ i, R i k = A i k)
    refine ⟨by simp [hl], ?_, ?_, ?_, ?_⟩
    · intro M hM
      rcases List.mem_cons.mp hM with rfl | hM
      · exact h.1
      · exact hu M hM
    · intro i hi
      rcases List.mem_cons.mp hi with he | hi
      · subst i
        by_cases hy : y ∈ ys
        · exact hc y hy
        · exact (ho y hxy.symm hy j).trans h.2.2.1
      · exact hc i hi
    · intro i hix hi k
      have hiy : i ≠ y := fun h => hi (List.mem_cons.mpr (Or.inl h))
      have his : i ∉ ys := fun hm => hi (List.mem_cons_of_mem _ hm)
      exact (ho i hix his k).trans (h.2.2.2 i hix hiy k)
    · intro k hzero hrow i
      have hsame (r : B) : A' r k = A r k :=
        bohr_givens_preserves_zero_pair x y hxy A j k hzero (hrow y List.mem_cons_self) r
      exact (hp k ((hsame x).trans hzero)
        (fun r hr => (hsame r).trans (hrow r (List.mem_cons_of_mem _ hr))) i).trans (hsame i)

#print axioms bohr_givens_annihilation
#print axioms bohr_two_level_unitary
#print axioms bohr_givens_eliminate
#print axioms bohr_givens_column_program

end SixBirdsBH.Replica.Gravitational
