import SixBirdsBH.Singularity.Completion.Validity
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.Algebra.Star.BigOperators

/-! A normalized algebraic quantum-state completion of actual finite sources.

Observable (lambda,F) acts as lambda*I plus the literal finite complex matrix F.
Positivity is tested on ALL finite complex vectors, retaining off-diagonal
coherences. The scalar-at-infinity state is proved linear, unital, star preserving
and positive. It is not a normal density or a normalized zero vector.

`quadratic` is the raw vector expectation and multiplies lambda by norm squared.
`fieldEval` already uses normalized identity coefficient lambda; its finite-state
adapter REQUIRES norm one. Thus fieldEval zero is a boundary functional, whereas
the raw zero-vector quadratic expectation of identity is zero.

No convergence/capacity/curvature theorem or completed C*-algebra is formalized
here. The companion leaf owns the actual P43 convergence and full payload return.
Source only; root owns the separate compiler checks and routine repairs.
-/
noncomputable section
open scoped BigOperators

namespace SixBirdsBH.Limits.WitnessReturn

abbrev FiniteMatrix := (ℕ × ℕ) →₀ ℂ
abbrev Observable := ℂ × FiniteMatrix

def observableOne : Observable := (1, 0)

def matrixUnit (i j : ℕ) : Observable := (0, Finsupp.single (i,j) 1)

def finiteStar (F : FiniteMatrix) : FiniteMatrix :=
  Finsupp.equivMapDomain (Equiv.prodComm ℕ ℕ)
    (Finsupp.mapRange star (by simp) F)

def observableStar (A : Observable) : Observable := (star A.1, finiteStar A.2)

def matrixEval (z : ℕ → ℂ) (F : FiniteMatrix) : ℂ :=
  F.sum (fun ij c => star (z ij.1) * c * z ij.2)

def vectorNormSq (z : ℕ →₀ ℂ) : ℂ := z.sum (fun _ c => star c * c)

/-- Raw finite-vector expectation, with the actual normalization factor. -/
def quadratic (A : Observable) (z : ℕ →₀ ℂ) : ℂ :=
  A.1 * vectorNormSq z + matrixEval z A.2

/-- Actual operator positivity on all finite complex quadratic-form tests. -/
def PositiveObservable (A : Observable) : Prop :=
  ∀ z : ℕ →₀ ℂ, (quadratic A z).im = 0 ∧ 0 ≤ (quadratic A z).re

/-- Normalized-field parametrization. Its equality with a raw vector state
is proved only with a substantive finite support and norm-one hypothesis. -/
def fieldEval (z : ℕ → ℂ) (A : Observable) : ℂ :=
  A.1 + A.2.sum (fun ij c => star (z ij.1) * c * z ij.2)

def limitEval (A : Observable) : ℂ := A.1

/-- Concrete algebraic quantum-state validity on the actual test cone. -/
def ValidQuantumState (phi : Observable → ℂ) : Prop :=
  (∀ A B, phi (A+B) = phi A + phi B) ∧
  (∀ (c : ℂ) A, phi (c • A) = c * phi A) ∧
  phi observableOne = 1 ∧
  (∀ A, phi (observableStar A) = star (phi A)) ∧
  (∀ A, PositiveObservable A → (phi A).im = 0 ∧ 0 ≤ (phi A).re)

theorem finiteStar_apply (F : FiniteMatrix) (i j : ℕ) :
    finiteStar F (i,j) = star (F (j,i)) := rfl

theorem matrixEval_add (z : ℕ → ℂ) (F G : FiniteMatrix) :
    matrixEval z (F+G) = matrixEval z F + matrixEval z G := by
  unfold matrixEval
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem matrixEval_smul (z : ℕ → ℂ) (c : ℂ) (F : FiniteMatrix) :
    matrixEval z (c • F) = c * matrixEval z F := by
  unfold matrixEval
  rw [Finsupp.sum_smul_index (fun _ => by simp), Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro p _
  ring

theorem matrixEval_star (z : ℕ → ℂ) (F : FiniteMatrix) :
    matrixEval z (finiteStar F) = star (matrixEval z F) := by
  unfold matrixEval finiteStar
  rw [Finsupp.sum_equivMapDomain,
    Finsupp.sum_mapRange_index (fun _ => by simp), star_finsuppSum]
  apply Finsupp.sum_congr
  rintro ⟨i,j⟩ _
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Pi.star_apply,
    star_mul, star_star]
  ring

theorem vectorNormSq_positive (z : ℕ →₀ ℂ) :
    (vectorNormSq z).im = 0 ∧ 0 ≤ (vectorNormSq z).re := by
  have he : vectorNormSq z = z.sum (fun _ c => (Complex.normSq c : ℂ)) := by
    unfold vectorNormSq
    apply Finsupp.sum_congr
    intro n _
    simpa only [Complex.star_def] using (Complex.normSq_eq_conj_mul_self (z := z n)).symm
  rw [he]
  constructor
  · simp [Finsupp.sum, Complex.im_sum]
  · simp only [Finsupp.sum, Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem observableOne_positive : PositiveObservable observableOne := by
  intro z
  simpa [quadratic, observableOne, matrixEval] using vectorNormSq_positive z

theorem fieldEval_add (z : ℕ → ℂ) (A B : Observable) :
    fieldEval z (A+B) = fieldEval z A + fieldEval z B := by
  change (A.1+B.1) + matrixEval z (A.2+B.2) =
    (A.1+matrixEval z A.2) + (B.1+matrixEval z B.2)
  rw [matrixEval_add]
  ring

theorem fieldEval_smul (z : ℕ → ℂ) (c : ℂ) (A : Observable) :
    fieldEval z (c • A) = c * fieldEval z A := by
  change c*A.1 + matrixEval z (c • A.2) = c*(A.1+matrixEval z A.2)
  rw [matrixEval_smul]
  ring

theorem fieldEval_neg (z : ℕ → ℂ) (A : Observable) :
    fieldEval z (-A) = -fieldEval z A := by
  have h := fieldEval_add z A (-A)
  have hz : fieldEval z (0 : Observable) = 0 := by simp [fieldEval]
  rw [add_neg_cancel, hz] at h
  linear_combination -h

theorem fieldEval_sub (z : ℕ → ℂ) (A B : Observable) :
    fieldEval z (A-B) = fieldEval z A - fieldEval z B := by
  rw [sub_eq_add_neg, fieldEval_add, fieldEval_neg, sub_eq_add_neg]

theorem fieldEval_one (z : ℕ → ℂ) : fieldEval z observableOne = 1 := by
  simp [fieldEval, observableOne]

theorem fieldEval_star (z : ℕ → ℂ) (A : Observable) :
    fieldEval z (observableStar A) = star (fieldEval z A) := by
  change star A.1 + matrixEval z (finiteStar A.2) = star (A.1 + matrixEval z A.2)
  rw [matrixEval_star, star_add]

theorem matrixEval_basis (F : FiniteMatrix) (n : ℕ) :
    matrixEval (Finsupp.single n (1 : ℂ)) F = F (n,n) := by
  calc
    _ = star ((Finsupp.single n (1 : ℂ)) n) * F (n,n) *
        ((Finsupp.single n (1 : ℂ)) n) := by
      unfold matrixEval
      apply Finsupp.sum_eq_single (n,n)
      · intro p _ hp
        by_cases hi : p.1 = n
        · have hj : p.2 ≠ n := fun hj => hp (Prod.ext hi hj)
          simp [Finsupp.single_apply, hj, eq_comm]
        · simp [Finsupp.single_apply, hi, eq_comm]
      · intro hf
        simp [hf]
    _ = _ := by simp

theorem vectorNormSq_basis (n : ℕ) : vectorNormSq (Finsupp.single n (1 : ℂ)) = 1 := by
  simp [vectorNormSq]

theorem quadratic_basis (A : Observable) (n : ℕ) :
    quadratic A (Finsupp.single n (1 : ℂ)) = A.1 + A.2 (n,n) := by
  simp [quadratic, vectorNormSq_basis, matrixEval_basis]

/-- A genuine finite-support obstruction supplies an unoccupied diagonal test. -/
theorem finiteMatrix_missing_diagonal (F : FiniteMatrix) : ∃ n : ℕ, F (n,n) = 0 := by
  let n := F.support.sup (fun p : ℕ × ℕ => p.1) + 1
  refine ⟨n, ?_⟩
  by_contra hn
  have hm : (n,n) ∈ F.support := Finsupp.mem_support_iff.mpr hn
  have hle := Finset.le_sup (f := fun p : ℕ × ℕ => p.1) hm
  change n ≤ F.support.sup (fun p : ℕ × ℕ => p.1) at hle
  dsimp [n] at hle
  omega

theorem positive_scalar (A : Observable) (hA : PositiveObservable A) :
    A.1.im = 0 ∧ 0 ≤ A.1.re := by
  obtain ⟨n, hn⟩ := finiteMatrix_missing_diagonal A.2
  have h := hA (Finsupp.single n (1 : ℂ))
  simpa only [quadratic_basis, hn, add_zero] using h

/-- Positivity of the limit is earned by an actual outside-support basis test. -/
theorem limitEval_valid : ValidQuantumState limitEval := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B; rfl
  · intro c A; rfl
  · rfl
  · intro A; rfl
  · intro A hA
    exact positive_scalar A hA

theorem quadratic_eq_fieldEval (A : Observable) (z : ℕ →₀ ℂ)
    (hz : vectorNormSq z = 1) : quadratic A z = fieldEval z A := by
  simp only [quadratic, hz, mul_one, fieldEval, matrixEval]

theorem fieldEval_valid_of_finsupp_normalized (z : ℕ →₀ ℂ) (hz : vectorNormSq z = 1) :
    ValidQuantumState (fieldEval z) := by
  refine ⟨fieldEval_add z, fieldEval_smul z, fieldEval_one z, fieldEval_star z, ?_⟩
  intro A hA
  have hp := hA z
  simpa only [quadratic_eq_fieldEval A z hz] using hp

/-- Actual normalized vector data, with an explicit support bound. -/
def truncateVector (z : ℕ → ℂ) (N : ℕ) (hs : ∀ n, N ≤ n → z n = 0) : ℕ →₀ ℂ :=
  Finsupp.onFinset (Finset.range N) z (by
    intro n hn
    rw [Finset.mem_range]
    by_contra hlt
    exact hn (hs n (by omega)))

theorem truncateVector_apply (z : ℕ → ℂ) (N : ℕ)
    (hs : ∀ n, N ≤ n → z n = 0) (n : ℕ) : truncateVector z N hs n = z n := rfl

theorem truncateVector_normalized (z : ℕ → ℂ) (N : ℕ)
    (hs : ∀ n, N ≤ n → z n = 0)
    (hn : (∑ n ∈ Finset.range N, star (z n) * z n) = 1) :
    vectorNormSq (truncateVector z N hs) = 1 := by
  simpa [vectorNormSq, truncateVector, Finsupp.onFinset_sum] using hn

/-- Normalization is substantive: only here does fieldEval become the raw
finite-vector quantum expectation. -/
theorem fieldEval_valid_of_finite_normalized (z : ℕ → ℂ) (N : ℕ)
    (hs : ∀ n, N ≤ n → z n = 0)
    (hn : (∑ n ∈ Finset.range N, star (z n) * z n) = 1) :
    ValidQuantumState (fieldEval z) := by
  have h := fieldEval_valid_of_finsupp_normalized (truncateVector z N hs)
    (truncateVector_normalized z N hs hn)
  simpa only [truncateVector_apply] using h

theorem fieldEval_valid_of_real_finite_normalized (z : ℕ → ℝ)
    (hz : SixBirdsBH.Singularity.Completion.Validity.FiniteNormalizedField z) :
    ValidQuantumState (fieldEval (fun n => (z n : ℂ))) := by
  obtain ⟨N, hs, hn⟩ := hz
  apply fieldEval_valid_of_finite_normalized (fun n => (z n : ℂ)) N
  · intro n hN
    simp only [hs n hN, Complex.ofReal_zero]
  · have hc := congrArg (fun r : ℝ => (r : ℂ)) hn
    simpa [Complex.ofReal_sum, Complex.ofReal_pow, pow_two] using hc

/-- Same actual P43 source, with its accepted finite support and norm theorem. -/
theorem actual_route_state_valid (j : ℕ) (plus : Bool) :
    ValidQuantumState (fieldEval (fun n =>
      (SixBirdsBH.Singularity.Completion.Model.paddedRoute j plus n : ℂ))) :=
  fieldEval_valid_of_real_finite_normalized _
    (SixBirdsBH.Singularity.Completion.Validity.padded_is_normalized_finite j plus)

theorem fieldEval_matrixUnit (z : ℕ → ℂ) (i j : ℕ) :
    fieldEval z (matrixUnit i j) = star (z i) * z j := by
  simp [fieldEval, matrixUnit]

theorem limitEval_matrixUnit (i j : ℕ) : limitEval (matrixUnit i j) = 0 := rfl
theorem limitEval_one : limitEval observableOne = 1 := rfl

def coherenceReal (i j : ℕ) : Observable := matrixUnit i j + matrixUnit j i
def coherenceImag (i j : ℕ) : Observable := Complex.I • matrixUnit i j - Complex.I • matrixUnit j i

theorem fieldEval_coherenceReal (z : ℕ → ℂ) (i j : ℕ) :
    fieldEval z (coherenceReal i j) = star (z i)*z j + star (z j)*z i := by
  rw [coherenceReal, fieldEval_add, fieldEval_matrixUnit, fieldEval_matrixUnit]

theorem fieldEval_coherenceImag (z : ℕ → ℂ) (i j : ℕ) :
    fieldEval z (coherenceImag i j) =
      Complex.I * (star (z i)*z j) - Complex.I * (star (z j)*z i) := by
  rw [coherenceImag, fieldEval_sub, fieldEval_smul, fieldEval_smul,
    fieldEval_matrixUnit, fieldEval_matrixUnit]

theorem limitEval_coherenceReal (i j : ℕ) : limitEval (coherenceReal i j) = 0 := by
  simp [coherenceReal, matrixUnit, limitEval]

theorem limitEval_coherenceImag (i j : ℕ) : limitEval (coherenceImag i j) = 0 := by
  simp [coherenceImag, matrixUnit, limitEval]

def finiteProjection (N : ℕ) : Observable :=
  (0, ∑ n ∈ Finset.range N, Finsupp.single (n,n) (1 : ℂ))

theorem limitEval_finiteProjection (N : ℕ) : limitEval (finiteProjection N) = 0 := rfl

theorem quadratic_zero (A : Observable) : quadratic A (0 : ℕ →₀ ℂ) = 0 := by
  simp [quadratic, vectorNormSq, matrixEval]

theorem raw_zero_identity : quadratic observableOne (0 : ℕ →₀ ℂ) = 0 := quadratic_zero _

theorem zero_vector_not_normalized : vectorNormSq (0 : ℕ →₀ ℂ) ≠ 1 := by
  simp [vectorNormSq]

/-- This equality is a boundary-functional parametrization, not a state of
the zero vector. Compare raw_zero_identity and zero_vector_not_normalized. -/
theorem fieldEval_zero (A : Observable) : fieldEval (fun _ => 0) A = limitEval A := by
  simp [fieldEval, limitEval]

def finiteTrace (D : FiniteMatrix) : ℂ :=
  D.sum (fun ij c => if ij.1 = ij.2 then c else 0)

/-- Actual finite density/observable trace pairing, with scalar times trace D. -/
def densityEval (D : FiniteMatrix) (A : Observable) : ℂ :=
  A.1 * finiteTrace D + A.2.sum (fun ij c => D (ij.2,ij.1) * c)

theorem densityEval_matrixUnit (D : FiniteMatrix) (i j : ℕ) :
    densityEval D (matrixUnit i j) = D (j,i) := by
  simp [densityEval, matrixUnit]

theorem densityEval_one (D : FiniteMatrix) : densityEval D observableOne = finiteTrace D := by
  simp [densityEval, observableOne]

/-- Even an arbitrary finite matrix, without a positivity restriction, cannot
represent the limit on ALL matrix units and the identity simultaneously. -/
theorem limitEval_no_finite_density (D : FiniteMatrix) :
    ¬∀ A : Observable, densityEval D A = limitEval A := by
  intro h
  have hD : D = 0 := by
    apply Finsupp.ext
    rintro ⟨i,j⟩
    have he := h (matrixUnit j i)
    simpa only [densityEval_matrixUnit, limitEval_matrixUnit, Finsupp.zero_apply] using he
  have hi := h observableOne
  rw [hD] at hi
  norm_num [densityEval, finiteTrace, observableOne, limitEval] at hi

/-- A concrete finite-test bound sufficient for the mathematical bounded
extension. For the actual bounded operator it follows from Cauchy--Schwarz.
No matrix norm or C*-completion is silently defined by this predicate. -/
def QuadraticBound (A : Observable) (c : ℝ) : Prop :=
  ∀ z : ℕ →₀ ℂ, ‖quadratic A z‖ ≤ c * (vectorNormSq z).re

theorem limitEval_norm_le_of_quadraticBound (A : Observable) (c : ℝ)
    (hc : QuadraticBound A c) : ‖limitEval A‖ ≤ c := by
  obtain ⟨n, hn⟩ := finiteMatrix_missing_diagonal A.2
  have hb := hc (Finsupp.single n (1 : ℂ))
  simpa only [quadratic_basis, hn, add_zero, vectorNormSq_basis,
    Complex.one_re, mul_one, limitEval] using hb

#print axioms FiniteMatrix
#print axioms Observable
#print axioms observableOne
#print axioms matrixUnit
#print axioms finiteStar
#print axioms observableStar
#print axioms matrixEval
#print axioms vectorNormSq
#print axioms quadratic
#print axioms PositiveObservable
#print axioms fieldEval
#print axioms limitEval
#print axioms ValidQuantumState
#print axioms finiteStar_apply
#print axioms matrixEval_add
#print axioms matrixEval_smul
#print axioms matrixEval_star
#print axioms vectorNormSq_positive
#print axioms observableOne_positive
#print axioms fieldEval_add
#print axioms fieldEval_smul
#print axioms fieldEval_neg
#print axioms fieldEval_sub
#print axioms fieldEval_one
#print axioms fieldEval_star
#print axioms matrixEval_basis
#print axioms vectorNormSq_basis
#print axioms quadratic_basis
#print axioms finiteMatrix_missing_diagonal
#print axioms positive_scalar
#print axioms limitEval_valid
#print axioms quadratic_eq_fieldEval
#print axioms fieldEval_valid_of_finsupp_normalized
#print axioms truncateVector
#print axioms truncateVector_apply
#print axioms truncateVector_normalized
#print axioms fieldEval_valid_of_finite_normalized
#print axioms fieldEval_valid_of_real_finite_normalized
#print axioms actual_route_state_valid
#print axioms fieldEval_matrixUnit
#print axioms limitEval_matrixUnit
#print axioms limitEval_one
#print axioms coherenceReal
#print axioms coherenceImag
#print axioms fieldEval_coherenceReal
#print axioms fieldEval_coherenceImag
#print axioms limitEval_coherenceReal
#print axioms limitEval_coherenceImag
#print axioms finiteProjection
#print axioms limitEval_finiteProjection
#print axioms quadratic_zero
#print axioms raw_zero_identity
#print axioms zero_vector_not_normalized
#print axioms fieldEval_zero
#print axioms finiteTrace
#print axioms densityEval
#print axioms densityEval_matrixUnit
#print axioms densityEval_one
#print axioms limitEval_no_finite_density
#print axioms QuadraticBound
#print axioms limitEval_norm_le_of_quadraticBound

end SixBirdsBH.Limits.WitnessReturn
