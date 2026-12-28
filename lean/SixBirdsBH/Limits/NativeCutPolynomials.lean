import SixBirdsQGGR.Foundation.PartialTrace
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic

/-!
Actual real-coordinate quartics for native complex-matrix cut events.
No encoding, polynomial-realization, or polynomial-degree premise is used.
The raw identities hold for every complex matrix, including nonunitaries.
-/

noncomputable section
open scoped BigOperators Matrix

namespace SixBirdsBH.Limits.NativeCutPolynomials

abbrev Variables (ι : Type*) := ι × ι × Bool
abbrev Polynomial (ι : Type*) := MvPolynomial (Variables ι) ℝ

variable {ι A B : Type*} [Fintype ι] [Fintype A] [Fintype B]

/-- False is a real coordinate, true an imaginary coordinate. -/
def coordinates (U : Matrix ι ι ℂ) : Variables ι → ℝ :=
  fun v => if v.2.2 then (U v.1 v.2.1).im else (U v.1 v.2.1).re

def realVariable (i j : ι) : Polynomial ι := MvPolynomial.X (i,j,false)
def imagVariable (i j : ι) : Polynomial ι := MvPolynomial.X (i,j,true)

/-- Coordinates of star(U i x) * U j y. -/
def productReal (i x j y : ι) : Polynomial ι :=
  realVariable i x * realVariable j y + imagVariable i x * imagVariable j y

def productImag (i x j y : ι) : Polynomial ι :=
  realVariable i x * imagVariable j y - imagVariable i x * realVariable j y

def normPolynomial (p q : Polynomial ι) : Polynomial ι := p*p+q*q

/-- The actual reduced outer product of the x-th column in the given cut. -/
def rawReduced (e : ι ≃ (A × B)) (U : Matrix ι ι ℂ) (x : ι) : Matrix A A ℂ :=
  fun a b => ∑ z, U (e.symm (a,z)) x * star (U (e.symm (b,z)) x)

def rawColumn (U : Matrix ι ι ℂ) (x : ι) : Matrix ι ι ℂ :=
  Matrix.vecMulVec (fun i => U i x) (star (fun i => U i x))

/-- This is the existing partial-trace matrix semantics, not a new cut criterion. -/
theorem rawReduced_eq_partialTrace (e : ι ≃ (A × B)) (U : Matrix ι ι ℂ) (x : ι) :
    rawReduced e U x = SixBirdsQGGR.partialTraceRight
      ((rawColumn U x).submatrix e.symm e.symm) := by
  rfl

def reducedReal (e : ι ≃ (A × B)) (x : ι) (a b : A) : Polynomial ι :=
  ∑ z, productReal (e.symm (b,z)) x (e.symm (a,z)) x

def reducedImag (e : ι ≃ (A × B)) (x : ι) (a b : A) : Polynomial ι :=
  ∑ z, productImag (e.symm (b,z)) x (e.symm (a,z)) x

def crossInner (e : ι ≃ (A × B)) (U : Matrix ι ι ℂ)
    (x y : ι) (z w : B) : ℂ :=
  ∑ a, star (U (e.symm (a,z)) x) * U (e.symm (a,w)) y

def innerReal (e : ι ≃ (A × B)) (x y : ι) (z w : B) : Polynomial ι :=
  ∑ a, productReal (e.symm (a,z)) x (e.symm (a,w)) y

def innerImag (e : ι ≃ (A × B)) (x y : ι) (z w : B) : Polynomial ι :=
  ∑ a, productImag (e.symm (a,z)) x (e.symm (a,w)) y

/-- Operational cross-class overlap as an explicit sum of squares. -/
def overlapPolynomial (e : ι ≃ (A × B)) (x y : ι) : Polynomial ι :=
  ∑ z, ∑ w, normPolynomial (innerReal e x y z w) (innerImag e x y z w)

/-- Descriptive density-label collision as an explicit sum of squares. -/
def collisionPolynomial (e : ι ≃ (A × B)) (x y : ι) : Polynomial ι :=
  ∑ a, ∑ b, normPolynomial
    (reducedReal e x a b - reducedReal e y a b)
    (reducedImag e x a b - reducedImag e y a b)

def overlap (e : ι ≃ (A × B)) (U : Matrix ι ι ℂ) (x y : ι) : ℝ :=
  ∑ z, ∑ w, Complex.normSq (crossInner e U x y z w)

def collision (e : ι ≃ (A × B)) (U : Matrix ι ι ℂ) (x y : ι) : ℝ :=
  ∑ a, ∑ b, Complex.normSq (rawReduced e U x a b - rawReduced e U y a b)

@[simp] theorem eval_productReal (U : Matrix ι ι ℂ) (i x j y : ι) :
    MvPolynomial.eval (coordinates U) (productReal i x j y) =
      (star (U i x) * U j y).re := by
  simp [productReal, realVariable, imagVariable, coordinates,
    Complex.mul_re, Complex.star_def] <;> ring

@[simp] theorem eval_productImag (U : Matrix ι ι ℂ) (i x j y : ι) :
    MvPolynomial.eval (coordinates U) (productImag i x j y) =
      (star (U i x) * U j y).im := by
  simp [productImag, realVariable, imagVariable, coordinates,
    Complex.mul_im, Complex.star_def] <;> ring

@[simp] theorem eval_reducedReal (e : ι ≃ (A × B)) (U : Matrix ι ι ℂ)
    (x : ι) (a b : A) :
    MvPolynomial.eval (coordinates U) (reducedReal e x a b) =
      (rawReduced e U x a b).re := by
  simp [reducedReal, rawReduced, mul_comm]

@[simp] theorem eval_reducedImag (e : ι ≃ (A × B)) (U : Matrix ι ι ℂ)
    (x : ι) (a b : A) :
    MvPolynomial.eval (coordinates U) (reducedImag e x a b) =
      (rawReduced e U x a b).im := by
  simp [reducedImag, rawReduced, mul_comm]

@[simp] theorem eval_innerReal (e : ι ≃ (A × B)) (U : Matrix ι ι ℂ)
    (x y : ι) (z w : B) :
    MvPolynomial.eval (coordinates U) (innerReal e x y z w) =
      (crossInner e U x y z w).re := by
  simp [innerReal, crossInner]

@[simp] theorem eval_innerImag (e : ι ≃ (A × B)) (U : Matrix ι ι ℂ)
    (x y : ι) (z w : B) :
    MvPolynomial.eval (coordinates U) (innerImag e x y z w) =
      (crossInner e U x y z w).im := by
  simp [innerImag, crossInner]

theorem eval_overlapPolynomial (e : ι ≃ (A × B)) (U : Matrix ι ι ℂ) (x y : ι) :
    MvPolynomial.eval (coordinates U) (overlapPolynomial e x y) = overlap e U x y := by
  simp [overlapPolynomial, overlap, normPolynomial, Complex.normSq_apply]

theorem eval_collisionPolynomial (e : ι ≃ (A × B)) (U : Matrix ι ι ℂ) (x y : ι) :
    MvPolynomial.eval (coordinates U) (collisionPolynomial e x y) = collision e U x y := by
  simp [collisionPolynomial, collision, normPolynomial, Complex.normSq_apply]

private theorem degree_add_le (p q : Polynomial ι) {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p+q).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_add p q).trans (max_le hp hq)

private theorem degree_sub_le (p q : Polynomial ι) {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p-q).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_sub p q).trans (max_le hp hq)

private theorem degree_mul_le (p q : Polynomial ι) {d k : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ k) :
    (p*q).totalDegree ≤ d+k :=
  (MvPolynomial.totalDegree_mul p q).trans (Nat.add_le_add hp hq)

private theorem degree_sum_le {C : Type*} [Fintype C] (f : C → Polynomial ι) {d : ℕ}
    (hf : ∀ c, (f c).totalDegree ≤ d) : (∑ c, f c).totalDegree ≤ d := by
  exact MvPolynomial.totalDegree_finsetSum_le (fun c _ => hf c)

theorem productReal_degree (i x j y : ι) : (productReal i x j y).totalDegree ≤ 2 := by
  unfold productReal
  apply degree_add_le
  · exact degree_mul_le _ _ (d:=1) (k:=1) (by simp [realVariable]) (by simp [realVariable])
  · exact degree_mul_le _ _ (d:=1) (k:=1) (by simp [imagVariable]) (by simp [imagVariable])

theorem productImag_degree (i x j y : ι) : (productImag i x j y).totalDegree ≤ 2 := by
  unfold productImag
  apply degree_sub_le
  · exact degree_mul_le _ _ (d:=1) (k:=1) (by simp [realVariable]) (by simp [imagVariable])
  · exact degree_mul_le _ _ (d:=1) (k:=1) (by simp [imagVariable]) (by simp [realVariable])

theorem reducedReal_degree (e : ι ≃ (A × B)) (x : ι) (a b : A) :
    (reducedReal e x a b).totalDegree ≤ 2 :=
  degree_sum_le _ (fun _ => productReal_degree _ _ _ _)

theorem reducedImag_degree (e : ι ≃ (A × B)) (x : ι) (a b : A) :
    (reducedImag e x a b).totalDegree ≤ 2 :=
  degree_sum_le _ (fun _ => productImag_degree _ _ _ _)

theorem innerReal_degree (e : ι ≃ (A × B)) (x y : ι) (z w : B) :
    (innerReal e x y z w).totalDegree ≤ 2 :=
  degree_sum_le _ (fun _ => productReal_degree _ _ _ _)

theorem innerImag_degree (e : ι ≃ (A × B)) (x y : ι) (z w : B) :
    (innerImag e x y z w).totalDegree ≤ 2 :=
  degree_sum_le _ (fun _ => productImag_degree _ _ _ _)

private theorem normPolynomial_degree (p q : Polynomial ι)
    (hp : p.totalDegree ≤ 2) (hq : q.totalDegree ≤ 2) :
    (normPolynomial p q).totalDegree ≤ 4 := by
  exact degree_add_le _ _ (degree_mul_le _ _ hp hp) (degree_mul_le _ _ hq hq)

theorem overlapPolynomial_degree (e : ι ≃ (A × B)) (x y : ι) :
    (overlapPolynomial e x y).totalDegree ≤ 4 := by
  apply degree_sum_le
  intro z
  apply degree_sum_le
  intro w
  exact normPolynomial_degree _ _ (innerReal_degree e x y z w) (innerImag_degree e x y z w)

theorem collisionPolynomial_degree (e : ι ≃ (A × B)) (x y : ι) :
    (collisionPolynomial e x y).totalDegree ≤ 4 := by
  apply degree_sum_le
  intro a
  apply degree_sum_le
  intro b
  exact normPolynomial_degree _ _
    (degree_sub_le _ _ (reducedReal_degree e x a b) (reducedReal_degree e y a b))
    (degree_sub_le _ _ (reducedImag_degree e x a b) (reducedImag_degree e y a b))

theorem overlap_nonneg (e : ι ≃ (A × B)) (U : Matrix ι ι ℂ) (x y : ι) :
    0 ≤ overlap e U x y := by
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))

theorem collision_nonneg (e : ι ≃ (A × B)) (U : Matrix ι ι ℂ) (x y : ι) :
    0 ≤ collision e U x y := by
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))

theorem overlap_zero_iff (e : ι ≃ (A × B)) (U : Matrix ι ι ℂ) (x y : ι) :
    overlap e U x y = 0 ↔ ∀ z w, crossInner e U x y z w = 0 := by
  classical
  constructor
  · intro h z w
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ => Finset.sum_nonneg (fun w _ => Complex.normSq_nonneg
        (crossInner e U x y z w)))).mp h z (Finset.mem_univ z)
    have hw := (Finset.sum_eq_zero_iff_of_nonneg
      (fun w _ => Complex.normSq_nonneg (crossInner e U x y z w))).mp
        hz w (Finset.mem_univ w)
    exact Complex.normSq_eq_zero.mp hw
  · intro h
    simp [overlap, h]

theorem collision_zero_iff (e : ι ≃ (A × B)) (U : Matrix ι ι ℂ) (x y : ι) :
    collision e U x y = 0 ↔ rawReduced e U x = rawReduced e U y := by
  classical
  constructor
  · intro h
    funext a b
    have ha := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => Finset.sum_nonneg (fun b _ => Complex.normSq_nonneg
        (rawReduced e U x a b - rawReduced e U y a b)))).mp h a (Finset.mem_univ a)
    have hb := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => Complex.normSq_nonneg (rawReduced e U x a b - rawReduced e U y a b))).mp
        ha b (Finset.mem_univ b)
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hb)
  · intro h
    simp [collision, h]

private theorem sum_four_swap (f : A → A → B → B → ℂ) :
    (∑ z, ∑ w, ∑ a, ∑ b, f a b z w) = ∑ a, ∑ b, ∑ z, ∑ w, f a b z w := by
  classical
  calc
    _ = ∑ z, ∑ a, ∑ w, ∑ b, f a b z w := by
      apply Finset.sum_congr rfl
      intro z _
      exact Finset.sum_comm
    _ = ∑ a, ∑ z, ∑ w, ∑ b, f a b z w := Finset.sum_comm
    _ = ∑ a, ∑ z, ∑ b, ∑ w, f a b z w := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro z _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm

/-- The sum of squares is exactly the actual reduced-state trace overlap. -/
theorem overlap_complex_trace (e : ι ≃ (A × B)) (U : Matrix ι ι ℂ) (x y : ι) :
    (overlap e U x y : ℂ) = Matrix.trace (rawReduced e U x * rawReduced e U y) := by
  classical
  have hn (z : ℂ) : (Complex.normSq z : ℂ) = star z * z := by
    simpa only [Complex.star_def] using Complex.normSq_eq_conj_mul_self (z:=z)
  have hs (f : A → ℂ) : star (∑ a, f a) = ∑ a, star (f a) :=
    map_sum (starRingEnd ℂ) f Finset.univ
  simp only [overlap, Complex.ofReal_sum, hn, crossInner, hs, star_mul, star_star,
    Finset.sum_mul, Finset.mul_sum, Matrix.trace, Matrix.mul_apply, rawReduced]
  calc
    _ = ∑ z, ∑ w, ∑ a, ∑ b,
        U (e.symm (a,z)) x * star (U (e.symm (b,z)) x) *
          U (e.symm (b,w)) y * star (U (e.symm (a,w)) y) := by
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by
      rw [sum_four_swap]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      dsimp only
      unfold rawReduced
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro w _
      ring

theorem overlap_eq_trace_re (e : ι ≃ (A × B)) (U : Matrix ι ι ℂ) (x y : ι) :
    overlap e U x y = (Matrix.trace (rawReduced e U x * rawReduced e U y)).re := by
  simpa using congrArg Complex.re (overlap_complex_trace e U x y)

theorem eval_overlap_zero_iff_trace (e : ι ≃ (A × B)) (U : Matrix ι ι ℂ) (x y : ι) :
    MvPolynomial.eval (coordinates U) (overlapPolynomial e x y) = 0 ↔
      Matrix.trace (rawReduced e U x * rawReduced e U y) = 0 := by
  rw [eval_overlapPolynomial]
  constructor
  · intro h
    rw [← overlap_complex_trace, h]
    simp
  · intro h
    rw [overlap_eq_trace_re, h]
    rfl

theorem eval_collision_zero_iff (e : ι ≃ (A × B)) (U : Matrix ι ι ℂ) (x y : ι) :
    MvPolynomial.eval (coordinates U) (collisionPolynomial e x y) = 0 ↔
      rawReduced e U x = rawReduced e U y := by
  rw [eval_collisionPolynomial, collision_zero_iff]

#print axioms rawReduced_eq_partialTrace
#print axioms eval_productReal
#print axioms eval_productImag
#print axioms eval_reducedReal
#print axioms eval_reducedImag
#print axioms eval_innerReal
#print axioms eval_innerImag
#print axioms eval_overlapPolynomial
#print axioms eval_collisionPolynomial
#print axioms productReal_degree
#print axioms productImag_degree
#print axioms reducedReal_degree
#print axioms reducedImag_degree
#print axioms innerReal_degree
#print axioms innerImag_degree
#print axioms overlapPolynomial_degree
#print axioms collisionPolynomial_degree
#print axioms overlap_nonneg
#print axioms collision_nonneg
#print axioms overlap_zero_iff
#print axioms collision_zero_iff
#print axioms overlap_complex_trace
#print axioms overlap_eq_trace_re
#print axioms eval_overlap_zero_iff_trace
#print axioms eval_collision_zero_iff

end SixBirdsBH.Limits.NativeCutPolynomials
