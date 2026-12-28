import SixBirdsBH.Limits.NativeCutPolynomials
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.UnitaryGroup

/-! Equations for the complexification of realified SU in Becker–Breuillard's
degree convention (arXiv:2512.15364v1, §3 and (7.1)). Coordinates remain
the very same real and imaginary entries used to construct the cut event. -/

noncomputable section
namespace SixBirdsBH.Limits.NativeEscapeGeometry
open NativeCutPolynomials MvPolynomial
open scoped Matrix BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Poly (ι : Type*) := MvPolynomial (Variables ι) ℂ

def entry (sgn : ℂ) (i j : ι) : Poly ι :=
  X (i,j,false) + C sgn * X (i,j,true)

def gramEquation (i j : ι) : Poly ι :=
  (∑ k, entry (-Complex.I) k i * entry Complex.I k j) -
    C ((1 : Matrix ι ι ℂ) i j)

def detEquation : Poly ι := Matrix.det (entry Complex.I : Matrix ι ι (Poly ι)) - 1

theorem entry_degree (sgn : ℂ) (i j : ι) : (entry sgn i j).totalDegree ≤ 1 := by
  apply (totalDegree_add ..).trans
  apply max_le (by simp)
  exact (totalDegree_mul ..).trans (by simp)

theorem gram_degree (i j : ι) : (gramEquation i j).totalDegree ≤ 2 := by
  apply (totalDegree_sub ..).trans
  apply max_le _ (by simp)
  apply totalDegree_finsetSum_le
  intro k _
  exact (totalDegree_mul ..).trans (Nat.add_le_add (entry_degree ..) (entry_degree ..))

theorem determinant_degree : (detEquation (ι := ι)).totalDegree ≤ Fintype.card ι := by
  apply (totalDegree_sub ..).trans
  apply max_le _ (by simp)
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_smul_le ..).trans
  apply (totalDegree_finset_prod ..).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => entry_degree Complex.I (σ i) i)

theorem quartic_degree (p : Polynomial ι) :
    (MvPolynomial.map Complex.ofRealHom p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset _ _)

/-- The polynomial change (x,y) ↔ (x+iy,x−iy) is invertible over ℂ. -/
theorem coordinate_inverse (a b : ℂ) :
    (a+b)/2 + Complex.I*((a-b)/(2*Complex.I)) = a ∧
    (a+b)/2 - Complex.I*((a-b)/(2*Complex.I)) = b := by
  constructor <;> field_simp <;> ring

/-- All solutions over ℂ lie on one graph over determinant-one matrices. -/
theorem graph_iff (A B : Matrix ι ι ℂ) :
    B.transpose * A = 1 ∧ A.det = 1 ↔ B.transpose = A.adjugate ∧ A.det = 1 := by
  constructor
  · rintro ⟨hl, hd⟩
    refine ⟨?_, hd⟩
    calc B.transpose = B.transpose * (A * A.adjugate) := by simp [Matrix.mul_adjugate, hd]
         _ = A.adjugate := by rw [← mul_assoc, hl, one_mul]
  · rintro ⟨hl, hd⟩
    simp [hl, Matrix.adjugate_mul, hd]

def point (U : Matrix ι ι ℂ) (v : Variables ι) : ℂ := coordinates U v

theorem eval_entries (U : Matrix ι ι ℂ) (i j : ι) :
    eval (point U) (entry Complex.I i j) = U i j ∧
    eval (point U) (entry (-Complex.I) i j) = star (U i j) := by
  simp [entry, point, coordinates] <;> constructor <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

theorem real_quartic (p : Polynomial ι) (U : Matrix ι ι ℂ) :
    eval (point U) (MvPolynomial.map Complex.ofRealHom p) =
      Complex.ofRealHom (eval (coordinates U) p) := by
  rw [map_eval]
  rfl

theorem real_group_equations (U : Matrix.specialUnitaryGroup ι ℂ) :
    (∀ i j, eval (point U.val) (gramEquation i j) = 0) ∧
    eval (point U.val) detEquation = 0 := by
  obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp U.property
  constructor
  · intro i j
    simp only [gramEquation, map_sub, map_sum, map_mul, eval_C,
      (eval_entries U.val _ _).1, (eval_entries U.val _ _).2, sub_eq_zero]
    exact congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hu) i) j
  · simp only [detEquation, map_sub, map_one, sub_eq_zero, RingHom.map_det]
    convert hd using 2
    ext i j
    exact (eval_entries U.val i j).1

/-- Iterated affine Bézout. The only geometric inputs here are the degree
of affine space and the single-hypersurface intersection inequality on closed
sets. Each member of the list has its own degree price; constant or redundant
equations cost at most one. -/
def locus (qs : List (Poly ι)) : Set (Variables ι → ℂ) :=
  {z | ∀ q ∈ qs, eval z q = 0}

theorem successive_cuts (deg : Set (Variables ι → ℂ) → ℕ)
    (space : deg Set.univ ≤ 1)
    (cut : ∀ (qs : List (Poly ι)) (q : Poly ι),
      deg (locus (q :: qs)) ≤ max 1 q.totalDegree * deg (locus qs))
    (qs : List (Poly ι)) : deg (locus qs) ≤ (qs.map (fun q => max 1 q.totalDegree)).prod := by
  induction qs with
  | nil => simpa [locus] using space
  | cons q qs ih => exact (cut qs q).trans (Nat.mul_le_mul_left _ ih)

theorem quartic_locus_bound (deg : Set (Variables ι → ℂ) → ℕ)
    (space : deg Set.univ ≤ 1)
    (cut : ∀ (qs : List (Poly ι)) (q : Poly ι),
      deg (locus (q :: qs)) ≤ max 1 q.totalDegree * deg (locus qs))
    (hD : 1 ≤ Fintype.card ι) (p : Polynomial ι) (hp : p.totalDegree ≤ 4) :
    let pairs := (Finset.univ : Finset (ι × ι)).toList
    deg (locus (MvPolynomial.map Complex.ofRealHom p :: detEquation ::
      pairs.map (fun ij => gramEquation ij.1 ij.2))) ≤
      4 * Fintype.card ι * 2 ^ (Fintype.card ι ^ 2) := by
  intro pairs
  have bound (ls : List (ι × ι)) :
      ((ls.map (fun ij => max 1 (gramEquation ij.1 ij.2).totalDegree))).prod ≤ 2 ^ ls.length := by
    induction ls with
    | nil => simp
    | cons h t ih =>
      simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul (max_le (by decide) (gram_degree h.1 h.2)) ih
  apply (successive_cuts deg space cut _).trans
  simp only [List.map_cons, List.prod_cons, List.map_map]
  have hlen : pairs.length = Fintype.card ι ^ 2 := by simp [pairs, pow_two]
  rw [← hlen, Nat.mul_assoc]
  exact Nat.mul_le_mul (max_le (by decide) ((quartic_degree p).trans hp))
    (Nat.mul_le_mul (max_le hD determinant_degree) (bound pairs))

#print axioms real_group_equations
#print axioms graph_iff
#print axioms real_quartic
#print axioms eval_entries
#print axioms coordinate_inverse
#print axioms quartic_locus_bound
end SixBirdsBH.Limits.NativeEscapeGeometry
