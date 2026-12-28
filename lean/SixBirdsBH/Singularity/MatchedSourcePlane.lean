import SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

abbrev Plane := Fin 2 → ℝ
abbrev Vec := Fin 4 → ℝ
abbrev Pair := Matrix (Fin 2) (Fin 2) ℝ
abbrev Form := Matrix (Fin 4) (Fin 4) ℝ
variable {w z X Z γ u a b t q : ℝ} {E : Form}

theorem size (y : Plane) (hy : y ≠ 0) : 0 < dotProduct y y := by
  rw [dotProduct,Fin.sum_univ_two]
  by_contra! h
  have h0 : y 0 = 0 := by nlinarith [sq_nonneg (y 1)]
  have h1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0)]
  apply hy
  ext i
  fin_cases i <;> assumption

theorem projected (v y : Plane) :
    dotProduct v y ^ 2 ≤ dotProduct v v * dotProduct y y := by
  simp only [dotProduct,Fin.sum_univ_two]
  nlinarith only [sq_nonneg (v 0 * y 1 - v 1 * y 0)]

theorem transverse {v : Plane} (y : Plane) (hx : 0 < X)
    (h : dotProduct v v ≤ X * t / 16) :
    dotProduct v y ^ 2 / X ≤ t * dotProduct y y / 16 := by
  rw [div_le_iff₀ hx]
  have hy : 0 ≤ dotProduct y y := by
    simp only [dotProduct,Fin.sum_univ_two]
    nlinarith [sq_nonneg (y 0),sq_nonneg (y 1)]
  exact (projected v y).trans ((mul_le_mul_of_nonneg_right h hy).trans (by apply le_of_eq; ring))

theorem cross (x y : ℝ) (ht : 0 ≤ t) (ha : |a| ≤ t) :
    a*x*y ≤ t*(x^2+y^2)/2 := by
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul,abs_mul]
  calc
    _ ≤ t*|x| * |y| := by gcongr
    _ = t*(|x| * |y|) := mul_assoc _ _ _
    _ ≤ t*((x^2+y^2)/2) := mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]) ht
    _ = _ := by ring

theorem anisotropy (D : Pair) (y : Plane) (ht : 0 ≤ t)
    (h : ∀ i j, |D i j| ≤ t/8) :
    dotProduct y (D *ᵥ y) ≤ t * dotProduct y y / 4 := by
  have f (i j : Fin 2) := cross (y i) (y j) (by positivity) (h i j)
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  linarith only [f 0 0, f 1 1, f 0 1, f 1 0]

theorem angular (p : ℝ) (hp : 7*t/8 ≤ p) (D : Pair)
    (ht : 0 ≤ t) (h : ∀ i j, |D i j| ≤ t/8) (y : Plane) (hy : y ≠ 0) :
    5*t*dotProduct y y / 8 ≤ dotProduct y ((p • (1 : Pair) - D) *ᵥ y) := by
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hp (size y hy).le,anisotropy D y ht h]

#print axioms size
#print axioms projected
#print axioms transverse
#print axioms cross
#print axioms anisotropy
#print axioms angular
end SixBirdsBH.Singularity.MatchedSource
