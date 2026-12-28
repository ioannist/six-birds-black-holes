import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Instances.Real.Lemmas

/-! Bondi shear and news for a spherical mean in an adapted angular frame.
Components are in an angular dyad orthonormal for the unit round sphere.
Sphere isotropy fixes the symmetric angular block under a quarter turn.
Its area normalization then fixes its scale, pointwise in retarded time. -/
noncomputable section
namespace SixBirdsBH.Singularity.SphericalBondiNews

open Filter Matrix
open scoped Topology
abbrev Angular := Matrix (Fin 2) (Fin 2) ℝ
def turn : Angular := !![0,-1;1,0]

theorem round_block (G : Angular) (r : ℝ) (hs : G.transpose = G)
    (hi : turn.transpose * G * turn = G) (hp : 0 ≤ G 0 0)
    (ha : G.det = r^4) : G = r^2 • 1 := by
  have h01 := congrFun (congrFun hs 0) 1
  have h00 := congrFun (congrFun hi 0) 0
  have h10 := congrFun (congrFun hi 1) 0
  simp [turn, Matrix.mul_apply, Fin.sum_univ_two] at h00 h10 h01
  rw [Matrix.det_fin_two] at ha
  have hdiag : G 1 1 = G 0 0 := by linarith
  have hoff : G 0 1 = 0 := by linarith
  have hoff' : G 1 0 = 0 := by linarith
  have hroot : G 0 0 = r^2 := by
    apply (sq_eq_sq₀ hp (sq_nonneg r)).mp
    rw [hdiag, hoff, hoff'] at ha
    nlinarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hroot, hdiag, hoff, hoff']

/-- The order-r coefficient in the actual Bondi expansion is uniquely zero.
Its retarded-time derivative (news) vanishes in this same frame. The metric
need only have the specified angular geometry on the exterior tail. -/
theorem shear_and_news (G : ℝ → ℝ → Angular) (C : ℝ → Angular)
    (hgeom : ∀ u, ∀ᶠ r in atTop, (G u r).transpose = G u r ∧
      turn.transpose * G u r * turn = G u r ∧ 0 ≤ G u r 0 0 ∧ (G u r).det = r^4)
    (hbondi : ∀ u i j, Tendsto (fun r : ℝ =>
      ((G u r) i j - (r^2 • (1 : Angular)) i j) / r) atTop (𝓝 (C u i j))) :
    (∀ u, C u = 0) ∧ ∀ u i j, HasDerivAt (fun t => C t i j) 0 u := by
  have hc (u : ℝ) : C u = 0 := by
    ext i j
    have hz : (fun r : ℝ => ((G u r) i j - (r^2 • (1 : Angular)) i j) / r)
        =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [hgeom u] with r hr
      rw [round_block _ _ hr.1 hr.2.1 hr.2.2.1 hr.2.2.2]
      simp
    exact tendsto_nhds_unique (hbondi u i j) (tendsto_const_nhds.congr' hz.symm)
  refine ⟨hc, fun u i j => ?_⟩
  simp_rw [hc]
  exact hasDerivAt_const _ _

#print axioms round_block
#print axioms shear_and_news
end SixBirdsBH.Singularity.SphericalBondiNews
