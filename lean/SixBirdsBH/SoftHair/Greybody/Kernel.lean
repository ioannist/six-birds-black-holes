import SixBirdsBH.SoftHair.Greybody.Phase
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The actual l<=1 preparation kernel from the scalar spherical addition
theorem: gamma0 and gamma1 are the squared radial transmission amplitudes.
Their physical source is the separate Jost construction, not the memory
monoid. All three l=1 modes are retained as the equivalent real Cartesian
harmonic basis. Finite angular point samples are Gram matrices, not quadrature
rules or invariant fixed harmonic truncations under supertranslations. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

namespace SixBirdsBH.SoftHair.Greybody.Kernel

open Filter Topology Metric Complex
open SixBirdsBH.SoftHair.BMS

def sphereDot (x y : Sphere) : ℝ := inner ℝ x.val y.val

theorem sphereDot_sum (x y : Sphere) : sphereDot x y = ∑ a : Fin 3, x.val a*y.val a := by
  simp [sphereDot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

theorem sphereDot_self (x : Sphere) : sphereDot x x = 1 := by
  have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  simp [sphereDot, real_inner_self_eq_norm_sq, hx]

theorem sphereDot_symm (x y : Sphere) : sphereDot x y = sphereDot y x := by
  simp only [sphereDot, real_inner_comm]

theorem sphereDot_halfTurn (x y : Sphere) :
    sphereDot (sphereHalfTurn x) (sphereHalfTurn y) = sphereDot x y := by
  change inner ℝ (ambientHalfTurn x.val) (ambientHalfTurn y.val) = inner ℝ x.val y.val
  exact ambientHalfTurnLI.inner_map_map x.val y.val

theorem sphereDot_abs_le_one (x y : Sphere) : |sphereDot x y| ≤ 1 := by
  have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hy : ‖y.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  simpa only [sphereDot, hx, hy, one_mul] using abs_real_inner_le_norm x.val y.val

/-- Preparation-filtered physical covariance: the full l=0 and l=1
multiplets with their actual radial transmission weights. -/
def bandKernel (g0 g1 : ℝ) (x y : Sphere) : ℂ :=
  (((g0+3*g1*sphereDot x y)/(4*Real.pi):ℝ):ℂ)

theorem bandKernel_diagonal (g0 g1 : ℝ) (x : Sphere) :
    bandKernel g0 g1 x x = (((g0+3*g1)/(4*Real.pi):ℝ):ℂ) := by
  simp [bandKernel, sphereDot_self]

theorem bandKernel_hermitian (g0 g1 : ℝ) (x y : Sphere) :
    bandKernel g0 g1 y x = conj (bandKernel g0 g1 x y) := by
  unfold bandKernel
  rw [sphereDot_symm y x]
  exact (Complex.conj_ofReal _).symm

theorem bandKernel_halfTurn (g0 g1 : ℝ) (x y : Sphere) :
    bandKernel g0 g1 (sphereHalfTurn x) (sphereHalfTurn y) = bandKernel g0 g1 x y := by
  simp only [bandKernel, sphereDot_halfTurn]

theorem bandKernel_bound (g0 g1 : ℝ) (x y : Sphere) :
    ‖bandKernel g0 g1 x y‖ ≤ (|g0|+3*|g1|)/(4*Real.pi) := by
  have hd : 0 < 4*Real.pi := by positivity
  have hm := mul_le_mul_of_nonneg_left (sphereDot_abs_le_one x y)
    (show 0 ≤ 3*|g1| by positivity)
  simp only [bandKernel, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  calc
    |g0+3*g1*sphereDot x y| ≤ |g0|+|3*g1*sphereDot x y| := abs_add_le _ _
    _ = |g0|+3*|g1| * |sphereDot x y| := by simp [abs_mul]
    _ ≤ |g0|+3*|g1| := by nlinarith [hm]

/-- Four actual real harmonic features, including the entire Cartesian
dipole multiplet. The square roots incorporate the physical nonnegative
transmission weights and standard area normalization. -/
def modeFeature (g0 g1 : ℝ) (x : Sphere) : Fin 4 → ℝ :=
  ![Real.sqrt (g0/(4*Real.pi)),
    Real.sqrt (3*g1/(4*Real.pi))*x.val 0,
    Real.sqrt (3*g1/(4*Real.pi))*x.val 1,
    Real.sqrt (3*g1/(4*Real.pi))*x.val 2]

theorem modeFeature_gram (g0 g1 : ℝ) (h0 : 0 ≤ g0) (h1 : 0 ≤ g1) (x y : Sphere) :
    (∑ a : Fin 4, modeFeature g0 g1 x a*modeFeature g0 g1 y a) =
      (g0+3*g1*sphereDot x y)/(4*Real.pi) := by
  have hd : 0 < 4*Real.pi := by positivity
  have hs0 := Real.sq_sqrt (div_nonneg h0 hd.le)
  have hs1 := Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) h1) hd.le)
  calc
    _ = (Real.sqrt (g0/(4*Real.pi)))^2 +
        (Real.sqrt (3*g1/(4*Real.pi)))^2*sphereDot x y := by
      rw [sphereDot_sum]
      simp [modeFeature, Fin.sum_univ_four, Fin.sum_univ_three] <;> ring
    _ = _ := by rw [hs0, hs1]; ring

def preparationColumns {J : Type} (g0 g1 : ℝ) (samples : J → Sphere) : Matrix (Fin 4) J ℂ :=
  fun a b => (modeFeature g0 g1 (samples b) a:ℂ)

/-- Actual angular samples of the physical preparation covariance; no
measurable nearest selector or continuum integration is used. -/
def sampledKernel {J : Type} (g0 g1 : ℝ) (samples : J → Sphere) : Matrix J J ℂ :=
  fun a b => bandKernel g0 g1 (samples a) (samples b)

theorem sampledKernel_gram {J : Type} [Fintype J]
    (g0 g1 : ℝ) (h0 : 0 ≤ g0) (h1 : 0 ≤ g1) (samples : J → Sphere) :
    sampledKernel g0 g1 samples =
      (preparationColumns g0 g1 samples)ᴴ*preparationColumns g0 g1 samples := by
  ext a b
  change bandKernel g0 g1 (samples a) (samples b) =
    ∑ m : Fin 4, star (modeFeature g0 g1 (samples a) m:ℂ)*
      (modeFeature g0 g1 (samples b) m:ℂ)
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  exact congrArg (fun t : ℝ => (t:ℂ)) (modeFeature_gram g0 g1 h0 h1 (samples a) (samples b)).symm

theorem sampledKernel_posSemidef {J : Type} [Fintype J] [DecidableEq J]
    (g0 g1 : ℝ) (h0 : 0 ≤ g0) (h1 : 0 ≤ g1) (samples : J → Sphere) :
    (sampledKernel g0 g1 samples).PosSemidef := by
  rw [sampledKernel_gram g0 g1 h0 h1 samples]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The physical bounded preparation kernel pays the hypothesis of the
accepted varying-frequency phase return on the SAME BMS finite decoder. -/
theorem bandKernel_quantized_return (g0 g1 : ℝ) (f : Supertranslation)
    (nuSeq : ℕ → ℝ) (nu : ℝ) (hnu : Tendsto nuSeq atTop (𝓝 nu)) :
    TendstoUniformly
      (fun (j : ℕ) (p : Sphere × Sphere) =>
        phaseKernel (nuSeq j) (quantizedParameter j f) (bandKernel g0 g1) p.1 p.2)
      (fun p => phaseKernel nu f (bandKernel g0 g1) p.1 p.2) atTop := by
  apply quantized_kernel_uniform_return f nuSeq nu hnu (bandKernel g0 g1)
    ((|g0|+3*|g1|)/(4*Real.pi))
  · positivity
  · exact bandKernel_bound g0 g1

theorem bandKernel_swave (g0 : ℝ) :
    bandKernel g0 0 = fun _ _ => ((g0/(4*Real.pi):ℝ):ℂ) := by
  funext x y
  simp [bandKernel]

/-- The actual physical s-wave preparation is nonzero when its transmission
weight is positive. The SAME smooth physical supertranslation changes the
east/west off-diagonal correlation and preserves both diagonals. -/
theorem actual_swave_kernel_split (g0 : ℝ) (hg : 0 < g0) :
    phaseKernel (Real.pi/2) nonrigidParameter.val (bandKernel g0 0)
      equatorEast equatorEast = ((g0/(4*Real.pi):ℝ):ℂ) ∧
    phaseKernel (Real.pi/2) nonrigidParameter.val (bandKernel g0 0)
      equatorWest equatorWest = ((g0/(4*Real.pi):ℝ):ℂ) ∧
    phaseKernel (Real.pi/2) nonrigidParameter.val (bandKernel g0 0)
      equatorEast equatorWest ≠ ((g0/(4*Real.pi):ℝ):ℂ) := by
  have hc : ((g0/(4*Real.pi):ℝ):ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (div_pos hg (show 0 < 4*Real.pi by positivity))
  simp only [bandKernel_swave]
  exact actual_smooth_kernel_split _ hc

#print axioms sphereDot
#print axioms sphereDot_sum
#print axioms sphereDot_self
#print axioms sphereDot_symm
#print axioms sphereDot_halfTurn
#print axioms sphereDot_abs_le_one
#print axioms bandKernel
#print axioms bandKernel_diagonal
#print axioms bandKernel_hermitian
#print axioms bandKernel_halfTurn
#print axioms bandKernel_bound
#print axioms modeFeature
#print axioms modeFeature_gram
#print axioms preparationColumns
#print axioms sampledKernel
#print axioms sampledKernel_gram
#print axioms sampledKernel_posSemidef
#print axioms bandKernel_quantized_return
#print axioms bandKernel_swave
#print axioms actual_swave_kernel_split

end SixBirdsBH.SoftHair.Greybody.Kernel
