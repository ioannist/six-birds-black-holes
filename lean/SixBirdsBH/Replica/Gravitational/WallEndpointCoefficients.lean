import SixBirdsBH.Replica.Gravitational.WallEndpointNormalization

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {x y t s z a b u v lam L K : ℝ}
open BohrThermalEmissionContinuumReturn
variable (hl : 0 < lam)

variable {F G : ℝ → ℝ → ℝ} {M : ℝ} {W : Type*} [MeasurableSpace W]

variable {b₀ d : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b)

def cylinderBound (b₀ : ℝ) := exp (cylinderPrice b₀ * exp (-2*b₀))

def imageScale (lam b : ℝ) := lam * √(bohrEmptyScalarPartition b) / diskScale lam

def windingFactor (lam b₀ : ℝ) (n : ℕ) (x y : ℝ) :=
  let b := lam*(n+1:ℝ)
  if b₀ ≤ b then imageScale lam b * (imageKernel lam b x y * kernelInverse lam x y)
  else 0

def sourceImage (lam b₀ : ℝ) (n : ℕ) (x y : ℝ) :=
  let b := lam*(n+1:ℝ)
  if b₀ ≤ b then lam * √(bohrEmptyScalarPartition b) / diskScale lam *
    (imageKernel lam b x y / nativeGamma lam x y)
  else 0

include hb₀ hb in
theorem cylinder_bound : bohrEmptyScalarPartition b ≤ cylinderBound b₀ := by
  obtain ⟨_,ht,he,_⟩ := cylinder_log hb₀ hb
  have hp := (cylinder_log hb₀ le_rfl)
  have hc : 0 ≤ cylinderPrice b₀ :=
    nonneg_of_mul_nonneg_left (hp.1.trans hp.2.1) (exp_pos _)
  rw [←he,cylinderBound]
  exact exp_le_exp.mpr (ht.trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hc))

include hl

theorem winding_exact (n : ℕ) (hx : |x| ≤ chamber lam) (hy : |y| ≤ chamber lam) :
    windingFactor lam b₀ n x y = sourceImage lam b₀ n x y := by
  simp only [windingFactor,sourceImage,imageScale,div_eq_mul_inv,inverse_exact hl hx hy]

theorem winding_meas (b₀ : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (windingFactor lam b₀ n)) := by
  unfold Function.uncurry windingFactor
  dsimp only
  split
  · exact measurable_const.mul
      ((imageKernel_meas lam measurable_const measurable_fst measurable_snd).mul
        (inverse_smooth hl).continuous.measurable)
  exact measurable_const

include hb₀ hb in
theorem imageScale_bound :
    |imageScale lam b| ≤ lam * √(cylinderBound b₀) / diskScale lam := by
  have hD := disk_pos hl
  unfold imageScale
  rw [abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (cylinder_bound hb₀ hb)) hl.le) hD.le

#print axioms cylinderBound
#print axioms imageScale
#print axioms windingFactor
#print axioms sourceImage
#print axioms cylinder_bound
#print axioms winding_exact
#print axioms winding_meas
#print axioms imageScale_bound
end SixBirdsBH.Replica.Gravitational.WallInverse
