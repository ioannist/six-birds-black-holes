import SixBirdsBH.Replica.Gravitational.WallEndpointAngle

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

def density (b : ℝ) := sinh (b/2)/2

def imageKernel (lam b x y : ℝ) :=
  density b * angular lam b (imageSum b) x y

def waveKernel (lam b : ℝ) (n : ℕ) :=
  angular lam b (fun d => cos (2*π*n*d/b))

theorem density_nonneg (hb : 0 < b) : 0 ≤ density b :=
  div_nonneg (sinh_nonneg_iff.mpr (by positivity)) (by norm_num)

theorem density_price (b : ℝ) : density b ≤ exp (b/2)/4 := by
  rw [density,Real.sinh_eq]
  linarith [exp_pos (-(b/2))]

theorem imageKernel_meas (lam : ℝ) {B X Y : W → ℝ}
    (hb : Measurable B) (hx : Measurable X) (hy : Measurable Y) :
    Measurable (fun w => imageKernel lam (B w) (X w) (Y w)) := by
  have he : Measurable (fun w => density (B w)) := by unfold density;fun_prop
  exact he.mul (angular_meas lam (P := fun w => imageSum (B w)) hb hx hy
    (imageSum_meas (hb.comp measurable_fst) measurable_snd))

theorem waveKernel_meas (lam : ℝ) (n : ℕ) {B X Y : W → ℝ}
    (hb : Measurable B) (hx : Measurable X) (hy : Measurable Y) :
    Measurable (fun w => waveKernel lam (B w) n (X w) (Y w)) := by
  refine angular_meas lam (P := fun w d => cos (2*π*n*d/(B w))) hb hx hy ?_
  unfold Function.uncurry
  fun_prop

include hl

theorem waveKernel_bound (hb : 0 < b) (n : ℕ) :
    PairLip (chamber lam) (b*radialPrice lam) (waveKernel lam b n) := by
  simpa only [one_mul] using angular_bound hl hb
    (fun d => cos (2*π*n*d/b)) (by fun_prop) (fun _ _ => Real.abs_cos_le_one _)

include hb₀ hb in
theorem imageKernel_bound :
    PairLip (chamber lam)
      (imageConstant b₀ * radialPrice lam / 4 * b * exp (-(3/2)*b))
      (imageKernel lam b) := by
  have h := hb₀.trans_le hb
  have hi := angular_bound hl h (imageSum b)
    (imageSum_meas measurable_const measurable_id) (fun _ hd => (image_bound hb₀ hb hd).2)
  refine (hi.scale (density b)).enlarge ?_
  rw [abs_of_nonneg (density_nonneg h)]
  refine (mul_le_mul_of_nonneg_right (density_price b) hi.nn).trans_eq ?_
  rw [show -(3/2)*b = b/2 + -2*b by ring,Real.exp_add]
  ring

#print axioms density
#print axioms imageKernel
#print axioms waveKernel
#print axioms density_nonneg
#print axioms density_price
#print axioms imageKernel_meas
#print axioms waveKernel_meas
#print axioms waveKernel_bound
#print axioms imageKernel_bound
end SixBirdsBH.Replica.Gravitational.WallInverse
