import SixBirdsBH.Replica.Gravitational.WallEndpointTails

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

def angular (lam b : ℝ) (P : ℝ → ℝ) (x y : ℝ) :=
  ∫ d in Ioo 0 b, P d * radial lam b d x y

theorem angular_meas (lam : ℝ) {B X Y : W → ℝ} {P : W → ℝ → ℝ}
    (hb : Measurable B) (hx : Measurable X) (hy : Measurable Y)
    (hp : Measurable (Function.uncurry P)) :
    Measurable (fun w => angular lam (B w) (P w) (X w) (Y w)) := by
  let f (w : W) (d : ℝ) := (Ioo 0 (B w)).indicator
    (fun s => P w s * radial lam (B w) s (X w) (Y w)) d
  have he (w : W) : angular lam (B w) (P w) (X w) (Y w) = ∫ d, f w d := by
    unfold f angular
    rw [integral_indicator measurableSet_Ioo]
  simp_rw [he]
  refine measurable_param volume f ?_
  have hi := hp.mul (radial_meas lam (hb.comp measurable_fst) measurable_snd
    (hx.comp measurable_fst) (hy.comp measurable_fst))
  have hs : MeasurableSet {w : W × ℝ | w.2 ∈ Ioo 0 (B w.1)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hb.comp measurable_fst))
  convert hi.indicator hs using 1

def radialPrice (lam : ℝ) := (1+pointPrice lam)/4

include hl

theorem radialPrice_pos : 0 < radialPrice lam := by
  have := pointPrice_pos hl
  unfold radialPrice;positivity

theorem angular_bound (hb : 0 < b) (P : ℝ → ℝ) (hp : Measurable P) {M : ℝ}
    (hm : ∀ d ∈ Ioo 0 b, |P d| ≤ M) :
    PairLip (chamber lam) (b*(M*radialPrice lam)) (angular lam b P) := by
  have hi : IntegrableOn (fun _ : ℝ => M*radialPrice lam) (Ioo 0 b) :=
    integrableOn_const (by simp)
  have he := pair_integral (f := fun d x y => P d*radial lam b d x y) hi
    (fun _ _ => hp.mul (radial_meas lam measurable_const measurable_id
      measurable_const measurable_const)) ((ae_restrict_mem measurableSet_Ioo).mono fun d hd =>
        ((radial_bound hl hd).scale (P d)).enlarge
          (mul_le_mul_of_nonneg_right (hm d hd) (radialPrice_pos hl).le))
  rw [setIntegral_const,Real.volume_real_Ioo_of_le hb.le,sub_zero,smul_eq_mul] at he
  exact he

#print axioms angular
#print axioms angular_meas
#print axioms radialPrice
#print axioms radialPrice_pos
#print axioms angular_bound
end SixBirdsBH.Replica.Gravitational.WallInverse
