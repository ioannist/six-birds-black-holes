import SixBirdsBH.Replica.Gravitational.WallEndpointIntegral

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {x y t s z a b u v lam L K : ℝ}
open BohrThermalEmissionContinuumReturn
variable (hl : 0 < lam)

variable {F G : ℝ → ℝ → ℝ} {M : ℝ} {W : Type*} [MeasurableSpace W]

theorem radial_average (f : ℝ → ℝ → ℝ → ℝ) (M : ℝ)
    (hm : ∀ x y, Measurable (fun t => f t x y))
    (hf : ∀ t, 0 < t → PairLip b (exp (-2*t)*M) (f t)) :
    PairLip b (M/2) (fun x y => ∫ t in Ioi 0, f t x y) := by
  have hi := (integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0) 0).mul_const M
  have hh := pair_integral hi hm
    ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => hf t ht))
  rw [integral_mul_const,integral_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0)] at hh
  convert hh using 1
  norm_num
  ring

def height (b d : ℝ) := cosh (d/2)/sinh (d/2)+cosh ((b-d)/2)/sinh ((b-d)/2)

def argument (d z w : ℝ) := 2*√(z*w)/sinh (d/2)

def radialTerm (lam b d z w x y : ℝ) :=
  exp (-(height b d*(z+w))) *
    (endpoint lam x (argument d z w)*endpoint lam y (argument (b-d) z w))

def radial (lam b d x y : ℝ) :=
  ∫ z in Ioi 0, ∫ w in Ioi 0, radialTerm lam b d z w x y

theorem height_lower {d : ℝ} (hd : d ∈ Ioo 0 b) : 2 ≤ height b d := by
  have ht (x : ℝ) (hx : 0 < x) : 1 ≤ cosh (x/2)/sinh (x/2) := by
    refine (one_le_div (sinh_pos_iff.mpr (by positivity))).mpr ?_
    have he := Real.cosh_sub_sinh (x/2)
    linarith [exp_pos (-(x/2))]
  unfold height
  linarith [ht d hd.1,ht (b-d) (sub_pos.mpr hd.2)]

theorem argument_pos {d w : ℝ} (hd : 0 < d) (hz : 0 < z) (hw : 0 < w) :
    0 < argument d z w :=
  div_pos (by positivity) (sinh_pos_iff.mpr (by positivity))

theorem radial_drop {d w : ℝ} (hd : d ∈ Ioo 0 b) (hz : 0 < z) (hw : 0 < w) :
    exp (-(height b d*(z+w))) ≤ exp (-2*w)*exp (-2*z) := by
  rw [←exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right (height_lower hd) (by positivity : 0 ≤ z+w)]

#print axioms radial_average
#print axioms height
#print axioms argument
#print axioms radialTerm
#print axioms radial
#print axioms height_lower
#print axioms argument_pos
#print axioms radial_drop
end SixBirdsBH.Replica.Gravitational.WallInverse
