import SixBirdsBH.Replica.Gravitational.WallFeatureGamma

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {lam b₀ B b x y t K M : ℝ} {n : ℕ}
variable {W : Type*} [MeasurableSpace W]
variable (hl : 0 < lam) (h₀ : 0 < b₀) (hB : 0 < B) (hb : b ∈ Icc b₀ B)

def angularFrequency (b : ℝ) (n : ℕ) := 2*π*n/b
def fourierC (b : ℝ) (n : ℕ) :=
  8*‖Complex.Gamma (orderPoint (angularFrequency b n))‖^2 / (3*b)
def multiplicity (n : ℕ) : ℝ := if n=0 then 2 else 4
def transferWeight (b : ℝ) (n : ℕ) := multiplicity n * b * fourierC b n ^ 2
def fourierConstant (b₀ B : ℝ) := 8*(1+B)^2/(3*b₀)

theorem coefficient_meas (n : ℕ) : Measurable (fun b => fourierC b n) := by
  have he : Measurable (fun b => Complex.Gamma (orderPoint (angularFrequency b n))) :=
    order_continuous.measurable.comp (by unfold angularFrequency; fun_prop)
  unfold fourierC
  fun_prop

theorem transfer_meas (n : ℕ) : Measurable (fun b => transferWeight b n) :=
  (measurable_const.mul measurable_id).mul ((coefficient_meas n).pow_const _)

theorem transfer_nn (n : ℕ) (hb : 0 < b) : 0 ≤ transferWeight b n := by
  have hm : 0 ≤ multiplicity n := by unfold multiplicity;split <;> norm_num
  unfold transferWeight;positivity

include h₀ hb

theorem angular_bound_order (n : ℕ) :
    ‖Complex.Gamma (orderPoint (angularFrequency b n))‖ ≤ (1+B)/(n+1:ℝ) := by
  let t := angularFrequency b n
  have hpos := h₀.trans_le hb.1
  have ht : 0 ≤ t := by unfold t angularFrequency; positivity
  have hh : b*t = 2*π*n := by
    unfold t angularFrequency
    field_simp
  have hv := order_size t
  have he : t ≤ ‖orderPoint t‖ := (le_abs_self t).trans hv.2
  have h1 : 2*(n:ℝ) ≤ B*‖orderPoint t‖ :=
    le_trans (b := b*t) (by nlinarith [Real.pi_gt_three,Nat.cast_nonneg (α := ℝ) n])
      (mul_le_mul hb.2 he ht (hpos.trans_le hb.2).le)
  have hc : 2*((n:ℝ)+1) ≤ (1+B)*‖orderPoint t‖ := by linarith [hv.1]
  rw [le_div_iff₀ (by positivity)]
  have hp := mul_le_mul_of_nonneg_right hc (norm_nonneg (Complex.Gamma (orderPoint t)))
  have hl := mul_le_mul_of_nonneg_left (order_price t) (by linarith [hb.2] : 0 ≤ 1+B)
  change ‖Complex.Gamma (orderPoint t)‖ * _ ≤ _
  linarith

theorem coefficient_price (n : ℕ) :
    |fourierC b n| ≤ fourierConstant b₀ B / (n+1:ℝ)^2 := by
  have hpos := h₀.trans_le hb.1
  unfold fourierC
  rw [abs_of_nonneg (by positivity)]
  refine (div_le_div_of_nonneg_left (by positivity)
    (show (0:ℝ) < 3*b₀ by positivity) (by linarith [hb.1])).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (angular_bound_order h₀ hb n) 2)
    (by norm_num : (0:ℝ) ≤ 8)) (by positivity : 0 ≤ 3*b₀)).trans_eq ?_
  unfold fourierConstant;rw [div_pow];ring

#print axioms angularFrequency
#print axioms fourierC
#print axioms multiplicity
#print axioms transferWeight
#print axioms fourierConstant
#print axioms coefficient_meas
#print axioms transfer_meas
#print axioms transfer_nn
#print axioms angular_bound_order
#print axioms coefficient_price
end SixBirdsBH.Replica.Gravitational.WallInverse
