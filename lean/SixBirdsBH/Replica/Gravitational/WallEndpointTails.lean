import SixBirdsBH.Replica.Gravitational.WallEndpointImage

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

include hb₀ hb

theorem tail_charge (hd : 0 ≤ d) (n : ℕ) :
    tailWeight b d n ≤ imageFactor b₀ * exp (-2*b) * exp (-2*b₀)^n := by
  have hn : (n:ℝ)*b₀ ≤ (n:ℝ)*b := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
  have he : b₀ ≤ d+(n+1:ℝ)*b := by
    nlinarith [mul_nonneg (Nat.cast_nonneg n) hb₀.le]
  refine (ray_bound hb₀ he).trans ?_
  rw [mul_assoc,←exp_nat_mul,←exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (imageFactor_nn _)

def imageConstant (b₀ : ℝ) := 2*imageFactor b₀*(1-exp (-2*b₀))⁻¹

omit hb in
theorem imageConstant_nn : 0 ≤ imageConstant b₀ := by
  have h := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith : -2*b₀ < 0))
  have he := imageFactor_nn b₀
  unfold imageConstant; positivity

theorem image_bound (hd : d ∈ Ioo 0 b) :
    Summable (fun n => tailWeight b d n + tailWeight b (b-d) n) ∧
    |imageSum b d| ≤ imageConstant b₀ * exp (-2*b) := by
  have hc : exp (-2*b₀) < 1 := exp_lt_one_iff.mpr (by linarith)
  have ht := (summable_geometric_of_lt_one (exp_pos _).le hc).mul_left
    (2*imageFactor b₀*exp (-2*b))
  have h (n : ℕ) : tailWeight b d n + tailWeight b (b-d) n ≤
      2*imageFactor b₀*exp (-2*b)*exp (-2*b₀)^n := by
    linarith [tail_charge hb₀ hb hd.1.le n,tail_charge hb₀ hb (sub_nonneg.mpr hd.2.le) n]
  have hn (n : ℕ) : 0 ≤ tailWeight b d n + tailWeight b (b-d) n := by
    unfold tailWeight; positivity
  have hs := ht.of_nonneg_of_le hn h
  refine ⟨hs,?_⟩
  rw [imageSum,abs_of_nonneg (tsum_nonneg hn)]
  refine (hs.tsum_le_tsum h ht).trans_eq ?_
  rw [tsum_mul_left,tsum_geometric_of_lt_one (exp_pos _).le hc,imageConstant]
  ring

omit hb₀ hb in
@[fun_prop] theorem imageSum_meas {B d : W → ℝ} (hb : Measurable B) (hd : Measurable d) :
    Measurable (fun w => imageSum (B w) (d w)) := by
  refine countable_measurable_sum
    (fun n w => tailWeight (B w) (d w) n + tailWeight (B w) (B w-d w) n) ?_
  intro n
  unfold tailWeight
  fun_prop

#print axioms tail_charge
#print axioms imageConstant
#print axioms imageConstant_nn
#print axioms image_bound
#print axioms imageSum_meas
end SixBirdsBH.Replica.Gravitational.WallInverse
