import SixBirdsBH.Replica.Gravitational.WallEndpointChamber

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {x y t s z a b u v lam L K : ℝ}
open BohrThermalEmissionContinuumReturn
variable (hl : 0 < lam)

variable {F G : ℝ → ℝ → ℝ} {M : ℝ} {W : Type*} [MeasurableSpace W]

theorem PairLip.enlarge (h : PairLip b K F) (hk : K ≤ M) :
    PairLip b M F := by
  refine ⟨h.nn.trans hk, fun x hx y hy => (h.size x hx y hy).trans hk,?_⟩
  intro x hx y hy x' hx' y' hy'
  exact (h.move x hx y hy x' hx' y' hy').trans
    (mul_le_mul_of_nonneg_right hk (by positivity))

theorem PairLip.scale (h : PairLip b K F) (z : ℝ) :
    PairLip b (|z| * K) (fun x y => z * F x y) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nn,?_,?_⟩
  · intro x hx y hy
    exact price_mul le_rfl (h.size x hx y hy)
  · intro x hx y hy x' hx' y' hy'
    rw [←mul_sub,mul_assoc]
    exact price_mul le_rfl (h.move x hx y hy x' hx' y' hy')

theorem pair_integral {μ : Measure W} {P : W → ℝ} {f : W → ℝ → ℝ → ℝ}
    (hi : Integrable P μ) (hm : ∀ x y, Measurable (fun t => f t x y))
    (hf : ∀ᵐ t ∂μ, PairLip b (P t) (f t)) :
    PairLip b (∫ t, P t ∂μ) (fun x y => ∫ t, f t x y ∂μ) := by
  have ht (x : ℝ) (hx : |x| ≤ b) (y : ℝ) (hy : |y| ≤ b) :
      ∀ᵐ t ∂μ, ‖f t x y‖ ≤ P t := hf.mono fun t h => by
    rw [Real.norm_eq_abs]
    exact h.size x hx y hy
  refine ⟨integral_nonneg_of_ae (hf.mono fun _ h => h.nn),?_,?_⟩
  · intro x hx y hy
    rw [←Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hi (ht x hx y hy)
  · intro x hx y hy x' hx' y' hy'
    rw [←Real.norm_eq_abs,←integral_sub
      (hi.mono' (hm x y).aestronglyMeasurable (ht x hx y hy))
      (hi.mono' (hm x' y').aestronglyMeasurable (ht x' hx' y' hy')),
      ←integral_mul_const]
    apply norm_integral_le_of_norm_le (hi.mul_const _)
    filter_upwards [hf] with t h
    rw [Real.norm_eq_abs]
    exact h.move x hx y hy x' hx' y' hy'

#print axioms PairLip.enlarge
#print axioms PairLip.scale
#print axioms pair_integral
end SixBirdsBH.Replica.Gravitational.WallInverse
