import SixBirdsBH.Replica.Gravitational.PacketSpreadBox

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.PacketSpread
open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
set_option maxHeartbeats 1300000

/-- Only bounded continuous functions on the nonnegative half-line are tested.
A common list and sequence will be used for all eight coordinates. -/
structure Weak (d : ℕ → Gas) (j : Fin 8) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → ℝ) : Prop where
  meas : Measurable L
  nn : ∀ w, 0 ≤ L w
  test : ∀ F : ℝ → ℝ, Continuous F → (∃ B : ℝ, ∀ x ≥ 0, |F x| ≤ B) →
    Tendsto (fun n => ∫ x, F ((d n).X j x) ∂(d n).law) atTop (𝓝 (∫ w, F (L w) ∂μ))

namespace Weak

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {L : Ω → ℝ} {d : ℕ → Gas} {j : Fin 8}

theorem avg_bounded (h : Weak d j μ L) :
    ∃ C : ℝ, ∀ᶠ n in atTop, (d n).avg j ≤ C := by
  let F (x : ℝ) := Real.exp (-(radius/2)*x)
  have hc : Continuous F := by unfold F; fun_prop
  have hb (x : ℝ) (hx : 0 ≤ x) : |F x| ≤ 1 := by
    have hr := radius_pos
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx)
  let a := ∫ w, F (L w) ∂μ
  have hi : Integrable (fun w => F (L w)) μ := by
    refine Integrable.of_bound (hc.measurable.comp h.meas).aestronglyMeasurable 1
      (ae_of_all _ fun w => ?_)
    exact hb _ (h.nn w)
  have ha : 0 < a := integral_exp_pos hi
  refine ⟨-Real.log (a/2)/(radius/4),?_⟩
  filter_upwards [(h.test F hc ⟨1,hb⟩).eventually (lt_mem_nhds (half_lt_self ha))] with n hn
  have he : a/2 < Real.exp (-(radius/4)*(d n).avg j) :=
    lt_of_lt_of_le hn ((d n).negative j)
  have hr := radius_pos
  rw [le_div_iff₀ (by positivity)]
  linarith [(Real.log_lt_iff_lt_exp (half_pos ha)).mpr he]

theorem power_bounded (h : Weak d j μ L) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      (∫ x, ((d n).X j x)^k ∂(d n).law) ≤ B := by
  obtain ⟨C,hC⟩ := h.avg_bounded
  let A := (k.factorial:ℝ) / radius^k
  have hr := radius_pos
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨A*Real.exp (2*radius*C),by positivity,?_⟩
  filter_upwards [hC] with n hn
  let e := d n
  have hi : Integrable (fun x => e.X j x ^ k) e.law :=
    e.cont_int j (F := fun y => y^k) (by fun_prop)
  have he : Integrable (fun x => Real.exp (radius*e.X j x)) e.law :=
    e.cont_int j (F := fun y => Real.exp (radius*y)) (by fun_prop)
  refine (integral_mono hi (he.const_mul A) ?_).trans ?_
  · intro x
    change e.X j x ^ k ≤ A * Real.exp (radius*e.X j x)
    have hz := Real.pow_div_factorial_le_exp (x := radius*e.X j x)
      (mul_nonneg hr.le (e.nonneg_X j x)) k
    rw [mul_pow,div_le_iff₀ (by positivity)] at hz
    unfold A
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    simpa only [mul_comm (radius^k),mul_comm (Real.exp _)] using hz
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((e.positive j).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hn (by positivity)))) ha

end Weak

#print axioms Weak.avg_bounded
#print axioms Weak.power_bounded
end SixBirdsBH.Replica.Gravitational.PacketSpread
