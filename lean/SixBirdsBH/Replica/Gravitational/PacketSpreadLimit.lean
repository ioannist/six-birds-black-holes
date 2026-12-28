import SixBirdsBH.Replica.Gravitational.PacketSpreadPass

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.PacketSpread
open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
set_option maxHeartbeats 1300000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {L : Ω → ℝ} {d : ℕ → Gas} {j : Fin 8}

theorem var_eq (hi : Integrable L μ) (hi2 : Integrable (fun w => L w ^ 2) μ) :
    var μ L = (∫ w, L w ^ 2 ∂μ) - (∫ w, L w ∂μ)^2 := by
  let c := ∫ w, L w ∂μ
  have he (w) : centered μ L w ^ 2 = (L w)^2 - (2*c)*L w + c^2 := by
    change (L w-c)^2 = _
    ring
  unfold var
  simp_rw [he]
  have hv : Integrable (fun x => L x^2-2*c*L x) μ := hi2.sub (hi.const_mul _)
  rw [integral_add hv (integrable_const _),
    integral_sub hi2 (hi.const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  unfold c
  ring

namespace Weak
theorem mean (h : Weak d j μ L) : Integrable L μ := by
  simpa only [pow_one] using h.power 1

theorem avg_limit (h : Weak d j μ L) :
    Tendsto (fun n => (d n).avg j) atTop (𝓝 (∫ w, L w ∂μ)) := by
  simpa only [Gas.avg,pow_one] using h.power_limit 1

theorem var_limit (h : Weak d j μ L) :
    Tendsto (fun n => (d n).spread j) atTop (𝓝 (var μ L)) := by
  have he (n : ℕ) : (d n).spread j =
      (∫ x, ((d n).X j x)^2 ∂(d n).law) - ((d n).avg j)^2 :=
    var_eq ((d n).cont_int j (F := id) continuous_id)
      ((d n).cont_int j (F := fun y => y ^ 2) (by fun_prop))
  simp_rw [he, var_eq h.mean (h.power 2)]
  exact (h.power_limit 2).sub (h.avg_limit.pow 2)

theorem tilt (h : Weak d j μ L) {t : ℝ} (ht : |t| * bound ≤ 1) :
    Integrable (fun w => Real.exp (t*centered μ L w)) μ ∧
    (∫ w, Real.exp (t*centered μ L w) ∂μ) ≤ Real.exp (t^2*var μ L) := by
  let c := ∫ w, L w ∂μ
  let f (x : ℝ) := Real.exp (t*x)
  have he : Tendsto (fun n => Real.exp (t*(d n).avg j+t^2*(d n).spread j)) atTop
      (𝓝 (Real.exp (t*c+t^2*var μ L))) :=
    ((h.avg_limit.const_mul t).add (h.var_limit.const_mul (t^2))).rexp
  obtain ⟨hi,hb⟩ := h.pass f (by unfold f; fun_prop) (fun _ _ => (Real.exp_pos _).le)
    (Real.exp_pos _).le he (Eventually.of_forall fun n => (d n).raw j ht)
  have hm (w) : Real.exp (t*centered μ L w) = Real.exp (-(t*c)) * f (L w) := by
    unfold f
    rw [← Real.exp_add]
    change Real.exp (t*(L w-c)) = _
    congr 1
    ring
  simp_rw [hm]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,neg_add_cancel_left]

end Weak

#print axioms var_eq
#print axioms Weak.mean
#print axioms Weak.avg_limit
#print axioms Weak.var_limit
#print axioms Weak.tilt
end SixBirdsBH.Replica.Gravitational.PacketSpread
