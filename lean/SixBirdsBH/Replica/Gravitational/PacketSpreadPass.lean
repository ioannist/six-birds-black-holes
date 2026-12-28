import SixBirdsBH.Replica.Gravitational.PacketSpreadWeak
import SixBirdsBH.Replica.Gravitational.PacketSpreadCutoffs

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.PacketSpread
open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
set_option maxHeartbeats 1300000

namespace Weak

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {L : Ω → ℝ} {d : ℕ → Gas} {j : Fin 8}

omit [IsProbabilityMeasure μ] in
theorem capped (h : Weak d j μ L) (F : ℝ → ℝ)
    (hc : Continuous F) (hn : ∀ y ≥ 0, 0 ≤ F y) (m : ℕ) :
    Tendsto (fun n => ∫ x, min (F ((d n).X j x)) (m:ℝ) ∂(d n).law) atTop
      (𝓝 (∫ w, min (F (L w)) (m:ℝ) ∂μ)) := by
  refine h.test (fun y => min (F y) (m:ℝ)) (hc.min continuous_const) ⟨m,?_⟩
  intro y hy
  rw [abs_of_nonneg (le_min (hn _ hy) (Nat.cast_nonneg _))]
  exact min_le_right _ _

theorem pass (h : Weak d j μ L) (F : ℝ → ℝ) (hc : Continuous F)
    (hn : ∀ y ≥ 0, 0 ≤ F y) {b : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hb : Tendsto b atTop (𝓝 C))
    (hf : ∀ᶠ n in atTop, (∫ x, F ((d n).X j x) ∂(d n).law) ≤ b n) :
    Integrable (fun w => F (L w)) μ ∧ (∫ w, F (L w) ∂μ) ≤ C := by
  refine lift_cutoff (hc.measurable.comp h.meas) (fun w => hn _ (h.nn w)) hC (fun m => ?_)
  refine le_of_tendsto_of_tendsto (h.capped F hc hn m) hb ?_
  filter_upwards [hf] with n he
  refine (integral_mono ?_ ((d n).cont_int j hc) (fun x => min_le_left _ _)).trans he
  exact cutoff_int (hc.measurable.comp ((d n).continuous_X j).measurable)
    (fun x => hn _ ((d n).nonneg_X j x)) _

theorem power (h : Weak d j μ L) (k : ℕ) :
    Integrable (fun w => L w ^ k) μ := by
  obtain ⟨B,hB,hb⟩ := h.power_bounded k
  exact (h.pass (fun y => y ^ k) (by fun_prop) (fun _ hy => pow_nonneg hy _)
    hB tendsto_const_nhds hb).1

theorem power_limit (h : Weak d j μ L) (k : ℕ) :
    Tendsto (fun n => ∫ x, ((d n).X j x)^k ∂(d n).law) atTop
      (𝓝 (∫ w, L w^k ∂μ)) := by
  obtain ⟨B,hB,hb⟩ := h.power_bounded (k*2)
  have hc : Continuous (fun y : ℝ => y^k) := by fun_prop
  have hn : ∀ y : ℝ, 0 ≤ y → 0 ≤ y^k := fun _ hy => pow_nonneg hy _
  have hs : Integrable (fun w => (L w^k)^2) μ ∧ (∫ w, (L w^k)^2 ∂μ) ≤ B := by
    simp_rw [← pow_mul]
    exact h.pass (fun y => y^(k*2)) (by fun_prop) (fun _ hy => pow_nonneg hy _) hB
      tendsto_const_nhds hb
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (B / (ε/3))
  have hm0 : 0 < (m:ℝ) := lt_of_le_of_lt (by positivity) hm
  have he : B / m < ε/3 := by
    rw [div_lt_iff₀ hm0,mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < ε/3)).mp hm
  have hu := cutoff_error (h.power k) (fun w => hn _ (h.nn w)) (h.meas.pow_const k)
    hs.1 hs.2 hm0
  filter_upwards [hb,Metric.tendsto_nhds.mp (h.capped _ hc hn m) (ε/3) (by positivity)]
    with n hb' ha
  have hi := (d n).cont_int j hc
  have hj : Integrable (fun x => (((d n).X j x)^k)^2) (d n).law :=
    (d n).cont_int j (F := fun y => (y^k)^2) (by fun_prop)
  have hv := cutoff_error hi (fun x => hn _ ((d n).nonneg_X j x))
    (((d n).continuous_X j).measurable.pow_const k) hj (C := B) (by
      simp_rw [← pow_mul]
      exact hb') hm0
  rw [Real.dist_eq] at ha ⊢
  obtain ⟨u,v⟩ := abs_le.mp hu
  obtain ⟨y,z⟩ := abs_le.mp hv
  obtain ⟨p,q⟩ := abs_lt.mp ha
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end Weak

#print axioms Weak.capped
#print axioms Weak.pass
#print axioms Weak.power
#print axioms Weak.power_limit
end SixBirdsBH.Replica.Gravitational.PacketSpread
