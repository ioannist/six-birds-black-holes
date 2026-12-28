import SixBirdsBH.Replica.Gravitational.SourceLimitMoments

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

variable {μ : ℕ → Measure W} [∀ d, IsProbabilityMeasure (μ d)] {f : ℕ → W → ℝ}

theorem scalar_cut {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) :
    x ≤ ε + (ε^5)⁻¹ * x^6 := by
  rcases le_total x ε with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_left hε.le)
    rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le h 5) hx).trans_eq (by ring)

/-- A bound for the sixth power of each moment pays all lower powers.
This uses no independent-coordinate premise. -/
theorem by_sixth (hm : ∀ d, Measurable (f d)) (hn : ∀ d w, 0 ≤ f d w)
    (hi : ∀ d, 2 ≤ d → ∀ p : ℕ, 0 < p → Integrable (fun w => f d w ^ (p*6)) (μ d))
    (hl : ∀ p : ℕ, 0 < p → Tendsto (fun d => ∫ w, f d w ^ (p*6) ∂μ d) atTop (𝓝 0)) :
    Small μ f := by
  have he (d w) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
      f d w ^ p ≤ ε + (ε^5)⁻¹ * f d w ^ (p*6) := by
    rw [pow_mul]
    exact scalar_cut (pow_nonneg (hn d w) p) hε
  have hint (d : ℕ) (hd : 2 ≤ d) (p : ℕ) : Integrable (fun w => f d w^p) (μ d) := by
    rcases p.eq_zero_or_pos with rfl | hp
    · simp
    · exact under ((hm d).pow_const _) (fun w => pow_nonneg (hn d w) _)
        (fun w => he d w p one_pos)
        ((integrable_const _).add ((hi d hd p hp).const_mul _))
  refine ⟨hm,hn,hint,?_⟩
  intro p hp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh := half_pos hε
  have hr := (hl p hp).const_mul ((ε/2)^5)⁻¹
  rw [mul_zero] at hr
  filter_upwards [hr.eventually_lt_const hh,eventually_ge_atTop (2:ℕ)] with d h hd
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun w => pow_nonneg (hn d w) p))]
  have hh' := integral_mono (hint d hd p)
    ((integrable_const (ε/2)).add ((hi d hd p hp).const_mul ((ε/2)^5)⁻¹))
    (fun w => he d w p hh)
  simp only [Pi.add_apply,integral_add (integrable_const _) ((hi d hd p hp).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul] at hh'
  exact hh'.trans_lt ((add_lt_add_right h (ε/2)).trans_eq (add_halves ε))

#print axioms scalar_cut
#print axioms by_sixth
end SixBirdsBH.Replica.Gravitational.SourceLimit
