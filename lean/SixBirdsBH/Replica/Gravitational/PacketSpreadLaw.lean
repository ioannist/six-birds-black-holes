import SixBirdsBH.Replica.Gravitational.PacketSpreadNormalization

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.PacketSpread
open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
set_option maxHeartbeats 1300000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Band

variable (b : Band)

def Z (p : ι → ℝ → ℝ) := ∫ x, (detAt p x)^2 ∂b.joint ι

def gas (p : ι → ℝ → ℝ) :=
  (ENNReal.ofReal (b.Z p))⁻¹ • (b.joint ι).withDensity (fun x => ENNReal.ofReal ((detAt p x)^2))

theorem expect {p : ι → ℝ → ℝ} (hp : ∀ i, Continuous (p i)) (G : (ι → ℝ) → ℝ) :
    (∫ x, G x ∂b.gas p) = (b.Z p)⁻¹ * ∫ x, (detAt p x)^2 * G x ∂b.joint ι := by
  have hn : 0 ≤ b.Z p := integral_nonneg (fun _ => sq_nonneg _)
  rw [gas,integral_smul_measure,integral_withDensity_eq_integral_toReal_smul
    (((detAt_cont hp).pow 2).measurable.ennreal_ofReal) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),
    ENNReal.toReal_inv,ENNReal.toReal_ofReal hn]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]

theorem nonzero {p : ι → ℝ → ℝ} (hp : ∀ i, Continuous (p i)) [IsProbabilityMeasure (b.gas p)] :
    b.Z p ≠ 0 := by
  intro h
  have he := b.expect hp (fun _ => 1)
  simp [h] at he

theorem finite_mark (p : ι → ℝ → ℝ) [IsProbabilityMeasure (b.gas p)]
    {G : (ι → ℝ) → ℝ} (hg : Continuous G) : Integrable G (b.gas p) := by
  have hc : IsCompact (Set.univ.pi (fun _ : ι => b.I)) := isCompact_univ_pi fun _ => b.compact
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  apply Integrable.of_bound hg.aestronglyMeasurable C
  have hm : b.gas p ≪ b.joint ι := by
    intro S h
    rw [gas,Measure.smul_apply,withDensity_absolutelyContinuous _ _ h,smul_zero]
  have hu : ∀ᵐ x ∂b.joint ι, x ∈ Set.univ.pi (fun _ : ι => b.I) := by
    rw [b.joint_eq]
    exact ae_restrict_mem hc.measurableSet
  exact hm.ae_le (hu.mono fun _ hx => hC _ hx)

/-- This frame evaluates every integrable test of the original whole-box
law. In particular it works for the square and both exponential signs. -/
theorem chart {p : ι → ℝ → ℝ} (hp : ∀ i, Continuous (p i))
    [IsProbabilityMeasure (b.gas p)] {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ A : Chart ι, A.f = f ∧ ∀ G : (ι → ℝ) → ℝ,
      ((Fintype.card ι).factorial : ℝ) * (∫ x, G x ∂b.gas p) =
        ∫ x, (detAt A.p x)^2 * G x ∂A.b.joint ι := by
  have hn := b.nonzero hp
  have hdet : (b.mass p).det ≠ 0 := by
    intro h
    apply hn
    rw [Z,normalization b hp,h,mul_zero]
  obtain ⟨C,m,h0,h1⟩ := b.normalized hp hdet hf
  let A : Chart ι := ⟨b, mix p C, f, m, mix_cont hp C, hf, h0, h1⟩
  have ht := normalization b (mix_cont hp C)
  rw [h0,det_one,mul_one] at ht
  simp_rw [detAt_mix,mul_pow,integral_const_mul] at ht
  change C.det^2*b.Z p = _ at ht
  refine ⟨A,rfl,fun G => ?_⟩
  change _ = ∫ x, (detAt (mix p C) x)^2 * G x ∂b.joint ι
  rw [b.expect hp,← ht]
  simp_rw [detAt_mix,mul_pow,mul_assoc (C.det^2),integral_const_mul]
  field_simp

end Band

#print axioms Band.expect
#print axioms Band.nonzero
#print axioms Band.finite_mark
#print axioms Band.chart
end SixBirdsBH.Replica.Gravitational.PacketSpread
