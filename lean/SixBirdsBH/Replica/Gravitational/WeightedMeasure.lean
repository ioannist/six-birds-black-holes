import SixBirdsBH.Replica.Gravitational.WeightedAverage

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

variable (h : 0 < l)

def quantCell (d : ℕ) (i : Fin d) : Cell l := point h (quant h d i)

theorem mass_identity (f : SingleTest l) :
    (∫ x, f (point h x) ∂(qLaw h : Measure ℝ)) = ∫ y, f y ∂bohrRawQProbabilityMeasure l := by
  have hc : Continuous (bohrRawQDensity l) := by
    unfold bohrRawQDensity
    exact ((bohr_raw_q_profile_smooth h).continuous.mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).div_const _
  have hn (x : ℝ) : 0 ≤ bohrRawQDensity l x := by
    by_cases hx : |x| < bohrRawRadius l
    · exact ((bohr_raw_q_density_support h).1.mpr hx).le
    · rw [(bohr_raw_q_density_support h).2 (le_of_not_gt hx)]
  change (∫ x, f (point h x) ∂(volume.withDensity (fun x => ENNReal.ofReal (bohrRawQDensity l x)))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (hc.measurable.ennreal_ofReal)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hn _),smul_eq_mul,mul_comm (bohrRawQDensity l _)]
  rw [angle_integral h (fun x => f (point h x)),bohr_raw_q_probability_measure_integral h,
    intervalIntegral.integral_of_le (by positivity : 0 ≤ Real.pi / l),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact integral_congr_ae (ae_of_all _ fun x => by
    have he : point h (bohrRawRadius l * Real.cos (l*x)) = bohrRawQAngleMap l x :=
      projIcc_val _ (bohrRawQAngleMap l x)
    dsimp only
    rw [he])

theorem quant_weak (f : SingleTest l) :
    Tendsto (fun d : ℕ => (d : ℝ)⁻¹ * ∑ i, f (quantCell h d i))
      atTop (𝓝 (∫ y, f y ∂bohrRawQProbabilityMeasure l)) := by
  rw [← mass_identity h f]
  exact q_classical_locations_weak h (fun x => f (point h x))
    (f.continuous.comp continuous_projIcc)

abbrev Acting (l : ℝ) := SingleTest l →L[ℝ] SingleTest l

def IsNative (l g Φ Ω : ℝ) (Lq : Acting l) :=
  ∀ (f : SingleTest l) (x : Cell l),
    (Lq f) x = ∫ y, bohrFixedQMehlerKernel g Φ Ω l x.val y.val * (f y - f x)
      ∂bohrRawQProbabilityMeasure l

include h in
theorem native_exists (g Φ : ℝ) (hΩ : 0 < Ω) :
    ∃ Lq, IsNative l g Φ Ω Lq := by
  letI := bohr_raw_q_probability_measure_isProb h
  obtain ⟨Lq,he,_⟩ := bohr_finite_source_to_mehler_generator_and_semigroup_tendsto
    (g := g) (Φ := Φ) hΩ h (le_refl (0:ℝ)) (bohrRawQProbabilityMeasure l)
    (quantCell h) (quant_weak h)
  exact ⟨Lq,he⟩

#print axioms mass_identity
#print axioms quant_weak
#print axioms native_exists
end SixBirdsBH.Replica.Gravitational.SourceLimit
