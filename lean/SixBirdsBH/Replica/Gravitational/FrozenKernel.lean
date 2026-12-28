import SixBirdsBH.Replica.Gravitational.FrozenActions

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

variable (h : 0 < l)

include h in
theorem K_continuous : Continuous (fun p : Cell l × Cell l =>
    bohrMehlerKernel l p.1.val p.2.val) := by
  have hr := radius_pos h
  have hu (x : Cell l) : |x.val / bohrRawRadius l| ≤ 1 := by
    rw [abs_div,abs_of_pos hr,div_le_one hr]
    exact abs_le.mpr x.2
  have hz : |(0 : ℝ) / bohrRawRadius l| ≤ 1 := by simp
  have hc := (bohr_mehler_ratio_continuousOn h hz hz).comp_continuous
    (continuous_subtype_val.prodMap continuous_subtype_val)
    (fun p : Cell l × Cell l => ⟨p.1.2,p.2.2⟩)
  refine ((continuous_const (y := bohrMehlerKernel l 0 0)).mul (hc.pow 2)).congr ?_
  intro p
  have h0 := bohr_mehler_kernel_pos h hz hz
  have hp := bohr_mehler_kernel_pos h (hu p.1) (hu p.2)
  change bohrMehlerKernel l 0 0 * bohrMehlerRatio l p.1.val p.2.val 0 0 ^ 2 = _
  rw [bohrMehlerRatio,Real.sq_sqrt (div_nonneg hp.le h0.le),mul_div_cancel₀ _ h0.ne']

def nativeK : SquareTest l := ⟨_,K_continuous h⟩

def endpoint (f : SingleTest l) : SquareTest l :=
  ⟨fun p => f p.2,f.continuous.comp continuous_snd⟩

def averageK (u : SquareTest l) : SingleTest l := by
  haveI := bohr_raw_q_probability_measure_isProb h
  refine ⟨fun x => ∫ y, bohrMehlerKernel l x.val y.val * u (x,y) ∂bohrRawQProbabilityMeasure l,?_⟩
  have ht := continuous_parametric_integral_of_continuous (μ := bohrRawQProbabilityMeasure l)
    (f := fun x y : Cell l => bohrMehlerKernel l x.val y.val * u (x,y))
    ((K_continuous h).mul u.continuous) isCompact_univ
  simpa only [Measure.restrict_univ] using ht

theorem K_change (u v : SquareTest l) (x : Cell l) {r : ℝ} (_hr : 0 ≤ r)
    (huv : ∀ y, |u (x,y)-v (x,y)| ≤ r) :
    |averageK h u x - averageK h v x| ≤ ‖nativeK h‖ * r := by
  let μ := bohrRawQProbabilityMeasure l
  letI : IsProbabilityMeasure μ := bohr_raw_q_probability_measure_isProb h
  have hi (p : SquareTest l) : Integrable (fun y => nativeK h (x,y) * p (x,y)) μ :=
    ((nativeK h * p).curry x).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change |(∫ y, nativeK h (x,y) * u (x,y) ∂μ) - ∫ y, nativeK h (x,y) * v (x,y) ∂μ| ≤ _
  rw [← integral_sub (hi u) (hi v),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ‖nativeK h‖ * r)
    (.of_forall fun y => ?_)).trans (by simp)
  rw [← mul_sub,norm_mul]
  exact mul_le_mul ((nativeK h).norm_coe_le_norm _) (huv y) (norm_nonneg _) (norm_nonneg _)

#print axioms K_continuous
#print axioms K_change
end SixBirdsBH.Replica.Gravitational.SourceLimit
