import SixBirdsBH.Replica.Gravitational.FrozenPath

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

variable (h : 0 < l)

def roots (h : 0 < l) : Measure (ℝ × ℝ) :=
  (qLaw h : Measure ℝ).prod (qLaw h : Measure ℝ)

theorem supported : ∀ᵐ x ∂(qLaw h : Measure ℝ), |x| ≤ bohrRawRadius l := by
  have hc : Continuous (bohrRawQDensity l) := by
    unfold bohrRawQDensity
    exact ((bohr_raw_q_profile_smooth h).continuous.mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).div_const _
  change ∀ᵐ x ∂(volume.withDensity (fun x => ENNReal.ofReal (bohrRawQDensity l x))), _
  rw [ae_withDensity_iff hc.measurable.ennreal_ofReal]
  exact .of_forall fun x hn => le_of_not_gt fun hx =>
    hn (by rw [(bohr_raw_q_density_support h).2 hx.le,ENNReal.ofReal_zero])

theorem diffuse :
    ∀ᵐ p ∂roots h, |p.1| ≤ bohrRawRadius l ∧ |p.2| ≤ bohrRawRadius l ∧ p.1 ≠ p.2 := by
  let μ : Measure ℝ := qLaw h
  haveI : NoAtoms μ := by
    change NoAtoms (volume.withDensity (fun x => ENNReal.ofReal (bohrRawQDensity l x)))
    infer_instance
  haveI : IsProbabilityMeasure μ := (qLaw h).2
  have hx : ∀ᵐ x ∂μ, |x| ≤ bohrRawRadius l := supported h
  have he : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
      (.of_forall fun x => (μ.ae_ne x).mono fun _ hb => hb.symm)
  exact ((measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hx).and
    (((measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hx).and he)

/-- A polynomial of the two outer actions. The constant 1 in the
denominator also makes the filter well defined at zero width. -/
def damp (l : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 - (p.1-p.2)^2 / (1 + 4*(bohrRawRadius l)^2)

theorem decay {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν] (ha : ν ≪ roots h) :
    Tendsto (fun m : ℕ => ∫ p, (damp l p ^ m)^2 ∂ν) atTop (𝓝 0) := by
  have hh : ∀ᵐ p ∂ν, 0 ≤ damp l p ∧ damp l p < 1 := by
    filter_upwards [ha.ae_le (diffuse h)] with p hp
    obtain ⟨hl,hu⟩ := abs_le.mp hp.1
    obtain ⟨hl',hu'⟩ := abs_le.mp hp.2.1
    have hr : 0 < 1 + 4 * (bohrRawRadius l)^2 := by positivity
    have hg : 0 < (p.1-p.2)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hp.2.2)
    unfold damp
    refine ⟨sub_nonneg.mpr ((div_le_iff₀ hr).mpr ?_),sub_lt_self _ (div_pos hg hr)⟩
    nlinarith [mul_nonneg (show 0 ≤ 2*bohrRawRadius l-(p.1-p.2) by linarith)
      (show 0 ≤ 2*bohrRawRadius l+(p.1-p.2) by linarith)]
  rw [← integral_zero (μ := ν) (G := ℝ)]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun m => by unfold damp; fun_prop) (integrable_const _)
  · intro m
    filter_upwards [hh] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (pow_nonneg hp.1 _) (pow_le_one₀ hp.1 hp.2.le)
  · filter_upwards [hh] with p hp
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp.1 hp.2).pow 2

#print axioms supported
#print axioms diffuse
#print axioms decay
end SixBirdsBH.Replica.Gravitational.SourceLimit
