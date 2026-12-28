import SixBirdsBH.Replica.PhysicalReplicaMomentComparison
import SixBirdsBH.Replica.PhysicalEntropyUpper
import SixBirdsQGGR.Entropy.Klein
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Weak spectral convergence of the actual reduced thermofield state,
with trace weights and both parameter banks taken to infinity. -/
noncomputable section
open Matrix Finset MeasureTheory Filter SixBirdsBH.Evaporation SixBirdsQGGR
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal Topology

namespace SixBirdsBH.Replica

private theorem spectral_polynomial_difference {I : Type*} [Fintype I] (p : I → ℝ)
    (hp : ∑ i, p i = 1) (r : ℝ) (P : Polynomial ℝ) :
    spectralTraceTest p P.eval - spectralTargetTest r P.eval =
      ∑ k ∈ Finset.range P.natDegree, P.coeff (k+1) * (spectralPowerSum p (k+2)-r^(k+2)) := by
  have hP (x : ℝ) : P.eval x = P.coeff 0 +
      ∑ k ∈ Finset.range P.natDegree, P.coeff (k+1)*x^(k+1) := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, add_comm]
  have hdata : spectralTraceTest p P.eval =
      P.coeff 0 + ∑ k ∈ Finset.range P.natDegree, P.coeff (k+1) * spectralPowerSum p (k+2) := by
    unfold spectralTraceTest
    simp_rw [hP, mul_add, Finset.mul_sum]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [spectralPowerSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show k+2 = (k+1)+1 by omega, pow_succ]
    ring
  have htarget : spectralTargetTest r P.eval =
      P.coeff 0 + ∑ k ∈ Finset.range P.natDegree, P.coeff (k+1)*r^(k+2) := by
    change r*P.eval r+(1-r)*P.eval 0 = _
    rw [hP r, ← Polynomial.coeff_zero_eq_eval_zero, mul_add, Finset.mul_sum]
    have hterm (k : ℕ) : r * (P.coeff (k+1)*r^(k+1)) = P.coeff (k+1)*r^(k+2) := by
      rw [show k+2 = (k+1)+1 by omega, pow_succ]
      ring
    simp_rw [hterm]
    ring
  rw [hdata,htarget,add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

def physicalSYKCompactSpectralTestError {n m : ℕ} (J Jhat β T : ℝ) (f : ℝ → ℝ)
    (g : physicalSYKLabels n m → ℝ) : ℝ :=
  ⨆ t : Set.Icc (-T) T,
    |spectralTraceTest (spectralDensityEigenvalues (physicalSYKThermalDensity J Jhat g β t)) f -
      spectralTargetTest (physicalSYKReplicaLimitMoment Jhat β t 1) f|

private theorem physical_syk_spectral_test_continuous {n m : ℕ} (J Jhat β : ℝ)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    Continuous (fun p : (physicalSYKLabels n m → ℝ) × ℝ =>
      spectralTraceTest (spectralDensityEigenvalues (physicalSYKThermalDensity J Jhat p.1 β p.2)) f) := by
  let I := Basis (Fin n) × Basis (Fin n)
  let D (p : (physicalSYKLabels n m → ℝ) × ℝ) := physicalSYKThermalDensity J Jhat p.1 β p.2
  letI : CStarAlgebra (Matrix I I ℂ) :=
    { toNormedRing := inferInstance
      toStarRing := inferInstance
      toCompleteSpace := inferInstance
      toCStarRing := inferInstance
      toNormedAlgebra := inferInstance
      toStarModule := inferInstance }
  letI : NormedAlgebra ℝ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
  have hD : Continuous (fun p => (D p).matrix) := physical_syk_density_continuous J Jhat β
  have hC := continuousOn_cfc (Matrix I I ℂ) (p := IsSelfAdjoint)
    (s := Set.Icc (0 : ℝ) 1) isCompact_Icc (fun x => x*f x) (continuousOn_id.mul hf)
  have hh (p : (physicalSYKLabels n m → ℝ) × ℝ) :
      (D p).matrix ∈ {M : Matrix I I ℂ | IsSelfAdjoint M ∧ spectrum ℝ M ⊆ Set.Icc (0 : ℝ) 1} := by
    have h := (D p).positive.isHermitian
    refine ⟨h,?_⟩
    rw [h.spectrum_real_eq_range_eigenvalues]
    rintro z ⟨i,rfl⟩
    exact density_eigenvalues_mem_unit (D p) i
  have hCF : Continuous (fun p => cfc (fun x : ℝ => x*f x) (D p).matrix) :=
    continuousOn_univ.mp (hC.comp hD.continuousOn (fun p _ => hh p))
  change Continuous (fun p => spectralTraceTest (spectralDensityEigenvalues (D p)) f)
  have htest (p : (physicalSYKLabels n m → ℝ) × ℝ) :
      spectralTraceTest (spectralDensityEigenvalues (D p)) f =
        (Matrix.trace (cfc (fun x : ℝ => x*f x) (D p).matrix)).re :=
    (EntropyVariation.trace_cfc_spectral (D p).matrix (D p).positive.isHermitian (fun x => x*f x)).symm
  simp_rw [htest]
  unfold Matrix.trace Matrix.diag
  fun_prop

private theorem physical_replica_target_in_unit (Jhat β t : ℝ) :
    physicalSYKReplicaLimitMoment Jhat β t 1 ∈ Set.Icc (0 : ℝ) 1 := by
  unfold physicalSYKReplicaLimitMoment
  rw [pow_one]
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))⟩

private theorem spectral_test_approximation {I : Type*} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hs : ∑ i,p i = 1)
    (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (f g : ℝ → ℝ)
    (ε : ℝ) (hε : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x-g x| ≤ ε) :
    |spectralTraceTest p f - spectralTargetTest r f| ≤
      2*ε + |spectralTraceTest p g - spectralTargetTest r g| := by
  have hdata : |spectralTraceTest p f - spectralTraceTest p g| ≤ ε := by
    unfold spectralTraceTest
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, p i * ε := by
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_sub, abs_mul, abs_of_nonneg (hp i).1]
        exact mul_le_mul_of_nonneg_left (hε _ (hp i)) (hp i).1
      _ = ε := by rw [← Finset.sum_mul, hs,one_mul]
  have htarget : |spectralTargetTest r f - spectralTargetTest r g| ≤ ε := by
    unfold spectralTargetTest
    rw [show r*f r+(1-r)*f 0-(r*g r+(1-r)*g 0) = r*(f r-g r)+(1-r)*(f 0-g 0) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hr.1,abs_of_nonneg (sub_nonneg.mpr hr.2)]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hε _ hr) hr.1)
      (mul_le_mul_of_nonneg_left (hε 0 ⟨le_rfl,zero_le_one⟩) (sub_nonneg.mpr hr.2))).trans_eq ?_
    ring
  let a := spectralTraceTest p f
  let b := spectralTargetTest r f
  let c := spectralTraceTest p g
  let d := spectralTargetTest r g
  change |a-b| ≤ 2*ε + |c-d|
  rw [show a-b=(a-c)+(c-d)+(d-b) by ring]
  calc
    _ ≤ |a-c|+|c-d|+|d-b| := (abs_add_le ..).trans (add_le_add (abs_add_le ..) (le_refl _))
    _ ≤ _ := by
      rw [abs_sub_comm d b]
      linarith

private theorem physical_syk_spectral_error_measurable {n m : ℕ} (J Jhat β T : ℝ)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    Measurable (physicalSYKCompactSpectralTestError (n := n) (m := m) J Jhat β T f) := by
  let K := Set.Icc (-T) T
  let r (t : ℝ) := physicalSYKReplicaLimitMoment Jhat β t 1
  have hr : Continuous r := by unfold r physicalSYKReplicaLimitMoment; fun_prop
  have htargetf : Continuous (fun t : K => f (r t)) := by
    exact continuousOn_univ.mp (hf.comp ((hr.comp continuous_subtype_val).continuousOn)
      (fun t _ => physical_replica_target_in_unit Jhat β t))
  have htarget : Continuous (fun t : K => spectralTargetTest (r t) f) := by
    unfold spectralTargetTest
    exact ((hr.comp continuous_subtype_val).mul htargetf).add
      ((continuous_const.sub (hr.comp continuous_subtype_val)).mul continuous_const)
  let F (p : (physicalSYKLabels n m → ℝ) × K) :=
    |spectralTraceTest (spectralDensityEigenvalues (physicalSYKThermalDensity J Jhat p.1 β p.2)) f -
      spectralTargetTest (r p.2) f|
  have hX := physical_syk_spectral_test_continuous (n := n) (m := m) J Jhat β f hf
  have ht : Continuous (fun p : (physicalSYKLabels n m → ℝ) × K => (p.1,(p.2 : ℝ))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hF : Continuous F := by
    have h := ((hX.comp ht).sub (htarget.comp continuous_snd)).abs
    simpa only [F,Function.comp_apply] using h
  change Measurable (fun g => ⨆ t : K, F (g,t))
  apply LowerSemicontinuous.measurable
  refine lowerSemicontinuous_ciSup (fun g => ?_) (fun t => ?_)
  · exact (isCompact_range (hF.comp (continuous_const.prodMk continuous_id))).bddAbove
  · exact (hF.comp (continuous_id.prodMk continuous_const)).lowerSemicontinuous

theorem physical_syk_moment_error_at_time {n m : ℕ} (J Jhat β T : ℝ) (r : ℕ)
    (g : physicalSYKLabels n m → ℝ) (t : Set.Icc (-T) T) :
    ‖(((physicalSYKThermalDensity J Jhat g β t).matrix)^r).trace -
      (physicalSYKReplicaLimitMoment Jhat β t r : ℂ)‖ ≤
      physicalSYKCompactMomentError J Jhat β T r g := by
  let K := Set.Icc (-T) T
  let F (u : K) :=
    ‖(((physicalSYKThermalDensity J Jhat g β u).matrix)^r).trace -
      (physicalSYKReplicaLimitMoment Jhat β u r : ℂ)‖
  change F t ≤ iSup F
  refine le_ciSup (f := F) ?_ t
  have hd := physical_syk_density_continuous (n := n) (m := m) J Jhat β
  have hparam : Continuous (fun u : K => (g,(u : ℝ))) := continuous_const.prodMk continuous_subtype_val
  have hm : Continuous (fun u : K => (physicalSYKThermalDensity J Jhat g β u).matrix) := by
    simpa only [Function.comp_apply] using hd.comp hparam
  exact (isCompact_range (show Continuous F by
      unfold F Matrix.trace Matrix.diag physicalSYKReplicaLimitMoment
      fun_prop)).bddAbove

set_option maxHeartbeats 1500000 in
private theorem physical_syk_spectral_polynomial_price {n m : ℕ} (J Jhat β T : ℝ)
    (hT : 0 ≤ T) (f : ℝ → ℝ) (P : Polynomial ℝ) (ε : ℝ)
    (hε : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - P.eval x| ≤ ε)
    (g : physicalSYKLabels n m → ℝ) :
    physicalSYKCompactSpectralTestError J Jhat β T f g ≤
      2*ε + ∑ k ∈ Finset.range P.natDegree,
        |P.coeff (k+1)| * physicalSYKCompactMomentError J Jhat β T (k+2) g := by
  let K := Set.Icc (-T) T
  letI : Nonempty K := ⟨⟨0,neg_nonpos.mpr hT,hT⟩⟩
  change (⨆ t : K, _) ≤ _
  apply ciSup_le
  intro t
  let ρ := physicalSYKThermalDensity J Jhat g β t
  let p := spectralDensityEigenvalues ρ
  let r := physicalSYKReplicaLimitMoment Jhat β t 1
  have hsum : ∑ i,p i = 1 := density_eigenvalues_sum_one ρ
  have hh (i) : p i ∈ Set.Icc (0 : ℝ) 1 := density_eigenvalues_mem_unit ρ i
  have hr := physical_replica_target_in_unit Jhat β t
  refine (spectral_test_approximation p hh hsum r hr f P.eval ε hε).trans ?_
  apply add_le_add (le_refl _)
  rw [spectral_polynomial_difference p hsum r P]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hx : |spectralPowerSum p (k+2)-r^(k+2)| ≤
      ‖(ρ.matrix^(k+2)).trace - (physicalSYKReplicaLimitMoment Jhat β t (k+2) : ℂ)‖ := by
    rw [spectral_density_power_trace, show r^(k+2)=physicalSYKReplicaLimitMoment Jhat β t (k+2) by
      simp [r,physicalSYKReplicaLimitMoment]]
    simpa only [Complex.sub_re,Complex.ofReal_re] using Complex.abs_re_le_norm
      ((ρ.matrix^(k+2)).trace - (physicalSYKReplicaLimitMoment Jhat β t (k+2) : ℂ))
  exact hx.trans (physical_syk_moment_error_at_time J Jhat β T (k+2) g t)

#print axioms physical_syk_spectral_test_continuous
#print axioms physical_syk_spectral_polynomial_price

set_option maxHeartbeats 1500000 in
/-- Weak convergence against every continuous test on the unit
interval, in mean and probability, uniformly over compact times. -/
theorem physical_syk_trace_weighted_spectral_convergence (J Jhat β T : ℝ)
    (hβ : 0 ≤ β) (hT : 0 ≤ T) (n m : ℕ → ℕ)
    (hN : Tendsto (fun j => 2 * min (n j) (m j)) atTop atTop)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    let F (j : ℕ) := physicalSYKCompactSpectralTestError (n := n j) (m := m j) J Jhat β T f
    Tendsto (fun j => ∫ g, F j g ∂physicalSYKDraw (n j) (m j)) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun j =>
        physicalSYKDraw (n j) (m j) {g | ε ≤ F j g}) atTop (𝓝 0) := by
  let F (j : ℕ) := physicalSYKCompactSpectralTestError (n := n j) (m := m j) J Jhat β T f
  let M (k j : ℕ) := physicalSYKCompactMomentError (n := n j) (m := m j) J Jhat β T (k+2)
  let μ (j : ℕ) := physicalSYKDraw (n j) (m j)
  obtain ⟨A,hA,hEnvelope⟩ := physical_syk_manuscript_moment_envelope J Jhat β T hβ hT
  have hnonneg (j : ℕ) (g : physicalSYKLabels (n j) (m j) → ℝ) : 0 ≤ F j g :=
    Real.iSup_nonneg fun _ => abs_nonneg _
  have happrox (ε : ℝ) (hε : 0 < ε) : ∃ P : Polynomial ℝ,
      ∀ᶠ j in atTop, Integrable (F j) (μ j) ∧ (∫ g, F j g ∂μ j) ≤
        2*ε + ∑ k ∈ Finset.range P.natDegree, |P.coeff (k+1)| * (∫ g, M k j g ∂μ j) := by
    obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf ε hε
    refine ⟨P,?_⟩
    filter_upwards [hN.eventually (eventually_ge_atTop (6 : ℕ))] with j hj
    letI : IsProbabilityMeasure (μ j) := by dsimp [μ,physicalSYKDraw]; infer_instance
    let W (g : physicalSYKLabels (n j) (m j) → ℝ) :=
      ∑ k ∈ Finset.range P.natDegree, |P.coeff (k+1)| * M k j g
    have hI (k : ℕ) : Integrable (M k j) (μ j) := (hEnvelope (n j) (m j) k hj).1
    have hW : Integrable W (μ j) :=
      integrable_finset_sum _ (fun k _ => (hI k).const_mul _)
    have hD (g) : F j g ≤ 2*ε+W g :=
      physical_syk_spectral_polynomial_price J Jhat β T hT f P ε
        (fun x hx => by rw [abs_sub_comm]; exact (hP x hx).le) g
    have hD' := (integrable_const (μ := μ j) (2*ε)).add hW
    have hFi : Integrable (F j) (μ j) := hD'.mono'
      (physical_syk_spectral_error_measurable J Jhat β T f hf).aestronglyMeasurable
      (Eventually.of_forall fun g => by rw [Real.norm_of_nonneg (hnonneg j g)]; exact hD g)
    refine ⟨hFi, (integral_mono hFi hD' hD).trans_eq ?_⟩
    change (∫ g, 2*ε + W g ∂μ j) = _
    rw [integral_add (integrable_const (μ := μ j) (2*ε)) hW, integral_const]
    simp only [probReal_univ, one_smul]
    have hW' : (∫ g, W g ∂μ j) =
        ∑ k ∈ Finset.range P.natDegree, |P.coeff (k+1)| * (∫ g, M k j g ∂μ j) := by
      unfold W
      rw [integral_finset_sum _ (fun k _ => (hI k).const_mul _)]
      simp_rw [integral_const_mul]
    rw [hW']
  have hmean : Tendsto (fun j => ∫ g, F j g ∂μ j) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let ε := δ/4
    obtain ⟨P,hP⟩ := happrox ε (by dsimp [ε]; positivity)
    have hlim : Tendsto (fun j => ∑ k ∈ Finset.range P.natDegree,
          |P.coeff (k+1)| * (∫ g, M k j g ∂μ j)) atTop (𝓝 0) := by
      have hterm (k : ℕ) :
          Tendsto (fun j => |P.coeff (k+1)| * (∫ g, M k j g ∂μ j)) atTop (𝓝 0) := by
        simpa only [mul_zero,M,μ] using
          ((physical_syk_compact_moment_convergence J Jhat β T hβ hT n m hN k).1.const_mul |P.coeff (k+1)|)
      have ht := tendsto_finset_sum (Finset.range P.natDegree) (fun k _ => hterm k)
      simpa using ht
    filter_upwards [hP,hlim.eventually_lt_const (by linarith : 0 < δ/2)] with j hj hlimj
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (hnonneg j))]
    dsimp [ε] at hj
    linarith [hj.2]
  refine ⟨hmean,?_⟩
  intro ε hε
  obtain ⟨P,hP⟩ := happrox 1 zero_lt_one
  have hlim : Tendsto (fun j => ENNReal.ofReal ((∫ g, F j g ∂μ j)/ε)) atTop (𝓝 0) := by
    simpa only [zero_div,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hmean.div_const ε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hP] with j hj
  have hset : {g | ε ≤ F j g} = {g | ENNReal.ofReal ε ≤ ENNReal.ofReal (F j g)} := by
    ext g
    exact (ENNReal.ofReal_le_ofReal_iff (hnonneg j g)).symm
  change μ j {g | ε ≤ F j g} ≤ _
  rw [hset]
  have hm := meas_ge_le_lintegral_div (μ := μ j) hj.1.aemeasurable.ennreal_ofReal
    (ε := ENNReal.ofReal ε) (by simpa using hε) ENNReal.ofReal_ne_top
  rw [← ofReal_integral_eq_lintegral_ofReal hj.1 (Eventually.of_forall (hnonneg j)),
    ← ENNReal.ofReal_div_of_pos hε] at hm
  exact hm

#print axioms physical_syk_trace_weighted_spectral_convergence

end SixBirdsBH.Replica
