import SixBirdsBH.Replica.PhysicalReplicaSpectralLimit
import SixBirdsBH.Replica.SpectralReplicaCutoff

/-! The entropy lower bound takes the binomial combination on the
same density spectrum before removing the growing replica cutoff. -/
noncomputable section
open Matrix Finset MeasureTheory Filter SixBirdsQGGR
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal Topology

namespace SixBirdsBH.Replica

def physicalSYKCompactReplicaPrice {n m : ℕ} (J Jhat β T : ℝ) (K : ℕ)
    (g : physicalSYKLabels n m → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, (K.choose (k+1) : ℝ) *
    physicalSYKCompactMomentError J Jhat β T (k+2) g

theorem physical_syk_entropy_replica_pathwise_lower {n m : ℕ} (J Jhat β T : ℝ)
    (g : physicalSYKLabels n m → ℝ) (t : Set.Icc (-T) T) (η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1) (K : ℕ) :
    let r := physicalSYKReplicaLimitMoment Jhat β t 1
    Real.log (1/η) * (1-r-(1-η)^K-physicalSYKCompactReplicaPrice J Jhat β T K g) ≤
      vonNeumannEntropy (physicalSYKThermalDensity J Jhat g β t).matrix := by
  let r := physicalSYKReplicaLimitMoment Jhat β t 1
  let ρ := physicalSYKThermalDensity J Jhat g β t
  let p := spectralDensityEigenvalues ρ
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
    unfold r physicalSYKReplicaLimitMoment
    rw [pow_one]
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))⟩
  have hp (i) : p i ∈ Set.Icc (0 : ℝ) 1 := density_eigenvalues_mem_unit ρ i
  have hp₁ : ∑ i,p i = 1 := density_eigenvalues_sum_one ρ
  have herr : spectralPositiveReplicaError p r K ≤ physicalSYKCompactReplicaPrice J Jhat β T K g := by
    unfold spectralPositiveReplicaError physicalSYKCompactReplicaPrice
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, if_false, if_pos rfl, if_true, add_zero]
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hx : |spectralPowerSum p (k+2)-r^(k+2)| ≤
        ‖(ρ.matrix^(k+2)).trace - (physicalSYKReplicaLimitMoment Jhat β t (k+2) : ℂ)‖ := by
      rw [spectral_density_power_trace, show r^(k+2)=physicalSYKReplicaLimitMoment Jhat β t (k+2) by
        simp [r,physicalSYKReplicaLimitMoment]]
      simpa only [Complex.sub_re,Complex.ofReal_re] using Complex.abs_re_le_norm
        ((ρ.matrix^(k+2)).trace - (physicalSYKReplicaLimitMoment Jhat β t (k+2) : ℂ))
    exact hx.trans (physical_syk_moment_error_at_time J Jhat β T (k+2) g t)
  have hlog : 0 ≤ Real.log (1/η) := Real.log_nonneg ((one_le_div hη).2 hη₁)
  change _ ≤ vonNeumannEntropy ρ.matrix
  rw [← spectral_density_entropy ρ]
  refine (mul_le_mul_of_nonneg_left ?_ hlog).trans
    (spectral_entropy_replica_lower_positive_orders p hp hp₁ r η hr hη hη₁ K)
  linarith

theorem physical_syk_replica_price_integral (J Jhat β T : ℝ) (hβ : 0 ≤ β) (hT : 0 ≤ T) :
    let C₁ := 1+8*(J^2/32+Jhat^2/64)*max 1 (β+2*T)^2
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n m K : ℕ), 6 ≤ 2*min n m →
      let μ := physicalSYKDraw n m
      let W := physicalSYKCompactReplicaPrice (n := n) (m := m) J Jhat β T K
      Integrable W μ ∧ (∫ g, W g ∂μ) ≤
        A*2^(K : ℕ)*((K : ℝ)+2)^7*Real.exp (C₁*((K : ℝ)+1)^2) / ((2*min n m : ℕ) : ℝ) := by
  let C₁ := 1+8*(J^2/32+Jhat^2/64)*max 1 (β+2*T)^2
  obtain ⟨A,hA,hEnvelope⟩ := physical_syk_manuscript_moment_envelope J Jhat β T hβ hT
  refine ⟨A,hA,?_⟩
  intro n m K hN
  let μ := physicalSYKDraw n m
  let M (k : ℕ) := physicalSYKCompactMomentError (n := n) (m := m) J Jhat β T (k+2)
  let N := ((2*min n m : ℕ) : ℝ)
  let B := A*((K : ℝ)+2)^7*Real.exp (C₁*((K : ℝ)+1)^2)/N
  have hC : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hB : 0 ≤ B := by dsimp [B,N]; positivity
  have hMem (k : ℕ) : Integrable (M k) μ := (hEnvelope n m k hN).1
  have hBnd (k : ℕ) (hk : k ∈ Finset.range K) : (∫ g, M k g ∂μ) ≤ B := by
    have hk' : ((k+2 : ℕ) : ℝ) ≤ (K : ℝ)+1 := by
      exact_mod_cast (show k+2 ≤ K+1 by have := Finset.mem_range.mp hk; omega)
    refine (hEnvelope n m k hN).2.trans ?_
    change A*(((k+2 : ℕ) : ℝ)+1)^7*Real.exp (C₁*((k+2 : ℕ) : ℝ)^2)/N ≤ B
    unfold B
    have hpow : (((k+2 : ℕ) : ℝ)+1)^7 ≤ ((K : ℝ)+2)^7 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hexp : Real.exp (C₁*((k+2 : ℕ) : ℝ)^2) ≤ Real.exp (C₁*((K : ℝ)+1)^2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk' _) hC)
    exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hpow hA) hexp
      (Real.exp_pos _).le (by positivity)) (by dsimp [N]; positivity)
  change Integrable (fun g => ∑ k ∈ Finset.range K, (K.choose (k+1) : ℝ) * M k g) μ ∧ _
  refine ⟨integrable_finset_sum _ (fun k _ => (hMem k).const_mul _),?_⟩
  change (∫ g, ∑ k ∈ Finset.range K, (K.choose (k+1) : ℝ) * M k g ∂μ) ≤ _
  rw [integral_finset_sum _ (fun k _ => (hMem k).const_mul _)]
  simp_rw [integral_const_mul]
  have hChoose : ∑ k ∈ Finset.range K, (K.choose (k+1) : ℝ) ≤ (2 : ℝ)^K := by
    have h := Nat.sum_range_choose K
    rw [Finset.sum_range_succ'] at h
    exact_mod_cast (Nat.le.intro h)
  calc
    _ ≤ ∑ k ∈ Finset.range K, (K.choose (k+1) : ℝ) * B := Finset.sum_le_sum (fun k hk =>
      mul_le_mul_of_nonneg_left (hBnd k hk) (Nat.cast_nonneg _))
    _ = _ * B := Finset.sum_mul .. |>.symm
    _ ≤ (2 : ℝ)^K * B := mul_le_mul_of_nonneg_right hChoose hB
    _ = _ := by dsimp only [B,N,C₁]; ring

#print axioms physical_syk_entropy_replica_pathwise_lower
#print axioms physical_syk_replica_price_integral

set_option maxHeartbeats 1800000 in
/-- The literal entropy lower coefficient in mean and probability,
using the same growing cutoff and microscopic source as the paper. -/
theorem physical_syk_entropy_loglog_lower (J Jhat β T : ℝ) (hβ : 0 ≤ β) (hT : 0 ≤ T)
    (t : Set.Icc (-T) T) (n m : ℕ → ℕ)
    (hN : Tendsto (fun j => 2 * min (n j) (m j)) atTop atTop) :
    let c := (1-physicalSYKReplicaLimitMoment Jhat β t 1)/2
    let Y (j : ℕ) (g : physicalSYKLabels (n j) (m j) → ℝ) :=
      vonNeumannEntropy (physicalSYKThermalDensity J Jhat g β t).matrix /
        Real.log (Real.log ((2 * min (n j) (m j) : ℕ) : ℝ))
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      c-ε ≤ ∫ g, Y j g ∂physicalSYKDraw (n j) (m j)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun j =>
        physicalSYKDraw (n j) (m j) {g | Y j g ≤ c-ε}) atTop (𝓝 0) := by
  let r := physicalSYKReplicaLimitMoment Jhat β t 1
  let c := (1-r)/2
  let C₁ := 1+8*(J^2/32+Jhat^2/64)*max 1 (β+2*T)^2
  let N (j : ℕ) := 2*min (n j) (m j)
  let K (j : ℕ) := spectralReplicaHead (N j) C₁
  let η (j : ℕ) := spectralReplicaHeadThreshold (N j) C₁
  let L₂ (j : ℕ) := Real.log (Real.log (N j : ℝ))
  let a (j : ℕ) := Real.log (1/η j)/L₂ j
  let b (j : ℕ) := a j*(1-r-1/(K j : ℝ))
  let μ (j : ℕ) := physicalSYKDraw (n j) (m j)
  let W (j : ℕ) := physicalSYKCompactReplicaPrice (n := n j) (m := m j) J Jhat β T (K j)
  let S (j : ℕ) (g : physicalSYKLabels (n j) (m j) → ℝ) :=
    vonNeumannEntropy (physicalSYKThermalDensity J Jhat g β t).matrix
  let Y (j : ℕ) (g : physicalSYKLabels (n j) (m j) → ℝ) := S j g/L₂ j
  have hC : 0 < C₁ := by dsimp [C₁]; positivity
  have hK : Tendsto K atTop atTop := (spectral_replica_head_atTop C₁ hC).comp hN
  have hKlarge := hK.eventually (eventually_ge_atTop (3 : ℕ))
  have hNlarge := hN.eventually (eventually_ge_atTop (6 : ℕ))
  have hL₂ : Tendsto L₂ atTop atTop :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).comp hN
  have hL₂pos := hL₂.eventually (eventually_gt_atTop (0 : ℝ))
  have ha : Tendsto a atTop (𝓝 (1/2)) := (spectral_replica_head_log_scale C₁ hC).comp hN
  have hkInv : Tendsto (fun j => 1/(K j : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hK
  have hb : Tendsto b atTop (𝓝 c) := by
    have h := ha.mul (hkInv.const_sub (1-r))
    simpa only [b,c,sub_zero,div_eq_mul_inv,one_mul,mul_comm] using h
  have hW0 (j : ℕ) (g : physicalSYKLabels (n j) (m j) → ℝ) : 0 ≤ W j g := by
    unfold W physicalSYKCompactReplicaPrice
    exact Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _)
      (Real.iSup_nonneg fun _ => norm_nonneg _)
  obtain ⟨A,hA,hBudget⟩ := physical_syk_replica_price_integral J Jhat β T hβ hT
  have hWInt : ∀ᶠ j in atTop, Integrable (W j) (μ j) ∧ (∫ g, W j g ∂μ j) ≤
      A*spectralReplicaHeadPrice (N j) C₁ := by
    filter_upwards [hNlarge] with j hj
    have h := hBudget (n j) (m j) (K j) hj
    refine ⟨h.1,h.2.trans_eq ?_⟩
    dsimp only [spectralReplicaHeadPrice,K,N,C₁]
    ring
  have hWmean : Tendsto (fun j => ∫ g, W j g ∂μ j) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall fun j => integral_nonneg (hW0 j)) (hWInt.mono fun _ h => h.2)
    simpa only [mul_zero] using ((spectral_replica_head_price_tendsto_zero C₁ hC).comp hN).const_mul A
  have hpath : ∀ᶠ j in atTop, ∀ g, b j-a j*W j g ≤ Y j g := by
    filter_upwards [hNlarge,hKlarge,hL₂pos] with j hNj hKj hLj
    change 6 ≤ N j at hNj
    have hcut := spectral_replica_head_cost (N j) C₁ (by omega : 1 ≤ N j) hC hKj
    change 0 < η j ∧ η j < 1 ∧ _ ∧ (1-η j)^(K j) ≤ 1/(K j : ℝ) at hcut
    have hlog : 0 ≤ Real.log (1/η j) := Real.log_nonneg ((one_le_div hcut.1).2 hcut.2.1.le)
    intro g
    have hraw := physical_syk_entropy_replica_pathwise_lower J Jhat β T g t (η j)
      hcut.1 hcut.2.1.le (K j)
    change Real.log (1/η j)*(1-r-(1-η j)^(K j)-W j g) ≤ S j g at hraw
    have hsmall : 1-r-1/(K j : ℝ)-W j g ≤ 1-r-(1-η j)^(K j)-W j g := by
      linarith [hcut.2.2.2]
    apply (le_div_iff₀ hLj).2
    calc
      _ = Real.log (1/η j)*(1-r-1/(K j : ℝ)-W j g) := by
        unfold b a
        field_simp [hLj.ne']
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsmall hlog).trans hraw
  have hYInt (j : ℕ) : Integrable (Y j) (μ j) := by
    letI : IsProbabilityMeasure (μ j) := by dsimp [μ,physicalSYKDraw]; infer_instance
    let I := SixBirdsBH.Evaporation.Basis (Fin (n j)) × SixBirdsBH.Evaporation.Basis (Fin (n j))
    have hcont := physical_syk_entropy_continuous (n := n j) (m := m j) J Jhat β
    have hm : Continuous (S j) := by
      simpa only [S,Function.comp_apply] using hcont.comp (continuous_id.prodMk continuous_const)
    have hSi : Integrable (S j) (μ j) := by
      refine (integrable_const (μ := μ j) (Real.log (Fintype.card I : ℝ))).mono'
        hm.aestronglyMeasurable (Eventually.of_forall fun g => ?_)
      let ρ := physicalSYKThermalDensity J Jhat g β t
      let p := spectralDensityEigenvalues ρ
      change ‖vonNeumannEntropy ρ.matrix‖ ≤ _
      rw [Real.norm_of_nonneg (density_entropy_nonneg ρ), ← spectral_density_entropy ρ]
      have htrace : ∑ i,p i = 1 := density_eigenvalues_sum_one ρ
      have h := spectral_entropy_block p Finset.univ (fun i _ => (density_eigenvalues_mem_unit ρ i).1)
      simpa [spectralOrdinaryEntropy,Real.negMulLog,htrace,I,p] using h
    exact hSi.div_const _
  constructor
  · intro ε hε
    have hlim : Tendsto (fun j => b j - a j*(∫ g, W j g ∂μ j)) atTop (𝓝 c) := by
      simpa only [mul_zero,sub_zero] using hb.sub (ha.mul hWmean)
    filter_upwards [hpath,hWInt,hlim.eventually (eventually_gt_nhds (by linarith : c-ε < c))]
      with j hj hWj hlimj
    letI : IsProbabilityMeasure (μ j) := by dsimp [μ,physicalSYKDraw]; infer_instance
    have hCst : Integrable (fun _ : physicalSYKLabels (n j) (m j) → ℝ => b j) (μ j) := integrable_const _
    have hMult : Integrable (fun g => a j*W j g) (μ j) := hWj.1.const_mul _
    have h := integral_mono (hCst.sub hMult) (hYInt j) hj
    change (∫ g, b j - a j*W j g ∂μ j) ≤ _ at h
    rw [integral_sub hCst hMult,integral_const,probReal_univ,one_smul,integral_const_mul] at h
    exact hlimj.le.trans h
  · intro ε hε
    have hlim : Tendsto (fun j => ENNReal.ofReal ((∫ g, W j g ∂μ j)/(ε/2))) atTop (𝓝 0) := by
      simpa only [zero_div,ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hWmean.div_const (ε/2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hpath,hWInt,hb.eventually (eventually_gt_nhds (by linarith : c-ε/2 < c)),
      ha.eventually_lt_const (by norm_num : (1/2 : ℝ) < 1)] with j hj hWj hbj haj
    have hset : {g | Y j g ≤ c-ε} ⊆ {g | ENNReal.ofReal (ε/2) ≤ ENNReal.ofReal (W j g)} := by
      intro g hg
      apply ENNReal.ofReal_le_ofReal
      have h := hj g
      have hd := mul_le_of_le_one_left (hW0 j g) haj.le
      change Y j g ≤ c-ε at hg
      linarith
    refine (measure_mono hset).trans ?_
    have hε' : 0 < ε/2 := by linarith
    have hm := meas_ge_le_lintegral_div (μ := μ j) hWj.1.aemeasurable.ennreal_ofReal
      (ε := ENNReal.ofReal (ε/2)) (by simpa using hε') ENNReal.ofReal_ne_top
    rw [← ofReal_integral_eq_lintegral_ofReal hWj.1 (Eventually.of_forall (hW0 j)),
      ← ENNReal.ofReal_div_of_pos hε'] at hm
    exact hm

#print axioms physical_syk_entropy_loglog_lower

end SixBirdsBH.Replica
