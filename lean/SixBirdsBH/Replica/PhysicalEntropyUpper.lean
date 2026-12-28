import SixBirdsBH.Replica.PhysicalTaylorDegree
import SixBirdsBH.Replica.PhysicalTaylorTail
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Topology.Semicontinuity.Basic

/-! Entropy on the physical cut at fixed heat and compact real time.
Apply the exact degree and tail price on the original Gaussian source. -/
noncomputable section
open Matrix Finset MeasureTheory SixBirdsQGGR SixBirdsBH.Evaporation Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal NNReal Topology

namespace SixBirdsBH.Replica

def physicalSYKCompactEntropy {n m : ℕ} (J Jhat : ℝ) (g : physicalSYKLabels n m → ℝ)
    (β T : ℝ) : ℝ :=
  sSup ((fun t => vonNeumannEntropy (physicalSYKThermalDensity J Jhat g β t).matrix) '' {t : ℝ | |t| ≤ T})

theorem physical_syk_density_continuous {n m : ℕ} (J Jhat β : ℝ) :
    Continuous (fun p : (physicalSYKLabels n m → ℝ) × ℝ =>
      (physicalSYKThermalDensity J Jhat p.1 β p.2).matrix) := by
  let K (p : (physicalSYKLabels n m → ℝ) × ℝ) :=
    physicalThermalAmplitude (physicalSYKHamiltonian J Jhat p.1) β p.2
  have hH : Continuous (physicalSYKHamiltonian (n := n) (m := m) J Jhat) := by
    unfold physicalSYKHamiltonian
    fun_prop
  have hK : Continuous K := by
    letI : NormedAlgebra ℚ (Matrix (PhysicalSYKBasis n m) (PhysicalSYKBasis n m) ℂ) :=
      NormedAlgebra.restrictScalars ℚ ℂ _
    unfold K physicalThermalAmplitude
    exact NormedSpace.exp_continuous.comp (by fun_prop)
  have hZ : Continuous (fun p => physicalTFDNormSq (K p)) := by
    unfold physicalTFDNormSq
    fun_prop
  have hZ' (p : (physicalSYKLabels n m → ℝ) × ℝ) : physicalTFDNormSq (K p) ≠ 0 :=
    ((by positivity : 0 < (2 : ℝ)^(n+m)).trans_le
      (physical_syk_thermal_normalization J Jhat p.1 β p.2)).ne'
  change Continuous (fun p => (physicalTFDNormSq (K p))⁻¹ • physicalTFDGram (K p))
  apply (hZ.inv₀ hZ').smul
  unfold physicalTFDGram
  fun_prop

theorem physical_syk_entropy_continuous {n m : ℕ} (J Jhat β : ℝ) :
    Continuous (fun p : (physicalSYKLabels n m → ℝ) × ℝ =>
      vonNeumannEntropy (physicalSYKThermalDensity J Jhat p.1 β p.2).matrix) := by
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
  have hC := continuousOn_cfc (Matrix I I ℂ) (p := IsSelfAdjoint) (s := Set.Icc (0 : ℝ) 1) isCompact_Icc
    (fun x => x * Real.log x) Real.continuous_mul_log.continuousOn
  have hh (p : (physicalSYKLabels n m → ℝ) × ℝ) :
      (D p).matrix ∈ {M : Matrix I I ℂ | IsSelfAdjoint M ∧ spectrum ℝ M ⊆ Set.Icc (0 : ℝ) 1} := by
    have h := (D p).positive.isHermitian
    refine ⟨h, ?_⟩
    rw [h.spectrum_real_eq_range_eigenvalues]
    rintro z ⟨i,rfl⟩
    exact density_eigenvalues_mem_unit (D p) i
  have hf : Continuous (fun p => cfc (fun x : ℝ => x*Real.log x) (D p).matrix) :=
    continuousOn_univ.mp (hC.comp hD.continuousOn (fun p _ => hh p))
  unfold vonNeumannEntropy
  unfold Matrix.trace Matrix.diag
  change Continuous (fun p => -(∑ i, (cfc (fun x : ℝ => x*Real.log x) (D p).matrix) i i).re)
  fun_prop

private theorem measurable_compact_time_sup {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (F : X × ℝ → ℝ) (hF : Continuous F) (T : ℝ) :
    Measurable (fun x => sSup ((fun t => F (x,t)) '' {t : ℝ | |t| ≤ T})) := by
  let S := {t : ℝ | |t| ≤ T}
  have hs : IsCompact S := by
    have he : S = Set.Icc (-T) T := by ext t; change |t| ≤ T ↔ -T ≤ t ∧ t ≤ T; exact abs_le
    rw [he]
    exact isCompact_Icc
  have he (x : X) : (fun t => F (x,t)) '' S = Set.range (fun t : S => F (x,t)) := by
    ext t
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u,u.property,rfl⟩
  change Measurable (fun x => sSup ((fun t => F (x,t)) '' S))
  simp_rw [he]
  apply LowerSemicontinuous.measurable
  exact lowerSemicontinuous_ciSup (fun x => by
    rw [← he]
    exact (hs.image (hF.comp (continuous_const.prodMk continuous_id))).bddAbove)
    (fun t => (hF.comp (continuous_id.prodMk continuous_const)).lowerSemicontinuous)

theorem physical_syk_compact_entropy_measurable {n m : ℕ} (J Jhat β T : ℝ) :
    Measurable (fun g : physicalSYKLabels n m → ℝ => physicalSYKCompactEntropy J Jhat g β T) :=
  measurable_compact_time_sup _ (physical_syk_entropy_continuous J Jhat β) T

private theorem physical_syk_bank_square_card (n : ℕ) :
    Fintype.card (Basis (Fin n) × Basis (Fin n)) = 2^(2*n) := by
  simp [Basis, Qubit, Fintype.card_pi, pow_add, two_mul]

private theorem physical_syk_taylor_log_cap (n m L : ℕ) (hN : 4 ≤ min (2*n) (2*m)) :
    Real.log (((2 + min ((2*n).choose 2) ((2*m).choose 2) + 1)^L : ℕ) : ℝ) ≤
      2*(L : ℝ)*Real.log ((min (2*n) (2*m) : ℕ) : ℝ) := by
  let N := min (2*n) (2*m)
  have hc : min ((2*n).choose 2) ((2*m).choose 2) = N.choose 2 := by
    dsimp only [N]
    rcases le_total (2*n) (2*m) with h | h
    · rw [min_eq_left (Nat.choose_le_choose 2 h), min_eq_left h]
    · rw [min_eq_right (Nat.choose_le_choose 2 h), min_eq_right h]
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by linarith
  have hb : (↑(2 + N.choose 2 + 1 : ℕ) : ℝ) ≤ (N : ℝ)^2 := by
    have h := Nat.choose_le_pow_div (α := ℝ) 2 N
    norm_num [Nat.factorial] at h
    push_cast
    nlinarith
  rw [hc, Nat.cast_pow, Real.log_pow]
  calc
    _ ≤ (L : ℝ) * Real.log ((N : ℝ)^2) := mul_le_mul_of_nonneg_left
      ((Real.log_le_log_iff (by positivity) (pow_pos hpos _)).2 hb) (Nat.cast_nonneg _)
    _ = _ := by rw [Real.log_pow]; ring

private theorem physical_syk_cut_log (n m : ℕ) :
    Real.log (min (Fintype.card (Basis (Fin n) × Basis (Fin n)))
        (Fintype.card (Basis (Fin m) × Basis (Fin m))) : ℕ) =
      (min (2*n) (2*m) : ℕ) * Real.log 2 := by
  rw [physical_syk_bank_square_card, physical_syk_bank_square_card]
  rcases le_total (2*n) (2*m) with h | h
  · rw [min_eq_left (Nat.pow_le_pow_right (by decide : 0 < 2) h), min_eq_left h, Nat.cast_pow, Real.log_pow]
    norm_num
  · rw [min_eq_right (Nat.pow_le_pow_right (by decide : 0 < 2) h), min_eq_right h, Nat.cast_pow, Real.log_pow]
    norm_num

theorem physical_syk_compact_entropy_bound {n m : ℕ} (hN : 4 ≤ min (2*n) (2*m))
    (J Jhat β T : ℝ) (hT : 0 ≤ T) (L : ℕ)
    (hL : 8*((J^2/32+Jhat^2/64)*(β^2/4+T^2)) ≤ L) :
    (∫⁻ g, ENNReal.ofReal (physicalSYKCompactEntropy J Jhat g β T) ∂physicalSYKDraw n m) ≤
      ENNReal.ofReal (2*(L : ℝ)*Real.log ((min (2*n) (2*m) : ℕ) : ℝ) + Real.log 2) +
      ENNReal.ofReal ((min (2*n) (2*m) : ℕ) * Real.log 2) *
        ENNReal.ofReal (4 * (2*(Real.exp 1)^2*((J^2/32+Jhat^2/64)*(β^2/4+T^2))/(L+1))^(L+1)) := by
  let N := min (2*n) (2*m)
  let A := 2*(L : ℝ)*Real.log (N : ℝ) + Real.log 2
  let B := (N : ℝ) * Real.log 2
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hAn : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))) (Real.log_nonneg (by norm_num))
  have hBn : 0 ≤ B := by exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hn : 0 < n := by have h := hN.trans (min_le_left (2*n) (2*m)); omega
  have hm : 0 < m := by have h := hN.trans (min_le_right (2*n) (2*m)); omega
  have hpoint (g : physicalSYKLabels n m → ℝ) : physicalSYKCompactEntropy J Jhat g β T ≤
      A + B * physicalSYKUniformTail J Jhat g β T L := by
    apply csSup_le
    · exact ⟨_, ⟨0, by simpa using hT, rfl⟩⟩
    · rintro _ ⟨t, ht, rfl⟩
      have h := physical_syk_taylor_entropy J Jhat g β t L
      rw [physical_syk_cut_log] at h
      have ht' := le_csSup (physical_syk_taylor_error_bdd J Jhat g β T L) (Set.mem_image_of_mem _ ht)
      refine h.trans ?_
      change _ ≤ (2 * (L : ℝ) * Real.log (N : ℝ) + Real.log 2) + B * physicalSYKUniformTail J Jhat g β T L
      rw [mul_comm B]
      exact add_le_add (add_le_add (physical_syk_taylor_log_cap n m L hN) le_rfl)
        (mul_le_mul_of_nonneg_right ht' hBn)
  have hnonneg (g : physicalSYKLabels n m → ℝ) : 0 ≤ physicalSYKUniformTail J Jhat g β T L := by
    apply le_trans _ (le_csSup (physical_syk_taylor_error_bdd J Jhat g β T L)
      (Set.mem_image_of_mem _ (show (0 : ℝ) ∈ {t : ℝ | |t| ≤ T} by simpa using hT)))
    apply div_nonneg
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    · positivity
  refine (lintegral_mono fun g => ENNReal.ofReal_le_ofReal (hpoint g)).trans ?_
  simp_rw [ENNReal.ofReal_add hAn (mul_nonneg hBn (hnonneg _)), ENNReal.ofReal_mul hBn]
  letI : IsProbabilityMeasure (physicalSYKDraw n m) := by unfold physicalSYKDraw; infer_instance
  rw [lintegral_add_left measurable_const, lintegral_const, MeasureTheory.measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact add_le_add le_rfl (mul_le_mul' le_rfl (physical_syk_uniform_taylor_tail_bound hn hm J Jhat β T hT L hL))

#print axioms physical_syk_compact_entropy_bound

theorem physical_syk_compact_entropy_nonneg {n m : ℕ} (J Jhat : ℝ)
    (g : physicalSYKLabels n m → ℝ) (β T : ℝ) (hT : 0 ≤ T) :
    0 ≤ physicalSYKCompactEntropy J Jhat g β T := by
  have hs : IsCompact {t : ℝ | |t| ≤ T} := by
    have he : {t : ℝ | |t| ≤ T} = Set.Icc (-T) T := by
      ext t
      change |t| ≤ T ↔ -T ≤ t ∧ t ≤ T
      exact abs_le
    rw [he]
    exact isCompact_Icc
  have hc := (physical_syk_entropy_continuous (n := n) (m := m) J Jhat β).comp
    (continuous_const.prodMk continuous_id : Continuous (fun t : ℝ => (g,t)))
  exact (density_entropy_nonneg (physicalSYKThermalDensity J Jhat g β 0)).trans
    (le_csSup (hs.image hc).bddAbove ⟨0, by simpa using hT, rfl⟩)

theorem physical_syk_compact_entropy_asymptotic_bound (J Jhat β T : ℝ) (hT : 0 ≤ T) :
    ∀ᶠ N : ℕ in atTop, ∀ n m : ℕ, min (2*n) (2*m) = N →
      let U := 18*Real.log (N : ℝ)^2/Real.log (Real.log (N : ℝ)) + Real.log 2 + 4*Real.log 2/(N : ℝ)^3
      (∫ g, physicalSYKCompactEntropy J Jhat g β T ∂physicalSYKDraw n m) ≤ U ∧
      (∫⁻ g, ENNReal.ofReal (physicalSYKCompactEntropy J Jhat g β T) ∂physicalSYKDraw n m) ≤ ENNReal.ofReal U := by
  let c2 := (J^2/32+Jhat^2/64)*(β^2/4+T^2)
  filter_upwards [physical_taylor_degree_tail c2 (by dsimp [c2]; positivity),
    physical_taylor_degree_cost c2, eventually_ge_atTop (4 : ℕ)] with N htail hcost hN
  intro n m hnm
  let L := physicalTaylorDegree N c2
  have hL : 8*c2 ≤ L := physical_taylor_degree_price N c2
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogcost : 2*(L : ℝ)*Real.log (N : ℝ) ≤
      18*Real.log (N : ℝ)^2/Real.log (Real.log (N : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost (by norm_num)) hlog).trans_eq ?_
    ring
  have h := physical_syk_compact_entropy_bound (hnm.symm ▸ hN) J Jhat β T hT L hL
  rw [hnm] at h
  have hf (g : physicalSYKLabels n m → ℝ) := physical_syk_compact_entropy_nonneg J Jhat g β T hT
  let U := 18*Real.log (N : ℝ)^2/Real.log (Real.log (N : ℝ))
  have hR : 0 ≤ U + Real.log 2 + 4*Real.log 2/(N : ℝ)^3 := by
    have hU : 0 ≤ U := (mul_nonneg (by positivity) hlog).trans hlogcost
    exact add_nonneg (add_nonneg hU hlog2) (by positivity)
  have h' : (∫⁻ g, ENNReal.ofReal (physicalSYKCompactEntropy J Jhat g β T) ∂physicalSYKDraw n m) ≤
      ENNReal.ofReal (U + Real.log 2 + 4*Real.log 2/(N : ℝ)^3) := by
    refine h.trans ((add_le_add (ENNReal.ofReal_le_ofReal (add_le_add hlogcost le_rfl))
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal htail))).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hlog2),
      ← ENNReal.ofReal_add (add_nonneg ((mul_nonneg (by positivity) hlog).trans hlogcost) hlog2)
        (by positivity)]
    congr 1
    field_simp [hn.ne']
    dsimp [U]
    ring
  refine ⟨?_, h'⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf)
    (physical_syk_compact_entropy_measurable J Jhat β T).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h').trans_eq (ENNReal.toReal_ofReal hR)

#print axioms physical_syk_compact_entropy_nonneg
#print axioms physical_syk_compact_entropy_asymptotic_bound

private theorem physical_syk_entropy_price_sublinear :
    Tendsto (fun N : ℕ => (18*Real.log (N : ℝ)^2+5*Real.log 2)/(N : ℝ)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  have h' : Tendsto (fun N : ℕ => 18*(Real.log (N : ℝ)^2/(N : ℝ))) atTop (𝓝 (18*0)) := by
    exact Tendsto.const_mul _ (by simpa using h)
  simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using
    h'.add (tendsto_const_div_atTop_nhds_zero_nat (5*Real.log 2))

private theorem physical_syk_entropy_price_coarsen :
    ∀ᶠ N : ℕ in atTop,
      18*Real.log (N : ℝ)^2/Real.log (Real.log (N : ℝ)) + Real.log 2 + 4*Real.log 2/(N : ℝ)^3 ≤
        18*Real.log (N : ℝ)^2 + 5*Real.log 2 := by
  have hT : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hT.eventually (eventually_ge_atTop (1 : ℝ)), eventually_ge_atTop (1 : ℕ)] with N hN hn
  have ha := div_le_self (show 0 ≤ 18*Real.log (N : ℝ)^2 by positivity) hN
  have hb : (1 : ℝ) ≤ (N : ℝ)^3 := one_le_pow₀ (by exact_mod_cast hn)
  have hc := div_le_self (show 0 ≤ 4*Real.log 2 by positivity) hb
  linarith

theorem physical_syk_entropy_per_majorana_mean (J Jhat β T : ℝ) (hT : 0 ≤ T)
    (n m : ℕ → ℕ) (hN : Tendsto (fun j => min (2*n j) (2*m j)) atTop atTop) :
    Tendsto (fun j => (∫ g, physicalSYKCompactEntropy J Jhat g β T ∂physicalSYKDraw (n j) (m j)) /
      (min (2*n j) (2*m j) : ℕ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (physical_syk_entropy_price_sublinear.comp hN) (Eventually.of_forall (fun j => ?_)) ?_
  · exact div_nonneg (integral_nonneg (fun g => physical_syk_compact_entropy_nonneg J Jhat g β T hT))
      (Nat.cast_nonneg _)
  · filter_upwards [hN.eventually (physical_syk_compact_entropy_asymptotic_bound J Jhat β T hT),
      hN.eventually physical_syk_entropy_price_coarsen] with j hj hj'
    exact div_le_div_of_nonneg_right ((hj _ _ rfl).1.trans hj') (Nat.cast_nonneg _)

#print axioms physical_syk_entropy_per_majorana_mean

theorem physical_syk_entropy_per_majorana_probability (J Jhat β T : ℝ) (hT : 0 ≤ T)
    (n m : ℕ → ℕ) (hN : Tendsto (fun j => min (2*n j) (2*m j)) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun j => physicalSYKDraw (n j) (m j)
      {g | ε ≤ physicalSYKCompactEntropy J Jhat g β T / (min (2*n j) (2*m j) : ℕ)}) atTop (𝓝 0) := by
  let N (j : ℕ) := min (2*n j) (2*m j)
  let B (j : ℕ) := 18*Real.log (N j : ℝ)^2 + 5*Real.log 2
  have hprice : Tendsto (fun j => B j / (N j : ℝ) / ε) atTop (𝓝 0) := by
    simpa only [B, N, Function.comp_apply, zero_div] using
      (physical_syk_entropy_price_sublinear.comp hN).div_const ε
  have hprice' : Tendsto (fun j => ENNReal.ofReal (B j / (N j : ℝ) / ε)) atTop (𝓝 0) := by
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hprice
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprice'
    (Eventually.of_forall (fun _ => bot_le)) ?_
  filter_upwards [hN.eventually (physical_syk_compact_entropy_asymptotic_bound J Jhat β T hT),
    hN.eventually physical_syk_entropy_price_coarsen, hN.eventually (eventually_gt_atTop (0 : ℕ))]
    with j hj hj' h0
  let S (g : physicalSYKLabels (n j) (m j) → ℝ) := physicalSYKCompactEntropy J Jhat g β T
  let μ := physicalSYKDraw (n j) (m j)
  have hD : 0 < (N j : ℝ) := by exact_mod_cast h0
  have hεD : 0 < ε*(N j : ℝ) := mul_pos hε hD
  have hmeasure : {g | ε ≤ S g/(N j : ℝ)} = {g | ENNReal.ofReal (ε*(N j : ℝ)) ≤ ENNReal.ofReal (S g)} := by
    ext g
    change (ε ≤ S g/(N j : ℝ)) ↔ ENNReal.ofReal _ ≤ ENNReal.ofReal _
    rw [le_div_iff₀ hD, ENNReal.ofReal_le_ofReal_iff (physical_syk_compact_entropy_nonneg J Jhat g β T hT)]
  change μ {g | ε ≤ S g/(N j : ℝ)} ≤ _
  rw [hmeasure]
  have he := meas_ge_le_lintegral_div (μ := μ)
    (ENNReal.continuous_ofReal.measurable.comp (physical_syk_compact_entropy_measurable J Jhat β T)).aemeasurable
      (ε := ENNReal.ofReal (ε*(N j : ℝ))) (by simpa using hεD) ENNReal.ofReal_ne_top
  refine he.trans ((ENNReal.div_le_div_right ((hj _ _ rfl).2.trans (ENNReal.ofReal_le_ofReal hj'))
    (ENNReal.ofReal (ε*(N j : ℝ)))).trans_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos hεD]
  congr 1
  field_simp [hD.ne', hε.ne']
  rfl

#print axioms physical_syk_entropy_per_majorana_probability

end SixBirdsBH.Replica
