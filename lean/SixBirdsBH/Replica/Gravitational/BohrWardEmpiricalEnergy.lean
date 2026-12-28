import SixBirdsBH.Replica.Gravitational.BohrWardClippedRank
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.ProductMeasure

/-! The normalized empirical energy law of the original Ward-corrected draw. -/

noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology ENNReal

namespace SixBirdsBH.Replica.Gravitational
open BohrSpectralQuantiles BohrBeyEquilibrium BohrBeyRigidity BohrThermalEmissionContinuumReturn

private theorem raw_q_density_continuous {lam : ℝ} (hlam : 0 < lam) :
    Continuous (bohrRawQDensity lam) :=
  ((bohr_raw_q_profile_smooth hlam).continuous.mul
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).div_const _

private theorem uniform_grid_integral (g : ℝ → ℝ) (hg : Continuous g) :
    Tendsto (fun d : ℕ => (d : ℝ)⁻¹ * ∑ i : Fin d, g ((i.val+1:ℝ)/d))
      atTop (𝓝 (∫ x in (0:ℝ)..1, g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hgU := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0:ℝ) 1) hg.continuousOn
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp hgU (ε/2) (by positivity)
  have hlim : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_lt_const hδ] with d hd hsmall
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  let p (j : ℕ) := (j : ℝ)/d
  have hp0 : p 0 = 0 := by simp [p]
  have hpD : p d = 1 := div_self hd'.ne'
  have hp (j : ℕ) (hj : j ≤ d) : p j ∈ Icc 0 1 :=
    ⟨by dsimp [p]; positivity, (div_le_one hd').mpr (by exact_mod_cast hj)⟩
  have hm (j : ℕ) : p j ≤ p (j+1) :=
    div_le_div_of_nonneg_right (by push_cast; linarith) hd'.le
  have hsize (j : ℕ) : p (j+1)-p j = (d : ℝ)⁻¹ := by
    dsimp [p]
    push_cast
    ring
  have hsum : ∑ j ∈ Finset.range d, ∫ x in p j..p (j+1), g x = ∫ x in (0:ℝ)..1, g x := by
    rw [← hp0,← hpD]
    exact intervalIntegral.sum_integral_adjacent_intervals fun _ _ => hg.intervalIntegrable _ _
  have he (j : ℕ) : (∫ x in p j..p (j+1), g (p (j+1)) - g x) =
      (d : ℝ)⁻¹ * g (p (j+1)) - (∫ x in p j..p (j+1), g x) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _),
      intervalIntegral.integral_const, hsize, smul_eq_mul]
  have hbound (j : ℕ) (hj : j ∈ Finset.range d) :
      ‖∫ x in p j..p (j+1), g (p (j+1)) - g x‖ ≤ (ε/2) * (d : ℝ)⁻¹ := by
    rw [← hsize j, ← abs_of_nonneg (sub_nonneg.mpr (hm j))]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le (hm j)] at hx
    have hJ := Finset.mem_range.mp hj
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨(hp j hJ.le).1.trans hx.1.le,
      hx.2.trans (hp (j+1) hJ).2⟩
    have hh : dist (p (j+1)) x < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2)]
      calc _ ≤ p (j+1)-p j := sub_le_sub_left hx.1.le _
           _ = _ := hsize j
           _ < _ := hsmall
    rw [← dist_eq_norm]
    exact (hu (p (j+1)) (hp (j+1) hJ) x hx' hh).le
  let G (j : ℕ) := g (((j : ℝ)+1)/d)
  have hG (j : ℕ) : G j = g (p (j+1)) := by simp [G,p]
  rw [dist_eq_norm]
  change ‖(d : ℝ)⁻¹ * (∑ i : Fin d, G i.val) - _‖ < ε
  rw [Fin.sum_univ_eq_sum_range]
  simp_rw [hG]
  change ‖(d : ℝ)⁻¹ * (∑ j ∈ Finset.range d, g (p (j+1))) - _‖ < ε
  rw [← hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [← he]
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum hbound).trans_lt ?_)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [show (d : ℝ) * (ε/2 * (d : ℝ)⁻¹) = ε/2 by field_simp]
  linarith

/-- Ordinary test integrals of the declared j/D quantiles converge to
the normalized q-density they were defined from. -/
theorem q_classical_locations_weak {lam : ℝ} (hlam : 0 < lam)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun d : ℕ => (d : ℝ)⁻¹ * ∑ i : Fin d, f (classicalLocation hlam i))
      atTop (𝓝 (∫ x, f x ∂(qLaw hlam : Measure ℝ))) := by
  let a := bohrRawRadius lam
  have ha : 0 < a := (bohr_raw_radius_lt_wall hlam).1
  obtain ⟨hF,hMono,h0,h1⟩ := cumulative_geometry hlam
  let F (x : Icc (-a) a) : Icc (0:ℝ) 1 := ⟨cumulative lam x, by
    have hL : -a ∈ Icc (-a) a := ⟨le_rfl,by linarith⟩
    have hR : a ∈ Icc (-a) a := ⟨by linarith,le_rfl⟩
    exact ⟨h0 ▸ hMono.monotoneOn hL x.2 x.2.1, h1 ▸ hMono.monotoneOn x.2 hR x.2.2⟩⟩
  have hBij : Function.Bijective F := by
    constructor
    · intro x y heq
      exact Subtype.ext (hMono.injOn x.2 y.2 (congrArg Subtype.val heq))
    · intro p
      obtain ⟨hBand,hMass⟩ := quantile_spec hlam p.2
      exact ⟨⟨quantile hlam p.2,abs_le.mp hBand⟩,Subtype.ext hMass⟩
  let e := Equiv.ofBijective F hBij
  have hF' : Continuous e := (hF.comp continuous_subtype_val).subtype_mk _
  letI : CompactSpace (Icc (-a) a) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hInv := hF'.continuous_symm_of_equiv_compact_to_t2
  let p (t : ℝ) : Icc (0:ℝ) 1 := ⟨max 0 (min 1 t),
    le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let g (t : ℝ) := f (e.symm (p t))
  have hp : Continuous p := (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have hg : Continuous g := hf.comp (continuous_subtype_val.comp (hInv.comp hp))
  have he (x : Icc (-a) a) : p (cumulative lam x) = e x := by
    apply Subtype.ext
    have hx : cumulative lam x ∈ Icc (0:ℝ) 1 := (F x).2
    exact (max_eq_right (hx.1.trans_eq (min_eq_right hx.2).symm)).trans (min_eq_right hx.2)
  have hslot (d : ℕ) (i : Fin d) : g ((i.val+1:ℝ)/d) = f (classicalLocation hlam i) := by
    let x : Icc (-a) a := ⟨classicalLocation hlam i,abs_le.mp (raw_locations hlam i).1⟩
    have hloc : cumulative lam x = (i.val+1:ℝ)/d := (raw_locations hlam i).2.1
    rw [← hloc]
    change f (e.symm (p (cumulative lam x))) = f x
    rw [he,e.symm_apply_apply]
  have hρ := raw_q_density_continuous hlam
  have hderiv (x : ℝ) : HasDerivAt (cumulative lam) (bohrRawQDensity lam x) x :=
    intervalIntegral.integral_hasDerivAt_right (hρ.intervalIntegrable _ _)
      hρ.stronglyMeasurable.stronglyMeasurableAtFilter hρ.continuousAt
  have hchange :=
    intervalIntegral.integral_comp_mul_deriv (a := -a) (b := a)
      (fun x _ => hderiv x) hρ.continuousOn hg
  rw [h0,h1] at hchange
  have hI : (∫ x in (0:ℝ)..1, g x) = ∫ x, f x ∂(qLaw hlam : Measure ℝ) := by
    rw [← hchange]
    change _ = ∫ x, f x ∂(volume.withDensity (fun x => ENNReal.ofReal (bohrRawQDensity lam x)))
    rw [integral_withDensity_eq_integral_toReal_smul (hρ.measurable.ennreal_ofReal)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hρn (x : ℝ) : 0 ≤ bohrRawQDensity lam x := by
      by_cases hx : |x| < a
      · exact ((bohr_raw_q_density_support hlam).1.mpr hx).le
      · rw [(bohr_raw_q_density_support hlam).2 (le_of_not_gt hx)]
    simp_rw [ENNReal.toReal_ofReal (hρn _), smul_eq_mul, mul_comm (bohrRawQDensity lam _)]
    rw [intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
    rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc : Ioc (-a) a =ᵐ[volume] Icc (-a) a)]
    calc
      _ = ∫ x in Icc (-a) a, f x * bohrRawQDensity lam x := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        change f (e.symm (p (cumulative lam (⟨x,hx⟩ : Icc (-a) a)))) * _ = _
        rw [he,e.symm_apply_apply]
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [(bohr_raw_q_density_support hlam).2 (le_of_not_ge (fun h => hx (abs_le.mp h))),mul_zero]
  simpa only [hslot,hI] using uniform_grid_integral g hg

/-- The bulk q-density expressed in the original positive energy units. -/
def bohrEquilibriumEnergyLaw {lam : ℝ} (hlam : 0 < lam) (C : ℝ) : ProbabilityMeasure ℝ :=
  (qLaw hlam).map (f := fun x => C * (1-x/bohrRawRadius lam))
    (Measurable.aemeasurable (by fun_prop))

theorem bohr_equilibrium_energy_atomless {lam C : ℝ} (hlam : 0 < lam) (hC : 0 < C) (t : ℝ) :
    (bohrEquilibriumEnergyLaw hlam C : Measure ℝ) {t} = 0 := by
  let a := bohrRawRadius lam
  let f (x : ℝ) := C * (1-x/a)
  have ha : 0 < a := (bohr_raw_radius_lt_wall hlam).1
  have hf : Measurable f := by unfold f; fun_prop
  have hpre : f ⁻¹' ({t} : Set ℝ) ⊆ {a*(1-t/C)} := by
    intro x hx
    change f x = t at hx
    change x = a*(1-t/C)
    dsimp [f] at hx
    have h := (eq_div_iff hC.ne').2 (by linarith only [hx] : (1-x/a)*C = t)
    calc
      x = a*(x/a) := by field_simp [ha.ne']
      _ = a*(1-t/C) := by congr 1; linarith
  change Measure.map f (qLaw hlam : Measure ℝ) {t} = 0
  rw [Measure.map_apply hf (MeasurableSet.singleton t)]
  apply measure_mono_null hpre
  change (volume.withDensity (fun x => ENNReal.ofReal (bohrRawQDensity lam x))) {a*(1-t/C)} = 0
  exact withDensity_absolutelyContinuous _ _ (by simp)

def wardEmpiricalEnergyTest {d : ℕ} (a C : ℝ) (f : ℝ → ℝ) (y : Fin d → ℝ) :=
  (d : ℝ)⁻¹ * ∑ i : Fin d, f (hardBohrEnergy a C y i)

private theorem normalized_sum_close {d : ℕ} (hd : 0 < d) {u v : Fin d → ℝ} {e : ℝ}
    (h : ∀ i, ‖u i-v i‖ ≤ e) :
    ‖(d : ℝ)⁻¹ * (∑ i, u i) - (d : ℝ)⁻¹ * ∑ i, v i‖ ≤ e := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [← mul_sub, ← Finset.sum_sub_distrib, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (d : ℝ)⁻¹)]
  change (d : ℝ)⁻¹ * ‖∑ i, (u i-v i)‖ ≤ e
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [hd'.ne']

/-- Every draw in the uniform classical-location window has the raw
empirical q-law for continuous tests, uniformly on that window. -/
theorem bohr_raw_empirical_on_classical_good {lam : ℝ} (hlam : 0 < lam)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop)
    (f : ℝ → ℝ) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : Fin (D n) → ℝ,
      (∀ i, |s i-classicalLocation hlam i| ≤ (D n : ℝ)^(-5/8 : ℝ)) →
      |(D n : ℝ)⁻¹ * (∑ i, f (s i)) - ∫ x, f x ∂(qLaw hlam : Measure ℝ)| < ε := by
  let a := bohrRawRadius lam
  have hbase := (q_classical_locations_weak hlam f hf).comp hDlim
  rw [Metric.tendsto_nhds] at hbase
  have hgU := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-a-1) (a+1))
    hf.continuousOn
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp hgU (ε/2) (by positivity)
  have hcast : Tendsto (fun n => (D n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hDlim
  have hr : Tendsto (fun n => (D n : ℝ)^(-5/8 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5/8)).comp hcast
  filter_upwards [hbase (ε/2) (by positivity),
    hr.eventually_lt_const (lt_min hδ one_pos)] with n hn hrn s hs
  let γ (i : Fin (D n)) := classicalLocation hlam i
  let A := (D n : ℝ)⁻¹ * ∑ i, f (s i)
  let B := (D n : ℝ)⁻¹ * ∑ i, f (γ i)
  have hAB : ‖A-B‖ ≤ ε/2 := by
    apply normalized_sum_close (Nat.zero_lt_two.trans_le (hD n))
    intro i
    have hγ : γ i ∈ Icc (-a) a := abs_le.mp (raw_locations hlam i).1
    have hs' : s i ∈ Icc (-a-1) (a+1) := by
      obtain ⟨hlo,hhi⟩ := abs_lt.mp ((hs i).trans_lt (hrn.trans_le (min_le_right δ 1)))
      exact ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
    have hγ' : γ i ∈ Icc (-a-1) (a+1) := ⟨by linarith [hγ.1],by linarith [hγ.2]⟩
    rw [← dist_eq_norm]
    exact (hu (s i) hs' (γ i) hγ' (show dist (s i) (γ i) < δ by
      rw [Real.dist_eq]
      exact (hs i).trans_lt (hrn.trans_le (min_le_left δ 1)))).le
  change ‖A - ∫ x, f x ∂(qLaw hlam : Measure ℝ)‖ < ε
  have h := norm_sub_le_norm_sub_add_norm_sub A B (∫ x, f x ∂(qLaw hlam : Measure ℝ))
  rw [Real.dist_eq] at hn
  change ‖B - ∫ x, f x ∂(qLaw hlam : Measure ℝ)‖ < ε/2 at hn
  linarith only [h, hAB, hn]

private theorem empirical_test_near_classical {lam C : ℝ} (hlam : 0 < lam)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop)
    (f : ℝ → ℝ) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, ∀ y : Fin (D n) → ℝ,
      (∀ i, |y i - classicalLocation hlam i| < η) →
      |wardEmpiricalEnergyTest (bohrRawRadius lam) C f y -
        ∫ x, f x ∂(bohrEquilibriumEnergyLaw hlam C : Measure ℝ)| < ε := by
  let a := bohrRawRadius lam
  let ν := bohrEquilibriumEnergyLaw hlam C
  let E (x : ℝ) := C * (1-x/a)
  let g (x : ℝ) := E (min a (max (-a) x))
  have hg : Continuous g := by unfold g E; fun_prop
  have hE : Continuous E := by unfold E; fun_prop
  have hI : (∫ x, f (E x) ∂(qLaw hlam : Measure ℝ)) = ∫ x, f x ∂(ν : Measure ℝ) :=
    (integral_map hE.measurable.aemeasurable hf.aestronglyMeasurable).symm
  have hbase := (q_classical_locations_weak hlam (f ∘ E) (hf.comp hE)).comp hDlim
  change Tendsto (fun n => (D n : ℝ)⁻¹ * ∑ i : Fin (D n), f (E (classicalLocation hlam i)))
    atTop (𝓝 (∫ x, f (E x) ∂(qLaw hlam : Measure ℝ))) at hbase
  rw [hI, Metric.tendsto_nhds] at hbase
  have hgU := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-a-1) (a+1))
    (hf.comp hg).continuousOn
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp hgU (ε/2) (by positivity)
  refine ⟨min δ 1, lt_min hδ one_pos, ?_⟩
  filter_upwards [hbase (ε/2) (by positivity)] with n hd y hnear
  let γ (i : Fin (D n)) := classicalLocation hlam i
  have htest (i : Fin (D n)) : ‖f (hardBohrEnergy a C y i) - f (E (γ i))‖ ≤ ε/2 := by
    have hγ : γ i ∈ Icc (-a) a := abs_le.mp (raw_locations hlam i).1
    have hy : y i ∈ Icc (-a-1) (a+1) := by
      obtain ⟨hlo,hhi⟩ := abs_lt.mp ((hnear i).trans_le (min_le_right δ 1))
      exact ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
    have hγ' : γ i ∈ Icc (-a-1) (a+1) := ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
    have hnorm := (hu (y i) hy (γ i) hγ' (show dist (y i) (γ i) < δ by
      rw [Real.dist_eq]
      exact (hnear i).trans_le (min_le_left δ 1))).le
    rw [dist_eq_norm] at hnorm
    simpa only [Function.comp_apply, g, hardBohrEnergy, E, max_eq_right hγ.1,
      min_eq_right hγ.2] using hnorm
  let A := wardEmpiricalEnergyTest a C f y
  let B := (D n : ℝ)⁻¹ * ∑ i : Fin (D n), f (E (γ i))
  have hAB : ‖A-B‖ ≤ ε/2 := by
    exact normalized_sum_close (Nat.zero_lt_two.trans_le (hD n)) htest
  change ‖A - ∫ x, f x ∂(ν : Measure ℝ)‖ < ε
  have h := norm_sub_le_norm_sub_add_norm_sub A B (∫ x, f x ∂(ν : Measure ℝ))
  rw [dist_eq_norm] at hd
  change ‖B - ∫ x, f x ∂(ν : Measure ℝ)‖ < ε/2 at hd
  linarith only [h, hAB, hd]

private theorem ward_classical_comparison {lam S : ℝ} (hlam : 0 < lam) (hS : 0 ≤ S)
    {d : ℕ} (hd : 2 ≤ d) {x y : Fin d → ℝ}
    (hWard : ∀ i, |y i-x i| ≤ S * (d : ℝ)^(-7/8 : ℝ))
    (hRaw : ∀ i, |x i-classicalLocation hlam i| ≤ (d : ℝ)^(-5/8 : ℝ)) :
    ∀ i, |y i-classicalLocation hlam i| ≤ (S+1) * (d : ℝ)^(-5/8 : ℝ) := by
  have hd' : 1 ≤ (d : ℝ) := by
    exact_mod_cast (le_trans (by norm_num : 1 ≤ (2 : ℕ)) hd)
  intro i
  calc
    _ ≤ |y i - x i| + |x i - classicalLocation hlam i| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (y i - x i) (x i - classicalLocation hlam i)
    _ ≤ S * (d : ℝ)^(-5/8 : ℝ) + (d : ℝ)^(-5/8 : ℝ) :=
      add_le_add ((hWard i).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hd' (by norm_num)) hS)) (hRaw i)
    _ = _ := by ring

private theorem ward_classical_comparison_rate (S : ℝ) {D : ℕ → ℕ} (hDlim : Tendsto D atTop atTop) :
    Tendsto (fun n => (S+1)*(D n : ℝ)^(-5/8 : ℝ)) atTop (𝓝 0) := by
  have hdlim : Tendsto (fun n => (D n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hDlim
  simpa only [Function.comp_def, neg_div, mul_zero] using
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5/8)).comp hdlim).const_mul (S+1)

/-- Weak convergence against each continuous energy test on the actual
old draw, with the original normalized empirical weights. -/
theorem ward_empirical_energy_weak_in_probability (bey : BeyTheorem24)
    {lam b₀ C : ℝ} (hlam : 0 < lam) (hb₀ : 0 < b₀)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop)
    (f : ℝ → ℝ) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let a := bohrRawRadius lam
    let μ (n : ℕ) := bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b
    let y (n : ℕ) := hardBohrLatentSpectrum (μ n) id a
      (bohrAnnularModeAmplitude lam b₀) (bohrWardModeClipPrice lam) (bohrWardMode lam)
    Tendsto (fun n => (μ n).real {s |
      ε < |wardEmpiricalEnergyTest a C f (y n s) -
        ∫ x, f x ∂(bohrEquilibriumEnergyLaw hlam C : Measure ℝ)|}) atTop (𝓝 0) := by
  intro q b a μ y
  obtain ⟨_,S,hS,hShift⟩ := ward_latent_ordered_wall hlam hb₀ D hD hDlim
  obtain ⟨η,hη,hTest⟩ := empirical_test_near_classical (C := C) hlam D hD hDlim f hf hε
  haveI (n : ℕ) : IsProbabilityMeasure (μ n) :=
    (bohr_soft_actual_raw_spacing_normalized (hD n) (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))).1
  refine squeeze_zero_norm' ?_ (ward_uniform_rank_rigidity bey hlam D hD hDlim)
  filter_upwards [hShift,hTest,(ward_classical_comparison_rate S hDlim).eventually_lt_const hη]
    with n hs ht hn
  rw [Real.norm_of_nonneg measureReal_nonneg]
  apply ENNReal.toReal_mono (measure_ne_top (μ n) _)
  apply measure_mono_ae
  filter_upwards [hs] with s hWard hbad
  by_contra hgood
  have hRaw (i : Fin (D n)) : |s i - classicalLocation hlam i| ≤ (D n : ℝ)^(-5/8 : ℝ) :=
    le_of_not_gt (fun h => hgood ⟨i,h⟩)
  exact (not_lt_of_ge hbad.le) (ht _ fun i =>
    (ward_classical_comparison hlam hS (hD n) hWard.2.2 hRaw i).trans_lt hn)

/-- On any common probability space carrying the original wall marginal
at each dimension, almost every draw supplies all continuous energy
tests on one sequence. Independence between dimensions is unnecessary. -/
theorem ward_empirical_energy_weak_almost_sure (bey : BeyTheorem24)
    {lam b₀ C : ℝ} (hlam : 0 < lam) (hb₀ : 0 < b₀)
    (D : ℕ → ℕ) (hDgrow : ∀ n, n+2 ≤ D n)
    {S : Type*} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (raw : ∀ n, S → Fin (D n) → ℝ) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let a := bohrRawRadius lam
    let μ (n : ℕ) := bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b
    let y (n : ℕ) := hardBohrLatentSpectrum (μ n) id a
      (bohrAnnularModeAmplitude lam b₀) (bohrWardModeClipPrice lam) (bohrWardMode lam)
    (∀ n, MeasurePreserving (raw n) P (μ n)) →
    ∀ᵐ s ∂P, ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun n => wardEmpiricalEnergyTest a C f (y n (raw n s))) atTop
        (𝓝 (∫ x, f x ∂(bohrEquilibriumEnergyLaw hlam C : Measure ℝ))) := by
  intro q b a μ y hLaw
  have hD (n : ℕ) : 2 ≤ D n := by
    have := hDgrow n
    omega
  have hDlim : Tendsto D atTop atTop := tendsto_atTop.mpr fun m =>
    (eventually_ge_atTop m).mono fun n hn => by
      have := hDgrow n
      omega
  obtain ⟨c,hc,hTail⟩ := ward_uniform_rank_rigidity_tail bey hlam D hD hDlim
  let bad (n : ℕ) : Set (Fin (D n) → ℝ) :=
    {x | ∃ i, (D n : ℝ)^(-5/8 : ℝ) < |x i-classicalLocation hlam i|}
  have hm (n : ℕ) : MeasurableSet (bad n) := by
    have he : bad n = ⋃ i : Fin (D n),
        {x | (D n : ℝ)^(-5/8 : ℝ) < |x i-classicalLocation hlam i|} := by
      ext x
      simp [bad]
    rw [he]
    refine MeasurableSet.iUnion fun i => ?_
    have hEval : Measurable (fun x : Fin (D n) → ℝ => x i) := measurable_pi_apply i
    exact measurableSet_lt measurable_const (hEval.sub_const (classicalLocation hlam i)).abs
  have hpoly : ∀ᶠ n in atTop, (D n : ℝ)^3 * Real.exp (-(D n : ℝ)^c) ≤ 1 := by
    have h3 (n : ℕ) : (D n : ℝ)^(3 : ℝ) = (D n : ℝ)^(3 : ℕ) := by
      simp
    have ht : Tendsto (fun n => (D n : ℝ)^3 * Real.exp (-(D n : ℝ)^c)) atTop (𝓝 0) := by
      simpa only [h3] using ward_rank_exponential_tail_tendsto hc 3 hDlim
    exact ht.eventually_le_const (by norm_num)
  let event (n : ℕ) := raw n ⁻¹' bad n
  have hsumReal : Summable (fun n => P.real (event n)) := by
    have hs := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))).mul_left (2:ℝ)
    refine hs.of_norm_bounded_eventually_nat ?_
    filter_upwards [hTail,hpoly,eventually_gt_atTop 0] with n hn hP hn₀
    have hd : 0 < (D n : ℝ) := by exact_mod_cast (Nat.zero_lt_two.trans_le (hD n))
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn₀
    have hnd : (n : ℝ) ≤ D n := by
      have := hDgrow n
      exact_mod_cast (show n ≤ D n by omega)
    have hle : (D n : ℝ) * Real.exp (-(D n : ℝ)^c) ≤ ((D n : ℝ)^2)⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
      nlinarith only [hP]
    have hcomp : ((D n : ℝ)^2)⁻¹ ≤ ((n : ℝ)^2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hn') (pow_le_pow_left₀ hn'.le hnd 2)
    change ‖P.real (raw n ⁻¹' bad n)‖ ≤ _
    rw [Real.norm_of_nonneg measureReal_nonneg, (hLaw n).measureReal_preimage (hm n).nullMeasurableSet]
    exact hn.trans (mul_le_mul_of_nonneg_left (hle.trans hcomp) (by norm_num))
  have hsum : ∑' n, P (event n) ≠ ∞ := by
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      hsumReal.tsum_ofReal_ne_top
  have hraw : ∀ᵐ s ∂P, ∀ᶠ n in atTop, ∀ i,
      |raw n s i-classicalLocation hlam i| ≤ (D n : ℝ)^(-5/8 : ℝ) := by
    filter_upwards [ae_finite_setOf_mem hsum] with s hs
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [hs.eventually_cofinite_notMem] with n hn
    exact fun i => le_of_not_gt fun h => hn ⟨i,h⟩
  obtain ⟨_,K,hK,hShift⟩ := ward_latent_ordered_wall hlam hb₀ D hD hDlim
  obtain ⟨N,hN⟩ := eventually_atTop.mp hShift
  have hshift' : ∀ᵐ s ∂P, ∀ n, N ≤ n → ∀ i,
      |y n (raw n s) i - raw n s i| ≤ K * (D n : ℝ)^(-7/8 : ℝ) := by
    rw [ae_all_iff]
    intro n
    by_cases hn : N ≤ n
    · filter_upwards [(hLaw n).quasiMeasurePreserving.ae (hN n hn)] with s h
      exact fun _ => h.2.2
    · exact ae_of_all _ (fun _ h => (hn h).elim)
  filter_upwards [hraw,hshift'] with s hs hWard f hf
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η,hη,hTest⟩ := empirical_test_near_classical (C := C) hlam D hD hDlim f hf hε
  filter_upwards [hs,eventually_ge_atTop N,hTest,
    (ward_classical_comparison_rate K hDlim).eventually_lt_const hη] with n hn hN' ht hη'
  rw [Real.dist_eq]
  exact ht _ fun i => (ward_classical_comparison hlam hK (hD n) (hWard n hN') hn i).trans_lt hη'

theorem ward_empirical_energy_weak_on_wall_product (bey : BeyTheorem24)
    {lam b₀ C : ℝ} (hlam : 0 < lam) (hb₀ : 0 < b₀)
    (D : ℕ → ℕ) (hDgrow : ∀ n, n+2 ≤ D n) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let a := bohrRawRadius lam
    let μ (n : ℕ) := bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b
    let y (n : ℕ) := hardBohrLatentSpectrum (μ n) id a
      (bohrAnnularModeAmplitude lam b₀) (bohrWardModeClipPrice lam) (bohrWardMode lam)
    ∀ᵐ s ∂Measure.infinitePi μ, ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun n => wardEmpiricalEnergyTest a C f (y n (s n))) atTop
        (𝓝 (∫ x, f x ∂(bohrEquilibriumEnergyLaw hlam C : Measure ℝ))) := by
  intro q b a μ y
  haveI (n : ℕ) : IsProbabilityMeasure (μ n) :=
    (bohr_soft_actual_raw_spacing_normalized (show 2 ≤ D n by
      have := hDgrow n
      omega) (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))).1
  exact ward_empirical_energy_weak_almost_sure bey hlam hb₀ D hDgrow
    (Measure.infinitePi μ) (fun n s => s n) (measurePreserving_eval_infinitePi μ)

#print axioms q_classical_locations_weak
#print axioms bohr_equilibrium_energy_atomless
#print axioms bohr_raw_empirical_on_classical_good
#print axioms ward_empirical_energy_weak_in_probability
#print axioms ward_empirical_energy_weak_almost_sure
#print axioms ward_empirical_energy_weak_on_wall_product

end SixBirdsBH.Replica.Gravitational
