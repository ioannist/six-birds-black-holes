import SixBirdsBH.Replica.PhysicalGaussianReplicaSeries

/-! Compact-time comparison of the two physical exponentials and their
Gaussian counterpart on the same microscopic draw. -/
noncomputable section
open Finset Matrix NormedSpace MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator NNReal

namespace SixBirdsBH.Replica

def physicalSYKSlotExponential {n m r : ℕ} (f h : Fin r → Fin r × Fin r)
    (J Jhat : ℝ) (g : physicalSYKLabels n m → ℝ) (z w : ℂ) : ℂ :=
  (exp (z • ∑ i, physicalSYKWordField J Jhat g (.inr (f i))) *
    exp (w • ∑ i, physicalSYKWordField J Jhat g (.inr (h i)))).trace

theorem physical_syk_slot_cycle_exponential {n m r : ℕ} (J Jhat : ℝ)
    (g : physicalSYKLabels n m → ℝ) (z w : ℂ) :
    physicalSYKSlotExponential (r := r) (fun i => (i,i)) (fun i => (finRotate r i,i)) J Jhat g z w =
      (exp (z • physicalSYKReplicaForward r J Jhat g) *
        exp (w • physicalSYKReplicaFolded r J Jhat g)).trace := by
  have h (a b : Fin r) : physicalSYKWordField J Jhat g (.inr (a,b)) =
      physicalSYKColourField J Jhat g (.inl a) + physicalSYKColourField J Jhat g (.inr (.inl b)) +
        physicalSYKColourField J Jhat g (.inr (.inr (a,b))) :=
    physical_syk_colour_sum a b J Jhat g
  simp only [physicalSYKSlotExponential, physicalSYKReplicaForward, physicalSYKReplicaFolded, h]

def physicalSYKNormalizedGibbs {n m : ℕ} (J Jhat : ℝ)
    (g : physicalSYKLabels n m → ℝ) (β : ℝ) : ℝ :=
  physicalTFDNormSq (physicalThermalAmplitude (physicalSYKHamiltonian J Jhat g) β 0) /
    (Fintype.card (PhysicalSYKBasis n m) : ℝ)

theorem physical_syk_normalized_gibbs_ge_one {n m : ℕ} (J Jhat : ℝ)
    (g : physicalSYKLabels n m → ℝ) (β : ℝ) :
    1 ≤ physicalSYKNormalizedGibbs J Jhat g β := by
  have hd : (0 : ℝ) < Fintype.card (PhysicalSYKBasis n m) := by exact_mod_cast Fintype.card_pos
  unfold physicalSYKNormalizedGibbs
  rw [le_div_iff₀ hd, one_mul]
  exact physical_thermal_normalization_ge_dimension (physicalSYKHamiltonian J Jhat g)
    (physical_syk_hermitian J Jhat g) (physical_syk_traceless J Jhat g) β 0

theorem physical_syk_slot_normalized_gibbs_power {n m r : ℕ} (J Jhat : ℝ)
    (g : physicalSYKLabels n m → ℝ) (β : ℝ) :
    physicalSYKSlotExponential (r := r) (fun i => (i,i)) (fun i => (finRotate r i,i))
        J Jhat g (-(β : ℂ)) 0 / (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℂ) =
      (physicalSYKNormalizedGibbs J Jhat g β : ℂ)^r := by
  rw [physical_syk_slot_cycle_exponential, zero_smul, exp_zero, mul_one]
  rw [← Complex.ofReal_neg]
  rw [physical_syk_replica_gibbs_power, ← physical_thermal_amplitude_gibbs _ (physical_syk_hermitian J Jhat g) β 0]
  unfold physicalSYKNormalizedGibbs
  rw [Complex.ofReal_div, div_pow]
  simp [Fintype.card_pi]

theorem physical_syk_normalized_cycle_ratio {n m : ℕ} (J Jhat : ℝ)
    (g : physicalSYKLabels n m → ℝ) (β t : ℝ) (s : ℕ) :
    let r := s+1
    let z := Complex.ofReal (-β/2) - Complex.I*(t : ℂ)
    (((physicalSYKThermalDensity J Jhat g β t).matrix)^r).trace =
      (physicalSYKSlotExponential (r := r) (fun i => (i,i)) (fun i => (finRotate r i,i))
        J Jhat g z (star z) / (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℂ)) /
          (physicalSYKNormalizedGibbs J Jhat g β : ℂ)^r := by
  dsimp only
  rw [physical_syk_thermal_density_two_exponentials, physical_syk_slot_cycle_exponential]
  let Z := physicalTFDNormSq (physicalThermalAmplitude (physicalSYKHamiltonian J Jhat g) β 0)
  let D := (Fintype.card (PhysicalSYKBasis n m) : ℂ)
  have hd : D ≠ 0 := by
    have h : 0 < Fintype.card (PhysicalSYKBasis n m) := Fintype.card_pos
    change (Fintype.card (PhysicalSYKBasis n m) : ℂ) ≠ 0
    exact_mod_cast h.ne'
  rw [← physical_thermal_amplitude_gibbs _ (physical_syk_hermitian J Jhat g) β 0]
  have hD : (Fintype.card (Fin (s+1) → PhysicalSYKBasis n m) : ℂ) = D^(s+1) := by
    simp [Fintype.card_pi, D]
  rw [hD]
  unfold physicalSYKNormalizedGibbs
  simp only [Complex.ofReal_div, Complex.ofReal_natCast]
  change ((Z : ℂ)⁻¹)^(s+1) * _ = _ / ((Z : ℂ) / D)^(s+1)
  rw [div_pow, ← div_mul_eq_div_div_swap, div_mul_cancel₀ _ (pow_ne_zero _ hd), inv_pow]
  ring

theorem physical_syk_slot_exponential_series {n m r : ℕ} (f h : Fin r → Fin r × Fin r)
    (J Jhat : ℝ) (g : physicalSYKLabels n m → ℝ) (z w : ℂ) :
    HasSum (fun p : Σ d, ReplicaDegreeWord r d =>
      replicaDegreeWordComplexWeight z w p.2 *
        (physicalSYKSlotWord (fun i => (replicaDegreeWordSlots f h p.2 i).1)
          (fun i => (replicaDegreeWordSlots f h p.2 i).2) J Jhat g).trace)
      (physicalSYKSlotExponential f h J Jhat g z w) := by
  let F (a : Fin r × Fin r) := physicalSYKWordField J Jhat g (.inr a)
  let T := (Matrix.traceLinearMap (n := Fin r → PhysicalSYKBasis n m) (α := ℂ) (R := ℂ)).toContinuousLinearMap
  have hg := (replica_ordered_exponential_words (fun i => F (f i)) (fun i => F (h i)) z w).mapL T
  have hl (p : Σ d, ReplicaDegreeWord r d) (i : Fin p.1) :
      (if (i : ℕ) < p.2.1 then F (f (p.2.2 i)) else F (h (p.2.2 i))) =
        ∑ u, physicalSYKCoefficients J Jhat g u •
          physicalSYKPlacedOperator ((replicaDegreeWordSlots f h p.2 i).1,
            (replicaDegreeWordSlots f h p.2 i).2,u) := by
    change (if (i : ℕ) < p.2.1 then F _ else F _) = _
    rw [← apply_ite F]
    rfl
  simpa only [T, LinearMap.coe_toContinuousLinearMap, Matrix.traceLinearMap_apply, map_smul,
    smul_eq_mul, hl, physicalSYKSlotExponential, physicalSYKSlotWord, F] using hg

theorem physical_syk_slot_exponential_continuous {n m r : ℕ} (f h : Fin r → Fin r × Fin r)
    (J Jhat : ℝ) :
    Continuous (fun p : (physicalSYKLabels n m → ℝ) × (ℂ × ℂ) =>
      physicalSYKSlotExponential f h J Jhat p.1 p.2.1 p.2.2) := by
  letI : NormedAlgebra ℚ (Matrix (Fin r → PhysicalSYKBasis n m) (Fin r → PhysicalSYKBasis n m) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  unfold physicalSYKSlotExponential physicalSYKWordField physicalSYKCoefficients Matrix.trace Matrix.diag
  fun_prop

theorem physical_gaussian_slot_exponential_continuous {r : ℕ} (b1 b2 bV : ℝ≥0)
    (f h : Fin r → Fin r × Fin r) :
    Continuous (fun p : ℂ × ℂ => physicalGaussianSlotExponential b1 b2 bV f h p.1 p.2) := by
  unfold physicalGaussianSlotExponential
  fun_prop

set_option maxHeartbeats 1500000 in
/-- The expected compact-time supremum of the source-specific raw
normalized trace error, with the original variance and overlap prices. -/
theorem physical_syk_slot_compact_comparison {n m r : ℕ} {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [Nonempty K] (hn : 0 < n) (hm : 0 < m)
    (f h : Fin r → Fin r × Fin r) (J Jhat Q : ℝ) (hQ : 0 ≤ Q)
    (hvariance : ∀ i : physicalSYKLabels n m, physicalSYKVariance J Jhat i ≤ Q)
    (z w : K → ℂ) (hz : Continuous z) (hw : Continuous w)
    (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hzX : ∀ t, ‖z t‖ ≤ X) (hwY : ∀ t, ‖w t‖ ≤ Y) :
    let μ := physicalSYKDraw n m
    let V := ∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b
    let P := 64 / ((2 * min n m : ℕ) : ℝ)
    let S := (r : ℝ)*(X+Y)
    let x := V*S^2/2
    let D := (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℂ)
    let C := physicalGaussianSlotExponential (physicalSYKFirstBankVariance n m J Jhat)
      (physicalSYKSecondBankVariance n m J Jhat) (physicalSYKCouplingBankVariance n m J Jhat) f h
    let err (g : physicalSYKLabels n m → ℝ) := ⨆ t : K,
      ‖physicalSYKSlotExponential f h J Jhat g (z t) (w t)/D - C (z t) (w t)‖
    Integrable err μ ∧ (∫ g, err g ∂μ) ≤
      P * ((x^2+x)*Real.exp x) + Real.sqrt (2*Q) * S * Real.exp (2*V*S^2) := by
  classical
  let μ := physicalSYKDraw n m
  let V := ∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b
  let P := 64 / ((2 * min n m : ℕ) : ℝ)
  let S := (r : ℝ)*(X+Y)
  let D := (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ)
  let I := Σ d, ReplicaDegreeWord r d
  let C := physicalGaussianSlotExponential (physicalSYKFirstBankVariance n m J Jhat)
    (physicalSYKSecondBankVariance n m J Jhat) (physicalSYKCouplingBankVariance n m J Jhat) f h
  let F (g : physicalSYKLabels n m → ℝ) (t : K) :=
    physicalSYKSlotExponential f h J Jhat g (z t) (w t) / (D : ℂ) - C (z t) (w t)
  let b (p : I) := physicalSYKSlotGaussianTrace (n := n) (m := m)
    (fun i => (replicaDegreeWordSlots f h p.2 i).1) (fun i => (replicaDegreeWordSlots f h p.2 i).2) J Jhat
  let A (p : I) (g : physicalSYKLabels n m → ℝ) :=
    ((physicalSYKSlotWord (fun i => (replicaDegreeWordSlots f h p.2 i).1)
      (fun i => (replicaDegreeWordSlots f h p.2 i).2) J Jhat g).trace - b p) / (D : ℂ)
  let W (p : I) := replicaDegreeWordWeight X Y p.2
  let e (p : I) := replicaMeanDegree V P p.1 + replicaFluctuationDegree V Q p.1
  have hD : 0 < D := by dsimp [D]; exact_mod_cast Fintype.card_pos
  have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have hV : 0 ≤ V := Finset.sum_nonneg fun b _ => (physicalSYKNonnegativeVariance J Jhat b).coe_nonneg
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hW (p : I) : 0 ≤ W p := by
    unfold W replicaDegreeWordWeight expTerm
    positivity
  have he (p : I) : 0 ≤ e p :=
    add_nonneg (replica_mean_degree_nonneg hV hP _) (replica_fluctuation_degree_nonneg _ _ _)
  have hweight (t : K) (p : I) : ‖replicaDegreeWordComplexWeight (z t) (w t) p.2‖ ≤ W p := by
    rw [replica_degree_word_weight_norm]
    unfold W replicaDegreeWordWeight expTerm
    gcongr <;> first | exact hzX t | exact hwY t
  have hA (p : I) : Integrable (A p) μ :=
    (physical_syk_slot_comparison_integrable _ _ J Jhat).div_const _
  have hE (p : I) : (∫ g, ‖A p g‖ ∂μ) ≤ e p := by
    simp only [A, norm_div, Complex.norm_real, Real.norm_of_nonneg hD.le]
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, ← div_eq_mul_inv]
    apply (div_le_iff₀ hD).2
    rw [mul_comm (e p)]
    exact physical_syk_slot_absolute_comparison hn hm _ _ J Jhat Q hQ hvariance
  have hsum (d : ℕ) : (∑' u : ReplicaDegreeWord r d, W ⟨d,u⟩ * e ⟨d,u⟩) =
      expTerm S d * (replicaMeanDegree V P d + replicaFluctuationDegree V Q d) := by
    rw [tsum_fintype]
    change (∑ u : ReplicaDegreeWord r d, replicaDegreeWordWeight X Y u *
      (replicaMeanDegree V P d + replicaFluctuationDegree V Q d)) = _
    rw [← Finset.sum_mul, replica_degree_word_weight_sum]
  have hprice := replica_degree_price_sum (P := P) hV hQ hS
  have hs : Summable (fun p => W p * e p) := by
    refine (summable_sigma_of_nonneg (fun p => mul_nonneg (hW p) (he p))).2 ⟨?_,?_⟩
    · exact fun d => (hasSum_fintype _).summable
    · simpa only [hsum] using hprice.1
  have hF (g : physicalSYKLabels n m → ℝ) (t : K) :
      HasSum (fun p : I => replicaDegreeWordComplexWeight (z t) (w t) p.2 * A p g) (F g t) := by
    have hphys := physical_syk_slot_exponential_series f h J Jhat g (z t) (w t)
    have hgauss := physical_gaussian_slot_integrated_series (n := n) (m := m) f h J Jhat (z t) (w t)
    dsimp only at hgauss
    rw [physical_gaussian_slot_exponential_eq] at hgauss
    change HasSum (fun p : I => replicaDegreeWordComplexWeight (z t) (w t) p.2 * b p)
      ((D : ℂ) * C (z t) (w t)) at hgauss
    have h' := (hphys.sub hgauss).mul_right (D : ℂ)⁻¹
    have hcoeff (x p q : ℂ) :
        (x*p-x*q)*(D : ℂ)⁻¹ = x*((p-q)/(D : ℂ)) := by
      rw [← mul_sub, div_eq_mul_inv, mul_assoc]
    have hval (p q : ℂ) :
        (p-(D : ℂ)*q)*(D : ℂ)⁻¹ = p/(D : ℂ)-q := by
      field_simp [hDc]
    simpa only [Pi.sub_apply,hcoeff,hval,A,F] using h'
  have hc : Continuous (fun p : (physicalSYKLabels n m → ℝ) × K => F p.1 p.2) := by
    have ht : Continuous (fun p : (physicalSYKLabels n m → ℝ) × K => (z p.2,w p.2)) :=
      (hz.comp continuous_snd).prodMk (hw.comp continuous_snd)
    have ht' : Continuous (fun p : (physicalSYKLabels n m → ℝ) × K => (p.1,(z p.2,w p.2))) :=
      continuous_fst.prodMk ht
    have hraw := (physical_syk_slot_exponential_continuous (n := n) (m := m) (r := r) f h J Jhat).comp ht'
    have hcomp := (physical_gaussian_slot_exponential_continuous (physicalSYKFirstBankVariance n m J Jhat)
        (physicalSYKSecondBankVariance n m J Jhat) (physicalSYKCouplingBankVariance n m J Jhat) f h).comp ht
    have hd := (hraw.div_const (D : ℂ)).sub hcomp
    simpa only [Function.comp_apply, F, C] using hd
  have hm' : Measurable (fun g => ⨆ t, ‖F g t‖) := by
    apply LowerSemicontinuous.measurable
    refine lowerSemicontinuous_ciSup (fun g => ?_) (fun t => ?_)
    · exact (isCompact_range (hc.norm.comp (continuous_const.prodMk continuous_id))).bddAbove
    · exact (hc.norm.comp (continuous_id.prodMk continuous_const)).lowerSemicontinuous
  have hI := replica_integral_sup_series_bound μ F A
    (fun t p => replicaDegreeWordComplexWeight (z t) (w t) p.2) W e hW he hweight hA hE hs hF hm'
  refine ⟨hI.1, hI.2.trans ?_⟩
  rw [hs.tsum_sigma' (fun d => (hasSum_fintype _).summable)]
  simp_rw [hsum]
  exact hprice.2

#print axioms physical_syk_slot_exponential_series
#print axioms physical_syk_slot_cycle_exponential
#print axioms physical_syk_normalized_gibbs_ge_one
#print axioms physical_syk_slot_normalized_gibbs_power
#print axioms physical_syk_normalized_cycle_ratio
#print axioms physical_syk_slot_compact_comparison

end SixBirdsBH.Replica
