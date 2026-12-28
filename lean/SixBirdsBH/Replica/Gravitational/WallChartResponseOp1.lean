import SixBirdsBH.Replica.Gravitational.WallChartResponseDeriv

/-!
# M4B.3 Derivative Operator — Part 1: 1D Paired Schur Calculus, `k = 6` Reversal Symmetry, `E_fast` Reduction, and `I` / `OddA` / `OddB` Bounds

Builds the zero-`h`-loss 1D paired-coordinate `q`-Hermite Schur calculus and discharges the
`E_fast` reductions (`nCell/D → wtPM_pos`, flat-`κ₂`, and `u = v` diagonal restoration) plus the
exact `H^s → H^s` bounds on the `I`, `OddA`, and `OddB` operator blocks of `modelDerivOp`:

1. **Section 1 (1D Paired-Coordinate `q`-Hermite Schur Calculus):**
   - `quadQH_eq_sum_tripleQH`: exact finite identity
     `∑_{r ≤ m+n} tripleQH m n r * tripleQH l r k = ∑_{r ≤ l+k} tripleQH l k r * tripleQH r m n`,
   - `wtPM_pos_sum_old_eq`: exact marginal identity `∑_α wtPM_pos(α, a) = (1 - exp(-τ)) * J⁻¹`,
   - `pmPairKernel`: exact 1D paired Poisson-Mehler kernel `∑_{r ≤ m+n} tripleQH m n r * pmCellCoeff α l r`,
   - `pmPairKernel_weighted_schur`: zero-`h`-loss weighted Schur bound `≤ C * (l+1)^{s+4} * θ^{-(s+4)} * J₀⁻¹`,
   - `pmPairKernel_dot1_sub_native_weighted_schur`: zero-`h`-loss weighted Schur bound on
     `∑_α pmPairKernel α l m n * avg_α e_q - exp(-θ q) * ∫ e_l e_q e_m e_n dμ` (`O(θ^{-(s+6)} (d₀² + τ⁻¹))`),
   - `pmPairKernel_dot2_sub_native_weighted_schur`: zero-`h`-loss weighted Schur bound on the
     shared-endpoint contraction `∑_α pmPairKernel α l m n * avg_α e_{q₁} * avg_α e_{q₂} - ∑_k exp(-θ k) tripleQH k q₁ q₂ ∫ e_l e_k e_m e_n dμ`
     (`O(θ^{-(s+7)} (d₀ + τ⁻¹))` via `cellProbAvg_triple_sub_tripleQH_le`, Kill Criterion #4),
   - `pmPairKernel_sub_act_abs_le`: `O(d_fine)` fine-grid discretization bound.
2. **Section 2 (`normCumulantArray_herm_rev_three/six` & `E_fast` Reduction):**
   - `normCumulantArray_herm_rev_three` and `normCumulantArray_herm_rev_six`,
   - `op_hsNorm_le_of_entry_bound`: universal finite-head `E_fast` operator norm helper,
   - `modelDerivForm_sub_sixTermsAll_wtPM_hs_le`: reduces `opOfBilinRaw modelDerivForm` to the
     all-`(u, v)` six-term operator on `wtPM_pos` at pure `E_fast` cost
     `O((h+1)^P (1 + ε₃² + ε₄² + ε₆) (δ_PM + n₀⁻² + J⁻¹))`.
3. **Section 3 (Zero-`h`-Loss `H^s → H^s` Bounds on `I`, `OddA`, and `OddB`):**
   - `sixTerms_I_sub_native_hs_le`,
   - `sixTerms_OddA_hs_le` and `sixTerms_OddB_hs_le` via `tensor_hs_op_bound s h (Equiv.swap 1 2)`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory Polynomial.Chebyshev
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsQGGR
open SixBirdsBH.Replica
open SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Replica.Gravitational.Pinch
open SixBirdsBH.Replica.Gravitational.SourceLimit
open SixBirdsBH.Replica.Gravitational.SoftClock
open SixBirdsBH.Replica.Gravitational.TwinRecord
open SixBirdsBH.Replica.Gravitational.HardRecord
open SixBirdsBH.Replica.Gravitational.MarkedLimit
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open SixBirdsBH.Closure.Approximate.MeckesConcentration
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

set_option maxHeartbeats 1600000

/-! ### Section 1: 1D Paired-Coordinate `q`-Hermite Schur Calculus -/

section PairedSchur1D

/-- Exact 4-fold `q`-Hermite integral identity:
`∑_{r ≤ m + n} tripleQH m n r * tripleQH l r k = ∑_{r ≤ l + k} tripleQH l k r * tripleQH r m n`
(both sides equal `∫ e_l e_k e_m e_n dμ`). -/
theorem quadQH_eq_sum_tripleQH {lam : ℝ} (hl : 0 < lam) (l k m n : ℕ) :
    (∑ r ∈ Finset.range (m + n + 1), tripleQH hl m n r * tripleQH hl l r k) =
      ∑ r ∈ Finset.range (l + k + 1), tripleQH hl l k r * tripleQH hl r m n := by
  let μ : Measure ℝ := qLaw hl
  have h1 : (∑ r ∈ Finset.range (m + n + 1), tripleQH hl m n r * tripleQH hl l r k) =
      ∫ x, orthoQHermite lam l x * orthoQHermite lam k x *
        orthoQHermite lam m x * orthoQHermite lam n x ∂μ := by
    have hmul : ∀ r : ℕ, tripleQH hl m n r * tripleQH hl l r k =
        ∫ x, tripleQH hl m n r * (orthoQHermite lam l x * orthoQHermite lam r x * orthoQHermite lam k x) ∂μ :=
      fun r => by unfold tripleQH; rw [integral_const_mul]
    simp_rw [hmul]
    rw [← MeasureTheory.integral_finset_sum]
    · refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x hx => ?_)
      have hmn := orthoQHermite_mul_eq_sum hl m n hx
      calc ∑ r ∈ Finset.range (m + n + 1),
              tripleQH hl m n r * (orthoQHermite lam l x * orthoQHermite lam r x * orthoQHermite lam k x)
          = (orthoQHermite lam l x * orthoQHermite lam k x) *
              ∑ r ∈ Finset.range (m + n + 1), tripleQH hl m n r * orthoQHermite lam r x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        _ = (orthoQHermite lam l x * orthoQHermite lam k x) * (orthoQHermite lam m x * orthoQHermite lam n x) := by
            rw [← hmn]
        _ = orthoQHermite lam l x * orthoQHermite lam k x * orthoQHermite lam m x * orthoQHermite lam n x := by ring
    · intro r _
      exact qLaw_integrable_of_continuousOn hl
        (continuousOn_const.mul (((orthoQHermite_continuous lam l).continuousOn.mul
          (orthoQHermite_continuous lam r).continuousOn).mul (orthoQHermite_continuous lam k).continuousOn))
  have h2 : (∑ r ∈ Finset.range (l + k + 1), tripleQH hl l k r * tripleQH hl r m n) =
      ∫ x, orthoQHermite lam l x * orthoQHermite lam k x *
        orthoQHermite lam m x * orthoQHermite lam n x ∂μ := by
    have hmul : ∀ r : ℕ, tripleQH hl l k r * tripleQH hl r m n =
        ∫ x, tripleQH hl l k r * (orthoQHermite lam r x * orthoQHermite lam m x * orthoQHermite lam n x) ∂μ :=
      fun r => by unfold tripleQH; rw [integral_const_mul]
    simp_rw [hmul]
    rw [← MeasureTheory.integral_finset_sum]
    · refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x hx => ?_)
      have hlk := orthoQHermite_mul_eq_sum hl l k hx
      calc ∑ r ∈ Finset.range (l + k + 1),
              tripleQH hl l k r * (orthoQHermite lam r x * orthoQHermite lam m x * orthoQHermite lam n x)
          = (∑ r ∈ Finset.range (l + k + 1), tripleQH hl l k r * orthoQHermite lam r x) *
              (orthoQHermite lam m x * orthoQHermite lam n x) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
        _ = (orthoQHermite lam l x * orthoQHermite lam k x) * (orthoQHermite lam m x * orthoQHermite lam n x) := by
            rw [← hlk]
        _ = orthoQHermite lam l x * orthoQHermite lam k x * orthoQHermite lam m x * orthoQHermite lam n x := by ring
    · intro r _
      exact qLaw_integrable_of_continuousOn hl
        (continuousOn_const.mul (((orthoQHermite_continuous lam r).continuousOn.mul
          (orthoQHermite_continuous lam m).continuousOn).mul (orthoQHermite_continuous lam n).continuousOn))
  rw [h1, h2]

/-- Exact 4-fold `q`-Hermite integral `∫ e_l e_k e_m e_n dμ` written as a finite sum. -/
def quadQH {lam : ℝ} (hl : 0 < lam) (l k m n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (l + k + 1), tripleQH hl l k r * tripleQH hl r m n

theorem quadQH_eq_integral {lam : ℝ} (hl : 0 < lam) (l k m n : ℕ) :
    quadQH hl l k m n =
      ∫ x, orthoQHermite lam l x * orthoQHermite lam k x *
        orthoQHermite lam m x * orthoQHermite lam n x ∂(qLaw hl : Measure ℝ) := by
  let μ : Measure ℝ := qLaw hl
  unfold quadQH
  have hmul : ∀ r : ℕ, tripleQH hl l k r * tripleQH hl r m n =
      ∫ x, tripleQH hl l k r * (orthoQHermite lam r x * orthoQHermite lam m x * orthoQHermite lam n x) ∂μ :=
    fun r => by unfold tripleQH; rw [integral_const_mul]
  simp_rw [hmul]
  rw [← MeasureTheory.integral_finset_sum]
  · refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x hx => ?_)
    have hlk := orthoQHermite_mul_eq_sum hl l k hx
    calc ∑ r ∈ Finset.range (l + k + 1),
            tripleQH hl l k r * (orthoQHermite lam r x * orthoQHermite lam m x * orthoQHermite lam n x)
        = (∑ r ∈ Finset.range (l + k + 1), tripleQH hl l k r * orthoQHermite lam r x) *
            (orthoQHermite lam m x * orthoQHermite lam n x) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = (orthoQHermite lam l x * orthoQHermite lam k x) * (orthoQHermite lam m x * orthoQHermite lam n x) := by
          rw [← hlk]
      _ = orthoQHermite lam l x * orthoQHermite lam k x * orthoQHermite lam m x * orthoQHermite lam n x := by ring
  · intro r _
    exact qLaw_integrable_of_continuousOn hl
      (continuousOn_const.mul (((orthoQHermite_continuous lam r).continuousOn.mul
        (orthoQHermite_continuous lam m).continuousOn).mul (orthoQHermite_continuous lam n).continuousOn))

/-- Exact old-cell marginal of `wtPM_pos`:
`∑ α : Fin J₀, wtPM_pos hl hJ₀ hJ τ b (α, a) = (1 - exp(-τ)) * J⁻¹`. -/
theorem wtPM_pos_sum_old_eq {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ} (hτ : 0 ≤ τ) (hb : 0 < b) (a : Fin J) :
    (∑ α : Fin J₀, wtPM_pos hl hJ₀ hJ τ b (α, a)) = (1 - Real.exp (-τ)) * (J : ℝ)⁻¹ := by
  let μ : Measure ℝ := qLaw hl
  haveI : NoAtoms μ := qLaw_noAtoms hl
  let r (m : ℕ) : ℝ := Real.exp (-(((m + 1 : ℕ) : ℝ) * b))
  have hr0 : ∀ m, 0 ≤ r m := fun m => (Real.exp_pos _).le
  have hr1 : ∀ m, r m < 1 := fun m => Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (by positivity) hb))
  have hcell_int_le : ∀ (m : ℕ) (α : Fin J₀),
      0 ≤ (∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a, mehlerKernel lam (r m) x y ∂μ ∂μ) ∧
      (∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a, mehlerKernel lam (r m) x y ∂μ ∂μ) ≤ (J₀ : ℝ)⁻¹ :=
    fun m α => by
      have hcont := mehlerKernel_continuousOn hl (hr0 m) (hr1 m)
      have hco := mehlerKernel_mul_setIntegral_continuousOn hl (hr0 m) (hr1 m) measurableSet_Ioc
        (coarseCellSet_subset_Icc hl hJ a) (g := fun _ => (1 : ℝ)) continuousOn_const
      simp only [mul_one] at hco
      constructor
      · exact setIntegral_nonneg measurableSet_Ioc fun x hx =>
          setIntegral_nonneg measurableSet_Ioc fun y hy =>
            (mehlerKernel_pos_Icc hl (hr0 m) (hr1 m) (coarseCellSet_subset_Icc hl hJ₀ α hx)
              (coarseCellSet_subset_Icc hl hJ a hy)).le
      · calc _ ≤ ∫ x in coarseCellSet hl hJ₀ α, (1 : ℝ) ∂μ := by
              refine setIntegral_mono_on ((hco.integrableOn_compact isCompact_Icc).mono_set
                (coarseCellSet_subset_Icc hl hJ₀ α)) (integrableOn_const (by simp)) measurableSet_Ioc fun x hx => ?_
              have h1 : (∫ y, mehlerKernel lam (r m) x y ∂μ) = 1 := by
                simpa [orthoQHermite_zero] using orthoQHermite_mehler_eigen hl (hr0 m) (hr1 m) 0
                  (coarseCellSet_subset_Icc hl hJ₀ α hx)
              rw [← h1]
              exact setIntegral_le_integral
                (qLaw_integrable_of_continuousOn hl
                  (hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy =>
                    ⟨coarseCellSet_subset_Icc hl hJ₀ α hx, hy⟩))
                ((qLaw_ae_mem_Icc hl).mono fun y hy =>
                  (mehlerKernel_pos_Icc hl (hr0 m) (hr1 m) (coarseCellSet_subset_Icc hl hJ₀ α hx) hy).le)
          _ = (J₀ : ℝ)⁻¹ := by
              have h1 : (∫ x in coarseCellSet hl hJ₀ α, (1 : ℝ) ∂μ) = ∫ x, coarseCellInd hl hJ₀ α x ∂μ := by
                unfold coarseCellInd coarseCellSet
                rw [MeasureTheory.integral_indicator measurableSet_Ioc]
              rw [h1]; exact integral_coarseCellInd hl hJ₀ α
  have hsum_α : ∀ α : Fin J₀, Summable (fun m : ℕ => poissonWeight τ (m + 1) *
      ∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a, mehlerKernel lam (r m) x y ∂μ ∂μ) := fun α => by
    refine (((poissonWeight_summable τ).comp_injective Nat.succ_injective).mul_right (J₀ : ℝ)⁻¹).of_norm_bounded fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonWeight_nonneg hτ _), abs_of_nonneg (hcell_int_le m α).1]
    exact mul_le_mul_of_nonneg_left (hcell_int_le m α).2 (poissonWeight_nonneg hτ _)
  have hpart_J0 : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
      (∑ α : Fin J₀, ∫ x in coarseCellSet hl hJ₀ α, f x ∂μ) = ∫ x, f x ∂μ := fun f hf => by
    have hdisj : (↑(Finset.univ : Finset (Fin J₀)) : Set (Fin J₀)).PairwiseDisjoint (coarseCellSet hl hJ₀) :=
      fun α _ β _ hne => coarseCellSet_disjoint hl hJ₀ hne
    have hbiU : (∫ x in ⋃ α ∈ (Finset.univ : Finset (Fin J₀)), coarseCellSet hl hJ₀ α, f x ∂μ) =
        ∑ α : Fin J₀, ∫ x in coarseCellSet hl hJ₀ α, f x ∂μ :=
      MeasureTheory.integral_biUnion_finset (μ := μ) Finset.univ
        (fun _ _ => measurableSet_Ioc) hdisj
        (fun α _ => (hf.integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ₀ α))
    rw [← hbiU]
    have hunion : (⋃ α ∈ (Finset.univ : Finset (Fin J₀)), coarseCellSet hl hJ₀ α) =
        Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam) := by
      ext x; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
      constructor
      · rintro ⟨α, hα⟩
        exact ⟨(coarseEndpoint_mem hl hJ₀ α.val α.isLt.le).1.trans_lt hα.1,
               hα.2.trans (coarseEndpoint_mem hl hJ₀ (α.val + 1) α.isLt).2⟩
      · intro hx; exact exists_mem_coarseCellSet_of_mem_Ioc hl hJ₀ hx
    rw [hunion]
    exact MeasureTheory.setIntegral_eq_integral_of_ae_compl_eq_zero
      ((qLaw_ae_mem_Ioc hl).mono fun y hy hnot => (hnot hy).elim)
  have hm_sum : ∀ m : ℕ,
      (∑ α : Fin J₀, ∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a, mehlerKernel lam (r m) x y ∂μ ∂μ) =
        (J : ℝ)⁻¹ := fun m => by
    have hco : ContinuousOn (fun x => ∫ y in coarseCellSet hl hJ a, mehlerKernel lam (r m) x y ∂μ)
        (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
      simpa only [mul_one] using mehlerKernel_mul_setIntegral_continuousOn hl (hr0 m) (hr1 m) measurableSet_Ioc
        (coarseCellSet_subset_Icc hl hJ a) (g := fun _ => (1 : ℝ)) continuousOn_const
    rw [hpart_J0 _ hco]
    have hcont := mehlerKernel_continuousOn hl (hr0 m) (hr1 m)
    -- Swap `∫ x` and `∫ y in coarseCellSet a` via Fubini on `μ.prod (μ.restrict (coarseCellSet a))`:
    have hint_prod : Integrable (fun p : ℝ × ℝ => mehlerKernel lam (r m) p.1 p.2)
        (μ.prod (μ.restrict (coarseCellSet hl hJ a))) := by
      let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => mehlerKernel lam (r m) p.1 p.2)
          (μ.prod (μ.restrict (coarseCellSet hl hJ a))) := by
        have hres : (μ.prod (μ.restrict (coarseCellSet hl hJ a))).restrict (I ×ˢ I) =
            μ.prod (μ.restrict (coarseCellSet hl hJ a)) := by
          refine Measure.restrict_eq_self_of_ae_mem ?_
          have h1 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ.restrict (coarseCellSet hl hJ a))).ae
            (qLaw_ae_mem_Icc hl)
          have h2 : ∀ᵐ y ∂(μ.restrict (coarseCellSet hl hJ a)), y ∈ I :=
            ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => coarseCellSet_subset_Icc hl hJ a hy
          have h2' := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ.restrict (coarseCellSet hl hJ a))).ae h2
          filter_upwards [h1, h2'] with p hp1 hp2; exact ⟨hp1, hp2⟩
        rw [← hres]; exact hcont.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
      refine (integrable_const M).mono' hmeas ?_
      have h1 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ.restrict (coarseCellSet hl hJ a))).ae
        (qLaw_ae_mem_Icc hl)
      have h2 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ.restrict (coarseCellSet hl hJ a))).ae
        (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => coarseCellSet_subset_Icc hl hJ a hy)
      filter_upwards [h1, h2] with p hp1 hp2; exact hM p ⟨hp1, hp2⟩
    rw [MeasureTheory.integral_integral_swap hint_prod]
    have h1 : (∫ y in coarseCellSet hl hJ a, ∫ x, mehlerKernel lam (r m) x y ∂μ ∂μ) =
        ∫ y in coarseCellSet hl hJ a, (1 : ℝ) ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      have hsym : (fun x => mehlerKernel lam (r m) x y) = fun x => mehlerKernel lam (r m) y x :=
        funext fun x => mehlerKernel_symm lam (r m) x y
      rw [hsym]
      simpa [orthoQHermite_zero] using orthoQHermite_mehler_eigen hl (hr0 m) (hr1 m) 0
        (coarseCellSet_subset_Icc hl hJ a hy)
    rw [h1]
    have h2 : (∫ _y in coarseCellSet hl hJ a, (1 : ℝ) ∂μ) = ∫ y, coarseCellInd hl hJ a y ∂μ := by
      unfold coarseCellInd coarseCellSet
      rw [MeasureTheory.integral_indicator measurableSet_Ioc]
    rw [h2]; exact integral_coarseCellInd hl hJ a
  unfold wtPM_pos
  rw [← Summable.tsum_finsetSum fun α _ => hsum_α α]
  have hrew : (fun m : ℕ => ∑ α : Fin J₀, poissonWeight τ (m + 1) *
        ∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a, mehlerKernel lam (r m) x y ∂μ ∂μ) =
      fun m => poissonWeight τ (m + 1) * (J : ℝ)⁻¹ := funext fun m => by
    rw [← Finset.mul_sum, hm_sum m]
  rw [hrew, tsum_mul_right]
  have h1 := (poissonWeight_summable τ).tsum_eq_zero_add
  rw [poissonWeight_tsum] at h1
  have h0 : poissonWeight τ 0 = Real.exp (-τ) := by simp [poissonWeight]
  rw [h0] at h1
  have hsub : (∑' m : ℕ, poissonWeight τ (m + 1)) = 1 - Real.exp (-τ) := by linarith
  rw [hsub]

theorem wtPM_pos_le_inv_J {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ} (hτ : 0 ≤ τ) (hb : 0 < b) (u : Fin J₀ × Fin J) :
    wtPM_pos hl hJ₀ hJ τ b u ≤ (J : ℝ)⁻¹ := by
  have hle := Finset.single_le_sum
    (f := fun α : Fin J₀ => wtPM_pos hl hJ₀ hJ τ b (α, u.2))
    (fun α _ => wtPM_pos_nonneg hl hJ₀ hJ hτ hb (α, u.2)) (Finset.mem_univ u.1)
  rw [wtPM_pos_sum_old_eq hl hJ₀ hJ hτ hb u.2] at hle
  have h1 : 1 - Real.exp (-τ) ≤ 1 := by linarith [Real.exp_pos (-τ)]
  exact hle.trans (mul_le_of_le_one_left (by positivity) h1)

/-- Exact 1D paired Poisson-Mehler kernel for fixed coarse cell `α` and mode `l`:
`pmPairKernel α l m n = ∑_{r ≤ m + n} tripleQH m n r * pmCellCoeff α l r`. -/
def pmPairKernel {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (τ b : ℝ)
    (α : Fin J₀) (l m n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (m + n + 1), tripleQH hl m n r * pmCellCoeff hl hJ₀ τ b α l r

/-- Exact 1D paired native kernel `exp(-θ * q) * quadQH hl l q m n`. -/
def nativePairKernel {lam : ℝ} (hl : 0 < lam) (θ : ℝ) (l q m n : ℕ) : ℝ :=
  Real.exp (-θ * (q : ℝ)) * quadQH hl l q m n

/-- Exact 1D shared-endpoint native kernel `∑_{k ≤ q₁ + q₂} exp(-θ * k) * tripleQH k q₁ q₂ * quadQH l k m n`
(the exact `P_θ` action AFTER multiplying `e_{q₁}` and `e_{q₂}` at a shared old endpoint!). -/
def nativeSharedPairKernel {lam : ℝ} (hl : 0 < lam) (θ : ℝ) (l q₁ q₂ m n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (q₁ + q₂ + 1), Real.exp (-θ * (k : ℝ)) * tripleQH hl k q₁ q₂ * quadQH hl l k m n

/-- Exact `O(d_fine)` fine-grid discretization bound for `pmPairKernel`. -/
theorem pmPairKernel_sub_act_abs_le {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ} (hτ : 0 ≤ τ) (hb : 0 < b)
    (α : Fin J₀) (l m n : ℕ) :
    |∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
        orthoQHermite lam l (newCellRep hl hJ a) *
        orthoQHermite lam m (newCellRep hl hJ a) *
        orthoQHermite lam n (newCellRep hl hJ a) -
      pmPairKernel hl hJ₀ τ b α l m n| ≤
      (qHermiteConst lam) ^ 2 * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ *
        ((l : ℝ) + 1) ^ 5 * ((m : ℝ) + 1) ^ 6 * ((n : ℝ) + 1) ^ 5 *
        coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hd : 0 ≤ coarseMeshDiam hl hJ := coarseMeshDiam_nonneg hl hJ
  have hJ₀r : (0 : ℝ) < J₀ := Nat.cast_pos.mpr hJ₀
  let C_lip : ℝ := (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹
  have hClip : 0 < C_lip := by dsimp only [C_lip]; positivity
  have hrew : (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
        orthoQHermite lam l (newCellRep hl hJ a) *
        orthoQHermite lam m (newCellRep hl hJ a) *
        orthoQHermite lam n (newCellRep hl hJ a)) =
      ∑ r ∈ Finset.range (m + n + 1), tripleQH hl m n r *
        ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
          orthoQHermite lam l (newCellRep hl hJ a) * orthoQHermite lam r (newCellRep hl hJ a) := by
    have h1 : ∀ a : Fin J,
        wtPM_pos hl hJ₀ hJ τ b (α, a) * orthoQHermite lam l (newCellRep hl hJ a) *
          orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam n (newCellRep hl hJ a) =
        ∑ r ∈ Finset.range (m + n + 1), tripleQH hl m n r *
          (wtPM_pos hl hJ₀ hJ τ b (α, a) * orthoQHermite lam l (newCellRep hl hJ a) *
            orthoQHermite lam r (newCellRep hl hJ a)) := fun a => by
      have hmn := orthoQHermite_mul_eq_sum hl m n (newCellRep_mem hl hJ a)
      calc _ = (wtPM_pos hl hJ₀ hJ τ b (α, a) * orthoQHermite lam l (newCellRep hl hJ a)) *
              (orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam n (newCellRep hl hJ a)) := by ring
        _ = (wtPM_pos hl hJ₀ hJ τ b (α, a) * orthoQHermite lam l (newCellRep hl hJ a)) *
              ∑ r ∈ Finset.range (m + n + 1), tripleQH hl m n r * orthoQHermite lam r (newCellRep hl hJ a) := by rw [hmn]
        _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
  rw [hrew]; unfold pmPairKernel; rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ r ∈ Finset.range (m + n + 1),
        |tripleQH hl m n r * (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
            orthoQHermite lam l (newCellRep hl hJ a) * orthoQHermite lam r (newCellRep hl hJ a)) -
         tripleQH hl m n r * pmCellCoeff hl hJ₀ τ b α l r|
      ≤ ∑ _r ∈ Finset.range (m + n + 1),
          ((qHermiteConst lam) ^ 2 * C_lip * ((l : ℝ) + 1) ^ 5 * ((m : ℝ) + 1) ^ 5 * ((n : ℝ) + 1) ^ 4 *
            coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [← mul_sub, abs_mul]
        have hrle : r ≤ m + n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hrprod : ((r : ℝ) + 1) ≤ ((m : ℝ) + 1) * ((n : ℝ) + 1) := by
          have h1 : (r : ℝ) ≤ (m : ℝ) + (n : ℝ) := by exact_mod_cast hrle
          nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
        have hr4 : ((r : ℝ) + 1) ^ 4 ≤ ((m : ℝ) + 1) ^ 4 * ((n : ℝ) + 1) ^ 4 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hrprod 4
        have h1 := tripleQH_abs_le hl m n r
        have h2 := sum_wtPM_pos_mul_e_mul_e_sub_pmCellCoeff_le hl hJ₀ hJ hτ hb α l r
        calc |tripleQH hl m n r| * |_|
            ≤ (qHermiteConst lam * ((m : ℝ) + 1)) *
                (qHermiteConst lam * C_lip * ((l : ℝ) + 1) ^ 5 * ((r : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ ≤ (qHermiteConst lam * ((m : ℝ) + 1)) *
                (qHermiteConst lam * C_lip * ((l : ℝ) + 1) ^ 5 * (((m : ℝ) + 1) ^ 4 * ((n : ℝ) + 1) ^ 4) *
                  coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) := by
              gcongr
          _ = (qHermiteConst lam) ^ 2 * C_lip * ((l : ℝ) + 1) ^ 5 * ((m : ℝ) + 1) ^ 5 * ((n : ℝ) + 1) ^ 4 *
                coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ := by ring
    _ = ((m + n + 1 : ℕ) : ℝ) * ((qHermiteConst lam) ^ 2 * C_lip * ((l : ℝ) + 1) ^ 5 *
          ((m : ℝ) + 1) ^ 5 * ((n : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (((m : ℝ) + 1) * ((n : ℝ) + 1)) * ((qHermiteConst lam) ^ 2 * C_lip * ((l : ℝ) + 1) ^ 5 *
          ((m : ℝ) + 1) ^ 5 * ((n : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
    _ = (qHermiteConst lam) ^ 2 * C_lip * ((l : ℝ) + 1) ^ 5 * ((m : ℝ) + 1) ^ 6 * ((n : ℝ) + 1) ^ 5 *
          coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ := by ring

/-- **General Zero-`h`-Loss Paired-Coordinate Weighted Schur Lemma:**
if `w : ℕ → ℝ` satisfies `Summable (fun k => (k + 1)^(s + 2) * |w k|)` with `∑'_k (k+1)^(s+2) * |w k| ≤ M`,
then the paired-mode kernel `K m n = ∑'_k w k * quadQH hl l k m n` satisfies the 1D `H^s → H^s`
weighted Schur row & column bounds `≤ 4 * B_q^2 * (l + 1)^(s + 4) * M` (ZERO `h` dependence!). -/
theorem mul_mode_pair_1d_weighted_schur {lam : ℝ} (hl : 0 < lam) (s h l : ℕ) (w : ℕ → ℝ) {M : ℝ}
    (hw_sum : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (s + 2) * |w k|))
    (hM : (∑' k : ℕ, ((k : ℝ) + 1) ^ (s + 2) * |w k|) ≤ M) :
    let K (m n : ℕ) : ℂ := ((∑' k : ℕ, w k * quadQH hl l k m n : ℝ) : ℂ)
    (∀ j : Fin (h + 1),
      ∑ m : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖ ≤
        4 * (qHermiteConst lam) ^ 2 * ((l : ℝ) + 1) ^ (s + 4) * M) ∧
    (∀ m : Fin (h + 1),
      ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖ ≤
        4 * (qHermiteConst lam) ^ 2 * ((l : ℝ) + 1) ^ (s + 4) * M) := by
  intro K
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  -- Define `c r = ∑'_k w k * tripleQH hl l k r`; note for fixed `r`, only `|k - r| ≤ l` is nonzero!
  let c (r : ℕ) : ℂ := ((∑' k : ℕ, w k * tripleQH hl l k r : ℝ) : ℂ)
  have hc_fin : ∀ r : ℕ, (∑' k : ℕ, w k * tripleQH hl l k r) =
      ∑ k ∈ Finset.range (l + r + 1), w k * tripleQH hl l k r := fun r => by
    refine tsum_eq_sum fun k hk => ?_
    have hlt : l + r < k := by simpa [Finset.mem_range] using hk
    have hgt : l < Int.natAbs ((k : ℤ) - (r : ℤ)) := by omega
    rw [tripleQH_zero_of_gt hl hgt, mul_zero]
  have hK_eq : ∀ m n : ℕ, K m n = ∑' r : ℕ, c r * ((tripleQH hl r m n : ℝ) : ℂ) := fun m n => by
    dsimp only [K, c]
    have hK_fin : (∑' k : ℕ, w k * quadQH hl l k m n) =
        ∑ k ∈ Finset.range (l + m + n + 1), w k * quadQH hl l k m n := by
      refine tsum_eq_sum fun k hk => ?_
      have hlt : l + m + n < k := by simpa [Finset.mem_range] using hk
      have hz : quadQH hl l k m n = 0 := by
        unfold quadQH; refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hkr : Int.natAbs ((k : ℤ) - (r : ℤ)) ≤ l
        · have hrm : r > m + n := by omega
          have hgt : m < Int.natAbs ((r : ℤ) - (n : ℤ)) := by omega
          have : tripleQH hl r m n = 0 := by
            rw [tripleQH_comm12 hl r m n, tripleQH_zero_of_gt hl (by omega)]
          rw [this, mul_zero]
        · rw [tripleQH_zero_of_gt hl (not_le.mp hkr), zero_mul]
      rw [hz, mul_zero]
    have hr_fin : (∑' r : ℕ, ((∑' k : ℕ, w k * tripleQH hl l k r : ℝ) : ℂ) * ((tripleQH hl r m n : ℝ) : ℂ)) =
        ∑ r ∈ Finset.range (m + n + 1),
          ((∑' k : ℕ, w k * tripleQH hl l k r : ℝ) : ℂ) * ((tripleQH hl r m n : ℝ) : ℂ) := by
      refine tsum_eq_sum fun r hr => ?_
      have hlt : m + n < r := by simpa [Finset.mem_range] using hr
      have : tripleQH hl r m n = 0 := by
        rw [tripleQH_comm12 hl r m n, tripleQH_zero_of_gt hl (by omega)]
      rw [this, Complex.ofReal_zero, mul_zero]
    rw [hK_fin, hr_fin]
    have hreal : (∑ k ∈ Finset.range (l + m + n + 1), w k * quadQH hl l k m n) =
        ∑ r ∈ Finset.range (m + n + 1), (∑' k : ℕ, w k * tripleQH hl l k r) * tripleQH hl r m n := by
      simp_rw [hc_fin, Finset.sum_mul]
      have hsub : ∀ r ∈ Finset.range (m + n + 1),
          (∑ k ∈ Finset.range (l + r + 1), w k * tripleQH hl l k r * tripleQH hl r m n) =
          ∑ k ∈ Finset.range (l + m + n + 1), w k * tripleQH hl l k r * tripleQH hl r m n := fun r hr => by
        refine Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hr; omega)) fun k _ hk => ?_
        have hlt : l + r < k := by simpa [Finset.mem_range] using hk
        rw [tripleQH_zero_of_gt hl (by omega), mul_zero, zero_mul]
      rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold quadQH; rw [Finset.mul_sum]
      have hsub2 : ∀ r, r ∈ Finset.range (l + k + 1) → r ∉ Finset.range (m + n + 1) →
          w k * (tripleQH hl l k r * tripleQH hl r m n) = 0 := fun r _ hr => by
        have hlt : m + n < r := by simpa [Finset.mem_range] using hr
        have : tripleQH hl r m n = 0 := by
          rw [tripleQH_comm12 hl r m n, tripleQH_zero_of_gt hl (by omega)]
        rw [this, mul_zero, mul_zero]
      have hsub3 : ∀ r, r ∈ Finset.range (m + n + 1) → r ∉ Finset.range (l + k + 1) →
          w k * (tripleQH hl l k r * tripleQH hl r m n) = 0 := fun r _ hr => by
        have hlt : l + k < r := by simpa [Finset.mem_range] using hr
        rw [tripleQH_zero_of_gt hl (by omega), zero_mul, mul_zero]
      have hlhs_m : (∑ r ∈ Finset.range (l + k + 1), w k * (tripleQH hl l k r * tripleQH hl r m n)) =
          ∑ r ∈ Finset.range (max (l + k + 1) (m + n + 1)), w k * (tripleQH hl l k r * tripleQH hl r m n) :=
        Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun r _ hr => by
          by_cases h1 : r ∈ Finset.range (m + n + 1)
          · exact hsub3 r h1 hr
          · have hlt : m + n < r := by simpa [Finset.mem_range] using h1
            have : tripleQH hl r m n = 0 := by rw [tripleQH_comm12 hl r m n, tripleQH_zero_of_gt hl (by omega)]
            rw [this, mul_zero, mul_zero]
      have hrhs_m : (∑ r ∈ Finset.range (m + n + 1), w k * tripleQH hl l k r * tripleQH hl r m n) =
          ∑ r ∈ Finset.range (max (l + k + 1) (m + n + 1)), w k * (tripleQH hl l k r * tripleQH hl r m n) := by
        refine (Finset.sum_congr rfl fun r _ => mul_assoc _ _ _).trans
          (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun r _ hr => ?_)
        by_cases h1 : r ∈ Finset.range (l + k + 1)
        · exact hsub2 r h1 hr
        · have hlt : l + k < r := by simpa [Finset.mem_range] using h1
          rw [tripleQH_zero_of_gt hl (by omega), zero_mul, mul_zero]
      rw [hlhs_m, hrhs_m]
    rw [hreal]; push_cast; rfl
  -- Bound `∑'_r (r + 1)^(s + 2) * ‖c r‖ ≤ 2 * B_q * (l + 1)^(s + 4) * M`!
  have hc_part : ∀ N : ℕ, (∑ r ∈ Finset.range N, ((r : ℝ) + 1) ^ (s + 2) * ‖c r‖) ≤
      2 * qHermiteConst lam * ((l : ℝ) + 1) ^ (s + 4) * M := fun N => by
    have hstep : (∑ r ∈ Finset.range N, ((r : ℝ) + 1) ^ (s + 2) * ‖c r‖) ≤
        ∑ r ∈ Finset.range N, ∑ k ∈ Finset.range (l + N + 1),
          ((r : ℝ) + 1) ^ (s + 2) * |tripleQH hl l r k| * |w k| := by
      refine Finset.sum_le_sum fun r hr => ?_
      dsimp only [c]; rw [hc_fin r, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by have := Finset.mem_range.mp hr; omega))
        fun _ _ _ => by positivity).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul, tripleQH_comm23 hl l k r]; ring_nf; exact le_rfl
    refine hstep.trans ?_
    rw [Finset.sum_comm]
    calc ∑ k ∈ Finset.range (l + N + 1), ∑ r ∈ Finset.range N,
            ((r : ℝ) + 1) ^ (s + 2) * |tripleQH hl l r k| * |w k|
        = ∑ k ∈ Finset.range (l + N + 1),
            (∑ r ∈ Finset.range N, ((r : ℝ) + 1) ^ (s + 2) * |tripleQH hl l r k|) * |w k| :=
          Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ k ∈ Finset.range (l + N + 1),
            (2 * qHermiteConst lam * ((l : ℝ) + 1) ^ (s + 4) * ((k : ℝ) + 1) ^ (s + 2)) * |w k| := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have h1 := sum_tripleQH_weighted_l1_le hl (s + 2) N l k
          have hsub : Finset.range N ⊆ Finset.range (N + 1) := Finset.range_mono (Nat.le_succ N)
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans h1
      _ = 2 * qHermiteConst lam * ((l : ℝ) + 1) ^ (s + 4) *
            ∑ k ∈ Finset.range (l + N + 1), ((k : ℝ) + 1) ^ (s + 2) * |w k| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 2 * qHermiteConst lam * ((l : ℝ) + 1) ^ (s + 4) * M :=
          mul_le_mul_of_nonneg_left ((hw_sum.sum_le_tsum _ fun _ _ => by positivity).trans hM) (by positivity)
  have hc_sum : Summable (fun r : ℕ => ((r : ℝ) + 1) ^ (s + 2) * ‖c r‖) :=
    summable_of_sum_range_le (fun _ => by positivity) hc_part
  have hc_le : (∑' r : ℕ, ((r : ℝ) + 1) ^ (s + 2) * ‖c r‖) ≤ 2 * qHermiteConst lam * ((l : ℝ) + 1) ^ (s + 4) * M :=
    hc_sum.tsum_le_of_sum_range_le hc_part
  have hms := mul_mode_1d_weighted_schur hl s h c hc_sum hc_le
  constructor
  · intro j; simpa only [← hK_eq, show 2 * qHermiteConst lam * (2 * qHermiteConst lam * ((l : ℝ) + 1) ^ (s + 4) * M) =
      4 * (qHermiteConst lam) ^ 2 * ((l : ℝ) + 1) ^ (s + 4) * M by ring] using hms.1 j
  · intro m; simpa only [← hK_eq, show 2 * qHermiteConst lam * (2 * qHermiteConst lam * ((l : ℝ) + 1) ^ (s + 4) * M) =
      4 * (qHermiteConst lam) ^ 2 * ((l : ℝ) + 1) ^ (s + 4) * M by ring] using hms.2 m

/-- Exact `quadQH` representation of `pmPairKernel`:
`pmPairKernel α l m n = ∑'_k ((pmEigen k - e^{-τ}) * J₀⁻¹ * cellProbAvg α e_k) * quadQH hl l k m n`. -/
theorem pmPairKernel_eq_tsum_quadQH {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {τ b : ℝ} (α : Fin J₀) (l m n : ℕ) :
    pmPairKernel hl hJ₀ τ b α l m n =
      ∑' k : ℕ, ((poissonMehlerEigen τ b k - Real.exp (-τ)) * (J₀ : ℝ)⁻¹ *
        cellProbAvg hl hJ₀ α (orthoQHermite lam k)) * quadQH hl l k m n := by
  have hfin : (∑' k : ℕ, ((poissonMehlerEigen τ b k - Real.exp (-τ)) * (J₀ : ℝ)⁻¹ *
        cellProbAvg hl hJ₀ α (orthoQHermite lam k)) * quadQH hl l k m n) =
      ∑ k ∈ Finset.range (l + m + n + 1), ((poissonMehlerEigen τ b k - Real.exp (-τ)) * (J₀ : ℝ)⁻¹ *
        cellProbAvg hl hJ₀ α (orthoQHermite lam k)) * quadQH hl l k m n := by
    refine tsum_eq_sum fun k hk => ?_
    have hlt : l + m + n < k := by simpa [Finset.mem_range] using hk
    have hz : quadQH hl l k m n = 0 := by
      unfold quadQH; refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hkr : Int.natAbs ((k : ℤ) - (r : ℤ)) ≤ l
      · have : tripleQH hl r m n = 0 := by rw [tripleQH_comm12 hl r m n, tripleQH_zero_of_gt hl (by omega)]
        rw [this, mul_zero]
      · rw [tripleQH_zero_of_gt hl (not_le.mp hkr), zero_mul]
    rw [hz, mul_zero]
  rw [hfin]; unfold pmPairKernel pmCellCoeff
  have h1 : (∑ r ∈ Finset.range (m + n + 1), tripleQH hl m n r *
        ∑ k ∈ Finset.range (l + r + 1), tripleQH hl l r k * (poissonMehlerEigen τ b k - Real.exp (-τ)) *
          (J₀ : ℝ)⁻¹ * cellProbAvg hl hJ₀ α (orthoQHermite lam k)) =
      ∑ r ∈ Finset.range (m + n + 1), ∑ k ∈ Finset.range (l + m + n + 1),
        tripleQH hl m n r * tripleQH hl l r k * ((poissonMehlerEigen τ b k - Real.exp (-τ)) * (J₀ : ℝ)⁻¹ *
          cellProbAvg hl hJ₀ α (orthoQHermite lam k)) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun k _ => by ring).trans
      (Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hr; omega)) fun k _ hk => ?_)
    have hlt : l + r < k := by simpa [Finset.mem_range] using hk
    have hgt : l < Int.natAbs ((k : ℤ) - (r : ℤ)) := by omega
    rw [tripleQH_comm23 hl l r k, tripleQH_zero_of_gt hl hgt, mul_zero, zero_mul]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, quadQH_eq_sum_tripleQH hl l k m n]
  unfold quadQH; ring

/-- **Zero-`h`-Loss Weighted Schur Bound on `pmPairKernel α l`:**
uniformly in `h, J₀, τ, b, α, l` (for `1 ≤ τ, 0 < b, τ * b ≤ 1`):
row & col `H^s` Schur sums `≤ C_p1 * (l + 1)^(s + 4) * (τ * b)^{-(s + 4)} * J₀⁻¹`. -/
theorem pmPairKernel_weighted_schur {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_p1 : ℝ, 0 < C_p1 ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 → ∀ (h : ℕ) (α : Fin J₀) (l : ℕ),
        (∀ j : Fin (h + 1),
          ∑ m : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) *
            ‖(pmPairKernel hl hJ₀ τ b α l j.val m.val : ℂ)‖ ≤
            C_p1 * ((l : ℝ) + 1) ^ (s + 4) * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹) ∧
        (∀ m : Fin (h + 1),
          ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) *
            ‖(pmPairKernel hl hJ₀ τ b α l j.val m.val : ℂ)‖ ≤
            C_p1 * ((l : ℝ) + 1) ^ (s + 4) * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹) := by
  obtain ⟨Cp, hCp_pos, hpm⟩ := poissonMehler_pos_spectral_tsum_le (s + 3)
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  refine ⟨4 * (qHermiteConst lam) ^ 3 * Cp, by positivity, fun {J₀} hJ₀ {τ b} hτ hb hθ1 h α l => ?_⟩
  obtain ⟨hs_pm, hbd_pm, _, _⟩ := hpm hτ hb hθ1
  have hJ₀pos : (0 : ℝ) < J₀ := Nat.cast_pos.mpr hJ₀
  let w (k : ℕ) : ℝ := (poissonMehlerEigen τ b k - Real.exp (-τ)) * (J₀ : ℝ)⁻¹ *
    cellProbAvg hl hJ₀ α (orthoQHermite lam k)
  have havg : ∀ k : ℕ, |cellProbAvg hl hJ₀ α (orthoQHermite lam k)| ≤ qHermiteConst lam * ((k : ℝ) + 1) :=
    fun k => cellProbAvg_abs_le hl hJ₀ α (by positivity) (orthoQHermite_continuous lam k).aestronglyMeasurable
      fun x hx => orthoQHermite_abs_le hl k (coarseCellSet_subset_Icc hl hJ₀ α hx)
  have hw_le : ∀ k : ℕ, ((k : ℝ) + 1) ^ (s + 2) * |w k| ≤
      qHermiteConst lam * (J₀ : ℝ)⁻¹ * (((k : ℝ) + 1) ^ (s + 3) * |poissonMehlerEigen τ b k - Real.exp (-τ)|) := fun k => by
    dsimp only [w]; rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hJ₀pos)]
    have h1 := mul_le_mul_of_nonneg_left (havg k)
      (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ (s + 2))
        (abs_nonneg (poissonMehlerEigen τ b k - Real.exp (-τ)))) (by positivity : (0 : ℝ) ≤ (J₀ : ℝ)⁻¹))
    calc _ ≤ ((k : ℝ) + 1) ^ (s + 2) * |poissonMehlerEigen τ b k - Real.exp (-τ)| * (J₀ : ℝ)⁻¹ *
              (qHermiteConst lam * ((k : ℝ) + 1)) := by linarith [h1]
      _ = qHermiteConst lam * (J₀ : ℝ)⁻¹ * (((k : ℝ) + 1) ^ (s + 3) * |poissonMehlerEigen τ b k - Real.exp (-τ)|) := by
          rw [show s + 3 = (s + 2) + 1 by omega, pow_succ]; ring
  have hw_sum : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (s + 2) * |w k|) :=
    (hs_pm.mul_left (qHermiteConst lam * (J₀ : ℝ)⁻¹)).of_nonneg_of_le (fun _ => by positivity) hw_le
  have hM : (∑' k : ℕ, ((k : ℝ) + 1) ^ (s + 2) * |w k|) ≤
      qHermiteConst lam * Cp * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹ := by
    have h1 := hw_sum.tsum_le_tsum hw_le (hs_pm.mul_left _)
    rw [tsum_mul_left] at h1
    have hpow : -(((s + 3 : ℕ) : ℤ) + 1) = -(s + 4 : ℤ) := by omega
    rw [hpow] at hbd_pm
    exact h1.trans ((mul_le_mul_of_nonneg_left hbd_pm (by positivity)).trans_eq (by ring))
  have hsch := mul_mode_pair_1d_weighted_schur hl s h l w hw_sum hM
  dsimp only [w] at hsch
  simp_rw [← pmPairKernel_eq_tsum_quadQH hl hJ₀ α l] at hsch
  exact ⟨fun j => (hsch.1 j).trans_eq (by ring), fun m => (hsch.2 m).trans_eq (by ring)⟩

/-- **Zero-`h`-Loss Weighted Schur Bound on Single-Contraction Paired Difference:**
`∑_α pmPairKernel α l m n * cellProbAvg α e_q - nativePairKernel (τ*b) l q m n`
has `H^s → H^s` Schur sums `≤ C_p2 * (l+1)^(s+4) * (q+1)^3 * (τ*b)^{-(s+6)} * (d₀² + τ⁻¹)`. -/
theorem pmPairKernel_dot1_sub_native_weighted_schur {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_p2 : ℝ, 0 < C_p2 ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 → ∀ (h l q : ℕ),
        let K (m n : ℕ) : ℂ :=
          (((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α l m n * cellProbAvg hl hJ₀ α (orthoQHermite lam q)) -
            nativePairKernel hl (τ * b) l q m n : ℝ) : ℂ)
        (∀ j : Fin (h + 1),
          ∑ m : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖ ≤
            C_p2 * ((l : ℝ) + 1) ^ (s + 4) * ((q : ℝ) + 1) ^ 3 * (τ * b) ^ (-(s + 6 : ℤ)) *
              (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) ∧
        (∀ m : Fin (h + 1),
          ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖ ≤
            C_p2 * ((l : ℝ) + 1) ^ (s + 4) * ((q : ℝ) + 1) ^ 3 * (τ * b) ^ (-(s + 6 : ℤ)) *
              (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) := by
  obtain ⟨Cp5, hCp5_pos, hpm5⟩ := poissonMehler_pos_spectral_tsum_le (s + 5)
  obtain ⟨Cp2, hCp2_pos, hpm2⟩ := poissonMehler_pos_spectral_tsum_le (s + 2)
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let C_in : ℝ := (1 / 2 : ℝ) * ((bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹) ^ 2
  have hCin_pos : 0 < C_in := by dsimp only [C_in]; positivity
  refine ⟨4 * (qHermiteConst lam) ^ 2 * (C_in * Cp5 + Cp2), by positivity,
    fun {J₀} hJ₀ {τ b} hτ hb hθ1 h l q => ?_⟩
  let θ : ℝ := τ * b
  have hθpos : 0 < θ := mul_pos (by linarith) hb
  obtain ⟨hs5, hbd5, _, _⟩ := hpm5 hτ hb hθ1
  obtain ⟨_, _, hs2, hbd2⟩ := hpm2 hτ hb hθ1
  let w (k : ℕ) : ℝ :=
    (poissonMehlerEigen τ b k - Real.exp (-τ)) *
      ((J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
        cellProbAvg hl hJ₀ α (orthoQHermite lam q)) - if k = q then 1 else 0) +
    if k = q then (poissonMehlerEigen τ b q - Real.exp (-τ)) - Real.exp (-θ * (q : ℝ)) else 0
  have hK_eq : ∀ m n : ℕ,
      (∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α l m n * cellProbAvg hl hJ₀ α (orthoQHermite lam q)) -
        nativePairKernel hl θ l q m n = ∑' k : ℕ, w k * quadQH hl l k m n := fun m n => by
    have hfin_w : (∑' k : ℕ, w k * quadQH hl l k m n) =
        ∑ k ∈ Finset.range (max (l + m + n + 1) (q + 1)), w k * quadQH hl l k m n := by
      refine tsum_eq_sum fun k hk => ?_
      have hlt : l + m + n < k := by have := mt Finset.mem_range.mpr hk; omega
      have hz : quadQH hl l k m n = 0 := by
        unfold quadQH; refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hkr : Int.natAbs ((k : ℤ) - (r : ℤ)) ≤ l
        · have : tripleQH hl r m n = 0 := by rw [tripleQH_comm12 hl r m n, tripleQH_zero_of_gt hl (by omega)]
          rw [this, mul_zero]
        · rw [tripleQH_zero_of_gt hl (not_le.mp hkr), zero_mul]
      rw [hz, mul_zero]
    rw [hfin_w]
    have hlhs : (∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α l m n * cellProbAvg hl hJ₀ α (orthoQHermite lam q)) =
        ∑ k ∈ Finset.range (max (l + m + n + 1) (q + 1)),
          (poissonMehlerEigen τ b k - Real.exp (-τ)) *
            ((J₀ : ℝ)⁻¹ * ∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
              cellProbAvg hl hJ₀ α (orthoQHermite lam q)) * quadQH hl l k m n := by
      simp_rw [pmPairKernel_eq_tsum_quadQH hl hJ₀ _ l m n]
      have hfin_α : ∀ α : Fin J₀,
          (∑' k : ℕ, ((poissonMehlerEigen τ b k - Real.exp (-τ)) * (J₀ : ℝ)⁻¹ *
            cellProbAvg hl hJ₀ α (orthoQHermite lam k)) * quadQH hl l k m n) =
          ∑ k ∈ Finset.range (max (l + m + n + 1) (q + 1)),
            ((poissonMehlerEigen τ b k - Real.exp (-τ)) * (J₀ : ℝ)⁻¹ *
              cellProbAvg hl hJ₀ α (orthoQHermite lam k)) * quadQH hl l k m n := fun α => by
        refine tsum_eq_sum fun k hk => ?_
        have hlt : l + m + n < k := by have := mt Finset.mem_range.mpr hk; omega
        have hz : quadQH hl l k m n = 0 := by
          unfold quadQH; refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hkr : Int.natAbs ((k : ℤ) - (r : ℤ)) ≤ l
          · have : tripleQH hl r m n = 0 := by rw [tripleQH_comm12 hl r m n, tripleQH_zero_of_gt hl (by omega)]
            rw [this, mul_zero]
          · rw [tripleQH_zero_of_gt hl (not_le.mp hkr), zero_mul]
        rw [hz, mul_zero]
      simp_rw [hfin_α, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => by ring
    rw [hlhs]
    have hnat : nativePairKernel hl θ l q m n =
        ∑ k ∈ Finset.range (max (l + m + n + 1) (q + 1)),
          (if k = q then Real.exp (-θ * (q : ℝ)) else 0) * quadQH hl l k m n := by
      rw [Finset.sum_eq_single q]
      · simp [nativePairKernel]
      · intro k _ hne; simp [hne]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self q) (le_max_right _ _)))
    rw [hnat, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [w]; split_ifs with hkq <;> [subst hkq; skip] <;> ring
  have hw_le : ∀ k : ℕ, ((k : ℝ) + 1) ^ (s + 2) * |w k| ≤
      C_in * ((q : ℝ) + 1) ^ 3 * coarseMeshDiam hl hJ₀ ^ 2 *
        (((k : ℝ) + 1) ^ (s + 5) * |poissonMehlerEigen τ b k - Real.exp (-τ)|) +
      (if k = q then ((k : ℝ) + 1) ^ (s + 2) * |(poissonMehlerEigen τ b k - Real.exp (-τ)) - Real.exp (-θ * (k : ℝ))| else 0) := fun k => by
    dsimp only [w]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [abs_mul]
      have hin := cellProbAvg_inner_sub_delta_le hl hJ₀ k q
      calc ((k : ℝ) + 1) ^ (s + 2) * (|poissonMehlerEigen τ b k - Real.exp (-τ)| * |_|)
          ≤ ((k : ℝ) + 1) ^ (s + 2) * (|poissonMehlerEigen τ b k - Real.exp (-τ)| *
              (C_in * (((k : ℝ) + 1) ^ 3 * ((q : ℝ) + 1) ^ 3) * coarseMeshDiam hl hJ₀ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (by positivity)
            exact hin.trans_eq (by dsimp only [C_in]; ring)
        _ = C_in * ((q : ℝ) + 1) ^ 3 * coarseMeshDiam hl hJ₀ ^ 2 *
              (((k : ℝ) + 1) ^ (s + 5) * |poissonMehlerEigen τ b k - Real.exp (-τ)|) := by
            rw [show s + 5 = (s + 2) + 3 by omega, pow_add]; ring
    · split_ifs with hkq
      · subst hkq; exact le_rfl
      · simp
  have hs_pt : Summable (fun k : ℕ =>
      if k = q then ((k : ℝ) + 1) ^ (s + 2) * |(poissonMehlerEigen τ b k - Real.exp (-τ)) - Real.exp (-θ * (k : ℝ))| else 0) :=
    summable_of_ne_finset_zero (s := {q}) fun k hk => if_neg (by simpa using hk)
  have hw_sum : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (s + 2) * |w k|) :=
    ((hs5.mul_left (C_in * ((q : ℝ) + 1) ^ 3 * coarseMeshDiam hl hJ₀ ^ 2)).add hs_pt).of_nonneg_of_le
      (fun _ => by positivity) hw_le
  have hM : (∑' k : ℕ, ((k : ℝ) + 1) ^ (s + 2) * |w k|) ≤
      (C_in * Cp5 + Cp2) * ((q : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) := by
    have h1 := hw_sum.tsum_le_tsum hw_le ((hs5.mul_left _).add hs_pt)
    rw [Summable.tsum_add (hs5.mul_left _) hs_pt, tsum_mul_left, tsum_ite_eq] at h1
    have hpow5 : -(((s + 5 : ℕ) : ℤ) + 1) = -(s + 6 : ℤ) := by omega
    rw [hpow5] at hbd5
    have hpow2 : -(((s + 2 : ℕ) : ℤ) + 1) = -(s + 3 : ℤ) := by omega
    rw [hpow2] at hbd2
    have hpt_le : ((q : ℝ) + 1) ^ (s + 2) * |(poissonMehlerEigen τ b q - Real.exp (-τ)) - Real.exp (-θ * (q : ℝ))| ≤
        Cp2 * θ ^ (-(s + 3 : ℤ)) * τ⁻¹ :=
      (hs2.le_tsum q fun _ _ => by positivity).trans hbd2
    have hθ_mono : θ ^ (-(s + 3 : ℤ)) ≤ θ ^ (-(s + 6 : ℤ)) := by
      rw [show -(s + 3 : ℤ) = -((s + 3 : ℕ) : ℤ) by omega, show -(s + 6 : ℤ) = -((s + 6 : ℕ) : ℤ) by omega,
        _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
      exact pow_le_pow_right₀ ((one_le_inv₀ hθpos).mpr hθ1) (by omega)
    have hq3 : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) q])
    have hpt_le' : ((q : ℝ) + 1) ^ (s + 2) * |(poissonMehlerEigen τ b q - Real.exp (-τ)) - Real.exp (-θ * (q : ℝ))| ≤
        Cp2 * ((q : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * τ⁻¹ := by
      calc _ ≤ Cp2 * θ ^ (-(s + 3 : ℤ)) * τ⁻¹ := hpt_le
        _ ≤ Cp2 * θ ^ (-(s + 6 : ℤ)) * τ⁻¹ := by gcongr
        _ ≤ Cp2 * (((q : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ))) * τ⁻¹ := by
            have hθnn : (0 : ℝ) ≤ θ ^ (-(s + 6 : ℤ)) := zpow_nonneg hθpos.le _
            have hτnn : (0 : ℝ) ≤ τ⁻¹ := by positivity
            have h2 := le_mul_of_one_le_left hθnn hq3
            gcongr
        _ = _ := by ring
    have hfirst : C_in * ((q : ℝ) + 1) ^ 3 * coarseMeshDiam hl hJ₀ ^ 2 *
          (∑' k : ℕ, ((k : ℝ) + 1) ^ (s + 5) * |poissonMehlerEigen τ b k - Real.exp (-τ)|) ≤
        C_in * Cp5 * ((q : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * coarseMeshDiam hl hJ₀ ^ 2 :=
      (mul_le_mul_of_nonneg_left hbd5 (by positivity)).trans_eq (by ring)
    have hθnn : (0 : ℝ) ≤ θ ^ (-(s + 6 : ℤ)) := zpow_nonneg hθpos.le _
    set t1 : ℝ := ((q : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * coarseMeshDiam hl hJ₀ ^ 2
    set t2 : ℝ := ((q : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * τ⁻¹
    have ht1 : 0 ≤ t1 := mul_nonneg (mul_nonneg (by positivity) hθnn) (sq_nonneg _)
    have ht2 : 0 ≤ t2 := mul_nonneg (mul_nonneg (by positivity) hθnn) (by positivity)
    have hA : 0 ≤ C_in * Cp5 := mul_nonneg hCin_pos.le hCp5_pos.le
    have hB : 0 ≤ Cp2 := hCp2_pos.le
    have hcomb : (C_in * Cp5) * t1 + Cp2 * t2 ≤ (C_in * Cp5 + Cp2) * (t1 + t2) := by nlinarith
    have hcomb' : C_in * Cp5 * ((q : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * coarseMeshDiam hl hJ₀ ^ 2 +
        Cp2 * ((q : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * τ⁻¹ ≤
        (C_in * Cp5 + Cp2) * ((q : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) := by
      calc _ = (C_in * Cp5) * t1 + Cp2 * t2 := by dsimp only [t1, t2]; ring
        _ ≤ (C_in * Cp5 + Cp2) * (t1 + t2) := hcomb
        _ = _ := by dsimp only [t1, t2]; ring
    linarith [h1, hfirst, hpt_le', hcomb']
  have hsch := mul_mode_pair_1d_weighted_schur hl s h l w hw_sum hM
  simp_rw [← hK_eq] at hsch
  exact ⟨fun j => (hsch.1 j).trans_eq (by ring), fun m => (hsch.2 m).trans_eq (by ring)⟩

/-- **Zero-`h`-Loss Weighted Schur Bound on Shared-Endpoint Double-Contraction Paired Difference (Kill Criterion #4):**
`∑_α pmPairKernel α l m n * avg_α e_{q₁} * avg_α e_{q₂} - nativeSharedPairKernel (τ*b) l q₁ q₂ m n`
has `H^s → H^s` Schur sums `≤ C_p3 * (l+1)^(s+4) * (q₁+1)^4 * (q₂+1)^4 * (τ*b)^{-(s+7)} * (d₀ + τ⁻¹)`. -/
theorem pmPairKernel_dot2_sub_native_weighted_schur {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_p3 : ℝ, 0 < C_p3 ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 → ∀ (h l q₁ q₂ : ℕ),
        let K (m n : ℕ) : ℂ :=
          (((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α l m n *
              cellProbAvg hl hJ₀ α (orthoQHermite lam q₁) *
              cellProbAvg hl hJ₀ α (orthoQHermite lam q₂)) -
            nativeSharedPairKernel hl (τ * b) l q₁ q₂ m n : ℝ) : ℂ)
        (∀ j : Fin (h + 1),
          ∑ m : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖ ≤
            C_p3 * ((l : ℝ) + 1) ^ (s + 4) * ((q₁ : ℝ) + 1) ^ 4 * ((q₂ : ℝ) + 1) ^ 4 *
              (τ * b) ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹)) ∧
        (∀ m : Fin (h + 1),
          ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖ ≤
            C_p3 * ((l : ℝ) + 1) ^ (s + 4) * ((q₁ : ℝ) + 1) ^ 4 * ((q₂ : ℝ) + 1) ^ 4 *
              (τ * b) ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹)) := by
  obtain ⟨Cp6, hCp6_pos, hpm6⟩ := poissonMehler_pos_spectral_tsum_le (s + 6)
  obtain ⟨Cp2, hCp2_pos, hpm2⟩ := poissonMehler_pos_spectral_tsum_le (s + 2)
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let C_tr : ℝ := 9 * (qHermiteConst lam) ^ 2 * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹
  have hCtr_pos : 0 < C_tr := by dsimp only [C_tr]; positivity
  refine ⟨4 * (qHermiteConst lam) ^ 2 * (C_tr * Cp6 + qHermiteConst lam * Cp2), by positivity,
    fun {J₀} hJ₀ {τ b} hτ hb hθ1 h l q₁ q₂ => ?_⟩
  let θ : ℝ := τ * b
  have hθpos : 0 < θ := mul_pos (by linarith) hb
  obtain ⟨hs6, hbd6, _, _⟩ := hpm6 hτ hb hθ1
  obtain ⟨_, _, hs2, hbd2⟩ := hpm2 hτ hb hθ1
  let w (k : ℕ) : ℝ :=
    (poissonMehlerEigen τ b k - Real.exp (-τ)) *
      ((J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
        cellProbAvg hl hJ₀ α (orthoQHermite lam q₁) * cellProbAvg hl hJ₀ α (orthoQHermite lam q₂)) -
        tripleQH hl k q₁ q₂) +
    ((poissonMehlerEigen τ b k - Real.exp (-τ)) - Real.exp (-θ * (k : ℝ))) * tripleQH hl k q₁ q₂
  have hK_eq : ∀ m n : ℕ,
      (∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α l m n *
        cellProbAvg hl hJ₀ α (orthoQHermite lam q₁) * cellProbAvg hl hJ₀ α (orthoQHermite lam q₂)) -
        nativeSharedPairKernel hl θ l q₁ q₂ m n = ∑' k : ℕ, w k * quadQH hl l k m n := fun m n => by
    let N := max (l + m + n + 1) (q₁ + q₂ + 1)
    have hfin_w : (∑' k : ℕ, w k * quadQH hl l k m n) = ∑ k ∈ Finset.range N, w k * quadQH hl l k m n := by
      refine tsum_eq_sum fun k hk => ?_
      have hlt : l + m + n < k := by have := mt Finset.mem_range.mpr hk; dsimp only [N] at this; omega
      have hz : quadQH hl l k m n = 0 := by
        unfold quadQH; refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hkr : Int.natAbs ((k : ℤ) - (r : ℤ)) ≤ l
        · have : tripleQH hl r m n = 0 := by rw [tripleQH_comm12 hl r m n, tripleQH_zero_of_gt hl (by omega)]
          rw [this, mul_zero]
        · rw [tripleQH_zero_of_gt hl (not_le.mp hkr), zero_mul]
      rw [hz, mul_zero]
    rw [hfin_w]
    have hlhs : (∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α l m n *
          cellProbAvg hl hJ₀ α (orthoQHermite lam q₁) * cellProbAvg hl hJ₀ α (orthoQHermite lam q₂)) =
        ∑ k ∈ Finset.range N,
          (poissonMehlerEigen τ b k - Real.exp (-τ)) *
            ((J₀ : ℝ)⁻¹ * ∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
              cellProbAvg hl hJ₀ α (orthoQHermite lam q₁) * cellProbAvg hl hJ₀ α (orthoQHermite lam q₂)) *
            quadQH hl l k m n := by
      simp_rw [pmPairKernel_eq_tsum_quadQH hl hJ₀ _ l m n]
      have hfin_α : ∀ α : Fin J₀,
          (∑' k : ℕ, ((poissonMehlerEigen τ b k - Real.exp (-τ)) * (J₀ : ℝ)⁻¹ *
            cellProbAvg hl hJ₀ α (orthoQHermite lam k)) * quadQH hl l k m n) =
          ∑ k ∈ Finset.range N,
            ((poissonMehlerEigen τ b k - Real.exp (-τ)) * (J₀ : ℝ)⁻¹ *
              cellProbAvg hl hJ₀ α (orthoQHermite lam k)) * quadQH hl l k m n := fun α => by
        refine tsum_eq_sum fun k hk => ?_
        have hlt : l + m + n < k := by have := mt Finset.mem_range.mpr hk; dsimp only [N] at this; omega
        have hz : quadQH hl l k m n = 0 := by
          unfold quadQH; refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hkr : Int.natAbs ((k : ℤ) - (r : ℤ)) ≤ l
          · have : tripleQH hl r m n = 0 := by rw [tripleQH_comm12 hl r m n, tripleQH_zero_of_gt hl (by omega)]
            rw [this, mul_zero]
          · rw [tripleQH_zero_of_gt hl (not_le.mp hkr), zero_mul]
        rw [hz, mul_zero]
      simp_rw [hfin_α, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => by ring
    have hnat : nativeSharedPairKernel hl θ l q₁ q₂ m n =
        ∑ k ∈ Finset.range N, Real.exp (-θ * (k : ℝ)) * tripleQH hl k q₁ q₂ * quadQH hl l k m n := by
      unfold nativeSharedPairKernel
      refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun k _ hk => ?_
      have hlt : q₁ + q₂ < k := by simpa [Finset.mem_range] using hk
      have hz : tripleQH hl k q₁ q₂ = 0 := by
        rw [tripleQH_comm12 hl k q₁ q₂, tripleQH_zero_of_gt hl (by omega)]
      rw [hz, mul_zero, zero_mul]
    rw [hlhs, hnat, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [w]; ring
  have hw_le : ∀ k : ℕ, ((k : ℝ) + 1) ^ (s + 2) * |w k| ≤
      C_tr * ((q₁ : ℝ) + 1) ^ 4 * ((q₂ : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ₀ *
        (((k : ℝ) + 1) ^ (s + 6) * |poissonMehlerEigen τ b k - Real.exp (-τ)|) +
      qHermiteConst lam * ((q₁ : ℝ) + 1) *
        (((k : ℝ) + 1) ^ (s + 2) * |(poissonMehlerEigen τ b k - Real.exp (-τ)) - Real.exp (-θ * (k : ℝ))|) := fun k => by
    dsimp only [w]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [abs_mul]
      have htr := cellProbAvg_triple_sub_tripleQH_le hl hJ₀ k q₁ q₂
      have hsum3 : ((k : ℝ) + 1) ^ 3 + ((q₁ : ℝ) + 1) ^ 3 + ((q₂ : ℝ) + 1) ^ 3 ≤
          3 * (((k : ℝ) + 1) ^ 3 * ((q₁ : ℝ) + 1) ^ 3 * ((q₂ : ℝ) + 1) ^ 3) := by
        have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have hq1 : (1 : ℝ) ≤ ((q₁ : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) q₁])
        have hq2 : (1 : ℝ) ≤ ((q₂ : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) q₂])
        have h1 : ((k : ℝ) + 1) ^ 3 ≤ ((k : ℝ) + 1) ^ 3 * ((q₁ : ℝ) + 1) ^ 3 * ((q₂ : ℝ) + 1) ^ 3 :=
          (le_mul_of_one_le_right (by positivity) hq1).trans (le_mul_of_one_le_right (by positivity) hq2)
        have h2 : ((q₁ : ℝ) + 1) ^ 3 ≤ ((k : ℝ) + 1) ^ 3 * ((q₁ : ℝ) + 1) ^ 3 * ((q₂ : ℝ) + 1) ^ 3 :=
          (le_mul_of_one_le_left (by positivity) hk1).trans (le_mul_of_one_le_right (by positivity) hq2)
        have h3 : ((q₂ : ℝ) + 1) ^ 3 ≤ ((k : ℝ) + 1) ^ 3 * ((q₁ : ℝ) + 1) ^ 3 * ((q₂ : ℝ) + 1) ^ 3 :=
          le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hk1 hq1)
        linarith
      have htr' : |(J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
            cellProbAvg hl hJ₀ α (orthoQHermite lam q₁) * cellProbAvg hl hJ₀ α (orthoQHermite lam q₂)) -
            tripleQH hl k q₁ q₂| ≤
          C_tr * ((k : ℝ) + 1) ^ 4 * ((q₁ : ℝ) + 1) ^ 4 * ((q₂ : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ₀ := by
        refine htr.trans ?_
        have hd_nn : 0 ≤ coarseMeshDiam hl hJ₀ := coarseMeshDiam_nonneg hl hJ₀
        calc _ ≤ 3 * (qHermiteConst lam) ^ 2 * ((k : ℝ) + 1) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) *
                  (3 * (((k : ℝ) + 1) ^ 3 * ((q₁ : ℝ) + 1) ^ 3 * ((q₂ : ℝ) + 1) ^ 3)) *
                  (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ * coarseMeshDiam hl hJ₀ := by gcongr
          _ = C_tr * ((k : ℝ) + 1) ^ 4 * ((q₁ : ℝ) + 1) ^ 4 * ((q₂ : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ₀ := by
              dsimp only [C_tr]; ring
      calc ((k : ℝ) + 1) ^ (s + 2) * (|poissonMehlerEigen τ b k - Real.exp (-τ)| * |_|)
          ≤ ((k : ℝ) + 1) ^ (s + 2) * (|poissonMehlerEigen τ b k - Real.exp (-τ)| *
              (C_tr * ((k : ℝ) + 1) ^ 4 * ((q₁ : ℝ) + 1) ^ 4 * ((q₂ : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ₀)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htr' (abs_nonneg _)) (by positivity)
        _ = C_tr * ((q₁ : ℝ) + 1) ^ 4 * ((q₂ : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ₀ *
              (((k : ℝ) + 1) ^ (s + 6) * |poissonMehlerEigen τ b k - Real.exp (-τ)|) := by
            rw [show s + 6 = (s + 2) + 4 by omega, pow_add]; ring
    · rw [abs_mul, tripleQH_comm12 hl k q₁ q₂]
      calc ((k : ℝ) + 1) ^ (s + 2) * (|(poissonMehlerEigen τ b k - Real.exp (-τ)) - Real.exp (-θ * (k : ℝ))| * |tripleQH hl q₁ k q₂|)
          ≤ ((k : ℝ) + 1) ^ (s + 2) * (|(poissonMehlerEigen τ b k - Real.exp (-τ)) - Real.exp (-θ * (k : ℝ))| * (qHermiteConst lam * ((q₁ : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (tripleQH_abs_le hl q₁ k q₂) (abs_nonneg _)) (by positivity)
        _ = _ := by ring
  have hw_sum : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (s + 2) * |w k|) :=
    ((hs6.mul_left _).add (hs2.mul_left _)).of_nonneg_of_le (fun _ => by positivity) hw_le
  have hM : (∑' k : ℕ, ((k : ℝ) + 1) ^ (s + 2) * |w k|) ≤
      (C_tr * Cp6 + qHermiteConst lam * Cp2) * ((q₁ : ℝ) + 1) ^ 4 * ((q₂ : ℝ) + 1) ^ 4 *
        θ ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) := by
    have h1 := hw_sum.tsum_le_tsum hw_le ((hs6.mul_left _).add (hs2.mul_left _))
    rw [Summable.tsum_add (hs6.mul_left _) (hs2.mul_left _), tsum_mul_left, tsum_mul_left] at h1
    have hpow6 : -(((s + 6 : ℕ) : ℤ) + 1) = -(s + 7 : ℤ) := by omega
    rw [hpow6] at hbd6
    have hpow2 : -(((s + 2 : ℕ) : ℤ) + 1) = -(s + 3 : ℤ) := by omega
    rw [hpow2] at hbd2
    have hθ_mono : θ ^ (-(s + 3 : ℤ)) ≤ θ ^ (-(s + 7 : ℤ)) := by
      rw [show -(s + 3 : ℤ) = -((s + 3 : ℕ) : ℤ) by omega, show -(s + 7 : ℤ) = -((s + 7 : ℕ) : ℤ) by omega,
        _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
      exact pow_le_pow_right₀ ((one_le_inv₀ hθpos).mpr hθ1) (by omega)
    have hq1_le : ((q₁ : ℝ) + 1) ≤ ((q₁ : ℝ) + 1) ^ 4 * ((q₂ : ℝ) + 1) ^ 4 := by
      have hq1 : (1 : ℝ) ≤ (q₁ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) q₁]
      have hq2 : (1 : ℝ) ≤ ((q₂ : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) q₂])
      have hq1p : (q₁ : ℝ) + 1 ≤ ((q₁ : ℝ) + 1) ^ 4 := le_self_pow₀ hq1 (by omega)
      nlinarith
    have hfirst : C_tr * ((q₁ : ℝ) + 1) ^ 4 * ((q₂ : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ₀ *
          (∑' k : ℕ, ((k : ℝ) + 1) ^ (s + 6) * |poissonMehlerEigen τ b k - Real.exp (-τ)|) ≤
        C_tr * Cp6 * ((q₁ : ℝ) + 1) ^ 4 * ((q₂ : ℝ) + 1) ^ 4 * θ ^ (-(s + 7 : ℤ)) * coarseMeshDiam hl hJ₀ :=
      (mul_le_mul_of_nonneg_left hbd6 (mul_nonneg (by positivity) (coarseMeshDiam_nonneg hl hJ₀))).trans_eq (by ring)
    have hsec : qHermiteConst lam * ((q₁ : ℝ) + 1) *
          (∑' k : ℕ, ((k : ℝ) + 1) ^ (s + 2) * |(poissonMehlerEigen τ b k - Real.exp (-τ)) - Real.exp (-θ * (k : ℝ))|) ≤
        qHermiteConst lam * Cp2 * ((q₁ : ℝ) + 1) ^ 4 * ((q₂ : ℝ) + 1) ^ 4 * θ ^ (-(s + 7 : ℤ)) * τ⁻¹ := by
      calc _ ≤ qHermiteConst lam * ((q₁ : ℝ) + 1) * (Cp2 * θ ^ (-(s + 3 : ℤ)) * τ⁻¹) :=
            mul_le_mul_of_nonneg_left hbd2 (by positivity)
        _ ≤ qHermiteConst lam * (((q₁ : ℝ) + 1) ^ 4 * ((q₂ : ℝ) + 1) ^ 4) * (Cp2 * θ ^ (-(s + 7 : ℤ)) * τ⁻¹) := by
            have hθnn : (0 : ℝ) ≤ θ ^ (-(s + 3 : ℤ)) := zpow_nonneg hθpos.le _
            gcongr
        _ = _ := by ring
    have hθnn : (0 : ℝ) ≤ θ ^ (-(s + 7 : ℤ)) := zpow_nonneg hθpos.le _
    have hd_nn : 0 ≤ coarseMeshDiam hl hJ₀ := coarseMeshDiam_nonneg hl hJ₀
    have hτnn : (0 : ℝ) ≤ τ⁻¹ := by positivity
    have hq4 : (0 : ℝ) ≤ ((q₁ : ℝ) + 1) ^ 4 * ((q₂ : ℝ) + 1) ^ 4 := by positivity
    set t1 : ℝ := ((q₁ : ℝ) + 1) ^ 4 * ((q₂ : ℝ) + 1) ^ 4 * θ ^ (-(s + 7 : ℤ)) * coarseMeshDiam hl hJ₀
    set t2 : ℝ := ((q₁ : ℝ) + 1) ^ 4 * ((q₂ : ℝ) + 1) ^ 4 * θ ^ (-(s + 7 : ℤ)) * τ⁻¹
    have ht1 : 0 ≤ t1 := mul_nonneg (mul_nonneg hq4 hθnn) hd_nn
    have ht2 : 0 ≤ t2 := mul_nonneg (mul_nonneg hq4 hθnn) hτnn
    have hA : 0 ≤ C_tr * Cp6 := mul_nonneg hCtr_pos.le hCp6_pos.le
    have hB : 0 ≤ qHermiteConst lam * Cp2 := mul_nonneg hBq.le hCp2_pos.le
    have hcomb : (C_tr * Cp6) * t1 + (qHermiteConst lam * Cp2) * t2 ≤
        (C_tr * Cp6 + qHermiteConst lam * Cp2) * (t1 + t2) := by nlinarith
    have hcomb' : C_tr * Cp6 * ((q₁ : ℝ) + 1) ^ 4 * ((q₂ : ℝ) + 1) ^ 4 * θ ^ (-(s + 7 : ℤ)) * coarseMeshDiam hl hJ₀ +
        qHermiteConst lam * Cp2 * ((q₁ : ℝ) + 1) ^ 4 * ((q₂ : ℝ) + 1) ^ 4 * θ ^ (-(s + 7 : ℤ)) * τ⁻¹ ≤
        (C_tr * Cp6 + qHermiteConst lam * Cp2) * ((q₁ : ℝ) + 1) ^ 4 * ((q₂ : ℝ) + 1) ^ 4 *
          θ ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) := by
      calc _ = (C_tr * Cp6) * t1 + (qHermiteConst lam * Cp2) * t2 := by dsimp only [t1, t2]; ring
        _ ≤ (C_tr * Cp6 + qHermiteConst lam * Cp2) * (t1 + t2) := hcomb
        _ = _ := by dsimp only [t1, t2]; ring
    linarith [h1, hfirst, hsec, hcomb']
  have hsch := mul_mode_pair_1d_weighted_schur hl s h l w hw_sum hM
  simp_rw [← hK_eq] at hsch
  exact ⟨fun j => (hsch.1 j).trans_eq (by ring), fun m => (hsch.2 m).trans_eq (by ring)⟩

/-- Helper: `ChebRep` weighted polynomial summability for any `k` and polynomial power `p`. -/
theorem chebRep_summable_poly {lam : ℝ} (hl : 0 < lam) {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (c : ChebRep lam k (chebR lam) f) (p : ℕ) :
    Summable (fun ns : Fin k → ℕ => |c.coeff ns| * ∏ i : Fin k, ((ns i : ℝ) + 1) ^ p) := by
  let R : ℝ := chebR lam
  have hR : 1 < R := chebR_gt_one hl
  let K_p : ℝ := (p.factorial : ℝ) / (Real.log R) ^ p
  have hlog : 0 < Real.log R := Real.log_pos hR
  have hpow_le : ∀ n : ℕ, ((n : ℝ) + 1) ^ p ≤ R * K_p * R ^ n := fun n => by
    have h1 := pow_mul_exp_neg_le (x := (n : ℝ) + 1) (α := Real.log R) (by positivity) hlog p
    have hexp : Real.exp (-(Real.log R) * ((n : ℝ) + 1)) = (R ^ (n + 1))⁻¹ := by
      rw [neg_mul, Real.exp_neg, Real.exp_mul, Real.exp_log (by linarith : 0 < R),
        show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hexp, pow_succ] at h1
    have hRp : 0 < R ^ n * R := by positivity
    calc ((n : ℝ) + 1) ^ p = (((n : ℝ) + 1) ^ p * (R ^ n * R)⁻¹) * (R ^ n * R) := by field_simp [hRp.ne']
      _ ≤ ((p.factorial : ℝ) * (Real.log R)⁻¹ ^ p) * (R ^ n * R) := mul_le_mul_of_nonneg_right h1 hRp.le
      _ = R * K_p * R ^ n := by dsimp only [K_p]; rw [div_eq_mul_inv, inv_pow]; ring
  refine (c.summable_weighted.mul_left ((R * K_p) ^ k)).of_nonneg_of_le (fun _ => by positivity) fun ns => ?_
  have hprod : (∏ i : Fin k, ((ns i : ℝ) + 1) ^ p) ≤ (R * K_p) ^ k * R ^ (∑ i : Fin k, ns i) := by
    calc ∏ i : Fin k, ((ns i : ℝ) + 1) ^ p
        ≤ ∏ i : Fin k, (R * K_p * R ^ (ns i)) := Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => hpow_le (ns i)
      _ = (R * K_p) ^ k * R ^ (∑ i : Fin k, ns i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_pow_eq_pow_sum]
  calc |c.coeff ns| * ∏ i : Fin k, ((ns i : ℝ) + 1) ^ p
      ≤ |c.coeff ns| * ((R * K_p) ^ k * R ^ (∑ i : Fin k, ns i)) := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
    _ = (R * K_p) ^ k * (|c.coeff ns| * R ^ (∑ i : Fin k, ns i)) := by ring

end PairedSchur1D

/-! ### Section 2: `k = 3, 6` Reversal Symmetry & `E_fast` Reduction to All-`(u, v)` Six Terms on `wtPM_pos` -/

section EFastReduction

/-- Universal finite-head `H^s → H^s` operator bound from an entrywise matrix bound `‖M m n‖ ≤ B`. -/
theorem op_hsNorm_le_of_entry_bound (s h : ℕ) (M : HeadIdx4 h → HeadIdx4 h → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hM : ∀ m n : HeadIdx4 h, ‖M m n‖ ≤ B) (ξ : HeadIdx4 h → ℂ) :
    hsNorm s (fun m => ∑ n : HeadIdx4 h, M m n * ξ n) ≤
      B * ((h : ℝ) + 1) ^ (4 * s + 8) * hsNorm s ξ := by
  have hcard : (Fintype.card (HeadIdx4 h) : ℝ) ≤ ((h : ℝ) + 1) ^ 4 := by
    let emb : HeadIdx4 h ↪ (Fin 4 → Fin (h + 1)) :=
      ⟨fun n i => ⟨n.val i, Nat.lt_succ_of_le
        ((Finset.single_le_sum (f := fun t => n.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp n.property))⟩,
       fun a b hab => Subtype.ext (funext fun i => congrArg Fin.val (congrFun hab i))⟩
    have hc : Fintype.card (HeadIdx4 h) ≤ Fintype.card (Fin 4 → Fin (h + 1)) := Fintype.card_le_of_injective emb emb.injective
    have hc' : Fintype.card (Fin 4 → Fin (h + 1)) = (h + 1) ^ 4 := by simp
    rw [hc'] at hc; exact_mod_cast hc
  have hstd : ∀ m : HeadIdx4 h, stdWeight s m.val ≤ ((h : ℝ) + 1) ^ (4 * s) := fun m => by
    unfold stdWeight
    calc ∏ i : Fin 4, ((m.val i : ℝ) + 1) ^ s
        ≤ ∏ _i : Fin 4, ((h : ℝ) + 1) ^ s := Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => by
          have hi : m.val i ≤ h :=
            (Finset.single_le_sum (f := fun t => m.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
              (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp m.property)
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hi 1) s
      _ = ((h : ℝ) + 1) ^ (4 * s) := by rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
  have hsum_ξ : (∑ n : HeadIdx4 h, ‖ξ n‖) ≤ ((h : ℝ) + 1) ^ 4 * hsNorm s ξ := by
    have hpt : ∀ n : HeadIdx4 h, ‖ξ n‖ ≤ hsNorm s ξ := fun n => by
      have h1 : 1 ≤ stdWeight s n.val := by
        unfold stdWeight
        calc (1 : ℝ) = ∏ _i : Fin 4, (1 : ℝ) := by simp
          _ ≤ ∏ i : Fin 4, ((n.val i : ℝ) + 1) ^ s :=
            Finset.prod_le_prod (fun _ _ => zero_le_one) fun i _ =>
              one_le_pow₀ (by have hnn : (0 : ℝ) ≤ (n.val i : ℝ) := Nat.cast_nonneg _; linarith)
      have h2 : ‖ξ n‖ ^ 2 ≤ hsNormSq s ξ := by
        have hsq : 1 ^ 2 * ‖ξ n‖ ^ 2 ≤ stdWeight s n.val ^ 2 * ‖ξ n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one h1 2) (sq_nonneg _)
        have hs' : stdWeight s n.val ^ 2 * ‖ξ n‖ ^ 2 ≤ hsNormSq s ξ :=
          Finset.single_le_sum (f := fun k : HeadIdx4 h => stdWeight s k.val ^ 2 * ‖ξ k‖ ^ 2)
            (fun _ _ => by positivity) (Finset.mem_univ n)
        linarith
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt h2)
    calc ∑ n : HeadIdx4 h, ‖ξ n‖ ≤ ∑ _n : HeadIdx4 h, hsNorm s ξ := Finset.sum_le_sum fun n _ => hpt n
      _ = (Fintype.card (HeadIdx4 h) : ℝ) * hsNorm s ξ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((h : ℝ) + 1) ^ 4 * hsNorm s ξ := mul_le_mul_of_nonneg_right hcard (hsNorm_nonneg s ξ)
  refine (hsNorm_le_sum_weighted _).trans ?_
  calc ∑ m : HeadIdx4 h, stdWeight s m.val * ‖∑ n : HeadIdx4 h, M m n * ξ n‖
      ≤ ∑ m : HeadIdx4 h, ((h : ℝ) + 1) ^ (4 * s) * (B * ((h : ℝ) + 1) ^ 4 * hsNorm s ξ) := by
        refine Finset.sum_le_sum fun m _ => mul_le_mul (hstd m) ?_ (norm_nonneg _) (by positivity)
        calc ‖∑ n : HeadIdx4 h, M m n * ξ n‖ ≤ ∑ n : HeadIdx4 h, ‖M m n * ξ n‖ := norm_sum_le _ _
          _ ≤ ∑ n : HeadIdx4 h, B * ‖ξ n‖ := Finset.sum_le_sum fun n _ => by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM m n) (norm_nonneg _)
          _ = B * ∑ n : HeadIdx4 h, ‖ξ n‖ := (Finset.mul_sum _ _ _).symm
          _ ≤ B * (((h : ℝ) + 1) ^ 4 * hsNorm s ξ) := mul_le_mul_of_nonneg_left hsum_ξ hB
          _ = B * ((h : ℝ) + 1) ^ 4 * hsNorm s ξ := by ring
    _ = (Fintype.card (HeadIdx4 h) : ℝ) * (((h : ℝ) + 1) ^ (4 * s) * (B * ((h : ℝ) + 1) ^ 4 * hsNorm s ξ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((h : ℝ) + 1) ^ 4 * (((h : ℝ) + 1) ^ (4 * s) * (B * ((h : ℝ) + 1) ^ 4 * hsNorm s ξ)) :=
        mul_le_mul_of_nonneg_right hcard (by have := hsNorm_nonneg s ξ; positivity)
    _ = B * ((h : ℝ) + 1) ^ (4 * s + 8) * hsNorm s ξ := by
        rw [show 4 * s + 8 = 4 * s + 4 + 4 by omega, pow_add, pow_add]; ring

/-- Helper: `condNCMoment` on `J = 1, nCell = 1, n₀ = 1` agrees between `.joint (α, 0)` and `.old α`
for any word length `k`. -/
private theorem condNCMoment_joint_eq_old_J1 {J₀ : ℕ} (m : List (Fin J₀) → ℂ)
    (ls : List (Fin J₀)) :
    condNCMoment J₀ (J := 1) 1 (fun _ => (1 : ℝ)) m (ls.map fun α => .joint (α, ⟨0, zero_lt_one⟩)) =
      condNCMoment J₀ (J := 1) 1 (fun _ => (1 : ℝ)) m (ls.map fun α => .old α) := by
  have haux : ∀ {k : ℕ} (S : RootedCactus k) (f₁ f₂ : Fin k → WordFactor J₀ 1) (ac₁ ac₂ : FactorProd J₀ 1),
      (∀ i, f₁ i = .joint ((f₂ i).oldLabel, ⟨0, zero_lt_one⟩) ∧ f₂ i = .old (f₂ i).oldLabel) →
      ((ac₁ = .one ∧ ac₂ = .one) ∨ (ac₁ = .zero ∧ ac₂ = .zero) ∨
        (∃ β : Fin J₀, ac₁ = .elem (.joint (β, ⟨0, zero_lt_one⟩)) ∧ ac₂ = .elem (.old β))) →
      condNCCactusValAux J₀ 1 (fun _ => (1 : ℝ)) m S f₁ ac₁ =
        condNCCactusValAux J₀ 1 (fun _ => (1 : ℝ)) m S f₂ ac₂ := by
    intro k S
    induction S with
    | empty =>
      intro _ _ ac₁ ac₂ _ hac
      rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨β, rfl, rfl⟩ <;> simp [condNCCactusValAux, FactorProd.weight]
    | node V h0 ch ih =>
      intro f₁ f₂ ac₁ ac₂ hf hac
      simp only [condNCCactusValAux]
      have hol : (fun i => (f₁ i).oldLabel) = fun i => (f₂ i).oldLabel := by
        funext i; rw [(hf i).1]; rfl
      rw [hol]; congr 1
      refine Finset.prod_congr rfl fun s _ => ?_
      have hpair : (let fR₁ : FactorProd J₀ 1 :=
          if hs : s.val + 1 < V.card then .elem (f₁ (outerIdx V ⟨s.val + 1, hs⟩))
          else FactorProd.mul ac₁ (.elem (f₁ ⟨0, Nat.succ_pos _⟩))
        let fR₂ : FactorProd J₀ 1 :=
          if hs : s.val + 1 < V.card then .elem (f₂ (outerIdx V ⟨s.val + 1, hs⟩))
          else FactorProd.mul ac₂ (.elem (f₂ ⟨0, Nat.succ_pos _⟩))
        (fR₁ = .one ∧ fR₂ = .one) ∨ (fR₁ = .zero ∧ fR₂ = .zero) ∨
          (∃ β : Fin J₀, fR₁ = .elem (.joint (β, ⟨0, zero_lt_one⟩)) ∧ fR₂ = .elem (.old β))) := by
        dsimp only
        by_cases hs : s.val + 1 < V.card
        · rw [dif_pos hs, dif_pos hs]
          right; right; refine ⟨(f₂ (outerIdx V ⟨s.val + 1, hs⟩)).oldLabel, ?_, ?_⟩
          · exact congrArg FactorProd.elem (hf (outerIdx V ⟨s.val + 1, hs⟩)).1
          · exact congrArg FactorProd.elem (hf (outerIdx V ⟨s.val + 1, hs⟩)).2
        · rw [dif_neg hs, dif_neg hs]
          have hf0 := hf ⟨0, Nat.succ_pos _⟩
          rw [hf0.1, hf0.2]
          rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨β, rfl, rfl⟩
          · right; right; exact ⟨_, rfl, rfl⟩
          · right; left; exact ⟨rfl, rfl⟩
          · simp only [FactorProd.mul, mulWordFactor, Prod.mk.injEq, and_true]
            have hold_eq : (WordFactor.old (J := 1) (f₂ ⟨0, Nat.succ_pos _⟩).oldLabel).oldLabel =
                (f₂ ⟨0, Nat.succ_pos _⟩).oldLabel := rfl
            rw [hold_eq]
            by_cases hβ : β = (f₂ ⟨0, Nat.succ_pos _⟩).oldLabel
            · rw [if_pos hβ, if_pos hβ]; right; right; exact ⟨β, rfl, rfl⟩
            · rw [if_neg hβ, if_neg hβ]; right; left; exact ⟨rfl, rfl⟩
      by_cases hpos : 0 < gapLen V s
      · rw [dif_pos hpos, dif_pos hpos]
        exact ih s _ _ _ _ (fun t => hf _) hpair
      · rw [dif_neg hpos, dif_neg hpos]
        rcases hpair with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨β, h1', h2'⟩
        · rw [h1', h2']
        · rw [h1', h2']
        · rw [h1', h2']; simp [FactorProd.weight]
  unfold condNCMoment condNCCactusVal
  have hgen : ∀ {a b : ℕ} (hab : a = b)
      (f₁ : Fin a → WordFactor J₀ 1) (f₂ : Fin b → WordFactor J₀ 1),
      (∀ i : Fin b, f₁ (i.cast hab.symm) = .joint ((f₂ i).oldLabel, ⟨0, zero_lt_one⟩) ∧ f₂ i = .old (f₂ i).oldLabel) →
      (∑ T : RootedCactus a, condNCCactusValAux J₀ 1 (fun _ => (1 : ℝ)) m T f₁ .one) =
        ∑ T : RootedCactus b, condNCCactusValAux J₀ 1 (fun _ => (1 : ℝ)) m T f₂ .one := by
    intro a b hab f₁ f₂ hf; subst hab
    refine Finset.sum_congr rfl fun T _ => haux T f₁ f₂ .one .one hf (Or.inl ⟨rfl, rfl⟩)
  exact hgen (by simp) _ _ fun i => by
    simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
    exact ⟨rfl, rfl⟩

/-- Exact `k = 3` reversal-conjugation identity: `κ₃(α₀, α₂, α₁) = star (κ₃(α₀, α₁, α₂))`. -/
theorem normCumulantArray_herm_rev_three {J₀ : ℕ} (hJ₀ : 0 < J₀) (m : List (Fin J₀) → ℂ)
    (hm_rev : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l.reverse) = star (m (a :: l)))
    (hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
    (α₀ α₁ α₂ : Fin J₀) :
    normCumulantArray J₀ m 3 ![α₀, α₂, α₁] = star (normCumulantArray J₀ m 3 ![α₀, α₁, α₂]) := by
  have hJ₀c : (J₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hJ₀.ne'
  have hdecomp : ∀ a b c : Fin J₀,
      ((J₀ : ℂ) ^ 2) * coarseCondMoment J₀ m [a, b, c] = normCumulantArray J₀ m 3 ![a, b, c] := by
    intro a b c
    let xs : Fin 3 → Fin J₀ × Fin 1 := ![(a, ⟨0, zero_lt_one⟩), (b, ⟨0, zero_lt_one⟩), (c, ⟨0, zero_lt_one⟩)]
    have h1 : condNCMoment J₀ (J := 1) 1 (fun _ => (1 : ℝ)) m
          [.joint (a, ⟨0, zero_lt_one⟩), .joint (b, ⟨0, zero_lt_one⟩), .joint (c, ⟨0, zero_lt_one⟩)] =
        coarseCondMoment J₀ m [a, b, c] := by
      have h1a := condNCMoment_joint_eq_old_J1 m [a, b, c]
      have h1b := condNCMoment_allOld (J := 1) hJ₀ 1 (fun _ => (1 : ℝ)) m
        (w := [WordFactor.old a, WordFactor.old b, WordFactor.old c]) (by simp) rfl
      simp only [List.map_cons, List.map_nil, WordFactor.oldLabel] at h1a h1b
      exact h1a.trans h1b
    have h2 : condNCMoment J₀ (J := 1) 1 (fun _ => (1 : ℝ)) m
          [.joint (a, ⟨0, zero_lt_one⟩), .joint (b, ⟨0, zero_lt_one⟩), .joint (c, ⟨0, zero_lt_one⟩)] =
        (J₀ : ℂ) * ∑ T : RootedCactus 3, cumulantProd J₀ m T (fun i => (xs i).1) *
          ((krewerasBlocks T).map fun B => krewerasBlockWeight (fun _ => (1 : ℝ) / (J₀ : ℝ)) xs B).prod := by
      unfold condNCMoment
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hc := condNCCactusVal_div_J0_eq (D := J₀) hJ₀ (by rw [Nat.div_self hJ₀, mul_one]) (fun _ => (1 : ℝ)) m T xs
      rw [Nat.div_self hJ₀] at hc
      have hget : (fun i : Fin ([WordFactor.joint (J₀ := J₀) (J := 1) (a, ⟨0, zero_lt_one⟩),
            .joint (b, ⟨0, zero_lt_one⟩), .joint (c, ⟨0, zero_lt_one⟩)].length) =>
            ([WordFactor.joint (J₀ := J₀) (J := 1) (a, ⟨0, zero_lt_one⟩),
              .joint (b, ⟨0, zero_lt_one⟩), .joint (c, ⟨0, zero_lt_one⟩)]).get i) =
          fun i => WordFactor.joint (xs i) := by funext i; fin_cases i <;> rfl
      rw [hget]
      exact ((div_eq_iff hJ₀c).mp hc).trans (mul_comm _ _)
    rw [h2] at h1
    have hsum1 : (∑ T : RootedCactus 3, cumulantProd J₀ m T (fun i => (xs i).1) *
          ((krewerasBlocks T).map fun B => krewerasBlockWeight (fun _ => (1 : ℝ) / (J₀ : ℝ)) xs B).prod) =
        cumulantProd J₀ m cactus3_full (fun i => (xs i).1) *
          ((krewerasBlocks cactus3_full).map fun B => krewerasBlockWeight (fun _ => (1 : ℝ) / (J₀ : ℝ)) xs B).prod := by
      rw [Finset.sum_eq_single cactus3_full]
      · intro T _ hne
        cases hns : cactusNoSingletons T
        · rw [(cumulantProd_eq_zero_of_singleton m hm1 T _ hns).1, zero_mul]
        · exact absurd (cactus3_noSingletons_unique T hns) hne
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    rw [hsum1, cumulantProd_eq_listProd] at h1
    have hk : krewerasBlocks cactus3_full = [{1}, {2}, {0}] := by
      simp [krewerasBlocks, krewerasBlocksCore_cactus3_full, rightSpineSet_cactus3_full]
    rw [cactusBlocks_cactus3_full, hk] at h1
    have hkw1 : ∀ i : Fin 3,
        krewerasBlockWeight (fun _ => (1 : ℝ) / (J₀ : ℝ)) xs {i} = (J₀ : ℂ)⁻¹ := fun i => by
      rw [krewerasBlockWeight_const_eq _ _ i (Finset.mem_singleton_self i)]; simp
    simp only [cumulantListProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one, hkw1] at h1
    have hc3 : (fun i : Fin 3 => (xs (([0, 1, 2] : List (Fin 3)).get i)).1) = ![a, b, c] := by
      funext i; fin_cases i <;> rfl
    rw [hc3] at h1
    have h1' : coarseCondMoment J₀ m [a, b, c] = (J₀ : ℂ) * (normCumulantArray J₀ m 3 ![a, b, c] * ((J₀ : ℂ)⁻¹ * (J₀ : ℂ)⁻¹ * (J₀ : ℂ)⁻¹)) := by
      simpa [mul_assoc] using h1.symm
    rw [h1']; field_simp [hJ₀c]
  have h1 := hdecomp α₀ α₁ α₂
  have h2 := hdecomp α₀ α₂ α₁
  have hrev : coarseCondMoment J₀ m [α₀, α₂, α₁] = star (coarseCondMoment J₀ m [α₀, α₁, α₂]) := by
    unfold coarseCondMoment
    rw [StarMul.star_mul, Complex.star_def, Complex.conj_natCast, ← Complex.star_def, mul_comm (star _)]
    congr 1; simpa [List.reverse_cons] using hm_rev α₀ [α₁, α₂]
  rw [← h2, hrev, ← h1, StarMul.star_mul, star_pow, Complex.star_def, Complex.conj_natCast, ← Complex.star_def]
  ring

/-- Exact `k = 6` reversal-conjugation identity:
`κ₆(α₀, α₅, α₄, α₃, α₂, α₁) = star (κ₆(α₀, α₁, α₂, α₃, α₄, α₅))` for Hermitian-reversing `m` with
`κ₁ = 0` and real symmetric `κ₂`. -/
theorem normCumulantArray_herm_rev_six {J₀ : ℕ} (hJ₀ : 0 < J₀) (m : List (Fin J₀) → ℂ)
    (hm_rev : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l.reverse) = star (m (a :: l)))
    (hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
    (hm2_sym : ∀ α β : Fin J₀, normCumulantArray J₀ m 2 ![β, α] = star (normCumulantArray J₀ m 2 ![α, β]))
    (hm2_real : ∀ α β : Fin J₀, normCumulantArray J₀ m 2 ![α, β] = star (normCumulantArray J₀ m 2 ![α, β]))
    (α₀ α₁ α₂ α₃ α₄ α₅ : Fin J₀) :
    normCumulantArray J₀ m 6 ![α₀, α₅, α₄, α₃, α₂, α₁] =
      star (normCumulantArray J₀ m 6 ![α₀, α₁, α₂, α₃, α₄, α₅]) := by
  have hJ₀c : (J₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hJ₀.ne'
  have hm3_rev := normCumulantArray_herm_rev_three hJ₀ m hm_rev hm1
  have hm4_rev := normCumulantArray_herm_rev_four hJ₀ m hm_rev hm1 hm2_sym
  -- Express `J₀^5 * coarseCondMoment [a₀..a₅]` via the 15-cactus sum!
  have hdecomp : ∀ a₀ a₁ a₂ a₃ a₄ a₅ : Fin J₀,
      ((J₀ : ℂ) ^ 5) * coarseCondMoment J₀ m [a₀, a₁, a₂, a₃, a₄, a₅] =
      ∑ T ∈ cactus6List.toFinset,
        ((J₀ : ℂ) ^ 6) * cumulantProd J₀ m T ![a₀, a₁, a₂, a₃, a₄, a₅] *
          ((krewerasBlocks T).map fun B =>
            krewerasBlockWeight (fun _ => (1 : ℝ) / (J₀ : ℝ))
              (fun i : Fin 6 => ((![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → Fin J₀) i, (⟨0, zero_lt_one⟩ : Fin 1))) B).prod := by
    intro a₀ a₁ a₂ a₃ a₄ a₅
    let xs : Fin 6 → Fin J₀ × Fin 1 := fun i => ((![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → Fin J₀) i, ⟨0, zero_lt_one⟩)
    have h1 : condNCMoment J₀ (J := 1) 1 (fun _ => (1 : ℝ)) m
          [.joint (xs 0), .joint (xs 1), .joint (xs 2), .joint (xs 3), .joint (xs 4), .joint (xs 5)] =
        coarseCondMoment J₀ m [a₀, a₁, a₂, a₃, a₄, a₅] := by
      have h1a := condNCMoment_joint_eq_old_J1 m [a₀, a₁, a₂, a₃, a₄, a₅]
      have h1b := condNCMoment_allOld (J := 1) hJ₀ 1 (fun _ => (1 : ℝ)) m
        (w := [WordFactor.old a₀, WordFactor.old a₁, WordFactor.old a₂,
               WordFactor.old a₃, WordFactor.old a₄, WordFactor.old a₅]) (by simp) rfl
      simp only [List.map_cons, List.map_nil, WordFactor.oldLabel] at h1a h1b
      exact h1a.trans h1b
    have h2 : condNCMoment J₀ (J := 1) 1 (fun _ => (1 : ℝ)) m
          [.joint (xs 0), .joint (xs 1), .joint (xs 2), .joint (xs 3), .joint (xs 4), .joint (xs 5)] =
        (J₀ : ℂ) * ∑ T : RootedCactus 6, cumulantProd J₀ m T (fun i => (xs i).1) *
          ((krewerasBlocks T).map fun B => krewerasBlockWeight (fun _ => (1 : ℝ) / (J₀ : ℝ)) xs B).prod := by
      unfold condNCMoment; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hc := condNCCactusVal_div_J0_eq (D := J₀) hJ₀ (by rw [Nat.div_self hJ₀, mul_one]) (fun _ => (1 : ℝ)) m T xs
      rw [Nat.div_self hJ₀] at hc
      have hget : (fun i : Fin ([WordFactor.joint (xs 0), .joint (xs 1), .joint (xs 2),
              .joint (xs 3), .joint (xs 4), .joint (xs 5)].length) =>
            ([WordFactor.joint (xs 0), .joint (xs 1), .joint (xs 2),
              .joint (xs 3), .joint (xs 4), .joint (xs 5)]).get i) =
          fun i => WordFactor.joint (xs i) := by funext i; fin_cases i <;> rfl
      rw [hget]
      exact ((div_eq_iff hJ₀c).mp hc).trans (mul_comm _ _)
    rw [h2] at h1
    have hsub : (∑ T : RootedCactus 6, cumulantProd J₀ m T (fun i => (xs i).1) *
          ((krewerasBlocks T).map fun B => krewerasBlockWeight (fun _ => (1 : ℝ) / (J₀ : ℝ)) xs B).prod) =
        ∑ T ∈ cactus6List.toFinset, cumulantProd J₀ m T (fun i => (xs i).1) *
          ((krewerasBlocks T).map fun B => krewerasBlockWeight (fun _ => (1 : ℝ) / (J₀ : ℝ)) xs B).prod := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun T _ hnot => ?_
      cases hns : cactusNoSingletons T
      · rw [(cumulantProd_eq_zero_of_singleton m hm1 T _ hns).1, zero_mul]
      · exfalso; exact hnot (List.mem_toFinset.mpr (cactus6_noSingletons_mem T hns))
    rw [hsub] at h1
    have h1' : coarseCondMoment J₀ m [a₀, a₁, a₂, a₃, a₄, a₅] =
        (J₀ : ℂ) * ∑ T ∈ cactus6List.toFinset, cumulantProd J₀ m T ![a₀, a₁, a₂, a₃, a₄, a₅] *
          ((krewerasBlocks T).map fun B => krewerasBlockWeight (fun _ => (1 : ℝ) / (J₀ : ℝ)) xs B).prod := h1.symm
    rw [h1', ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by dsimp only [xs]; ring
  -- Cleaner direct evaluation of the 15-cactus sum `S(a₀,a₁,a₂,a₃,a₄,a₅)`!
  let term (a : Fin 6 → Fin J₀) (T : RootedCactus 6) : ℂ :=
    ((J₀ : ℂ) ^ 6) * cumulantProd J₀ m T a *
      ((krewerasBlocks T).map fun B =>
        krewerasBlockWeight (fun _ => (1 : ℝ) / (J₀ : ℝ)) (fun i => (a i, (⟨0, zero_lt_one⟩ : Fin 1))) B).prod
  have hS_eq : ∀ a₀ a₁ a₂ a₃ a₄ a₅ : Fin J₀,
      ((J₀ : ℂ) ^ 5) * coarseCondMoment J₀ m [a₀, a₁, a₂, a₃, a₄, a₅] =
        (cactus6List.map (term ![a₀, a₁, a₂, a₃, a₄, a₅])).sum := fun a₀ a₁ a₂ a₃ a₄ a₅ => by
    rw [hdecomp a₀ a₁ a₂ a₃ a₄ a₅, List.sum_toFinset _ cactus6List_nodup]
  let aF : Fin 6 → Fin J₀ := ![α₀, α₁, α₂, α₃, α₄, α₅]
  let aR : Fin 6 → Fin J₀ := ![α₀, α₅, α₄, α₃, α₂, α₁]
  have haF0 : aF 0 = α₀ := rfl
  have haF1 : aF 1 = α₁ := rfl
  have haF2 : aF 2 = α₂ := rfl
  have haF3 : aF 3 = α₃ := rfl
  have haF4 : aF 4 = α₄ := rfl
  have haF5 : aF 5 = α₅ := rfl
  have haR0 : aR 0 = α₀ := rfl
  have haR1 : aR 1 = α₅ := rfl
  have haR2 : aR 2 = α₄ := rfl
  have haR3 : aR 3 = α₃ := rfl
  have haR4 : aR 4 = α₂ := rfl
  have haR5 : aR 5 = α₁ := rfl
  -- Evaluate `term` on each of the 15 cacti and match conjugate pairs!
  have hkw1 : ∀ (a : Fin 6 → Fin J₀) (i : Fin 6),
      krewerasBlockWeight (fun _ => (1 : ℝ) / (J₀ : ℝ)) (fun j => (a j, (⟨0, zero_lt_one⟩ : Fin 1))) {i} =
        (J₀ : ℂ)⁻¹ := fun a i => by
    rw [krewerasBlockWeight_const_eq _ _ i (Finset.mem_singleton_self i)]; simp
  have hkw2 : ∀ (a : Fin 6 → Fin J₀) (i j : Fin 6),
      krewerasBlockWeight (fun _ => (1 : ℝ) / (J₀ : ℝ)) (fun t => (a t, (⟨0, zero_lt_one⟩ : Fin 1))) {i, j} =
        if a j = a i then (J₀ : ℂ)⁻¹ else 0 := fun a i j => by
    rw [krewerasBlockWeight_const_eq _ _ i (Finset.mem_insert_self i {j})]; simp
  have hkw3 : ∀ (a : Fin 6 → Fin J₀) (i j l : Fin 6),
      krewerasBlockWeight (fun _ => (1 : ℝ) / (J₀ : ℝ)) (fun t => (a t, (⟨0, zero_lt_one⟩ : Fin 1))) {i, j, l} =
        if a j = a i ∧ a l = a i then (J₀ : ℂ)⁻¹ else 0 := fun a i j l => by
    rw [krewerasBlockWeight_const_eq _ _ i (Finset.mem_insert_self i {j, l})]; simp
  have hk2s : ∀ x y, star (normCumulantArray J₀ m 2 ![x, y]) = normCumulantArray J₀ m 2 ![y, x] :=
    fun x y => (hm2_sym x y).symm
  have hk2r : ∀ x y, normCumulantArray J₀ m 2 ![x, y] = normCumulantArray J₀ m 2 ![y, x] :=
    fun x y => by rw [hm2_real x y, ← hm2_sym x y]
  have hcp_eval : ∀ (a : Fin 6 → Fin J₀) (T : RootedCactus 6),
      cumulantProd J₀ m T a = cumulantListProd J₀ m (cactusBlocks T) a :=
    fun a T => cumulantProd_eq_listProd J₀ m T a
  -- Now verify the 9 self-/paired conjugate equalities across `T6_01..T6_14` plus `T6_15`:
  have h01 : term aR T6_01 = star (term aF T6_01) := by
    dsimp only [term]; rw [hcp_eval, hcp_eval, cactusBlocks_T6_01, krewerasBlocks_T6_01]
    simp only [cumulantListProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one, hkw1, hkw3]
    have hc1 : ∀ a : Fin 6 → Fin J₀, (fun i : Fin 2 => a (([0, 1] : List (Fin 6)).get i)) = ![a 0, a 1] :=
      fun a => by funext i; fin_cases i <;> rfl
    have hc2 : ∀ a : Fin 6 → Fin J₀, (fun i : Fin 2 => a (([2, 3] : List (Fin 6)).get i)) = ![a 2, a 3] :=
      fun a => by funext i; fin_cases i <;> rfl
    have hc3 : ∀ a : Fin 6 → Fin J₀, (fun i : Fin 2 => a (([4, 5] : List (Fin 6)).get i)) = ![a 4, a 5] :=
      fun a => by funext i; fin_cases i <;> rfl
    simp only [hc1, hc2, hc3, haF0, haF1, haF2, haF3, haF4, haF5, haR0, haR1, haR2, haR3, haR4, haR5]
    by_cases h1 : α₄ = α₀ <;> by_cases h2 : α₂ = α₀
    · simp only [h1, h2, true_and, ite_true, Nat.reduceAdd, StarMul.star_mul, star_pow, star_inv₀,
        star_natCast, ← hm2_real]
      field_simp [hJ₀c]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have h02_05 : term aR T6_02 + term aR T6_05 = star (term aF T6_02 + term aF T6_05) := by
    have hA : term aR T6_02 = star (term aF T6_05) := by
      dsimp only [term]; rw [hcp_eval, hcp_eval, cactusBlocks_T6_02, krewerasBlocks_T6_02,
        cactusBlocks_T6_05, krewerasBlocks_T6_05]
      simp only [cumulantListProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.length_cons, List.length_nil, mul_one, hkw1, hkw2]
      have hc : ∀ (x y : Fin 6) (a : Fin 6 → Fin J₀),
          (fun i : Fin 2 => a (([x, y] : List (Fin 6)).get i)) = ![a x, a y] :=
        fun x y a => by funext i; fin_cases i <;> rfl
      simp only [hc, haF0, haF1, haF2, haF3, haF4, haF5, haR0, haR1, haR2, haR3, haR4, haR5]
      by_cases h1 : α₁ = α₃ <;> by_cases h2 : α₄ = α₀
      · simp only [h1, h2, ite_true, Nat.reduceAdd, StarMul.star_mul, star_pow, star_inv₀,
          star_natCast, ← hm2_real]
        field_simp [hJ₀c]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have hB : term aR T6_05 = star (term aF T6_02) := by
      dsimp only [term]; rw [hcp_eval, hcp_eval, cactusBlocks_T6_02, krewerasBlocks_T6_02,
        cactusBlocks_T6_05, krewerasBlocks_T6_05]
      simp only [cumulantListProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.length_cons, List.length_nil, mul_one, hkw1, hkw2]
      have hc : ∀ (x y : Fin 6) (a : Fin 6 → Fin J₀),
          (fun i : Fin 2 => a (([x, y] : List (Fin 6)).get i)) = ![a x, a y] :=
        fun x y a => by funext i; fin_cases i <;> rfl
      simp only [hc, haF0, haF1, haF2, haF3, haF4, haF5, haR0, haR1, haR2, haR3, haR4, haR5]
      by_cases h1 : α₅ = α₃ <;> by_cases h2 : α₂ = α₀
      · simp only [h1, h2, ite_true, Nat.reduceAdd, StarMul.star_mul, star_pow, star_inv₀,
          star_natCast, ← hm2_real]
        field_simp [hJ₀c]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [hA, hB, star_add, add_comm]
  have h03_06 : term aR T6_03 + term aR T6_06 = star (term aF T6_03 + term aF T6_06) := by
    have hA : term aR T6_03 = star (term aF T6_06) := by
      dsimp only [term]; rw [hcp_eval, hcp_eval, cactusBlocks_T6_03, krewerasBlocks_T6_03,
        cactusBlocks_T6_06, krewerasBlocks_T6_06]
      simp only [cumulantListProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.length_cons, List.length_nil, mul_one, hkw1, hkw2]
      have hc2 : ∀ (x y : Fin 6) (a : Fin 6 → Fin J₀),
          (fun i : Fin 2 => a (([x, y] : List (Fin 6)).get i)) = ![a x, a y] :=
        fun x y a => by funext i; fin_cases i <;> rfl
      have hc4 : ∀ (x y z w : Fin 6) (a : Fin 6 → Fin J₀),
          (fun i : Fin 4 => a (([x, y, z, w] : List (Fin 6)).get i)) = ![a x, a y, a z, a w] :=
        fun x y z w a => by funext i; fin_cases i <;> rfl
      simp only [hc2, hc4, haF0, haF1, haF2, haF3, haF4, haF5, haR0, haR1, haR2, haR3, haR4, haR5]
      by_cases h1 : α₄ = α₀
      · simp only [h1, ite_true, Nat.reduceAdd, StarMul.star_mul, star_pow, star_inv₀,
          star_natCast, ← hm2_real, ← hm4_rev]
        field_simp [hJ₀c]
      · simp [h1]
    have hB : term aR T6_06 = star (term aF T6_03) := by
      dsimp only [term]; rw [hcp_eval, hcp_eval, cactusBlocks_T6_03, krewerasBlocks_T6_03,
        cactusBlocks_T6_06, krewerasBlocks_T6_06]
      simp only [cumulantListProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.length_cons, List.length_nil, mul_one, hkw1, hkw2]
      have hc2 : ∀ (x y : Fin 6) (a : Fin 6 → Fin J₀),
          (fun i : Fin 2 => a (([x, y] : List (Fin 6)).get i)) = ![a x, a y] :=
        fun x y a => by funext i; fin_cases i <;> rfl
      have hc4 : ∀ (x y z w : Fin 6) (a : Fin 6 → Fin J₀),
          (fun i : Fin 4 => a (([x, y, z, w] : List (Fin 6)).get i)) = ![a x, a y, a z, a w] :=
        fun x y z w a => by funext i; fin_cases i <;> rfl
      simp only [hc2, hc4, haF0, haF1, haF2, haF3, haF4, haF5, haR0, haR1, haR2, haR3, haR4, haR5]
      by_cases h1 : α₂ = α₀
      · simp only [h1, ite_true, Nat.reduceAdd, StarMul.star_mul, star_pow, star_inv₀,
          star_natCast, ← hm2_real, ← hm4_rev]
        field_simp [hJ₀c]
      · simp [h1]
    rw [hA, hB, star_add, add_comm]
  have h04 : term aR T6_04 = star (term aF T6_04) := by
    dsimp only [term]; rw [hcp_eval, hcp_eval, cactusBlocks_T6_04, krewerasBlocks_T6_04]
    simp only [cumulantListProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one, hkw1, hkw2]
    have hc3 : ∀ (x y z : Fin 6) (a : Fin 6 → Fin J₀),
        (fun i : Fin 3 => a (([x, y, z] : List (Fin 6)).get i)) = ![a x, a y, a z] :=
      fun x y z a => by funext i; fin_cases i <;> rfl
    simp only [hc3, haF0, haF1, haF2, haF3, haF4, haF5, haR0, haR1, haR2, haR3, haR4, haR5]
    by_cases h1 : α₃ = α₀
    · simp only [h1, ite_true, Nat.reduceAdd, StarMul.star_mul, star_pow, star_inv₀,
        star_natCast, ← hm3_rev]
      field_simp [hJ₀c]
    · simp [h1]
  have h07 : term aR T6_07 = star (term aF T6_07) := by
    dsimp only [term]; rw [hcp_eval, hcp_eval, cactusBlocks_T6_07, krewerasBlocks_T6_07]
    simp only [cumulantListProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one, hkw1, hkw3]
    have hc2 : ∀ (x y : Fin 6) (a : Fin 6 → Fin J₀),
        (fun i : Fin 2 => a (([x, y] : List (Fin 6)).get i)) = ![a x, a y] :=
      fun x y a => by funext i; fin_cases i <;> rfl
    simp only [hc2, haF0, haF1, haF2, haF3, haF4, haF5, haR0, haR1, haR2, haR3, haR4, haR5]
    by_cases h1 : α₅ = α₃ <;> by_cases h2 : α₁ = α₃
    · simp only [h1, h2, true_and, ite_true, Nat.reduceAdd, StarMul.star_mul, star_pow, star_inv₀,
        star_natCast, ← hm2_real]
      field_simp [hJ₀c]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have h08 : term aR T6_08 = star (term aF T6_08) := by
    dsimp only [term]; rw [hcp_eval, hcp_eval, cactusBlocks_T6_08, krewerasBlocks_T6_08]
    simp only [cumulantListProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one, hkw1, hkw2]
    have hc2 : ∀ (x y : Fin 6) (a : Fin 6 → Fin J₀),
        (fun i : Fin 2 => a (([x, y] : List (Fin 6)).get i)) = ![a x, a y] :=
      fun x y a => by funext i; fin_cases i <;> rfl
    simp only [hc2, haF0, haF1, haF2, haF3, haF4, haF5, haR0, haR1, haR2, haR3, haR4, haR5]
    by_cases h1 : α₂ = α₄ <;> by_cases h2 : α₁ = α₅
    · simp only [h1, h2, ite_true, Nat.reduceAdd, StarMul.star_mul, star_pow, star_inv₀,
        star_natCast, ← hm2_real]
      field_simp [hJ₀c]
    · simp [h1, h2, eq_comm]
    · simp [h1, h2, eq_comm]
    · simp [h1, h2, eq_comm]
  have h09_13 : term aR T6_09 + term aR T6_13 = star (term aF T6_09 + term aF T6_13) := by
    have hA : term aR T6_09 = star (term aF T6_09) := by
      dsimp only [term]; rw [hcp_eval, hcp_eval, cactusBlocks_T6_09, krewerasBlocks_T6_09]
      simp only [cumulantListProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.length_cons, List.length_nil, mul_one, hkw1, hkw2]
      have hc2 : ∀ (x y : Fin 6) (a : Fin 6 → Fin J₀),
          (fun i : Fin 2 => a (([x, y] : List (Fin 6)).get i)) = ![a x, a y] :=
        fun x y a => by funext i; fin_cases i <;> rfl
      have hc4 : ∀ (x y z w : Fin 6) (a : Fin 6 → Fin J₀),
          (fun i : Fin 4 => a (([x, y, z, w] : List (Fin 6)).get i)) = ![a x, a y, a z, a w] :=
        fun x y z w a => by funext i; fin_cases i <;> rfl
      simp only [hc2, hc4, haF0, haF1, haF2, haF3, haF4, haF5, haR0, haR1, haR2, haR3, haR4, haR5]
      by_cases h1 : α₁ = α₅
      · simp only [h1, ite_true, Nat.reduceAdd, StarMul.star_mul, star_pow, star_inv₀,
          star_natCast, ← hm2_real, ← hm4_rev]
        field_simp [hJ₀c]
      · simp [h1, eq_comm]
    have hB : term aR T6_13 = star (term aF T6_13) := by
      dsimp only [term]; rw [hcp_eval, hcp_eval, cactusBlocks_T6_13, krewerasBlocks_T6_13]
      simp only [cumulantListProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.length_cons, List.length_nil, mul_one, hkw1, hkw2]
      have hc2 : ∀ (x y : Fin 6) (a : Fin 6 → Fin J₀),
          (fun i : Fin 2 => a (([x, y] : List (Fin 6)).get i)) = ![a x, a y] :=
        fun x y a => by funext i; fin_cases i <;> rfl
      have hc4 : ∀ (x y z w : Fin 6) (a : Fin 6 → Fin J₀),
          (fun i : Fin 4 => a (([x, y, z, w] : List (Fin 6)).get i)) = ![a x, a y, a z, a w] :=
        fun x y z w a => by funext i; fin_cases i <;> rfl
      simp only [hc2, hc4, haF0, haF1, haF2, haF3, haF4, haF5, haR0, haR1, haR2, haR3, haR4, haR5]
      by_cases h1 : α₂ = α₄
      · simp only [h1, ite_true, Nat.reduceAdd, StarMul.star_mul, star_pow, star_inv₀,
          star_natCast, ← hm2_real, ← hm4_rev]
        field_simp [hJ₀c]
      · simp [h1, eq_comm]
    rw [hA, hB, star_add]
  have h10_12 : term aR T6_10 + term aR T6_12 = star (term aF T6_10 + term aF T6_12) := by
    have hA : term aR T6_10 = star (term aF T6_12) := by
      dsimp only [term]; rw [hcp_eval, hcp_eval, cactusBlocks_T6_10, krewerasBlocks_T6_10,
        cactusBlocks_T6_12, krewerasBlocks_T6_12]
      simp only [cumulantListProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.length_cons, List.length_nil, mul_one, hkw1, hkw2]
      have hc3 : ∀ (x y z : Fin 6) (a : Fin 6 → Fin J₀),
          (fun i : Fin 3 => a (([x, y, z] : List (Fin 6)).get i)) = ![a x, a y, a z] :=
        fun x y z a => by funext i; fin_cases i <;> rfl
      simp only [hc3, haF0, haF1, haF2, haF3, haF4, haF5, haR0, haR1, haR2, haR3, haR4, haR5]
      by_cases h1 : α₁ = α₄
      · simp only [h1, ite_true, Nat.reduceAdd, StarMul.star_mul, star_pow, star_inv₀,
          star_natCast, ← hm3_rev]
        field_simp [hJ₀c]
      · simp [h1, eq_comm]
    have hB : term aR T6_12 = star (term aF T6_10) := by
      dsimp only [term]; rw [hcp_eval, hcp_eval, cactusBlocks_T6_10, krewerasBlocks_T6_10,
        cactusBlocks_T6_12, krewerasBlocks_T6_12]
      simp only [cumulantListProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.length_cons, List.length_nil, mul_one, hkw1, hkw2]
      have hc3 : ∀ (x y z : Fin 6) (a : Fin 6 → Fin J₀),
          (fun i : Fin 3 => a (([x, y, z] : List (Fin 6)).get i)) = ![a x, a y, a z] :=
        fun x y z a => by funext i; fin_cases i <;> rfl
      simp only [hc3, haF0, haF1, haF2, haF3, haF4, haF5, haR0, haR1, haR2, haR3, haR4, haR5]
      by_cases h1 : α₂ = α₅
      · simp only [h1, ite_true, Nat.reduceAdd, StarMul.star_mul, star_pow, star_inv₀,
          star_natCast, ← hm3_rev]
        field_simp [hJ₀c]
      · simp [h1, eq_comm]
    rw [hA, hB, star_add, add_comm]
  have h11_14 : term aR T6_11 + term aR T6_14 = star (term aF T6_11 + term aF T6_14) := by
    have hA : term aR T6_11 = star (term aF T6_14) := by
      dsimp only [term]; rw [hcp_eval, hcp_eval, cactusBlocks_T6_11, krewerasBlocks_T6_11,
        cactusBlocks_T6_14, krewerasBlocks_T6_14]
      simp only [cumulantListProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.length_cons, List.length_nil, mul_one, hkw1, hkw2]
      have hc2 : ∀ (x y : Fin 6) (a : Fin 6 → Fin J₀),
          (fun i : Fin 2 => a (([x, y] : List (Fin 6)).get i)) = ![a x, a y] :=
        fun x y a => by funext i; fin_cases i <;> rfl
      have hc4 : ∀ (x y z w : Fin 6) (a : Fin 6 → Fin J₀),
          (fun i : Fin 4 => a (([x, y, z, w] : List (Fin 6)).get i)) = ![a x, a y, a z, a w] :=
        fun x y z w a => by funext i; fin_cases i <;> rfl
      simp only [hc2, hc4, haF0, haF1, haF2, haF3, haF4, haF5, haR0, haR1, haR2, haR3, haR4, haR5]
      by_cases h1 : α₁ = α₃
      · simp only [h1, ite_true, Nat.reduceAdd, StarMul.star_mul, star_pow, star_inv₀,
          star_natCast, ← hm2_real, ← hm4_rev]
        field_simp [hJ₀c]
      · simp [h1]
    have hB : term aR T6_14 = star (term aF T6_11) := by
      dsimp only [term]; rw [hcp_eval, hcp_eval, cactusBlocks_T6_11, krewerasBlocks_T6_11,
        cactusBlocks_T6_14, krewerasBlocks_T6_14]
      simp only [cumulantListProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.length_cons, List.length_nil, mul_one, hkw1, hkw2]
      have hc2 : ∀ (x y : Fin 6) (a : Fin 6 → Fin J₀),
          (fun i : Fin 2 => a (([x, y] : List (Fin 6)).get i)) = ![a x, a y] :=
        fun x y a => by funext i; fin_cases i <;> rfl
      have hc4 : ∀ (x y z w : Fin 6) (a : Fin 6 → Fin J₀),
          (fun i : Fin 4 => a (([x, y, z, w] : List (Fin 6)).get i)) = ![a x, a y, a z, a w] :=
        fun x y z w a => by funext i; fin_cases i <;> rfl
      simp only [hc2, hc4, haF0, haF1, haF2, haF3, haF4, haF5, haR0, haR1, haR2, haR3, haR4, haR5]
      by_cases h1 : α₅ = α₃
      · simp only [h1, ite_true, Nat.reduceAdd, StarMul.star_mul, star_pow, star_inv₀,
          star_natCast, ← hm2_real, ← hm4_rev]
        field_simp [hJ₀c]
      · simp [h1]
    rw [hA, hB, star_add, add_comm]
  have h15 : ∀ a : Fin 6 → Fin J₀, term a T6_15 = normCumulantArray J₀ m 6 a := fun a => by
    dsimp only [term]; rw [hcp_eval, cactusBlocks_T6_15, krewerasBlocks_T6_15]
    simp only [cumulantListProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one, hkw1]
    have hc6 : (fun i : Fin 6 => a (([0, 1, 2, 3, 4, 5] : List (Fin 6)).get i)) = a := by
      funext i; fin_cases i <;> rfl
    rw [hc6]; field_simp [hJ₀c]
  have hrev_mom : ((J₀ : ℂ) ^ 5) * coarseCondMoment J₀ m [α₀, α₅, α₄, α₃, α₂, α₁] =
      star (((J₀ : ℂ) ^ 5) * coarseCondMoment J₀ m [α₀, α₁, α₂, α₃, α₄, α₅]) := by
    unfold coarseCondMoment
    have hm := hm_rev α₀ [α₁, α₂, α₃, α₄, α₅]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at hm
    rw [hm, StarMul.star_mul, StarMul.star_mul, star_pow, Complex.star_def, Complex.conj_natCast, ← Complex.star_def]
    ring
  rw [hS_eq α₀ α₅ α₄ α₃ α₂ α₁, hS_eq α₀ α₁ α₂ α₃ α₄ α₅] at hrev_mom
  dsimp only [cactus6List, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hrev_mom
  rw [add_zero, add_zero, h15 aR, h15 aF] at hrev_mom
  have hsum_eq :
      (term aR T6_01 + (term aR T6_02 + term aR T6_05) + (term aR T6_03 + term aR T6_06) + term aR T6_04 +
       term aR T6_07 + term aR T6_08 + (term aR T6_09 + term aR T6_13) + (term aR T6_10 + term aR T6_12) +
       (term aR T6_11 + term aR T6_14)) =
      star (term aF T6_01 + (term aF T6_02 + term aF T6_05) + (term aF T6_03 + term aF T6_06) + term aF T6_04 +
       term aF T6_07 + term aF T6_08 + (term aF T6_09 + term aF T6_13) + (term aF T6_10 + term aF T6_12) +
       (term aF T6_11 + term aF T6_14)) := by
    simp only [star_add]; rw [h01, h02_05, h03_06, h04, h07, h08, h09_13, h10_12, h11_14]
    simp only [star_add]
  have hL : term aR T6_01 + (term aR T6_02 + (term aR T6_03 + (term aR T6_04 + (term aR T6_05 +
      (term aR T6_06 + (term aR T6_07 + (term aR T6_08 + (term aR T6_09 + (term aR T6_10 +
      (term aR T6_11 + (term aR T6_12 + (term aR T6_13 + (term aR T6_14 + normCumulantArray J₀ m 6 aR))))))))))))) =
      (term aR T6_01 + (term aR T6_02 + term aR T6_05) + (term aR T6_03 + term aR T6_06) + term aR T6_04 +
       term aR T6_07 + term aR T6_08 + (term aR T6_09 + term aR T6_13) + (term aR T6_10 + term aR T6_12) +
       (term aR T6_11 + term aR T6_14)) + normCumulantArray J₀ m 6 aR := by ring
  have hR : term aF T6_01 + (term aF T6_02 + (term aF T6_03 + (term aF T6_04 + (term aF T6_05 +
      (term aF T6_06 + (term aF T6_07 + (term aF T6_08 + (term aF T6_09 + (term aF T6_10 +
      (term aF T6_11 + (term aF T6_12 + (term aF T6_13 + (term aF T6_14 + normCumulantArray J₀ m 6 aF))))))))))))) =
      (term aF T6_01 + (term aF T6_02 + term aF T6_05) + (term aF T6_03 + term aF T6_06) + term aF T6_04 +
       term aF T6_07 + term aF T6_08 + (term aF T6_09 + term aF T6_13) + (term aF T6_10 + term aF T6_12) +
       (term aF T6_11 + term aF T6_14)) + normCumulantArray J₀ m 6 aF := by ring
  rw [hL, hR, star_add, hsum_eq] at hrev_mom
  exact add_left_cancel hrev_mom

/-- The six individual complex matrices of `modelDerivSixTermsC` summed over ALL `(u, v)` with weights
`wt : Fin J₀ × Fin J → ℝ` (`I`, `A2`, `A1`, `B`, `OddA`, `OddB`), written directly on basis indices `m, n`. -/
def sixTermMatI {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ} (hJ : 0 < J)
    (wt : Fin J₀ × Fin J → ℝ) (m n : HeadIdx4 h) : ℂ :=
  16 * ∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J, ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
    ((fullDressedBasis4 lam m.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
        (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) *
      fullDressedBasis4 lam n.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
        (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) *
      (wt u * wt v * wt w * wt t) : ℝ) : ℂ)

def sixTermMatA1 {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ} (hJ : 0 < J)
    (wt : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) (idx₁ idx₂ : HeadIdx4 h) : ℂ :=
  16 * ∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J, ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
    ∑ w' : Fin J₀ × Fin J,
      ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
          (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) *
        fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
          (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) *
        (wt u * wt v * wt w * wt t * wt w') : ℝ) : ℂ) *
      normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1]

def sixTermMatA2 {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ} (hJ : 0 < J)
    (wt : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) (idx₁ idx₂ : HeadIdx4 h) : ℂ :=
  16 * ∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J, ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
    ∑ t' : Fin J₀ × Fin J,
      ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
          (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) *
        fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
          (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) *
        (wt u * wt v * wt w * wt t * wt t') : ℝ) : ℂ) *
      normCumulantArray J₀ m 4 ![w.1, t.1, v.1, t'.1]

def sixTermMatB {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ} (hJ : 0 < J)
    (wt : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) (idx₁ idx₂ : HeadIdx4 h) : ℂ :=
  16 * ∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J, ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
    ∑ t' : Fin J₀ × Fin J, ∑ w' : Fin J₀ × Fin J,
      ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
          (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) *
        fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
          (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) *
        (wt u * wt v * wt w * wt t * wt t' * wt w') : ℝ) : ℂ) *
      (normCumulantArray J₀ m 6 ![u.1, w.1, t.1, v.1, t'.1, w'.1] -
       star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1]) *
       normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1])

def sixTermMatOddA {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ} (hJ : 0 < J)
    (wt : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) (idx₁ idx₂ : HeadIdx4 h) : ℂ :=
  16 * ∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J, ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
    ∑ t' : Fin J₀ × Fin J,
      ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ t.2)
          (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) *
        fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
          (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) *
        (wt u * wt v * wt w * wt t * wt t') : ℝ) : ℂ) *
      normCumulantArray J₀ m 3 ![u.1, w.1, t.1] * normCumulantArray J₀ m 3 ![t.1, v.1, t'.1]

def sixTermMatOddB {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ} (hJ : 0 < J)
    (wt : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) (idx₁ idx₂ : HeadIdx4 h) : ℂ :=
  16 * ∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J, ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
    ∑ w' : Fin J₀ × Fin J,
      ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
          (newCellRep hl hJ w.2) (newCellRep hl hJ v.2) *
        fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
          (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) *
        (wt u * wt v * wt w * wt t * wt w') : ℝ) : ℂ) *
      normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, v.1]

/-- Sum of all six all-`(u, v)` matrices on weights `wt`. -/
def sixTermMatAll {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ} (hJ : 0 < J)
    (wt : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) (idx₁ idx₂ : HeadIdx4 h) : ℂ :=
  sixTermMatI hl hJ wt idx₁ idx₂ +
  sixTermMatA2 hl hJ wt m idx₁ idx₂ +
  sixTermMatA1 hl hJ wt m idx₁ idx₂ +
  sixTermMatB hl hJ wt m idx₁ idx₂ +
  sixTermMatOddA hl hJ wt m idx₁ idx₂ +
  sixTermMatOddB hl hJ wt m idx₁ idx₂

/-- Exact sesquilinear expansion of `cellDressedTensor` on `HeadIdx4 h`. -/
theorem cellDressedTensor_eq_sum_basis {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ} (hJ : 0 < J)
    (ξ : HeadIdx4 h → ℂ) (u w t v : Fin J₀ × Fin J) :
    cellDressedTensor hl hJ ξ u w t v =
      ∑ idx : HeadIdx4 h, ξ idx *
        ((fullDressedBasis4 lam idx.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
          (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) := by
  unfold cellDressedTensor profileVal fullDressedBasis4 orthoBasis4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  simp only [Fin.prod_univ_four, Complex.ofReal_mul]
  ring

/-- Exact sesquilinear matrix identity for `∑ u v, modelDerivSixTermsC`:
`(∑ u v, modelDerivSixTermsC hl hJ nCell m χ ξ u v) = ∑ idx₁ idx₂, star (χ idx₁) * sixTermMatAll (nCell/D) m idx₁ idx₂ * ξ idx₂`. -/
theorem sum_modelDerivSixTermsC_eq_sesqui {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) (χ ξ : HeadIdx4 h → ℂ) :
    (∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J, modelDerivSixTermsC hl (D := D) hJ nCell m χ ξ u v) =
      ∑ idx₁ : HeadIdx4 h, ∑ idx₂ : HeadIdx4 h,
        star (χ idx₁) * sixTermMatAll hl hJ (fun z => nCell z / (D : ℝ)) m idx₁ idx₂ * ξ idx₂ := by
  let p (z : Fin J₀ × Fin J) : ℝ := nCell z / (D : ℝ)
  let F (idx : HeadIdx4 h) (u w t v : Fin J₀ × Fin J) : ℝ :=
    fullDressedBasis4 lam idx.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
      (newCellRep hl hJ t.2) (newCellRep hl hJ v.2)
  have hprod : ∀ (u w' t' v w t : Fin J₀ × Fin J) (c : ℂ),
      star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v * c =
      ∑ idx₁ : HeadIdx4 h, ∑ idx₂ : HeadIdx4 h,
        star (χ idx₁) * (((F idx₁ u w' t' v * F idx₂ u w t v : ℝ) : ℂ) * c) * ξ idx₂ := fun u w' t' v w t c => by
    rw [cellDressedTensor_eq_sum_basis, cellDressedTensor_eq_sum_basis, star_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun idx₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    rw [StarMul.star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, Complex.ofReal_mul]
    dsimp only [F]; ring
  -- Expand each of the 6 blocks cleanly WITHOUT unfolding inner sums before splitting!
  unfold modelDerivSixTermsC sixTermMatAll
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  -- Helper: pull `∑ idx₁, ∑ idx₂` out of a `Fin J₀ × Fin J` sum of `star (χ idx₁) * M * ξ idx₂`
  have hpull1 : ∀ (g : (Fin J₀ × Fin J) → HeadIdx4 h → HeadIdx4 h → ℂ),
      (∑ x : Fin J₀ × Fin J, ∑ idx₁ : HeadIdx4 h, ∑ idx₂ : HeadIdx4 h, star (χ idx₁) * g x idx₁ idx₂ * ξ idx₂) =
      ∑ idx₁ : HeadIdx4 h, ∑ idx₂ : HeadIdx4 h, star (χ idx₁) * (∑ x : Fin J₀ × Fin J, g x idx₁ idx₂) * ξ idx₂ := fun g => by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx₂ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  -- Distribute `16 * (p u * p v)` into each of the 6 terms and match term by term!
  have hmatch_I : (∑ u, ∑ v, 16 * ((p u * p v : ℝ) : ℂ) *
        ∑ w, ∑ t, star (cellDressedTensor hl hJ χ u w t v) * cellDressedTensor hl hJ ξ u w t v * (p w : ℂ) * (p t : ℂ)) =
      ∑ idx₁, ∑ idx₂, star (χ idx₁) * sixTermMatI hl hJ p idx₁ idx₂ * ξ idx₂ := by
    unfold sixTermMatI
    have h1 : ∀ u v w t,
        16 * ((p u * p v : ℝ) : ℂ) * (star (cellDressedTensor hl hJ χ u w t v) * cellDressedTensor hl hJ ξ u w t v * (p w : ℂ) * (p t : ℂ)) =
        ∑ idx₁, ∑ idx₂, star (χ idx₁) * (16 * ((F idx₁ u w t v * F idx₂ u w t v * (p u * p v * p w * p t) : ℝ) : ℂ)) * ξ idx₂ :=
      fun u v w t => by
        have hp := hprod u w t v w t (16 * ((p u * p v * p w * p t : ℝ) : ℂ))
        calc _ = star (cellDressedTensor hl hJ χ u w t v) * cellDressedTensor hl hJ ξ u w t v *
                (16 * ((p u * p v * p w * p t : ℝ) : ℂ)) := by push_cast; ring
          _ = _ := hp.trans (Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => by push_cast; ring)
    simp_rw [Finset.mul_sum, h1]
    simp_rw [hpull1, ← Finset.mul_sum]; rfl
  have hmatch_A2 : (∑ u, ∑ v, 16 * ((p u * p v : ℝ) : ℂ) *
        ∑ w, ∑ t, ∑ t', star (cellDressedTensor hl hJ χ u w t' v) * cellDressedTensor hl hJ ξ u w t v *
          (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * normCumulantArray J₀ m 4 ![w.1, t.1, v.1, t'.1]) =
      ∑ idx₁, ∑ idx₂, star (χ idx₁) * sixTermMatA2 hl hJ p m idx₁ idx₂ * ξ idx₂ := by
    unfold sixTermMatA2
    have h1 : ∀ u v w t t',
        16 * ((p u * p v : ℝ) : ℂ) * (star (cellDressedTensor hl hJ χ u w t' v) * cellDressedTensor hl hJ ξ u w t v *
          (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * normCumulantArray J₀ m 4 ![w.1, t.1, v.1, t'.1]) =
        ∑ idx₁, ∑ idx₂, star (χ idx₁) * (16 * (((F idx₁ u w t' v * F idx₂ u w t v *
          (p u * p v * p w * p t * p t') : ℝ) : ℂ) * normCumulantArray J₀ m 4 ![w.1, t.1, v.1, t'.1])) * ξ idx₂ :=
      fun u v w t t' => by
        have hp := hprod u w t' v w t (16 * ((p u * p v * p w * p t * p t' : ℝ) : ℂ) * normCumulantArray J₀ m 4 ![w.1, t.1, v.1, t'.1])
        calc _ = star (cellDressedTensor hl hJ χ u w t' v) * cellDressedTensor hl hJ ξ u w t v *
                (16 * ((p u * p v * p w * p t * p t' : ℝ) : ℂ) * normCumulantArray J₀ m 4 ![w.1, t.1, v.1, t'.1]) := by push_cast; ring
          _ = _ := hp.trans (Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => by push_cast; ring)
    simp_rw [Finset.mul_sum, h1, hpull1, ← Finset.mul_sum]; rfl
  have hmatch_A1 : (∑ u, ∑ v, 16 * ((p u * p v : ℝ) : ℂ) *
        ∑ w, ∑ t, ∑ w', star (cellDressedTensor hl hJ χ u w' t v) * cellDressedTensor hl hJ ξ u w t v *
          (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1]) =
      ∑ idx₁, ∑ idx₂, star (χ idx₁) * sixTermMatA1 hl hJ p m idx₁ idx₂ * ξ idx₂ := by
    unfold sixTermMatA1
    have h1 : ∀ u v w t w',
        16 * ((p u * p v : ℝ) : ℂ) * (star (cellDressedTensor hl hJ χ u w' t v) * cellDressedTensor hl hJ ξ u w t v *
          (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1]) =
        ∑ idx₁, ∑ idx₂, star (χ idx₁) * (16 * (((F idx₁ u w' t v * F idx₂ u w t v *
          (p u * p v * p w * p t * p w') : ℝ) : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1])) * ξ idx₂ :=
      fun u v w t w' => by
        have hp := hprod u w' t v w t (16 * ((p u * p v * p w * p t * p w' : ℝ) : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1])
        calc _ = star (cellDressedTensor hl hJ χ u w' t v) * cellDressedTensor hl hJ ξ u w t v *
                (16 * ((p u * p v * p w * p t * p w' : ℝ) : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1]) := by push_cast; ring
          _ = _ := hp.trans (Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => by push_cast; ring)
    simp_rw [Finset.mul_sum, h1, hpull1, ← Finset.mul_sum]; rfl
  have hmatch_B : (∑ u, ∑ v, 16 * ((p u * p v : ℝ) : ℂ) *
        ∑ w, ∑ t, ∑ t', ∑ w', star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
          (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * (p w' : ℂ) *
          (normCumulantArray J₀ m 6 ![u.1, w.1, t.1, v.1, t'.1, w'.1] -
           star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1]) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1])) =
      ∑ idx₁, ∑ idx₂, star (χ idx₁) * sixTermMatB hl hJ p m idx₁ idx₂ * ξ idx₂ := by
    unfold sixTermMatB
    have h1 : ∀ u v w t t' w',
        16 * ((p u * p v : ℝ) : ℂ) * (star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
          (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * (p w' : ℂ) *
          (normCumulantArray J₀ m 6 ![u.1, w.1, t.1, v.1, t'.1, w'.1] -
           star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1]) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1])) =
        ∑ idx₁, ∑ idx₂, star (χ idx₁) * (16 * (((F idx₁ u w' t' v * F idx₂ u w t v *
          (p u * p v * p w * p t * p t' * p w') : ℝ) : ℂ) *
          (normCumulantArray J₀ m 6 ![u.1, w.1, t.1, v.1, t'.1, w'.1] -
           star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1]) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1]))) * ξ idx₂ :=
      fun u v w t t' w' => by
        have hp := hprod u w' t' v w t (16 * ((p u * p v * p w * p t * p t' * p w' : ℝ) : ℂ) *
          (normCumulantArray J₀ m 6 ![u.1, w.1, t.1, v.1, t'.1, w'.1] -
           star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1]) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1]))
        calc _ = star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
                (16 * ((p u * p v * p w * p t * p t' * p w' : ℝ) : ℂ) *
                  (normCumulantArray J₀ m 6 ![u.1, w.1, t.1, v.1, t'.1, w'.1] -
                   star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1]) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1])) := by push_cast; ring
          _ = _ := hp.trans (Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => by push_cast; ring)
    simp_rw [Finset.mul_sum, h1, hpull1, ← Finset.mul_sum]; rfl
  have hmatch_OddA : (∑ u, ∑ v, 16 * ((p u * p v : ℝ) : ℂ) *
        ∑ w, ∑ t, ∑ t', star (cellDressedTensor hl hJ χ u t t' v) * cellDressedTensor hl hJ ξ u w t v *
          (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) *
          normCumulantArray J₀ m 3 ![u.1, w.1, t.1] * normCumulantArray J₀ m 3 ![t.1, v.1, t'.1]) =
      ∑ idx₁, ∑ idx₂, star (χ idx₁) * sixTermMatOddA hl hJ p m idx₁ idx₂ * ξ idx₂ := by
    unfold sixTermMatOddA
    have h1 : ∀ u v w t t',
        16 * ((p u * p v : ℝ) : ℂ) * (star (cellDressedTensor hl hJ χ u t t' v) * cellDressedTensor hl hJ ξ u w t v *
          (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) *
          normCumulantArray J₀ m 3 ![u.1, w.1, t.1] * normCumulantArray J₀ m 3 ![t.1, v.1, t'.1]) =
        ∑ idx₁, ∑ idx₂, star (χ idx₁) * (16 * (((F idx₁ u t t' v * F idx₂ u w t v *
          (p u * p v * p w * p t * p t') : ℝ) : ℂ) *
          normCumulantArray J₀ m 3 ![u.1, w.1, t.1] * normCumulantArray J₀ m 3 ![t.1, v.1, t'.1])) * ξ idx₂ :=
      fun u v w t t' => by
        have hp := hprod u t t' v w t (16 * ((p u * p v * p w * p t * p t' : ℝ) : ℂ) *
          normCumulantArray J₀ m 3 ![u.1, w.1, t.1] * normCumulantArray J₀ m 3 ![t.1, v.1, t'.1])
        calc _ = star (cellDressedTensor hl hJ χ u t t' v) * cellDressedTensor hl hJ ξ u w t v *
                (16 * ((p u * p v * p w * p t * p t' : ℝ) : ℂ) *
                  normCumulantArray J₀ m 3 ![u.1, w.1, t.1] * normCumulantArray J₀ m 3 ![t.1, v.1, t'.1]) := by push_cast; ring
          _ = _ := hp.trans (Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => by push_cast; ring)
    simp_rw [Finset.mul_sum, h1, hpull1, ← Finset.mul_sum]; rfl
  have hmatch_OddB : (∑ u, ∑ v, 16 * ((p u * p v : ℝ) : ℂ) *
        ∑ w, ∑ t, ∑ w', star (cellDressedTensor hl hJ χ u w' w v) * cellDressedTensor hl hJ ξ u w t v *
          (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) *
          normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, v.1]) =
      ∑ idx₁, ∑ idx₂, star (χ idx₁) * sixTermMatOddB hl hJ p m idx₁ idx₂ * ξ idx₂ := by
    unfold sixTermMatOddB
    have h1 : ∀ u v w t w',
        16 * ((p u * p v : ℝ) : ℂ) * (star (cellDressedTensor hl hJ χ u w' w v) * cellDressedTensor hl hJ ξ u w t v *
          (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) *
          normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, v.1]) =
        ∑ idx₁, ∑ idx₂, star (χ idx₁) * (16 * (((F idx₁ u w' w v * F idx₂ u w t v *
          (p u * p v * p w * p t * p w') : ℝ) : ℂ) *
          normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, v.1])) * ξ idx₂ :=
      fun u v w t w' => by
        have hp := hprod u w' w v w t (16 * ((p u * p v * p w * p t * p w' : ℝ) : ℂ) *
          normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, v.1])
        calc _ = star (cellDressedTensor hl hJ χ u w' w v) * cellDressedTensor hl hJ ξ u w t v *
                (16 * ((p u * p v * p w * p t * p w' : ℝ) : ℂ) *
                  normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, v.1]) := by push_cast; ring
          _ = _ := hp.trans (Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => by push_cast; ring)
    simp_rw [Finset.mul_sum, h1, hpull1, ← Finset.mul_sum]; rfl
  rw [hmatch_I, hmatch_A2, hmatch_A1, hmatch_B, hmatch_OddA, hmatch_OddB]

/-- Helper: uniform pointwise bound on `fullDressedBasis4 lam idx.val` on `[-a, a]^4`. -/
theorem fullDressedBasis4_abs_le_head {lam : ℝ} (hl : 0 < lam) {h : ℕ} (idx : HeadIdx4 h)
    {x₀ x₁ x₂ x₃ : ℝ}
    (h0 : x₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (h1 : x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (h2 : x₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (h3 : x₃ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    |fullDressedBasis4 lam idx.val x₀ x₁ x₂ x₃| ≤
      (nativeG4_chebRep hl).norm * (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ 4 := by
  have hR : 1 < chebR lam := chebR_gt_one hl
  have hG := (nativeG4_chebRep hl).eval_abs_le hl hR.le (xs := ![x₀, x₁, x₂, x₃])
    (fun i => by fin_cases i; exact h0; exact h1; exact h2; exact h3)
  have hGnn : 0 ≤ (nativeG4_chebRep hl).norm := (nativeG4_chebRep hl).norm_nonneg (by linarith)
  have hE : |orthoBasis4 lam idx.val ![x₀, x₁, x₂, x₃]| ≤ (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ 4 := by
    unfold orthoBasis4; rw [Finset.abs_prod]
    calc ∏ i : Fin 4, |orthoQHermite lam (idx.val i) (![x₀, x₁, x₂, x₃] i)|
        ≤ ∏ _i : Fin 4, (qHermiteConst lam * ((h : ℝ) + 1)) :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => by
            have hi : idx.val i ≤ h :=
              (Finset.single_le_sum (f := fun t => idx.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
                (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property)
            have hmem : (![x₀, x₁, x₂, x₃] : Fin 4 → ℝ) i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
              fin_cases i; exact h0; exact h1; exact h2; exact h3
            exact (orthoQHermite_abs_le hl (idx.val i) hmem).trans
              (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hi 1) (qHermiteConst_pos hl).le)
      _ = (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ 4 := by rw [Finset.prod_const, Finset.card_fin, mul_pow]
  unfold fullDressedBasis4; rw [abs_mul]
  exact (mul_le_mul hG hE (abs_nonneg _) hGnn).trans_eq (by ring)

/-- Telescoping `ℓ¹` bound for product probability weights on `Fin r → α`. -/
private theorem sum_prod_sub_prod_abs_le {α : Type*} [Fintype α]
    (p q : α → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hp1 : (∑ x, p x) ≤ 1) (hq1 : (∑ x, q x) ≤ 1) :
    ∀ r : ℕ, (∑ xs : Fin r → α, |∏ i : Fin r, p (xs i) - ∏ i : Fin r, q (xs i)|) ≤
      (r : ℝ) * ∑ x, |p x - q x|
  | 0 => by simp
  | r + 1 => by
    let e : (α × (Fin r → α)) ≃ (Fin (r + 1) → α) :=
      { toFun := fun q => Fin.cons q.1 q.2
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun ⟨a, xs⟩ => by simp
        right_inv := fun f => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hprod_p : ∀ (a : α) (xs : Fin r → α),
        (∏ i : Fin (r + 1), p (e (a, xs) i)) = p a * ∏ i : Fin r, p (xs i) := fun a xs => by
      rw [Fin.prod_univ_succ]; simp [e]
    have hprod_q : ∀ (a : α) (xs : Fin r → α),
        (∏ i : Fin (r + 1), q (e (a, xs) i)) = q a * ∏ i : Fin r, q (xs i) := fun a xs => by
      rw [Fin.prod_univ_succ]; simp [e]
    have htri : ∀ (a : α) (xs : Fin r → α),
        |∏ i : Fin (r + 1), p (e (a, xs) i) - ∏ i : Fin (r + 1), q (e (a, xs) i)| ≤
          |p a - q a| * (∏ i : Fin r, p (xs i)) + q a * |∏ i : Fin r, p (xs i) - ∏ i : Fin r, q (xs i)| :=
      fun a xs => by
        rw [hprod_p, hprod_q]
        have heq : p a * (∏ i : Fin r, p (xs i)) - q a * (∏ i : Fin r, q (xs i)) =
            (p a - q a) * (∏ i : Fin r, p (xs i)) + q a * ((∏ i : Fin r, p (xs i)) - (∏ i : Fin r, q (xs i))) := by ring
        rw [heq]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => hp _), abs_of_nonneg (hq a)]
    have hPsum : (∑ xs : Fin r → α, ∏ i : Fin r, p (xs i)) ≤ 1 := by
      have h1 : (∑ xs : Fin r → α, ∏ i : Fin r, p (xs i)) = (∑ x : α, p x) ^ r := by
        simpa [Finset.prod_const, Finset.card_fin] using
          (Fintype.prod_sum (fun (_ : Fin r) (x : α) => p x)).symm
      rw [h1]; exact pow_le_one₀ (Finset.sum_nonneg fun x _ => hp x) hp1
    have ih := sum_prod_sub_prod_abs_le p q hp hq hp1 hq1 r
    calc ∑ a : α, ∑ xs : Fin r → α, |∏ i : Fin (r + 1), p (e (a, xs) i) - ∏ i : Fin (r + 1), q (e (a, xs) i)|
        ≤ ∑ a : α, ∑ xs : Fin r → α,
            (|p a - q a| * (∏ i : Fin r, p (xs i)) + q a * |∏ i : Fin r, p (xs i) - ∏ i : Fin r, q (xs i)|) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun xs _ => htri a xs
      _ = (∑ a : α, |p a - q a|) * (∑ xs : Fin r → α, ∏ i : Fin r, p (xs i)) +
          (∑ a : α, q a) * (∑ xs : Fin r → α, |∏ i : Fin r, p (xs i) - ∏ i : Fin r, q (xs i)|) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (∑ a : α, |p a - q a|) * 1 + 1 * ((r : ℝ) * ∑ a : α, |p a - q a|) :=
          add_le_add (mul_le_mul_of_nonneg_left hPsum (Finset.sum_nonneg fun _ _ => abs_nonneg _))
            (mul_le_mul hq1 ih (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_one)
      _ = ((r + 1 : ℕ) : ℝ) * ∑ a : α, |p a - q a| := by push_cast; ring

set_option maxHeartbeats 3000000 in
/-- **Full `E_fast` Reduction (`modelDerivForm` → `sixTermMatAll` on `wtPM_pos`):**
replaces `κ₂` by `1` (`O(n₀⁻²)`), restores the `u = v` diagonal (`O(J⁻¹ + δ_PM)`), and replaces
`nCell / D` by `wtPM_pos` (`O(δ_PM)`), all at pure `E_fast` cost with NO `J₀` loss! -/
theorem modelDerivOpRaw_sub_sixTermMatAll_wtPM_hs_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_fast : ℝ, 0 < C_fast ∧ ∀ {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
      (hJ₀D : J₀ ∣ D) {τ b : ℝ}, 1 ≤ τ → 0 < b → τ * b ≤ 1 →
      ∀ (nCell : Fin J₀ × Fin J → ℝ) (hnn : ∀ z, 0 ≤ nCell z) (hsum : (∑ z, nCell z) = (D : ℝ))
      (m : List (Fin J₀) → ℂ)
      (hm_cyc : ∀ L₁ L₂, m (L₁ ++ L₂) = m (L₂ ++ L₁))
      (hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
      (hm2 : ∀ α β : Fin J₀, normCumulantArray J₀ m 2 ![α, β] =
        1 - if α = β then (((D / J₀ : ℕ) : ℝ) ^ 2 : ℂ)⁻¹ else 0)
      (hm4_rev : ∀ α₀ α₁ α₂ α₃ : Fin J₀,
        normCumulantArray J₀ m 4 ![α₀, α₃, α₂, α₁] = star (normCumulantArray J₀ m 4 ![α₀, α₁, α₂, α₃]))
      (h : ℕ) (ξ : HeadIdx4 h → ℂ),
        let ε_3 := projEntryNorm (normCumulantArray J₀ m 3)
        let ε_4 := projEntryNorm (fun αs => normCumulantArray J₀ m 4 αs - nativeCumulantCellAvg hl hJ₀ 4 αs)
        let ε_6 := projEntryNorm (fun αs => normCumulantArray J₀ m 6 αs - nativeCumulantCellAvg hl hJ₀ 6 αs)
        let δ_PM := ∑ u : Fin J₀ × Fin J, |nCell u / (D : ℝ) - wtPM_pos hl hJ₀ hJ τ b u|
        hsNorm s (fun idx₁ : HeadIdx4 h =>
          opOfBilinRaw (modelDerivForm hl (D := D) hJ nCell m) ξ idx₁ -
          ∑ idx₂ : HeadIdx4 h, sixTermMatAll hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ * ξ idx₂) ≤
          C_fast * ((h : ℝ) + 1) ^ (4 * s + 16) * (1 + ε_3 ^ 2 + ε_4 ^ 2 + ε_6) *
            (δ_PM + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + (J : ℝ)⁻¹) * hsNorm s ξ := by
  let cG4 := nativeG4_chebRep hl
  let cK4 := nativeQCumulant_chebRep hl 4
  let cK6 := nativeQCumulant_chebRep hl 6
  have hR : 1 < chebR lam := chebR_gt_one hl
  have hcG4_nn : 0 ≤ cG4.norm := cG4.norm_nonneg (by linarith)
  have hcK4_nn : 0 ≤ cK4.norm := cK4.norm_nonneg (by linarith)
  have hcK6_nn : 0 ≤ cK6.norm := cK6.norm_nonneg (by linarith)
  let M_F : ℝ := cG4.norm * (qHermiteConst lam) ^ 4
  have hMF_nn : 0 ≤ M_F := mul_nonneg hcG4_nn (pow_nonneg (qHermiteConst_pos hl).le 4)
  let K_nat : ℝ := max cK4.norm cK6.norm + 1
  have hKnat_pos : 0 < K_nat := by dsimp only [K_nat]; positivity
  -- Uniform constant covering all 3 steps (flat-`κ₂`, diagonal `u = v`, and `p → wtPM_pos` telescoping):
  let C_fast : ℝ := 16 * M_F ^ 2 * (10000 * K_nat ^ 6 + 100) + 1
  refine ⟨C_fast, by dsimp only [C_fast]; positivity,
    fun {D J₀ J} hD hJ₀ hJ hJ₀D {τ b} hτ hb hθ1 nCell hnn hsum m hm_cyc hm1 hm2 hm4_rev h ξ => ?_⟩
  intro ε_3 ε_4 ε_6 δ_PM
  have hτ0 : 0 ≤ τ := by linarith
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hD_eq : D = J₀ * (D / J₀) := (Nat.mul_div_cancel' hJ₀D).symm
  have hn0_pos : 0 < D / J₀ := Nat.div_pos (Nat.le_of_dvd hD hJ₀D) hJ₀
  let p (z : Fin J₀ × Fin J) : ℝ := nCell z / (D : ℝ)
  have hp_nn : ∀ z, 0 ≤ p z := fun z => div_nonneg (hnn z) hD_pos.le
  have hp_sum : (∑ z : Fin J₀ × Fin J, p z) = 1 := by
    dsimp only [p]; rw [← Finset.sum_div, hsum, div_self hD_pos.ne']
  have hwt_nn : ∀ z, 0 ≤ wtPM_pos hl hJ₀ hJ τ b z := fun z => wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb z
  have hwt_sum : (∑ z : Fin J₀ × Fin J, wtPM_pos hl hJ₀ hJ τ b z) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    calc ∑ α : Fin J₀, ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a)
        ≤ ∑ _α : Fin J₀, (J₀ : ℝ)⁻¹ := Finset.sum_le_sum fun α _ => wtPM_pos_sum_new_le hl hJ₀ hJ hτ0 hb α
      _ = 1 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hJ₀.ne')]
  have hε3_nn : 0 ≤ ε_3 := projEntryNorm_nonneg _
  have hε4_nn : 0 ≤ ε_4 := projEntryNorm_nonneg _
  have hε6_nn : 0 ≤ ε_6 := projEntryNorm_nonneg _
  have hδ_nn : 0 ≤ δ_PM := Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- Pointwise bounds on `κ₂, κ₃, κ₄, κ₆`:
  have hk2_bd : ∀ αs : Fin 2 → Fin J₀, ‖normCumulantArray J₀ m 2 αs‖ ≤ 2 := fun αs => by
    have hα : αs = ![αs 0, αs 1] := by ext i; fin_cases i <;> rfl
    rw [hα, hm2]; split_ifs
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_inv]
      have h1 : (1 : ℝ) ≤ ((D / J₀ : ℕ) : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn0_pos)
      have hn : ‖((((D / J₀ : ℕ) : ℝ) ^ 2 : ℝ) : ℂ)‖ = ((D / J₀ : ℕ) : ℝ) ^ 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have hn' : ‖(((D / J₀ : ℕ) : ℝ) ^ 2 : ℂ)‖ = ((D / J₀ : ℕ) : ℝ) ^ 2 := by
        simpa [Complex.ofReal_pow] using hn
      rw [hn']; linarith [inv_le_one_of_one_le₀ h1]
    · simp
  have hk2_sub : ∀ αs : Fin 2 → Fin J₀, ‖normCumulantArray J₀ m 2 αs - 1‖ ≤ (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ := fun αs => by
    have hα : αs = ![αs 0, αs 1] := by ext i; fin_cases i <;> rfl
    rw [hα, hm2]; split_ifs
    · simp only [sub_sub_cancel_left, norm_neg, norm_inv]
      have hn : ‖(((D / J₀ : ℕ) : ℝ) ^ 2 : ℂ)‖ = ((D / J₀ : ℕ) : ℝ) ^ 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      rw [hn]
    · simp
  have hk3_bd : ∀ αs : Fin 3 → Fin J₀, ‖normCumulantArray J₀ m 3 αs‖ ≤ ε_3 :=
    fun αs => norm_le_projEntryNorm _ αs
  have hk4_bd : ∀ αs : Fin 4 → Fin J₀, ‖normCumulantArray J₀ m 4 αs‖ ≤ K_nat + ε_4 := fun αs => by
    have h1 : ‖normCumulantArray J₀ m 4 αs‖ ≤ ‖nativeCumulantCellAvg hl hJ₀ 4 αs‖ +
        ‖normCumulantArray J₀ m 4 αs - nativeCumulantCellAvg hl hJ₀ 4 αs‖ := by
      have h := norm_add_le (nativeCumulantCellAvg hl hJ₀ 4 αs)
        (normCumulantArray J₀ m 4 αs - nativeCumulantCellAvg hl hJ₀ 4 αs)
      rwa [add_sub_cancel] at h
    have h2 := nativeCumulantCellAvg_norm_le hl hJ₀ (by omega) αs
    have h3 : ‖normCumulantArray J₀ m 4 αs - nativeCumulantCellAvg hl hJ₀ 4 αs‖ ≤ ε_4 :=
      norm_le_projEntryNorm (fun βs => normCumulantArray J₀ m 4 βs - nativeCumulantCellAvg hl hJ₀ 4 βs) αs
    have h4 : cK4.norm ≤ K_nat := by dsimp only [K_nat]; linarith [le_max_left cK4.norm cK6.norm]
    linarith
  have hk6_bd : ∀ αs : Fin 6 → Fin J₀, ‖normCumulantArray J₀ m 6 αs‖ ≤ K_nat + ε_6 := fun αs => by
    have h1 : ‖normCumulantArray J₀ m 6 αs‖ ≤ ‖nativeCumulantCellAvg hl hJ₀ 6 αs‖ +
        ‖normCumulantArray J₀ m 6 αs - nativeCumulantCellAvg hl hJ₀ 6 αs‖ := by
      have h := norm_add_le (nativeCumulantCellAvg hl hJ₀ 6 αs)
        (normCumulantArray J₀ m 6 αs - nativeCumulantCellAvg hl hJ₀ 6 αs)
      rwa [add_sub_cancel] at h
    have h2 := nativeCumulantCellAvg_norm_le hl hJ₀ (by omega) αs
    have h3 : ‖normCumulantArray J₀ m 6 αs - nativeCumulantCellAvg hl hJ₀ 6 αs‖ ≤ ε_6 :=
      norm_le_projEntryNorm (fun βs => normCumulantArray J₀ m 6 βs - nativeCumulantCellAvg hl hJ₀ 6 βs) αs
    have h4 : cK6.norm ≤ K_nat := by dsimp only [K_nat]; linarith [le_max_right cK4.norm cK6.norm]
    linarith
  -- Step 1: Express `opOfBilinRaw modelDerivForm - sixTermMatAll wtPM` as a matrix operator `M_err`
  -- by decomposing into: (A) `modelDerivForm - modelDerivFormFlat`, (B) `u = v` diagonal of `sixTermMatAll p`,
  -- and (C) `sixTermMatAll p - sixTermMatAll wtPM`!
  have hF_bd : ∀ (idx : HeadIdx4 h) (a b c d : Fin J₀ × Fin J),
      |fullDressedBasis4 lam idx.val (newCellRep hl hJ a.2) (newCellRep hl hJ b.2)
        (newCellRep hl hJ c.2) (newCellRep hl hJ d.2)| ≤ M_F * ((h : ℝ) + 1) ^ 4 := fun idx a b c d =>
    fullDressedBasis4_abs_le_head hl idx (newCellRep_mem hl hJ a.2) (newCellRep_mem hl hJ b.2)
      (newCellRep_mem hl hJ c.2) (newCellRep_mem hl hJ d.2)
  -- Express `modelDerivForm` and `modelDerivFormFlat` via sesquilinear matrices `M_full`, `M_flat`:
  let M_full (idx₁ idx₂ : HeadIdx4 h) : ℂ :=
    ∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J,
      if u ≠ v ∧ 0 < p u ∧ 0 < p v then
        16 * (∑ w, ∑ t, ∑ t', ∑ w',
          ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
              (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) *
            fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
              (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
          geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w']) -
        16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
          (∑ w', ∑ t', ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
              (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
            star (geodesicWordMean (D / J₀) nCell m [.joint u, .joint w', .joint t', .joint v])) *
          (∑ w, ∑ t, ((fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
              (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
            geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v])
      else 0
  let M_flat (idx₁ idx₂ : HeadIdx4 h) : ℂ :=
    ∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J,
      if u ≠ v ∧ 0 < p u ∧ 0 < p v then
        16 * (∑ w, ∑ t, ∑ t', ∑ w',
          ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
              (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) *
            fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
              (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
          geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v, t', w']) -
        16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
          (∑ w', ∑ t', ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
              (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
            star (geodesicWordMeanFlat (D := D) nCell m ![u, w', t', v])) *
          (∑ w, ∑ t, ((fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
              (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
            geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v])
      else 0
  let M_diag (idx₁ idx₂ : HeadIdx4 h) : ℂ :=
    ∑ u : Fin J₀ × Fin J,
      16 * ((p u * p u : ℝ) : ℂ) * (
        (∑ w, ∑ t, ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) *
          fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) * (p w * p t) : ℝ) : ℂ)) +
        (∑ w, ∑ t, ∑ t', ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t'.2) (newCellRep hl hJ u.2) *
          fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) * (p w * p t * p t') : ℝ) : ℂ) *
          normCumulantArray J₀ m 4 ![w.1, t.1, u.1, t'.1]) +
        (∑ w, ∑ t, ∑ w', ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) *
          fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) * (p w * p t * p w') : ℝ) : ℂ) *
          normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1]) +
        (∑ w, ∑ t, ∑ t', ∑ w', ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
            (newCellRep hl hJ t'.2) (newCellRep hl hJ u.2) *
          fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) * (p w * p t * p t' * p w') : ℝ) : ℂ) *
          (normCumulantArray J₀ m 6 ![u.1, w.1, t.1, u.1, t'.1, w'.1] -
           star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, u.1]) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, u.1])) +
        (∑ w, ∑ t, ∑ t', ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ t.2)
            (newCellRep hl hJ t'.2) (newCellRep hl hJ u.2) *
          fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) * (p w * p t * p t') : ℝ) : ℂ) *
          normCumulantArray J₀ m 3 ![u.1, w.1, t.1] * normCumulantArray J₀ m 3 ![t.1, u.1, t'.1]) +
        (∑ w, ∑ t, ∑ w', ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
            (newCellRep hl hJ w.2) (newCellRep hl hJ u.2) *
          fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) * (p w * p t * p w') : ℝ) : ℂ) *
          normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, u.1]))
  have hfull_sesqui : ∀ χ η, modelDerivForm hl (D := D) hJ nCell m χ η =
      (∑ idx₁ : HeadIdx4 h, ∑ idx₂ : HeadIdx4 h, star (χ idx₁) * M_full idx₁ idx₂ * η idx₂).re := fun χ η => by
    unfold modelDerivForm modelGammaBilin modelAMat
    have hpull : ∀ (g : (Fin J₀ × Fin J) → HeadIdx4 h → HeadIdx4 h → ℂ),
        (∑ x : Fin J₀ × Fin J, ∑ idx₁ : HeadIdx4 h, ∑ idx₂ : HeadIdx4 h, star (χ idx₁) * g x idx₁ idx₂ * η idx₂) =
        ∑ idx₁ : HeadIdx4 h, ∑ idx₂ : HeadIdx4 h, star (χ idx₁) * (∑ x : Fin J₀ × Fin J, g x idx₁ idx₂) * η idx₂ := fun g => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx₂ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    -- Push `(p u * p v) * (z₁.re - z₂.re) = ((p u * p v : ℂ) * (z₁ - z₂)).re` and cancel `(p u * p v)`!
    have hterm : ∀ u v : Fin J₀ × Fin J,
        (p u * p v) * ((if u ≠ v ∧ 0 < p u ∧ 0 < p v then
            16 * (((p u * p v : ℝ) : ℂ))⁻¹ * ∑ w, ∑ t, ∑ t', ∑ w',
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ η u w t v *
              geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] else 0).re -
          (star (if u ≠ v ∧ 0 < p u ∧ 0 < p v then
            4 * (((p u * p v : ℝ) : ℂ))⁻¹ * ∑ w', ∑ t',
              cellDressedTensor hl hJ χ u w' t' v * geodesicWordMean (D / J₀) nCell m [.joint u, .joint w', .joint t', .joint v] else 0) *
          (if u ≠ v ∧ 0 < p u ∧ 0 < p v then
            4 * (((p u * p v : ℝ) : ℂ))⁻¹ * ∑ w, ∑ t,
              cellDressedTensor hl hJ η u w t v * geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v] else 0)).re) =
        (∑ idx₁, ∑ idx₂, star (χ idx₁) *
          (if u ≠ v ∧ 0 < p u ∧ 0 < p v then
            16 * (∑ w, ∑ t, ∑ t', ∑ w',
              ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                  (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) *
                fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                  (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
              geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w']) -
            16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
              (∑ w', ∑ t', ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                  (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                star (geodesicWordMean (D / J₀) nCell m [.joint u, .joint w', .joint t', .joint v])) *
              (∑ w, ∑ t, ((fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                  (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v])
          else 0) * η idx₂).re := by
      intro u v
      by_cases hcond : u ≠ v ∧ 0 < p u ∧ 0 < p v
      · simp only [if_pos hcond]; rw [← Complex.sub_re]
        have hpu : ((p u * p v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hcond.2.1 hcond.2.2).ne'
        have hre_r : ∀ (r : ℝ) (z : ℂ), r * z.re = ((r : ℂ) * z).re := fun r z => by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hre_r]; congr 1
        have hst : star ((p u * p v : ℝ) : ℂ) = ((p u * p v : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        have hst4 : star (4 : ℂ) = 4 := by simp
        have hcancel : ((p u * p v : ℝ) : ℂ) *
            (16 * (((p u * p v : ℝ) : ℂ))⁻¹ * ∑ w, ∑ t, ∑ t', ∑ w',
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ η u w t v *
                geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] -
            star (4 * (((p u * p v : ℝ) : ℂ))⁻¹ * ∑ w', ∑ t',
              cellDressedTensor hl hJ χ u w' t' v * geodesicWordMean (D / J₀) nCell m [.joint u, .joint w', .joint t', .joint v]) *
            (4 * (((p u * p v : ℝ) : ℂ))⁻¹ * ∑ w, ∑ t,
              cellDressedTensor hl hJ η u w t v * geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v])) =
            16 * (∑ w, ∑ t, ∑ t', ∑ w',
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ η u w t v *
                geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w']) -
            16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
              (∑ w', ∑ t', star (cellDressedTensor hl hJ χ u w' t' v) *
                star (geodesicWordMean (D / J₀) nCell m [.joint u, .joint w', .joint t', .joint v])) *
              (∑ w, ∑ t, cellDressedTensor hl hJ η u w t v *
                geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v]) := by
          simp only [StarMul.star_mul, star_sum, star_inv₀, hst, hst4]
          have hswap : (∑ w', ∑ t', star (geodesicWordMean (D / J₀) nCell m [.joint u, .joint w', .joint t', .joint v]) *
                star (cellDressedTensor hl hJ χ u w' t' v)) =
              ∑ w', ∑ t', star (cellDressedTensor hl hJ χ u w' t' v) *
                star (geodesicWordMean (D / J₀) nCell m [.joint u, .joint w', .joint t', .joint v]) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
          rw [hswap]
          field_simp [hpu]; ring
        rw [hcancel]
        simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
        congr 1
        · simp_rw [cellDressedTensor_eq_sum_basis, star_sum, StarMul.star_mul, Complex.star_def,
            Complex.conj_ofReal, ← Complex.star_def]
          simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          have hpull4 : ∀ (g : (Fin J₀ × Fin J) → (Fin J₀ × Fin J) → (Fin J₀ × Fin J) → (Fin J₀ × Fin J) →
              HeadIdx4 h → HeadIdx4 h → ℂ),
              (∑ w, ∑ t, ∑ t', ∑ w', ∑ idx₁, ∑ idx₂, g w t t' w' idx₁ idx₂) =
              ∑ idx₁, ∑ idx₂, ∑ w, ∑ t, ∑ t', ∑ w', g w t t' w' idx₁ idx₂ := fun g => by
            trans (∑ w, ∑ t, ∑ t', ∑ idx₁, ∑ idx₂, ∑ w', g w t t' w' idx₁ idx₂)
            · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_comm
            · trans (∑ w, ∑ t, ∑ idx₁, ∑ idx₂, ∑ t', ∑ w', g w t t' w' idx₁ idx₂)
              · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_comm
              · trans (∑ w, ∑ idx₁, ∑ idx₂, ∑ t, ∑ t', ∑ w', g w t t' w' idx₁ idx₂)
                · refine Finset.sum_congr rfl fun w _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_comm
                · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_comm
          rw [hpull4]
          refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ =>
            Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ =>
              Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun w' _ => by push_cast; ring
        · let S1 : HeadIdx4 h → ℂ := fun idx₁ => ∑ w', ∑ t',
            ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
              (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
            star (geodesicWordMean (D / J₀) nCell m [.joint u, .joint w', .joint t', .joint v])
          let S2 : HeadIdx4 h → ℂ := fun idx₂ => ∑ w, ∑ t,
            ((fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
              (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
            geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v]
          have hA : (∑ w', ∑ t', star (cellDressedTensor hl hJ χ u w' t' v) *
                star (geodesicWordMean (D / J₀) nCell m [.joint u, .joint w', .joint t', .joint v])) =
              ∑ idx₁, star (χ idx₁) * S1 idx₁ := by
            dsimp only [S1]
            simp_rw [cellDressedTensor_eq_sum_basis, star_sum, StarMul.star_mul, Complex.star_def,
              Complex.conj_ofReal, ← Complex.star_def, Finset.sum_mul]
            rw [Finset.sum_congr rfl fun w' _ => Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun idx₁ _ => ?_
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun t' _ => by ring
          have hB : (∑ w, ∑ t, cellDressedTensor hl hJ η u w t v *
                geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v]) =
              ∑ idx₂, S2 idx₂ * η idx₂ := by
            dsimp only [S2]
            simp_rw [cellDressedTensor_eq_sum_basis, Finset.sum_mul]
            rw [Finset.sum_congr rfl fun w _ => Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun idx₂ _ => ?_
            refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => by ring
          have hsum2 : ∀ (c : ℂ) (f g : HeadIdx4 h → ℂ),
              c * (∑ idx₁, star (χ idx₁) * f idx₁) * (∑ idx₂, g idx₂ * η idx₂) =
              ∑ idx₁, ∑ idx₂, star (χ idx₁) * (c * f idx₁ * g idx₂) * η idx₂ := fun c f g => by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          rw [hA, hB]
          exact hsum2 _ S1 S2
      · simp only [if_neg hcond, _root_.sub_self, mul_zero, zero_mul, Finset.sum_const_zero, Complex.zero_re]
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hterm u v]
    simp_rw [← Complex.re_sum]
    congr 1; simp_rw [hpull]; rfl
  have hop_eq : opOfBilinRaw (modelDerivForm hl (D := D) hJ nCell m) ξ =
      fun idx₁ => ∑ idx₂ : HeadIdx4 h, M_full idx₁ idx₂ * ξ idx₂ := funext fun idx₁ =>
    opOfBilinRaw_eq_of_sesqui _ M_full hfull_sesqui ξ idx₁
  -- By `modelDerivFormFlat_eq_six_terms_offdiag`, `M_flat` equals `sixTermMatAll p - M_diag`!
  have hflat_eq : ∀ idx₁ idx₂ : HeadIdx4 h, M_flat idx₁ idx₂ = sixTermMatAll hl hJ p m idx₁ idx₂ - M_diag idx₁ idx₂ := by
    -- Evaluate `opOfBilinRaw modelDerivFormFlat` on `Pi.single idx₂ 1`!
    have hflat_sesqui : ∀ χ η, modelDerivFormFlat hl (D := D) hJ nCell m χ η =
        (∑ idx₁, ∑ idx₂, star (χ idx₁) * M_flat idx₁ idx₂ * η idx₂).re := fun χ η => by
      unfold modelDerivFormFlat
      have hpull : ∀ (g : (Fin J₀ × Fin J) → HeadIdx4 h → HeadIdx4 h → ℂ),
          (∑ x : Fin J₀ × Fin J, ∑ idx₁ : HeadIdx4 h, ∑ idx₂ : HeadIdx4 h, star (χ idx₁) * g x idx₁ idx₂ * η idx₂) =
          ∑ idx₁ : HeadIdx4 h, ∑ idx₂ : HeadIdx4 h, star (χ idx₁) * (∑ x : Fin J₀ × Fin J, g x idx₁ idx₂) * η idx₂ := fun g => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx₁ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx₂ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      have hterm : ∀ u v : Fin J₀ × Fin J,
          (if u ≠ v ∧ 0 < p u ∧ 0 < p v then
            (16 * ∑ w, ∑ t, ∑ t', ∑ w', star (cellDressedTensor hl hJ χ u w' t' v) *
              cellDressedTensor hl hJ η u w t v * geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v, t', w']).re -
            (16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
              star (∑ w', ∑ t', cellDressedTensor hl hJ χ u w' t' v * geodesicWordMeanFlat (D := D) nCell m ![u, w', t', v]) *
              (∑ w, ∑ t, cellDressedTensor hl hJ η u w t v * geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v])).re
          else 0) =
          (∑ idx₁, ∑ idx₂, star (χ idx₁) *
            (if u ≠ v ∧ 0 < p u ∧ 0 < p v then
              16 * (∑ w, ∑ t, ∑ t', ∑ w',
                ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                    (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) *
                  fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v, t', w']) -
              16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
                (∑ w', ∑ t', ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                    (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                  star (geodesicWordMeanFlat (D := D) nCell m ![u, w', t', v])) *
                (∑ w, ∑ t, ((fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                  geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v])
            else 0) * η idx₂).re := by
        intro u v
        by_cases hcond : u ≠ v ∧ 0 < p u ∧ 0 < p v
        · simp only [if_pos hcond]
          rw [← Complex.sub_re]; congr 1
          simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
          congr 1
          · simp_rw [cellDressedTensor_eq_sum_basis, star_sum, StarMul.star_mul, Complex.star_def,
              Complex.conj_ofReal, ← Complex.star_def]
            simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            have hpull4 : ∀ (g : (Fin J₀ × Fin J) → (Fin J₀ × Fin J) → (Fin J₀ × Fin J) → (Fin J₀ × Fin J) →
                HeadIdx4 h → HeadIdx4 h → ℂ),
                (∑ w, ∑ t, ∑ t', ∑ w', ∑ idx₁, ∑ idx₂, g w t t' w' idx₁ idx₂) =
                ∑ idx₁, ∑ idx₂, ∑ w, ∑ t, ∑ t', ∑ w', g w t t' w' idx₁ idx₂ := fun g => by
              trans (∑ w, ∑ t, ∑ t', ∑ idx₁, ∑ idx₂, ∑ w', g w t t' w' idx₁ idx₂)
              · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_comm
              · trans (∑ w, ∑ t, ∑ idx₁, ∑ idx₂, ∑ t', ∑ w', g w t t' w' idx₁ idx₂)
                · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_comm
                · trans (∑ w, ∑ idx₁, ∑ idx₂, ∑ t, ∑ t', ∑ w', g w t t' w' idx₁ idx₂)
                  · refine Finset.sum_congr rfl fun w _ => ?_
                    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_comm
                  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_comm
            rw [hpull4]
            refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ =>
              Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ =>
                Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun w' _ => by push_cast; ring
          · let S1 : HeadIdx4 h → ℂ := fun idx₁ => ∑ w', ∑ t',
              ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
              star (geodesicWordMeanFlat (D := D) nCell m ![u, w', t', v])
            let S2 : HeadIdx4 h → ℂ := fun idx₂ => ∑ w, ∑ t,
              ((fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
              geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v]
            have hA : star (∑ w', ∑ t', cellDressedTensor hl hJ χ u w' t' v *
                  geodesicWordMeanFlat (D := D) nCell m ![u, w', t', v]) =
                ∑ idx₁, star (χ idx₁) * S1 idx₁ := by
              dsimp only [S1]
              simp_rw [cellDressedTensor_eq_sum_basis, star_sum, StarMul.star_mul, star_sum, StarMul.star_mul,
                Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, Finset.mul_sum]
              rw [Finset.sum_congr rfl fun w' _ => Finset.sum_comm, Finset.sum_comm]
              refine Finset.sum_congr rfl fun idx₁ _ => ?_
              refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun t' _ => by ring
            have hB : (∑ w, ∑ t, cellDressedTensor hl hJ η u w t v *
                  geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v]) =
                ∑ idx₂, S2 idx₂ * η idx₂ := by
              dsimp only [S2]
              simp_rw [cellDressedTensor_eq_sum_basis, Finset.sum_mul]
              rw [Finset.sum_congr rfl fun w _ => Finset.sum_comm, Finset.sum_comm]
              refine Finset.sum_congr rfl fun idx₂ _ => ?_
              refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => by ring
            have hsum2 : ∀ (c : ℂ) (f g : HeadIdx4 h → ℂ),
                c * (∑ idx₁, star (χ idx₁) * f idx₁) * (∑ idx₂, g idx₂ * η idx₂) =
                ∑ idx₁, ∑ idx₂, star (χ idx₁) * (c * f idx₁ * g idx₂) * η idx₂ := fun c f g => by
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
            rw [hA, hB]
            exact hsum2 _ S1 S2
        · simp only [if_neg hcond, mul_zero, zero_mul, Finset.sum_const_zero, Complex.zero_re]
      rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hterm u v]
      simp_rw [← Complex.re_sum]; congr 1; simp_rw [hpull]; rfl
    have hsix_sesqui : ∀ χ η, modelDerivFormFlat hl (D := D) hJ nCell m χ η =
        (∑ idx₁, ∑ idx₂, star (χ idx₁) * (sixTermMatAll hl hJ p m idx₁ idx₂ - M_diag idx₁ idx₂) * η idx₂).re := fun χ η => by
      rw [modelDerivFormFlat_eq_six_terms_offdiag hl hJ nCell hnn m hm1 hm4_rev χ η]
      have hsplit : (∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J,
            if u ≠ v then (modelDerivSixTermsC hl (D := D) hJ nCell m χ η u v).re else 0) =
          (∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J, (modelDerivSixTermsC hl (D := D) hJ nCell m χ η u v).re) -
          (∑ u : Fin J₀ × Fin J, (modelDerivSixTermsC hl (D := D) hJ nCell m χ η u u).re) := by
        have h1 : ∀ u : Fin J₀ × Fin J,
            (∑ v : Fin J₀ × Fin J, if u ≠ v then (modelDerivSixTermsC hl (D := D) hJ nCell m χ η u v).re else 0) +
            (modelDerivSixTermsC hl (D := D) hJ nCell m χ η u u).re =
            ∑ v : Fin J₀ × Fin J, (modelDerivSixTermsC hl (D := D) hJ nCell m χ η u v).re := fun u => by
          have hdiag : (modelDerivSixTermsC hl (D := D) hJ nCell m χ η u u).re =
              ∑ v : Fin J₀ × Fin J, if u = v then (modelDerivSixTermsC hl (D := D) hJ nCell m χ η u v).re else 0 := by
            rw [Finset.sum_eq_single u (fun v _ hv => if_neg hv.symm) (fun h0 => (h0 (Finset.mem_univ _)).elim), if_pos rfl]
          rw [hdiag, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => by by_cases huv : u = v <;> simp [huv]
        have h2 := Finset.sum_congr rfl fun u (_ : u ∈ Finset.univ) => h1 u
        rw [Finset.sum_add_distrib] at h2; linarith
      rw [hsplit]; simp_rw [← Complex.re_sum]; rw [← Complex.sub_re]
      congr 1
      rw [sum_modelDerivSixTermsC_eq_sesqui hl hJ nCell m χ η]
      have hdiag_sesqui : (∑ u : Fin J₀ × Fin J, modelDerivSixTermsC hl (D := D) hJ nCell m χ η u u) =
          ∑ idx₁, ∑ idx₂, star (χ idx₁) * M_diag idx₁ idx₂ * η idx₂ := by
        -- Exact same `cellDressedTensor_eq_sum_basis` expansion at `v = u`!
        let F (idx : HeadIdx4 h) (a b c d : Fin J₀ × Fin J) : ℝ :=
          fullDressedBasis4 lam idx.val (newCellRep hl hJ a.2) (newCellRep hl hJ b.2)
            (newCellRep hl hJ c.2) (newCellRep hl hJ d.2)
        have hprod : ∀ (u w' t' v w t : Fin J₀ × Fin J) (c : ℂ),
            star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ η u w t v * c =
            ∑ idx₁ : HeadIdx4 h, ∑ idx₂ : HeadIdx4 h,
              star (χ idx₁) * (((F idx₁ u w' t' v * F idx₂ u w t v : ℝ) : ℂ) * c) * η idx₂ := fun u w' t' v w t c => by
          rw [cellDressedTensor_eq_sum_basis, cellDressedTensor_eq_sum_basis, star_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun idx₁ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun idx₂ _ => ?_
          rw [StarMul.star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, Complex.ofReal_mul]
          dsimp only [F]; ring
        have hpull1 : ∀ (g : (Fin J₀ × Fin J) → HeadIdx4 h → HeadIdx4 h → ℂ),
            (∑ x : Fin J₀ × Fin J, ∑ idx₁ : HeadIdx4 h, ∑ idx₂ : HeadIdx4 h, star (χ idx₁) * g x idx₁ idx₂ * η idx₂) =
            ∑ idx₁ : HeadIdx4 h, ∑ idx₂ : HeadIdx4 h, star (χ idx₁) * (∑ x : Fin J₀ × Fin J, g x idx₁ idx₂) * η idx₂ := fun g => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx₂ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        have hterm_u : ∀ u : Fin J₀ × Fin J,
            modelDerivSixTermsC hl (D := D) hJ nCell m χ η u u =
            ∑ idx₁, ∑ idx₂, star (χ idx₁) *
              (16 * ((p u * p u : ℝ) : ℂ) * (
                (∑ w, ∑ t, ((F idx₁ u w t u * F idx₂ u w t u * (p w * p t) : ℝ) : ℂ)) +
                (∑ w, ∑ t, ∑ t', ((F idx₁ u w t' u * F idx₂ u w t u * (p w * p t * p t') : ℝ) : ℂ) *
                  normCumulantArray J₀ m 4 ![w.1, t.1, u.1, t'.1]) +
                (∑ w, ∑ t, ∑ w', ((F idx₁ u w' t u * F idx₂ u w t u * (p w * p t * p w') : ℝ) : ℂ) *
                  normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1]) +
                (∑ w, ∑ t, ∑ t', ∑ w', ((F idx₁ u w' t' u * F idx₂ u w t u * (p w * p t * p t' * p w') : ℝ) : ℂ) *
                  (normCumulantArray J₀ m 6 ![u.1, w.1, t.1, u.1, t'.1, w'.1] -
                   star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, u.1]) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, u.1])) +
                (∑ w, ∑ t, ∑ t', ((F idx₁ u t t' u * F idx₂ u w t u * (p w * p t * p t') : ℝ) : ℂ) *
                  normCumulantArray J₀ m 3 ![u.1, w.1, t.1] * normCumulantArray J₀ m 3 ![t.1, u.1, t'.1]) +
                (∑ w, ∑ t, ∑ w', ((F idx₁ u w' w u * F idx₂ u w t u * (p w * p t * p w') : ℝ) : ℂ) *
                  normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, u.1]))) * η idx₂ := fun u => by
          unfold modelDerivSixTermsC
          simp only [mul_add, add_mul, Finset.sum_add_distrib]
          have h1 : (16 * ((p u * p u : ℝ) : ℂ) * ∑ w, ∑ t, star (cellDressedTensor hl hJ χ u w t u) * cellDressedTensor hl hJ η u w t u * (p w : ℂ) * (p t : ℂ)) =
              ∑ idx₁, ∑ idx₂, star (χ idx₁) * (16 * ((p u * p u : ℝ) : ℂ) * ∑ w, ∑ t, ((F idx₁ u w t u * F idx₂ u w t u * (p w * p t) : ℝ) : ℂ)) * η idx₂ := by
            simp_rw [Finset.mul_sum]; trans (∑ w, ∑ t, ∑ idx₁, ∑ idx₂, star (χ idx₁) * (16 * ((p u * p u : ℝ) : ℂ) * ((F idx₁ u w t u * F idx₂ u w t u * (p w * p t) : ℝ) : ℂ)) * η idx₂)
            · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => ?_
              have hp := hprod u w t u w t (16 * ((p u * p u : ℝ) : ℂ) * (p w : ℂ) * (p t : ℂ))
              calc _ = star (cellDressedTensor hl hJ χ u w t u) * cellDressedTensor hl hJ η u w t u * (16 * ((p u * p u : ℝ) : ℂ) * (p w : ℂ) * (p t : ℂ)) := by ring
                _ = _ := hp.trans (Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => by push_cast; ring)
            · simp_rw [hpull1, ← Finset.mul_sum]
          have h2 : (16 * ((p u * p u : ℝ) : ℂ) * ∑ w, ∑ t, ∑ t', star (cellDressedTensor hl hJ χ u w t' u) * cellDressedTensor hl hJ η u w t u * (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * normCumulantArray J₀ m 4 ![w.1, t.1, u.1, t'.1]) =
              ∑ idx₁, ∑ idx₂, star (χ idx₁) * (16 * ((p u * p u : ℝ) : ℂ) * ∑ w, ∑ t, ∑ t', ((F idx₁ u w t' u * F idx₂ u w t u * (p w * p t * p t') : ℝ) : ℂ) * normCumulantArray J₀ m 4 ![w.1, t.1, u.1, t'.1]) * η idx₂ := by
            simp_rw [Finset.mul_sum]; trans (∑ w, ∑ t, ∑ t', ∑ idx₁, ∑ idx₂, star (χ idx₁) * (16 * ((p u * p u : ℝ) : ℂ) * (((F idx₁ u w t' u * F idx₂ u w t u * (p w * p t * p t') : ℝ) : ℂ) * normCumulantArray J₀ m 4 ![w.1, t.1, u.1, t'.1])) * η idx₂)
            · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
              have hp := hprod u w t' u w t (16 * ((p u * p u : ℝ) : ℂ) * (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * normCumulantArray J₀ m 4 ![w.1, t.1, u.1, t'.1])
              calc _ = star (cellDressedTensor hl hJ χ u w t' u) * cellDressedTensor hl hJ η u w t u * (16 * ((p u * p u : ℝ) : ℂ) * (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * normCumulantArray J₀ m 4 ![w.1, t.1, u.1, t'.1]) := by ring
                _ = _ := hp.trans (Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => by push_cast; ring)
            · simp_rw [hpull1, ← Finset.mul_sum]
          have h3 : (16 * ((p u * p u : ℝ) : ℂ) * ∑ w, ∑ t, ∑ w', star (cellDressedTensor hl hJ χ u w' t u) * cellDressedTensor hl hJ η u w t u * (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1]) =
              ∑ idx₁, ∑ idx₂, star (χ idx₁) * (16 * ((p u * p u : ℝ) : ℂ) * ∑ w, ∑ t, ∑ w', ((F idx₁ u w' t u * F idx₂ u w t u * (p w * p t * p w') : ℝ) : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1]) * η idx₂ := by
            simp_rw [Finset.mul_sum]; trans (∑ w, ∑ t, ∑ w', ∑ idx₁, ∑ idx₂, star (χ idx₁) * (16 * ((p u * p u : ℝ) : ℂ) * (((F idx₁ u w' t u * F idx₂ u w t u * (p w * p t * p w') : ℝ) : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1])) * η idx₂)
            · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w' _ => ?_
              have hp := hprod u w' t u w t (16 * ((p u * p u : ℝ) : ℂ) * (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1])
              calc _ = star (cellDressedTensor hl hJ χ u w' t u) * cellDressedTensor hl hJ η u w t u * (16 * ((p u * p u : ℝ) : ℂ) * (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1]) := by ring
                _ = _ := hp.trans (Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => by push_cast; ring)
            · simp_rw [hpull1, ← Finset.mul_sum]
          have h4 : (16 * ((p u * p u : ℝ) : ℂ) * ∑ w, ∑ t, ∑ t', ∑ w', star (cellDressedTensor hl hJ χ u w' t' u) * cellDressedTensor hl hJ η u w t u * (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * (p w' : ℂ) * (normCumulantArray J₀ m 6 ![u.1, w.1, t.1, u.1, t'.1, w'.1] - star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, u.1]) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, u.1])) =
              ∑ idx₁, ∑ idx₂, star (χ idx₁) * (16 * ((p u * p u : ℝ) : ℂ) * ∑ w, ∑ t, ∑ t', ∑ w', ((F idx₁ u w' t' u * F idx₂ u w t u * (p w * p t * p t' * p w') : ℝ) : ℂ) * (normCumulantArray J₀ m 6 ![u.1, w.1, t.1, u.1, t'.1, w'.1] - star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, u.1]) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, u.1])) * η idx₂ := by
            simp_rw [Finset.mul_sum]; trans (∑ w, ∑ t, ∑ t', ∑ w', ∑ idx₁, ∑ idx₂, star (χ idx₁) * (16 * ((p u * p u : ℝ) : ℂ) * (((F idx₁ u w' t' u * F idx₂ u w t u * (p w * p t * p t' * p w') : ℝ) : ℂ) * (normCumulantArray J₀ m 6 ![u.1, w.1, t.1, u.1, t'.1, w'.1] - star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, u.1]) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, u.1]))) * η idx₂)
            · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun w' _ => ?_
              have hp := hprod u w' t' u w t (16 * ((p u * p u : ℝ) : ℂ) * (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * (p w' : ℂ) * (normCumulantArray J₀ m 6 ![u.1, w.1, t.1, u.1, t'.1, w'.1] - star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, u.1]) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, u.1]))
              calc _ = star (cellDressedTensor hl hJ χ u w' t' u) * cellDressedTensor hl hJ η u w t u * (16 * ((p u * p u : ℝ) : ℂ) * (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * (p w' : ℂ) * (normCumulantArray J₀ m 6 ![u.1, w.1, t.1, u.1, t'.1, w'.1] - star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, u.1]) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, u.1])) := by ring
                _ = _ := hp.trans (Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => by push_cast; ring)
            · simp_rw [hpull1, ← Finset.mul_sum]
          have h5 : (16 * ((p u * p u : ℝ) : ℂ) * ∑ w, ∑ t, ∑ t', star (cellDressedTensor hl hJ χ u t t' u) * cellDressedTensor hl hJ η u w t u * (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * normCumulantArray J₀ m 3 ![u.1, w.1, t.1] * normCumulantArray J₀ m 3 ![t.1, u.1, t'.1]) =
              ∑ idx₁, ∑ idx₂, star (χ idx₁) * (16 * ((p u * p u : ℝ) : ℂ) * ∑ w, ∑ t, ∑ t', ((F idx₁ u t t' u * F idx₂ u w t u * (p w * p t * p t') : ℝ) : ℂ) * normCumulantArray J₀ m 3 ![u.1, w.1, t.1] * normCumulantArray J₀ m 3 ![t.1, u.1, t'.1]) * η idx₂ := by
            simp_rw [Finset.mul_sum]; trans (∑ w, ∑ t, ∑ t', ∑ idx₁, ∑ idx₂, star (χ idx₁) * (16 * ((p u * p u : ℝ) : ℂ) * (((F idx₁ u t t' u * F idx₂ u w t u * (p w * p t * p t') : ℝ) : ℂ) * normCumulantArray J₀ m 3 ![u.1, w.1, t.1] * normCumulantArray J₀ m 3 ![t.1, u.1, t'.1])) * η idx₂)
            · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
              have hp := hprod u t t' u w t (16 * ((p u * p u : ℝ) : ℂ) * (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * normCumulantArray J₀ m 3 ![u.1, w.1, t.1] * normCumulantArray J₀ m 3 ![t.1, u.1, t'.1])
              calc _ = star (cellDressedTensor hl hJ χ u t t' u) * cellDressedTensor hl hJ η u w t u * (16 * ((p u * p u : ℝ) : ℂ) * (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * normCumulantArray J₀ m 3 ![u.1, w.1, t.1] * normCumulantArray J₀ m 3 ![t.1, u.1, t'.1]) := by ring
                _ = _ := hp.trans (Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => by push_cast; ring)
            · simp_rw [hpull1, ← Finset.mul_sum]
          have h6 : (16 * ((p u * p u : ℝ) : ℂ) * ∑ w, ∑ t, ∑ w', star (cellDressedTensor hl hJ χ u w' w u) * cellDressedTensor hl hJ η u w t u * (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, u.1]) =
              ∑ idx₁, ∑ idx₂, star (χ idx₁) * (16 * ((p u * p u : ℝ) : ℂ) * ∑ w, ∑ t, ∑ w', ((F idx₁ u w' w u * F idx₂ u w t u * (p w * p t * p w') : ℝ) : ℂ) * normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, u.1]) * η idx₂ := by
            simp_rw [Finset.mul_sum]; trans (∑ w, ∑ t, ∑ w', ∑ idx₁, ∑ idx₂, star (χ idx₁) * (16 * ((p u * p u : ℝ) : ℂ) * (((F idx₁ u w' w u * F idx₂ u w t u * (p w * p t * p w') : ℝ) : ℂ) * normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, u.1])) * η idx₂)
            · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w' _ => ?_
              have hp := hprod u w' w u w t (16 * ((p u * p u : ℝ) : ℂ) * (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, u.1])
              calc _ = star (cellDressedTensor hl hJ χ u w' w u) * cellDressedTensor hl hJ η u w t u * (16 * ((p u * p u : ℝ) : ℂ) * (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, u.1]) := by ring
                _ = _ := hp.trans (Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => by push_cast; ring)
            · simp_rw [hpull1, ← Finset.mul_sum]
          rw [h1, h2, h3, h4, h5, h6]
        simp_rw [hterm_u, hpull1]; rfl
      rw [hdiag_sesqui]
      simp_rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => by ring
    intro idx₁ idx₂
    have h1 := opOfBilinRaw_eq_of_sesqui _ M_flat hflat_sesqui (Pi.single idx₂ (1 : ℂ)) idx₁
    have h2 := opOfBilinRaw_eq_of_sesqui _ (fun i j => sixTermMatAll hl hJ p m i j - M_diag i j) hsix_sesqui (Pi.single idx₂ (1 : ℂ)) idx₁
    have heq : (∑ n : HeadIdx4 h, M_flat idx₁ n * (Pi.single idx₂ (1 : ℂ) : HeadIdx4 h → ℂ) n) =
        ∑ n : HeadIdx4 h, (sixTermMatAll hl hJ p m idx₁ n - M_diag idx₁ n) * (Pi.single idx₂ (1 : ℂ) : HeadIdx4 h → ℂ) n :=
      h1.symm.trans h2
    simpa [Pi.single_apply] using heq
  -- Now write `(opOfBilinRaw modelDerivForm ξ - sixTermMatAll wtPM * ξ)` as `∑ idx₂, M_err idx₁ idx₂ * ξ idx₂`
  -- where `M_err = (M_full - M_flat) - M_diag + (sixTermMatAll p - sixTermMatAll wtPM)`!
  let M_err (idx₁ idx₂ : HeadIdx4 h) : ℂ :=
    M_full idx₁ idx₂ - sixTermMatAll hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂
  have hvec_eq : (fun idx₁ : HeadIdx4 h =>
        opOfBilinRaw (modelDerivForm hl (D := D) hJ nCell m) ξ idx₁ -
        ∑ idx₂ : HeadIdx4 h, sixTermMatAll hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ * ξ idx₂) =
      fun idx₁ => ∑ idx₂ : HeadIdx4 h, M_err idx₁ idx₂ * ξ idx₂ := funext fun idx₁ => by
    rw [hop_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun idx₂ _ => by dsimp only [M_err]; ring
  rw [hvec_eq]
  -- Bound each of the 3 pieces of `‖M_err idx₁ idx₂‖`:
  have hKnat_ge1 : 1 ≤ K_nat := by dsimp only [K_nat]; linarith [le_max_left cK4.norm cK6.norm]
  let BF : ℝ := M_F * ((h : ℝ) + 1) ^ 4
  have hBF_nn : 0 ≤ BF := by dsimp only [BF]; positivity
  let e2 : ℝ := (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹
  have he2_nn : 0 ≤ e2 := by dsimp only [e2]; positivity
  let S_ε : ℝ := 1 + ε_3 ^ 2 + ε_4 ^ 2 + ε_6
  have hS_ge1 : 1 ≤ S_ε := by dsimp only [S_ε]; nlinarith [sq_nonneg ε_3, sq_nonneg ε_4]
  have hε4_le : ε_4 ≤ S_ε := by dsimp only [S_ε]; nlinarith [sq_nonneg (ε_4 - 1), sq_nonneg ε_3]
  have hK4_le : K_nat + ε_4 ≤ 2 * K_nat * S_ε := by nlinarith
  have hK4sq_le : (K_nat + ε_4) ^ 2 ≤ 2 * K_nat ^ 2 * S_ε := by
    have h1 : (K_nat + ε_4) ^ 2 ≤ 2 * K_nat ^ 2 + 2 * ε_4 ^ 2 := by nlinarith [sq_nonneg (K_nat - ε_4)]
    have h2 : K_nat ^ 2 + ε_4 ^ 2 ≤ K_nat ^ 2 * S_ε := by
      dsimp only [S_ε]; nlinarith [sq_nonneg (K_nat - 1), sq_nonneg ε_3, sq_nonneg ε_4]
    linarith
  have hK6_le : K_nat + ε_6 ≤ K_nat * S_ε := by
    dsimp only [S_ε]; nlinarith [sq_nonneg ε_3, sq_nonneg ε_4]
  have hε3sq_le : ε_3 ^ 2 ≤ S_ε := by dsimp only [S_ε]; nlinarith [sq_nonneg ε_4]
  have hm_cyc1 : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]) :=
    fun a l => hm_cyc [a] l
  have hkw1 : ∀ {k : ℕ} (xs : Fin k → Fin J₀ × Fin J) (i : Fin k),
      krewerasBlockWeight p xs {i} = ((p (xs i) : ℝ) : ℂ) := fun xs i => by
    rw [krewerasBlockWeight_const_eq p xs i (Finset.mem_singleton_self i)]; simp
  have hkw2 : ∀ {k : ℕ} (xs : Fin k → Fin J₀ × Fin J) (i j : Fin k),
      krewerasBlockWeight p xs {i, j} = if xs j = xs i then ((p (xs i) : ℝ) : ℂ) else 0 := fun xs i j => by
    rw [krewerasBlockWeight_const_eq p xs i (Finset.mem_insert_self i {j})]; simp
  have hkw3 : ∀ {k : ℕ} (xs : Fin k → Fin J₀ × Fin J) (i j l : Fin k),
      krewerasBlockWeight p xs {i, j, l} =
        if xs j = xs i ∧ xs l = xs i then ((p (xs i) : ℝ) : ℂ) else 0 := fun xs i j l => by
    rw [krewerasBlockWeight_const_eq p xs i (Finset.mem_insert_self i {j, l})]; simp
  -- Helpers for `|κ₂ * κ₂ - 1| ≤ 3 * e2` and `|κ₂ * κ₂ * κ₂ - 1| ≤ 7 * e2`:
  have hk2_pair_sub : ∀ (a b : Fin 2 → Fin J₀),
      ‖normCumulantArray J₀ m 2 a * normCumulantArray J₀ m 2 b - 1‖ ≤ 3 * e2 := fun a b => by
    have heq : normCumulantArray J₀ m 2 a * normCumulantArray J₀ m 2 b - 1 =
        (normCumulantArray J₀ m 2 a - 1) * normCumulantArray J₀ m 2 b + (normCumulantArray J₀ m 2 b - 1) := by ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h1 := mul_le_mul (hk2_sub a) (hk2_bd b) (norm_nonneg _) he2_nn
    linarith [hk2_sub b]
  have hk2_triple_sub : ∀ (a b c : Fin 2 → Fin J₀),
      ‖normCumulantArray J₀ m 2 a * normCumulantArray J₀ m 2 b * normCumulantArray J₀ m 2 c - 1‖ ≤ 7 * e2 := fun a b c => by
    have heq : normCumulantArray J₀ m 2 a * normCumulantArray J₀ m 2 b * normCumulantArray J₀ m 2 c - 1 =
        (normCumulantArray J₀ m 2 a * normCumulantArray J₀ m 2 b - 1) * normCumulantArray J₀ m 2 c +
        (normCumulantArray J₀ m 2 c - 1) := by ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h1 := mul_le_mul (hk2_pair_sub a b) (hk2_bd c) (norm_nonneg _) (by positivity)
    linarith [hk2_sub c]
  have hk2_k4_sub : ∀ (a : Fin 2 → Fin J₀) (b : Fin 4 → Fin J₀),
      ‖normCumulantArray J₀ m 2 a * normCumulantArray J₀ m 4 b - normCumulantArray J₀ m 4 b‖ ≤
        e2 * (K_nat + ε_4) := fun a b => by
    have heq : normCumulantArray J₀ m 2 a * normCumulantArray J₀ m 4 b - normCumulantArray J₀ m 4 b =
        (normCumulantArray J₀ m 2 a - 1) * normCumulantArray J₀ m 4 b := by ring
    rw [heq, norm_mul]
    exact mul_le_mul (hk2_sub a) (hk4_bd b) (norm_nonneg _) he2_nn
  -- 4-point bounds: `geodesicWordMean_4`, `geodesicWordMeanFlat_4`, and their difference:
  have h4_eq : ∀ u w t v : Fin J₀ × Fin J,
      geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v] =
        ((p u * p v : ℝ) : ℂ) * (
          (if t = u then (p w : ℂ) * normCumulantArray J₀ m 2 ![u.1, w.1] * normCumulantArray J₀ m 2 ![t.1, v.1] else 0) +
          (if w = v then (p t : ℂ) * normCumulantArray J₀ m 2 ![u.1, v.1] * normCumulantArray J₀ m 2 ![w.1, t.1] else 0) +
          (p w : ℂ) * (p t : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1]) := fun u w t v => by
    let xs : Fin 4 → Fin J₀ × Fin J := ![u, w, t, v]
    have hL : ([WordFactor.joint u, WordFactor.joint w, WordFactor.joint t, WordFactor.joint v] :
        List (WordFactor J₀ J)) = List.ofFn fun i => WordFactor.joint (xs i) := by
      simp [List.ofFn_succ, xs]
    rw [hL, geodesicWordMean_eq_cactus_sum hJ₀ hD_eq nCell m hm_cyc1 xs]
    have hsub : (∑ T : RootedCactus 4, cumulantProd J₀ m T (fun i => (xs i).1) *
          ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod) =
        ∑ T ∈ ({cactus4_P1, cactus4_P2, cactus4_C4} : Finset (RootedCactus 4)),
          cumulantProd J₀ m T (fun i => (xs i).1) *
          ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun T _ hnot => ?_
      cases hns : cactusNoSingletons T
      · rw [(cumulantProd_eq_zero_of_singleton m hm1 T _ hns).1, zero_mul]
      · exfalso; rcases cactus4_noSingletons_cases T hns with rfl | rfl | rfl <;> simp at hnot
    have hne12 : cactus4_P1 ≠ cactus4_P2 := fun h => by
      have := congrArg cactusBlocks h; rw [cactusBlocks_cactus4_P1, cactusBlocks_cactus4_P2] at this
      exact absurd this (by decide)
    have hne14 : cactus4_P1 ≠ cactus4_C4 := fun h => by
      have := congrArg cactusBlocks h; rw [cactusBlocks_cactus4_P1, cactusBlocks_cactus4_C4] at this
      exact absurd this (by decide)
    have hne24 : cactus4_P2 ≠ cactus4_C4 := fun h => by
      have := congrArg cactusBlocks h; rw [cactusBlocks_cactus4_P2, cactusBlocks_cactus4_C4] at this
      exact absurd this (by decide)
    change (∑ T : RootedCactus 4, cumulantProd J₀ m T (fun i => (xs i).1) *
        ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod) = _
    rw [hsub, Finset.sum_insert (by simp [hne12, hne14]), Finset.sum_insert (by simp [hne24]), Finset.sum_singleton]
    simp_rw [cumulantProd_eq_listProd]
    rw [cactusBlocks_cactus4_P1, cactusBlocks_cactus4_P2, cactusBlocks_cactus4_C4,
      krewerasBlocks_cactus4_P1, krewerasBlocks_cactus4_P2, krewerasBlocks_cactus4_C4]
    simp only [cumulantListProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one, hkw1, hkw2]
    have hc2 : ∀ (a b : Fin 4), (fun i : Fin 2 => (xs (([a, b] : List (Fin 4)).get i)).1) = ![(xs a).1, (xs b).1] :=
      fun a b => by funext i; fin_cases i <;> rfl
    have hc4 : (fun i : Fin 4 => (xs (([0, 1, 2, 3] : List (Fin 4)).get i)).1) = ![u.1, w.1, t.1, v.1] := by
      funext i; fin_cases i <;> rfl
    simp only [hc2, hc4, xs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    by_cases ht : t = u <;> by_cases hw : w = v <;> simp [ht, hw] <;> ring
  have h4_sub_sum : ∀ u v : Fin J₀ × Fin J,
      (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
        ‖geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v] -
         geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v]‖) ≤ p u * p v * (6 * e2) := fun u v => by
    have hpt : ∀ w t : Fin J₀ × Fin J,
        ‖geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v] -
         geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v]‖ ≤
        p u * p v * (3 * e2 * ((if t = u then p w else 0) + (if w = v then p t else 0))) := fun w t => by
      rw [h4_eq, geodesicWordMeanFlat_four_eq nCell m hm1]
      dsimp only
      have hdiff : ((p u * p v : ℝ) : ℂ) *
            ((if t = u then (p w : ℂ) * normCumulantArray J₀ m 2 ![u.1, w.1] * normCumulantArray J₀ m 2 ![t.1, v.1] else 0) +
             (if w = v then (p t : ℂ) * normCumulantArray J₀ m 2 ![u.1, v.1] * normCumulantArray J₀ m 2 ![w.1, t.1] else 0) +
             (p w : ℂ) * (p t : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1]) -
          ((p u * p v : ℝ) : ℂ) *
            ((if t = u then (p w : ℂ) else 0) + (if w = v then (p t : ℂ) else 0) +
             (p w : ℂ) * (p t : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1]) =
          ((p u * p v : ℝ) : ℂ) *
            ((if t = u then (p w : ℂ) * (normCumulantArray J₀ m 2 ![u.1, w.1] * normCumulantArray J₀ m 2 ![t.1, v.1] - 1) else 0) +
             (if w = v then (p t : ℂ) * (normCumulantArray J₀ m 2 ![u.1, v.1] * normCumulantArray J₀ m 2 ![w.1, t.1] - 1) else 0)) := by
        split_ifs <;> ring
      change ‖((p u * p v : ℝ) : ℂ) * _ - ((p u * p v : ℝ) : ℂ) * _‖ ≤ _
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hp_nn u) (hp_nn v))]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (mul_nonneg (hp_nn u) (hp_nn v))
      have h1 : ‖if t = u then (p w : ℂ) * (normCumulantArray J₀ m 2 ![u.1, w.1] * normCumulantArray J₀ m 2 ![t.1, v.1] - 1) else 0‖ ≤
          3 * e2 * (if t = u then p w else 0) := by
        split_ifs
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn w), mul_comm]
          exact mul_le_mul_of_nonneg_right (hk2_pair_sub _ _) (hp_nn w)
        · simp
      have h2 : ‖if w = v then (p t : ℂ) * (normCumulantArray J₀ m 2 ![u.1, v.1] * normCumulantArray J₀ m 2 ![w.1, t.1] - 1) else 0‖ ≤
          3 * e2 * (if w = v then p t else 0) := by
        split_ifs
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn t), mul_comm]
          exact mul_le_mul_of_nonneg_right (hk2_pair_sub _ _) (hp_nn t)
        · simp
      linarith
    calc ∑ w, ∑ t, ‖geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v] -
            geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v]‖
        ≤ ∑ w, ∑ t, p u * p v * (3 * e2 * ((if t = u then p w else 0) + (if w = v then p t else 0))) :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun t _ => hpt w t
      _ = p u * p v * (3 * e2 * ((∑ w, ∑ t, if t = u then p w else 0) + (∑ w, ∑ t, if w = v then p t else 0))) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = p u * p v * (6 * e2) := by
          have hs1 : (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, if t = u then p w else 0) = 1 := by
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hp_sum]
          have hs2 : (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, if w = v then p t else 0) = 1 := by
            rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hp_sum]
          rw [hs1, hs2]; ring
  have h4_full_sum : ∀ u v : Fin J₀ × Fin J,
      (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
        ‖geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v]‖) ≤
      p u * p v * (8 + K_nat + ε_4) := fun u v => by
    have hpt : ∀ w t : Fin J₀ × Fin J,
        ‖geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v]‖ ≤
        p u * p v * (4 * (if t = u then p w else 0) + 4 * (if w = v then p t else 0) + p w * p t * (K_nat + ε_4)) := fun w t => by
      rw [h4_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hp_nn u) (hp_nn v))]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp_nn u) (hp_nn v))
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · split_ifs
        · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn w)]
          have h1 := mul_le_mul (hk2_bd ![u.1, w.1]) (hk2_bd ![t.1, v.1]) (norm_nonneg _) (by norm_num)
          nlinarith [hp_nn w, norm_nonneg (normCumulantArray J₀ m 2 ![u.1, w.1]), norm_nonneg (normCumulantArray J₀ m 2 ![t.1, v.1])]
        · simp
      · split_ifs
        · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn t)]
          have h1 := mul_le_mul (hk2_bd ![u.1, v.1]) (hk2_bd ![w.1, t.1]) (norm_nonneg _) (by norm_num)
          nlinarith [hp_nn t, norm_nonneg (normCumulantArray J₀ m 2 ![u.1, v.1]), norm_nonneg (normCumulantArray J₀ m 2 ![w.1, t.1])]
        · simp
      · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hp_nn w), Real.norm_of_nonneg (hp_nn t)]
        exact mul_le_mul_of_nonneg_left (hk4_bd _) (mul_nonneg (hp_nn w) (hp_nn t))
    calc ∑ w, ∑ t, ‖geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v]‖
        ≤ ∑ w, ∑ t, p u * p v * (4 * (if t = u then p w else 0) + 4 * (if w = v then p t else 0) + p w * p t * (K_nat + ε_4)) :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun t _ => hpt w t
      _ = p u * p v * (4 * (∑ w, ∑ t, if t = u then p w else 0) + 4 * (∑ w, ∑ t, if w = v then p t else 0) +
            (∑ w, p w) * (∑ t, p t) * (K_nat + ε_4)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1; congr 1
          simp_rw [← Finset.sum_mul]
          congr 1
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = p u * p v * (8 + K_nat + ε_4) := by
          have hs1 : (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, if t = u then p w else 0) = 1 := by
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hp_sum]
          have hs2 : (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, if w = v then p t else 0) = 1 := by
            rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hp_sum]
          rw [hs1, hs2, hp_sum]; ring
  have h4_flat_sum : ∀ u v : Fin J₀ × Fin J,
      (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
        ‖geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v]‖) ≤
      p u * p v * (2 + K_nat + ε_4) := fun u v => by
    have hpt : ∀ w t : Fin J₀ × Fin J,
        ‖geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v]‖ ≤
        p u * p v * ((if t = u then p w else 0) + (if w = v then p t else 0) + p w * p t * (K_nat + ε_4)) := fun w t => by
      rw [geodesicWordMeanFlat_four_eq nCell m hm1]
      change ‖((p u * p v : ℝ) : ℂ) * _‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hp_nn u) (hp_nn v))]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp_nn u) (hp_nn v))
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · split_ifs
        · change ‖(p w : ℂ)‖ ≤ p w; rw [Complex.norm_real, Real.norm_of_nonneg (hp_nn w)]
        · simp
      · split_ifs
        · change ‖(p t : ℂ)‖ ≤ p t; rw [Complex.norm_real, Real.norm_of_nonneg (hp_nn t)]
        · simp
      · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hp_nn w), Real.norm_of_nonneg (hp_nn t)]
        exact mul_le_mul_of_nonneg_left (hk4_bd _) (mul_nonneg (hp_nn w) (hp_nn t))
    calc ∑ w, ∑ t, ‖geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v]‖
        ≤ ∑ w, ∑ t, p u * p v * ((if t = u then p w else 0) + (if w = v then p t else 0) + p w * p t * (K_nat + ε_4)) :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun t _ => hpt w t
      _ = p u * p v * ((∑ w, ∑ t, if t = u then p w else 0) + (∑ w, ∑ t, if w = v then p t else 0) +
            (∑ w, p w) * (∑ t, p t) * (K_nat + ε_4)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
          congr 1; congr 1
          simp_rw [← Finset.sum_mul]
          congr 1
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = p u * p v * (2 + K_nat + ε_4) := by
          have hs1 : (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, if t = u then p w else 0) = 1 := by
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hp_sum]
          have hs2 : (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, if w = v then p t else 0) = 1 := by
            rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hp_sum]
          rw [hs1, hs2, hp_sum]; ring
  -- 6-point difference bound on `u ≠ v` (`geodesicWordMean_6 - geodesicWordMeanFlat_6`):
  have h6_sub_sum : ∀ u v : Fin J₀ × Fin J, u ≠ v →
      (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J, ∑ w' : Fin J₀ × Fin J,
        ‖geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] -
         geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v, t', w']‖) ≤
      p u * p v * (35 + 6 * (K_nat + ε_4)) * e2 := fun u v huv => by
    have hpt : ∀ w t t' w' : Fin J₀ × Fin J,
        ‖geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] -
         geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v, t', w']‖ ≤
        p u * p v * e2 * (
          7 * ((if t = u ∧ t' = u then p w * p w' else 0) +
               (if t = u ∧ w' = v then p w * p t' else 0) +
               (if w = v ∧ t' = u then p t * p w' else 0) +
               (if w = v ∧ w' = v then p t * p t' else 0) +
               (if t' = t ∧ w' = w then p w * p t else 0)) +
          (K_nat + ε_4) * ((if t = u then p w * p t' * p w' else 0) +
                           (if t' = u then p w * p t * p w' else 0) +
                           (if w' = w then p w * p t * p t' else 0) +
                           (if w' = v then p w * p t * p t' else 0) +
                           (if t' = t then p w * p t * p w' else 0) +
                           (if w = v then p t * p t' * p w' else 0))) := fun w t t' w' => by
      let xs : Fin 6 → Fin J₀ × Fin J := ![u, w, t, v, t', w']
      have hL : ([WordFactor.joint u, WordFactor.joint w, WordFactor.joint t, WordFactor.joint v,
            WordFactor.joint t', WordFactor.joint w'] : List (WordFactor J₀ J)) =
          List.ofFn fun i => WordFactor.joint (xs i) := by simp [List.ofFn_succ, xs]
      rw [hL, geodesicWordMean_eq_cactus_sum hJ₀ hD_eq nCell m hm_cyc1 xs]
      unfold geodesicWordMeanFlat
      let dterm (T : RootedCactus 6) : ℂ :=
        (cumulantProd J₀ m T (fun i => (xs i).1) - cumulantProdFlat J₀ m T (fun i => (xs i).1)) *
        ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod
      have hdiff_eq : (∑ T : RootedCactus 6, cumulantProd J₀ m T (fun i => (xs i).1) *
            ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod) -
          (∑ T : RootedCactus 6, cumulantProdFlat J₀ m T (fun i => (xs i).1) *
            ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod) =
          (cactus6List.map dterm).sum := by
        rw [← Finset.sum_sub_distrib]
        have h1 : (∑ T : RootedCactus 6,
              (cumulantProd J₀ m T (fun i => (xs i).1) *
                ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod -
               cumulantProdFlat J₀ m T (fun i => (xs i).1) *
                ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod)) =
            ∑ T : RootedCactus 6, dterm T :=
          Finset.sum_congr rfl fun T _ => by dsimp only [dterm]; ring
        rw [h1]
        have hsub : (∑ T : RootedCactus 6, dterm T) = ∑ T ∈ cactus6List.toFinset, dterm T := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun T _ hnot => ?_
          cases hns : cactusNoSingletons T
          · dsimp only [dterm]
            rw [(cumulantProd_eq_zero_of_singleton m hm1 T _ hns).1,
                (cumulantProd_eq_zero_of_singleton m hm1 T _ hns).2, _root_.sub_self, zero_mul]
          · exfalso; exact hnot (List.mem_toFinset.mpr (cactus6_noSingletons_mem T hns))
        rw [hsub, List.sum_toFinset _ cactus6List_nodup]
      change ‖(∑ T : RootedCactus 6, _) - (∑ T : RootedCactus 6, _)‖ ≤ _
      rw [hdiff_eq]
      dsimp only [cactus6List, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [add_zero]
      have hpu_nn : 0 ≤ p u := hp_nn u
      have hpv_nn : 0 ≤ p v := hp_nn v
      have hpw_nn : 0 ≤ p w := hp_nn w
      have hpt_nn : 0 ≤ p t := hp_nn t
      have hptp_nn : 0 ≤ p t' := hp_nn t'
      have hpwp_nn : 0 ≤ p w' := hp_nn w'
      have hxs0 : xs 0 = u := rfl
      have hxs1 : xs 1 = w := rfl
      have hxs2 : xs 2 = t := rfl
      have hxs3 : xs 3 = v := rfl
      have hxs4 : xs 4 = t' := rfl
      have hxs5 : xs 5 = w' := rfl
      -- 4 cacti with NO size-2 blocks have `dterm = 0` identically:
      have hd04 : dterm T6_04 = 0 := by
        dsimp only [dterm]; rw [krewerasBlocks_T6_04]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hkw2, hxs0, hxs3, huv.symm, ↓reduceIte,
          mul_zero, zero_mul]
      have hd10 : dterm T6_10 = 0 := by
        dsimp only [dterm]; rw [cumulantProd_eq_listProd, cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_10]
        simp [cumulantListProd, cumulantListProdFlat]
      have hd12 : dterm T6_12 = 0 := by
        dsimp only [dterm]; rw [cumulantProd_eq_listProd, cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_12]
        simp [cumulantListProd, cumulantListProdFlat]
      have hd15 : dterm T6_15 = 0 := by
        dsimp only [dterm]; rw [cumulantProd_eq_listProd, cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_15]
        simp [cumulantListProd, cumulantListProdFlat]
      -- 5 triple-pair cacti (`≤ p u * p v * e2 * 7 * (...)`):
      have hd01 : ‖dterm T6_01‖ ≤ p u * p v * e2 * (7 * if t = u ∧ t' = u then p w * p w' else 0) := by
        dsimp only [dterm]; rw [cumulantProd_eq_listProd, cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_01, krewerasBlocks_T6_01]
        simp only [cumulantListProd, cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          List.length_cons, List.length_nil, mul_one, ↓reduceIte, hkw1, hkw3, hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
        split_ifs with hcond
        · rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (hp_nn w), Real.norm_of_nonneg (hp_nn v), Real.norm_of_nonneg (hp_nn w'), Real.norm_of_nonneg (hp_nn u)]
          have h1 := hk2_triple_sub (fun i : Fin 2 => (xs (([0, 1] : List (Fin 6)).get i)).1)
            (fun i : Fin 2 => (xs (([2, 3] : List (Fin 6)).get i)).1) (fun i : Fin 2 => (xs (([4, 5] : List (Fin 6)).get i)).1)
          have h2 : ‖normCumulantArray J₀ m 2 (fun i : Fin 2 => (xs (([0, 1] : List (Fin 6)).get i)).1) *
              (normCumulantArray J₀ m 2 (fun i : Fin 2 => (xs (([2, 3] : List (Fin 6)).get i)).1) *
               normCumulantArray J₀ m 2 (fun i : Fin 2 => (xs (([4, 5] : List (Fin 6)).get i)).1)) - 1‖ ≤ 7 * e2 := by
            simpa only [mul_assoc] using h1
          calc _ ≤ (7 * e2) * (p w * (p v * (p w' * p u))) :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = _ := by ring
        · simp
      have hd02 : ‖dterm T6_02‖ ≤ p u * p v * e2 * (7 * if t = u ∧ w' = v then p w * p t' else 0) := by
        dsimp only [dterm]; rw [cumulantProd_eq_listProd, cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_02, krewerasBlocks_T6_02]
        simp only [cumulantListProd, cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          List.length_cons, List.length_nil, mul_one, ↓reduceIte, hkw1, hkw2, hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
        by_cases ht : t = u <;> by_cases hwp : w' = v <;> simp only [ht, hwp, and_self, and_false, false_and, ↓reduceIte,
          mul_zero, zero_mul, norm_zero, le_refl]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (hp_nn w), Real.norm_of_nonneg (hp_nn t'), Real.norm_of_nonneg (hp_nn v), Real.norm_of_nonneg (hp_nn u)]
        have h1 := hk2_triple_sub (fun i : Fin 2 => (xs (([0, 1] : List (Fin 6)).get i)).1)
          (fun i : Fin 2 => (xs (([2, 5] : List (Fin 6)).get i)).1) (fun i : Fin 2 => (xs (([3, 4] : List (Fin 6)).get i)).1)
        have h2 : ‖normCumulantArray J₀ m 2 (fun i : Fin 2 => (xs (([0, 1] : List (Fin 6)).get i)).1) *
            (normCumulantArray J₀ m 2 (fun i : Fin 2 => (xs (([2, 5] : List (Fin 6)).get i)).1) *
             normCumulantArray J₀ m 2 (fun i : Fin 2 => (xs (([3, 4] : List (Fin 6)).get i)).1)) - 1‖ ≤ 7 * e2 := by
          simpa only [mul_assoc] using h1
        calc _ ≤ (7 * e2) * (p w * (p t' * (p v * p u))) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = _ := by ring
      have hd05 : ‖dterm T6_05‖ ≤ p u * p v * e2 * (7 * if w = v ∧ t' = u then p t * p w' else 0) := by
        dsimp only [dterm]; rw [cumulantProd_eq_listProd, cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_05, krewerasBlocks_T6_05]
        simp only [cumulantListProd, cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          List.length_cons, List.length_nil, mul_one, ↓reduceIte, hkw1, hkw2, hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
        by_cases hw : w = v <;> by_cases htp : t' = u <;> simp only [hw, htp, and_self, and_false, false_and, ↓reduceIte,
          mul_zero, zero_mul, norm_zero, le_refl]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (hp_nn t), Real.norm_of_nonneg (hp_nn v), Real.norm_of_nonneg (hp_nn w'), Real.norm_of_nonneg (hp_nn u)]
        have h1 := hk2_triple_sub (fun i : Fin 2 => (xs (([0, 3] : List (Fin 6)).get i)).1)
          (fun i : Fin 2 => (xs (([1, 2] : List (Fin 6)).get i)).1) (fun i : Fin 2 => (xs (([4, 5] : List (Fin 6)).get i)).1)
        have h2 : ‖normCumulantArray J₀ m 2 (fun i : Fin 2 => (xs (([0, 3] : List (Fin 6)).get i)).1) *
            (normCumulantArray J₀ m 2 (fun i : Fin 2 => (xs (([1, 2] : List (Fin 6)).get i)).1) *
             normCumulantArray J₀ m 2 (fun i : Fin 2 => (xs (([4, 5] : List (Fin 6)).get i)).1)) - 1‖ ≤ 7 * e2 := by
          simpa only [mul_assoc] using h1
        calc _ ≤ (7 * e2) * (p t * (p v * (p w' * p u))) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = _ := by ring
      have hd07 : ‖dterm T6_07‖ ≤ p u * p v * e2 * (7 * if w = v ∧ w' = v then p t * p t' else 0) := by
        dsimp only [dterm]; rw [cumulantProd_eq_listProd, cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_07, krewerasBlocks_T6_07]
        simp only [cumulantListProd, cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          List.length_cons, List.length_nil, mul_one, ↓reduceIte, hkw1, hkw3, hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
        split_ifs with hcond
        · rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (hp_nn t), Real.norm_of_nonneg (hp_nn t'), Real.norm_of_nonneg (hp_nn v), Real.norm_of_nonneg (hp_nn u)]
          have h1 := hk2_triple_sub (fun i : Fin 2 => (xs (([0, 5] : List (Fin 6)).get i)).1)
            (fun i : Fin 2 => (xs (([1, 2] : List (Fin 6)).get i)).1) (fun i : Fin 2 => (xs (([3, 4] : List (Fin 6)).get i)).1)
          have h2 : ‖normCumulantArray J₀ m 2 (fun i : Fin 2 => (xs (([0, 5] : List (Fin 6)).get i)).1) *
              (normCumulantArray J₀ m 2 (fun i : Fin 2 => (xs (([1, 2] : List (Fin 6)).get i)).1) *
               normCumulantArray J₀ m 2 (fun i : Fin 2 => (xs (([3, 4] : List (Fin 6)).get i)).1)) - 1‖ ≤ 7 * e2 := by
            simpa only [mul_assoc] using h1
          calc _ ≤ (7 * e2) * (p t * (p t' * (p v * p u))) := mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = _ := by ring
        · simp
      have hd08 : ‖dterm T6_08‖ ≤ p u * p v * e2 * (7 * if t' = t ∧ w' = w then p w * p t else 0) := by
        dsimp only [dterm]; rw [cumulantProd_eq_listProd, cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_08, krewerasBlocks_T6_08]
        simp only [cumulantListProd, cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          List.length_cons, List.length_nil, mul_one, ↓reduceIte, hkw1, hkw2, hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
        by_cases htp : t' = t <;> by_cases hwp : w' = w <;> simp only [htp, hwp, and_self, and_false, false_and, ↓reduceIte,
          mul_zero, zero_mul, norm_zero, le_refl]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (hp_nn v), Real.norm_of_nonneg (hp_nn t), Real.norm_of_nonneg (hp_nn w), Real.norm_of_nonneg (hp_nn u)]
        have h1 := hk2_triple_sub (fun i : Fin 2 => (xs (([0, 5] : List (Fin 6)).get i)).1)
          (fun i : Fin 2 => (xs (([1, 4] : List (Fin 6)).get i)).1) (fun i : Fin 2 => (xs (([2, 3] : List (Fin 6)).get i)).1)
        have h2 : ‖normCumulantArray J₀ m 2 (fun i : Fin 2 => (xs (([0, 5] : List (Fin 6)).get i)).1) *
            (normCumulantArray J₀ m 2 (fun i : Fin 2 => (xs (([1, 4] : List (Fin 6)).get i)).1) *
             normCumulantArray J₀ m 2 (fun i : Fin 2 => (xs (([2, 3] : List (Fin 6)).get i)).1)) - 1‖ ≤ 7 * e2 := by
          simpa only [mul_assoc] using h1
        calc _ ≤ (7 * e2) * (p v * (p t * (p w * p u))) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = _ := by ring
      -- 6 `(2, 4)` cacti (`≤ p u * p v * e2 * (K_nat + ε_4) * (...)`):
      have hd03 : ‖dterm T6_03‖ ≤ p u * p v * e2 * ((K_nat + ε_4) * if t = u then p w * p t' * p w' else 0) := by
        dsimp only [dterm]; rw [cumulantProd_eq_listProd, cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_03, krewerasBlocks_T6_03]
        simp only [cumulantListProd, cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          List.length_cons, List.length_nil, mul_one, ↓reduceIte, Nat.reduceEqDiff, one_mul, hkw1, hkw2,
          hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
        split_ifs with ht
        · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hp_nn w), Real.norm_of_nonneg (hp_nn v),
            Real.norm_of_nonneg (hp_nn t'), Real.norm_of_nonneg (hp_nn w'), Real.norm_of_nonneg (hp_nn u)]
          have h1 := hk2_k4_sub (fun i : Fin 2 => (xs (([0, 1] : List (Fin 6)).get i)).1)
            (fun i : Fin 4 => (xs (([2, 3, 4, 5] : List (Fin 6)).get i)).1)
          calc _ ≤ (e2 * (K_nat + ε_4)) * (p w * (p v * (p t' * (p w' * p u)))) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = _ := by ring
        · simp
      have hd06 : ‖dterm T6_06‖ ≤ p u * p v * e2 * ((K_nat + ε_4) * if t' = u then p w * p t * p w' else 0) := by
        dsimp only [dterm]; rw [cumulantProd_eq_listProd, cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_06, krewerasBlocks_T6_06]
        simp only [cumulantListProd, cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          List.length_cons, List.length_nil, mul_one, ↓reduceIte, Nat.reduceEqDiff, mul_one, hkw1, hkw2,
          hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
        split_ifs with htp
        · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hp_nn w), Real.norm_of_nonneg (hp_nn t),
            Real.norm_of_nonneg (hp_nn v), Real.norm_of_nonneg (hp_nn w'), Real.norm_of_nonneg (hp_nn u)]
          have h1 := hk2_k4_sub (fun i : Fin 2 => (xs (([4, 5] : List (Fin 6)).get i)).1)
            (fun i : Fin 4 => (xs (([0, 1, 2, 3] : List (Fin 6)).get i)).1)
          rw [mul_comm (normCumulantArray J₀ m 4 _)]
          calc _ ≤ (e2 * (K_nat + ε_4)) * (p w * (p t * (p v * (p w' * p u)))) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = _ := by ring
        · simp
      have hd09 : ‖dterm T6_09‖ ≤ p u * p v * e2 * ((K_nat + ε_4) * if w' = w then p w * p t * p t' else 0) := by
        dsimp only [dterm]; rw [cumulantProd_eq_listProd, cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_09, krewerasBlocks_T6_09]
        simp only [cumulantListProd, cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          List.length_cons, List.length_nil, mul_one, ↓reduceIte, Nat.reduceEqDiff, one_mul, hkw1, hkw2,
          hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
        split_ifs with hwp
        · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hp_nn t), Real.norm_of_nonneg (hp_nn v),
            Real.norm_of_nonneg (hp_nn t'), Real.norm_of_nonneg (hp_nn w), Real.norm_of_nonneg (hp_nn u)]
          have h1 := hk2_k4_sub (fun i : Fin 2 => (xs (([0, 5] : List (Fin 6)).get i)).1)
            (fun i : Fin 4 => (xs (([1, 2, 3, 4] : List (Fin 6)).get i)).1)
          calc _ ≤ (e2 * (K_nat + ε_4)) * (p t * (p v * (p t' * (p w * p u)))) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = _ := by ring
        · simp
      have hd11 : ‖dterm T6_11‖ ≤ p u * p v * e2 * ((K_nat + ε_4) * if w' = v then p w * p t * p t' else 0) := by
        dsimp only [dterm]; rw [cumulantProd_eq_listProd, cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_11, krewerasBlocks_T6_11]
        simp only [cumulantListProd, cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          List.length_cons, List.length_nil, mul_one, ↓reduceIte, Nat.reduceEqDiff, mul_one, hkw1, hkw2,
          hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
        split_ifs with hwp
        · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hp_nn w), Real.norm_of_nonneg (hp_nn t),
            Real.norm_of_nonneg (hp_nn t'), Real.norm_of_nonneg (hp_nn v), Real.norm_of_nonneg (hp_nn u)]
          have h1 := hk2_k4_sub (fun i : Fin 2 => (xs (([3, 4] : List (Fin 6)).get i)).1)
            (fun i : Fin 4 => (xs (([0, 1, 2, 5] : List (Fin 6)).get i)).1)
          rw [mul_comm (normCumulantArray J₀ m 4 _)]
          calc _ ≤ (e2 * (K_nat + ε_4)) * (p w * (p t * (p t' * (p v * p u)))) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = _ := by ring
        · simp
      have hd13 : ‖dterm T6_13‖ ≤ p u * p v * e2 * ((K_nat + ε_4) * if t' = t then p w * p t * p w' else 0) := by
        dsimp only [dterm]; rw [cumulantProd_eq_listProd, cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_13, krewerasBlocks_T6_13]
        simp only [cumulantListProd, cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          List.length_cons, List.length_nil, mul_one, ↓reduceIte, Nat.reduceEqDiff, mul_one, hkw1, hkw2,
          hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
        split_ifs with htp
        · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hp_nn w), Real.norm_of_nonneg (hp_nn v),
            Real.norm_of_nonneg (hp_nn t), Real.norm_of_nonneg (hp_nn w'), Real.norm_of_nonneg (hp_nn u)]
          have h1 := hk2_k4_sub (fun i : Fin 2 => (xs (([2, 3] : List (Fin 6)).get i)).1)
            (fun i : Fin 4 => (xs (([0, 1, 4, 5] : List (Fin 6)).get i)).1)
          rw [mul_comm (normCumulantArray J₀ m 4 _)]
          calc _ ≤ (e2 * (K_nat + ε_4)) * (p w * (p v * (p t * (p w' * p u)))) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = _ := by ring
        · simp
      have hd14 : ‖dterm T6_14‖ ≤ p u * p v * e2 * ((K_nat + ε_4) * if w = v then p t * p t' * p w' else 0) := by
        dsimp only [dterm]; rw [cumulantProd_eq_listProd, cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_14, krewerasBlocks_T6_14]
        simp only [cumulantListProd, cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          List.length_cons, List.length_nil, mul_one, ↓reduceIte, Nat.reduceEqDiff, mul_one, hkw1, hkw2,
          hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
        split_ifs with hw
        · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hp_nn t), Real.norm_of_nonneg (hp_nn v),
            Real.norm_of_nonneg (hp_nn t'), Real.norm_of_nonneg (hp_nn w'), Real.norm_of_nonneg (hp_nn u)]
          have h1 := hk2_k4_sub (fun i : Fin 2 => (xs (([1, 2] : List (Fin 6)).get i)).1)
            (fun i : Fin 4 => (xs (([0, 3, 4, 5] : List (Fin 6)).get i)).1)
          rw [mul_comm (normCumulantArray J₀ m 4 _)]
          calc _ ≤ (e2 * (K_nat + ε_4)) * (p t * (p v * (p t' * (p w' * p u)))) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = _ := by ring
        · simp
      rw [hd04, hd10, hd12, hd15]; simp only [add_zero, zero_add]
      have htri11 : ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ : ℂ,
          ‖a₁ + (a₂ + (a₃ + (a₄ + (a₅ + (a₆ + (a₇ + (a₈ + (a₉ + (a₁₀ + a₁₁)))))))))‖ ≤
          ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖ + ‖a₇‖ + ‖a₈‖ + ‖a₉‖ + ‖a₁₀‖ + ‖a₁₁‖ :=
        fun a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ => by
          linarith [norm_add_le a₁ (a₂ + (a₃ + (a₄ + (a₅ + (a₆ + (a₇ + (a₈ + (a₉ + (a₁₀ + a₁₁))))))))),
            norm_add_le a₂ (a₃ + (a₄ + (a₅ + (a₆ + (a₇ + (a₈ + (a₉ + (a₁₀ + a₁₁)))))))),
            norm_add_le a₃ (a₄ + (a₅ + (a₆ + (a₇ + (a₈ + (a₉ + (a₁₀ + a₁₁))))))),
            norm_add_le a₄ (a₅ + (a₆ + (a₇ + (a₈ + (a₉ + (a₁₀ + a₁₁)))))),
            norm_add_le a₅ (a₆ + (a₇ + (a₈ + (a₉ + (a₁₀ + a₁₁))))),
            norm_add_le a₆ (a₇ + (a₈ + (a₉ + (a₁₀ + a₁₁)))),
            norm_add_le a₇ (a₈ + (a₉ + (a₁₀ + a₁₁))),
            norm_add_le a₈ (a₉ + (a₁₀ + a₁₁)),
            norm_add_le a₉ (a₁₀ + a₁₁),
            norm_add_le a₁₀ a₁₁]
      refine (htri11 _ _ _ _ _ _ _ _ _ _ _).trans ?_
      linarith [hd01, hd02, hd03, hd05, hd06, hd07, hd08, hd09, hd11, hd13, hd14]
    refine (Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ =>
      Finset.sum_le_sum fun w' _ => hpt w t t' w').trans ?_
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_ite2 : ∀ (c₁ c₂ : Fin J₀ × Fin J),
        (∑ a : Fin J₀ × Fin J, ∑ b : Fin J₀ × Fin J, ∑ c : Fin J₀ × Fin J, ∑ d : Fin J₀ × Fin J,
          if b = c₁ ∧ c = c₂ then p a * p d else 0) = 1 := fun c₁ c₂ => by
      have hin : ∀ a : Fin J₀ × Fin J,
          (∑ b : Fin J₀ × Fin J, ∑ c : Fin J₀ × Fin J, ∑ d : Fin J₀ × Fin J,
            if b = c₁ ∧ c = c₂ then p a * p d else 0) = p a := fun a => by
        rw [Finset.sum_eq_single c₁ (fun b _ hb => by simp [hb]) (fun h => (h (Finset.mem_univ _)).elim)]
        rw [Finset.sum_eq_single c₂ (fun c _ hc => by simp [hc]) (fun h => (h (Finset.mem_univ _)).elim)]
        simp only [true_and, ite_true, ← Finset.mul_sum, hp_sum, mul_one]
      simp_rw [hin, hp_sum]
    have hsum_ite1 : ∀ (c₁ : Fin J₀ × Fin J),
        (∑ a : Fin J₀ × Fin J, ∑ b : Fin J₀ × Fin J, ∑ c : Fin J₀ × Fin J, ∑ d : Fin J₀ × Fin J,
          if b = c₁ then p a * p c * p d else 0) = 1 := fun c₁ => by
      have hin : ∀ a : Fin J₀ × Fin J,
          (∑ b : Fin J₀ × Fin J, ∑ c : Fin J₀ × Fin J, ∑ d : Fin J₀ × Fin J,
            if b = c₁ then p a * p c * p d else 0) = p a := fun a => by
        rw [Finset.sum_eq_single c₁ (fun b _ hb => by simp [hb]) (fun h => (h (Finset.mem_univ _)).elim)]
        simp only [ite_true, ← Finset.mul_sum, hp_sum, mul_one]
      simp_rw [hin, hp_sum]
    have h1 : (∑ w, ∑ t, ∑ t', ∑ w', if t = u ∧ t' = u then p w * p w' else 0) = 1 := hsum_ite2 u u
    have h2 : (∑ w, ∑ t, ∑ t', ∑ w', if t = u ∧ w' = v then p w * p t' else 0) = 1 := by
      have : (∑ w, ∑ t, ∑ t', ∑ w', if t = u ∧ w' = v then p w * p t' else 0) =
          ∑ w, ∑ t, ∑ w', ∑ t', if t = u ∧ w' = v then p w * p t' else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [this]; exact hsum_ite2 u v
    have h3 : (∑ w, ∑ t, ∑ t', ∑ w', if w = v ∧ t' = u then p t * p w' else 0) = 1 := by
      rw [Finset.sum_comm]; exact hsum_ite2 v u
    have h4 : (∑ w, ∑ t, ∑ t', ∑ w', if w = v ∧ w' = v then p t * p t' else 0) = 1 := by
      rw [Finset.sum_comm]
      have : (∑ t, ∑ w, ∑ t', ∑ w', if w = v ∧ w' = v then p t * p t' else 0) =
          ∑ t, ∑ w, ∑ w', ∑ t', if w = v ∧ w' = v then p t * p t' else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [this]; exact hsum_ite2 v v
    have h5 : (∑ w, ∑ t, ∑ t', ∑ w', if t' = t ∧ w' = w then p w * p t else 0) = 1 := by
      have : ∀ w t : Fin J₀ × Fin J, (∑ t', ∑ w', if t' = t ∧ w' = w then p w * p t else 0) = p w * p t := fun w t => by
        rw [Finset.sum_eq_single t (fun t' _ ht' => by simp [ht']) (fun h => (h (Finset.mem_univ _)).elim)]
        rw [Finset.sum_eq_single w (fun w' _ hw' => by simp [hw']) (fun h => (h (Finset.mem_univ _)).elim)]
        simp
      simp_rw [this, ← Finset.mul_sum, hp_sum, mul_one]; exact hp_sum
    have h6 : (∑ w, ∑ t, ∑ t', ∑ w', if t = u then p w * p t' * p w' else 0) = 1 := hsum_ite1 u
    have h7 : (∑ w, ∑ t, ∑ t', ∑ w', if t' = u then p w * p t * p w' else 0) = 1 := by
      have : (∑ w, ∑ t, ∑ t', ∑ w', if t' = u then p w * p t * p w' else 0) =
          ∑ w, ∑ t', ∑ t, ∑ w', if t' = u then p w * p t * p w' else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [this]; exact hsum_ite1 u
    have h8 : (∑ w, ∑ t, ∑ t', ∑ w', if w' = w then p w * p t * p t' else 0) = 1 := by
      have : ∀ w t t' : Fin J₀ × Fin J, (∑ w', if w' = w then p w * p t * p t' else 0) = p w * p t * p t' := fun w t t' => by
        rw [Finset.sum_eq_single w (fun w' _ hw' => if_neg hw') (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl]
      simp_rw [this, ← Finset.mul_sum, hp_sum, mul_one, ← Finset.mul_sum, hp_sum, mul_one]; exact hp_sum
    have h9 : (∑ w, ∑ t, ∑ t', ∑ w', if w' = v then p w * p t * p t' else 0) = 1 := by
      have : ∀ w t t' : Fin J₀ × Fin J, (∑ w', if w' = v then p w * p t * p t' else 0) = p w * p t * p t' := fun w t t' => by
        rw [Finset.sum_eq_single v (fun w' _ hw' => if_neg hw') (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl]
      simp_rw [this, ← Finset.mul_sum, hp_sum, mul_one, ← Finset.mul_sum, hp_sum, mul_one]; exact hp_sum
    have h10 : (∑ w, ∑ t, ∑ t', ∑ w', if t' = t then p w * p t * p w' else 0) = 1 := by
      have : ∀ w t : Fin J₀ × Fin J, (∑ t', ∑ w', if t' = t then p w * p t * p w' else 0) = p w * p t := fun w t => by
        rw [Finset.sum_eq_single t (fun t' _ ht' => by simp [ht']) (fun h => (h (Finset.mem_univ _)).elim)]
        simp only [ite_true, ← Finset.mul_sum, hp_sum, mul_one]
      simp_rw [this, ← Finset.mul_sum, hp_sum, mul_one]; exact hp_sum
    have h11 : (∑ w, ∑ t, ∑ t', ∑ w', if w = v then p t * p t' * p w' else 0) = 1 := by
      rw [Finset.sum_comm]; exact hsum_ite1 v
    simp_rw [Finset.sum_add_distrib]
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]; ring_nf; exact le_rfl
  have hB_entry : ∀ idx₁ idx₂ : HeadIdx4 h,
      ‖M_err idx₁ idx₂‖ ≤
        C_fast * ((h : ℝ) + 1) ^ 8 * (1 + ε_3 ^ 2 + ε_4 ^ 2 + ε_6) *
          (δ_PM + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + (J : ℝ)⁻¹) := by
    intro idx₁ idx₂
    have hsplit_M : M_err idx₁ idx₂ =
        (M_full idx₁ idx₂ - M_flat idx₁ idx₂) - M_diag idx₁ idx₂ +
        (sixTermMatAll hl hJ p m idx₁ idx₂ - sixTermMatAll hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂) := by
      dsimp only [M_err]; rw [hflat_eq idx₁ idx₂]; ring
    rw [hsplit_M]
    -- Piece (A): `‖M_full - M_flat‖ ≤ 16 * BF^2 * (95 + 18 * (K_nat + ε_4)) * e2`
    have hA_bd : ‖M_full idx₁ idx₂ - M_flat idx₁ idx₂‖ ≤ 16 * BF ^ 2 * (95 + 18 * (K_nat + ε_4)) * e2 := by
      dsimp only [M_full, M_flat]
      simp_rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm_uv : ∀ u v : Fin J₀ × Fin J,
          ‖(if u ≠ v ∧ 0 < p u ∧ 0 < p v then
              16 * (∑ w, ∑ t, ∑ t', ∑ w',
                ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                    (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) *
                  fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w']) -
              16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
                (∑ w', ∑ t', ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                    (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                  star (geodesicWordMean (D / J₀) nCell m [.joint u, .joint w', .joint t', .joint v])) *
                (∑ w, ∑ t, ((fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                  geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v])
            else 0) -
           (if u ≠ v ∧ 0 < p u ∧ 0 < p v then
              16 * (∑ w, ∑ t, ∑ t', ∑ w',
                ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                    (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) *
                  fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v, t', w']) -
              16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
                (∑ w', ∑ t', ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                    (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                  star (geodesicWordMeanFlat (D := D) nCell m ![u, w', t', v])) *
                (∑ w, ∑ t, ((fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                  geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v])
            else 0)‖ ≤ p u * p v * (16 * BF ^ 2 * (95 + 18 * (K_nat + ε_4)) * e2) := by
        intro u v
        by_cases hcond : u ≠ v ∧ 0 < p u ∧ 0 < p v
        · rw [if_pos hcond, if_pos hcond]
          let S1 : ℂ := ∑ w', ∑ t', ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
              (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
            star (geodesicWordMean (D / J₀) nCell m [.joint u, .joint w', .joint t', .joint v])
          let S2 : ℂ := ∑ w, ∑ t, ((fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
              (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
            geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v]
          let S1f : ℂ := ∑ w', ∑ t', ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
              (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
            star (geodesicWordMeanFlat (D := D) nCell m ![u, w', t', v])
          let S2f : ℂ := ∑ w, ∑ t, ((fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
              (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
            geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v]
          have hS1_sub : ‖S1 - S1f‖ ≤ BF * (p u * p v * (6 * e2)) := by
            dsimp only [S1, S1f]; simp_rw [← Finset.sum_sub_distrib, ← mul_sub, ← star_sub]
            have hpt : ∀ w' t', ‖((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                  (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                star (geodesicWordMean (D / J₀) nCell m [.joint u, .joint w', .joint t', .joint v] -
                  geodesicWordMeanFlat (D := D) nCell m ![u, w', t', v])‖ ≤
                BF * ‖geodesicWordMean (D / J₀) nCell m [.joint u, .joint w', .joint t', .joint v] -
                  geodesicWordMeanFlat (D := D) nCell m ![u, w', t', v]‖ := by
              intro w' t'
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
              exact mul_le_mul_of_nonneg_right (hF_bd idx₁ u w' t' v) (norm_nonneg _)
            calc ‖∑ w', ∑ t', ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                    (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                  star (geodesicWordMean (D / J₀) nCell m [.joint u, .joint w', .joint t', .joint v] -
                    geodesicWordMeanFlat (D := D) nCell m ![u, w', t', v])‖
                ≤ ∑ w', ∑ t', BF * ‖geodesicWordMean (D / J₀) nCell m [.joint u, .joint w', .joint t', .joint v] -
                    geodesicWordMeanFlat (D := D) nCell m ![u, w', t', v]‖ :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun w' _ => (norm_sum_le _ _).trans
                    (Finset.sum_le_sum fun t' _ => hpt w' t'))
              _ = BF * ∑ w', ∑ t', ‖geodesicWordMean (D / J₀) nCell m [.joint u, .joint w', .joint t', .joint v] -
                    geodesicWordMeanFlat (D := D) nCell m ![u, w', t', v]‖ := by
                  simp_rw [← Finset.mul_sum]
              _ ≤ BF * (p u * p v * (6 * e2)) := mul_le_mul_of_nonneg_left (h4_sub_sum u v) hBF_nn
          have hS2_sub : ‖S2 - S2f‖ ≤ BF * (p u * p v * (6 * e2)) := by
            dsimp only [S2, S2f]; simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
            have hpt : ∀ w t, ‖((fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                  (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                (geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v] -
                  geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v])‖ ≤
                BF * ‖geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v] -
                  geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v]‖ := by
              intro w t
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hF_bd idx₂ u w t v) (norm_nonneg _)
            calc ‖∑ w, ∑ t, ((fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                  (geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v] -
                    geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v])‖
                ≤ ∑ w, ∑ t, BF * ‖geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v] -
                    geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v]‖ :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => (norm_sum_le _ _).trans
                    (Finset.sum_le_sum fun t _ => hpt w t))
              _ = BF * ∑ w, ∑ t, ‖geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v] -
                    geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v]‖ := by
                  simp_rw [← Finset.mul_sum]
              _ ≤ BF * (p u * p v * (6 * e2)) := mul_le_mul_of_nonneg_left (h4_sub_sum u v) hBF_nn
          have hS2_bd : ‖S2‖ ≤ BF * (p u * p v * (8 + K_nat + ε_4)) := by
            dsimp only [S2]
            have hpt : ∀ w t, ‖((fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                  (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v]‖ ≤
                BF * ‖geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v]‖ := by
              intro w t
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hF_bd idx₂ u w t v) (norm_nonneg _)
            calc ‖∑ w, ∑ t, ((fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                  geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v]‖
                ≤ ∑ w, ∑ t, BF * ‖geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v]‖ :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => (norm_sum_le _ _).trans
                    (Finset.sum_le_sum fun t _ => hpt w t))
              _ = BF * ∑ w, ∑ t, ‖geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v]‖ := by
                  simp_rw [← Finset.mul_sum]
              _ ≤ BF * (p u * p v * (8 + K_nat + ε_4)) := mul_le_mul_of_nonneg_left (h4_full_sum u v) hBF_nn
          have hS1f_bd : ‖S1f‖ ≤ BF * (p u * p v * (2 + K_nat + ε_4)) := by
            dsimp only [S1f]
            have hpt : ∀ w' t', ‖((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                  (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                star (geodesicWordMeanFlat (D := D) nCell m ![u, w', t', v])‖ ≤
                BF * ‖geodesicWordMeanFlat (D := D) nCell m ![u, w', t', v]‖ := by
              intro w' t'
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
              exact mul_le_mul_of_nonneg_right (hF_bd idx₁ u w' t' v) (norm_nonneg _)
            calc ‖∑ w', ∑ t', ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                    (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                  star (geodesicWordMeanFlat (D := D) nCell m ![u, w', t', v])‖
                ≤ ∑ w', ∑ t', BF * ‖geodesicWordMeanFlat (D := D) nCell m ![u, w', t', v]‖ :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun w' _ => (norm_sum_le _ _).trans
                    (Finset.sum_le_sum fun t' _ => hpt w' t'))
              _ = BF * ∑ w', ∑ t', ‖geodesicWordMeanFlat (D := D) nCell m ![u, w', t', v]‖ := by
                  simp_rw [← Finset.mul_sum]
              _ ≤ BF * (p u * p v * (2 + K_nat + ε_4)) := mul_le_mul_of_nonneg_left (h4_flat_sum u v) hBF_nn
          have h6_part : ‖16 * (∑ w, ∑ t, ∑ t', ∑ w',
                ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                    (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) *
                  fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w']) -
              16 * (∑ w, ∑ t, ∑ t', ∑ w',
                ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                    (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) *
                  fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v, t', w'])‖ ≤
              p u * p v * (16 * BF ^ 2 * (35 + 6 * (K_nat + ε_4)) * e2) := by
            rw [← mul_sub]; simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
            rw [norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num]
            have hpt : ∀ w t t' w',
                ‖((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                      (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) *
                    fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                      (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                  (geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] -
                    geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v, t', w'])‖ ≤
                BF ^ 2 * ‖geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] -
                    geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v, t', w']‖ := by
              intro w t t' w'
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right
                ((mul_le_mul (hF_bd idx₁ u w' t' v) (hF_bd idx₂ u w t v) (abs_nonneg _) hBF_nn).trans_eq (sq BF).symm)
                (norm_nonneg _)
            have hsum4 : ‖∑ w, ∑ t, ∑ t', ∑ w',
                  ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                        (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) *
                      fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                        (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) : ℝ) : ℂ) *
                    (geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] -
                      geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v, t', w'])‖ ≤
                BF ^ 2 * (p u * p v * (35 + 6 * (K_nat + ε_4)) * e2) := by
              calc _ ≤ ∑ w, ∑ t, ∑ t', ∑ w', BF ^ 2 *
                      ‖geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] -
                        geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v, t', w']‖ :=
                    (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ =>
                    (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ =>
                    (norm_sum_le _ _).trans (Finset.sum_le_sum fun t' _ =>
                    (norm_sum_le _ _).trans (Finset.sum_le_sum fun w' _ => hpt w t t' w'))))
                _ = BF ^ 2 * ∑ w, ∑ t, ∑ t', ∑ w',
                      ‖geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] -
                        geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v, t', w']‖ := by
                    simp_rw [← Finset.mul_sum]
                _ ≤ BF ^ 2 * (p u * p v * (35 + 6 * (K_nat + ε_4)) * e2) :=
                    mul_le_mul_of_nonneg_left (h6_sub_sum u v hcond.1) (sq_nonneg BF)
            exact (mul_le_mul_of_nonneg_left hsum4 (by norm_num)).trans_eq (by ring)
          have hAA_part : ‖16 * (((p u * p v : ℝ) : ℂ))⁻¹ * S1 * S2 - 16 * (((p u * p v : ℝ) : ℂ))⁻¹ * S1f * S2f‖ ≤
              p u * p v * (16 * BF ^ 2 * (60 + 12 * (K_nat + ε_4)) * e2) := by
            have heq : 16 * (((p u * p v : ℝ) : ℂ))⁻¹ * S1 * S2 - 16 * (((p u * p v : ℝ) : ℂ))⁻¹ * S1f * S2f =
                16 * (((p u * p v : ℝ) : ℂ))⁻¹ * ((S1 - S1f) * S2 + S1f * (S2 - S2f)) := by ring
            rw [heq, norm_mul, norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (hp_nn u) (hp_nn v))]
            have hpuv : 0 < p u * p v := mul_pos hcond.2.1 hcond.2.2
            have hinner : ‖(S1 - S1f) * S2 + S1f * (S2 - S2f)‖ ≤
                (p u * p v) ^ 2 * (BF ^ 2 * (60 + 12 * (K_nat + ε_4)) * e2) := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, norm_mul]
              have h1 := mul_le_mul hS1_sub hS2_bd (norm_nonneg _) (by positivity)
              have h2 := mul_le_mul hS1f_bd hS2_sub (norm_nonneg _) (by positivity)
              linarith
            calc 16 * (p u * p v)⁻¹ * ‖(S1 - S1f) * S2 + S1f * (S2 - S2f)‖
                ≤ 16 * (p u * p v)⁻¹ * ((p u * p v) ^ 2 * (BF ^ 2 * (60 + 12 * (K_nat + ε_4)) * e2)) :=
                  mul_le_mul_of_nonneg_left hinner (by positivity)
              _ = p u * p v * (16 * BF ^ 2 * (60 + 12 * (K_nat + ε_4)) * e2) := by field_simp [hpuv.ne']
          have hsub_rearr : ∀ a b c d : ℂ, (a - b) - (c - d) = (a - c) - (b - d) := fun _ _ _ _ => by ring
          rw [hsub_rearr]
          refine (norm_sub_le _ _).trans ?_
          linarith [h6_part, hAA_part]
        · rw [if_neg hcond, if_neg hcond, _root_.sub_self, norm_zero]
          have : 0 ≤ p u * p v := mul_nonneg (hp_nn u) (hp_nn v)
          positivity
      calc ∑ u, ‖∑ v, (_ - _)‖ ≤ ∑ u, ∑ v, ‖_ - _‖ := Finset.sum_le_sum fun u _ => norm_sum_le _ _
        _ ≤ ∑ u, ∑ v, p u * p v * (16 * BF ^ 2 * (95 + 18 * (K_nat + ε_4)) * e2) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm_uv u v
        _ = (∑ u, p u) * (∑ v, p v) * (16 * BF ^ 2 * (95 + 18 * (K_nat + ε_4)) * e2) := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = 16 * BF ^ 2 * (95 + 18 * (K_nat + ε_4)) * e2 := by rw [hp_sum, mul_one, one_mul]
    -- Piece (B): `‖M_diag‖ ≤ 16 * BF^2 * (10 * K_nat^2 * S_ε) * ((J : ℝ)⁻¹ + δ_PM)`
    have hKS_1 : (1 : ℝ) ≤ K_nat ^ 2 * S_ε := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hKnat_ge1) hS_ge1
    have hKS_S : S_ε ≤ K_nat ^ 2 * S_ε := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hKnat_ge1)
    have hKS_K : K_nat * S_ε ≤ K_nat ^ 2 * S_ε := by
      have hK_le : K_nat ≤ K_nat ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hK_le (by positivity)
    have hB_diag : ‖M_diag idx₁ idx₂‖ ≤ 16 * BF ^ 2 * (10 * K_nat ^ 2 * S_ε) * ((J : ℝ)⁻¹ + δ_PM) := by
      have hp_le : ∀ u : Fin J₀ × Fin J, p u ≤ (J : ℝ)⁻¹ + δ_PM := fun u => by
        have h1 : wtPM_pos hl hJ₀ hJ τ b u ≤ (J : ℝ)⁻¹ := wtPM_pos_le_inv_J hl hJ₀ hJ hτ0 hb u
        have h2 : |p u - wtPM_pos hl hJ₀ hJ τ b u| ≤ δ_PM :=
          Finset.single_le_sum (f := fun z => |nCell z / (D : ℝ) - wtPM_pos hl hJ₀ hJ τ b z|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ u)
        linarith [(abs_le.mp h2).2]
      have hp2_sum : (∑ u : Fin J₀ × Fin J, p u * p u) ≤ (J : ℝ)⁻¹ + δ_PM := by
        calc ∑ u, p u * p u ≤ ∑ u, p u * ((J : ℝ)⁻¹ + δ_PM) :=
              Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hp_le u) (hp_nn u)
          _ = (∑ u, p u) * ((J : ℝ)⁻¹ + δ_PM) := (Finset.sum_mul _ _ _).symm
          _ = (J : ℝ)⁻¹ + δ_PM := by rw [hp_sum, one_mul]
      let t1 (u : Fin J₀ × Fin J) : ℂ :=
        ∑ w, ∑ t, ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) *
          fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) * (p w * p t) : ℝ) : ℂ)
      let t2 (u : Fin J₀ × Fin J) : ℂ :=
        ∑ w, ∑ t, ∑ t', ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t'.2) (newCellRep hl hJ u.2) *
          fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) * (p w * p t * p t') : ℝ) : ℂ) *
          normCumulantArray J₀ m 4 ![w.1, t.1, u.1, t'.1]
      let t3 (u : Fin J₀ × Fin J) : ℂ :=
        ∑ w, ∑ t, ∑ w', ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) *
          fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) * (p w * p t * p w') : ℝ) : ℂ) *
          normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1]
      let t4 (u : Fin J₀ × Fin J) : ℂ :=
        ∑ w, ∑ t, ∑ t', ∑ w', ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
            (newCellRep hl hJ t'.2) (newCellRep hl hJ u.2) *
          fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) * (p w * p t * p t' * p w') : ℝ) : ℂ) *
          (normCumulantArray J₀ m 6 ![u.1, w.1, t.1, u.1, t'.1, w'.1] -
           star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, u.1]) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, u.1])
      let t5 (u : Fin J₀ × Fin J) : ℂ :=
        ∑ w, ∑ t, ∑ t', ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ t.2)
            (newCellRep hl hJ t'.2) (newCellRep hl hJ u.2) *
          fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) * (p w * p t * p t') : ℝ) : ℂ) *
          normCumulantArray J₀ m 3 ![u.1, w.1, t.1] * normCumulantArray J₀ m 3 ![t.1, u.1, t'.1]
      let t6 (u : Fin J₀ × Fin J) : ℂ :=
        ∑ w, ∑ t, ∑ w', ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
            (newCellRep hl hJ w.2) (newCellRep hl hJ u.2) *
          fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) * (p w * p t * p w') : ℝ) : ℂ) *
          normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, u.1]
      have hMdiag_eq : M_diag idx₁ idx₂ = ∑ u : Fin J₀ × Fin J,
          16 * ((p u * p u : ℝ) : ℂ) * (t1 u + t2 u + t3 u + t4 u + t5 u + t6 u) := rfl
      rw [hMdiag_eq]
      refine (norm_sum_le _ _).trans ?_
      have hterm_u : ∀ u : Fin J₀ × Fin J,
          ‖16 * ((p u * p u : ℝ) : ℂ) * (t1 u + t2 u + t3 u + t4 u + t5 u + t6 u)‖ ≤
            (p u * p u) * (16 * BF ^ 2 * (10 * K_nat ^ 2 * S_ε)) := by
        intro u
        rw [norm_mul, norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (hp_nn u) (hp_nn u))]
        have hb1 : ‖t1 u‖ ≤ BF ^ 2 := by
          dsimp only [t1]
          have hpt : ∀ w t : Fin J₀ × Fin J,
              ‖((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) *
                  fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) * (p w * p t) : ℝ) : ℂ)‖ ≤
                BF ^ 2 * (p w * p t) := by
            intro w t
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (hp_nn w) (hp_nn t))]
            exact mul_le_mul_of_nonneg_right
              ((mul_le_mul (hF_bd idx₁ u w t u) (hF_bd idx₂ u w t u) (abs_nonneg _) hBF_nn).trans_eq (sq BF).symm)
              (mul_nonneg (hp_nn w) (hp_nn t))
          calc ‖∑ w, ∑ t, _‖ ≤ ∑ w, ∑ t, BF ^ 2 * (p w * p t) :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => hpt w t))
            _ = BF ^ 2 := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hp_sum, mul_one]
        have hb2 : ‖t2 u‖ ≤ BF ^ 2 * (K_nat + ε_4) := by
          dsimp only [t2]
          have hpt : ∀ w t t' : Fin J₀ × Fin J,
              ‖((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t'.2) (newCellRep hl hJ u.2) *
                  fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) * (p w * p t * p t') : ℝ) : ℂ) *
                normCumulantArray J₀ m 4 ![w.1, t.1, u.1, t'.1]‖ ≤
                BF ^ 2 * (p w * p t * p t') * (K_nat + ε_4) := by
            intro w t t'
            have hp3 : 0 ≤ p w * p t * p t' := mul_nonneg (mul_nonneg (hp_nn w) (hp_nn t)) (hp_nn t')
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp3]
            exact mul_le_mul (mul_le_mul_of_nonneg_right
              ((mul_le_mul (hF_bd idx₁ u w t' u) (hF_bd idx₂ u w t u) (abs_nonneg _) hBF_nn).trans_eq (sq BF).symm)
              hp3) (hk4_bd _) (norm_nonneg _) (mul_nonneg (sq_nonneg BF) hp3)
          calc ‖∑ w, ∑ t, ∑ t', _‖ ≤ ∑ w, ∑ t, ∑ t', BF ^ 2 * (p w * p t * p t') * (K_nat + ε_4) :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun t' _ => hpt w t t')))
            _ = BF ^ 2 * (K_nat + ε_4) := by
                have hrew : ∀ w t t' : Fin J₀ × Fin J,
                    BF ^ 2 * (p w * p t * p t') * (K_nat + ε_4) = (BF ^ 2 * (K_nat + ε_4)) * (p w * (p t * p t')) :=
                  fun w t t' => by ring
                simp only [hrew, ← Finset.mul_sum, hp_sum, mul_one]
        have hb3 : ‖t3 u‖ ≤ BF ^ 2 * (K_nat + ε_4) := by
          dsimp only [t3]
          have hpt : ∀ w t w' : Fin J₀ × Fin J,
              ‖((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) *
                  fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) * (p w * p t * p w') : ℝ) : ℂ) *
                normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1]‖ ≤
                BF ^ 2 * (p w * p t * p w') * (K_nat + ε_4) := by
            intro w t w'
            have hp3 : 0 ≤ p w * p t * p w' := mul_nonneg (mul_nonneg (hp_nn w) (hp_nn t)) (hp_nn w')
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp3]
            exact mul_le_mul (mul_le_mul_of_nonneg_right
              ((mul_le_mul (hF_bd idx₁ u w' t u) (hF_bd idx₂ u w t u) (abs_nonneg _) hBF_nn).trans_eq (sq BF).symm)
              hp3) (hk4_bd _) (norm_nonneg _) (mul_nonneg (sq_nonneg BF) hp3)
          calc ‖∑ w, ∑ t, ∑ w', _‖ ≤ ∑ w, ∑ t, ∑ w', BF ^ 2 * (p w * p t * p w') * (K_nat + ε_4) :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun w' _ => hpt w t w')))
            _ = BF ^ 2 * (K_nat + ε_4) := by
                have hrew : ∀ w t w' : Fin J₀ × Fin J,
                    BF ^ 2 * (p w * p t * p w') * (K_nat + ε_4) = (BF ^ 2 * (K_nat + ε_4)) * (p w * (p t * p w')) :=
                  fun w t w' => by ring
                simp only [hrew, ← Finset.mul_sum, hp_sum, mul_one]
        have hb4 : ‖t4 u‖ ≤ BF ^ 2 * ((K_nat + ε_6) + (K_nat + ε_4) ^ 2) := by
          dsimp only [t4]
          have hpt : ∀ w t t' w' : Fin J₀ × Fin J,
              ‖((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                    (newCellRep hl hJ t'.2) (newCellRep hl hJ u.2) *
                  fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) * (p w * p t * p t' * p w') : ℝ) : ℂ) *
                (normCumulantArray J₀ m 6 ![u.1, w.1, t.1, u.1, t'.1, w'.1] -
                  star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, u.1]) *
                    normCumulantArray J₀ m 4 ![u.1, w.1, t.1, u.1])‖ ≤
                BF ^ 2 * (p w * p t * p t' * p w') * ((K_nat + ε_6) + (K_nat + ε_4) ^ 2) := by
            intro w t t' w'
            have hp4 : 0 ≤ p w * p t * p t' * p w' :=
              mul_nonneg (mul_nonneg (mul_nonneg (hp_nn w) (hp_nn t)) (hp_nn t')) (hp_nn w')
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp4]
            have h64 : ‖normCumulantArray J₀ m 6 ![u.1, w.1, t.1, u.1, t'.1, w'.1] -
                star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, u.1]) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, u.1]‖ ≤
                (K_nat + ε_6) + (K_nat + ε_4) ^ 2 := by
              refine (norm_sub_le _ _).trans (add_le_add (hk6_bd _) ?_)
              rw [norm_mul, norm_star]
              exact (mul_le_mul (hk4_bd _) (hk4_bd _) (norm_nonneg _) (by positivity)).trans_eq (sq _).symm
            exact mul_le_mul (mul_le_mul_of_nonneg_right
              ((mul_le_mul (hF_bd idx₁ u w' t' u) (hF_bd idx₂ u w t u) (abs_nonneg _) hBF_nn).trans_eq (sq BF).symm)
              hp4) h64 (norm_nonneg _) (mul_nonneg (sq_nonneg BF) hp4)
          calc ‖∑ w, ∑ t, ∑ t', ∑ w', _‖ ≤
                ∑ w, ∑ t, ∑ t', ∑ w', BF ^ 2 * (p w * p t * p t' * p w') * ((K_nat + ε_6) + (K_nat + ε_4) ^ 2) :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun t' _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun w' _ => hpt w t t' w'))))
            _ = BF ^ 2 * ((K_nat + ε_6) + (K_nat + ε_4) ^ 2) := by
                have hrew : ∀ w t t' w' : Fin J₀ × Fin J,
                    BF ^ 2 * (p w * p t * p t' * p w') * ((K_nat + ε_6) + (K_nat + ε_4) ^ 2) =
                      (BF ^ 2 * ((K_nat + ε_6) + (K_nat + ε_4) ^ 2)) * (p w * (p t * (p t' * p w'))) :=
                  fun w t t' w' => by ring
                simp only [hrew, ← Finset.mul_sum, hp_sum, mul_one]
        have hb5 : ‖t5 u‖ ≤ BF ^ 2 * ε_3 ^ 2 := by
          dsimp only [t5]
          have hpt : ∀ w t t' : Fin J₀ × Fin J,
              ‖((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ t.2)
                    (newCellRep hl hJ t'.2) (newCellRep hl hJ u.2) *
                  fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) * (p w * p t * p t') : ℝ) : ℂ) *
                normCumulantArray J₀ m 3 ![u.1, w.1, t.1] * normCumulantArray J₀ m 3 ![t.1, u.1, t'.1]‖ ≤
                BF ^ 2 * (p w * p t * p t') * ε_3 ^ 2 := by
            intro w t t'
            have hp3 : 0 ≤ p w * p t * p t' := mul_nonneg (mul_nonneg (hp_nn w) (hp_nn t)) (hp_nn t')
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp3]
            have h1 := mul_le_mul (mul_le_mul_of_nonneg_right
              ((mul_le_mul (hF_bd idx₁ u t t' u) (hF_bd idx₂ u w t u) (abs_nonneg _) hBF_nn).trans_eq (sq BF).symm)
              hp3) (hk3_bd ![u.1, w.1, t.1]) (norm_nonneg _) (mul_nonneg (sq_nonneg BF) hp3)
            exact (mul_le_mul h1 (hk3_bd ![t.1, u.1, t'.1]) (norm_nonneg _) (by positivity)).trans_eq (by ring)
          calc ‖∑ w, ∑ t, ∑ t', _‖ ≤ ∑ w, ∑ t, ∑ t', BF ^ 2 * (p w * p t * p t') * ε_3 ^ 2 :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun t' _ => hpt w t t')))
            _ = BF ^ 2 * ε_3 ^ 2 := by
                have hrew : ∀ w t t' : Fin J₀ × Fin J,
                    BF ^ 2 * (p w * p t * p t') * ε_3 ^ 2 = (BF ^ 2 * ε_3 ^ 2) * (p w * (p t * p t')) :=
                  fun w t t' => by ring
                simp only [hrew, ← Finset.mul_sum, hp_sum, mul_one]
        have hb6 : ‖t6 u‖ ≤ BF ^ 2 * ε_3 ^ 2 := by
          dsimp only [t6]
          have hpt : ∀ w t w' : Fin J₀ × Fin J,
              ‖((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                    (newCellRep hl hJ w.2) (newCellRep hl hJ u.2) *
                  fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ u.2) * (p w * p t * p w') : ℝ) : ℂ) *
                normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, u.1]‖ ≤
                BF ^ 2 * (p w * p t * p w') * ε_3 ^ 2 := by
            intro w t w'
            have hp3 : 0 ≤ p w * p t * p w' := mul_nonneg (mul_nonneg (hp_nn w) (hp_nn t)) (hp_nn w')
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp3]
            have h1 := mul_le_mul (mul_le_mul_of_nonneg_right
              ((mul_le_mul (hF_bd idx₁ u w' w u) (hF_bd idx₂ u w t u) (abs_nonneg _) hBF_nn).trans_eq (sq BF).symm)
              hp3) (hk3_bd ![u.1, w.1, w'.1]) (norm_nonneg _) (mul_nonneg (sq_nonneg BF) hp3)
            exact (mul_le_mul h1 (hk3_bd ![w.1, t.1, u.1]) (norm_nonneg _) (by positivity)).trans_eq (by ring)
          calc ‖∑ w, ∑ t, ∑ w', _‖ ≤ ∑ w, ∑ t, ∑ w', BF ^ 2 * (p w * p t * p w') * ε_3 ^ 2 :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun w' _ => hpt w t w')))
            _ = BF ^ 2 * ε_3 ^ 2 := by
                have hrew : ∀ w t w' : Fin J₀ × Fin J,
                    BF ^ 2 * (p w * p t * p w') * ε_3 ^ 2 = (BF ^ 2 * ε_3 ^ 2) * (p w * (p t * p w')) :=
                  fun w t w' => by ring
                simp only [hrew, ← Finset.mul_sum, hp_sum, mul_one]
        have hsum6 : 1 + (K_nat + ε_4) + (K_nat + ε_4) + ((K_nat + ε_6) + (K_nat + ε_4) ^ 2) + ε_3 ^ 2 + ε_3 ^ 2 ≤
            10 * K_nat ^ 2 * S_ε := by linarith [hKS_1, hKS_S, hKS_K, hK4_le, hK4sq_le, hK6_le, hε3sq_le]
        have htot : ‖t1 u + t2 u + t3 u + t4 u + t5 u + t6 u‖ ≤ BF ^ 2 * (10 * K_nat ^ 2 * S_ε) := by
          have htri : ‖t1 u + t2 u + t3 u + t4 u + t5 u + t6 u‖ ≤
              ‖t1 u‖ + ‖t2 u‖ + ‖t3 u‖ + ‖t4 u‖ + ‖t5 u‖ + ‖t6 u‖ := by
            linarith [norm_add_le (t1 u + t2 u + t3 u + t4 u + t5 u) (t6 u),
              norm_add_le (t1 u + t2 u + t3 u + t4 u) (t5 u),
              norm_add_le (t1 u + t2 u + t3 u) (t4 u),
              norm_add_le (t1 u + t2 u) (t3 u),
              norm_add_le (t1 u) (t2 u)]
          have hmul6 : BF ^ 2 * (1 + (K_nat + ε_4) + (K_nat + ε_4) + ((K_nat + ε_6) + (K_nat + ε_4) ^ 2) + ε_3 ^ 2 + ε_3 ^ 2) ≤
              BF ^ 2 * (10 * K_nat ^ 2 * S_ε) := mul_le_mul_of_nonneg_left hsum6 (sq_nonneg BF)
          linarith [htri, hb1, hb2, hb3, hb4, hb5, hb6, hmul6]
        calc 16 * (p u * p u) * ‖t1 u + t2 u + t3 u + t4 u + t5 u + t6 u‖
            ≤ 16 * (p u * p u) * (BF ^ 2 * (10 * K_nat ^ 2 * S_ε)) :=
              mul_le_mul_of_nonneg_left htot (mul_nonneg (by norm_num) (mul_nonneg (hp_nn u) (hp_nn u)))
          _ = (p u * p u) * (16 * BF ^ 2 * (10 * K_nat ^ 2 * S_ε)) := by ring
      calc ∑ u, ‖16 * ((p u * p u : ℝ) : ℂ) * (t1 u + t2 u + t3 u + t4 u + t5 u + t6 u)‖
          ≤ ∑ u, (p u * p u) * (16 * BF ^ 2 * (10 * K_nat ^ 2 * S_ε)) := Finset.sum_le_sum fun u _ => hterm_u u
        _ = (∑ u, p u * p u) * (16 * BF ^ 2 * (10 * K_nat ^ 2 * S_ε)) := (Finset.sum_mul _ _ _).symm
        _ ≤ ((J : ℝ)⁻¹ + δ_PM) * (16 * BF ^ 2 * (10 * K_nat ^ 2 * S_ε)) :=
            mul_le_mul_of_nonneg_right hp2_sum (by positivity)
        _ = 16 * BF ^ 2 * (10 * K_nat ^ 2 * S_ε) * ((J : ℝ)⁻¹ + δ_PM) := by ring
    -- Piece (C): `‖sixTermMatAll p - sixTermMatAll wtPM‖ ≤ 16 * BF^2 * (60 * K_nat^2 * S_ε) * δ_PM`
    have hC_bd : ‖sixTermMatAll hl hJ p m idx₁ idx₂ - sixTermMatAll hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂‖ ≤
        16 * BF ^ 2 * (60 * K_nat ^ 2 * S_ε) * δ_PM := by
      let q := wtPM_pos hl hJ₀ hJ τ b
      have htel4 : (∑ u, ∑ v, ∑ w, ∑ t, |p u * p v * p w * p t - q u * q v * q w * q t|) ≤ 4 * δ_PM := by
        have h0 := sum_prod_sub_prod_abs_le p q hp_nn hwt_nn hp_sum.le hwt_sum 4
        let e : (Fin 4 → Fin J₀ × Fin J) ≃ ((Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J)) :=
          ⟨fun xs => (xs 0, xs 1, xs 2, xs 3), fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2],
           fun xs => by funext i; fin_cases i <;> rfl, fun ⟨a, b, c, d⟩ => rfl⟩
        rw [← Equiv.sum_comp e.symm] at h0
        have h4s : ∀ g : ((Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J)) → ℝ,
            (∑ x, g x) = ∑ u, ∑ v, ∑ w, ∑ t, g (u, v, w, t) := fun g => by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun _ _ => by
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
        rw [h4s] at h0
        refine (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ =>
          Finset.sum_congr rfl fun t _ => ?_).trans_le h0
        dsimp only [e]; rw [Fin.prod_univ_four, Fin.prod_univ_four]; rfl
      have htel5 : (∑ u, ∑ v, ∑ w, ∑ t, ∑ z, |p u * p v * p w * p t * p z - q u * q v * q w * q t * q z|) ≤ 5 * δ_PM := by
        have h0 := sum_prod_sub_prod_abs_le p q hp_nn hwt_nn hp_sum.le hwt_sum 5
        let e : (Fin 5 → Fin J₀ × Fin J) ≃
            ((Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J)) :=
          ⟨fun xs => (xs 0, xs 1, xs 2, xs 3, xs 4), fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2],
           fun xs => by funext i; fin_cases i <;> rfl, fun ⟨a, b, c, d, f⟩ => rfl⟩
        rw [← Equiv.sum_comp e.symm] at h0
        have h5s : ∀ g : ((Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J)) → ℝ,
            (∑ x, g x) = ∑ u, ∑ v, ∑ w, ∑ t, ∑ z, g (u, v, w, t, z) := fun g => by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun _ _ => by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun _ _ => by
              rw [Fintype.sum_prod_type]
              exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
        rw [h5s] at h0
        refine (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ =>
          Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun z _ => ?_).trans_le h0
        dsimp only [e]; rw [Fin.prod_univ_five, Fin.prod_univ_five]; rfl
      have htel6 : (∑ u, ∑ v, ∑ w, ∑ t, ∑ t', ∑ w',
            |p u * p v * p w * p t * p t' * p w' - q u * q v * q w * q t * q t' * q w'|) ≤ 6 * δ_PM := by
        have h0 := sum_prod_sub_prod_abs_le p q hp_nn hwt_nn hp_sum.le hwt_sum 6
        let e : (Fin 6 → Fin J₀ × Fin J) ≃
            ((Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) ×
             (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J)) :=
          ⟨fun xs => (xs 0, xs 1, xs 2, xs 3, xs 4, xs 5),
           fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2],
           fun xs => by funext i; fin_cases i <;> rfl, fun ⟨a, b, c, d, f, g⟩ => rfl⟩
        rw [← Equiv.sum_comp e.symm] at h0
        have h6s : ∀ g : ((Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) ×
            (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J)) → ℝ,
            (∑ x, g x) = ∑ u, ∑ v, ∑ w, ∑ t, ∑ t', ∑ w', g (u, v, w, t, t', w') := fun g => by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun _ _ => by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun _ _ => by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun _ _ => by
                rw [Fintype.sum_prod_type]
                exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
        rw [h6s] at h0
        refine (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ =>
          Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun w' _ => ?_).trans_le h0
        dsimp only [e]; rw [Fin.prod_univ_six, Fin.prod_univ_six]; rfl
      have hcI : ‖sixTermMatI hl hJ p idx₁ idx₂ - sixTermMatI hl hJ q idx₁ idx₂‖ ≤ 16 * BF ^ 2 * (4 * δ_PM) := by
        unfold sixTermMatI; rw [← mul_sub, norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num]
        simp_rw [← Finset.sum_sub_distrib]
        have hpt : ∀ u v w t : Fin J₀ × Fin J,
            ‖((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                  (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) *
                fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                  (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) * (p u * p v * p w * p t) : ℝ) : ℂ) -
              ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                  (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) *
                fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                  (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) * (q u * q v * q w * q t) : ℝ) : ℂ)‖ ≤
              BF ^ 2 * |p u * p v * p w * p t - q u * q v * q w * q t| := by
          intro u v w t
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul (hF_bd idx₁ u w t v) (hF_bd idx₂ u w t v) (abs_nonneg _) hBF_nn).trans_eq (sq BF).symm)
            (abs_nonneg _)
        have hsum_le : ‖∑ u, ∑ v, ∑ w, ∑ t, _‖ ≤
            ∑ u, ∑ v, ∑ w, ∑ t, BF ^ 2 * |p u * p v * p w * p t - q u * q v * q w * q t| :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => hpt u v w t))))
        refine (mul_le_mul_of_nonneg_left hsum_le (by norm_num)).trans ?_
        simp only [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htel4 (sq_nonneg BF)) (by norm_num)).trans_eq (by ring)
      have hcA2 : ‖sixTermMatA2 hl hJ p m idx₁ idx₂ - sixTermMatA2 hl hJ q m idx₁ idx₂‖ ≤
          16 * BF ^ 2 * (K_nat + ε_4) * (5 * δ_PM) := by
        unfold sixTermMatA2; rw [← mul_sub, norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num]
        simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
        have hpt : ∀ u v w t t' : Fin J₀ × Fin J,
            ‖(((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) *
                  fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) * (p u * p v * p w * p t * p t') : ℝ) : ℂ) -
                ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) *
                  fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) * (q u * q v * q w * q t * q t') : ℝ) : ℂ)) *
              normCumulantArray J₀ m 4 ![w.1, t.1, v.1, t'.1]‖ ≤
              BF ^ 2 * |p u * p v * p w * p t * p t' - q u * q v * q w * q t * q t'| * (K_nat + ε_4) := by
          intro u v w t t'
          rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_right
            ((mul_le_mul (hF_bd idx₁ u w t' v) (hF_bd idx₂ u w t v) (abs_nonneg _) hBF_nn).trans_eq (sq BF).symm)
            (abs_nonneg _)) (hk4_bd ![w.1, t.1, v.1, t'.1]) (norm_nonneg _) (by positivity)
        have hsum_le : ‖∑ u, ∑ v, ∑ w, ∑ t, ∑ t', _‖ ≤
            ∑ u, ∑ v, ∑ w, ∑ t, ∑ t',
              BF ^ 2 * |p u * p v * p w * p t * p t' - q u * q v * q w * q t * q t'| * (K_nat + ε_4) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun t' _ => hpt u v w t t')))))
        refine (mul_le_mul_of_nonneg_left hsum_le (by norm_num)).trans ?_
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htel5 (sq_nonneg BF))
          (by positivity)) (by norm_num)).trans_eq (by ring)
      have hcA1 : ‖sixTermMatA1 hl hJ p m idx₁ idx₂ - sixTermMatA1 hl hJ q m idx₁ idx₂‖ ≤
          16 * BF ^ 2 * (K_nat + ε_4) * (5 * δ_PM) := by
        unfold sixTermMatA1; rw [← mul_sub, norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num]
        simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
        have hpt : ∀ u v w t w' : Fin J₀ × Fin J,
            ‖(((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) *
                  fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) * (p u * p v * p w * p t * p w') : ℝ) : ℂ) -
                ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) *
                  fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) * (q u * q v * q w * q t * q w') : ℝ) : ℂ)) *
              normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1]‖ ≤
              BF ^ 2 * |p u * p v * p w * p t * p w' - q u * q v * q w * q t * q w'| * (K_nat + ε_4) := by
          intro u v w t w'
          rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_right
            ((mul_le_mul (hF_bd idx₁ u w' t v) (hF_bd idx₂ u w t v) (abs_nonneg _) hBF_nn).trans_eq (sq BF).symm)
            (abs_nonneg _)) (hk4_bd ![u.1, w.1, t.1, w'.1]) (norm_nonneg _) (by positivity)
        have hsum_le : ‖∑ u, ∑ v, ∑ w, ∑ t, ∑ w', _‖ ≤
            ∑ u, ∑ v, ∑ w, ∑ t, ∑ w',
              BF ^ 2 * |p u * p v * p w * p t * p w' - q u * q v * q w * q t * q w'| * (K_nat + ε_4) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun w' _ => hpt u v w t w')))))
        refine (mul_le_mul_of_nonneg_left hsum_le (by norm_num)).trans ?_
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htel5 (sq_nonneg BF))
          (by positivity)) (by norm_num)).trans_eq (by ring)
      have hcB : ‖sixTermMatB hl hJ p m idx₁ idx₂ - sixTermMatB hl hJ q m idx₁ idx₂‖ ≤
          16 * BF ^ 2 * ((K_nat + ε_6) + (K_nat + ε_4) ^ 2) * (6 * δ_PM) := by
        unfold sixTermMatB; rw [← mul_sub, norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num]
        simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
        have hpt : ∀ u v w t t' w' : Fin J₀ × Fin J,
            ‖(((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                    (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) *
                  fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) * (p u * p v * p w * p t * p t' * p w') : ℝ) : ℂ) -
                ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                    (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) *
                  fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) * (q u * q v * q w * q t * q t' * q w') : ℝ) : ℂ)) *
              (normCumulantArray J₀ m 6 ![u.1, w.1, t.1, v.1, t'.1, w'.1] -
                star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1]) *
                  normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1])‖ ≤
              BF ^ 2 * |p u * p v * p w * p t * p t' * p w' - q u * q v * q w * q t * q t' * q w'| *
                ((K_nat + ε_6) + (K_nat + ε_4) ^ 2) := by
          intro u v w t t' w'
          rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul]
          have h64 : ‖normCumulantArray J₀ m 6 ![u.1, w.1, t.1, v.1, t'.1, w'.1] -
              star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1]) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1]‖ ≤
              (K_nat + ε_6) + (K_nat + ε_4) ^ 2 := by
            refine (norm_sub_le _ _).trans (add_le_add (hk6_bd ![u.1, w.1, t.1, v.1, t'.1, w'.1]) ?_)
            rw [norm_mul, norm_star]
            exact (mul_le_mul (hk4_bd ![u.1, w'.1, t'.1, v.1]) (hk4_bd ![u.1, w.1, t.1, v.1])
              (norm_nonneg _) (by positivity)).trans_eq (sq _).symm
          exact mul_le_mul (mul_le_mul_of_nonneg_right
            ((mul_le_mul (hF_bd idx₁ u w' t' v) (hF_bd idx₂ u w t v) (abs_nonneg _) hBF_nn).trans_eq (sq BF).symm)
            (abs_nonneg _)) h64 (norm_nonneg _) (by positivity)
        have hsum_le : ‖∑ u, ∑ v, ∑ w, ∑ t, ∑ t', ∑ w', _‖ ≤
            ∑ u, ∑ v, ∑ w, ∑ t, ∑ t', ∑ w',
              BF ^ 2 * |p u * p v * p w * p t * p t' * p w' - q u * q v * q w * q t * q t' * q w'| *
                ((K_nat + ε_6) + (K_nat + ε_4) ^ 2) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun t' _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun w' _ => hpt u v w t t' w'))))))
        refine (mul_le_mul_of_nonneg_left hsum_le (by norm_num)).trans ?_
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htel6 (sq_nonneg BF))
          (by positivity)) (by norm_num)).trans_eq (by ring)
      have hcOddA : ‖sixTermMatOddA hl hJ p m idx₁ idx₂ - sixTermMatOddA hl hJ q m idx₁ idx₂‖ ≤
          16 * BF ^ 2 * ε_3 ^ 2 * (5 * δ_PM) := by
        unfold sixTermMatOddA; rw [← mul_sub, norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num]
        simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
        have hpt : ∀ u v w t t' : Fin J₀ × Fin J,
            ‖(((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ t.2)
                    (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) *
                  fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) * (p u * p v * p w * p t * p t') : ℝ) : ℂ) -
                ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ t.2)
                    (newCellRep hl hJ t'.2) (newCellRep hl hJ v.2) *
                  fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) * (q u * q v * q w * q t * q t') : ℝ) : ℂ)) *
              normCumulantArray J₀ m 3 ![u.1, w.1, t.1] * normCumulantArray J₀ m 3 ![t.1, v.1, t'.1]‖ ≤
              BF ^ 2 * |p u * p v * p w * p t * p t' - q u * q v * q w * q t * q t'| * ε_3 ^ 2 := by
          intro u v w t t'
          rw [norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul]
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_right
            ((mul_le_mul (hF_bd idx₁ u t t' v) (hF_bd idx₂ u w t v) (abs_nonneg _) hBF_nn).trans_eq (sq BF).symm)
            (abs_nonneg (p u * p v * p w * p t * p t' - q u * q v * q w * q t * q t')))
            (hk3_bd ![u.1, w.1, t.1]) (norm_nonneg _) (by positivity)
          exact (mul_le_mul h1 (hk3_bd ![t.1, v.1, t'.1]) (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have hsum_le : ‖∑ u, ∑ v, ∑ w, ∑ t, ∑ t', _‖ ≤
            ∑ u, ∑ v, ∑ w, ∑ t, ∑ t',
              BF ^ 2 * |p u * p v * p w * p t * p t' - q u * q v * q w * q t * q t'| * ε_3 ^ 2 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun t' _ => hpt u v w t t')))))
        refine (mul_le_mul_of_nonneg_left hsum_le (by norm_num)).trans ?_
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htel5 (sq_nonneg BF))
          (sq_nonneg _)) (by norm_num)).trans_eq (by ring)
      have hcOddB : ‖sixTermMatOddB hl hJ p m idx₁ idx₂ - sixTermMatOddB hl hJ q m idx₁ idx₂‖ ≤
          16 * BF ^ 2 * ε_3 ^ 2 * (5 * δ_PM) := by
        unfold sixTermMatOddB; rw [← mul_sub, norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num]
        simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
        have hpt : ∀ u v w t w' : Fin J₀ × Fin J,
            ‖(((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                    (newCellRep hl hJ w.2) (newCellRep hl hJ v.2) *
                  fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) * (p u * p v * p w * p t * p w') : ℝ) : ℂ) -
                ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ u.2) (newCellRep hl hJ w'.2)
                    (newCellRep hl hJ w.2) (newCellRep hl hJ v.2) *
                  fullDressedBasis4 lam idx₂.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
                    (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) * (q u * q v * q w * q t * q w') : ℝ) : ℂ)) *
              normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, v.1]‖ ≤
              BF ^ 2 * |p u * p v * p w * p t * p w' - q u * q v * q w * q t * q w'| * ε_3 ^ 2 := by
          intro u v w t w'
          rw [norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul]
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_right
            ((mul_le_mul (hF_bd idx₁ u w' w v) (hF_bd idx₂ u w t v) (abs_nonneg _) hBF_nn).trans_eq (sq BF).symm)
            (abs_nonneg (p u * p v * p w * p t * p w' - q u * q v * q w * q t * q w')))
            (hk3_bd ![u.1, w.1, w'.1]) (norm_nonneg _) (by positivity)
          exact (mul_le_mul h1 (hk3_bd ![w.1, t.1, v.1]) (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have hsum_le : ‖∑ u, ∑ v, ∑ w, ∑ t, ∑ w', _‖ ≤
            ∑ u, ∑ v, ∑ w, ∑ t, ∑ w',
              BF ^ 2 * |p u * p v * p w * p t * p w' - q u * q v * q w * q t * q w'| * ε_3 ^ 2 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun w' _ => hpt u v w t w')))))
        refine (mul_le_mul_of_nonneg_left hsum_le (by norm_num)).trans ?_
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htel5 (sq_nonneg BF))
          (sq_nonneg _)) (by norm_num)).trans_eq (by ring)
      unfold sixTermMatAll
      have hrearr : ∀ a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ : ℂ,
          (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) - (b₁ + b₂ + b₃ + b₄ + b₅ + b₆) =
          (a₁ - b₁) + (a₂ - b₂) + (a₃ - b₃) + (a₄ - b₄) + (a₅ - b₅) + (a₆ - b₆) := fun _ _ _ _ _ _ _ _ _ _ _ _ => by ring
      rw [hrearr]
      have htri6 : ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ℂ,
          ‖x₁ + x₂ + x₃ + x₄ + x₅ + x₆‖ ≤ ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖ + ‖x₆‖ := fun x₁ x₂ x₃ x₄ x₅ x₆ => by
        linarith [norm_add_le (x₁ + x₂ + x₃ + x₄ + x₅) x₆, norm_add_le (x₁ + x₂ + x₃ + x₄) x₅,
          norm_add_le (x₁ + x₂ + x₃) x₄, norm_add_le (x₁ + x₂) x₃, norm_add_le x₁ x₂]
      refine (htri6 _ _ _ _ _ _).trans ?_
      have hcoef : 4 + 5 * (K_nat + ε_4) + 5 * (K_nat + ε_4) + 6 * ((K_nat + ε_6) + (K_nat + ε_4) ^ 2) +
          5 * ε_3 ^ 2 + 5 * ε_3 ^ 2 ≤ 60 * K_nat ^ 2 * S_ε := by
        linarith [hKS_1, hKS_S, hKS_K, hK4_le, hK4sq_le, hK6_le, hε3sq_le]
      have hsum : 16 * BF ^ 2 * (4 * δ_PM) + 16 * BF ^ 2 * (K_nat + ε_4) * (5 * δ_PM) +
          16 * BF ^ 2 * (K_nat + ε_4) * (5 * δ_PM) +
          16 * BF ^ 2 * ((K_nat + ε_6) + (K_nat + ε_4) ^ 2) * (6 * δ_PM) +
          16 * BF ^ 2 * ε_3 ^ 2 * (5 * δ_PM) + 16 * BF ^ 2 * ε_3 ^ 2 * (5 * δ_PM) =
          16 * BF ^ 2 * (4 + 5 * (K_nat + ε_4) + 5 * (K_nat + ε_4) + 6 * ((K_nat + ε_6) + (K_nat + ε_4) ^ 2) +
            5 * ε_3 ^ 2 + 5 * ε_3 ^ 2) * δ_PM := by ring
      have hbd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef (by positivity : 0 ≤ 16 * BF ^ 2)) hδ_nn
      linarith [hcI, hcA2, hcA1, hcB, hcOddA, hcOddB, hsum, hbd]
    -- Combine Pieces (A) + (B) + (C):
    have hBFsq : BF ^ 2 = M_F ^ 2 * ((h : ℝ) + 1) ^ 8 := by dsimp only [BF]; ring
    have hKpow : 200 * K_nat ^ 2 ≤ 10000 * K_nat ^ 6 + 100 := by
      have h2 : K_nat ^ 2 ≤ K_nat ^ 6 := pow_le_pow_right₀ hKnat_ge1 (by omega)
      linarith [h2, sq_nonneg K_nat]
    have hA_coeff : 95 + 18 * (K_nat + ε_4) ≤ 200 * K_nat ^ 2 * S_ε := by
      linarith [hKS_1, hKS_K, hK4_le]
    have htot1 : ‖(M_full idx₁ idx₂ - M_flat idx₁ idx₂) - M_diag idx₁ idx₂ +
        (sixTermMatAll hl hJ p m idx₁ idx₂ - sixTermMatAll hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂)‖ ≤
        16 * BF ^ 2 * (200 * K_nat ^ 2 * S_ε) * (δ_PM + e2 + (J : ℝ)⁻¹) := by
      have h1 := norm_add_le ((M_full idx₁ idx₂ - M_flat idx₁ idx₂) - M_diag idx₁ idx₂)
        (sixTermMatAll hl hJ p m idx₁ idx₂ - sixTermMatAll hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂)
      have h2 := norm_sub_le (M_full idx₁ idx₂ - M_flat idx₁ idx₂) (M_diag idx₁ idx₂)
      have hA' : 16 * BF ^ 2 * (95 + 18 * (K_nat + ε_4)) * e2 ≤ 16 * BF ^ 2 * (200 * K_nat ^ 2 * S_ε) * e2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_coeff (by positivity)) he2_nn
      have hJinv : (0 : ℝ) ≤ (J : ℝ)⁻¹ := by positivity
      have hB' : 16 * BF ^ 2 * (10 * K_nat ^ 2 * S_ε) * ((J : ℝ)⁻¹ + δ_PM) +
          16 * BF ^ 2 * (60 * K_nat ^ 2 * S_ε) * δ_PM ≤
          16 * BF ^ 2 * (200 * K_nat ^ 2 * S_ε) * (δ_PM + (J : ℝ)⁻¹) := by
        have hpos : 0 ≤ 16 * BF ^ 2 * (K_nat ^ 2 * S_ε) := by positivity
        have hsub : 16 * BF ^ 2 * (200 * K_nat ^ 2 * S_ε) * (δ_PM + (J : ℝ)⁻¹) -
            (16 * BF ^ 2 * (10 * K_nat ^ 2 * S_ε) * ((J : ℝ)⁻¹ + δ_PM) +
              16 * BF ^ 2 * (60 * K_nat ^ 2 * S_ε) * δ_PM) =
            (16 * BF ^ 2 * (K_nat ^ 2 * S_ε)) * (130 * δ_PM + 190 * (J : ℝ)⁻¹) := by ring
        have hnn : 0 ≤ (16 * BF ^ 2 * (K_nat ^ 2 * S_ε)) * (130 * δ_PM + 190 * (J : ℝ)⁻¹) := by positivity
        linarith
      linarith [h1, h2, hA_bd, hA', hB_diag, hC_bd, hB']
    refine htot1.trans ?_
    rw [hBFsq]
    have hCge : 16 * M_F ^ 2 * (200 * K_nat ^ 2) ≤ C_fast := by
      dsimp only [C_fast]
      exact (mul_le_mul_of_nonneg_left hKpow (by positivity)).trans (le_add_of_nonneg_right zero_le_one)
    have hmul : 16 * (M_F ^ 2 * ((h : ℝ) + 1) ^ 8) * (200 * K_nat ^ 2 * S_ε) * (δ_PM + e2 + (J : ℝ)⁻¹) =
        (16 * M_F ^ 2 * (200 * K_nat ^ 2)) * (((h : ℝ) + 1) ^ 8 * S_ε * (δ_PM + e2 + (J : ℝ)⁻¹)) := by ring
    rw [hmul]
    have hnn : 0 ≤ ((h : ℝ) + 1) ^ 8 * S_ε * (δ_PM + e2 + (J : ℝ)⁻¹) := by positivity
    exact (mul_le_mul_of_nonneg_right hCge hnn).trans_eq (by ring)
  refine (op_hsNorm_le_of_entry_bound s h M_err (by positivity) hB_entry ξ).trans_eq ?_
  rw [show 4 * s + 16 = 8 + (4 * s + 8) by omega, pow_add]; ring

end EFastReduction

/-! ### Section 3: Native Four-Term Matrices, `I`, Universal 5-Variable Schur Bound, and `OddA` / `OddB` -/

section SixTermsIOddAndFiveVar

/-- Exact `I`-term matrix of `rawTMat hl h θ` (independent of `θ`). -/
def nativeMatI {lam : ℝ} (hl : 0 < lam) (h : ℕ) (m n : HeadIdx4 h) : ℝ :=
  let μ : Measure ℝ := qLaw hl
  16 * ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃,
    fullDressedBasis4 lam m.val x₀ x₁ x₂ x₃ * fullDressedBasis4 lam n.val x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ ∂μ

/-- Exact `A₁`-term matrix of `rawTMat hl h θ`. -/
def nativeMatA1 {lam : ℝ} (hl : 0 < lam) (h : ℕ) (θ : ℝ) (m n : HeadIdx4 h) : ℝ :=
  let μ : Measure ℝ := qLaw hl
  16 * ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁,
    fullDressedBasis4 lam m.val x₀ x₁ x₂ x₃ * fullDressedBasis4 lam n.val x₀ y₁ x₂ x₃ *
      nativeK4Theta hl θ ![x₀, x₁, x₂, y₁] ∂μ ∂μ ∂μ ∂μ ∂μ

/-- Exact `A₂`-term matrix of `rawTMat hl h θ`. -/
def nativeMatA2 {lam : ℝ} (hl : 0 < lam) (h : ℕ) (θ : ℝ) (m n : HeadIdx4 h) : ℝ :=
  let μ : Measure ℝ := qLaw hl
  16 * ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₂,
    fullDressedBasis4 lam m.val x₀ x₁ x₂ x₃ * fullDressedBasis4 lam n.val x₀ x₁ y₂ x₃ *
      nativeK4Theta hl θ ![x₁, x₂, x₃, y₂] ∂μ ∂μ ∂μ ∂μ ∂μ

/-- Exact `B`-term matrix of `rawTMat hl h θ`. -/
def nativeMatB {lam : ℝ} (hl : 0 < lam) (h : ℕ) (θ : ℝ) (m n : HeadIdx4 h) : ℝ :=
  let μ : Measure ℝ := qLaw hl
  16 * ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁, ∫ y₂,
    fullDressedBasis4 lam m.val x₀ x₁ x₂ x₃ * fullDressedBasis4 lam n.val x₀ y₁ y₂ x₃ *
      nativeOmegaTheta hl θ ![x₀, x₁, x₂, x₃, y₁, y₂] ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ

theorem rawTMat_eq_sum_four {lam : ℝ} (hl : 0 < lam) (h : ℕ) (θ : ℝ) (m n : HeadIdx4 h) :
    rawTMat hl h θ m n =
      nativeMatI hl h m n + nativeMatA1 hl h θ m n + nativeMatA2 hl h θ m n + nativeMatB hl h θ m n := by
  unfold rawTMat nativeFourTermForm nativeMatI nativeMatA1 nativeMatA2 nativeMatB
  ring

/-- Helper: uniform head-independent `H^s → H^s` operator bound on `nativeMatI`. -/
theorem nativeMatI_hs_op_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_I_nat : ℝ, 0 < C_I_nat ∧ ∀ (h : ℕ) (ξ : HeadIdx4 h → ℂ),
      hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (nativeMatI hl h m n : ℂ) * ξ n) ≤
        C_I_nat * hsNorm s ξ := by
  let R₁ := (1 + chebR lam) / 2
  have hR₁ : 1 < R₁ := by dsimp only [R₁]; linarith [chebR_gt_one hl]
  have hRlt : R₁ < chebR lam := by dsimp only [R₁]; linarith [chebR_gt_one hl]
  have hR₁0 : 0 < R₁ := lt_trans zero_lt_one hR₁
  have hr0 : 0 ≤ R₁⁻¹ := inv_nonneg.mpr hR₁0.le
  have hr1 : R₁⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR₁
  let cG4 := (nativeG4_chebRep hl).weakenRadius hR₁0.le hRlt.le
  have hG4_nn : 0 ≤ cG4.norm := cG4.norm_nonneg hR₁0.le
  let M_I : ℝ := 16 * (cG4.norm * cG4.norm)
  have hMI_nn : 0 ≤ M_I := by dsimp only [M_I]; positivity
  let S_d : ℝ := (2 * ∑' d : ℕ, ((d : ℝ) + 1) ^ (4 * s) * R₁⁻¹ ^ d) ^ 4
  have hSd_nn : 0 ≤ S_d := by dsimp only [S_d]; positivity
  let C_I_nat : ℝ := M_I * S_d + 1
  refine ⟨C_I_nat, by dsimp only [C_I_nat]; positivity, fun h ξ => ?_⟩
  have hdecay : ∀ m n : HeadIdx4 h, |nativeMatI hl h m n| ≤ M_I * R₁⁻¹ ^ (l1Dist4 m.val n.val) := fun m n => by
    let cI := cG4.mul hl hR₁.le cG4
    have hnormI : cI.norm ≤ cG4.norm * cG4.norm := cG4.mul_norm_le hl hR₁.le cG4
    have hc4 : ContinuousOn (fun xs : Fin 4 → ℝ =>
        fullDressedBasis4 lam m.val (xs 0) (xs 1) (xs 2) (xs 3) *
        fullDressedBasis4 lam n.val (xs 0) (xs 1) (xs 2) (xs 3))
        (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
      (fullDressedBasis4_continuousOn hl m.val).mul (fullDressedBasis4_continuousOn hl n.val)
    have hI : |∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃,
        fullDressedBasis4 lam m.val x₀ x₁ x₂ x₃ * fullDressedBasis4 lam n.val x₀ x₁ x₂ x₃
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)| ≤
        (cG4.norm * cG4.norm) * R₁⁻¹ ^ l1Dist4 m.val n.val := by
      rw [← pi_integral_fin4_curried hl (f := fun a b c d =>
        fullDressedBasis4 lam m.val a b c d * fullDressedBasis4 lam n.val a b c d) hc4]
      have heq : (fun xs : Fin 4 → ℝ =>
          fullDressedBasis4 lam m.val (xs 0) (xs 1) (xs 2) (xs 3) *
          fullDressedBasis4 lam n.val (xs 0) (xs 1) (xs 2) (xs 3)) =
          fun xs =>
            ((nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
              nativeGKernel lam (xs 2) (xs 3) * nativeGKernel lam (xs 3) (xs 0)) *
             (nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
              nativeGKernel lam (xs 2) (xs 3) * nativeGKernel lam (xs 3) (xs 0))) *
            (∏ i : Fin 4, orthoQHermite lam (m.val i) (xs i) * orthoQHermite lam (n.val i) (xs i)) := by
        funext xs; dsimp only [fullDressedBasis4, orthoBasis4]
        rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]; ring
      rw [heq]
      exact (cI.orthoQHermite_pair_inner_le hl hR₁.le m.val n.val).trans
        (mul_le_mul_of_nonneg_right hnormI (pow_nonneg hr0 _))
    unfold nativeMatI; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    exact (mul_le_mul_of_nonneg_left hI (by norm_num)).trans_eq (by dsimp only [M_I]; ring)
  let K : HeadIdx4 h → HeadIdx4 h → ℝ := fun m n =>
    (stdWeight s m.val / stdWeight s n.val) * nativeMatI hl h m n
  let w : HeadIdx4 h → ℂ := fun m => (stdWeight s m.val : ℂ) * ξ m
  have hK_bd : ∀ m n : HeadIdx4 h,
      |K m n| ≤ M_I * ((1 + (l1Dist4 m.val n.val : ℝ)) ^ (4 * s) * R₁⁻¹ ^ (l1Dist4 m.val n.val)) := fun m n => by
    dsimp only [K]; rw [abs_mul, abs_of_pos (div_pos (stdWeight_pos s m.val) (stdWeight_pos s n.val))]
    have hst : stdWeight s m.val / stdWeight s n.val ≤ (1 + (l1Dist4 m.val n.val : ℝ)) ^ (4 * s) :=
      stdWeight_ratio_le s m.val n.val
    exact (mul_le_mul hst (hdecay m n) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hrow : ∀ m : HeadIdx4 h, ∑ n : HeadIdx4 h, |K m n| ≤ C_I_nat := fun m => by
    calc ∑ n : HeadIdx4 h, |K m n|
        ≤ M_I * ∑ n : HeadIdx4 h, (1 + (l1Dist4 m.val n.val : ℝ)) ^ (4 * s) * R₁⁻¹ ^ (l1Dist4 m.val n.val) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n _ => hK_bd m n
      _ ≤ M_I * S_d := mul_le_mul_of_nonneg_left (sum_l1Dist4_poly_geom_le (4 * s) hr0 hr1 h m) hMI_nn
      _ ≤ C_I_nat := by dsimp only [C_I_nat]; linarith
  have hcol : ∀ n : HeadIdx4 h, ∑ m : HeadIdx4 h, |K m n| ≤ C_I_nat := fun n => by
    calc ∑ m : HeadIdx4 h, |K m n|
        ≤ M_I * ∑ m : HeadIdx4 h, (1 + (l1Dist4 n.val m.val : ℝ)) ^ (4 * s) * R₁⁻¹ ^ (l1Dist4 n.val m.val) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m _ => by rw [l1Dist4_comm n.val m.val]; exact hK_bd m n
      _ ≤ M_I * S_d := mul_le_mul_of_nonneg_left (sum_l1Dist4_poly_geom_le (4 * s) hr0 hr1 h n) hMI_nn
      _ ≤ C_I_nat := by dsimp only [C_I_nat]; linarith
  have hnorm_eq : hsNormSq s (fun m => ∑ n : HeadIdx4 h, (nativeMatI hl h m n : ℂ) * ξ n) =
      l2NormSq4 (fun m => ∑ n : HeadIdx4 h, (K m n : ℂ) * w n) := by
    unfold hsNormSq l2NormSq4; refine Finset.sum_congr rfl fun m _ => ?_
    have hvec : (stdWeight s m.val : ℂ) * (∑ n : HeadIdx4 h, (nativeMatI hl h m n : ℂ) * ξ n) =
        ∑ n : HeadIdx4 h, (K m n : ℂ) * w n := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [K, w]
      have hwn : (stdWeight s n.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (stdWeight_pos s n.val).ne'
      push_cast; field_simp [hwn]
    dsimp only
    rw [← hvec, norm_mul, Complex.norm_real, Real.norm_of_nonneg (stdWeight_pos s m.val).le, mul_pow]
  have hw_eq : l2NormSq4 w = hsNormSq s ξ := by
    unfold l2NormSq4 hsNormSq; refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (stdWeight_pos s m.val).le, mul_pow]
  have hschur := schur_test_l2 K (by dsimp only [C_I_nat]; positivity) hrow hcol w
  rw [← hnorm_eq, hw_eq] at hschur
  calc hsNorm s _ ≤ Real.sqrt (C_I_nat ^ 2 * hsNormSq s ξ) := Real.sqrt_le_sqrt hschur
    _ = C_I_nat * hsNorm s ξ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by dsimp only [C_I_nat]; positivity)]; rfl

/-- Helper: 4D fine-cell midpoint quadrature error for `L`-Lipschitz continuous functions on `[-a, a]^4`. -/
private theorem quad4_midpoint_sub_integral_le {lam : ℝ} (hl : 0 < lam) {J : ℕ} (hJ : 0 < J)
    (f : ℝ → ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hcont : ContinuousOn (fun xs : Fin 4 → ℝ => f (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hlip : ∀ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℝ,
      x₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      x₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      x₃ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      y₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      y₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      y₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      y₃ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      |f x₀ x₁ x₂ x₃ - f y₀ y₁ y₂ y₃| ≤ L * (|x₀ - y₀| + |x₁ - y₁| + |x₂ - y₂| + |x₃ - y₃|)) :
    |(J : ℝ)⁻¹ ^ 4 * (∑ a₀ : Fin J, ∑ a₁ : Fin J, ∑ a₂ : Fin J, ∑ a₃ : Fin J,
        f (newCellRep hl hJ a₀) (newCellRep hl hJ a₁) (newCellRep hl hJ a₂) (newCellRep hl hJ a₃)) -
      (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, f x₀ x₁ x₂ x₃ ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ))| ≤
      4 * L * coarseMeshDiam hl hJ := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : NoAtoms μ := qLaw_noAtoms hl
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  have hpart : ∀ g : ℝ → ℝ, ContinuousOn g I →
      (∑ a : Fin J, ∫ x in coarseCellSet hl hJ a, g x ∂μ) = ∫ x, g x ∂μ := fun g hg => by
    have hdisj : (↑(Finset.univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint (coarseCellSet hl hJ) :=
      fun a _ b _ hne => coarseCellSet_disjoint hl hJ hne
    have hbiU : (∫ x in (⋃ a ∈ (Finset.univ : Finset (Fin J)), coarseCellSet hl hJ a), g x ∂μ) =
        ∑ a ∈ (Finset.univ : Finset (Fin J)), ∫ x in coarseCellSet hl hJ a, g x ∂μ :=
      MeasureTheory.integral_biUnion_finset Finset.univ
        (fun _ _ => measurableSet_Ioc) hdisj
        (fun a _ => (hg.integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ a))
    rw [← hbiU]
    have hunion : (⋃ a ∈ (Finset.univ : Finset (Fin J)), coarseCellSet hl hJ a) =
        Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam) := by
      ext y; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨(coarseEndpoint_mem hl hJ a.val a.isLt.le).1.trans_lt ha.1,
               ha.2.trans (coarseEndpoint_mem hl hJ (a.val + 1) a.isLt).2⟩
      · intro hy; exact exists_mem_coarseCellSet_of_mem_Ioc hl hJ hy
    rw [hunion]
    exact MeasureTheory.setIntegral_eq_integral_of_ae_compl_eq_zero
      ((qLaw_ae_mem_Ioc hl).mono fun y hy hnot => (hnot hy).elim)
  have hcell_vol : ∀ a : Fin J, (∫ _x in coarseCellSet hl hJ a, (1 : ℝ) ∂μ) = (J : ℝ)⁻¹ := fun a => by
    have h1 : (∫ _x in coarseCellSet hl hJ a, (1 : ℝ) ∂μ) = ∫ x, coarseCellInd hl hJ a x ∂μ := by
      unfold coarseCellInd coarseCellSet; rw [MeasureTheory.integral_indicator measurableSet_Ioc]
    rw [h1]; exact integral_coarseCellInd hl hJ a
  have hcell_dist : ∀ (a : Fin J) {y : ℝ}, y ∈ coarseCellSet hl hJ a →
      |newCellRep hl hJ a - y| ≤ coarseMeshDiam hl hJ := fun a {y} hy => by
    have hle : coarseEndpoint hl hJ a.val a.isLt.le ≤ coarseEndpoint hl hJ (a.val + 1) a.isLt :=
      (coarseEndpoint_strictMono hl hJ a.isLt.le a.isLt (Nat.lt_succ_self _)).le
    have hrep : coarseEndpoint hl hJ a.val a.isLt.le ≤ newCellRep hl hJ a ∧
        newCellRep hl hJ a ≤ coarseEndpoint hl hJ (a.val + 1) a.isLt := by
      unfold newCellRep; constructor <;> linarith
    have hw : coarseEndpoint hl hJ (a.val + 1) a.isLt - coarseEndpoint hl hJ a.val a.isLt.le ≤
        coarseMeshDiam hl hJ := by
      rw [← width_eq_coarseEndpoint_sub hl hJ a]; exact width_le_coarseMeshDiam hl hJ a
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  have hm_cell : ∀ a : Fin J, MeasurableSet (coarseCellSet hl hJ a) := fun _ => measurableSet_Ioc
  have hset_cont : ∀ {α : Type} [TopologicalSpace α] [FirstCountableTopology α] {K : Set α} (hK : IsCompact K)
      (a : Fin J) {g : α × ℝ → ℝ}, ContinuousOn g (K ×ˢ I) →
      ContinuousOn (fun x => ∫ y in coarseCellSet hl hJ a, g (x, y) ∂μ) K := by
    intro α _ _ K hK a g hg
    obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hg
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
    · intro x hx
      exact ((hg.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hx, hy⟩).integrableOn_compact isCompact_Icc).mono_set
        (coarseCellSet_subset_Icc hl hJ a) |>.aestronglyMeasurable
    · intro x hx
      filter_upwards [ae_restrict_mem (hm_cell a)] with y hy
      exact hC (x, y) ⟨hx, coarseCellSet_subset_Icc hl hJ a hy⟩
    · filter_upwards [ae_restrict_mem (hm_cell a)] with y hy
      exact hg.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx =>
        ⟨hx, coarseCellSet_subset_Icc hl hJ a hy⟩
  -- Continuity of iterated partial integrals of `f`:
  have hc3 : ∀ x₀ ∈ I, ∀ x₁ ∈ I, ∀ x₂ ∈ I, ContinuousOn (fun x₃ => f x₀ x₁ x₂ x₃) I := fun x₀ h0 x₁ h1 x₂ h2 =>
    hcont.comp (continuous_pi (f := fun x₃ : ℝ => ![x₀, x₁, x₂, x₃]) fun i => by
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
      · exact continuous_id).continuousOn
      fun x₃ h3 i _ => by fin_cases i; exact h0; exact h1; exact h2; exact h3
  have hc23 : ∀ x₀ ∈ I, ∀ x₁ ∈ I, ContinuousOn (fun p : ℝ × ℝ => f x₀ x₁ p.1 p.2) (I ×ˢ I) := fun x₀ h0 x₁ h1 =>
    hcont.comp (continuous_pi (f := fun p : ℝ × ℝ => ![x₀, x₁, p.1, p.2]) fun i => by
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · exact continuous_fst
      · exact continuous_snd).continuousOn
      fun p hp i _ => by fin_cases i; exact h0; exact h1; exact hp.1; exact hp.2
  have hc2 : ∀ x₀ ∈ I, ∀ x₁ ∈ I, ContinuousOn (fun x₂ => ∫ x₃, f x₀ x₁ x₂ x₃ ∂μ) I := fun x₀ h0 x₁ h1 =>
    qLaw_integral_continuousOn hl isCompact_Icc (hc23 x₀ h0 x₁ h1)
  have hc123 : ∀ x₀ ∈ I, ContinuousOn (fun p : (ℝ × ℝ) × ℝ => f x₀ p.1.1 p.1.2 p.2) ((I ×ˢ I) ×ˢ I) := fun x₀ h0 =>
    hcont.comp (continuous_pi (f := fun p : (ℝ × ℝ) × ℝ => ![x₀, p.1.1, p.1.2, p.2]) fun i => by
      fin_cases i
      · exact continuous_const
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd).continuousOn
      fun p hp i _ => by fin_cases i; exact h0; exact hp.1.1; exact hp.1.2; exact hp.2
  have hc12 : ∀ x₀ ∈ I, ContinuousOn (fun p : ℝ × ℝ => ∫ x₃, f x₀ p.1 p.2 x₃ ∂μ) (I ×ˢ I) := fun x₀ h0 =>
    qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) (hc123 x₀ h0)
  have hc1 : ∀ x₀ ∈ I, ContinuousOn (fun x₁ => ∫ x₂, ∫ x₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ) I := fun x₀ h0 =>
    qLaw_integral_continuousOn hl isCompact_Icc (hc12 x₀ h0)
  have hc0123 : ContinuousOn (fun p : ((ℝ × ℝ) × ℝ) × ℝ => f p.1.1.1 p.1.1.2 p.1.2 p.2) (((I ×ˢ I) ×ˢ I) ×ˢ I) :=
    hcont.comp (continuous_pi (f := fun p : ((ℝ × ℝ) × ℝ) × ℝ => ![p.1.1.1, p.1.1.2, p.1.2, p.2]) fun i => by
      fin_cases i
      · exact continuous_fst.comp (continuous_fst.comp continuous_fst)
      · exact continuous_snd.comp (continuous_fst.comp continuous_fst)
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd).continuousOn
      fun p hp i _ => by fin_cases i; exact hp.1.1.1; exact hp.1.1.2; exact hp.1.2; exact hp.2
  have hc012 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => ∫ x₃, f p.1.1 p.1.2 p.2 x₃ ∂μ) ((I ×ˢ I) ×ˢ I) :=
    qLaw_integral_continuousOn hl ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc) hc0123
  have hc01 : ContinuousOn (fun p : ℝ × ℝ => ∫ x₂, ∫ x₃, f p.1 p.2 x₂ x₃ ∂μ ∂μ) (I ×ˢ I) :=
    qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) hc012
  have hc0 : ContinuousOn (fun x₀ => ∫ x₁, ∫ x₂, ∫ x₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ) I :=
    qLaw_integral_continuousOn hl isCompact_Icc hc01
  -- Rewrite the 4-fold integral as the sum over `(a₀, a₁, a₂, a₃)` of cell integrals:
  have hsplit_int : (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ ∂μ) =
      ∑ a₀ : Fin J, ∑ a₁ : Fin J, ∑ a₂ : Fin J, ∑ a₃ : Fin J,
        ∫ x₀ in coarseCellSet hl hJ a₀, ∫ x₁ in coarseCellSet hl hJ a₁,
          ∫ x₂ in coarseCellSet hl hJ a₂, ∫ x₃ in coarseCellSet hl hJ a₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ ∂μ := by
    rw [← hpart _ hc0]
    refine Finset.sum_congr rfl fun a₀ _ => ?_
    have h1 : ∀ x₀ ∈ coarseCellSet hl hJ a₀, (∫ x₁, ∫ x₂, ∫ x₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ) =
        ∑ a₁ : Fin J, ∫ x₁ in coarseCellSet hl hJ a₁, ∫ x₂, ∫ x₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ :=
      fun x₀ hx₀ => (hpart _ (hc1 x₀ (coarseCellSet_subset_Icc hl hJ a₀ hx₀))).symm
    rw [setIntegral_congr_fun (hm_cell a₀) h1, MeasureTheory.integral_finset_sum]
    · refine Finset.sum_congr rfl fun a₁ _ => ?_
      have h2 : ∀ x₀ ∈ coarseCellSet hl hJ a₀,
          (∫ x₁ in coarseCellSet hl hJ a₁, ∫ x₂, ∫ x₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ) =
          ∑ a₂ : Fin J, ∫ x₁ in coarseCellSet hl hJ a₁, ∫ x₂ in coarseCellSet hl hJ a₂,
            ∫ x₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ := fun x₀ hx₀ => by
        have h2' : ∀ x₁ ∈ coarseCellSet hl hJ a₁, (∫ x₂, ∫ x₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ) =
            ∑ a₂ : Fin J, ∫ x₂ in coarseCellSet hl hJ a₂, ∫ x₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ :=
          fun x₁ hx₁ => (hpart _ (hc2 x₀ (coarseCellSet_subset_Icc hl hJ a₀ hx₀) x₁
            (coarseCellSet_subset_Icc hl hJ a₁ hx₁))).symm
        rw [setIntegral_congr_fun (hm_cell a₁) h2', MeasureTheory.integral_finset_sum]
        intro a₂ _
        have hcont2 : ContinuousOn (fun x₁ => ∫ x₂ in coarseCellSet hl hJ a₂, ∫ x₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ) I :=
          hset_cont isCompact_Icc a₂ (hc12 x₀ (coarseCellSet_subset_Icc hl hJ a₀ hx₀))
        exact (hcont2.integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ a₁)
      rw [setIntegral_congr_fun (hm_cell a₀) h2, MeasureTheory.integral_finset_sum]
      · refine Finset.sum_congr rfl fun a₂ _ => ?_
        have h3 : ∀ x₀ ∈ coarseCellSet hl hJ a₀,
            (∫ x₁ in coarseCellSet hl hJ a₁, ∫ x₂ in coarseCellSet hl hJ a₂, ∫ x₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ) =
            ∑ a₃ : Fin J, ∫ x₁ in coarseCellSet hl hJ a₁, ∫ x₂ in coarseCellSet hl hJ a₂,
              ∫ x₃ in coarseCellSet hl hJ a₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ := fun x₀ hx₀ => by
          have h3' : ∀ x₁ ∈ coarseCellSet hl hJ a₁,
              (∫ x₂ in coarseCellSet hl hJ a₂, ∫ x₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ) =
              ∑ a₃ : Fin J, ∫ x₂ in coarseCellSet hl hJ a₂, ∫ x₃ in coarseCellSet hl hJ a₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ :=
            fun x₁ hx₁ => by
              have h3'' : ∀ x₂ ∈ coarseCellSet hl hJ a₂, (∫ x₃, f x₀ x₁ x₂ x₃ ∂μ) =
                  ∑ a₃ : Fin J, ∫ x₃ in coarseCellSet hl hJ a₃, f x₀ x₁ x₂ x₃ ∂μ :=
                fun x₂ hx₂ => (hpart _ (hc3 x₀ (coarseCellSet_subset_Icc hl hJ a₀ hx₀) x₁
                  (coarseCellSet_subset_Icc hl hJ a₁ hx₁) x₂ (coarseCellSet_subset_Icc hl hJ a₂ hx₂))).symm
              rw [setIntegral_congr_fun (hm_cell a₂) h3'', MeasureTheory.integral_finset_sum]
              intro a₃ _
              have hcont3 : ContinuousOn (fun x₂ => ∫ x₃ in coarseCellSet hl hJ a₃, f x₀ x₁ x₂ x₃ ∂μ) I :=
                hset_cont isCompact_Icc a₃
                  (hc23 x₀ (coarseCellSet_subset_Icc hl hJ a₀ hx₀) x₁ (coarseCellSet_subset_Icc hl hJ a₁ hx₁))
              exact (hcont3.integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ a₂)
          rw [setIntegral_congr_fun (hm_cell a₁) h3', MeasureTheory.integral_finset_sum]
          intro a₃ _
          have hcont3' : ContinuousOn (fun p : ℝ × ℝ => ∫ x₃ in coarseCellSet hl hJ a₃, f x₀ p.1 p.2 x₃ ∂μ) (I ×ˢ I) :=
            hset_cont (isCompact_Icc.prod isCompact_Icc) a₃ (hc123 x₀ (coarseCellSet_subset_Icc hl hJ a₀ hx₀))
          have hcont3'' : ContinuousOn (fun x₁ => ∫ x₂ in coarseCellSet hl hJ a₂,
              ∫ x₃ in coarseCellSet hl hJ a₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ) I :=
            hset_cont isCompact_Icc a₂ hcont3'
          exact (hcont3''.integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ a₁)
        rw [setIntegral_congr_fun (hm_cell a₀) h3, MeasureTheory.integral_finset_sum]
        intro a₃ _
        have hcontA : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => ∫ x₃ in coarseCellSet hl hJ a₃, f p.1.1 p.1.2 p.2 x₃ ∂μ)
            ((I ×ˢ I) ×ˢ I) :=
          hset_cont ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc) a₃ hc0123
        have hcontB : ContinuousOn (fun p : ℝ × ℝ => ∫ x₂ in coarseCellSet hl hJ a₂,
            ∫ x₃ in coarseCellSet hl hJ a₃, f p.1 p.2 x₂ x₃ ∂μ ∂μ) (I ×ˢ I) :=
          hset_cont (isCompact_Icc.prod isCompact_Icc) a₂ hcontA
        have hcontC : ContinuousOn (fun x₀ => ∫ x₁ in coarseCellSet hl hJ a₁, ∫ x₂ in coarseCellSet hl hJ a₂,
            ∫ x₃ in coarseCellSet hl hJ a₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ) I :=
          hset_cont isCompact_Icc a₁ hcontB
        exact (hcontC.integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ a₀)
      · intro a₂ _
        have hcontB : ContinuousOn (fun p : ℝ × ℝ => ∫ x₂ in coarseCellSet hl hJ a₂,
            ∫ x₃, f p.1 p.2 x₂ x₃ ∂μ ∂μ) (I ×ˢ I) :=
          hset_cont (isCompact_Icc.prod isCompact_Icc) a₂ hc012
        have hcontC : ContinuousOn (fun x₀ => ∫ x₁ in coarseCellSet hl hJ a₁, ∫ x₂ in coarseCellSet hl hJ a₂,
            ∫ x₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ) I :=
          hset_cont isCompact_Icc a₁ hcontB
        exact (hcontC.integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ a₀)
    · intro a₁ _
      have hcontC : ContinuousOn (fun x₀ => ∫ x₁ in coarseCellSet hl hJ a₁,
          ∫ x₂, ∫ x₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ) I :=
        hset_cont isCompact_Icc a₁ hc01
      exact (hcontC.integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ a₀)
  -- Rewrite the discrete sum using `hcell_vol`:
  have hcell_const : ∀ (a₀ a₁ a₂ a₃ : Fin J) (c : ℝ),
      (J : ℝ)⁻¹ ^ 4 * c = ∫ _x₀ in coarseCellSet hl hJ a₀, ∫ _x₁ in coarseCellSet hl hJ a₁,
        ∫ _x₂ in coarseCellSet hl hJ a₂, ∫ _x₃ in coarseCellSet hl hJ a₃, c ∂μ ∂μ ∂μ ∂μ := fun a₀ a₁ a₂ a₃ c => by
    have h1 : ∀ (a : Fin J) (v : ℝ), (∫ _x in coarseCellSet hl hJ a, v ∂μ) = (J : ℝ)⁻¹ * v := fun a v => by
      have : (fun _ : ℝ => v) = fun _ => v * (1 : ℝ) := funext fun _ => (mul_one v).symm
      rw [this, integral_const_mul, hcell_vol a]; ring
    simp only [h1]; ring
  rw [hsplit_int, Finset.mul_sum]; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hcell_err : ∀ a₀ a₁ a₂ a₃ : Fin J,
      |(J : ℝ)⁻¹ ^ 4 * f (newCellRep hl hJ a₀) (newCellRep hl hJ a₁) (newCellRep hl hJ a₂) (newCellRep hl hJ a₃) -
        ∫ x₀ in coarseCellSet hl hJ a₀, ∫ x₁ in coarseCellSet hl hJ a₁,
          ∫ x₂ in coarseCellSet hl hJ a₂, ∫ x₃ in coarseCellSet hl hJ a₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ ∂μ| ≤
      (J : ℝ)⁻¹ ^ 4 * (4 * L * coarseMeshDiam hl hJ) := fun a₀ a₁ a₂ a₃ => by
    let c := f (newCellRep hl hJ a₀) (newCellRep hl hJ a₁) (newCellRep hl hJ a₂) (newCellRep hl hJ a₃)
    let M := 4 * L * coarseMeshDiam hl hJ
    have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (coarseMeshDiam_nonneg hl hJ)
    rw [hcell_const a₀ a₁ a₂ a₃ c, hcell_const a₀ a₁ a₂ a₃ M]
    have hcontA : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => ∫ x₃ in coarseCellSet hl hJ a₃, f p.1.1 p.1.2 p.2 x₃ ∂μ)
        ((I ×ˢ I) ×ˢ I) :=
      hset_cont ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc) a₃ hc0123
    have hcontB : ContinuousOn (fun p : ℝ × ℝ => ∫ x₂ in coarseCellSet hl hJ a₂,
        ∫ x₃ in coarseCellSet hl hJ a₃, f p.1 p.2 x₂ x₃ ∂μ ∂μ) (I ×ˢ I) :=
      hset_cont (isCompact_Icc.prod isCompact_Icc) a₂ hcontA
    have hcontC : ContinuousOn (fun x₀ => ∫ x₁ in coarseCellSet hl hJ a₁, ∫ x₂ in coarseCellSet hl hJ a₂,
        ∫ x₃ in coarseCellSet hl hJ a₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ) I :=
      hset_cont isCompact_Icc a₁ hcontB
    have hi0 : IntegrableOn (fun x₀ => ∫ x₁ in coarseCellSet hl hJ a₁, ∫ x₂ in coarseCellSet hl hJ a₂,
        ∫ x₃ in coarseCellSet hl hJ a₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ) (coarseCellSet hl hJ a₀) μ :=
      (hcontC.integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ a₀)
    rw [← integral_sub (integrable_const _) hi0]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on ((integrable_const _).sub hi0).abs
      (integrable_const _) (hm_cell a₀) fun x₀ hx₀ => ?_)
    have hi1 : IntegrableOn (fun x₁ => ∫ x₂ in coarseCellSet hl hJ a₂,
        ∫ x₃ in coarseCellSet hl hJ a₃, f x₀ x₁ x₂ x₃ ∂μ ∂μ) (coarseCellSet hl hJ a₁) μ :=
      ((hcontB.comp ((continuous_const (y := x₀)).prodMk continuous_id).continuousOn fun x₁ hx₁ =>
        ⟨coarseCellSet_subset_Icc hl hJ a₀ hx₀, hx₁⟩).integrableOn_compact isCompact_Icc).mono_set
        (coarseCellSet_subset_Icc hl hJ a₁)
    rw [← integral_sub (integrable_const _) hi1]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on ((integrable_const _).sub hi1).abs
      (integrable_const _) (hm_cell a₁) fun x₁ hx₁ => ?_)
    have hi2 : IntegrableOn (fun x₂ => ∫ x₃ in coarseCellSet hl hJ a₃, f x₀ x₁ x₂ x₃ ∂μ) (coarseCellSet hl hJ a₂) μ :=
      ((hcontA.comp ((continuous_const (y := (x₀, x₁))).prodMk continuous_id).continuousOn fun x₂ hx₂ =>
        ⟨⟨coarseCellSet_subset_Icc hl hJ a₀ hx₀, coarseCellSet_subset_Icc hl hJ a₁ hx₁⟩, hx₂⟩).integrableOn_compact
        isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ a₂)
    rw [← integral_sub (integrable_const _) hi2]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on ((integrable_const _).sub hi2).abs
      (integrable_const _) (hm_cell a₂) fun x₂ hx₂ => ?_)
    have hi3 : IntegrableOn (fun x₃ => f x₀ x₁ x₂ x₃) (coarseCellSet hl hJ a₃) μ :=
      ((hc3 x₀ (coarseCellSet_subset_Icc hl hJ a₀ hx₀) x₁ (coarseCellSet_subset_Icc hl hJ a₁ hx₁)
        x₂ (coarseCellSet_subset_Icc hl hJ a₂ hx₂)).integrableOn_compact isCompact_Icc).mono_set
        (coarseCellSet_subset_Icc hl hJ a₃)
    rw [← integral_sub (integrable_const _) hi3]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on ((integrable_const _).sub hi3).abs
      (integrable_const _) (hm_cell a₃) fun x₃ hx₃ => ?_)
    have hlip4 := hlip (newCellRep hl hJ a₀) (newCellRep hl hJ a₁) (newCellRep hl hJ a₂) (newCellRep hl hJ a₃)
      x₀ x₁ x₂ x₃ (newCellRep_mem hl hJ a₀) (newCellRep_mem hl hJ a₁) (newCellRep_mem hl hJ a₂) (newCellRep_mem hl hJ a₃)
      (coarseCellSet_subset_Icc hl hJ a₀ hx₀) (coarseCellSet_subset_Icc hl hJ a₁ hx₁)
      (coarseCellSet_subset_Icc hl hJ a₂ hx₂) (coarseCellSet_subset_Icc hl hJ a₃ hx₃)
    refine hlip4.trans ?_
    have hd0 := hcell_dist a₀ hx₀; have hd1 := hcell_dist a₁ hx₁
    have hd2 := hcell_dist a₂ hx₂; have hd3 := hcell_dist a₃ hx₃
    dsimp only [M]; nlinarith
  calc ∑ a₀ : Fin J, |∑ a₁, ∑ a₂, ∑ a₃, _|
      ≤ ∑ a₀ : Fin J, ∑ a₁ : Fin J, ∑ a₂ : Fin J, ∑ a₃ : Fin J, ((J : ℝ)⁻¹ ^ 4 * (4 * L * coarseMeshDiam hl hJ)) :=
        Finset.sum_le_sum fun a₀ _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a₁ _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a₂ _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a₃ _ => hcell_err a₀ a₁ a₂ a₃)))
    _ = 4 * L * coarseMeshDiam hl hJ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hJne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
        field_simp [hJne]

/-- **Zero-`h`-Loss `H^s → H^s` Bound on `sixTermMatI - nativeMatI`:**
`hsNorm s ((sixTermMatI wtPM - nativeMatI) ξ) ≤ C_I * (τ⁻¹ + (h + 1)^(4s + 19) * d_fine) * hsNorm s ξ`. -/
theorem sixTerms_I_sub_native_hs_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_I : ℝ, 0 < C_I ∧ ∀ {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 → ∀ (h : ℕ) (ξ : HeadIdx4 h → ℂ),
        hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h,
          (sixTermMatI hl hJ (wtPM_pos hl hJ₀ hJ τ b) m n - (nativeMatI hl h m n : ℂ)) * ξ n) ≤
        C_I * (τ⁻¹ + ((h : ℝ) + 1) ^ (4 * s + 19) * coarseMeshDiam hl hJ) * hsNorm s ξ := by
  obtain ⟨C_I_nat, hCInat_pos, hInat⟩ := nativeMatI_hs_op_le hl s
  have hR : 1 < chebR lam := chebR_gt_one hl
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let cG4 := nativeG4_chebRep hl
  have hcG4_nn : 0 ≤ cG4.norm := cG4.norm_nonneg (by linarith)
  let L_G4 : ℝ := ((1 + 4 / (chebR lam - 1) ^ 2) / bohrRawRadius lam) * cG4.norm
  have hLG4_nn : 0 ≤ L_G4 := by
    dsimp only [L_G4]
    have hR1 : 0 < chebR lam - 1 := by linarith
    exact mul_nonneg (div_nonneg (by positivity) ha.le) hcG4_nn
  let C_eLip : ℝ := (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹
  have hCeLip_pos : 0 < C_eLip := by dsimp only [C_eLip]; positivity
  let M_F : ℝ := cG4.norm * (qHermiteConst lam) ^ 4
  have hMF_nn : 0 ≤ M_F := mul_nonneg hcG4_nn (pow_nonneg hBq.le 4)
  let L_F0 : ℝ := L_G4 * (qHermiteConst lam) ^ 4 + cG4.norm * (qHermiteConst lam) ^ 3 * C_eLip
  have hLF0_nn : 0 ≤ L_F0 := by dsimp only [L_F0]; positivity
  let C_q : ℝ := 16 * (4 * (2 * M_F * L_F0))
  have hCq_nn : 0 ≤ C_q := by dsimp only [C_q]; positivity
  let C_I : ℝ := 4 * C_I_nat + C_q + 1
  refine ⟨C_I, by dsimp only [C_I]; positivity, fun {J₀ J} hJ₀ hJ {τ b} hτ hb hθ1 h ξ => ?_⟩
  have hτ0 : 0 ≤ τ := by linarith
  -- Sum out old cells via `wtPM_pos_sum_old_eq`:
  let I_disc (m n : HeadIdx4 h) : ℝ :=
    16 * (J : ℝ)⁻¹ ^ 4 * ∑ a₀ : Fin J, ∑ a₁ : Fin J, ∑ a₂ : Fin J, ∑ a₃ : Fin J,
      fullDressedBasis4 lam m.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁) (newCellRep hl hJ a₂) (newCellRep hl hJ a₃) *
      fullDressedBasis4 lam n.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁) (newCellRep hl hJ a₂) (newCellRep hl hJ a₃)
  have hI_eq : ∀ m n : HeadIdx4 h,
      sixTermMatI hl hJ (wtPM_pos hl hJ₀ hJ τ b) m n = (((1 - Real.exp (-τ)) ^ 4 * I_disc m n : ℝ) : ℂ) := fun m n => by
    unfold sixTermMatI
    have hreal : (∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J, ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
          fullDressedBasis4 lam m.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) *
          fullDressedBasis4 lam n.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) *
          (wtPM_pos hl hJ₀ hJ τ b u * wtPM_pos hl hJ₀ hJ τ b v *
           wtPM_pos hl hJ₀ hJ τ b w * wtPM_pos hl hJ₀ hJ τ b t)) =
        (1 - Real.exp (-τ)) ^ 4 * (J : ℝ)⁻¹ ^ 4 *
          ∑ a₀ : Fin J, ∑ a₁ : Fin J, ∑ a₂ : Fin J, ∑ a₃ : Fin J,
            fullDressedBasis4 lam m.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁) (newCellRep hl hJ a₂) (newCellRep hl hJ a₃) *
            fullDressedBasis4 lam n.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁) (newCellRep hl hJ a₂) (newCellRep hl hJ a₃) := by
      have hsum_out : ∀ (f : Fin J → ℝ),
          (∑ u : Fin J₀ × Fin J, f u.2 * wtPM_pos hl hJ₀ hJ τ b u) =
            (1 - Real.exp (-τ)) * (J : ℝ)⁻¹ * ∑ a : Fin J, f a := fun f => by
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only
        rw [← Finset.mul_sum, wtPM_pos_sum_old_eq hl hJ₀ hJ hτ0 hb a]; ring
      let c1 : ℝ := (1 - Real.exp (-τ)) * (J : ℝ)⁻¹
      let G (a₀ a₁ a₂ a₃ : Fin J) : ℝ :=
        fullDressedBasis4 lam m.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁) (newCellRep hl hJ a₂) (newCellRep hl hJ a₃) *
        fullDressedBasis4 lam n.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁) (newCellRep hl hJ a₂) (newCellRep hl hJ a₃)
      have step_t : ∀ u v w : Fin J₀ × Fin J,
          (∑ t : Fin J₀ × Fin J, G u.2 w.2 t.2 v.2 *
            (wtPM_pos hl hJ₀ hJ τ b u * wtPM_pos hl hJ₀ hJ τ b v *
             wtPM_pos hl hJ₀ hJ τ b w * wtPM_pos hl hJ₀ hJ τ b t)) =
          c1 * ((∑ a₂ : Fin J, G u.2 w.2 a₂ v.2) *
            (wtPM_pos hl hJ₀ hJ τ b u * wtPM_pos hl hJ₀ hJ τ b v)) * wtPM_pos hl hJ₀ hJ τ b w := fun u v w => by
        have hre : ∀ t : Fin J₀ × Fin J, G u.2 w.2 t.2 v.2 *
            (wtPM_pos hl hJ₀ hJ τ b u * wtPM_pos hl hJ₀ hJ τ b v *
             wtPM_pos hl hJ₀ hJ τ b w * wtPM_pos hl hJ₀ hJ τ b t) =
            (G u.2 w.2 t.2 v.2 * (wtPM_pos hl hJ₀ hJ τ b u * wtPM_pos hl hJ₀ hJ τ b v *
              wtPM_pos hl hJ₀ hJ τ b w)) * wtPM_pos hl hJ₀ hJ τ b t := fun _ => by ring
        simp_rw [hre]
        rw [hsum_out (fun a₂ => G u.2 w.2 a₂ v.2 * (wtPM_pos hl hJ₀ hJ τ b u * wtPM_pos hl hJ₀ hJ τ b v *
          wtPM_pos hl hJ₀ hJ τ b w)), ← Finset.sum_mul]
        dsimp only [c1]; ring
      have step_w : ∀ u v : Fin J₀ × Fin J,
          (∑ w : Fin J₀ × Fin J, c1 * ((∑ a₂ : Fin J, G u.2 w.2 a₂ v.2) *
            (wtPM_pos hl hJ₀ hJ τ b u * wtPM_pos hl hJ₀ hJ τ b v)) * wtPM_pos hl hJ₀ hJ τ b w) =
          c1 ^ 2 * ((∑ a₁ : Fin J, ∑ a₂ : Fin J, G u.2 a₁ a₂ v.2) *
            wtPM_pos hl hJ₀ hJ τ b u) * wtPM_pos hl hJ₀ hJ τ b v := fun u v => by
        have hre : ∀ w : Fin J₀ × Fin J, c1 * ((∑ a₂ : Fin J, G u.2 w.2 a₂ v.2) *
            (wtPM_pos hl hJ₀ hJ τ b u * wtPM_pos hl hJ₀ hJ τ b v)) * wtPM_pos hl hJ₀ hJ τ b w =
            (c1 * ((∑ a₂ : Fin J, G u.2 w.2 a₂ v.2) *
              (wtPM_pos hl hJ₀ hJ τ b u * wtPM_pos hl hJ₀ hJ τ b v))) * wtPM_pos hl hJ₀ hJ τ b w := fun _ => rfl
        rw [hsum_out (fun a₁ => c1 * ((∑ a₂ : Fin J, G u.2 a₁ a₂ v.2) *
          (wtPM_pos hl hJ₀ hJ τ b u * wtPM_pos hl hJ₀ hJ τ b v)))]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; dsimp only [c1]; ring
      have step_v : ∀ u : Fin J₀ × Fin J,
          (∑ v : Fin J₀ × Fin J, c1 ^ 2 * ((∑ a₁ : Fin J, ∑ a₂ : Fin J, G u.2 a₁ a₂ v.2) *
            wtPM_pos hl hJ₀ hJ τ b u) * wtPM_pos hl hJ₀ hJ τ b v) =
          c1 ^ 3 * (∑ a₃ : Fin J, ∑ a₁ : Fin J, ∑ a₂ : Fin J, G u.2 a₁ a₂ a₃) * wtPM_pos hl hJ₀ hJ τ b u := fun u => by
        rw [hsum_out (fun a₃ => c1 ^ 2 * ((∑ a₁ : Fin J, ∑ a₂ : Fin J, G u.2 a₁ a₂ a₃) *
          wtPM_pos hl hJ₀ hJ τ b u))]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; dsimp only [c1]; ring
      change (∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J, ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
          G u.2 w.2 t.2 v.2 * (wtPM_pos hl hJ₀ hJ τ b u * wtPM_pos hl hJ₀ hJ τ b v *
            wtPM_pos hl hJ₀ hJ τ b w * wtPM_pos hl hJ₀ hJ τ b t)) =
        (1 - Real.exp (-τ)) ^ 4 * (J : ℝ)⁻¹ ^ 4 *
          ∑ a₀ : Fin J, ∑ a₁ : Fin J, ∑ a₂ : Fin J, ∑ a₃ : Fin J, G a₀ a₁ a₂ a₃
      simp_rw [step_t, step_w, step_v]
      rw [hsum_out (fun a₀ => c1 ^ 3 * (∑ a₃ : Fin J, ∑ a₁ : Fin J, ∑ a₂ : Fin J, G a₀ a₁ a₂ a₃))]
      simp_rw [← Finset.mul_sum]
      have hswap : (∑ a₀ : Fin J, ∑ a₃ : Fin J, ∑ a₁ : Fin J, ∑ a₂ : Fin J, G a₀ a₁ a₂ a₃) =
          ∑ a₀ : Fin J, ∑ a₁ : Fin J, ∑ a₂ : Fin J, ∑ a₃ : Fin J, G a₀ a₁ a₂ a₃ := by
        refine Finset.sum_congr rfl fun a₀ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
      rw [hswap]; dsimp only [c1]; ring
    have hcast : (∑ u, ∑ v, ∑ w, ∑ t,
        ((fullDressedBasis4 lam m.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) *
          fullDressedBasis4 lam n.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) *
          (wtPM_pos hl hJ₀ hJ τ b u * wtPM_pos hl hJ₀ hJ τ b v *
           wtPM_pos hl hJ₀ hJ τ b w * wtPM_pos hl hJ₀ hJ τ b t) : ℝ) : ℂ)) =
        (((∑ u, ∑ v, ∑ w, ∑ t,
          fullDressedBasis4 lam m.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) *
          fullDressedBasis4 lam n.val (newCellRep hl hJ u.2) (newCellRep hl hJ w.2)
            (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) *
          (wtPM_pos hl hJ₀ hJ τ b u * wtPM_pos hl hJ₀ hJ τ b v *
           wtPM_pos hl hJ₀ hJ τ b w * wtPM_pos hl hJ₀ hJ τ b t) : ℝ)) : ℂ) := by push_cast; rfl
    rw [hcast, hreal]; dsimp only [I_disc]; push_cast; ring
  -- Bound `|I_disc m n - nativeMatI hl h m n| ≤ C_q * ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ`:
  have hF_lip : ∀ (idx : HeadIdx4 h) (x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℝ),
      x₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      x₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      x₃ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      y₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      y₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      y₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      y₃ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      |fullDressedBasis4 lam idx.val x₀ x₁ x₂ x₃ - fullDressedBasis4 lam idx.val y₀ y₁ y₂ y₃| ≤
        L_F0 * ((h : ℝ) + 1) ^ 7 * (|x₀ - y₀| + |x₁ - y₁| + |x₂ - y₂| + |x₃ - y₃|) := by
    intro idx x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3
    let xs : Fin 4 → ℝ := ![x₀, x₁, x₂, x₃]
    let ys : Fin 4 → ℝ := ![y₀, y₁, y₂, y₃]
    have hxs : ∀ i : Fin 4, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun i => by
      fin_cases i; exact hx0; exact hx1; exact hx2; exact hx3
    have hys : ∀ i : Fin 4, ys i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun i => by
      fin_cases i; exact hy0; exact hy1; exact hy2; exact hy3
    have hG_lip := cG4.lipschitz hl hR hxs hys
    have hG_bd := cG4.eval_abs_le hl hR.le hys
    have hhi : ∀ i : Fin 4, ((idx.val i : ℝ) + 1) ≤ (h : ℝ) + 1 := fun i => by
      have hi : idx.val i ≤ h :=
        (Finset.single_le_sum (f := fun t => idx.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property)
      exact_mod_cast Nat.add_le_add_right hi 1
    have he_bd : ∀ (i : Fin 4) (z : ℝ), z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        |orthoQHermite lam (idx.val i) z| ≤ qHermiteConst lam * ((h : ℝ) + 1) := fun i z hz =>
      (orthoQHermite_abs_le hl (idx.val i) hz).trans (mul_le_mul_of_nonneg_left (hhi i) hBq.le)
    have he_lip : ∀ i : Fin 4, |orthoQHermite lam (idx.val i) (xs i) - orthoQHermite lam (idx.val i) (ys i)| ≤
        C_eLip * ((h : ℝ) + 1) ^ 3 * |xs i - ys i| := fun i => by
      have h1 := orthoQHermite_lipschitz hl (idx.val i) (hxs i) (hys i)
      have hp3 : ((idx.val i : ℝ) + 1) ^ 3 ≤ ((h : ℝ) + 1) ^ 3 := pow_le_pow_left₀ (by positivity) (hhi i) 3
      calc _ ≤ ((idx.val i : ℝ) + 1) ^ 3 * C_eLip * |xs i - ys i| := h1
        _ ≤ ((h : ℝ) + 1) ^ 3 * C_eLip * |xs i - ys i| := by gcongr
        _ = C_eLip * ((h : ℝ) + 1) ^ 3 * |xs i - ys i| := by ring
    have hE_bd : |orthoBasis4 lam idx.val xs| ≤ (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ 4 := by
      unfold orthoBasis4; rw [Finset.abs_prod]
      calc ∏ i : Fin 4, |orthoQHermite lam (idx.val i) (xs i)|
          ≤ ∏ _i : Fin 4, (qHermiteConst lam * ((h : ℝ) + 1)) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => he_bd i (xs i) (hxs i)
        _ = (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ 4 := by rw [Finset.prod_const, Finset.card_fin, mul_pow]
    have hE_lip : |orthoBasis4 lam idx.val xs - orthoBasis4 lam idx.val ys| ≤
        (qHermiteConst lam) ^ 3 * C_eLip * ((h : ℝ) + 1) ^ 6 * (|x₀ - y₀| + |x₁ - y₁| + |x₂ - y₂| + |x₃ - y₃|) := by
      unfold orthoBasis4; simp only [Fin.prod_univ_four]
      let a0 := orthoQHermite lam (idx.val 0) x₀; let a1 := orthoQHermite lam (idx.val 1) x₁
      let a2 := orthoQHermite lam (idx.val 2) x₂; let a3 := orthoQHermite lam (idx.val 3) x₃
      let b0 := orthoQHermite lam (idx.val 0) y₀; let b1 := orthoQHermite lam (idx.val 1) y₁
      let b2 := orthoQHermite lam (idx.val 2) y₂; let b3 := orthoQHermite lam (idx.val 3) y₃
      have htel : a0 * a1 * a2 * a3 - b0 * b1 * b2 * b3 =
          (a0 - b0) * a1 * a2 * a3 + b0 * (a1 - b1) * a2 * a3 +
          b0 * b1 * (a2 - b2) * a3 + b0 * b1 * b2 * (a3 - b3) := by ring
      change |a0 * a1 * a2 * a3 - b0 * b1 * b2 * b3| ≤ _
      rw [htel]
      have htri4 : ∀ u₁ u₂ u₃ u₄ : ℝ, |u₁ + u₂ + u₃ + u₄| ≤ |u₁| + |u₂| + |u₃| + |u₄| := fun _ _ _ _ =>
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      refine (htri4 _ _ _ _).trans ?_
      have M1 := qHermiteConst lam * ((h : ℝ) + 1)
      have ha0 := he_bd 0 x₀ hx0; have ha1 := he_bd 1 x₁ hx1; have ha2 := he_bd 2 x₂ hx2; have ha3 := he_bd 3 x₃ hx3
      have hb0 := he_bd 0 y₀ hy0; have hb1 := he_bd 1 y₁ hy1; have hb2 := he_bd 2 y₂ hy2
      have hl0 := he_lip 0; have hl1 := he_lip 1; have hl2 := he_lip 2; have hl3 := he_lip 3
      simp only [xs, ys, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons] at hl0 hl1 hl2 hl3
      have ht0 : |(a0 - b0) * a1 * a2 * a3| ≤ (qHermiteConst lam) ^ 3 * C_eLip * ((h : ℝ) + 1) ^ 6 * |x₀ - y₀| := by
        rw [abs_mul, abs_mul, abs_mul]
        calc |a0 - b0| * |a1| * |a2| * |a3|
            ≤ (C_eLip * ((h : ℝ) + 1) ^ 3 * |x₀ - y₀|) * (qHermiteConst lam * ((h : ℝ) + 1)) *
              (qHermiteConst lam * ((h : ℝ) + 1)) * (qHermiteConst lam * ((h : ℝ) + 1)) := by gcongr
          _ = _ := by ring
      have ht1 : |b0 * (a1 - b1) * a2 * a3| ≤ (qHermiteConst lam) ^ 3 * C_eLip * ((h : ℝ) + 1) ^ 6 * |x₁ - y₁| := by
        rw [abs_mul, abs_mul, abs_mul]
        calc |b0| * |a1 - b1| * |a2| * |a3|
            ≤ (qHermiteConst lam * ((h : ℝ) + 1)) * (C_eLip * ((h : ℝ) + 1) ^ 3 * |x₁ - y₁|) *
              (qHermiteConst lam * ((h : ℝ) + 1)) * (qHermiteConst lam * ((h : ℝ) + 1)) := by gcongr
          _ = _ := by ring
      have ht2 : |b0 * b1 * (a2 - b2) * a3| ≤ (qHermiteConst lam) ^ 3 * C_eLip * ((h : ℝ) + 1) ^ 6 * |x₂ - y₂| := by
        rw [abs_mul, abs_mul, abs_mul]
        calc |b0| * |b1| * |a2 - b2| * |a3|
            ≤ (qHermiteConst lam * ((h : ℝ) + 1)) * (qHermiteConst lam * ((h : ℝ) + 1)) *
              (C_eLip * ((h : ℝ) + 1) ^ 3 * |x₂ - y₂|) * (qHermiteConst lam * ((h : ℝ) + 1)) := by gcongr
          _ = _ := by ring
      have ht3 : |b0 * b1 * b2 * (a3 - b3)| ≤ (qHermiteConst lam) ^ 3 * C_eLip * ((h : ℝ) + 1) ^ 6 * |x₃ - y₃| := by
        rw [abs_mul, abs_mul, abs_mul]
        calc |b0| * |b1| * |b2| * |a3 - b3|
            ≤ (qHermiteConst lam * ((h : ℝ) + 1)) * (qHermiteConst lam * ((h : ℝ) + 1)) *
              (qHermiteConst lam * ((h : ℝ) + 1)) * (C_eLip * ((h : ℝ) + 1) ^ 3 * |x₃ - y₃|) := by gcongr
          _ = _ := by ring
      linarith
    unfold fullDressedBasis4
    have hsplit : (nativeGKernel lam x₀ x₁ * nativeGKernel lam x₁ x₂ * nativeGKernel lam x₂ x₃ * nativeGKernel lam x₃ x₀) *
          orthoBasis4 lam idx.val xs -
        (nativeGKernel lam y₀ y₁ * nativeGKernel lam y₁ y₂ * nativeGKernel lam y₂ y₃ * nativeGKernel lam y₃ y₀) *
          orthoBasis4 lam idx.val ys =
        ((nativeGKernel lam x₀ x₁ * nativeGKernel lam x₁ x₂ * nativeGKernel lam x₂ x₃ * nativeGKernel lam x₃ x₀) -
         (nativeGKernel lam y₀ y₁ * nativeGKernel lam y₁ y₂ * nativeGKernel lam y₂ y₃ * nativeGKernel lam y₃ y₀)) *
          orthoBasis4 lam idx.val xs +
        (nativeGKernel lam y₀ y₁ * nativeGKernel lam y₁ y₂ * nativeGKernel lam y₂ y₃ * nativeGKernel lam y₃ y₀) *
          (orthoBasis4 lam idx.val xs - orthoBasis4 lam idx.val ys) := by ring
    change |(nativeGKernel lam x₀ x₁ * nativeGKernel lam x₁ x₂ * nativeGKernel lam x₂ x₃ * nativeGKernel lam x₃ x₀) *
        orthoBasis4 lam idx.val xs -
      (nativeGKernel lam y₀ y₁ * nativeGKernel lam y₁ y₂ * nativeGKernel lam y₂ y₃ * nativeGKernel lam y₃ y₀) *
        orthoBasis4 lam idx.val ys| ≤ _
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hsum_xy : (∑ i : Fin 4, |xs i - ys i|) = |x₀ - y₀| + |x₁ - y₁| + |x₂ - y₂| + |x₃ - y₃| := by
      simp [Fin.sum_univ_four, xs, ys]
    rw [hsum_xy] at hG_lip
    have h1 : |nativeGKernel lam x₀ x₁ * nativeGKernel lam x₁ x₂ * nativeGKernel lam x₂ x₃ * nativeGKernel lam x₃ x₀ -
        nativeGKernel lam y₀ y₁ * nativeGKernel lam y₁ y₂ * nativeGKernel lam y₂ y₃ * nativeGKernel lam y₃ y₀| *
        |orthoBasis4 lam idx.val xs| ≤
        L_G4 * (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ 7 * (|x₀ - y₀| + |x₁ - y₁| + |x₂ - y₂| + |x₃ - y₃|) := by
      have hp : ((h : ℝ) + 1) ^ 4 ≤ ((h : ℝ) + 1) ^ 7 := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) h]) (by omega)
      calc _ ≤ (L_G4 * (|x₀ - y₀| + |x₁ - y₁| + |x₂ - y₂| + |x₃ - y₃|)) * ((qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ 4) :=
            mul_le_mul hG_lip hE_bd (abs_nonneg _) (by positivity)
        _ ≤ (L_G4 * (|x₀ - y₀| + |x₁ - y₁| + |x₂ - y₂| + |x₃ - y₃|)) * ((qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ 7) := by gcongr
        _ = _ := by ring
    have h2 : |nativeGKernel lam y₀ y₁ * nativeGKernel lam y₁ y₂ * nativeGKernel lam y₂ y₃ * nativeGKernel lam y₃ y₀| *
        |orthoBasis4 lam idx.val xs - orthoBasis4 lam idx.val ys| ≤
        cG4.norm * (qHermiteConst lam) ^ 3 * C_eLip * ((h : ℝ) + 1) ^ 7 * (|x₀ - y₀| + |x₁ - y₁| + |x₂ - y₂| + |x₃ - y₃|) := by
      have hp : ((h : ℝ) + 1) ^ 6 ≤ ((h : ℝ) + 1) ^ 7 := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) h]) (by omega)
      calc _ ≤ cG4.norm * ((qHermiteConst lam) ^ 3 * C_eLip * ((h : ℝ) + 1) ^ 6 * (|x₀ - y₀| + |x₁ - y₁| + |x₂ - y₂| + |x₃ - y₃|)) :=
            mul_le_mul hG_bd hE_lip (abs_nonneg _) hcG4_nn
        _ ≤ cG4.norm * ((qHermiteConst lam) ^ 3 * C_eLip * ((h : ℝ) + 1) ^ 7 * (|x₀ - y₀| + |x₁ - y₁| + |x₂ - y₂| + |x₃ - y₃|)) := by gcongr
        _ = _ := by ring
    dsimp only [L_F0]; linarith
  have hdisc_sub : ∀ m n : HeadIdx4 h,
      |I_disc m n - nativeMatI hl h m n| ≤ C_q * ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ := fun m n => by
    dsimp only [I_disc]; unfold nativeMatI
    rw [show 16 * (J : ℝ)⁻¹ ^ 4 * ∑ a₀, ∑ a₁, ∑ a₂, ∑ a₃,
        fullDressedBasis4 lam m.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁) (newCellRep hl hJ a₂) (newCellRep hl hJ a₃) *
        fullDressedBasis4 lam n.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁) (newCellRep hl hJ a₂) (newCellRep hl hJ a₃) =
      16 * ((J : ℝ)⁻¹ ^ 4 * ∑ a₀, ∑ a₁, ∑ a₂, ∑ a₃,
        fullDressedBasis4 lam m.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁) (newCellRep hl hJ a₂) (newCellRep hl hJ a₃) *
        fullDressedBasis4 lam n.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁) (newCellRep hl hJ a₂) (newCellRep hl hJ a₃)) by ring]
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hcont_prod : ContinuousOn (fun xs : Fin 4 → ℝ =>
        fullDressedBasis4 lam m.val (xs 0) (xs 1) (xs 2) (xs 3) *
        fullDressedBasis4 lam n.val (xs 0) (xs 1) (xs 2) (xs 3))
        (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
      have hc1 : ∀ idx : HeadIdx4 h, ContinuousOn (fun xs : Fin 4 → ℝ =>
          fullDressedBasis4 lam idx.val (xs 0) (xs 1) (xs 2) (xs 3))
          (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := fun idx => by
        have hrew : (fun xs : Fin 4 → ℝ => fullDressedBasis4 lam idx.val (xs 0) (xs 1) (xs 2) (xs 3)) =
            fun xs => (nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
              nativeGKernel lam (xs 2) (xs 3) * nativeGKernel lam (xs 3) (xs 0)) * orthoBasis4 lam idx.val xs := by
          funext xs; unfold fullDressedBasis4
          have hxs : ![xs 0, xs 1, xs 2, xs 3] = xs := by funext i; fin_cases i <;> rfl
          rw [hxs]
        rw [hrew]
        exact (cG4.continuousOn_Icc hl hR).mul
          (continuous_finset_prod _ fun i _ => (orthoQHermite_continuous lam (idx.val i)).comp (continuous_apply i)).continuousOn
      exact (hc1 m).mul (hc1 n)
    have hlip_prod : ∀ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℝ,
        x₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        x₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        x₃ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        y₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        y₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        y₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        y₃ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        |fullDressedBasis4 lam m.val x₀ x₁ x₂ x₃ * fullDressedBasis4 lam n.val x₀ x₁ x₂ x₃ -
         fullDressedBasis4 lam m.val y₀ y₁ y₂ y₃ * fullDressedBasis4 lam n.val y₀ y₁ y₂ y₃| ≤
          (2 * M_F * L_F0 * ((h : ℝ) + 1) ^ 11) * (|x₀ - y₀| + |x₁ - y₁| + |x₂ - y₂| + |x₃ - y₃|) := by
      intro x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3
      have hsp : fullDressedBasis4 lam m.val x₀ x₁ x₂ x₃ * fullDressedBasis4 lam n.val x₀ x₁ x₂ x₃ -
          fullDressedBasis4 lam m.val y₀ y₁ y₂ y₃ * fullDressedBasis4 lam n.val y₀ y₁ y₂ y₃ =
          (fullDressedBasis4 lam m.val x₀ x₁ x₂ x₃ - fullDressedBasis4 lam m.val y₀ y₁ y₂ y₃) *
            fullDressedBasis4 lam n.val x₀ x₁ x₂ x₃ +
          fullDressedBasis4 lam m.val y₀ y₁ y₂ y₃ *
            (fullDressedBasis4 lam n.val x₀ x₁ x₂ x₃ - fullDressedBasis4 lam n.val y₀ y₁ y₂ y₃) := by ring
      rw [hsp]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul (hF_lip m x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3)
        (fullDressedBasis4_abs_le_head hl n hx0 hx1 hx2 hx3) (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul (fullDressedBasis4_abs_le_head hl m hy0 hy1 hy2 hy3)
        (hF_lip n x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3) (abs_nonneg _) (by positivity)
      have hpow : ((h : ℝ) + 1) ^ 7 * ((h : ℝ) + 1) ^ 4 = ((h : ℝ) + 1) ^ 11 := by rw [← pow_add]
      dsimp only [M_F] at *; linarith [h1, h2, hpow]
    have hq := quad4_midpoint_sub_integral_le hl hJ (fun x₀ x₁ x₂ x₃ =>
        fullDressedBasis4 lam m.val x₀ x₁ x₂ x₃ * fullDressedBasis4 lam n.val x₀ x₁ x₂ x₃)
      (by positivity) hcont_prod hlip_prod
    exact (mul_le_mul_of_nonneg_left hq (by norm_num)).trans_eq (by dsimp only [C_q]; ring)
  -- Split `(1 - e^{-τ})^4 * I_disc - I_nat = ((1 - e^{-τ})^4 - 1) * I_nat + (1 - e^{-τ})^4 * (I_disc - I_nat)`:
  let cτ : ℝ := (1 - Real.exp (-τ)) ^ 4
  have hcτ_nn : 0 ≤ cτ := by dsimp only [cτ]; positivity
  have hcτ_le1 : cτ ≤ 1 := by
    dsimp only [cτ]; refine pow_le_one₀ ?_ ?_
    · linarith [Real.exp_le_one_iff.mpr (show -τ ≤ 0 by linarith)]
    · linarith [Real.exp_pos (-τ)]
  have hcτ_sub : |cτ - 1| ≤ 4 * τ⁻¹ := by
    have he0 : 0 ≤ Real.exp (-τ) := (Real.exp_pos _).le
    have he1 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he_inv : Real.exp (-τ) ≤ τ⁻¹ := by
      have h1 : 1 + τ ≤ Real.exp τ := by linarith [Real.add_one_le_exp τ]
      rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith)
    have hfac : (1 - Real.exp (-τ)) ^ 4 - 1 =
        (-Real.exp (-τ)) * ((1 - Real.exp (-τ)) ^ 3 + (1 - Real.exp (-τ)) ^ 2 + (1 - Real.exp (-τ)) + 1) := by ring
    dsimp only [cτ]; rw [hfac, abs_mul, abs_neg, abs_of_nonneg he0]
    have hpos : 0 ≤ 1 - Real.exp (-τ) := by linarith
    have hle1 : 1 - Real.exp (-τ) ≤ 1 := by linarith
    have hsum : |(1 - Real.exp (-τ)) ^ 3 + (1 - Real.exp (-τ)) ^ 2 + (1 - Real.exp (-τ)) + 1| ≤ 4 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [pow_le_one₀ hpos hle1 (n := 3), pow_le_one₀ hpos hle1 (n := 2)]
    exact (mul_le_mul he_inv hsum (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hvec_split : (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h,
        (sixTermMatI hl hJ (wtPM_pos hl hJ₀ hJ τ b) m n - (nativeMatI hl h m n : ℂ)) * ξ n) =
      ((cτ - 1) • (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (nativeMatI hl h m n : ℂ) * ξ n)) +
      (cτ • (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, ((I_disc m n - nativeMatI hl h m n : ℝ) : ℂ) * ξ n)) := by
    funext m
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hI_eq m n]; dsimp only [cτ]; push_cast; ring
  rw [hvec_split]
  refine (hsNorm_add_le s _ _).trans ?_
  rw [HsHead.hsNorm_smul_real, HsHead.hsNorm_smul_real, abs_of_nonneg hcτ_nn]
  have hp1 : |cτ - 1| * hsNorm s (fun m => ∑ n, (nativeMatI hl h m n : ℂ) * ξ n) ≤
      4 * C_I_nat * τ⁻¹ * hsNorm s ξ :=
    (mul_le_mul hcτ_sub (hInat h ξ) (hsNorm_nonneg s _) (by positivity)).trans_eq (by ring)
  have hp2 : cτ * hsNorm s (fun m => ∑ n, ((I_disc m n - nativeMatI hl h m n : ℝ) : ℂ) * ξ n) ≤
      C_q * ((h : ℝ) + 1) ^ (4 * s + 19) * coarseMeshDiam hl hJ * hsNorm s ξ := by
    have hbd := op_hsNorm_le_of_entry_bound s h (fun m n => ((I_disc m n - nativeMatI hl h m n : ℝ) : ℂ))
      (B := C_q * ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ)
      (mul_nonneg (mul_nonneg hCq_nn (by positivity)) (coarseMeshDiam_nonneg hl hJ))
      (fun m n => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hdisc_sub m n) ξ
    refine (mul_le_of_le_one_left (hsNorm_nonneg s _) hcτ_le1).trans (hbd.trans_eq ?_)
    rw [show 4 * s + 19 = 11 + (4 * s + 8) by omega, pow_add]; ring
  have h1 : 4 * C_I_nat * τ⁻¹ * hsNorm s ξ + C_q * ((h : ℝ) + 1) ^ (4 * s + 19) * coarseMeshDiam hl hJ * hsNorm s ξ ≤
      C_I * (τ⁻¹ + ((h : ℝ) + 1) ^ (4 * s + 19) * coarseMeshDiam hl hJ) * hsNorm s ξ := by
    have ht1 : 0 ≤ τ⁻¹ * hsNorm s ξ := mul_nonneg (by positivity) (hsNorm_nonneg s ξ)
    have ht2 : 0 ≤ ((h : ℝ) + 1) ^ (4 * s + 19) * coarseMeshDiam hl hJ * hsNorm s ξ :=
      mul_nonneg (mul_nonneg (by positivity) (coarseMeshDiam_nonneg hl hJ)) (hsNorm_nonneg s ξ)
    dsimp only [C_I]; nlinarith
  linarith [hp1, hp2, h1]

/-- Elementary 5-factor product telescoping bound. -/
private theorem abs_prod5_sub_prod5_le (A B M : Fin 5 → ℝ)
    (hA : ∀ k, |A k| ≤ M k) (hB : ∀ k, |B k| ≤ M k) :
    |(∏ k : Fin 5, A k) - (∏ k : Fin 5, B k)| ≤
      ∑ k : Fin 5, |A k - B k| * ∏ j ∈ Finset.univ.erase k, M j := by
  have hM_nn : ∀ k, 0 ≤ M k := fun k => (abs_nonneg (A k)).trans (hA k)
  simp only [Fin.prod_univ_five, Fin.sum_univ_five]
  have htel : A 0 * A 1 * A 2 * A 3 * A 4 - B 0 * B 1 * B 2 * B 3 * B 4 =
      (A 0 - B 0) * A 1 * A 2 * A 3 * A 4 +
      B 0 * (A 1 - B 1) * A 2 * A 3 * A 4 +
      B 0 * B 1 * (A 2 - B 2) * A 3 * A 4 +
      B 0 * B 1 * B 2 * (A 3 - B 3) * A 4 +
      B 0 * B 1 * B 2 * B 3 * (A 4 - B 4) := by ring
  rw [htel]
  have htri5 : ∀ u₁ u₂ u₃ u₄ u₅ : ℝ, |u₁ + u₂ + u₃ + u₄ + u₅| ≤ |u₁| + |u₂| + |u₃| + |u₄| + |u₅| :=
    fun u₁ u₂ u₃ u₄ u₅ => (abs_add_le _ _).trans
      (by linarith [abs_add_le (u₁ + u₂ + u₃) u₄, abs_add_le (u₁ + u₂) u₃, abs_add_le u₁ u₂])
  refine (htri5 _ _ _ _ _).trans ?_
  have he0 : ∏ j ∈ Finset.univ.erase (0 : Fin 5), M j = M 1 * M 2 * M 3 * M 4 := by
    have : (Finset.univ.erase (0 : Fin 5)) = {1, 2, 3, 4} := by decide
    rw [this]; simp [mul_assoc]
  have he1 : ∏ j ∈ Finset.univ.erase (1 : Fin 5), M j = M 0 * M 2 * M 3 * M 4 := by
    have : (Finset.univ.erase (1 : Fin 5)) = {0, 2, 3, 4} := by decide
    rw [this]; simp [mul_assoc]
  have he2 : ∏ j ∈ Finset.univ.erase (2 : Fin 5), M j = M 0 * M 1 * M 3 * M 4 := by
    have : (Finset.univ.erase (2 : Fin 5)) = {0, 1, 3, 4} := by decide
    rw [this]; simp [mul_assoc]
  have he3 : ∏ j ∈ Finset.univ.erase (3 : Fin 5), M j = M 0 * M 1 * M 2 * M 4 := by
    have : (Finset.univ.erase (3 : Fin 5)) = {0, 1, 2, 4} := by decide
    rw [this]; simp [mul_assoc]
  have he4 : ∏ j ∈ Finset.univ.erase (4 : Fin 5), M j = M 0 * M 1 * M 2 * M 3 := by
    have : (Finset.univ.erase (4 : Fin 5)) = {0, 1, 2, 3} := by decide
    rw [this]; simp [mul_assoc]
  rw [he0, he1, he2, he3, he4]
  have hmul5 : ∀ a b c d e a' b' c' d' e' : ℝ,
      |a| ≤ a' → |b| ≤ b' → |c| ≤ c' → |d| ≤ d' → |e| ≤ e' →
      |a * b * c * d * e| ≤ a' * b' * c' * d' * e' := fun a b c d e a' b' c' d' e' ha hb hc hd he => by
    have ha' : 0 ≤ a' := (abs_nonneg a).trans ha
    have hb' : 0 ≤ b' := (abs_nonneg b).trans hb
    have hc' : 0 ≤ c' := (abs_nonneg c).trans hc
    have hd' : 0 ≤ d' := (abs_nonneg d).trans hd
    simp only [abs_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul ha hb (abs_nonneg _) ha') hc (abs_nonneg _)
      (mul_nonneg ha' hb')) hd (abs_nonneg _) (mul_nonneg (mul_nonneg ha' hb') hc')) he (abs_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg ha' hb') hc') hd')
  have h0 : |(A 0 - B 0) * A 1 * A 2 * A 3 * A 4| ≤ |A 0 - B 0| * (M 1 * M 2 * M 3 * M 4) :=
    (hmul5 _ _ _ _ _ _ _ _ _ _ le_rfl (hA 1) (hA 2) (hA 3) (hA 4)).trans_eq (by ring)
  have h1 : |B 0 * (A 1 - B 1) * A 2 * A 3 * A 4| ≤ |A 1 - B 1| * (M 0 * M 2 * M 3 * M 4) :=
    (hmul5 _ _ _ _ _ _ _ _ _ _ (hB 0) le_rfl (hA 2) (hA 3) (hA 4)).trans_eq (by ring)
  have h2 : |B 0 * B 1 * (A 2 - B 2) * A 3 * A 4| ≤ |A 2 - B 2| * (M 0 * M 1 * M 3 * M 4) :=
    (hmul5 _ _ _ _ _ _ _ _ _ _ (hB 0) (hB 1) le_rfl (hA 3) (hA 4)).trans_eq (by ring)
  have h3 : |B 0 * B 1 * B 2 * (A 3 - B 3) * A 4| ≤ |A 3 - B 3| * (M 0 * M 1 * M 2 * M 4) :=
    (hmul5 _ _ _ _ _ _ _ _ _ _ (hB 0) (hB 1) (hB 2) le_rfl (hA 4)).trans_eq (by ring)
  have h4 : |B 0 * B 1 * B 2 * B 3 * (A 4 - B 4)| ≤ |A 4 - B 4| * (M 0 * M 1 * M 2 * M 3) :=
    (hmul5 _ _ _ _ _ _ _ _ _ _ (hB 0) (hB 1) (hB 2) (hB 3) le_rfl).trans_eq (by ring)
  linarith

/-- Elementary bound `|pmCellCoeff hl hJ₀ τ b α r m| ≤ B_q^2 * (r + 1)^2 * (m + 1)^2 * J₀⁻¹`. -/
theorem pmCellCoeff_abs_le {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) {τ b : ℝ}
    (hτ : 0 ≤ τ) (hb : 0 < b) (α : Fin J₀) (r m : ℕ) :
    |pmCellCoeff hl hJ₀ τ b α r m| ≤
      2 * (qHermiteConst lam) ^ 2 * ((r : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ := by
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hJ₀pos : (0 : ℝ) < J₀ := Nat.cast_pos.mpr hJ₀
  unfold pmCellCoeff
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Finset.range (r + m + 1),
        |tripleQH hl r m k * (poissonMehlerEigen τ b k - Real.exp (-τ)) * (J₀ : ℝ)⁻¹ *
          cellProbAvg hl hJ₀ α (orthoQHermite lam k)|
      ≤ ∑ _k ∈ Finset.range (r + m + 1),
          (2 * (qHermiteConst lam) ^ 2 * ((r : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) * (J₀ : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkle : k ≤ r + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hkprod : ((k : ℝ) + 1) ≤ ((r : ℝ) + 1) * ((m : ℝ) + 1) := by
          have h1 : (k : ℝ) ≤ (r : ℝ) + (m : ℝ) := by exact_mod_cast hkle
          nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) m]
        have hpm : |poissonMehlerEigen τ b k - Real.exp (-τ)| ≤ 2 := by
          have h1 : 0 ≤ poissonMehlerEigen τ b k := by
            unfold poissonMehlerEigen; exact tsum_nonneg fun n => mul_nonneg (poissonWeight_nonneg hτ n) (Real.exp_pos _).le
          have h2 : poissonMehlerEigen τ b k ≤ 1 := by
            unfold poissonMehlerEigen
            have hle : ∀ n : ℕ, poissonWeight τ n * Real.exp (-(n : ℝ) * b * (k : ℝ)) ≤ poissonWeight τ n := fun n =>
              mul_le_of_le_one_right (poissonWeight_nonneg hτ n) (Real.exp_le_one_iff.mpr (by
                have hnb : (0 : ℝ) ≤ (n : ℝ) * b := mul_nonneg (Nat.cast_nonneg n) hb.le
                nlinarith [Nat.cast_nonneg (α := ℝ) k]))
            have hs : Summable (fun n : ℕ => poissonWeight τ n * Real.exp (-(n : ℝ) * b * (k : ℝ))) :=
              (poissonWeight_summable τ).of_nonneg_of_le (fun n => mul_nonneg (poissonWeight_nonneg hτ n) (Real.exp_pos _).le) hle
            exact (hs.tsum_le_tsum hle (poissonWeight_summable τ)).trans_eq (poissonWeight_tsum τ)
          have h3 : 0 ≤ Real.exp (-τ) := (Real.exp_pos _).le
          have h4 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          rw [abs_le]; constructor <;> linarith
        have havg : |cellProbAvg hl hJ₀ α (orthoQHermite lam k)| ≤ qHermiteConst lam * ((k : ℝ) + 1) :=
          cellProbAvg_abs_le hl hJ₀ α (by positivity) (orthoQHermite_continuous lam k).aestronglyMeasurable
            fun x hx => orthoQHermite_abs_le hl k (coarseCellSet_subset_Icc hl hJ₀ α hx)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hJ₀pos)]
        calc |tripleQH hl r m k| * |poissonMehlerEigen τ b k - Real.exp (-τ)| * (J₀ : ℝ)⁻¹ * |_|
            ≤ (qHermiteConst lam * ((r : ℝ) + 1)) * 2 * (J₀ : ℝ)⁻¹ * (qHermiteConst lam * (((r : ℝ) + 1) * ((m : ℝ) + 1))) := by
              have htr := tripleQH_abs_le hl r m k
              have hav' := havg.trans (mul_le_mul_of_nonneg_left hkprod hBq.le)
              gcongr
          _ = 2 * (qHermiteConst lam) ^ 2 * ((r : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) * (J₀ : ℝ)⁻¹ := by ring
    _ = ((r + m + 1 : ℕ) : ℝ) * (2 * (qHermiteConst lam) ^ 2 * ((r : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) * (J₀ : ℝ)⁻¹) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (((r : ℝ) + 1) * ((m : ℝ) + 1)) * (2 * (qHermiteConst lam) ^ 2 * ((r : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) * (J₀ : ℝ)⁻¹) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) m]
    _ = 2 * (qHermiteConst lam) ^ 2 * ((r : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ := by ring

/-- Elementary bound `|pmPairKernel hl hJ₀ τ b α l m n| ≤ 2 * B_q^3 * (l+1)^3 * (m+1)^4 * (n+1)^3 * J₀⁻¹`. -/
theorem pmPairKernel_abs_le {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) {τ b : ℝ}
    (hτ : 0 ≤ τ) (hb : 0 < b) (α : Fin J₀) (l m n : ℕ) :
    |pmPairKernel hl hJ₀ τ b α l m n| ≤
      2 * (qHermiteConst lam) ^ 3 * ((l : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 4 * ((n : ℝ) + 1) ^ 3 * (J₀ : ℝ)⁻¹ := by
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hJ₀pos : (0 : ℝ) < J₀ := Nat.cast_pos.mpr hJ₀
  unfold pmPairKernel
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ r ∈ Finset.range (m + n + 1), |tripleQH hl m n r * pmCellCoeff hl hJ₀ τ b α l r|
      ≤ ∑ _r ∈ Finset.range (m + n + 1),
          (2 * (qHermiteConst lam) ^ 3 * ((l : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrle : r ≤ m + n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hrprod : ((r : ℝ) + 1) ≤ ((m : ℝ) + 1) * ((n : ℝ) + 1) := by
          have h1 : (r : ℝ) ≤ (m : ℝ) + (n : ℝ) := by exact_mod_cast hrle
          nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
        have hr2 : ((r : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hrprod 2
        rw [abs_mul]
        calc |tripleQH hl m n r| * |pmCellCoeff hl hJ₀ τ b α l r|
            ≤ (qHermiteConst lam * ((m : ℝ) + 1)) *
                (2 * (qHermiteConst lam) ^ 2 * ((l : ℝ) + 1) ^ 3 * (((m : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) * (J₀ : ℝ)⁻¹) := by
              have h1 := tripleQH_abs_le hl m n r
              have h2 : |pmCellCoeff hl hJ₀ τ b α l r| ≤
                  2 * (qHermiteConst lam) ^ 2 * ((l : ℝ) + 1) ^ 3 * (((m : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) * (J₀ : ℝ)⁻¹ :=
                (pmCellCoeff_abs_le hl hJ₀ hτ hb α l r).trans (by gcongr)
              exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = 2 * (qHermiteConst lam) ^ 3 * ((l : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ := by ring
    _ = ((m + n + 1 : ℕ) : ℝ) * (2 * (qHermiteConst lam) ^ 3 * ((l : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (((m : ℝ) + 1) * ((n : ℝ) + 1)) * (2 * (qHermiteConst lam) ^ 3 * ((l : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
    _ = 2 * (qHermiteConst lam) ^ 3 * ((l : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 4 * ((n : ℝ) + 1) ^ 3 * (J₀ : ℝ)⁻¹ := by ring

/-- Complex scalar multiplication on `hsNorm`. -/
theorem hsNorm_smul_complex (s : ℕ) {h : ℕ} (c : ℂ) (u : HeadIdx4 h → ℂ) :
    hsNorm s (fun m => c * u m) = ‖c‖ * hsNorm s u := by
  unfold hsNorm hsNormSq
  have h1 : (∑ m : HeadIdx4 h, stdWeight s m.val ^ 2 * ‖c * u m‖ ^ 2) =
      ‖c‖ ^ 2 * ∑ m : HeadIdx4 h, stdWeight s m.val ^ 2 * ‖u m‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [norm_mul, mul_pow]; ring
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Finite-sum triangle inequality for `hsNorm`. -/
theorem hsNorm_sum_le {ι : Type*} (s : ℕ) {h : ℕ} (S : Finset ι) (f : ι → HeadIdx4 h → ℂ) :
    hsNorm s (fun m => ∑ x ∈ S, f x m) ≤ ∑ x ∈ S, hsNorm s (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : hsNorm s (fun _ : HeadIdx4 h => (0 : ℂ)) = 0 := by
      unfold hsNorm hsNormSq; simp
    exact hz.le
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hsNorm_add_le s (f a) (fun m => ∑ x ∈ S, f x m)).trans (add_le_add le_rfl ih)

/-- Countable-sum (`tsum`) triangle inequality for `hsNorm` on finite `HeadIdx4 h`. -/
theorem hsNorm_tsum_le {ι : Type*} (s : ℕ) {h : ℕ} (f : ι → HeadIdx4 h → ℂ) (B : ι → ℝ)
    (hf_sum : ∀ m : HeadIdx4 h, Summable (fun x => f x m))
    (hB_sum : Summable B)
    (hB_nn : ∀ x, 0 ≤ B x)
    (hf_le : ∀ x, hsNorm s (f x) ≤ B x) :
    hsNorm s (fun m => ∑' x, f x m) ≤ ∑' x, B x := by
  have hcont : Continuous (fun v : HeadIdx4 h → ℂ => hsNorm s v) := by
    unfold hsNorm hsNormSq
    exact Real.continuous_sqrt.comp (continuous_finset_sum _ fun m _ =>
      continuous_const.mul ((continuous_norm.comp (continuous_apply m)).pow 2))
  have htend : Filter.Tendsto (fun F : Finset ι => fun m : HeadIdx4 h => ∑ x ∈ F, f x m)
      Filter.atTop (nhds (fun m : HeadIdx4 h => ∑' x, f x m)) :=
    tendsto_pi_nhds.mpr fun m => (hf_sum m).hasSum
  have htend_norm : Filter.Tendsto (fun F : Finset ι => hsNorm s (fun m => ∑ x ∈ F, f x m))
      Filter.atTop (nhds (hsNorm s (fun m => ∑' x, f x m))) :=
    (hcont.tendsto _).comp htend
  refine le_of_tendsto htend_norm (Filter.Eventually.of_forall fun F => ?_)
  exact (hsNorm_sum_le s F f).trans
    ((Finset.sum_le_sum fun x _ => hf_le x).trans (hB_sum.sum_le_tsum F fun x _ => hB_nn x))

/-- Top-level helper for `fiveVar_wtPM_hs_op_le`: exact fine-grid sum expansion into the Chebyshev-`q`-Hermite `tsum`,
factored out of `fiveVar_wtPM_hs_op_le` to keep `whnf` local context tiny and fast. -/
private theorem fiveVar_fineSum_eq_tsum {lam : ℝ} (hl : 0 < lam)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ}
    (σ : Equiv.Perm (Fin 4)) (i_out : Fin 4) {h : ℕ}
    (α : Fin 5 → Fin J₀) (m n : HeadIdx4 h) :
    let slotM : Fin 4 → Fin 5 := fun i => i.castSucc
    let slotN : Fin 4 → Fin 5 := fun j => if j = σ i_out then (4 : Fin 5) else (σ.symm j).castSucc
    let wt := wtPM_pos hl hJ₀ hJ τ b
    let cG4 := nativeG4_chebRep hl
    let box (l : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (l i + 1)
    let facDisc (r r' : Fin 4 → ℕ) (k : Fin 5) : ℝ :=
      if hk : k.val < 4 then
        let i : Fin 4 := ⟨k.val, hk⟩
        if i = i_out then
          ∑ a : Fin J, wt (α k, a) * orthoQHermite lam (r i) (newCellRep hl hJ a) *
            orthoQHermite lam (m.val i) (newCellRep hl hJ a)
        else
          ∑ a : Fin J, wt (α k, a) * orthoQHermite lam (r i) (newCellRep hl hJ a) *
            orthoQHermite lam (r' (σ i)) (newCellRep hl hJ a) *
            orthoQHermite lam (m.val i) (newCellRep hl hJ a) *
            orthoQHermite lam (n.val (σ i)) (newCellRep hl hJ a)
      else
        ∑ a : Fin J, wt (α 4, a) * orthoQHermite lam (r' (σ i_out)) (newCellRep hl hJ a) *
          orthoQHermite lam (n.val (σ i_out)) (newCellRep hl hJ a)
    (∑ a : Fin 5 → Fin J,
      fullDressedBasis4 lam m.val (newCellRep hl hJ (a (slotM 0))) (newCellRep hl hJ (a (slotM 1)))
        (newCellRep hl hJ (a (slotM 2))) (newCellRep hl hJ (a (slotM 3))) *
      fullDressedBasis4 lam n.val (newCellRep hl hJ (a (slotN 0))) (newCellRep hl hJ (a (slotN 1)))
        (newCellRep hl hJ (a (slotN 2))) (newCellRep hl hJ (a (slotN 3))) *
      ∏ k : Fin 5, wt (α k, a k)) =
    ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ),
      cG4.coeff p.1 * cG4.coeff p.2 *
        ∑ r ∈ box p.1, ∑ r' ∈ box p.2,
          (∏ i : Fin 4, chebToQHCoeff hl (p.1 i) (r i)) *
          (∏ j : Fin 4, chebToQHCoeff hl (p.2 j) (r' j)) *
          ∏ k : Fin 5, facDisc r r' k := by
  intro slotM slotN wt cG4 box facDisc
  have hR : 1 < chebR lam := chebR_gt_one hl
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  let termA (a : Fin 5 → Fin J) (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    (cG4.coeff p.1 * ∏ i : Fin 4, (T ℝ (p.1 i : ℤ)).eval (newCellRep hl hJ (a (slotM i)) / bohrRawRadius lam)) *
    (cG4.coeff p.2 * ∏ j : Fin 4, (T ℝ (p.2 j : ℤ)).eval (newCellRep hl hJ (a (slotN j)) / bohrRawRadius lam)) *
    (orthoBasis4 lam m.val (fun i => newCellRep hl hJ (a (slotM i))) *
     orthoBasis4 lam n.val (fun j => newCellRep hl hJ (a (slotN j))) *
     ∏ k : Fin 5, wt (α k, a k))
  have hnorm_sum : ∀ (f : Fin 4 → Fin J),
      Summable (fun l : Fin 4 → ℕ =>
        ‖cG4.coeff l * ∏ i : Fin 4, (T ℝ (l i : ℤ)).eval (newCellRep hl hJ (f i) / bohrRawRadius lam)‖) := by
    intro f
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_) cG4.summable_weighted
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    have hT : (∏ i : Fin 4, |(T ℝ (l i : ℤ)).eval (newCellRep hl hJ (f i) / bohrRawRadius lam)|) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
        abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact newCellRep_mem hl hJ _)
    have hR1 : 1 ≤ chebR lam ^ (∑ i : Fin 4, l i) := one_le_pow₀ hR.le
    calc |cG4.coeff l| * _ ≤ |cG4.coeff l| * 1 := mul_le_mul_of_nonneg_left hT (abs_nonneg _)
      _ ≤ |cG4.coeff l| * chebR lam ^ (∑ i : Fin 4, l i) := mul_le_mul_of_nonneg_left hR1 (abs_nonneg _)
  have htermA_sum : ∀ a : Fin 5 → Fin J, Summable (termA a) := fun a => by
    have hprod : Summable (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
        ‖(cG4.coeff p.1 * ∏ i : Fin 4, (T ℝ (p.1 i : ℤ)).eval (newCellRep hl hJ (a (slotM i)) / bohrRawRadius lam)) *
         (cG4.coeff p.2 * ∏ j : Fin 4, (T ℝ (p.2 j : ℤ)).eval (newCellRep hl hJ (a (slotN j)) / bohrRawRadius lam))‖) := by
      simpa only [norm_mul] using
        (hnorm_sum (fun i => a (slotM i))).mul_of_nonneg (hnorm_sum (fun j => a (slotN j)))
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    exact (Summable.of_norm hprod).mul_right _
  have hpt_a : ∀ a : Fin 5 → Fin J,
      fullDressedBasis4 lam m.val (newCellRep hl hJ (a (slotM 0))) (newCellRep hl hJ (a (slotM 1)))
        (newCellRep hl hJ (a (slotM 2))) (newCellRep hl hJ (a (slotM 3))) *
      fullDressedBasis4 lam n.val (newCellRep hl hJ (a (slotN 0))) (newCellRep hl hJ (a (slotN 1)))
        (newCellRep hl hJ (a (slotN 2))) (newCellRep hl hJ (a (slotN 3))) *
      ∏ k : Fin 5, wt (α k, a k) = ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ), termA a p := by
    intro a
    unfold fullDressedBasis4
    have hG1 := cG4.eq_eval (fun i => newCellRep hl hJ (a (slotM i))) (fun i => newCellRep_mem hl hJ _)
    have hG2 := cG4.eq_eval (fun j => newCellRep hl hJ (a (slotN j))) (fun j => newCellRep_mem hl hJ _)
    have hvecM : ![newCellRep hl hJ (a (slotM 0)), newCellRep hl hJ (a (slotM 1)),
        newCellRep hl hJ (a (slotM 2)), newCellRep hl hJ (a (slotM 3))] = fun i => newCellRep hl hJ (a (slotM i)) := by
      funext i; fin_cases i <;> rfl
    have hvecN : ![newCellRep hl hJ (a (slotN 0)), newCellRep hl hJ (a (slotN 1)),
        newCellRep hl hJ (a (slotN 2)), newCellRep hl hJ (a (slotN 3))] = fun j => newCellRep hl hJ (a (slotN j)) := by
      funext j; fin_cases j <;> rfl
    rw [hvecM, hvecN]
    have hmul_tsum := (tsum_mul_tsum_of_summable_norm (hnorm_sum (fun i => a (slotM i)))
      (hnorm_sum (fun j => a (slotN j)))).symm
    dsimp only [termA]
    rw [tsum_mul_right, hmul_tsum, ← hG1, ← hG2]; ring
  simp_rw [hpt_a]
  rw [← Summable.tsum_finsetSum (fun a _ => htermA_sum a)]
  refine tsum_congr fun ⟨l, l'⟩ => ?_
  dsimp only [termA]
  have hexp_a : ∀ a : Fin 5 → Fin J,
      (cG4.coeff l * ∏ i : Fin 4, (T ℝ (l i : ℤ)).eval (newCellRep hl hJ (a (slotM i)) / bohrRawRadius lam)) *
      (cG4.coeff l' * ∏ j : Fin 4, (T ℝ (l' j : ℤ)).eval (newCellRep hl hJ (a (slotN j)) / bohrRawRadius lam)) *
      (orthoBasis4 lam m.val (fun i => newCellRep hl hJ (a (slotM i))) *
       orthoBasis4 lam n.val (fun j => newCellRep hl hJ (a (slotN j))) *
       ∏ k : Fin 5, wt (α k, a k)) =
      cG4.coeff l * cG4.coeff l' *
        ∑ r ∈ box l, ∑ r' ∈ box l',
          (∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) *
          (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) *
          ∏ k : Fin 5,
            (if hk : k.val < 4 then
              let i : Fin 4 := ⟨k.val, hk⟩
              if i = i_out then
                wt (α k, a k) * orthoQHermite lam (r i) (newCellRep hl hJ (a k)) *
                  orthoQHermite lam (m.val i) (newCellRep hl hJ (a k))
              else
                wt (α k, a k) * orthoQHermite lam (r i) (newCellRep hl hJ (a k)) *
                  orthoQHermite lam (r' (σ i)) (newCellRep hl hJ (a k)) *
                  orthoQHermite lam (m.val i) (newCellRep hl hJ (a k)) *
                  orthoQHermite lam (n.val (σ i)) (newCellRep hl hJ (a k))
            else
              wt (α 4, a 4) * orthoQHermite lam (r' (σ i_out)) (newCellRep hl hJ (a 4)) *
                orthoQHermite lam (n.val (σ i_out)) (newCellRep hl hJ (a 4))) := by
    intro a
    have hTM : (∏ i : Fin 4, (T ℝ (l i : ℤ)).eval (newCellRep hl hJ (a (slotM i)) / bohrRawRadius lam)) =
        ∑ r ∈ box l, (∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) *
          ∏ i : Fin 4, orthoQHermite lam (r i) (newCellRep hl hJ (a (slotM i))) := by
      have h1 : ∀ i : Fin 4, (T ℝ (l i : ℤ)).eval (newCellRep hl hJ (a (slotM i)) / bohrRawRadius lam) =
          ∑ ri ∈ Finset.range (l i + 1), chebToQHCoeff hl (l i) ri * orthoQHermite lam ri (newCellRep hl hJ (a (slotM i))) :=
        fun i => chebT_eq_sum_orthoQHermite hl (l i) (newCellRep_mem hl hJ _)
      simp_rw [h1, Finset.prod_univ_sum]
      dsimp only [box]; refine Finset.sum_congr rfl fun r _ => Finset.prod_mul_distrib
    have hTN : (∏ j : Fin 4, (T ℝ (l' j : ℤ)).eval (newCellRep hl hJ (a (slotN j)) / bohrRawRadius lam)) =
        ∑ r' ∈ box l', (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) *
          ∏ j : Fin 4, orthoQHermite lam (r' j) (newCellRep hl hJ (a (slotN j))) := by
      have h1 : ∀ j : Fin 4, (T ℝ (l' j : ℤ)).eval (newCellRep hl hJ (a (slotN j)) / bohrRawRadius lam) =
          ∑ rj ∈ Finset.range (l' j + 1), chebToQHCoeff hl (l' j) rj * orthoQHermite lam rj (newCellRep hl hJ (a (slotN j))) :=
        fun j => chebT_eq_sum_orthoQHermite hl (l' j) (newCellRep_mem hl hJ _)
      simp_rw [h1, Finset.prod_univ_sum]
      dsimp only [box]; refine Finset.sum_congr rfl fun r' _ => Finset.prod_mul_distrib
    rw [hTM, hTN]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
    have h5prod : (∏ k : Fin 5,
          (if hk : k.val < 4 then
            let i : Fin 4 := ⟨k.val, hk⟩
            if i = i_out then
              wt (α k, a k) * orthoQHermite lam (r i) (newCellRep hl hJ (a k)) *
                orthoQHermite lam (m.val i) (newCellRep hl hJ (a k))
            else
              wt (α k, a k) * orthoQHermite lam (r i) (newCellRep hl hJ (a k)) *
                orthoQHermite lam (r' (σ i)) (newCellRep hl hJ (a k)) *
                orthoQHermite lam (m.val i) (newCellRep hl hJ (a k)) *
                orthoQHermite lam (n.val (σ i)) (newCellRep hl hJ (a k))
          else
            wt (α 4, a 4) * orthoQHermite lam (r' (σ i_out)) (newCellRep hl hJ (a 4)) *
              orthoQHermite lam (n.val (σ i_out)) (newCellRep hl hJ (a 4)))) =
        (∏ i : Fin 4, orthoQHermite lam (r i) (newCellRep hl hJ (a (slotM i)))) *
        (∏ j : Fin 4, orthoQHermite lam (r' j) (newCellRep hl hJ (a (slotN j)))) *
        orthoBasis4 lam m.val (fun i => newCellRep hl hJ (a (slotM i))) *
        orthoBasis4 lam n.val (fun j => newCellRep hl hJ (a (slotN j))) *
        (∏ k : Fin 5, wt (α k, a k)) := by
      rw [Fin.prod_univ_castSucc (n := 4), Fin.prod_univ_castSucc (n := 4)]
      have hlast4 : (Fin.last 4 : Fin 5) = 4 := rfl
      have h4 : (if hk : (Fin.last 4 : Fin 5).val < 4 then
            let i : Fin 4 := ⟨(Fin.last 4 : Fin 5).val, hk⟩
            if i = i_out then
              wt (α (Fin.last 4), a (Fin.last 4)) * orthoQHermite lam (r i) (newCellRep hl hJ (a (Fin.last 4))) *
                orthoQHermite lam (m.val i) (newCellRep hl hJ (a (Fin.last 4)))
            else
              wt (α (Fin.last 4), a (Fin.last 4)) * orthoQHermite lam (r i) (newCellRep hl hJ (a (Fin.last 4))) *
                orthoQHermite lam (r' (σ i)) (newCellRep hl hJ (a (Fin.last 4))) *
                orthoQHermite lam (m.val i) (newCellRep hl hJ (a (Fin.last 4))) *
                orthoQHermite lam (n.val (σ i)) (newCellRep hl hJ (a (Fin.last 4)))
          else
            wt (α 4, a 4) * orthoQHermite lam (r' (σ i_out)) (newCellRep hl hJ (a 4)) *
              orthoQHermite lam (n.val (σ i_out)) (newCellRep hl hJ (a 4))) =
          wt (α 4, a 4) * orthoQHermite lam (r' (σ i_out)) (newCellRep hl hJ (a 4)) *
            orthoQHermite lam (n.val (σ i_out)) (newCellRep hl hJ (a 4)) := dif_neg (by simp)
      rw [h4, hlast4]
      have h03 : (∏ i : Fin 4,
            if hk : (i.castSucc : Fin 5).val < 4 then
              let i' : Fin 4 := ⟨(i.castSucc : Fin 5).val, hk⟩
              if i' = i_out then
                wt (α i.castSucc, a i.castSucc) * orthoQHermite lam (r i') (newCellRep hl hJ (a i.castSucc)) *
                  orthoQHermite lam (m.val i') (newCellRep hl hJ (a i.castSucc))
              else
                wt (α i.castSucc, a i.castSucc) * orthoQHermite lam (r i') (newCellRep hl hJ (a i.castSucc)) *
                  orthoQHermite lam (r' (σ i')) (newCellRep hl hJ (a i.castSucc)) *
                  orthoQHermite lam (m.val i') (newCellRep hl hJ (a i.castSucc)) *
                  orthoQHermite lam (n.val (σ i')) (newCellRep hl hJ (a i.castSucc))
            else
              wt (α 4, a 4) * orthoQHermite lam (r' (σ i_out)) (newCellRep hl hJ (a 4)) *
                orthoQHermite lam (n.val (σ i_out)) (newCellRep hl hJ (a 4))) =
          (∏ i : Fin 4, wt (α i.castSucc, a i.castSucc)) *
          (∏ i : Fin 4, orthoQHermite lam (r i) (newCellRep hl hJ (a (slotM i)))) *
          (∏ i : Fin 4, orthoQHermite lam (m.val i) (newCellRep hl hJ (a (slotM i)))) *
          (∏ i ∈ Finset.univ.erase i_out, orthoQHermite lam (r' (σ i)) (newCellRep hl hJ (a (slotN (σ i))))) *
          (∏ i ∈ Finset.univ.erase i_out, orthoQHermite lam (n.val (σ i)) (newCellRep hl hJ (a (slotN (σ i))))) := by
        have hpt : ∀ i : Fin 4,
            (if hk : (i.castSucc : Fin 5).val < 4 then
              let i' : Fin 4 := ⟨(i.castSucc : Fin 5).val, hk⟩
              if i' = i_out then
                wt (α i.castSucc, a i.castSucc) * orthoQHermite lam (r i') (newCellRep hl hJ (a i.castSucc)) *
                  orthoQHermite lam (m.val i') (newCellRep hl hJ (a i.castSucc))
              else
                wt (α i.castSucc, a i.castSucc) * orthoQHermite lam (r i') (newCellRep hl hJ (a i.castSucc)) *
                  orthoQHermite lam (r' (σ i')) (newCellRep hl hJ (a i.castSucc)) *
                  orthoQHermite lam (m.val i') (newCellRep hl hJ (a i.castSucc)) *
                  orthoQHermite lam (n.val (σ i')) (newCellRep hl hJ (a i.castSucc))
            else
              wt (α 4, a 4) * orthoQHermite lam (r' (σ i_out)) (newCellRep hl hJ (a 4)) *
                orthoQHermite lam (n.val (σ i_out)) (newCellRep hl hJ (a 4))) =
            (wt (α i.castSucc, a i.castSucc) * orthoQHermite lam (r i) (newCellRep hl hJ (a (slotM i))) *
              orthoQHermite lam (m.val i) (newCellRep hl hJ (a (slotM i)))) *
            (if i = i_out then 1 else
              orthoQHermite lam (r' (σ i)) (newCellRep hl hJ (a (slotN (σ i)))) *
              orthoQHermite lam (n.val (σ i)) (newCellRep hl hJ (a (slotN (σ i))))) := by
          intro i
          have hlt : (i.castSucc : Fin 5).val < 4 := i.isLt
          rw [dif_pos hlt]
          dsimp only
          have hfin : (⟨(i.castSucc : Fin 5).val, hlt⟩ : Fin 4) = i := Fin.ext rfl
          rw [hfin]
          have hslotM : slotM i = i.castSucc := rfl
          split_ifs with hi
          · rw [hslotM]; ring
          · have hne : σ i ≠ σ i_out := fun h => hi (σ.injective h)
            have hslotN : slotN (σ i) = i.castSucc := by dsimp only [slotN]; rw [if_neg hne, Equiv.symm_apply_apply]
            rw [hslotM, hslotN]; ring
        simp_rw [hpt, Finset.prod_mul_distrib]
        have hite : (∏ i : Fin 4, if i = i_out then (1 : ℝ) else
              orthoQHermite lam (r' (σ i)) (newCellRep hl hJ (a (slotN (σ i)))) *
              orthoQHermite lam (n.val (σ i)) (newCellRep hl hJ (a (slotN (σ i))))) =
            (∏ i ∈ Finset.univ.erase i_out, orthoQHermite lam (r' (σ i)) (newCellRep hl hJ (a (slotN (σ i))))) *
            (∏ i ∈ Finset.univ.erase i_out, orthoQHermite lam (n.val (σ i)) (newCellRep hl hJ (a (slotN (σ i))))) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i_out), if_pos rfl, one_mul,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1
        rw [hite]; ring
      have hslotN_out : slotN (σ i_out) = 4 := by dsimp only [slotN]; rw [if_pos rfl]
      have hr'_full : (∏ i ∈ Finset.univ.erase i_out, orthoQHermite lam (r' (σ i)) (newCellRep hl hJ (a (slotN (σ i))))) *
          orthoQHermite lam (r' (σ i_out)) (newCellRep hl hJ (a 4)) =
          ∏ j : Fin 4, orthoQHermite lam (r' j) (newCellRep hl hJ (a (slotN j))) := by
        rw [← hslotN_out, mul_comm,
          Finset.mul_prod_erase Finset.univ (fun i : Fin 4 => orthoQHermite lam (r' (σ i)) (newCellRep hl hJ (a (slotN (σ i)))))
            (Finset.mem_univ i_out)]
        exact Equiv.prod_comp σ (fun j : Fin 4 => orthoQHermite lam (r' j) (newCellRep hl hJ (a (slotN j))))
      have hn_full : (∏ i ∈ Finset.univ.erase i_out, orthoQHermite lam (n.val (σ i)) (newCellRep hl hJ (a (slotN (σ i))))) *
          orthoQHermite lam (n.val (σ i_out)) (newCellRep hl hJ (a 4)) =
          ∏ j : Fin 4, orthoQHermite lam (n.val j) (newCellRep hl hJ (a (slotN j))) := by
        rw [← hslotN_out, mul_comm,
          Finset.mul_prod_erase Finset.univ (fun i : Fin 4 => orthoQHermite lam (n.val (σ i)) (newCellRep hl hJ (a (slotN (σ i)))))
            (Finset.mem_univ i_out)]
        exact Equiv.prod_comp σ (fun j : Fin 4 => orthoQHermite lam (n.val j) (newCellRep hl hJ (a (slotN j))))
      rw [h03]; unfold orthoBasis4
      calc _ = (∏ i : Fin 4, orthoQHermite lam (r i) (newCellRep hl hJ (a (slotM i)))) *
            ((∏ i ∈ Finset.univ.erase i_out, orthoQHermite lam (r' (σ i)) (newCellRep hl hJ (a (slotN (σ i))))) *
              orthoQHermite lam (r' (σ i_out)) (newCellRep hl hJ (a 4))) *
            (∏ i : Fin 4, orthoQHermite lam (m.val i) (newCellRep hl hJ (a (slotM i)))) *
            ((∏ i ∈ Finset.univ.erase i_out, orthoQHermite lam (n.val (σ i)) (newCellRep hl hJ (a (slotN (σ i))))) *
              orthoQHermite lam (n.val (σ i_out)) (newCellRep hl hJ (a 4))) *
            ((∏ i : Fin 4, wt (α i.castSucc, a i.castSucc)) * wt (α 4, a 4)) := by ring
        _ = _ := by rw [hr'_full, hn_full]
    rw [h5prod]; ring
  simp_rw [hexp_a]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1; refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hfac_eq : ∀ k : Fin 5, facDisc r r' k =
      ∑ a : Fin J,
        (if hk : k.val < 4 then
          let i : Fin 4 := ⟨k.val, hk⟩
          if i = i_out then
            wt (α k, a) * orthoQHermite lam (r i) (newCellRep hl hJ a) *
              orthoQHermite lam (m.val i) (newCellRep hl hJ a)
          else
            wt (α k, a) * orthoQHermite lam (r i) (newCellRep hl hJ a) *
              orthoQHermite lam (r' (σ i)) (newCellRep hl hJ a) *
              orthoQHermite lam (m.val i) (newCellRep hl hJ a) *
              orthoQHermite lam (n.val (σ i)) (newCellRep hl hJ a)
        else
          wt (α 4, a) * orthoQHermite lam (r' (σ i_out)) (newCellRep hl hJ a) *
            orthoQHermite lam (n.val (σ i_out)) (newCellRep hl hJ a)) := by
    intro k; dsimp only [facDisc]
    split_ifs <;> rfl
  simp_rw [hfac_eq, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun k _ => ?_
  split_ifs with hk hi
  · rfl
  · rfl
  · have hk4 : k = 4 := Fin.ext (by omega)
    subst hk4; rfl

private noncomputable def fiveVarFacDisc {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (τ b : ℝ) (σ : Equiv.Perm (Fin 4)) (i_out : Fin 4) {h : ℕ}
    (α : Fin 5 → Fin J₀) (r r' : Fin 4 → ℕ) (m n : HeadIdx4 h) (k : Fin 5) : ℝ :=
  if hk : k.val < 4 then
    let i : Fin 4 := ⟨k.val, hk⟩
    if i = i_out then
      ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α k, a) * orthoQHermite lam (r i) (newCellRep hl hJ a) *
        orthoQHermite lam (m.val i) (newCellRep hl hJ a)
    else
      ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α k, a) * orthoQHermite lam (r i) (newCellRep hl hJ a) *
        orthoQHermite lam (r' (σ i)) (newCellRep hl hJ a) *
        orthoQHermite lam (m.val i) (newCellRep hl hJ a) *
        orthoQHermite lam (n.val (σ i)) (newCellRep hl hJ a)
  else
    ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α 4, a) * orthoQHermite lam (r' (σ i_out)) (newCellRep hl hJ a) *
      orthoQHermite lam (n.val (σ i_out)) (newCellRep hl hJ a)

private noncomputable def fiveVarFacCont {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (τ b : ℝ) (σ : Equiv.Perm (Fin 4)) (i_out : Fin 4) {h : ℕ}
    (α : Fin 5 → Fin J₀) (r r' : Fin 4 → ℕ) (m n : HeadIdx4 h) (k : Fin 5) : ℝ :=
  if hk : k.val < 4 then
    let i : Fin 4 := ⟨k.val, hk⟩
    if i = i_out then
      pmCellCoeff hl hJ₀ τ b (α k) (r i) (m.val i)
    else
      ∑ p ∈ Finset.range (r i + r' (σ i) + 1), tripleQH hl (r i) (r' (σ i)) p *
        pmPairKernel hl hJ₀ τ b (α k) p (m.val i) (n.val (σ i))
  else
    pmCellCoeff hl hJ₀ τ b (α 4) (r' (σ i_out)) (n.val (σ i_out))

private noncomputable def fiveVarTDisc {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (τ b : ℝ) (σ : Equiv.Perm (Fin 4)) (i_out : Fin 4) {h : ℕ}
    (α : Fin 5 → Fin J₀) (m n : HeadIdx4 h) (l l' : Fin 4 → ℕ) : ℝ :=
  (nativeG4_chebRep hl).coeff l * (nativeG4_chebRep hl).coeff l' *
    ∑ r ∈ Fintype.piFinset (fun i : Fin 4 => Finset.range (l i + 1)),
      ∑ r' ∈ Fintype.piFinset (fun i : Fin 4 => Finset.range (l' i + 1)),
        (∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) *
        (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) *
        ∏ k : Fin 5, fiveVarFacDisc hl hJ₀ hJ τ b σ i_out α r r' m n k

private noncomputable def fiveVarTCont {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (τ b : ℝ) (σ : Equiv.Perm (Fin 4)) (i_out : Fin 4) {h : ℕ}
    (α : Fin 5 → Fin J₀) (m n : HeadIdx4 h) (l l' : Fin 4 → ℕ) : ℝ :=
  (nativeG4_chebRep hl).coeff l * (nativeG4_chebRep hl).coeff l' *
    ∑ r ∈ Fintype.piFinset (fun i : Fin 4 => Finset.range (l i + 1)),
      ∑ r' ∈ Fintype.piFinset (fun i : Fin 4 => Finset.range (l' i + 1)),
        (∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) *
        (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) *
        ∏ k : Fin 5, fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n k

set_option maxHeartbeats 1600000 in
private theorem fiveVar_tDisc_tCont_bounds {lam : ℝ} (hl : 0 < lam) (s : ℕ)
    (σ : Equiv.Perm (Fin 4)) (i_out : Fin 4)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ} (hτ0 : 0 ≤ τ) (hb : 0 < b)
    (h : ℕ) (α : Fin 5 → Fin J₀) (m n : HeadIdx4 h) (l l' : Fin 4 → ℕ) :
    let M_fac : ℝ := max (2 * (qHermiteConst lam) ^ 4) ((qHermiteConst lam) ^ 4) + 1
    let C_lip : ℝ := (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹
    let D_fac : ℝ := (qHermiteConst lam) ^ 3 * C_lip + 1
    let P_deg : ℕ := s + 8
    |fiveVarTDisc hl hJ₀ hJ τ b σ i_out α m n l l'| ≤
      (M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5) *
        (|(nativeG4_chebRep hl).coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg) *
        (|(nativeG4_chebRep hl).coeff l'| * ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ P_deg) ∧
    |fiveVarTCont hl hJ₀ τ b σ i_out α m n l l'| ≤
      (M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5) *
        (|(nativeG4_chebRep hl).coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg) *
        (|(nativeG4_chebRep hl).coeff l'| * ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ P_deg) ∧
    |fiveVarTDisc hl hJ₀ hJ τ b σ i_out α m n l l' - fiveVarTCont hl hJ₀ τ b σ i_out α m n l l'| ≤
      (5 * D_fac * M_fac ^ 4 * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 5) *
        (|(nativeG4_chebRep hl).coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg) *
        (|(nativeG4_chebRep hl).coeff l'| * ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ P_deg) := by
  intro M_fac C_lip D_fac P_deg
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hClip_pos : 0 < C_lip := by dsimp only [C_lip]; positivity
  have hMfac_pos : 0 < M_fac := by dsimp only [M_fac]; positivity
  have hDfac_pos : 0 < D_fac := by dsimp only [D_fac]; positivity
  have hJ₀pos : (0 : ℝ) < J₀ := Nat.cast_pos.mpr hJ₀
  let wt := wtPM_pos hl hJ₀ hJ τ b
  let box (q : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
  have hhi_m : ∀ (idx : HeadIdx4 h) (i : Fin 4), ((idx.val i : ℝ) + 1) ≤ (h : ℝ) + 1 := fun idx i => by
    have hi : idx.val i ≤ h :=
      (Finset.single_le_sum (f := fun t => idx.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property)
    exact_mod_cast Nat.add_le_add_right hi 1
  have hwt_sum_α : ∀ β : Fin J₀, (∑ a : Fin J, wt (β, a)) ≤ (J₀ : ℝ)⁻¹ :=
    fun β => wtPM_pos_sum_new_le hl hJ₀ hJ hτ0 hb β
  have hfac_M : ∀ (r r' : Fin 4 → ℕ) (k : Fin 5),
      let M_k : ℝ :=
        if hk : k.val < 4 then
          let i : Fin 4 := ⟨k.val, hk⟩
          if i = i_out then M_fac * ((r i : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹
          else M_fac * ((r i : ℝ) + 1) ^ 5 * ((r' (σ i) : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹
        else M_fac * ((r' (σ i_out) : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹
      |fiveVarFacDisc hl hJ₀ hJ τ b σ i_out α r r' m n k| ≤ M_k ∧
      |fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n k| ≤ M_k := by
    intro r r' k M_k
    have hM1 : 2 * (qHermiteConst lam) ^ 4 ≤ M_fac := by dsimp only [M_fac]; linarith [le_max_left (2 * (qHermiteConst lam) ^ 4) ((qHermiteConst lam) ^ 4)]
    have hM2 : (qHermiteConst lam) ^ 4 ≤ M_fac := by dsimp only [M_fac]; linarith [le_max_right (2 * (qHermiteConst lam) ^ 4) ((qHermiteConst lam) ^ 4)]
    have hM3 : 2 * (qHermiteConst lam) ^ 2 ≤ M_fac := by
      have hBq1 : 1 ≤ qHermiteConst lam := by
        have h1 := orthoQHermite_abs_le hl 0 (show (0 : ℝ) ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) from ⟨by linarith, by linarith⟩)
        simp only [orthoQHermite_zero, abs_one, Nat.cast_zero, zero_add, mul_one] at h1; exact h1
      have : (qHermiteConst lam) ^ 2 ≤ (qHermiteConst lam) ^ 4 := pow_le_pow_right₀ hBq1 (by omega)
      nlinarith
    have hM4 : (qHermiteConst lam) ^ 2 ≤ M_fac := by nlinarith [sq_nonneg (qHermiteConst lam)]
    dsimp only [fiveVarFacDisc, fiveVarFacCont, M_k]
    split_ifs with hk hi
    · set i : Fin 4 := ⟨k.val, hk⟩
      have hri1 : (1 : ℝ) ≤ (r i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (r i)]
      have hh1 : (1 : ℝ) ≤ (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
      constructor
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ a : Fin J, |wt (α k, a) * orthoQHermite lam (r i) (newCellRep hl hJ a) * orthoQHermite lam (m.val i) (newCellRep hl hJ a)|
            ≤ ∑ a : Fin J, wt (α k, a) * ((qHermiteConst lam) ^ 2 * ((r i : ℝ) + 1) * ((h : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun a _ => ?_
              have hwt0 : 0 ≤ wt (α k, a) := wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb _
              rw [abs_mul, abs_mul, abs_of_nonneg hwt0]
              have h1 := orthoQHermite_abs_le hl (r i) (newCellRep_mem hl hJ a)
              have h2 := (orthoQHermite_abs_le hl (m.val i) (newCellRep_mem hl hJ a)).trans
                (mul_le_mul_of_nonneg_left (hhi_m m i) hBq.le)
              calc _ ≤ wt (α k, a) * (qHermiteConst lam * ((r i : ℝ) + 1)) * (qHermiteConst lam * ((h : ℝ) + 1)) := by gcongr
                _ = _ := by ring
          _ = (∑ a : Fin J, wt (α k, a)) * ((qHermiteConst lam) ^ 2 * ((r i : ℝ) + 1) * ((h : ℝ) + 1)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (J₀ : ℝ)⁻¹ * (M_fac * ((r i : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2) := by
              have hp1 : ((r i : ℝ) + 1) ≤ ((r i : ℝ) + 1) ^ 3 := le_self_pow₀ hri1 (by omega)
              have hp2 : ((h : ℝ) + 1) ≤ ((h : ℝ) + 1) ^ 2 := le_self_pow₀ hh1 (by omega)
              have hsum_nn : 0 ≤ ∑ a : Fin J, wt (α k, a) := Finset.sum_nonneg fun _ _ => wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb _
              gcongr; exact hwt_sum_α (α k)
          _ = _ := by ring
      · refine (pmCellCoeff_abs_le hl hJ₀ hτ0 hb (α k) (r i) (m.val i)).trans ?_
        have hm2 : ((m.val i : ℝ) + 1) ^ 2 ≤ ((h : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (hhi_m m i) 2
        gcongr
    · set i : Fin 4 := ⟨k.val, hk⟩
      have hri1 : (1 : ℝ) ≤ (r i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (r i)]
      have hri'1 : (1 : ℝ) ≤ (r' (σ i) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (r' (σ i))]
      have hh1 : (1 : ℝ) ≤ (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
      constructor
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ a : Fin J, |wt (α k, a) * orthoQHermite lam (r i) (newCellRep hl hJ a) *
                orthoQHermite lam (r' (σ i)) (newCellRep hl hJ a) * orthoQHermite lam (m.val i) (newCellRep hl hJ a) *
                orthoQHermite lam (n.val (σ i)) (newCellRep hl hJ a)|
            ≤ ∑ a : Fin J, wt (α k, a) * ((qHermiteConst lam) ^ 4 * ((r i : ℝ) + 1) * ((r' (σ i) : ℝ) + 1) * ((h : ℝ) + 1) ^ 2) := by
              refine Finset.sum_le_sum fun a _ => ?_
              have hwt0 : 0 ≤ wt (α k, a) := wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb _
              simp only [abs_mul, abs_of_nonneg hwt0]
              have h1 := orthoQHermite_abs_le hl (r i) (newCellRep_mem hl hJ a)
              have h2 := orthoQHermite_abs_le hl (r' (σ i)) (newCellRep_mem hl hJ a)
              have h3 := (orthoQHermite_abs_le hl (m.val i) (newCellRep_mem hl hJ a)).trans (mul_le_mul_of_nonneg_left (hhi_m m i) hBq.le)
              have h4 := (orthoQHermite_abs_le hl (n.val (σ i)) (newCellRep_mem hl hJ a)).trans (mul_le_mul_of_nonneg_left (hhi_m n (σ i)) hBq.le)
              calc _ ≤ wt (α k, a) * (qHermiteConst lam * ((r i : ℝ) + 1)) * (qHermiteConst lam * ((r' (σ i) : ℝ) + 1)) *
                    (qHermiteConst lam * ((h : ℝ) + 1)) * (qHermiteConst lam * ((h : ℝ) + 1)) := by gcongr
                _ = _ := by ring
          _ = (∑ a : Fin J, wt (α k, a)) * ((qHermiteConst lam) ^ 4 * ((r i : ℝ) + 1) * ((r' (σ i) : ℝ) + 1) * ((h : ℝ) + 1) ^ 2) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (J₀ : ℝ)⁻¹ * (M_fac * ((r i : ℝ) + 1) ^ 5 * ((r' (σ i) : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7) := by
              have hp1 : ((r i : ℝ) + 1) ≤ ((r i : ℝ) + 1) ^ 5 := le_self_pow₀ hri1 (by omega)
              have hp2 : ((r' (σ i) : ℝ) + 1) ≤ ((r' (σ i) : ℝ) + 1) ^ 4 := le_self_pow₀ hri'1 (by omega)
              have hp3 : ((h : ℝ) + 1) ^ 2 ≤ ((h : ℝ) + 1) ^ 7 := pow_le_pow_right₀ hh1 (by omega)
              have hsum_nn : 0 ≤ ∑ a : Fin J, wt (α k, a) := Finset.sum_nonneg fun _ _ => wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb _
              gcongr; exact hwt_sum_α (α k)
          _ = _ := by ring
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ p ∈ Finset.range (r i + r' (σ i) + 1),
              |tripleQH hl (r i) (r' (σ i)) p * pmPairKernel hl hJ₀ τ b (α k) p (m.val i) (n.val (σ i))|
            ≤ ∑ _p ∈ Finset.range (r i + r' (σ i) + 1),
                (2 * (qHermiteConst lam) ^ 4 * ((r i : ℝ) + 1) ^ 4 * ((r' (σ i) : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hple : p ≤ r i + r' (σ i) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
              have hpprod : ((p : ℝ) + 1) ≤ ((r i : ℝ) + 1) * ((r' (σ i) : ℝ) + 1) := by
                have h1 : (p : ℝ) ≤ (r i : ℝ) + (r' (σ i) : ℝ) := by exact_mod_cast hple
                nlinarith [Nat.cast_nonneg (α := ℝ) (r i), Nat.cast_nonneg (α := ℝ) (r' (σ i))]
              have hp3 : ((p : ℝ) + 1) ^ 3 ≤ ((r i : ℝ) + 1) ^ 3 * ((r' (σ i) : ℝ) + 1) ^ 3 := by
                rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hpprod 3
              have hm4 : ((m.val i : ℝ) + 1) ^ 4 ≤ ((h : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) (hhi_m m i) 4
              have hn3 : ((n.val (σ i) : ℝ) + 1) ^ 3 ≤ ((h : ℝ) + 1) ^ 3 := pow_le_pow_left₀ (by positivity) (hhi_m n (σ i)) 3
              rw [abs_mul]
              calc |tripleQH hl (r i) (r' (σ i)) p| * |pmPairKernel hl hJ₀ τ b (α k) p (m.val i) (n.val (σ i))|
                  ≤ (qHermiteConst lam * ((r i : ℝ) + 1)) *
                      (2 * (qHermiteConst lam) ^ 3 * (((r i : ℝ) + 1) ^ 3 * ((r' (σ i) : ℝ) + 1) ^ 3) *
                        ((h : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 3 * (J₀ : ℝ)⁻¹) := by
                    have h1 := tripleQH_abs_le hl (r i) (r' (σ i)) p
                    have h2 : |pmPairKernel hl hJ₀ τ b (α k) p (m.val i) (n.val (σ i))| ≤
                        2 * (qHermiteConst lam) ^ 3 * (((r i : ℝ) + 1) ^ 3 * ((r' (σ i) : ℝ) + 1) ^ 3) *
                          ((h : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 3 * (J₀ : ℝ)⁻¹ :=
                      (pmPairKernel_abs_le hl hJ₀ hτ0 hb (α k) p (m.val i) (n.val (σ i))).trans (by gcongr)
                    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
                _ = 2 * (qHermiteConst lam) ^ 4 * ((r i : ℝ) + 1) ^ 4 * ((r' (σ i) : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹ := by ring
          _ = ((r i + r' (σ i) + 1 : ℕ) : ℝ) * (2 * (qHermiteConst lam) ^ 4 * ((r i : ℝ) + 1) ^ 4 *
                ((r' (σ i) : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (((r i : ℝ) + 1) * ((r' (σ i) : ℝ) + 1)) * (M_fac * ((r i : ℝ) + 1) ^ 4 *
                ((r' (σ i) : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹) := by
              have hc : ((r i + r' (σ i) + 1 : ℕ) : ℝ) ≤ ((r i : ℝ) + 1) * ((r' (σ i) : ℝ) + 1) := by
                push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (r i), Nat.cast_nonneg (α := ℝ) (r' (σ i))]
              gcongr
          _ = M_fac * ((r i : ℝ) + 1) ^ 5 * ((r' (σ i) : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹ := by ring
    · have hr'1 : (1 : ℝ) ≤ (r' (σ i_out) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (r' (σ i_out))]
      have hh1 : (1 : ℝ) ≤ (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
      constructor
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ a : Fin J, |wt (α 4, a) * orthoQHermite lam (r' (σ i_out)) (newCellRep hl hJ a) *
                orthoQHermite lam (n.val (σ i_out)) (newCellRep hl hJ a)|
            ≤ ∑ a : Fin J, wt (α 4, a) * ((qHermiteConst lam) ^ 2 * ((r' (σ i_out) : ℝ) + 1) * ((h : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun a _ => ?_
              have hwt0 : 0 ≤ wt (α 4, a) := wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb _
              rw [abs_mul, abs_mul, abs_of_nonneg hwt0]
              have h1 := orthoQHermite_abs_le hl (r' (σ i_out)) (newCellRep_mem hl hJ a)
              have h2 := (orthoQHermite_abs_le hl (n.val (σ i_out)) (newCellRep_mem hl hJ a)).trans
                (mul_le_mul_of_nonneg_left (hhi_m n (σ i_out)) hBq.le)
              calc _ ≤ wt (α 4, a) * (qHermiteConst lam * ((r' (σ i_out) : ℝ) + 1)) * (qHermiteConst lam * ((h : ℝ) + 1)) := by gcongr
                _ = _ := by ring
          _ = (∑ a : Fin J, wt (α 4, a)) * ((qHermiteConst lam) ^ 2 * ((r' (σ i_out) : ℝ) + 1) * ((h : ℝ) + 1)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (J₀ : ℝ)⁻¹ * (M_fac * ((r' (σ i_out) : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2) := by
              have hp1 : ((r' (σ i_out) : ℝ) + 1) ≤ ((r' (σ i_out) : ℝ) + 1) ^ 3 := le_self_pow₀ hr'1 (by omega)
              have hp2 : ((h : ℝ) + 1) ≤ ((h : ℝ) + 1) ^ 2 := le_self_pow₀ hh1 (by omega)
              have hsum_nn : 0 ≤ ∑ a : Fin J, wt (α 4, a) := Finset.sum_nonneg fun _ _ => wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb _
              gcongr; exact hwt_sum_α (α 4)
          _ = _ := by ring
      · refine (pmCellCoeff_abs_le hl hJ₀ hτ0 hb (α 4) (r' (σ i_out)) (n.val (σ i_out))).trans ?_
        have hn2 : ((n.val (σ i_out) : ℝ) + 1) ^ 2 ≤ ((h : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (hhi_m n (σ i_out)) 2
        gcongr
  have hfac_diff : ∀ (r r' : Fin 4 → ℕ) (k : Fin 5),
      |fiveVarFacDisc hl hJ₀ hJ τ b σ i_out α r r' m n k - fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n k| ≤
        (if hk : k.val < 4 then
          let i : Fin 4 := ⟨k.val, hk⟩
          if i = i_out then D_fac * ((r i : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹
          else D_fac * ((r i : ℝ) + 1) ^ 7 * ((r' (σ i) : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹
        else D_fac * ((r' (σ i_out) : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) := by
    intro r r' k
    have hD1 : qHermiteConst lam * C_lip ≤ D_fac := by
      have hBq1 : 1 ≤ qHermiteConst lam := by
        have h1 := orthoQHermite_abs_le hl 0 (show (0 : ℝ) ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) from ⟨by linarith, by linarith⟩)
        simp only [orthoQHermite_zero, abs_one, Nat.cast_zero, zero_add, mul_one] at h1; exact h1
      have : qHermiteConst lam ≤ (qHermiteConst lam) ^ 3 := le_self_pow₀ hBq1 (by omega)
      dsimp only [D_fac]; nlinarith
    have hD2 : (qHermiteConst lam) ^ 3 * C_lip ≤ D_fac := by dsimp only [D_fac]; linarith
    dsimp only [fiveVarFacDisc, fiveVarFacCont]
    split_ifs with hk hi
    · set i : Fin 4 := ⟨k.val, hk⟩
      have h1 := sum_wtPM_pos_mul_e_mul_e_sub_pmCellCoeff_le hl hJ₀ hJ hτ0 hb (α k) (r i) (m.val i)
      have hm4 : ((m.val i : ℝ) + 1) ^ 4 ≤ ((h : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) (hhi_m m i) 4
      have hd_nn : 0 ≤ coarseMeshDiam hl hJ := coarseMeshDiam_nonneg hl hJ
      refine h1.trans ?_
      change qHermiteConst lam * C_lip * ((r i : ℝ) + 1) ^ 5 * ((m.val i : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ≤ _
      gcongr
    · set i : Fin 4 := ⟨k.val, hk⟩
      have hrew : (∑ a : Fin J, wt (α k, a) * orthoQHermite lam (r i) (newCellRep hl hJ a) *
            orthoQHermite lam (r' (σ i)) (newCellRep hl hJ a) *
            orthoQHermite lam (m.val i) (newCellRep hl hJ a) *
            orthoQHermite lam (n.val (σ i)) (newCellRep hl hJ a)) =
          ∑ p ∈ Finset.range (r i + r' (σ i) + 1), tripleQH hl (r i) (r' (σ i)) p *
            ∑ a : Fin J, wt (α k, a) * orthoQHermite lam p (newCellRep hl hJ a) *
              orthoQHermite lam (m.val i) (newCellRep hl hJ a) * orthoQHermite lam (n.val (σ i)) (newCellRep hl hJ a) := by
        have h1 : ∀ a : Fin J,
            wt (α k, a) * orthoQHermite lam (r i) (newCellRep hl hJ a) *
              orthoQHermite lam (r' (σ i)) (newCellRep hl hJ a) *
              orthoQHermite lam (m.val i) (newCellRep hl hJ a) *
              orthoQHermite lam (n.val (σ i)) (newCellRep hl hJ a) =
            ∑ p ∈ Finset.range (r i + r' (σ i) + 1), tripleQH hl (r i) (r' (σ i)) p *
              (wt (α k, a) * orthoQHermite lam p (newCellRep hl hJ a) *
               orthoQHermite lam (m.val i) (newCellRep hl hJ a) * orthoQHermite lam (n.val (σ i)) (newCellRep hl hJ a)) :=
          fun a => by
            have hmul := orthoQHermite_mul_eq_sum hl (r i) (r' (σ i)) (newCellRep_mem hl hJ a)
            calc _ = (orthoQHermite lam (r i) (newCellRep hl hJ a) * orthoQHermite lam (r' (σ i)) (newCellRep hl hJ a)) *
                    (wt (α k, a) * orthoQHermite lam (m.val i) (newCellRep hl hJ a) * orthoQHermite lam (n.val (σ i)) (newCellRep hl hJ a)) := by ring
              _ = (∑ p ∈ Finset.range (r i + r' (σ i) + 1), tripleQH hl (r i) (r' (σ i)) p * orthoQHermite lam p (newCellRep hl hJ a)) * _ := by rw [hmul]
              _ = _ := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
        simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
      rw [hrew, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hd_nn : 0 ≤ coarseMeshDiam hl hJ := coarseMeshDiam_nonneg hl hJ
      calc ∑ p ∈ Finset.range (r i + r' (σ i) + 1),
            |tripleQH hl (r i) (r' (σ i)) p * (∑ a : Fin J, wt (α k, a) * orthoQHermite lam p (newCellRep hl hJ a) *
              orthoQHermite lam (m.val i) (newCellRep hl hJ a) * orthoQHermite lam (n.val (σ i)) (newCellRep hl hJ a)) -
             tripleQH hl (r i) (r' (σ i)) p * pmPairKernel hl hJ₀ τ b (α k) p (m.val i) (n.val (σ i))|
          ≤ ∑ _p ∈ Finset.range (r i + r' (σ i) + 1),
              ((qHermiteConst lam) ^ 3 * C_lip * ((r i : ℝ) + 1) ^ 6 * ((r' (σ i) : ℝ) + 1) ^ 5 *
                ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hple : p ≤ r i + r' (σ i) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
            have hpprod : ((p : ℝ) + 1) ≤ ((r i : ℝ) + 1) * ((r' (σ i) : ℝ) + 1) := by
              have h1 : (p : ℝ) ≤ (r i : ℝ) + (r' (σ i) : ℝ) := by exact_mod_cast hple
              nlinarith [Nat.cast_nonneg (α := ℝ) (r i), Nat.cast_nonneg (α := ℝ) (r' (σ i))]
            have hp5 : ((p : ℝ) + 1) ^ 5 ≤ ((r i : ℝ) + 1) ^ 5 * ((r' (σ i) : ℝ) + 1) ^ 5 := by
              rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hpprod 5
            have hm6 : ((m.val i : ℝ) + 1) ^ 6 ≤ ((h : ℝ) + 1) ^ 6 := pow_le_pow_left₀ (by positivity) (hhi_m m i) 6
            have hn5 : ((n.val (σ i) : ℝ) + 1) ^ 5 ≤ ((h : ℝ) + 1) ^ 5 := pow_le_pow_left₀ (by positivity) (hhi_m n (σ i)) 5
            rw [← mul_sub, abs_mul]
            have h1 := tripleQH_abs_le hl (r i) (r' (σ i)) p
            have h2 := pmPairKernel_sub_act_abs_le hl hJ₀ hJ hτ0 hb (α k) p (m.val i) (n.val (σ i))
            have h2' : |∑ a : Fin J, wt (α k, a) * orthoQHermite lam p (newCellRep hl hJ a) *
                orthoQHermite lam (m.val i) (newCellRep hl hJ a) * orthoQHermite lam (n.val (σ i)) (newCellRep hl hJ a) -
                pmPairKernel hl hJ₀ τ b (α k) p (m.val i) (n.val (σ i))| ≤
                (qHermiteConst lam) ^ 2 * C_lip * (((r i : ℝ) + 1) ^ 5 * ((r' (σ i) : ℝ) + 1) ^ 5) *
                  ((h : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 5 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ :=
              h2.trans (by gcongr)
            calc |tripleQH hl (r i) (r' (σ i)) p| * |_|
                ≤ (qHermiteConst lam * ((r i : ℝ) + 1)) *
                    ((qHermiteConst lam) ^ 2 * C_lip * (((r i : ℝ) + 1) ^ 5 * ((r' (σ i) : ℝ) + 1) ^ 5) *
                      ((h : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 5 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) :=
                  mul_le_mul h1 h2' (abs_nonneg _) (by positivity)
              _ = (qHermiteConst lam) ^ 3 * C_lip * ((r i : ℝ) + 1) ^ 6 * ((r' (σ i) : ℝ) + 1) ^ 5 *
                    ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ := by
                  generalize ((r i : ℝ) + 1) = R1; generalize ((r' (σ i) : ℝ) + 1) = R2; generalize ((h : ℝ) + 1) = H1; ring
        _ = ((r i + r' (σ i) + 1 : ℕ) : ℝ) * ((qHermiteConst lam) ^ 3 * C_lip * ((r i : ℝ) + 1) ^ 6 *
              ((r' (σ i) : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (((r i : ℝ) + 1) * ((r' (σ i) : ℝ) + 1)) * (D_fac * ((r i : ℝ) + 1) ^ 6 *
              ((r' (σ i) : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) := by
            have hc : ((r i + r' (σ i) + 1 : ℕ) : ℝ) ≤ ((r i : ℝ) + 1) * ((r' (σ i) : ℝ) + 1) := by
              push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (r i), Nat.cast_nonneg (α := ℝ) (r' (σ i))]
            gcongr
        _ = D_fac * ((r i : ℝ) + 1) ^ 7 * ((r' (σ i) : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ := by
            generalize ((r i : ℝ) + 1) = R1; generalize ((r' (σ i) : ℝ) + 1) = R2; generalize ((h : ℝ) + 1) = H1; ring
    · have h1 := sum_wtPM_pos_mul_e_mul_e_sub_pmCellCoeff_le hl hJ₀ hJ hτ0 hb (α 4) (r' (σ i_out)) (n.val (σ i_out))
      have hn4 : ((n.val (σ i_out) : ℝ) + 1) ^ 4 ≤ ((h : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) (hhi_m n (σ i_out)) 4
      have hd_nn : 0 ≤ coarseMeshDiam hl hJ := coarseMeshDiam_nonneg hl hJ
      refine h1.trans ?_
      change qHermiteConst lam * C_lip * ((r' (σ i_out) : ℝ) + 1) ^ 5 * ((n.val (σ i_out) : ℝ) + 1) ^ 4 *
        coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ≤ _
      gcongr
  have hprod_M : ∀ r ∈ box l, ∀ r' ∈ box l',
      let Mk : Fin 5 → ℝ := fun k =>
        if hk : k.val < 4 then
          let i : Fin 4 := ⟨k.val, hk⟩
          if i = i_out then M_fac * ((r i : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹
          else M_fac * ((r i : ℝ) + 1) ^ 5 * ((r' (σ i) : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹
        else M_fac * ((r' (σ i_out) : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹
      (∏ k : Fin 5, Mk k) ≤ M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5 *
        (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 4) := fun r hr r' hr' => by
    intro Mk
    have hrl : ∀ i, ((r i : ℝ) + 1) ≤ ((l i : ℝ) + 1) := fun i => by
      have hi : r i ≤ l i := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr i))
      exact_mod_cast Nat.add_le_add_right hi 1
    have hr'l : ∀ j, ((r' j : ℝ) + 1) ≤ ((l' j : ℝ) + 1) := fun j => by
      have hj : r' j ≤ l' j := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr' j))
      exact_mod_cast Nat.add_le_add_right hj 1
    rw [Fin.prod_univ_castSucc]
    have h4_eq : Mk 4 = M_fac * ((r' (σ i_out) : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ := by
      dsimp only [Mk]; rw [dif_neg (by omega)]
    have h4_le : Mk 4 ≤ M_fac * ((l' (σ i_out) : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ := by
      rw [h4_eq]
      have h1 : ((r' (σ i_out) : ℝ) + 1) ^ 3 ≤ ((l' (σ i_out) : ℝ) + 1) ^ 4 :=
        (pow_le_pow_left₀ (by positivity) (hr'l _) 3).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l' (σ i_out))]) (by omega))
      gcongr
    have h03_le : (∏ i : Fin 4, Mk i.castSucc) ≤
        M_fac ^ 4 * ((h : ℝ) + 1) ^ 23 * (J₀ : ℝ)⁻¹ ^ 4 *
          (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5) * (∏ i ∈ Finset.univ.erase i_out, ((l' (σ i) : ℝ) + 1) ^ 4) := by
      have hpt : ∀ i : Fin 4, Mk i.castSucc ≤
          M_fac * (J₀ : ℝ)⁻¹ * ((l i : ℝ) + 1) ^ 5 *
            (if i = i_out then ((h : ℝ) + 1) ^ 2 else ((l' (σ i) : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7) := fun i => by
        dsimp only [Mk]
        have hlt4 : (i.castSucc : Fin 5).val < 4 := i.isLt
        rw [dif_pos hlt4]
        have hfin_eq : (⟨(i.castSucc : Fin 5).val, hlt4⟩ : Fin 4) = i := Fin.ext rfl
        rw [hfin_eq]
        split_ifs with hi
        · have h1 : ((r i : ℝ) + 1) ^ 3 ≤ ((l i : ℝ) + 1) ^ 5 :=
            (pow_le_pow_left₀ (by positivity) (hrl i) 3).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l i)]) (by omega))
          calc _ ≤ M_fac * ((l i : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ := by gcongr
            _ = _ := by ring
        · have h1 : ((r i : ℝ) + 1) ^ 5 ≤ ((l i : ℝ) + 1) ^ 5 := pow_le_pow_left₀ (by positivity) (hrl i) 5
          have h2 : ((r' (σ i) : ℝ) + 1) ^ 4 ≤ ((l' (σ i) : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) (hr'l (σ i)) 4
          calc _ ≤ M_fac * ((l i : ℝ) + 1) ^ 5 * ((l' (σ i) : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹ := by gcongr
            _ = _ := by
              generalize ((l i : ℝ) + 1) = L1; generalize ((l' (σ i) : ℝ) + 1) = L2; generalize ((h : ℝ) + 1) = H1; ring
      refine (Finset.prod_le_prod (fun i _ => by dsimp only [Mk]; split_ifs <;> positivity) fun i _ => hpt i).trans ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_fin]
      have hite_prod : (∏ i : Fin 4, if i = i_out then ((h : ℝ) + 1) ^ 2 else ((l' (σ i) : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7) =
          ((h : ℝ) + 1) ^ 23 * ∏ i ∈ Finset.univ.erase i_out, ((l' (σ i) : ℝ) + 1) ^ 4 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i_out), if_pos rfl]
        have h1 : (∏ i ∈ Finset.univ.erase i_out, if i = i_out then ((h : ℝ) + 1) ^ 2 else ((l' (σ i) : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7) =
            ∏ i ∈ Finset.univ.erase i_out, (((l' (σ i) : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7) :=
          Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1
        rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i_out),
          Finset.card_univ, Fintype.card_fin]
        generalize ((h : ℝ) + 1) = H1; ring
      rw [hite_prod]; generalize ((h : ℝ) + 1) = H1; ring_nf; exact le_rfl
    have hfull_l' : (∏ i ∈ Finset.univ.erase i_out, ((l' (σ i) : ℝ) + 1) ^ 4) * ((l' (σ i_out) : ℝ) + 1) ^ 4 =
        ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 4 := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun i : Fin 4 => ((l' (σ i) : ℝ) + 1) ^ 4) (Finset.mem_univ i_out)]
      exact Equiv.prod_comp σ (fun j : Fin 4 => ((l' j : ℝ) + 1) ^ 4)
    calc (∏ i : Fin 4, Mk i.castSucc) * Mk 4
        ≤ (M_fac ^ 4 * ((h : ℝ) + 1) ^ 23 * (J₀ : ℝ)⁻¹ ^ 4 *
            (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5) * (∏ i ∈ Finset.univ.erase i_out, ((l' (σ i) : ℝ) + 1) ^ 4)) *
          (M_fac * ((l' (σ i_out) : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) :=
          mul_le_mul h03_le h4_le (by dsimp only [Mk]; split_ifs <;> positivity) (by positivity)
      _ = M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5 * (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5) *
            ((∏ i ∈ Finset.univ.erase i_out, ((l' (σ i) : ℝ) + 1) ^ 4) * ((l' (σ i_out) : ℝ) + 1) ^ 4) := by
            generalize ((h : ℝ) + 1) = H1; ring
      _ = _ := by rw [hfull_l']
  have hprod_diff : ∀ r ∈ box l, ∀ r' ∈ box l',
      |(∏ k : Fin 5, fiveVarFacDisc hl hJ₀ hJ τ b σ i_out α r r' m n k) -
       (∏ k : Fin 5, fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n k)| ≤
        5 * D_fac * M_fac ^ 4 * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 5 *
          (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 6) := fun r hr r' hr' => by
    let Mk : Fin 5 → ℝ := fun k =>
      if hk : k.val < 4 then
        let i : Fin 4 := ⟨k.val, hk⟩
        if i = i_out then M_fac * ((r i : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹
        else M_fac * ((r i : ℝ) + 1) ^ 5 * ((r' (σ i) : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹
      else M_fac * ((r' (σ i_out) : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹
    have htel := abs_prod5_sub_prod5_le (fiveVarFacDisc hl hJ₀ hJ τ b σ i_out α r r' m n)
      (fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n) Mk
      (fun k => (hfac_M r r' k).1) (fun k => (hfac_M r r' k).2)
    refine htel.trans ?_
    have hMk_pos : ∀ k : Fin 5, 0 < Mk k := fun k => by dsimp only [Mk]; split_ifs <;> positivity
    have hterm_k : ∀ k : Fin 5,
        |fiveVarFacDisc hl hJ₀ hJ τ b σ i_out α r r' m n k - fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n k| *
          ∏ j ∈ Finset.univ.erase k, Mk j ≤
        D_fac * M_fac ^ 4 * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 5 *
          (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 6) := fun k => by
      have hrat : |fiveVarFacDisc hl hJ₀ hJ τ b σ i_out α r r' m n k - fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n k| ≤
          (D_fac / M_fac) * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ *
            ((∏ i : Fin 4, ((l i : ℝ) + 1) ^ 2) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 2)) * Mk k := by
        have hrl : ∀ i, ((r i : ℝ) + 1) ≤ ((l i : ℝ) + 1) := fun i => by
          have hi : r i ≤ l i := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr i))
          exact_mod_cast Nat.add_le_add_right hi 1
        have hr'l : ∀ j, ((r' j : ℝ) + 1) ≤ ((l' j : ℝ) + 1) := fun j => by
          have hj : r' j ≤ l' j := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr' j))
          exact_mod_cast Nat.add_le_add_right hj 1
        have hprod_ge1 : 1 ≤ ∏ t : Fin 4, ((l t : ℝ) + 1) ^ 2 := by
          calc (1 : ℝ) = ∏ _t : Fin 4, (1 : ℝ) := by simp
            _ ≤ ∏ t : Fin 4, ((l t : ℝ) + 1) ^ 2 := Finset.prod_le_prod (fun _ _ => zero_le_one) fun t _ =>
              one_le_pow₀ (by have : (0 : ℝ) ≤ (l t : ℝ) := Nat.cast_nonneg _; linarith)
        have hprod'_ge1 : 1 ≤ ∏ t : Fin 4, ((l' t : ℝ) + 1) ^ 2 := by
          calc (1 : ℝ) = ∏ _t : Fin 4, (1 : ℝ) := by simp
            _ ≤ ∏ t : Fin 4, ((l' t : ℝ) + 1) ^ 2 := Finset.prod_le_prod (fun _ _ => zero_le_one) fun t _ =>
              one_le_pow₀ (by have : (0 : ℝ) ≤ (l' t : ℝ) := Nat.cast_nonneg _; linarith)
        have hprod1 : ∀ i : Fin 4, ((l i : ℝ) + 1) ^ 2 ≤ ∏ t : Fin 4, ((l t : ℝ) + 1) ^ 2 := fun i => by
          rw [← Finset.mul_prod_erase Finset.univ (fun t : Fin 4 => ((l t : ℝ) + 1) ^ 2) (Finset.mem_univ i)]
          exact le_mul_of_one_le_right (by positivity) (by
            calc (1 : ℝ) = ∏ _t ∈ Finset.univ.erase i, (1 : ℝ) := by simp
              _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) fun t _ =>
                one_le_pow₀ (by have : (0 : ℝ) ≤ (l t : ℝ) := Nat.cast_nonneg _; linarith))
        have hprod2 : ∀ j : Fin 4, ((l' j : ℝ) + 1) ^ 2 ≤ ∏ t : Fin 4, ((l' t : ℝ) + 1) ^ 2 := fun j => by
          rw [← Finset.mul_prod_erase Finset.univ (fun t : Fin 4 => ((l' t : ℝ) + 1) ^ 2) (Finset.mem_univ j)]
          exact le_mul_of_one_le_right (by positivity) (by
            calc (1 : ℝ) = ∏ _t ∈ Finset.univ.erase j, (1 : ℝ) := by simp
              _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) fun t _ =>
                one_le_pow₀ (by have : (0 : ℝ) ≤ (l' t : ℝ) := Nat.cast_nonneg _; linarith))
        have hh1 : (1 : ℝ) ≤ (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
        have hd_nn : 0 ≤ coarseMeshDiam hl hJ := coarseMeshDiam_nonneg hl hJ
        refine (hfac_diff r r' k).trans ?_
        dsimp only [Mk]
        split_ifs with hk hi
        · set i : Fin 4 := ⟨k.val, hk⟩
          have h1 : ((r i : ℝ) + 1) ^ 2 ≤ (∏ t, ((l t : ℝ) + 1) ^ 2) * (∏ t, ((l' t : ℝ) + 1) ^ 2) :=
            (pow_le_pow_left₀ (by positivity) (hrl i) 2).trans ((hprod1 i).trans (le_mul_of_one_le_right (by positivity) hprod'_ge1))
          have h2 : ((h : ℝ) + 1) ^ 2 ≤ ((h : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hh1 (by omega)
          have hMne : M_fac ≠ 0 := hMfac_pos.ne'
          calc D_fac * ((r i : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹
              = (D_fac / M_fac) * ((h : ℝ) + 1) ^ 2 * coarseMeshDiam hl hJ * ((r i : ℝ) + 1) ^ 2 *
                  (M_fac * ((r i : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) := by
                generalize ((r i : ℝ) + 1) = R1; generalize ((h : ℝ) + 1) = H1; field_simp [hMne]
            _ ≤ (D_fac / M_fac) * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ *
                  ((∏ t, ((l t : ℝ) + 1) ^ 2) * (∏ t, ((l' t : ℝ) + 1) ^ 2)) *
                  (M_fac * ((r i : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) := by gcongr
        · set i : Fin 4 := ⟨k.val, hk⟩
          have h1 : ((r i : ℝ) + 1) ^ 2 * ((r' (σ i) : ℝ) + 1) ^ 2 ≤
              (∏ t, ((l t : ℝ) + 1) ^ 2) * (∏ t, ((l' t : ℝ) + 1) ^ 2) :=
            mul_le_mul ((pow_le_pow_left₀ (by positivity) (hrl i) 2).trans (hprod1 i))
              ((pow_le_pow_left₀ (by positivity) (hr'l (σ i)) 2).trans (hprod2 (σ i))) (by positivity) (by positivity)
          have hMne : M_fac ≠ 0 := hMfac_pos.ne'
          calc D_fac * ((r i : ℝ) + 1) ^ 7 * ((r' (σ i) : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹
              = (D_fac / M_fac) * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ *
                  (((r i : ℝ) + 1) ^ 2 * ((r' (σ i) : ℝ) + 1) ^ 2) *
                  (M_fac * ((r i : ℝ) + 1) ^ 5 * ((r' (σ i) : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹) := by
                generalize ((r i : ℝ) + 1) = R1; generalize ((r' (σ i) : ℝ) + 1) = R2
                generalize ((h : ℝ) + 1) = H1; field_simp [hMne]
            _ ≤ _ := by gcongr
        · have h1 : ((r' (σ i_out) : ℝ) + 1) ^ 2 ≤ (∏ t, ((l t : ℝ) + 1) ^ 2) * (∏ t, ((l' t : ℝ) + 1) ^ 2) :=
            (pow_le_pow_left₀ (by positivity) (hr'l _) 2).trans ((hprod2 (σ i_out)).trans (le_mul_of_one_le_left (by positivity) hprod_ge1))
          have h2 : ((h : ℝ) + 1) ^ 2 ≤ ((h : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hh1 (by omega)
          have hMne : M_fac ≠ 0 := hMfac_pos.ne'
          calc D_fac * ((r' (σ i_out) : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹
              = (D_fac / M_fac) * ((h : ℝ) + 1) ^ 2 * coarseMeshDiam hl hJ * ((r' (σ i_out) : ℝ) + 1) ^ 2 *
                  (M_fac * ((r' (σ i_out) : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) := by
                generalize ((r' (σ i_out) : ℝ) + 1) = R2; generalize ((h : ℝ) + 1) = H1; field_simp [hMne]
            _ ≤ (D_fac / M_fac) * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ *
                  ((∏ t, ((l t : ℝ) + 1) ^ 2) * (∏ t, ((l' t : ℝ) + 1) ^ 2)) *
                  (M_fac * ((r' (σ i_out) : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) := by gcongr
      have hMne : M_fac ≠ 0 := hMfac_pos.ne'
      have hprod_k : Mk k * ∏ j ∈ Finset.univ.erase k, Mk j = ∏ j : Fin 5, Mk j :=
        Finset.mul_prod_erase Finset.univ Mk (Finset.mem_univ k)
      have hd_nn : 0 ≤ coarseMeshDiam hl hJ := coarseMeshDiam_nonneg hl hJ
      calc |fiveVarFacDisc hl hJ₀ hJ τ b σ i_out α r r' m n k - fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n k| *
              ∏ j ∈ Finset.univ.erase k, Mk j
          ≤ ((D_fac / M_fac) * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ *
              ((∏ i : Fin 4, ((l i : ℝ) + 1) ^ 2) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 2))) *
            (Mk k * ∏ j ∈ Finset.univ.erase k, Mk j) := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hrat (Finset.prod_nonneg fun j _ => (hMk_pos j).le)
        _ = ((D_fac / M_fac) * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ *
              ((∏ i : Fin 4, ((l i : ℝ) + 1) ^ 2) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 2))) *
            (∏ j : Fin 5, Mk j) := by rw [hprod_k]
        _ ≤ ((D_fac / M_fac) * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ *
              ((∏ i : Fin 4, ((l i : ℝ) + 1) ^ 2) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 2))) *
            (M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5 *
              (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 4)) := by
              have := hprod_M r hr r' hr'
              gcongr
        _ = D_fac * M_fac ^ 4 * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 5 *
              ((∏ i : Fin 4, ((l i : ℝ) + 1) ^ 2) * (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5)) *
              ((∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 2) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 4)) := by
              generalize ((h : ℝ) + 1) = H1; field_simp [hMne]
        _ = D_fac * M_fac ^ 4 * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 5 *
              (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 6) := by
              simp_rw [← Finset.prod_mul_distrib, ← pow_add]
    exact (Finset.sum_le_sum fun k _ => hterm_k k).trans (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      simp only [mul_assoc]; exact le_rfl)
  have hcard_box : ∀ q : Fin 4 → ℕ, ((box q).card : ℝ) = ∏ i : Fin 4, ((q i : ℝ) + 1) := fun q => by
    dsimp only [box]; rw [Fintype.card_piFinset]; push_cast
    refine Finset.prod_congr rfl fun i _ => by simp
  have hpow_l : (∏ i : Fin 4, ((l i : ℝ) + 1)) * (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) ≤
      ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
    rw [show ((l i : ℝ) + 1) * ((l i : ℝ) + 1) ^ 7 = ((l i : ℝ) + 1) ^ 8 by ring]
    exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l i)]) (by dsimp only [P_deg]; omega)
  have hpow_l' : (∏ j : Fin 4, ((l' j : ℝ) + 1)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 6) ≤
      ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ P_deg := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => ?_
    rw [show ((l' j : ℝ) + 1) * ((l' j : ℝ) + 1) ^ 6 = ((l' j : ℝ) + 1) ^ 7 by ring]
    exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l' j)]) (by dsimp only [P_deg]; omega)
  have hpow_l5 : (∏ i : Fin 4, ((l i : ℝ) + 1)) * (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5) ≤
      ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
    rw [show ((l i : ℝ) + 1) * ((l i : ℝ) + 1) ^ 5 = ((l i : ℝ) + 1) ^ 6 by ring]
    exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l i)]) (by dsimp only [P_deg]; omega)
  have hpow_l'4 : (∏ j : Fin 4, ((l' j : ℝ) + 1)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 4) ≤
      ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ P_deg := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => ?_
    rw [show ((l' j : ℝ) + 1) * ((l' j : ℝ) + 1) ^ 4 = ((l' j : ℝ) + 1) ^ 5 by ring]
    exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l' j)]) (by dsimp only [P_deg]; omega)
  have hcheb1 : ∀ (q r : Fin 4 → ℕ), |∏ i : Fin 4, chebToQHCoeff hl (q i) (r i)| ≤ 1 := fun q r => by
    rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (q i) (r i)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [fiveVarTDisc]; rw [abs_mul, abs_mul]
    let B_M : ℝ := M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5 *
      (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 4)
    have hbox_bd : |∑ r ∈ box l, ∑ r' ∈ box l',
          (∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
          ∏ k : Fin 5, fiveVarFacDisc hl hJ₀ hJ τ b σ i_out α r r' m n k| ≤ ∑ _r ∈ box l, ∑ _r' ∈ box l', B_M :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r' hr' => by
          rw [abs_mul, abs_mul]
          have h1 := hcheb1 l r; have h2 := hcheb1 l' r'
          have h3 : |∏ k : Fin 5, fiveVarFacDisc hl hJ₀ hJ τ b σ i_out α r r' m n k| ≤ B_M := by
            rw [Finset.abs_prod]
            exact (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => (hfac_M r r' k).1).trans (hprod_M r hr r' hr')
          calc |∏ i, chebToQHCoeff hl (l i) (r i)| * |∏ j, chebToQHCoeff hl (l' j) (r' j)| * |∏ k, fiveVarFacDisc hl hJ₀ hJ τ b σ i_out α r r' m n k|
              ≤ 1 * 1 * B_M :=
                mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3 (abs_nonneg _) (by norm_num)
            _ = B_M := by rw [one_mul, one_mul]))
    refine (mul_le_mul_of_nonneg_left hbox_bd (by positivity)).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, hcard_box, B_M]
    calc |(nativeG4_chebRep hl).coeff l| * |(nativeG4_chebRep hl).coeff l'| *
          ((∏ i, ((l i : ℝ) + 1)) * ((∏ j, ((l' j : ℝ) + 1)) *
            (M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5 *
              (∏ i, ((l i : ℝ) + 1) ^ 5) * (∏ j, ((l' j : ℝ) + 1) ^ 4))))
        = (M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5) *
            (|(nativeG4_chebRep hl).coeff l| * ((∏ i, ((l i : ℝ) + 1)) * (∏ i, ((l i : ℝ) + 1) ^ 5))) *
            (|(nativeG4_chebRep hl).coeff l'| * ((∏ j, ((l' j : ℝ) + 1)) * (∏ j, ((l' j : ℝ) + 1) ^ 4))) := by
            generalize ((h : ℝ) + 1) = H1; ring
      _ ≤ _ := by gcongr
  · dsimp only [fiveVarTCont]; rw [abs_mul, abs_mul]
    let B_M : ℝ := M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5 *
      (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 4)
    have hbox_bd : |∑ r ∈ box l, ∑ r' ∈ box l',
          (∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
          ∏ k : Fin 5, fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n k| ≤ ∑ _r ∈ box l, ∑ _r' ∈ box l', B_M :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r' hr' => by
          rw [abs_mul, abs_mul]
          have h1 := hcheb1 l r; have h2 := hcheb1 l' r'
          have h3 : |∏ k : Fin 5, fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n k| ≤ B_M := by
            rw [Finset.abs_prod]
            exact (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => (hfac_M r r' k).2).trans (hprod_M r hr r' hr')
          calc |∏ i, chebToQHCoeff hl (l i) (r i)| * |∏ j, chebToQHCoeff hl (l' j) (r' j)| * |∏ k, fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n k|
              ≤ 1 * 1 * B_M :=
                mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3 (abs_nonneg _) (by norm_num)
            _ = B_M := by rw [one_mul, one_mul]))
    refine (mul_le_mul_of_nonneg_left hbox_bd (by positivity)).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, hcard_box, B_M]
    calc |(nativeG4_chebRep hl).coeff l| * |(nativeG4_chebRep hl).coeff l'| *
          ((∏ i, ((l i : ℝ) + 1)) * ((∏ j, ((l' j : ℝ) + 1)) *
            (M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5 *
              (∏ i, ((l i : ℝ) + 1) ^ 5) * (∏ j, ((l' j : ℝ) + 1) ^ 4))))
        = (M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5) *
            (|(nativeG4_chebRep hl).coeff l| * ((∏ i, ((l i : ℝ) + 1)) * (∏ i, ((l i : ℝ) + 1) ^ 5))) *
            (|(nativeG4_chebRep hl).coeff l'| * ((∏ j, ((l' j : ℝ) + 1)) * (∏ j, ((l' j : ℝ) + 1) ^ 4))) := by
            generalize ((h : ℝ) + 1) = H1; ring
      _ ≤ _ := by gcongr
  · dsimp only [fiveVarTDisc, fiveVarTCont]; rw [← mul_sub, abs_mul, abs_mul]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    let B_D : ℝ := 5 * D_fac * M_fac ^ 4 * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 5 *
      (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 6)
    have hbox_bd : |∑ r ∈ box l, ∑ r' ∈ box l',
          (∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
          (∏ k : Fin 5, fiveVarFacDisc hl hJ₀ hJ τ b σ i_out α r r' m n k -
           ∏ k : Fin 5, fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n k)| ≤
        ∑ _r ∈ box l, ∑ _r' ∈ box l', B_D :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r' hr' => by
          rw [abs_mul, abs_mul]
          have h1 := hcheb1 l r; have h2 := hcheb1 l' r'
          calc |∏ i, chebToQHCoeff hl (l i) (r i)| * |∏ j, chebToQHCoeff hl (l' j) (r' j)| *
                |∏ k : Fin 5, fiveVarFacDisc hl hJ₀ hJ τ b σ i_out α r r' m n k -
                 ∏ k : Fin 5, fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n k|
              ≤ 1 * 1 * B_D :=
                mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) (hprod_diff r hr r' hr') (abs_nonneg _) (by norm_num)
            _ = B_D := by rw [one_mul, one_mul]))
    refine (mul_le_mul_of_nonneg_left hbox_bd (by positivity)).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, hcard_box, B_D]
    have hd_nn : 0 ≤ coarseMeshDiam hl hJ := coarseMeshDiam_nonneg hl hJ
    calc |(nativeG4_chebRep hl).coeff l| * |(nativeG4_chebRep hl).coeff l'| *
          ((∏ i, ((l i : ℝ) + 1)) * ((∏ j, ((l' j : ℝ) + 1)) *
            (5 * D_fac * M_fac ^ 4 * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 5 *
              (∏ i, ((l i : ℝ) + 1) ^ 7) * (∏ j, ((l' j : ℝ) + 1) ^ 6))))
        = (5 * D_fac * M_fac ^ 4 * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 5) *
            (|(nativeG4_chebRep hl).coeff l| * ((∏ i, ((l i : ℝ) + 1)) * (∏ i, ((l i : ℝ) + 1) ^ 7))) *
            (|(nativeG4_chebRep hl).coeff l'| * ((∏ j, ((l' j : ℝ) + 1)) * (∏ j, ((l' j : ℝ) + 1) ^ 6))) := by
            generalize ((h : ℝ) + 1) = H1; ring
      _ ≤ _ := by gcongr

set_option maxHeartbeats 1600000 in
private theorem fiveVar_disc_sub_cont_entry_le {lam : ℝ} (hl : 0 < lam) (s : ℕ)
    (σ : Equiv.Perm (Fin 4)) (i_out : Fin 4)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ} (hτ0 : 0 ≤ τ) (hb : 0 < b)
    (c : (Fin 5 → Fin J₀) → ℂ) {M : ℝ} (hM : 0 ≤ M) (hc : ∀ α, ‖c α‖ ≤ M) (h : ℕ)
    (m n : HeadIdx4 h) :
    let P_deg : ℕ := s + 8
    let S_G : ℝ := ∑' l : Fin 4 → ℕ, |(nativeG4_chebRep hl).coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg
    let M_fac : ℝ := max (2 * (qHermiteConst lam) ^ 4) ((qHermiteConst lam) ^ 4) + 1
    let C_lip : ℝ := (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹
    let D_fac : ℝ := (qHermiteConst lam) ^ 3 * C_lip + 1
    let K_disc : ℝ := 5 * D_fac * M_fac ^ 4 * S_G ^ 2
    let slotM : Fin 4 → Fin 5 := fun i => i.castSucc
    let slotN : Fin 4 → Fin 5 := fun j => if j = σ i_out then (4 : Fin 5) else (σ.symm j).castSucc
    ‖(∑ α : Fin 5 → Fin J₀, c α *
        ((∑ a : Fin 5 → Fin J,
            fullDressedBasis4 lam m.val (newCellRep hl hJ (a (slotM 0))) (newCellRep hl hJ (a (slotM 1)))
              (newCellRep hl hJ (a (slotM 2))) (newCellRep hl hJ (a (slotM 3))) *
            fullDressedBasis4 lam n.val (newCellRep hl hJ (a (slotN 0))) (newCellRep hl hJ (a (slotN 1)))
              (newCellRep hl hJ (a (slotN 2))) (newCellRep hl hJ (a (slotN 3))) *
            ∏ k : Fin 5, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ)) -
      (∑ α : Fin 5 → Fin J₀, c α *
        ((∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ), fiveVarTCont hl hJ₀ τ b σ i_out α m n p.1 p.2 : ℝ) : ℂ))‖ ≤
      K_disc * M * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ := by
  intro P_deg S_G M_fac C_lip D_fac K_disc slotM slotN
  have hJ₀pos : (0 : ℝ) < J₀ := Nat.cast_pos.mpr hJ₀
  have hsumG : Summable (fun l : Fin 4 → ℕ => |(nativeG4_chebRep hl).coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg) :=
    chebRep_summable_poly hl (nativeG4_chebRep hl) P_deg
  let maj (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    (|(nativeG4_chebRep hl).coeff p.1| * ∏ i : Fin 4, ((p.1 i : ℝ) + 1) ^ P_deg) *
    (|(nativeG4_chebRep hl).coeff p.2| * ∏ j : Fin 4, ((p.2 j : ℝ) + 1) ^ P_deg)
  have hsum_maj : Summable maj := hsumG.mul_of_nonneg hsumG (fun _ => by positivity) (fun _ => by positivity)
  have htsum_maj : (∑' p, maj p) = S_G ^ 2 := by
    have hsumGn : Summable (fun l : Fin 4 → ℕ => ‖|(nativeG4_chebRep hl).coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg‖) :=
      hsumG.congr fun l => (Real.norm_of_nonneg (by positivity)).symm
    dsimp only [maj, S_G]
    rw [sq, tsum_mul_tsum_of_summable_norm hsumGn hsumGn]
  have hM5_eq : ∀ α : Fin 5 → Fin J₀,
      (∑ a : Fin 5 → Fin J,
        fullDressedBasis4 lam m.val (newCellRep hl hJ (a (slotM 0))) (newCellRep hl hJ (a (slotM 1)))
          (newCellRep hl hJ (a (slotM 2))) (newCellRep hl hJ (a (slotM 3))) *
        fullDressedBasis4 lam n.val (newCellRep hl hJ (a (slotN 0))) (newCellRep hl hJ (a (slotN 1)))
          (newCellRep hl hJ (a (slotN 2))) (newCellRep hl hJ (a (slotN 3))) *
        ∏ k : Fin 5, wtPM_pos hl hJ₀ hJ τ b (α k, a k)) =
      ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ), fiveVarTDisc hl hJ₀ hJ τ b σ i_out α m n p.1 p.2 := fun α =>
    fiveVar_fineSum_eq_tsum hl hJ₀ hJ σ i_out α m n
  have hrew : (∑ α : Fin 5 → Fin J₀, c α *
        ((∑ a : Fin 5 → Fin J,
            fullDressedBasis4 lam m.val (newCellRep hl hJ (a (slotM 0))) (newCellRep hl hJ (a (slotM 1)))
              (newCellRep hl hJ (a (slotM 2))) (newCellRep hl hJ (a (slotM 3))) *
            fullDressedBasis4 lam n.val (newCellRep hl hJ (a (slotN 0))) (newCellRep hl hJ (a (slotN 1)))
              (newCellRep hl hJ (a (slotN 2))) (newCellRep hl hJ (a (slotN 3))) *
            ∏ k : Fin 5, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ)) =
      ∑ α : Fin 5 → Fin J₀, c α *
        ((∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ), fiveVarTDisc hl hJ₀ hJ τ b σ i_out α m n p.1 p.2 : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun α _ => congrArg (c α * ·) (congrArg Complex.ofReal (hM5_eq α))
  rw [hrew, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hcard5 : (Fintype.card (Fin 5 → Fin J₀) : ℝ) = (J₀ : ℝ) ^ 5 := by simp
  have hJ₀ne : (J₀ : ℝ) ≠ 0 := hJ₀pos.ne'
  let C_maj : ℝ := M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5
  let C_diff : ℝ := 5 * D_fac * M_fac ^ 4 * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 5
  have hsum_maj_M : Summable (fun p => C_maj * maj p) := hsum_maj.mul_left C_maj
  have hsum_maj_D : Summable (fun p => C_diff * maj p) := hsum_maj.mul_left C_diff
  have hpt : ∀ α : Fin 5 → Fin J₀,
      ‖c α * ((∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ), fiveVarTDisc hl hJ₀ hJ τ b σ i_out α m n p.1 p.2 : ℝ) : ℂ) -
       c α * ((∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ), fiveVarTCont hl hJ₀ τ b σ i_out α m n p.1 p.2 : ℝ) : ℂ)‖ ≤
        M * (C_diff * S_G ^ 2) := by
    intro α
    have hbd : ∀ p : (Fin 4 → ℕ) × (Fin 4 → ℕ),
        |fiveVarTDisc hl hJ₀ hJ τ b σ i_out α m n p.1 p.2| ≤ C_maj * maj p ∧
        |fiveVarTCont hl hJ₀ τ b σ i_out α m n p.1 p.2| ≤ C_maj * maj p ∧
        |fiveVarTDisc hl hJ₀ hJ τ b σ i_out α m n p.1 p.2 -
          fiveVarTCont hl hJ₀ τ b σ i_out α m n p.1 p.2| ≤ C_diff * maj p := fun p => by
      have hb0 := fiveVar_tDisc_tCont_bounds hl s σ i_out hJ₀ hJ hτ0 hb h α m n p.1 p.2
      exact ⟨hb0.1.trans_eq (by dsimp only [C_maj, maj]; rw [mul_assoc]),
        hb0.2.1.trans_eq (by dsimp only [C_maj, maj]; rw [mul_assoc]),
        hb0.2.2.trans_eq (by dsimp only [C_diff, maj]; rw [mul_assoc])⟩
    have hsum_tDisc : Summable (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) => fiveVarTDisc hl hJ₀ hJ τ b σ i_out α m n p.1 p.2) :=
      Summable.of_norm_bounded hsum_maj_M fun p => by rw [Real.norm_eq_abs]; exact (hbd p).1
    have hsum_tCont : Summable (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) => fiveVarTCont hl hJ₀ τ b σ i_out α m n p.1 p.2) :=
      Summable.of_norm_bounded hsum_maj_M fun p => by rw [Real.norm_eq_abs]; exact (hbd p).2.1
    rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      ← hsum_tDisc.tsum_sub hsum_tCont]
    have hle : ∀ p : (Fin 4 → ℕ) × (Fin 4 → ℕ),
        ‖fiveVarTDisc hl hJ₀ hJ τ b σ i_out α m n p.1 p.2 - fiveVarTCont hl hJ₀ τ b σ i_out α m n p.1 p.2‖ ≤
          C_diff * maj p := fun p => by rw [Real.norm_eq_abs]; exact (hbd p).2.2
    have hsum_abs : Summable (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
        ‖fiveVarTDisc hl hJ₀ hJ τ b σ i_out α m n p.1 p.2 - fiveVarTCont hl hJ₀ τ b σ i_out α m n p.1 p.2‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum_maj_D
    have htsum_bd : |∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ),
          (fiveVarTDisc hl hJ₀ hJ τ b σ i_out α m n p.1 p.2 - fiveVarTCont hl hJ₀ τ b σ i_out α m n p.1 p.2)| ≤
        C_diff * S_G ^ 2 := by
      have h1 : |∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ),
            (fiveVarTDisc hl hJ₀ hJ τ b σ i_out α m n p.1 p.2 - fiveVarTCont hl hJ₀ τ b σ i_out α m n p.1 p.2)| ≤
          ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ),
            ‖fiveVarTDisc hl hJ₀ hJ τ b σ i_out α m n p.1 p.2 - fiveVarTCont hl hJ₀ τ b σ i_out α m n p.1 p.2‖ := by
        rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hsum_abs
      have h2 : (∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ),
            ‖fiveVarTDisc hl hJ₀ hJ τ b σ i_out α m n p.1 p.2 - fiveVarTCont hl hJ₀ τ b σ i_out α m n p.1 p.2‖) ≤
          ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ), C_diff * maj p :=
        Summable.tsum_le_tsum hle hsum_abs hsum_maj_D
      have h3 : (∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ), C_diff * maj p) = C_diff * S_G ^ 2 := by
        rw [tsum_mul_left, htsum_maj]
      exact h1.trans (h2.trans_eq h3)
    exact mul_le_mul (hc α) htsum_bd (abs_nonneg _) hM
  calc ∑ α : Fin 5 → Fin J₀, ‖_‖
      ≤ ∑ _α : Fin 5 → Fin J₀, M * (C_diff * S_G ^ 2) := Finset.sum_le_sum fun α _ => hpt α
    _ = (J₀ : ℝ) ^ 5 * (M * (C_diff * S_G ^ 2)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard5]
    _ = K_disc * M * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ := by
        dsimp only [K_disc, C_diff]; generalize ((h : ℝ) + 1) = H1; field_simp [hJ₀ne]

set_option maxHeartbeats 1600000 in
/-- **Universal Zero-`h`-Loss, Zero-`J₀`-Loss 5-Variable Weighted Schur Bound:**
for ANY permutation `σ : Equiv.Perm (Fin 4)`, ANY unpaired output slot `i_out : Fin 4`,
and ANY coefficient array `c : (Fin 5 → Fin J₀) → ℂ` bounded by `M ≥ 0`, the 5-variable
`wtPM_pos`-weighted matrix
`M_5 m n = ∑ α : Fin 5 → Fin J₀, c α * ∑ a : Fin 5 → Fin J, (∏ k, wtPM_pos (α k, a k)) * F_m (a ∘ slotM) * F_n (a ∘ slotN)`
satisfies:
`hsNorm s (M_5 ξ) ≤ C_5 * M * ((τ * b)^{-(4*s + 16)} + (h + 1)^(4*s + 37) * coarseMeshDiam hl hJ) * hsNorm s ξ`!
Discharges `OddA`, `OddB`, AND the `Δ₄` (`ε_4`) parts of `A1` and `A2` simultaneously! -/
theorem fiveVar_wtPM_hs_op_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) (σ : Equiv.Perm (Fin 4)) (i_out : Fin 4) :
    ∃ C_5 : ℝ, 0 < C_5 ∧ ∀ {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 →
      ∀ (c : (Fin 5 → Fin J₀) → ℂ) {M : ℝ} (hM : 0 ≤ M) (hc : ∀ α, ‖c α‖ ≤ M) (h : ℕ) (ξ : HeadIdx4 h → ℂ),
        let slotM : Fin 4 → Fin 5 := fun i => i.castSucc
        let slotN : Fin 4 → Fin 5 := fun j => if j = σ i_out then (4 : Fin 5) else (σ.symm j).castSucc
        let M5 (m n : HeadIdx4 h) : ℂ :=
          ∑ α : Fin 5 → Fin J₀, c α *
            ((∑ a : Fin 5 → Fin J,
                fullDressedBasis4 lam m.val (newCellRep hl hJ (a (slotM 0))) (newCellRep hl hJ (a (slotM 1)))
                  (newCellRep hl hJ (a (slotM 2))) (newCellRep hl hJ (a (slotM 3))) *
                fullDressedBasis4 lam n.val (newCellRep hl hJ (a (slotN 0))) (newCellRep hl hJ (a (slotN 1)))
                  (newCellRep hl hJ (a (slotN 2))) (newCellRep hl hJ (a (slotN 3))) *
                ∏ k : Fin 5, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ)
        hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, M5 m n * ξ n) ≤
          C_5 * M * ((τ * b) ^ (-(4 * s + 16 : ℤ)) + ((h : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl hJ) *
            hsNorm s ξ := by
  obtain ⟨Cp1, hCp1_pos, hpmPair⟩ := pmPairKernel_weighted_schur hl s
  obtain ⟨C1s, hC1s_pos, hpmCell_s⟩ := pmCellCoeff_weighted_l1_le hl s
  obtain ⟨C10, hC10_pos, hpmCell_0⟩ := pmCellCoeff_weighted_l1_le hl 0
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let P_deg : ℕ := s + 8
  have hsumG : Summable (fun l : Fin 4 → ℕ => |(nativeG4_chebRep hl).coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg) :=
    chebRep_summable_poly hl (nativeG4_chebRep hl) P_deg
  let S_G : ℝ := ∑' l : Fin 4 → ℕ, |(nativeG4_chebRep hl).coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg
  have hSG_nn : 0 ≤ S_G := tsum_nonneg fun _ => by positivity
  let C_lip : ℝ := (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹
  have hClip_pos : 0 < C_lip := by dsimp only [C_lip]; positivity
  let K_cont : ℝ := (Cp1 * qHermiteConst lam) ^ 3 * (C1s * C10) * S_G ^ 2
  have hKcont_nn : 0 ≤ K_cont := by dsimp only [K_cont]; positivity
  let M_fac : ℝ := max (2 * (qHermiteConst lam) ^ 4) ((qHermiteConst lam) ^ 4) + 1
  have hMfac_pos : 0 < M_fac := by dsimp only [M_fac]; positivity
  let D_fac : ℝ := (qHermiteConst lam) ^ 3 * C_lip + 1
  have hDfac_pos : 0 < D_fac := by dsimp only [D_fac]; positivity
  let K_disc : ℝ := 5 * D_fac * M_fac ^ 4 * S_G ^ 2
  have hKdisc_nn : 0 ≤ K_disc := by dsimp only [K_disc]; positivity
  let C_5 : ℝ := K_cont + K_disc + 1
  refine ⟨C_5, by dsimp only [C_5]; positivity,
    fun {J₀ J} hJ₀ hJ {τ b} hτ hb hθ1 c {M} hM hc h ξ => ?_⟩
  intro slotM slotN M5
  have hτ0 : 0 ≤ τ := by linarith
  have hθpos : 0 < τ * b := mul_pos (by linarith) hb
  have hJ₀pos : (0 : ℝ) < J₀ := Nat.cast_pos.mpr hJ₀
  let box (l : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (l i + 1)
  let maj (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    (|(nativeG4_chebRep hl).coeff p.1| * ∏ i : Fin 4, ((p.1 i : ℝ) + 1) ^ P_deg) *
    (|(nativeG4_chebRep hl).coeff p.2| * ∏ j : Fin 4, ((p.2 j : ℝ) + 1) ^ P_deg)
  have hsum_maj : Summable maj := hsumG.mul_of_nonneg hsumG (fun _ => by positivity) (fun _ => by positivity)
  have htsum_maj : (∑' p, maj p) = S_G ^ 2 := by
    have hsumGn : Summable (fun l : Fin 4 → ℕ => ‖|(nativeG4_chebRep hl).coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg‖) :=
      hsumG.congr fun l => (Real.norm_of_nonneg (by positivity)).symm
    dsimp only [maj, S_G]
    rw [sq, tsum_mul_tsum_of_summable_norm hsumGn hsumGn]
  have hsum_tCont : ∀ α m n, Summable (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) => fiveVarTCont hl hJ₀ τ b σ i_out α m n p.1 p.2) :=
    fun α m n => Summable.of_norm_bounded (hsum_maj.mul_left (M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5)) fun p => by
      rw [Real.norm_eq_abs]
      exact (fiveVar_tDisc_tCont_bounds hl s σ i_out hJ₀ hJ hτ0 hb h α m n p.1 p.2).2.1.trans_eq (by dsimp only [maj]; rw [mul_assoc])
  -- Split `M5 = M5_cont + (M5 - M5_cont)`!
  let M5_cont (m n : HeadIdx4 h) : ℂ :=
    ∑ α : Fin 5 → Fin J₀, c α * ((∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ), fiveVarTCont hl hJ₀ τ b σ i_out α m n p.1 p.2 : ℝ) : ℂ)
  -- Part A (fine-grid discretization error):
  have hM5_diff_entry : ∀ m n : HeadIdx4 h,
      ‖M5 m n - M5_cont m n‖ ≤ K_disc * M * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ := fun m n =>
    fiveVar_disc_sub_cont_entry_le hl s σ i_out hJ₀ hJ hτ0 hb c hM hc h m n
  have hdiff_op : hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (M5 m n - M5_cont m n) * ξ n) ≤
      K_disc * M * ((h : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl hJ * hsNorm s ξ := by
    have h1 := op_hsNorm_le_of_entry_bound s h (fun m n => M5 m n - M5_cont m n)
      (by have := coarseMeshDiam_nonneg hl hJ; positivity) hM5_diff_entry ξ
    refine h1.trans_eq ?_
    rw [show 4 * s + 37 = 29 + (4 * s + 8) by omega, pow_add]
    generalize ((h : ℝ) + 1) = H1; ring
  -- Part B (zero-`h`-loss, zero-`J₀`-loss Schur bound on `M5_cont`):
  have hcont_op : hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, M5_cont m n * ξ n) ≤
      K_cont * M * (τ * b) ^ (-(4 * s + 16 : ℤ)) * hsNorm s ξ := by
    have hrew : (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, M5_cont m n * ξ n) =
        fun m => ∑ α : Fin 5 → Fin J₀, c α *
          ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ), ∑ n : HeadIdx4 h, ((fiveVarTCont hl hJ₀ τ b σ i_out α m n p.1 p.2 : ℝ) : ℂ) * ξ n := by
      funext m; dsimp only [M5_cont]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      have hsum_c : ∀ n : HeadIdx4 h, Summable (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) => ((fiveVarTCont hl hJ₀ τ b σ i_out α m n p.1 p.2 : ℝ) : ℂ) * ξ n) :=
        fun n => (Complex.ofRealCLM.summable (hsum_tCont α m n)).mul_right (ξ n)
      rw [Summable.tsum_finsetSum (fun n _ => hsum_c n)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [tsum_mul_right, Complex.ofReal_tsum]
    rw [hrew]
    refine (hsNorm_sum_le s Finset.univ _).trans ?_
    have hper_α : ∀ α : Fin 5 → Fin J₀,
        hsNorm s (fun m : HeadIdx4 h => c α *
          ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ), ∑ n : HeadIdx4 h, ((fiveVarTCont hl hJ₀ τ b σ i_out α m n p.1 p.2 : ℝ) : ℂ) * ξ n) ≤
          M * (Cp1 * qHermiteConst lam) ^ 3 * (C1s * C10) * (τ * b) ^ (-(4 * s + 16 : ℤ)) * (J₀ : ℝ)⁻¹ ^ 5 *
            S_G ^ 2 * hsNorm s ξ := by
      intro α
      rw [hsNorm_smul_complex]
      have htsum_le : hsNorm s (fun m : HeadIdx4 h =>
            ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ), ∑ n : HeadIdx4 h, ((fiveVarTCont hl hJ₀ τ b σ i_out α m n p.1 p.2 : ℝ) : ℂ) * ξ n) ≤
          ((Cp1 * qHermiteConst lam) ^ 3 * (C1s * C10) * (τ * b) ^ (-(4 * s + 16 : ℤ)) * (J₀ : ℝ)⁻¹ ^ 5 *
            hsNorm s ξ) * S_G ^ 2 := by
        let B_p (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
          ((Cp1 * qHermiteConst lam) ^ 3 * (C1s * C10) * (τ * b) ^ (-(4 * s + 16 : ℤ)) * (J₀ : ℝ)⁻¹ ^ 5 *
            hsNorm s ξ) * maj p
        have hB_sum : Summable B_p := hsum_maj.mul_left _
        have hB_nn : ∀ p, 0 ≤ B_p p := fun p => by
          dsimp only [B_p, maj]
          have : 0 ≤ (τ * b) ^ (-(4 * s + 16 : ℤ)) := zpow_nonneg hθpos.le _
          have := hsNorm_nonneg s ξ
          positivity
        have hf_sum : ∀ m : HeadIdx4 h,
            Summable (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) => ∑ n : HeadIdx4 h, ((fiveVarTCont hl hJ₀ τ b σ i_out α m n p.1 p.2 : ℝ) : ℂ) * ξ n) :=
          fun m => summable_sum fun n _ => (Complex.ofRealCLM.summable (hsum_tCont α m n)).mul_right (ξ n)
        have hf_le : ∀ p : (Fin 4 → ℕ) × (Fin 4 → ℕ),
            hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, ((fiveVarTCont hl hJ₀ τ b σ i_out α m n p.1 p.2 : ℝ) : ℂ) * ξ n) ≤ B_p p := by
          rintro ⟨l, l'⟩
          have hpull : (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, ((fiveVarTCont hl hJ₀ τ b σ i_out α m n l l' : ℝ) : ℂ) * ξ n) =
              fun m => (((nativeG4_chebRep hl).coeff l * (nativeG4_chebRep hl).coeff l' : ℝ) : ℂ) *
                ∑ r ∈ box l, ∑ r' ∈ box l',
                  (((∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) : ℝ) : ℂ) *
                  ∑ n : HeadIdx4 h, ((∏ k : Fin 5, fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n k : ℝ) : ℂ) * ξ n := by
            funext m; dsimp only [fiveVarTCont, box]
            simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r' _ => ?_
            refine Finset.sum_congr rfl fun n _ => by ring
          rw [hpull, hsNorm_smul_complex, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have hterm_rr' : ∀ r ∈ box l, ∀ r' ∈ box l',
              hsNorm s (fun m : HeadIdx4 h =>
                (((∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) : ℝ) : ℂ) *
                ∑ n : HeadIdx4 h, ((∏ k : Fin 5, fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n k : ℝ) : ℂ) * ξ n) ≤
              ((Cp1 * qHermiteConst lam) ^ 3 * (C1s * C10) * (τ * b) ^ (-(4 * s + 16 : ℤ)) * (J₀ : ℝ)⁻¹ ^ 5 *
                (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5))) * hsNorm s ξ := by
            intro r hr r' hr'
            rw [hsNorm_smul_complex, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            have hc1 : |∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)| ≤ 1 := by
              rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (l i) (r i)
            have hc2 : |∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)| ≤ 1 := by
              rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => chebToQHCoeff_abs_le_one hl (l' j) (r' j)
            let K1d (i : Fin 4) (j q : ℕ) : ℂ :=
              if i = i_out then
                (if j ≤ h then (pmCellCoeff hl hJ₀ τ b (α i_out.castSucc) (r i_out) j : ℂ) else 0) *
                (if q ≤ h then (pmCellCoeff hl hJ₀ τ b (α 4) (r' (σ i_out)) q : ℂ) else 0)
              else
                ((∑ p ∈ Finset.range (r i + r' (σ i) + 1), tripleQH hl (r i) (r' (σ i)) p *
                  pmPairKernel hl hJ₀ τ b (α i.castSucc) p j q : ℝ) : ℂ)
            let B1d (i : Fin 4) : ℝ :=
              if i = i_out then
                (C1s * ((r i_out : ℝ) + 1) ^ (s + 2) * (τ * b) ^ (-(s + 2 : ℤ)) * (J₀ : ℝ)⁻¹) *
                (C10 * ((r' (σ i_out) : ℝ) + 1) ^ 2 * (τ * b) ^ (-(2 : ℤ)) * (J₀ : ℝ)⁻¹)
              else
                Cp1 * qHermiteConst lam * ((r i : ℝ) + 1) ^ (s + 6) * ((r' (σ i) : ℝ) + 1) ^ (s + 5) *
                  (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹
            have hfac_eq : ∀ m n : HeadIdx4 h,
                ((∏ k : Fin 5, fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n k : ℝ) : ℂ) = ∏ i : Fin 4, K1d i (m.val i) (n.val (σ i)) := fun m n => by
              rw [Fin.prod_univ_castSucc, Complex.ofReal_mul, Complex.ofReal_prod]
              have h4 : fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n (Fin.last 4) = pmCellCoeff hl hJ₀ τ b (α 4) (r' (σ i_out)) (n.val (σ i_out)) := by
                dsimp only [fiveVarFacCont]; rw [dif_neg (by simp)]
              rw [h4, ← Finset.mul_prod_erase Finset.univ (fun i : Fin 4 => (fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n i.castSucc : ℂ)) (Finset.mem_univ i_out),
                ← Finset.mul_prod_erase Finset.univ (fun i : Fin 4 => K1d i (m.val i) (n.val (σ i))) (Finset.mem_univ i_out)]
              have hm_le : m.val i_out ≤ h :=
                (Finset.single_le_sum (f := fun t => m.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i_out)).trans
                  (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp m.property)
              have hn_le : n.val (σ i_out) ≤ h :=
                (Finset.single_le_sum (f := fun t => n.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (σ i_out))).trans
                  (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp n.property)
              have hout : (fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n i_out.castSucc : ℂ) * (pmCellCoeff hl hJ₀ τ b (α 4) (r' (σ i_out)) (n.val (σ i_out)) : ℂ) =
                  K1d i_out (m.val i_out) (n.val (σ i_out)) := by
                dsimp only [fiveVarFacCont, K1d]
                have hlt : (i_out.castSucc : Fin 5).val < 4 := i_out.isLt
                rw [dif_pos hlt, show (⟨(i_out.castSucc : Fin 5).val, hlt⟩ : Fin 4) = i_out from Fin.ext rfl,
                  if_pos rfl, if_pos rfl, if_pos hm_le, if_pos hn_le]
              have hrest : (∏ i ∈ Finset.univ.erase i_out, (fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n i.castSucc : ℂ)) =
                  ∏ i ∈ Finset.univ.erase i_out, K1d i (m.val i) (n.val (σ i)) := by
                refine Finset.prod_congr rfl fun i hi => ?_
                have hne : i ≠ i_out := (Finset.mem_erase.mp hi).1
                dsimp only [fiveVarFacCont, K1d]
                have hlt : (i.castSucc : Fin 5).val < 4 := i.isLt
                rw [dif_pos hlt, show (⟨(i.castSucc : Fin 5).val, hlt⟩ : Fin 4) = i from Fin.ext rfl,
                  if_neg hne, if_neg hne]
              rw [hrest, ← hout]; ring
            have hB1d_nn : ∀ i : Fin 4, 0 ≤ B1d i := fun i => by
              dsimp only [B1d]
              have : 0 ≤ (τ * b) ^ (-(s + 2 : ℤ)) := zpow_nonneg hθpos.le _
              have : 0 ≤ (τ * b) ^ (-(2 : ℤ)) := zpow_nonneg hθpos.le _
              have : 0 ≤ (τ * b) ^ (-(s + 4 : ℤ)) := zpow_nonneg hθpos.le _
              split_ifs <;> positivity
            have hsch1d : ∀ i : Fin 4,
                (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K1d i j.val q.val‖ ≤ B1d i) ∧
                (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K1d i j.val q.val‖ ≤ B1d i) := fun i => by
              by_cases hi : i = i_out
              · subst i
                let α_c (j : ℕ) : ℂ := if j ≤ h then (pmCellCoeff hl hJ₀ τ b (α i_out.castSucc) (r i_out) j : ℂ) else 0
                let β_c (q : ℕ) : ℂ := if q ≤ h then (pmCellCoeff hl hJ₀ τ b (α 4) (r' (σ i_out)) q : ℂ) else 0
                have hα_s : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ s * ‖α_c j‖) :=
                  summable_of_ne_finset_zero (s := Finset.range (h + 1)) fun j hj => by
                    have hgt : ¬ j ≤ h := by simp [Finset.mem_range] at hj; omega
                    simp [α_c, if_neg hgt]
                have hβ_s : Summable (fun q : ℕ => ‖β_c q‖) :=
                  summable_of_ne_finset_zero (s := Finset.range (h + 1)) fun q hq => by
                    have hgt : ¬ q ≤ h := by simp [Finset.mem_range] at hq; omega
                    simp [β_c, if_neg hgt]
                have hA_le : (∑' j : ℕ, ((j : ℝ) + 1) ^ s * ‖α_c j‖) ≤
                    C1s * ((r i_out : ℝ) + 1) ^ (s + 2) * (τ * b) ^ (-(s + 2 : ℤ)) * (J₀ : ℝ)⁻¹ := by
                  rw [tsum_eq_sum (s := Finset.range (h + 1)) fun j hj => by
                    have hgt : ¬ j ≤ h := by simp [Finset.mem_range] at hj; omega
                    simp [α_c, if_neg hgt]]
                  have heq : (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ s * ‖α_c j‖) =
                      ∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ s * |pmCellCoeff hl hJ₀ τ b (α i_out.castSucc) (r i_out) j| :=
                    Finset.sum_congr rfl fun j hj => by
                      have hle : j ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                      simp [α_c, if_pos hle]
                  rw [heq]; exact hpmCell_s hJ₀ hτ hb hθ1 h (α i_out.castSucc) (r i_out)
                have hB_le : (∑' q : ℕ, ‖β_c q‖) ≤
                    C10 * ((r' (σ i_out) : ℝ) + 1) ^ 2 * (τ * b) ^ (-(2 : ℤ)) * (J₀ : ℝ)⁻¹ := by
                  rw [tsum_eq_sum (s := Finset.range (h + 1)) fun q hq => by
                    have hgt : ¬ q ≤ h := by simp [Finset.mem_range] at hq; omega
                    simp [β_c, if_neg hgt]]
                  have heq : (∑ q ∈ Finset.range (h + 1), ‖β_c q‖) =
                      ∑ q ∈ Finset.range (h + 1), ((q : ℝ) + 1) ^ 0 * |pmCellCoeff hl hJ₀ τ b (α 4) (r' (σ i_out)) q| :=
                    Finset.sum_congr rfl fun q hq => by
                      have hle : q ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
                      simp [β_c, if_pos hle]
                  rw [heq]; simpa using hpmCell_0 hJ₀ hτ hb hθ1 h (α 4) (r' (σ i_out))
                have hr1 := rank1_1d_weighted_schur s h α_c β_c hα_s hβ_s hA_le hB_le
                simpa only [K1d, B1d, if_pos rfl, α_c, β_c] using hr1
              · have hpt_norm : ∀ j q : ℕ,
                    ‖K1d i j q‖ ≤ ∑ p ∈ Finset.range (r i + r' (σ i) + 1),
                      |tripleQH hl (r i) (r' (σ i)) p| * ‖(pmPairKernel hl hJ₀ τ b (α i.castSucc) p j q : ℂ)‖ := fun j q => by
                  dsimp only [K1d]; rw [if_neg hi, Complex.norm_real, Real.norm_eq_abs]
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
                  rw [abs_mul, Complex.norm_real, Real.norm_eq_abs]
                have hbound_p : ∀ p ∈ Finset.range (r i + r' (σ i) + 1),
                    |tripleQH hl (r i) (r' (σ i)) p| *
                      (Cp1 * ((p : ℝ) + 1) ^ (s + 4) * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹) ≤
                    Cp1 * qHermiteConst lam * ((r i : ℝ) + 1) ^ (s + 5) * ((r' (σ i) : ℝ) + 1) ^ (s + 4) *
                      (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹ := fun p hp => by
                  have hple : p ≤ r i + r' (σ i) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
                  have hpprod : ((p : ℝ) + 1) ≤ ((r i : ℝ) + 1) * ((r' (σ i) : ℝ) + 1) := by
                    have h1 : (p : ℝ) ≤ (r i : ℝ) + (r' (σ i) : ℝ) := by exact_mod_cast hple
                    nlinarith [Nat.cast_nonneg (α := ℝ) (r i), Nat.cast_nonneg (α := ℝ) (r' (σ i))]
                  have hppow : ((p : ℝ) + 1) ^ (s + 4) ≤ ((r i : ℝ) + 1) ^ (s + 4) * ((r' (σ i) : ℝ) + 1) ^ (s + 4) := by
                    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hpprod (s + 4)
                  have hθnn : (0 : ℝ) ≤ (τ * b) ^ (-(s + 4 : ℤ)) := zpow_nonneg hθpos.le _
                  calc |tripleQH hl (r i) (r' (σ i)) p| * (Cp1 * ((p : ℝ) + 1) ^ (s + 4) * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹)
                      ≤ (qHermiteConst lam * ((r i : ℝ) + 1)) *
                          (Cp1 * (((r i : ℝ) + 1) ^ (s + 4) * ((r' (σ i) : ℝ) + 1) ^ (s + 4)) * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹) :=
                        mul_le_mul (tripleQH_abs_le hl (r i) (r' (σ i)) p) (by gcongr) (by positivity) (by positivity)
                    _ = Cp1 * qHermiteConst lam * ((r i : ℝ) + 1) ^ (s + 5) * ((r' (σ i) : ℝ) + 1) ^ (s + 4) *
                          (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹ := by
                        rw [show s + 5 = (s + 4) + 1 by omega, pow_succ]; ring
                have hc_card : ((r i + r' (σ i) + 1 : ℕ) : ℝ) ≤ ((r i : ℝ) + 1) * ((r' (σ i) : ℝ) + 1) := by
                  push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (r i), Nat.cast_nonneg (α := ℝ) (r' (σ i))]
                have hθnn : (0 : ℝ) ≤ (τ * b) ^ (-(s + 4 : ℤ)) := zpow_nonneg hθpos.le _
                constructor
                · intro j
                  calc ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K1d i j.val q.val‖
                      ≤ ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
                          ∑ p ∈ Finset.range (r i + r' (σ i) + 1),
                            |tripleQH hl (r i) (r' (σ i)) p| * ‖(pmPairKernel hl hJ₀ τ b (α i.castSucc) p j.val q.val : ℂ)‖ :=
                        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hpt_norm j.val q.val) (by positivity)
                    _ = ∑ p ∈ Finset.range (r i + r' (σ i) + 1), |tripleQH hl (r i) (r' (σ i)) p| *
                          ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
                            ‖(pmPairKernel hl hJ₀ τ b (α i.castSucc) p j.val q.val : ℂ)‖ := by
                        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
                    _ ≤ ∑ _p ∈ Finset.range (r i + r' (σ i) + 1),
                          (Cp1 * qHermiteConst lam * ((r i : ℝ) + 1) ^ (s + 5) * ((r' (σ i) : ℝ) + 1) ^ (s + 4) *
                            (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹) :=
                        Finset.sum_le_sum fun p hp =>
                          (mul_le_mul_of_nonneg_left ((hpmPair hJ₀ hτ hb hθ1 h (α i.castSucc) p).1 j) (abs_nonneg _)).trans
                            (hbound_p p hp)
                    _ ≤ B1d i := by
                        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [B1d]; rw [if_neg hi]
                        calc _ ≤ (((r i : ℝ) + 1) * ((r' (σ i) : ℝ) + 1)) *
                              (Cp1 * qHermiteConst lam * ((r i : ℝ) + 1) ^ (s + 5) * ((r' (σ i) : ℝ) + 1) ^ (s + 4) *
                                (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹) := by gcongr
                          _ = _ := by rw [show s + 6 = (s + 5) + 1 by omega, show s + 5 = (s + 4) + 1 by omega, pow_succ, pow_succ]; ring
                · intro q
                  calc ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K1d i j.val q.val‖
                      ≤ ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
                          ∑ p ∈ Finset.range (r i + r' (σ i) + 1),
                            |tripleQH hl (r i) (r' (σ i)) p| * ‖(pmPairKernel hl hJ₀ τ b (α i.castSucc) p j.val q.val : ℂ)‖ :=
                        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpt_norm j.val q.val) (by positivity)
                    _ = ∑ p ∈ Finset.range (r i + r' (σ i) + 1), |tripleQH hl (r i) (r' (σ i)) p| *
                          ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
                            ‖(pmPairKernel hl hJ₀ τ b (α i.castSucc) p j.val q.val : ℂ)‖ := by
                        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
                    _ ≤ ∑ _p ∈ Finset.range (r i + r' (σ i) + 1),
                          (Cp1 * qHermiteConst lam * ((r i : ℝ) + 1) ^ (s + 5) * ((r' (σ i) : ℝ) + 1) ^ (s + 4) *
                            (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹) :=
                        Finset.sum_le_sum fun p hp =>
                          (mul_le_mul_of_nonneg_left ((hpmPair hJ₀ hτ hb hθ1 h (α i.castSucc) p).2 q) (abs_nonneg _)).trans
                            (hbound_p p hp)
                    _ ≤ B1d i := by
                        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [B1d]; rw [if_neg hi]
                        calc _ ≤ (((r i : ℝ) + 1) * ((r' (σ i) : ℝ) + 1)) *
                              (Cp1 * qHermiteConst lam * ((r i : ℝ) + 1) ^ (s + 5) * ((r' (σ i) : ℝ) + 1) ^ (s + 4) *
                                (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹) := by gcongr
                          _ = _ := by rw [show s + 6 = (s + 5) + 1 by omega, show s + 5 = (s + 4) + 1 by omega, pow_succ, pow_succ]; ring
            have hten := tensor_hs_op_bound s h σ K1d B1d hB1d_nn (fun i => (hsch1d i).1) (fun i => (hsch1d i).2) ξ
            simp_rw [← hfac_eq] at hten
            have hrl : ∀ i, ((r i : ℝ) + 1) ≤ ((l i : ℝ) + 1) := fun i => by
              have hi : r i ≤ l i := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr i))
              exact_mod_cast Nat.add_le_add_right hi 1
            have hr'l : ∀ j, ((r' j : ℝ) + 1) ≤ ((l' j : ℝ) + 1) := fun j => by
              have hj : r' j ≤ l' j := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr' j))
              exact_mod_cast Nat.add_le_add_right hj 1
            have hprod_B : (∏ i : Fin 4, B1d i) ≤
                (Cp1 * qHermiteConst lam) ^ 3 * (C1s * C10) * (τ * b) ^ (-(4 * s + 16 : ℤ)) * (J₀ : ℝ)⁻¹ ^ 5 *
                  (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) := by
              rw [← Finset.mul_prod_erase Finset.univ B1d (Finset.mem_univ i_out)]
              have hBout : B1d i_out ≤
                  (C1s * C10) * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹ ^ 2 *
                    ((l i_out : ℝ) + 1) ^ (s + 6) * ((l' (σ i_out) : ℝ) + 1) ^ (s + 5) := by
                dsimp only [B1d]; rw [if_pos rfl]
                have h1 : ((r i_out : ℝ) + 1) ^ (s + 2) ≤ ((l i_out : ℝ) + 1) ^ (s + 6) :=
                  (pow_le_pow_left₀ (by positivity) (hrl i_out) (s + 2)).trans
                    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l i_out)]) (by omega))
                have h2 : ((r' (σ i_out) : ℝ) + 1) ^ 2 ≤ ((l' (σ i_out) : ℝ) + 1) ^ (s + 5) :=
                  (pow_le_pow_left₀ (by positivity) (hr'l (σ i_out)) 2).trans
                    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l' (σ i_out))]) (by omega))
                have hz : (τ * b) ^ (-(s + 2 : ℤ)) * (τ * b) ^ (-(2 : ℤ)) = (τ * b) ^ (-(s + 4 : ℤ)) := by
                  rw [← zpow_add₀ hθpos.ne']; apply congrArg (HPow.hPow (τ * b)); omega
                have hθnn : (0 : ℝ) ≤ (τ * b) ^ (-(s + 4 : ℤ)) := zpow_nonneg hθpos.le _
                calc _ = (C1s * C10) * ((τ * b) ^ (-(s + 2 : ℤ)) * (τ * b) ^ (-(2 : ℤ))) * (J₀ : ℝ)⁻¹ ^ 2 *
                      ((r i_out : ℝ) + 1) ^ (s + 2) * ((r' (σ i_out) : ℝ) + 1) ^ 2 := by ring
                  _ = (C1s * C10) * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹ ^ 2 *
                      ((r i_out : ℝ) + 1) ^ (s + 2) * ((r' (σ i_out) : ℝ) + 1) ^ 2 := by rw [hz]
                  _ ≤ _ := by gcongr
              have hBrest : (∏ i ∈ Finset.univ.erase i_out, B1d i) ≤
                  (Cp1 * qHermiteConst lam) ^ 3 * (τ * b) ^ (-(3 * s + 12 : ℤ)) * (J₀ : ℝ)⁻¹ ^ 3 *
                    (∏ i ∈ Finset.univ.erase i_out, ((l i : ℝ) + 1) ^ (s + 6)) *
                    (∏ i ∈ Finset.univ.erase i_out, ((l' (σ i) : ℝ) + 1) ^ (s + 5)) := by
                have hpt_r : ∀ i ∈ Finset.univ.erase i_out, B1d i ≤
                    (Cp1 * qHermiteConst lam * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹) *
                      ((l i : ℝ) + 1) ^ (s + 6) * ((l' (σ i) : ℝ) + 1) ^ (s + 5) := fun i hi => by
                  dsimp only [B1d]; rw [if_neg (Finset.mem_erase.mp hi).1]
                  have h1 : ((r i : ℝ) + 1) ^ (s + 6) ≤ ((l i : ℝ) + 1) ^ (s + 6) := pow_le_pow_left₀ (by positivity) (hrl i) (s + 6)
                  have h2 : ((r' (σ i) : ℝ) + 1) ^ (s + 5) ≤ ((l' (σ i) : ℝ) + 1) ^ (s + 5) := pow_le_pow_left₀ (by positivity) (hr'l (σ i)) (s + 5)
                  have hθnn : (0 : ℝ) ≤ (τ * b) ^ (-(s + 4 : ℤ)) := zpow_nonneg hθpos.le _
                  calc _ = (Cp1 * qHermiteConst lam * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹) *
                        ((r i : ℝ) + 1) ^ (s + 6) * ((r' (σ i) : ℝ) + 1) ^ (s + 5) := by ring
                    _ ≤ _ := by gcongr
                refine (Finset.prod_le_prod (fun i _ => hB1d_nn i) hpt_r).trans_eq ?_
                rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
                  Finset.card_erase_of_mem (Finset.mem_univ i_out), Finset.card_univ, Fintype.card_fin]
                have hz3 : ((τ * b) ^ (-(s + 4 : ℤ))) ^ 3 = (τ * b) ^ (-(3 * s + 12 : ℤ)) := by
                  rw [← zpow_natCast ((τ * b) ^ (-(s + 4 : ℤ))) 3, ← _root_.zpow_mul]
                  apply congrArg (HPow.hPow (τ * b)); push_cast; ring
                calc _ = (Cp1 * qHermiteConst lam) ^ 3 * ((τ * b) ^ (-(s + 4 : ℤ))) ^ 3 * (J₀ : ℝ)⁻¹ ^ 3 *
                      (∏ i ∈ Finset.univ.erase i_out, ((l i : ℝ) + 1) ^ (s + 6)) *
                      (∏ i ∈ Finset.univ.erase i_out, ((l' (σ i) : ℝ) + 1) ^ (s + 5)) := by ring
                  _ = _ := by rw [hz3]
              have hz4 : (τ * b) ^ (-(s + 4 : ℤ)) * (τ * b) ^ (-(3 * s + 12 : ℤ)) = (τ * b) ^ (-(4 * s + 16 : ℤ)) := by
                rw [← zpow_add₀ hθpos.ne']; apply congrArg (HPow.hPow (τ * b)); omega
              have hl_full : ((l i_out : ℝ) + 1) ^ (s + 6) *
                  (∏ i ∈ Finset.univ.erase i_out, ((l i : ℝ) + 1) ^ (s + 6)) =
                  ∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6) :=
                Finset.mul_prod_erase Finset.univ (fun i : Fin 4 => ((l i : ℝ) + 1) ^ (s + 6)) (Finset.mem_univ i_out)
              have hl'_full : ((l' (σ i_out) : ℝ) + 1) ^ (s + 5) *
                  (∏ i ∈ Finset.univ.erase i_out, ((l' (σ i) : ℝ) + 1) ^ (s + 5)) =
                  ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5) :=
                (Finset.mul_prod_erase Finset.univ (fun i : Fin 4 => ((l' (σ i) : ℝ) + 1) ^ (s + 5)) (Finset.mem_univ i_out)).trans
                  (Equiv.prod_comp σ (fun j : Fin 4 => ((l' j : ℝ) + 1) ^ (s + 5)))
              calc B1d i_out * ∏ i ∈ Finset.univ.erase i_out, B1d i
                  ≤ _ := mul_le_mul hBout hBrest (Finset.prod_nonneg fun i _ => hB1d_nn i) (by
                    have : 0 ≤ (τ * b) ^ (-(s + 4 : ℤ)) := zpow_nonneg hθpos.le _; positivity)
                _ = (Cp1 * qHermiteConst lam) ^ 3 * (C1s * C10) *
                      ((τ * b) ^ (-(s + 4 : ℤ)) * (τ * b) ^ (-(3 * s + 12 : ℤ))) * (J₀ : ℝ)⁻¹ ^ 5 *
                      (((l i_out : ℝ) + 1) ^ (s + 6) * ∏ i ∈ Finset.univ.erase i_out, ((l i : ℝ) + 1) ^ (s + 6)) *
                      (((l' (σ i_out) : ℝ) + 1) ^ (s + 5) * ∏ i ∈ Finset.univ.erase i_out, ((l' (σ i) : ℝ) + 1) ^ (s + 5)) := by ring
                _ = _ := by rw [hz4, hl_full, hl'_full]
            calc |∏ i, chebToQHCoeff hl (l i) (r i)| * |∏ j, chebToQHCoeff hl (l' j) (r' j)| * hsNorm s _
                ≤ 1 * 1 * ((∏ i : Fin 4, B1d i) * hsNorm s ξ) :=
                  mul_le_mul (mul_le_mul hc1 hc2 (abs_nonneg _) zero_le_one) hten (hsNorm_nonneg s _) (by norm_num)
              _ ≤ ((Cp1 * qHermiteConst lam) ^ 3 * (C1s * C10) * (τ * b) ^ (-(4 * s + 16 : ℤ)) * (J₀ : ℝ)⁻¹ ^ 5 *
                    (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5))) * hsNorm s ξ := by
                  rw [one_mul, one_mul]; exact mul_le_mul_of_nonneg_right hprod_B (hsNorm_nonneg s ξ)
          have hcard_box : ∀ q : Fin 4 → ℕ, ((box q).card : ℝ) = ∏ i : Fin 4, ((q i : ℝ) + 1) := fun q => by
            dsimp only [box]; rw [Fintype.card_piFinset]; push_cast
            refine Finset.prod_congr rfl fun i _ => by simp
          have hsum_box : hsNorm s (fun m : HeadIdx4 h =>
                ∑ r ∈ box l, ∑ r' ∈ box l',
                  (((∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) : ℝ) : ℂ) *
                  ∑ n : HeadIdx4 h, ((∏ k : Fin 5, fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n k : ℝ) : ℂ) * ξ n) ≤
              (∏ i, ((l i : ℝ) + 1)) * ((∏ j, ((l' j : ℝ) + 1)) *
                (((Cp1 * qHermiteConst lam) ^ 3 * (C1s * C10) * (τ * b) ^ (-(4 * s + 16 : ℤ)) * (J₀ : ℝ)⁻¹ ^ 5 *
                  (∏ i, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j, ((l' j : ℝ) + 1) ^ (s + 5))) * hsNorm s ξ)) := by
            calc _ ≤ ∑ r ∈ box l, hsNorm s (fun m : HeadIdx4 h => ∑ r' ∈ box l',
                    (((∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) : ℝ) : ℂ) *
                    ∑ n : HeadIdx4 h, ((∏ k : Fin 5, fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n k : ℝ) : ℂ) * ξ n) :=
                  hsNorm_sum_le s (box l) _
              _ ≤ ∑ r ∈ box l, ∑ r' ∈ box l', hsNorm s (fun m : HeadIdx4 h =>
                    (((∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) : ℝ) : ℂ) *
                    ∑ n : HeadIdx4 h, ((∏ k : Fin 5, fiveVarFacCont hl hJ₀ τ b σ i_out α r r' m n k : ℝ) : ℂ) * ξ n) :=
                  Finset.sum_le_sum fun r _ => hsNorm_sum_le s (box l') _
              _ ≤ ∑ _r ∈ box l, ∑ _r' ∈ box l',
                    ((Cp1 * qHermiteConst lam) ^ 3 * (C1s * C10) * (τ * b) ^ (-(4 * s + 16 : ℤ)) * (J₀ : ℝ)⁻¹ ^ 5 *
                      (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5))) * hsNorm s ξ :=
                  Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' => hterm_rr' r hr r' hr'
              _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, hcard_box]
          have hpl : (∏ i : Fin 4, ((l i : ℝ) + 1)) * (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) ≤
              ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
            rw [show ((l i : ℝ) + 1) * ((l i : ℝ) + 1) ^ (s + 6) = ((l i : ℝ) + 1) ^ (s + 7) by rw [mul_comm, ← pow_succ]]
            exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l i)]) (by dsimp only [P_deg]; omega)
          have hpl' : (∏ j : Fin 4, ((l' j : ℝ) + 1)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) ≤
              ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ P_deg := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => ?_
            rw [show ((l' j : ℝ) + 1) * ((l' j : ℝ) + 1) ^ (s + 5) = ((l' j : ℝ) + 1) ^ (s + 6) by rw [mul_comm, ← pow_succ]]
            exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l' j)]) (by dsimp only [P_deg]; omega)
          have hθnn : (0 : ℝ) ≤ (τ * b) ^ (-(4 * s + 16 : ℤ)) := zpow_nonneg hθpos.le _
          have hξnn : 0 ≤ hsNorm s ξ := hsNorm_nonneg s ξ
          dsimp only [B_p, maj]
          calc |(nativeG4_chebRep hl).coeff l| * |(nativeG4_chebRep hl).coeff l'| * hsNorm s _
              ≤ |(nativeG4_chebRep hl).coeff l| * |(nativeG4_chebRep hl).coeff l'| *
                  ((∏ i, ((l i : ℝ) + 1)) * ((∏ j, ((l' j : ℝ) + 1)) *
                    (((Cp1 * qHermiteConst lam) ^ 3 * (C1s * C10) * (τ * b) ^ (-(4 * s + 16 : ℤ)) * (J₀ : ℝ)⁻¹ ^ 5 *
                      (∏ i, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j, ((l' j : ℝ) + 1) ^ (s + 5))) * hsNorm s ξ))) :=
                mul_le_mul_of_nonneg_left hsum_box (by positivity)
            _ = ((Cp1 * qHermiteConst lam) ^ 3 * (C1s * C10) * (τ * b) ^ (-(4 * s + 16 : ℤ)) * (J₀ : ℝ)⁻¹ ^ 5 * hsNorm s ξ) *
                  ((|(nativeG4_chebRep hl).coeff l| * ((∏ i, ((l i : ℝ) + 1)) * (∏ i, ((l i : ℝ) + 1) ^ (s + 6)))) *
                   (|(nativeG4_chebRep hl).coeff l'| * ((∏ j, ((l' j : ℝ) + 1)) * (∏ j, ((l' j : ℝ) + 1) ^ (s + 5))))) := by ring
            _ ≤ _ := by gcongr
        calc hsNorm s _ ≤ ∑' p, B_p p := hsNorm_tsum_le s _ B_p hf_sum hB_sum hB_nn hf_le
          _ = ((Cp1 * qHermiteConst lam) ^ 3 * (C1s * C10) * (τ * b) ^ (-(4 * s + 16 : ℤ)) * (J₀ : ℝ)⁻¹ ^ 5 * hsNorm s ξ) * S_G ^ 2 := by
              dsimp only [B_p]; rw [tsum_mul_left, htsum_maj]
      exact (mul_le_mul (hc α) htsum_le (hsNorm_nonneg s _) hM).trans_eq (by ring)
    have hcard5 : (Fintype.card (Fin 5 → Fin J₀) : ℝ) = (J₀ : ℝ) ^ 5 := by simp
    have hJ₀ne : (J₀ : ℝ) ≠ 0 := hJ₀pos.ne'
    calc ∑ α : Fin 5 → Fin J₀, hsNorm s _
        ≤ ∑ _α : Fin 5 → Fin J₀,
            (M * (Cp1 * qHermiteConst lam) ^ 3 * (C1s * C10) * (τ * b) ^ (-(4 * s + 16 : ℤ)) * (J₀ : ℝ)⁻¹ ^ 5 *
              S_G ^ 2 * hsNorm s ξ) := Finset.sum_le_sum fun α _ => hper_α α
      _ = (J₀ : ℝ) ^ 5 * (M * (Cp1 * qHermiteConst lam) ^ 3 * (C1s * C10) * (τ * b) ^ (-(4 * s + 16 : ℤ)) *
            (J₀ : ℝ)⁻¹ ^ 5 * S_G ^ 2 * hsNorm s ξ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard5]
      _ = K_cont * M * (τ * b) ^ (-(4 * s + 16 : ℤ)) * hsNorm s ξ := by
          dsimp only [K_cont]; field_simp [hJ₀ne]
  -- Combine Part A and Part B via triangle inequality!
  have hsplit_v : (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, M5 m n * ξ n) =
      fun m => (∑ n : HeadIdx4 h, M5_cont m n * ξ n) + (∑ n : HeadIdx4 h, (M5 m n - M5_cont m n) * ξ n) := by
    funext m; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ => by ring
  rw [hsplit_v]
  refine (hsNorm_add_le s _ _).trans ((add_le_add hcont_op hdiff_op).trans ?_)
  have hθnn : (0 : ℝ) ≤ (τ * b) ^ (-(4 * s + 16 : ℤ)) := zpow_nonneg hθpos.le _
  have hd_nn : 0 ≤ coarseMeshDiam hl hJ := coarseMeshDiam_nonneg hl hJ
  have hξnn : 0 ≤ hsNorm s ξ := hsNorm_nonneg s ξ
  dsimp only [C_5]
  nlinarith [mul_nonneg hM (mul_nonneg hθnn hξnn),
    mul_nonneg hM (mul_nonneg (mul_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ (h : ℝ) + 1) (4 * s + 37)) hd_nn) hξnn)]

/-- **Zero-`h`-Loss, Zero-`J₀`-Loss `H^s → H^s` Bound on `sixTermMatOddA` (`wtPM_pos`):**
`hsNorm s (OddA ξ) ≤ C * ε_3^2 * ((τ * b)^{-(4*s + 16)} + (h + 1)^(4*s + 37) * d_fine) * hsNorm s ξ`. -/
theorem sixTerms_OddA_hs_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_oddA : ℝ, 0 < C_oddA ∧ ∀ {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 →
      ∀ (m : List (Fin J₀) → ℂ) {ε_3 : ℝ} (hε3 : 0 ≤ ε_3)
        (hm3 : ∀ α : Fin 3 → Fin J₀, ‖normCumulantArray J₀ m 3 α‖ ≤ ε_3)
        (h : ℕ) (ξ : HeadIdx4 h → ℂ),
        hsNorm s (fun idx₁ : HeadIdx4 h => ∑ idx₂ : HeadIdx4 h,
          sixTermMatOddA hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ * ξ idx₂) ≤
          C_oddA * ε_3 ^ 2 * ((τ * b) ^ (-(4 * s + 16 : ℤ)) + ((h : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl hJ) *
            hsNorm s ξ := by
  obtain ⟨C5, hC5_pos, hfive⟩ := fiveVar_wtPM_hs_op_le hl s (Equiv.swap (1 : Fin 4) 2) (2 : Fin 4)
  refine ⟨16 * C5, by positivity, fun {J₀ J} hJ₀ hJ {τ b} hτ hb hθ1 m {ε_3} hε3 hm3 h ξ => ?_⟩
  let c (α : Fin 5 → Fin J₀) : ℂ :=
    16 * normCumulantArray J₀ m 3 ![α 0, α 4, α 1] * normCumulantArray J₀ m 3 ![α 1, α 3, α 2]
  have hc : ∀ α, ‖c α‖ ≤ 16 * ε_3 ^ 2 := fun α => by
    dsimp only [c]; rw [norm_mul, norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num]
    calc 16 * ‖normCumulantArray J₀ m 3 ![α 0, α 4, α 1]‖ * ‖normCumulantArray J₀ m 3 ![α 1, α 3, α 2]‖
        ≤ 16 * ε_3 * ε_3 := by
          gcongr; exact hm3 _; exact hm3 _
      _ = 16 * ε_3 ^ 2 := by ring
  have h5 := hfive hJ₀ hJ hτ hb hθ1 c (by positivity : 0 ≤ 16 * ε_3 ^ 2) hc h ξ
  -- Identify `sixTermMatOddA` with `M5` via the bijection `(u, v, w, t, t') ↔ (α, a)`!
  have hmat_eq : ∀ idx₁ idx₂ : HeadIdx4 h,
      sixTermMatOddA hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ =
      ∑ α : Fin 5 → Fin J₀, c α *
        ((∑ a : Fin 5 → Fin J,
            fullDressedBasis4 lam idx₁.val (newCellRep hl hJ (a ((0 : Fin 4).castSucc)))
              (newCellRep hl hJ (a ((1 : Fin 4).castSucc)))
              (newCellRep hl hJ (a ((2 : Fin 4).castSucc)))
              (newCellRep hl hJ (a ((3 : Fin 4).castSucc))) *
            fullDressedBasis4 lam idx₂.val
              (newCellRep hl hJ (a (if (0 : Fin 4) = Equiv.swap (1 : Fin 4) 2 2 then (4 : Fin 5) else ((Equiv.swap (1 : Fin 4) 2).symm 0).castSucc)))
              (newCellRep hl hJ (a (if (1 : Fin 4) = Equiv.swap (1 : Fin 4) 2 2 then (4 : Fin 5) else ((Equiv.swap (1 : Fin 4) 2).symm 1).castSucc)))
              (newCellRep hl hJ (a (if (2 : Fin 4) = Equiv.swap (1 : Fin 4) 2 2 then (4 : Fin 5) else ((Equiv.swap (1 : Fin 4) 2).symm 2).castSucc)))
              (newCellRep hl hJ (a (if (3 : Fin 4) = Equiv.swap (1 : Fin 4) 2 2 then (4 : Fin 5) else ((Equiv.swap (1 : Fin 4) 2).symm 3).castSucc))) *
            ∏ k : Fin 5, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ) := fun idx₁ idx₂ => by
    have hcs : (0 : Fin 4).castSucc = (0 : Fin 5) ∧ (1 : Fin 4).castSucc = (1 : Fin 5) ∧
        (2 : Fin 4).castSucc = (2 : Fin 5) ∧ (3 : Fin 4).castSucc = (3 : Fin 5) := by decide
    have hslot : (if (0 : Fin 4) = Equiv.swap (1 : Fin 4) 2 2 then (4 : Fin 5) else ((Equiv.swap (1 : Fin 4) 2).symm 0).castSucc) = 0 ∧
        (if (1 : Fin 4) = Equiv.swap (1 : Fin 4) 2 2 then (4 : Fin 5) else ((Equiv.swap (1 : Fin 4) 2).symm 1).castSucc) = 4 ∧
        (if (2 : Fin 4) = Equiv.swap (1 : Fin 4) 2 2 then (4 : Fin 5) else ((Equiv.swap (1 : Fin 4) 2).symm 2).castSucc) = 1 ∧
        (if (3 : Fin 4) = Equiv.swap (1 : Fin 4) 2 2 then (4 : Fin 5) else ((Equiv.swap (1 : Fin 4) 2).symm 3).castSucc) = 3 := by
      decide
    rw [hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2, hslot.1, hslot.2.1, hslot.2.2.1, hslot.2.2.2]
    let e5 : (Fin 5 → Fin J₀ × Fin J) ≃ ((Fin 5 → Fin J₀) × (Fin 5 → Fin J)) := Equiv.arrowProdEquivProdArrow _ _ _
    let f5 (z : Fin 5 → Fin J₀ × Fin J) : ℂ :=
      c (fun k => (z k).1) *
        ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ (z 0).2) (newCellRep hl hJ (z 1).2)
            (newCellRep hl hJ (z 2).2) (newCellRep hl hJ (z 3).2) *
          fullDressedBasis4 lam idx₂.val (newCellRep hl hJ (z 0).2) (newCellRep hl hJ (z 4).2)
            (newCellRep hl hJ (z 1).2) (newCellRep hl hJ (z 3).2) *
          ∏ k : Fin 5, wtPM_pos hl hJ₀ hJ τ b (z k) : ℝ) : ℂ)
    have hrhs : (∑ α : Fin 5 → Fin J₀, c α *
          ((∑ a : Fin 5 → Fin J,
              fullDressedBasis4 lam idx₁.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1))
                (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
              fullDressedBasis4 lam idx₂.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 4))
                (newCellRep hl hJ (a 1)) (newCellRep hl hJ (a 3)) *
              ∏ k : Fin 5, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ)) =
        ∑ z : Fin 5 → Fin J₀ × Fin J, f5 z := by
      simp_rw [Complex.ofReal_sum, Finset.mul_sum]
      rw [← Fintype.sum_prod_type', ← e5.sum_comp]
      refine Finset.sum_congr rfl fun z _ => rfl
    rw [hrhs]
    -- Biject `(u, v, w, t, t')` with `z = ![u, t, t', v, w]`:
    let eTuple : ((Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J)) ≃
        (Fin 5 → Fin J₀ × Fin J) :=
      { toFun := fun p => ![p.1, p.2.2.2.1, p.2.2.2.2, p.2.1, p.2.2.1]
        invFun := fun z => (z 0, z 3, z 4, z 1, z 2)
        left_inv := fun ⟨u, v, w, t, t'⟩ => rfl
        right_inv := fun z => by funext k; fin_cases k <;> rfl }
    rw [← eTuple.sum_comp]
    unfold sixTermMatOddA
    simp_rw [Finset.mul_sum]
    have h5sum : ∀ g : ((Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J)) → ℂ,
        (∑ p, g p) = ∑ u, ∑ v, ∑ w, ∑ t, ∑ t', g (u, v, w, t, t') := fun g => by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ => by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun _ _ => by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
    rw [h5sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    have h0 : (![u, t, t', v, w] : Fin 5 → Fin J₀ × Fin J) 0 = u := rfl
    have h1 : (![u, t, t', v, w] : Fin 5 → Fin J₀ × Fin J) 1 = t := rfl
    have h2 : (![u, t, t', v, w] : Fin 5 → Fin J₀ × Fin J) 2 = t' := rfl
    have h3 : (![u, t, t', v, w] : Fin 5 → Fin J₀ × Fin J) 3 = v := rfl
    have h4 : (![u, t, t', v, w] : Fin 5 → Fin J₀ × Fin J) 4 = w := rfl
    dsimp only [eTuple, f5, c, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_five]
    simp only [h0, h1, h2, h3, h4, Complex.ofReal_mul]
    ring
  simp_rw [hmat_eq]
  exact h5.trans_eq (by ring)

/-- **Zero-`h`-Loss, Zero-`J₀`-Loss `H^s → H^s` Bound on `sixTermMatOddB` (`wtPM_pos`):**
`hsNorm s (OddB ξ) ≤ C * ε_3^2 * ((τ * b)^{-(4*s + 16)} + (h + 1)^(4*s + 37) * d_fine) * hsNorm s ξ`. -/
theorem sixTerms_OddB_hs_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_oddB : ℝ, 0 < C_oddB ∧ ∀ {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 →
      ∀ (m : List (Fin J₀) → ℂ) {ε_3 : ℝ} (hε3 : 0 ≤ ε_3)
        (hm3 : ∀ α : Fin 3 → Fin J₀, ‖normCumulantArray J₀ m 3 α‖ ≤ ε_3)
        (h : ℕ) (ξ : HeadIdx4 h → ℂ),
        hsNorm s (fun idx₁ : HeadIdx4 h => ∑ idx₂ : HeadIdx4 h,
          sixTermMatOddB hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ * ξ idx₂) ≤
          C_oddB * ε_3 ^ 2 * ((τ * b) ^ (-(4 * s + 16 : ℤ)) + ((h : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl hJ) *
            hsNorm s ξ := by
  obtain ⟨C5, hC5_pos, hfive⟩ := fiveVar_wtPM_hs_op_le hl s (Equiv.swap (1 : Fin 4) 2) (1 : Fin 4)
  refine ⟨16 * C5, by positivity, fun {J₀ J} hJ₀ hJ {τ b} hτ hb hθ1 m {ε_3} hε3 hm3 h ξ => ?_⟩
  let c (α : Fin 5 → Fin J₀) : ℂ :=
    16 * normCumulantArray J₀ m 3 ![α 0, α 2, α 1] * normCumulantArray J₀ m 3 ![α 2, α 4, α 3]
  have hc : ∀ α, ‖c α‖ ≤ 16 * ε_3 ^ 2 := fun α => by
    dsimp only [c]; rw [norm_mul, norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num]
    calc 16 * ‖normCumulantArray J₀ m 3 ![α 0, α 2, α 1]‖ * ‖normCumulantArray J₀ m 3 ![α 2, α 4, α 3]‖
        ≤ 16 * ε_3 * ε_3 := by
          gcongr; exact hm3 _; exact hm3 _
      _ = 16 * ε_3 ^ 2 := by ring
  have h5 := hfive hJ₀ hJ hτ hb hθ1 c (by positivity : 0 ≤ 16 * ε_3 ^ 2) hc h ξ
  have hmat_eq : ∀ idx₁ idx₂ : HeadIdx4 h,
      sixTermMatOddB hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ =
      ∑ α : Fin 5 → Fin J₀, c α *
        ((∑ a : Fin 5 → Fin J,
            fullDressedBasis4 lam idx₁.val (newCellRep hl hJ (a ((0 : Fin 4).castSucc)))
              (newCellRep hl hJ (a ((1 : Fin 4).castSucc)))
              (newCellRep hl hJ (a ((2 : Fin 4).castSucc)))
              (newCellRep hl hJ (a ((3 : Fin 4).castSucc))) *
            fullDressedBasis4 lam idx₂.val
              (newCellRep hl hJ (a (if (0 : Fin 4) = Equiv.swap (1 : Fin 4) 2 1 then (4 : Fin 5) else ((Equiv.swap (1 : Fin 4) 2).symm 0).castSucc)))
              (newCellRep hl hJ (a (if (1 : Fin 4) = Equiv.swap (1 : Fin 4) 2 1 then (4 : Fin 5) else ((Equiv.swap (1 : Fin 4) 2).symm 1).castSucc)))
              (newCellRep hl hJ (a (if (2 : Fin 4) = Equiv.swap (1 : Fin 4) 2 1 then (4 : Fin 5) else ((Equiv.swap (1 : Fin 4) 2).symm 2).castSucc)))
              (newCellRep hl hJ (a (if (3 : Fin 4) = Equiv.swap (1 : Fin 4) 2 1 then (4 : Fin 5) else ((Equiv.swap (1 : Fin 4) 2).symm 3).castSucc))) *
            ∏ k : Fin 5, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ) := fun idx₁ idx₂ => by
    have hcs : (0 : Fin 4).castSucc = (0 : Fin 5) ∧ (1 : Fin 4).castSucc = (1 : Fin 5) ∧
        (2 : Fin 4).castSucc = (2 : Fin 5) ∧ (3 : Fin 4).castSucc = (3 : Fin 5) := by decide
    have hslot : (if (0 : Fin 4) = Equiv.swap (1 : Fin 4) 2 1 then (4 : Fin 5) else ((Equiv.swap (1 : Fin 4) 2).symm 0).castSucc) = 0 ∧
        (if (1 : Fin 4) = Equiv.swap (1 : Fin 4) 2 1 then (4 : Fin 5) else ((Equiv.swap (1 : Fin 4) 2).symm 1).castSucc) = 2 ∧
        (if (2 : Fin 4) = Equiv.swap (1 : Fin 4) 2 1 then (4 : Fin 5) else ((Equiv.swap (1 : Fin 4) 2).symm 2).castSucc) = 4 ∧
        (if (3 : Fin 4) = Equiv.swap (1 : Fin 4) 2 1 then (4 : Fin 5) else ((Equiv.swap (1 : Fin 4) 2).symm 3).castSucc) = 3 := by
      decide
    rw [hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2, hslot.1, hslot.2.1, hslot.2.2.1, hslot.2.2.2]
    let e5 : (Fin 5 → Fin J₀ × Fin J) ≃ ((Fin 5 → Fin J₀) × (Fin 5 → Fin J)) := Equiv.arrowProdEquivProdArrow _ _ _
    let f5 (z : Fin 5 → Fin J₀ × Fin J) : ℂ :=
      c (fun k => (z k).1) *
        ((fullDressedBasis4 lam idx₁.val (newCellRep hl hJ (z 0).2) (newCellRep hl hJ (z 1).2)
            (newCellRep hl hJ (z 2).2) (newCellRep hl hJ (z 3).2) *
          fullDressedBasis4 lam idx₂.val (newCellRep hl hJ (z 0).2) (newCellRep hl hJ (z 2).2)
            (newCellRep hl hJ (z 4).2) (newCellRep hl hJ (z 3).2) *
          ∏ k : Fin 5, wtPM_pos hl hJ₀ hJ τ b (z k) : ℝ) : ℂ)
    have hrhs : (∑ α : Fin 5 → Fin J₀, c α *
          ((∑ a : Fin 5 → Fin J,
              fullDressedBasis4 lam idx₁.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1))
                (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
              fullDressedBasis4 lam idx₂.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 2))
                (newCellRep hl hJ (a 4)) (newCellRep hl hJ (a 3)) *
              ∏ k : Fin 5, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ)) =
        ∑ z : Fin 5 → Fin J₀ × Fin J, f5 z := by
      simp_rw [Complex.ofReal_sum, Finset.mul_sum]
      rw [← Fintype.sum_prod_type', ← e5.sum_comp]
      refine Finset.sum_congr rfl fun z _ => rfl
    rw [hrhs]
    -- Biject `(u, v, w, t, w')` with `z = ![u, w', w, v, t]`:
    let eTuple : ((Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J)) ≃
        (Fin 5 → Fin J₀ × Fin J) :=
      { toFun := fun p => ![p.1, p.2.2.2.2, p.2.2.1, p.2.1, p.2.2.2.1]
        invFun := fun z => (z 0, z 3, z 2, z 4, z 1)
        left_inv := fun ⟨u, v, w, t, w'⟩ => rfl
        right_inv := fun z => by funext k; fin_cases k <;> rfl }
    rw [← eTuple.sum_comp]
    unfold sixTermMatOddB
    simp_rw [Finset.mul_sum]
    have h5sum : ∀ g : ((Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J)) → ℂ,
        (∑ p, g p) = ∑ u, ∑ v, ∑ w, ∑ t, ∑ w', g (u, v, w, t, w') := fun g => by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ => by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun _ _ => by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
    rw [h5sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w' _ => ?_
    have h0 : (![u, w', w, v, t] : Fin 5 → Fin J₀ × Fin J) 0 = u := rfl
    have h1 : (![u, w', w, v, t] : Fin 5 → Fin J₀ × Fin J) 1 = w' := rfl
    have h2 : (![u, w', w, v, t] : Fin 5 → Fin J₀ × Fin J) 2 = w := rfl
    have h3 : (![u, w', w, v, t] : Fin 5 → Fin J₀ × Fin J) 3 = v := rfl
    have h4 : (![u, w', w, v, t] : Fin 5 → Fin J₀ × Fin J) 4 = t := rfl
    dsimp only [eTuple, f5, c, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_five]
    simp only [h0, h1, h2, h3, h4, Complex.ofReal_mul]
    ring
  simp_rw [hmat_eq]
  exact h5.trans_eq (by ring)

end SixTermsIOddAndFiveVar

end SixBirdsBH.Replica.Gravitational.WallChart
