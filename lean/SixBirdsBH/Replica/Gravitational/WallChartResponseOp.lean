import SixBirdsBH.Replica.Gravitational.WallChartResponseOp4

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

set_option maxHeartbeats 400000

section BZeroHLossPart2

/-- 1D factor for `nativeMatB44` at coordinate `i : Fin 4` (Kill Criterion #4: uses `nativeSharedPairKernel` on slots `0, 3`). -/
def nativeB44Factor {lam : ℝ} (hl : 0 < lam) (θ : ℝ) (r r' qs₁ qs₂ : Fin 4 → ℕ)
    {h : ℕ} (m n : HeadIdx4 h) (i : Fin 4) : ℝ :=
  match i with
  | 0 => ∑ p ∈ Finset.range (r 0 + r' 0 + 1), tripleQH hl (r 0) (r' 0) p *
           nativeSharedPairKernel hl θ p (qs₁ 0) (qs₂ 0) (m.val 0) (n.val 0)
  | 1 => native1DCoeff hl θ (r 1) (m.val 1) (qs₁ 1) * native1DCoeff hl θ (r' 1) (n.val 1) (qs₂ 1)
  | 2 => native1DCoeff hl θ (r 2) (m.val 2) (qs₁ 2) * native1DCoeff hl θ (r' 2) (n.val 2) (qs₂ 2)
  | 3 => ∑ p ∈ Finset.range (r 3 + r' 3 + 1), tripleQH hl (r 3) (r' 3) p *
           nativeSharedPairKernel hl θ p (qs₁ 3) (qs₂ 3) (m.val 3) (n.val 3)

/-- 1D factor for the PM-averaged `κ₄ · κ₄` matrix at coordinate `i : Fin 4` (Kill Criterion #4: shared old endpoints `α 0, α 3`). -/
def pmB44Factor {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (τ b : ℝ)
    (r r' qs₁ qs₂ : Fin 4 → ℕ) {h : ℕ} (m n : HeadIdx4 h) (i : Fin 4) : ℝ :=
  match i with
  | 0 => ∑ p ∈ Finset.range (r 0 + r' 0 + 1), tripleQH hl (r 0) (r' 0) p *
           ∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p (m.val 0) (n.val 0) *
             cellProbAvg hl hJ₀ α (orthoQHermite lam (qs₁ 0)) *
             cellProbAvg hl hJ₀ α (orthoQHermite lam (qs₂ 0))
  | 1 => (∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α (r 1) (m.val 1) * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs₁ 1))) *
         (∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α (r' 1) (n.val 1) * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs₂ 1)))
  | 2 => (∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α (r 2) (m.val 2) * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs₁ 2))) *
         (∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α (r' 2) (n.val 2) * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs₂ 2)))
  | 3 => ∑ p ∈ Finset.range (r 3 + r' 3 + 1), tripleQH hl (r 3) (r' 3) p *
           ∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p (m.val 3) (n.val 3) *
             cellProbAvg hl hJ₀ α (orthoQHermite lam (qs₁ 3)) *
             cellProbAvg hl hJ₀ α (orthoQHermite lam (qs₂ 3))

/-- Exact `q`-Hermite coefficient of `nativeB44Fun hl` as a double Chebyshev `tsum` preserving shared endpoints `(0, 3)`. -/
theorem qHermiteCoeff_B44_eq_tsum {lam : ℝ} (hl : 0 < lam) (ks : Fin 6 → ℕ) :
    let cK4 := nativeQCumulant_chebRep hl 4
    let box4 (q : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
    qHermiteCoeff hl (nativeB44Fun hl) ks =
      ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ),
        cK4.coeff p.1 * cK4.coeff p.2 *
          ∑ qs₁ ∈ box4 p.1, ∑ qs₂ ∈ box4 p.2,
            (∏ j : Fin 4, chebToQHCoeff hl (p.1 j) (qs₁ j)) *
            (∏ j : Fin 4, chebToQHCoeff hl (p.2 j) (qs₂ j)) *
            (tripleQH hl (ks 0) (qs₁ 0) (qs₂ 0) *
             (if ks 1 = qs₁ 1 then (1 : ℝ) else 0) *
             (if ks 2 = qs₁ 2 then (1 : ℝ) else 0) *
             tripleQH hl (ks 3) (qs₁ 3) (qs₂ 3) *
             (if ks 4 = qs₂ 1 then (1 : ℝ) else 0) *
             (if ks 5 = qs₂ 2 then (1 : ℝ) else 0)) := by
  intro cK4 box4
  let μ : Measure ℝ := qLaw hl
  let μ6 : Measure (Fin 6 → ℝ) := Measure.pi fun _ : Fin 6 => μ
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : IsProbabilityMeasure μ6 := inferInstance
  have hR : 1 < chebR lam := chebR_gt_one hl
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hI_ae : ∀ᵐ xs : Fin 6 → ℝ ∂μ6, ∀ k : Fin 6, xs k ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
    ae_all_iff.mpr fun k =>
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 6 => μ) k).quasiMeasurePreserving.ae (qLaw_ae_mem_Icc hl)
  let phi1 (p₁ : Fin 4 → ℕ) (xs : Fin 6 → ℝ) : ℝ :=
    cK4.coeff p₁ * ∏ i : Fin 4, (T ℝ (p₁ i : ℤ)).eval (xs (![0, 1, 2, 3] i) / bohrRawRadius lam)
  let phi2 (p₂ : Fin 4 → ℕ) (xs : Fin 6 → ℝ) : ℝ :=
    cK4.coeff p₂ * ∏ i : Fin 4, (T ℝ (p₂ i : ℤ)).eval (xs (![0, 4, 5, 3] i) / bohrRawRadius lam)
  let term (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) (xs : Fin 6 → ℝ) : ℝ :=
    phi1 p.1 xs * phi2 p.2 xs * ∏ k : Fin 6, orthoQHermite lam (ks k) (xs k)
  let M_ks : ℝ := (qHermiteConst lam) ^ 6 * ∏ k : Fin 6, ((ks k : ℝ) + 1)
  have hMks_nn : 0 ≤ M_ks := by dsimp only [M_ks]; positivity
  have hsumK0 : Summable (fun p : Fin 4 → ℕ => |cK4.coeff p|) :=
    cK4.summable_weighted.of_nonneg_of_le (fun _ => abs_nonneg _) fun p => le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR.le)
  have hB_sum : Summable (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) => |cK4.coeff p.1| * |cK4.coeff p.2| * M_ks) :=
    (hsumK0.mul_of_nonneg hsumK0 (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).mul_right M_ks
  have hterm_meas : ∀ p, AEStronglyMeasurable (term p) μ6 := fun p => by
    have h1 : Continuous (phi1 p.1) := continuous_const.mul (continuous_finset_prod _ fun i _ =>
      ((T ℝ (p.1 i : ℤ)).continuous).comp ((continuous_apply (![0, 1, 2, 3] i)).div_const _))
    have h2 : Continuous (phi2 p.2) := continuous_const.mul (continuous_finset_prod _ fun i _ =>
      ((T ℝ (p.2 i : ℤ)).continuous).comp ((continuous_apply (![0, 4, 5, 3] i)).div_const _))
    have h3 : Continuous (fun xs : Fin 6 → ℝ => ∏ k : Fin 6, orthoQHermite lam (ks k) (xs k)) :=
      continuous_finset_prod _ fun k _ => (orthoQHermite_continuous lam (ks k)).comp (continuous_apply k)
    exact ((h1.mul h2).mul h3).aestronglyMeasurable
  have hterm_bd : ∀ p, ∀ᵐ xs : Fin 6 → ℝ ∂μ6, ‖term p xs‖ ≤ |cK4.coeff p.1| * |cK4.coeff p.2| * M_ks := fun p =>
    hI_ae.mono fun xs hxs => by
      dsimp only [term]; rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod]
      have h1 : |phi1 p.1 xs| ≤ |cK4.coeff p.1| := by
        dsimp only [phi1]; rw [abs_mul, Finset.abs_prod]
        exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
          abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs _))
      have h2 : |phi2 p.2 xs| ≤ |cK4.coeff p.2| := by
        dsimp only [phi2]; rw [abs_mul, Finset.abs_prod]
        exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
          abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs _))
      have h3 : (∏ k : Fin 6, |orthoQHermite lam (ks k) (xs k)|) ≤ M_ks := by
        dsimp only [M_ks]
        calc ∏ k, |orthoQHermite lam (ks k) (xs k)| ≤ ∏ k, (qHermiteConst lam * ((ks k : ℝ) + 1)) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => orthoQHermite_abs_le hl (ks k) (hxs k)
          _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)) h3 (by positivity) (by positivity)
  have hterm_int : ∀ p, Integrable (term p) μ6 := fun p => Integrable.of_bound (hterm_meas p) _ (hterm_bd p)
  have hae_eq : (fun xs : Fin 6 → ℝ => nativeB44Fun hl xs * ∏ k : Fin 6, orthoQHermite lam (ks k) (xs k)) =ᵐ[μ6]
      fun xs => ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ), term p xs := by
    refine hI_ae.mono fun xs hxs => ?_
    have h1 : nativeQCumulantDensity hl ![xs 0, xs 1, xs 2, xs 3] = ∑' p₁, phi1 p₁ xs := by
      have hvec : ![xs 0, xs 1, xs 2, xs 3] = fun i : Fin 4 => xs (![0, 1, 2, 3] i) := by funext i; fin_cases i <;> rfl
      have := cK4.eq_eval ![xs 0, xs 1, xs 2, xs 3] (fun i => by fin_cases i <;> exact hxs _)
      simpa only [phi1, hvec] using this
    have h2 : nativeQCumulantDensity hl ![xs 0, xs 4, xs 5, xs 3] = ∑' p₂, phi2 p₂ xs := by
      have hvec : ![xs 0, xs 4, xs 5, xs 3] = fun i : Fin 4 => xs (![0, 4, 5, 3] i) := by funext i; fin_cases i <;> rfl
      have := cK4.eq_eval ![xs 0, xs 4, xs 5, xs 3] (fun i => by fin_cases i <;> exact hxs _)
      simpa only [phi2, hvec] using this
    have hs1 : Summable (fun p₁ => ‖phi1 p₁ xs‖) :=
      hsumK0.of_nonneg_of_le (fun _ => norm_nonneg _) fun p₁ => by
        rw [Real.norm_eq_abs]; dsimp only [phi1]; rw [abs_mul, Finset.abs_prod]
        exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
          abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs _))
    have hs2 : Summable (fun p₂ => ‖phi2 p₂ xs‖) :=
      hsumK0.of_nonneg_of_le (fun _ => norm_nonneg _) fun p₂ => by
        rw [Real.norm_eq_abs]; dsimp only [phi2]; rw [abs_mul, Finset.abs_prod]
        exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
          abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs _))
    dsimp only; unfold nativeB44Fun
    rw [h1, h2, tsum_mul_tsum_of_summable_norm hs1 hs2, ← tsum_mul_right]
  unfold qHermiteCoeff
  rw [integral_congr_ae hae_eq, MeasureTheory.integral_tsum hterm_meas (by
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun p => ENNReal.ofReal (|cK4.coeff p.1| * |cK4.coeff p.2| * M_ks)) fun p => ?_) ?_)
    · rw [← ofReal_integral_norm_eq_lintegral_enorm (hterm_int p)]
      exact ENNReal.ofReal_le_ofReal (by
        calc ∫ xs, ‖term p xs‖ ∂μ6 ≤ ∫ _xs, (|cK4.coeff p.1| * |cK4.coeff p.2| * M_ks) ∂μ6 :=
              integral_mono_ae (hterm_int p).norm (integrable_const _) (hterm_bd p)
          _ = _ := by simp [MeasureTheory.integral_const, probReal_univ])
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hB_sum]
      exact ENNReal.ofReal_lt_top)]
  refine tsum_congr fun ⟨p₁, p₂⟩ => ?_
  let piece (qs₁ qs₂ : Fin 4 → ℕ) (xs : Fin 6 → ℝ) : ℝ :=
    (∏ j : Fin 4, chebToQHCoeff hl (p₁ j) (qs₁ j)) * (∏ j : Fin 4, chebToQHCoeff hl (p₂ j) (qs₂ j)) *
      ((orthoQHermite lam (ks 0) (xs 0) * orthoQHermite lam (qs₁ 0) (xs 0) * orthoQHermite lam (qs₂ 0) (xs 0)) *
       (orthoQHermite lam (ks 1) (xs 1) * orthoQHermite lam (qs₁ 1) (xs 1)) *
       (orthoQHermite lam (ks 2) (xs 2) * orthoQHermite lam (qs₁ 2) (xs 2)) *
       (orthoQHermite lam (ks 3) (xs 3) * orthoQHermite lam (qs₁ 3) (xs 3) * orthoQHermite lam (qs₂ 3) (xs 3)) *
       (orthoQHermite lam (ks 4) (xs 4) * orthoQHermite lam (qs₂ 1) (xs 4)) *
       (orthoQHermite lam (ks 5) (xs 5) * orthoQHermite lam (qs₂ 2) (xs 5)))
  have hae_exp : term (p₁, p₂) =ᵐ[μ6] fun xs => cK4.coeff p₁ * cK4.coeff p₂ * ∑ qs₁ ∈ box4 p₁, ∑ qs₂ ∈ box4 p₂, piece qs₁ qs₂ xs := by
    refine hI_ae.mono fun xs hxs => ?_
    have hT1 : (∏ i : Fin 4, (T ℝ (p₁ i : ℤ)).eval (xs (![0, 1, 2, 3] i) / bohrRawRadius lam)) =
        ∑ qs₁ ∈ box4 p₁, (∏ j, chebToQHCoeff hl (p₁ j) (qs₁ j)) * ∏ j, orthoQHermite lam (qs₁ j) (xs (![0, 1, 2, 3] j)) := by
      have h1 : ∀ j : Fin 4, (T ℝ (p₁ j : ℤ)).eval (xs (![0, 1, 2, 3] j) / bohrRawRadius lam) =
          ∑ q ∈ Finset.range (p₁ j + 1), chebToQHCoeff hl (p₁ j) q * orthoQHermite lam q (xs (![0, 1, 2, 3] j)) :=
        fun j => chebT_eq_sum_orthoQHermite hl (p₁ j) (hxs _)
      simp_rw [h1, Finset.prod_univ_sum]; dsimp only [box4]
      exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib
    have hT2 : (∏ i : Fin 4, (T ℝ (p₂ i : ℤ)).eval (xs (![0, 4, 5, 3] i) / bohrRawRadius lam)) =
        ∑ qs₂ ∈ box4 p₂, (∏ j, chebToQHCoeff hl (p₂ j) (qs₂ j)) * ∏ j, orthoQHermite lam (qs₂ j) (xs (![0, 4, 5, 3] j)) := by
      have h1 : ∀ j : Fin 4, (T ℝ (p₂ j : ℤ)).eval (xs (![0, 4, 5, 3] j) / bohrRawRadius lam) =
          ∑ q ∈ Finset.range (p₂ j + 1), chebToQHCoeff hl (p₂ j) q * orthoQHermite lam q (xs (![0, 4, 5, 3] j)) :=
        fun j => chebT_eq_sum_orthoQHermite hl (p₂ j) (hxs _)
      simp_rw [h1, Finset.prod_univ_sum]; dsimp only [box4]
      exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib
    dsimp only [term, phi1, phi2]; rw [hT1, hT2]
    have hpull2 : ∀ (c1 c2 s1 s2 w : ℝ), (c1 * s1) * (c2 * s2) * w = (c1 * c2) * ((s1 * s2) * w) := by intros; ring
    have hexp2 : ∀ (s₁ s₂ : Finset (Fin 4 → ℕ)) (a b : (Fin 4 → ℕ) → ℝ) (w : ℝ),
        ((∑ x ∈ s₁, a x) * ∑ y ∈ s₂, b y) * w = ∑ x ∈ s₁, ∑ y ∈ s₂, a x * b y * w := by
      intro s₁ s₂ a b w
      rw [Finset.sum_mul (s := s₁), Finset.sum_mul (s := s₁)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum (s := s₂), Finset.sum_mul (s := s₂)]
    rw [hpull2]; congr 1; rw [hexp2 (box4 p₁) (box4 p₂)]
    refine Finset.sum_congr rfl fun qs₁ _ => Finset.sum_congr rfl fun qs₂ _ => ?_
    dsimp only [piece]
    simp only [Fin.prod_univ_four, Fin.prod_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hpiece_int : ∀ qs₁ qs₂, Integrable (piece qs₁ qs₂) μ6 := fun qs₁ qs₂ =>
    qLaw_pi_integrable_of_continuousOn hl (Continuous.continuousOn (by
      have hq : ∀ (k : ℕ) (i : Fin 6), Continuous (fun xs : Fin 6 → ℝ => orthoQHermite lam k (xs i)) :=
        fun k i => (orthoQHermite_continuous lam k).comp (continuous_apply i)
      have h0 := ((hq (ks 0) 0).mul (hq (qs₁ 0) 0)).mul (hq (qs₂ 0) 0)
      have h1 := (hq (ks 1) 1).mul (hq (qs₁ 1) 1)
      have h2 := (hq (ks 2) 2).mul (hq (qs₁ 2) 2)
      have h3 := ((hq (ks 3) 3).mul (hq (qs₁ 3) 3)).mul (hq (qs₂ 3) 3)
      have h4 := (hq (ks 4) 4).mul (hq (qs₂ 1) 4)
      have h5 := (hq (ks 5) 5).mul (hq (qs₂ 2) 5)
      exact continuous_const.mul (((((h0.mul h1).mul h2).mul h3).mul h4).mul h5)))
  rw [integral_congr_ae hae_exp, integral_const_mul,
    integral_finset_sum _ fun qs₁ _ => integrable_finset_sum _ fun qs₂ _ => hpiece_int qs₁ qs₂]
  congr 1; refine Finset.sum_congr rfl fun qs₁ _ => ?_
  rw [integral_finset_sum _ fun qs₂ _ => hpiece_int qs₁ qs₂]
  refine Finset.sum_congr rfl fun qs₂ _ => ?_
  let f6 (k : Fin 6) (x : ℝ) : ℝ :=
    match k with
    | 0 => orthoQHermite lam (ks 0) x * orthoQHermite lam (qs₁ 0) x * orthoQHermite lam (qs₂ 0) x
    | 1 => orthoQHermite lam (ks 1) x * orthoQHermite lam (qs₁ 1) x
    | 2 => orthoQHermite lam (ks 2) x * orthoQHermite lam (qs₁ 2) x
    | 3 => orthoQHermite lam (ks 3) x * orthoQHermite lam (qs₁ 3) x * orthoQHermite lam (qs₂ 3) x
    | 4 => orthoQHermite lam (ks 4) x * orthoQHermite lam (qs₂ 1) x
    | 5 => orthoQHermite lam (ks 5) x * orthoQHermite lam (qs₂ 2) x
  have hpeq : piece qs₁ qs₂ = fun xs =>
      ((∏ j, chebToQHCoeff hl (p₁ j) (qs₁ j)) * (∏ j, chebToQHCoeff hl (p₂ j) (qs₂ j))) * ∏ k : Fin 6, f6 k (xs k) := by
    funext xs; dsimp only [piece]; rw [Fin.prod_univ_six]
  rw [hpeq, integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod (f := f6)]
  congr 1; rw [Fin.prod_univ_six]
  dsimp only [f6, μ]; simp only [orthoQHermite_orthog hl]; rfl

/-- Exact expansion of `markovKernelPow hl θ (nativeB44Fun hl) xs` preserving shared old endpoints `(0, 3)` BEFORE `P_θ` (Kill Criterion #4). -/
theorem markovKernelPow_B44_eq_tsum {lam : ℝ} (hl : 0 < lam) {θ : ℝ} (hθ : 0 ≤ θ) {xs : Fin 6 → ℝ}
    (hxs : ∀ k, xs k ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    let cK4 := nativeQCumulant_chebRep hl 4
    let box4 (q : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
    markovKernelPow hl θ (nativeB44Fun hl) xs =
      ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ),
        cK4.coeff p.1 * cK4.coeff p.2 *
          ∑ qs₁ ∈ box4 p.1, ∑ qs₂ ∈ box4 p.2,
            (∏ j : Fin 4, chebToQHCoeff hl (p.1 j) (qs₁ j)) *
            (∏ j : Fin 4, chebToQHCoeff hl (p.2 j) (qs₂ j)) *
            ((∑ k₀ ∈ Finset.range (qs₁ 0 + qs₂ 0 + 1), Real.exp (-θ * (k₀ : ℝ)) * tripleQH hl k₀ (qs₁ 0) (qs₂ 0) * orthoQHermite lam k₀ (xs 0)) *
             (Real.exp (-θ * (qs₁ 1 : ℝ)) * orthoQHermite lam (qs₁ 1) (xs 1)) *
             (Real.exp (-θ * (qs₁ 2 : ℝ)) * orthoQHermite lam (qs₁ 2) (xs 2)) *
             (∑ k₃ ∈ Finset.range (qs₁ 3 + qs₂ 3 + 1), Real.exp (-θ * (k₃ : ℝ)) * tripleQH hl k₃ (qs₁ 3) (qs₂ 3) * orthoQHermite lam k₃ (xs 3)) *
             (Real.exp (-θ * (qs₂ 1 : ℝ)) * orthoQHermite lam (qs₂ 1) (xs 4)) *
             (Real.exp (-θ * (qs₂ 2 : ℝ)) * orthoQHermite lam (qs₂ 2) (xs 5))) := by
  intro cK4 box4
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let g (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) (ks : Fin 6 → ℕ) : ℝ :=
    Real.exp (-((∑ i : Fin 6, ks i : ℕ) : ℝ) * θ) *
      (cK4.coeff p.1 * cK4.coeff p.2 *
        ∑ qs₁ ∈ box4 p.1, ∑ qs₂ ∈ box4 p.2,
          (∏ j : Fin 4, chebToQHCoeff hl (p.1 j) (qs₁ j)) *
          (∏ j : Fin 4, chebToQHCoeff hl (p.2 j) (qs₂ j)) *
          (tripleQH hl (ks 0) (qs₁ 0) (qs₂ 0) *
           (if ks 1 = qs₁ 1 then (1 : ℝ) else 0) *
           (if ks 2 = qs₁ 2 then (1 : ℝ) else 0) *
           tripleQH hl (ks 3) (qs₁ 3) (qs₂ 3) *
           (if ks 4 = qs₂ 1 then (1 : ℝ) else 0) *
           (if ks 5 = qs₂ 2 then (1 : ℝ) else 0))) *
      ∏ i : Fin 6, orthoQHermite lam (ks i) (xs i)
  have htr_zero : ∀ {a b r : ℕ}, a + b < r → tripleQH hl r a b = 0 := fun {a b r} hlt => by
    rw [tripleQH_comm12, tripleQH_comm23]; exact tripleQH_zero_of_gt hl (by omega)
  let boxK (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Finset (Fin 6 → ℕ) :=
    Fintype.piFinset fun k : Fin 6 =>
      match k with
      | 0 => Finset.range (p.1 0 + p.2 0 + 1)
      | 1 => Finset.range (p.1 1 + 1)
      | 2 => Finset.range (p.1 2 + 1)
      | 3 => Finset.range (p.1 3 + p.2 3 + 1)
      | 4 => Finset.range (p.2 1 + 1)
      | 5 => Finset.range (p.2 2 + 1)
  have hsupp_g : ∀ p ks, ks ∉ boxK p → g p ks = 0 := by
    intro p ks hnot
    dsimp only [boxK] at hnot; rw [Fintype.mem_piFinset] at hnot; push_neg at hnot
    obtain ⟨k, hk⟩ := hnot
    dsimp only [g]
    have hzero : (∑ qs₁ ∈ box4 p.1, ∑ qs₂ ∈ box4 p.2,
        (∏ j, chebToQHCoeff hl (p.1 j) (qs₁ j)) * (∏ j, chebToQHCoeff hl (p.2 j) (qs₂ j)) *
        (tripleQH hl (ks 0) (qs₁ 0) (qs₂ 0) *
         (if ks 1 = qs₁ 1 then (1 : ℝ) else 0) * (if ks 2 = qs₁ 2 then (1 : ℝ) else 0) *
         tripleQH hl (ks 3) (qs₁ 3) (qs₂ 3) *
         (if ks 4 = qs₂ 1 then (1 : ℝ) else 0) * (if ks 5 = qs₂ 2 then (1 : ℝ) else 0))) = 0 := by
      refine Finset.sum_eq_zero fun qs₁ hqs₁ => Finset.sum_eq_zero fun qs₂ hqs₂ => ?_
      have hq1 : ∀ j, qs₁ j ≤ p.1 j := fun j => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hqs₁ j))
      have hq2 : ∀ j, qs₂ j ≤ p.2 j := fun j => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hqs₂ j))
      fin_cases k
      · simp only [Finset.mem_range, not_lt] at hk
        have hk' : p.1 0 + p.2 0 + 1 ≤ ks 0 := hk
        rw [htr_zero (a := qs₁ 0) (b := qs₂ 0) (r := ks 0) (by have := hq1 0; have := hq2 0; omega)]; ring
      · simp only [Finset.mem_range, not_lt] at hk
        have hk' : p.1 1 + 1 ≤ ks 1 := hk
        rw [if_neg (show ks 1 ≠ qs₁ 1 by have := hq1 1; omega)]; ring
      · simp only [Finset.mem_range, not_lt] at hk
        have hk' : p.1 2 + 1 ≤ ks 2 := hk
        rw [if_neg (show ks 2 ≠ qs₁ 2 by have := hq1 2; omega)]; ring
      · simp only [Finset.mem_range, not_lt] at hk
        have hk' : p.1 3 + p.2 3 + 1 ≤ ks 3 := hk
        rw [htr_zero (a := qs₁ 3) (b := qs₂ 3) (r := ks 3) (by have := hq1 3; have := hq2 3; omega)]; ring
      · simp only [Finset.mem_range, not_lt] at hk
        have hk' : p.2 1 + 1 ≤ ks 4 := hk
        rw [if_neg (show ks 4 ≠ qs₂ 1 by have := hq2 1; omega)]; ring
      · simp only [Finset.mem_range, not_lt] at hk
        have hk' : p.2 2 + 1 ≤ ks 5 := hk
        rw [if_neg (show ks 5 ≠ qs₂ 2 by have := hq2 2; omega)]; ring
    rw [hzero, mul_zero, mul_zero, zero_mul]
  have hsumK5 : Summable (fun p : Fin 4 → ℕ => |cK4.coeff p| * ∏ i : Fin 4, ((p i : ℝ) + 1) ^ 5) :=
    chebRep_summable_poly hl cK4 5
  have hg_abs : Summable (fun q : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × (Fin 6 → ℕ) => |g q.1 q.2|) := by
    rw [summable_prod_of_nonneg (fun _ => abs_nonneg _)]
    refine ⟨fun p => summable_of_ne_finset_zero (s := boxK p) fun ks hnot => by rw [hsupp_g p ks hnot, abs_zero], ?_⟩
    have hmaj : Summable (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
        (qHermiteConst lam) ^ 8 * ((|cK4.coeff p.1| * ∏ i : Fin 4, ((p.1 i : ℝ) + 1) ^ 5) *
          (|cK4.coeff p.2| * ∏ j : Fin 4, ((p.2 j : ℝ) + 1) ^ 5))) :=
      (hsumK5.mul_of_nonneg hsumK5 (fun _ => by positivity) (fun _ => by positivity)).mul_left _
    refine hmaj.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) fun p => ?_
    rw [tsum_eq_sum (s := boxK p) fun ks hnot => by rw [hsupp_g p ks hnot, abs_zero]]
    have hpt : ∀ ks ∈ boxK p, |g p ks| ≤
        (qHermiteConst lam) ^ 8 * |cK4.coeff p.1| * |cK4.coeff p.2| *
          (∏ i : Fin 4, ((p.1 i : ℝ) + 1) ^ 3) * (∏ j : Fin 4, ((p.2 j : ℝ) + 1) ^ 3) := by
      intro ks hks
      have hks_le : ∀ (k : Fin 6), match k with
          | 0 => ((ks 0 : ℝ) + 1) ≤ ((p.1 0 : ℝ) + 1) * ((p.2 0 : ℝ) + 1)
          | 1 => ((ks 1 : ℝ) + 1) ≤ (p.1 1 : ℝ) + 1
          | 2 => ((ks 2 : ℝ) + 1) ≤ (p.1 2 : ℝ) + 1
          | 3 => ((ks 3 : ℝ) + 1) ≤ ((p.1 3 : ℝ) + 1) * ((p.2 3 : ℝ) + 1)
          | 4 => ((ks 4 : ℝ) + 1) ≤ (p.2 1 : ℝ) + 1
          | 5 => ((ks 5 : ℝ) + 1) ≤ (p.2 2 : ℝ) + 1 := by
        intro k
        fin_cases k
        · have hm : ks 0 < p.1 0 + p.2 0 + 1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hks 0)
          have : (ks 0 : ℝ) ≤ (p.1 0 : ℝ) + (p.2 0 : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hm
          nlinarith [Nat.cast_nonneg (α := ℝ) (p.1 0), Nat.cast_nonneg (α := ℝ) (p.2 0)]
        · have hm : ks 1 < p.1 1 + 1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hks 1)
          exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp hm) 1
        · have hm : ks 2 < p.1 2 + 1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hks 2)
          exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp hm) 1
        · have hm : ks 3 < p.1 3 + p.2 3 + 1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hks 3)
          have : (ks 3 : ℝ) ≤ (p.1 3 : ℝ) + (p.2 3 : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hm
          nlinarith [Nat.cast_nonneg (α := ℝ) (p.1 3), Nat.cast_nonneg (α := ℝ) (p.2 3)]
        · have hm : ks 4 < p.2 1 + 1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hks 4)
          exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp hm) 1
        · have hm : ks 5 < p.2 2 + 1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hks 5)
          exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp hm) 1
      dsimp only [g]; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul, Finset.abs_prod]
      have hexp : Real.exp (-((∑ i : Fin 6, ks i : ℕ) : ℝ) * θ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (∑ i : Fin 6, ks i)])
      have hE : (∏ i : Fin 6, |orthoQHermite lam (ks i) (xs i)|) ≤
          (qHermiteConst lam) ^ 6 * (∏ i : Fin 4, ((p.1 i : ℝ) + 1)) * (∏ j : Fin 4, ((p.2 j : ℝ) + 1)) := by
        calc ∏ i, |orthoQHermite lam (ks i) (xs i)|
            ≤ ∏ i, (qHermiteConst lam * ((ks i : ℝ) + 1)) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => orthoQHermite_abs_le hl (ks i) (hxs i)
          _ = (qHermiteConst lam) ^ 6 * ∏ i : Fin 6, ((ks i : ℝ) + 1) := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
          _ ≤ (qHermiteConst lam) ^ 6 * ((∏ i : Fin 4, ((p.1 i : ℝ) + 1)) * (∏ j : Fin 4, ((p.2 j : ℝ) + 1))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [Fin.prod_univ_six, Fin.prod_univ_four, Fin.prod_univ_four]
              have h0 := hks_le 0; have h1 := hks_le 1; have h2 := hks_le 2
              have h3 := hks_le 3; have h4 := hks_le 4; have h5 := hks_le 5
              calc _ ≤ (((p.1 0 : ℝ) + 1) * ((p.2 0 : ℝ) + 1)) * ((p.1 1 : ℝ) + 1) * ((p.1 2 : ℝ) + 1) *
                      (((p.1 3 : ℝ) + 1) * ((p.2 3 : ℝ) + 1)) * ((p.2 1 : ℝ) + 1) * ((p.2 2 : ℝ) + 1) := by gcongr
                _ = _ := by ring
          _ = _ := by ring
      have hS : |∑ qs₁ ∈ box4 p.1, ∑ qs₂ ∈ box4 p.2,
          (∏ j, chebToQHCoeff hl (p.1 j) (qs₁ j)) * (∏ j, chebToQHCoeff hl (p.2 j) (qs₂ j)) *
          (tripleQH hl (ks 0) (qs₁ 0) (qs₂ 0) *
           (if ks 1 = qs₁ 1 then (1 : ℝ) else 0) * (if ks 2 = qs₁ 2 then (1 : ℝ) else 0) *
           tripleQH hl (ks 3) (qs₁ 3) (qs₂ 3) *
           (if ks 4 = qs₂ 1 then (1 : ℝ) else 0) * (if ks 5 = qs₂ 2 then (1 : ℝ) else 0))| ≤
          (qHermiteConst lam) ^ 2 * (∏ i : Fin 4, ((p.1 i : ℝ) + 1) ^ 2) * (∏ j : Fin 4, ((p.2 j : ℝ) + 1) ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ qs₁ ∈ box4 p.1, |∑ qs₂ ∈ box4 p.2, _|
            ≤ ∑ qs₁ ∈ box4 p.1, ∑ qs₂ ∈ box4 p.2, |(∏ j, chebToQHCoeff hl (p.1 j) (qs₁ j)) *
                (∏ j, chebToQHCoeff hl (p.2 j) (qs₂ j)) * (tripleQH hl (ks 0) (qs₁ 0) (qs₂ 0) *
                (if ks 1 = qs₁ 1 then (1 : ℝ) else 0) * (if ks 2 = qs₁ 2 then (1 : ℝ) else 0) *
                tripleQH hl (ks 3) (qs₁ 3) (qs₂ 3) * (if ks 4 = qs₂ 1 then (1 : ℝ) else 0) *
                (if ks 5 = qs₂ 2 then (1 : ℝ) else 0))| :=
              Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _qs₁ ∈ box4 p.1, ∑ _qs₂ ∈ box4 p.2,
                ((qHermiteConst lam) ^ 2 * (∏ i : Fin 4, ((p.1 i : ℝ) + 1)) * (∏ j : Fin 4, ((p.2 j : ℝ) + 1))) := by
              refine Finset.sum_le_sum fun qs₁ _ => Finset.sum_le_sum fun qs₂ _ => ?_
              rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
              have hc1 : (∏ j, |chebToQHCoeff hl (p.1 j) (qs₁ j)|) ≤ 1 := Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => chebToQHCoeff_abs_le_one hl (p.1 j) (qs₁ j)
              have hc2 : (∏ j, |chebToQHCoeff hl (p.2 j) (qs₂ j)|) ≤ 1 := Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => chebToQHCoeff_abs_le_one hl (p.2 j) (qs₂ j)
              have ht0 : |tripleQH hl (ks 0) (qs₁ 0) (qs₂ 0)| ≤ qHermiteConst lam * (((p.1 0 : ℝ) + 1) * ((p.2 0 : ℝ) + 1)) :=
                (tripleQH_abs_le hl _ _ _).trans (mul_le_mul_of_nonneg_left (hks_le 0) hBq.le)
              have ht3 : |tripleQH hl (ks 3) (qs₁ 3) (qs₂ 3)| ≤ qHermiteConst lam * (((p.1 3 : ℝ) + 1) * ((p.2 3 : ℝ) + 1)) :=
                (tripleQH_abs_le hl _ _ _).trans (mul_le_mul_of_nonneg_left (hks_le 3) hBq.le)
              have hite : ∀ (P : Prop) [Decidable P], |if P then (1 : ℝ) else 0| ≤ 1 := fun P _ => by split_ifs <;> norm_num
              have hmid : |tripleQH hl (ks 0) (qs₁ 0) (qs₂ 0) * (if ks 1 = qs₁ 1 then (1 : ℝ) else 0) *
                    (if ks 2 = qs₁ 2 then (1 : ℝ) else 0) * tripleQH hl (ks 3) (qs₁ 3) (qs₂ 3) *
                    (if ks 4 = qs₂ 1 then (1 : ℝ) else 0) * (if ks 5 = qs₂ 2 then (1 : ℝ) else 0)| ≤
                  (qHermiteConst lam) ^ 2 * (∏ i : Fin 4, ((p.1 i : ℝ) + 1)) * (∏ j : Fin 4, ((p.2 j : ℝ) + 1)) := by
                simp only [abs_mul]
                have h1 : (1 : ℝ) ≤ ((p.1 1 : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) (p.1 1)]
                have h2 : (1 : ℝ) ≤ ((p.1 2 : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) (p.1 2)]
                have h4 : (1 : ℝ) ≤ ((p.2 1 : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) (p.2 1)]
                have h5 : (1 : ℝ) ≤ ((p.2 2 : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) (p.2 2)]
                rw [Fin.prod_univ_four, Fin.prod_univ_four]
                calc _ ≤ (qHermiteConst lam * (((p.1 0 : ℝ) + 1) * ((p.2 0 : ℝ) + 1))) * ((p.1 1 : ℝ) + 1) * ((p.1 2 : ℝ) + 1) *
                        (qHermiteConst lam * (((p.1 3 : ℝ) + 1) * ((p.2 3 : ℝ) + 1))) * ((p.2 1 : ℝ) + 1) * ((p.2 2 : ℝ) + 1) := by
                      have hi1 := (hite (ks 1 = qs₁ 1)).trans h1
                      have hi2 := (hite (ks 2 = qs₁ 2)).trans h2
                      have hi4 := (hite (ks 4 = qs₂ 1)).trans h4
                      have hi5 := (hite (ks 5 = qs₂ 2)).trans h5
                      gcongr
                  _ = _ := by ring
              exact (mul_le_mul (mul_le_mul hc1 hc2 (by positivity) zero_le_one) hmid (by positivity) (by norm_num : (0 : ℝ) ≤ 1 * 1)).trans_eq (by rw [one_mul, one_mul])
          _ = ((box4 p.1).card : ℝ) * ((box4 p.2).card : ℝ) * ((qHermiteConst lam) ^ 2 * (∏ i, ((p.1 i : ℝ) + 1)) * (∏ j, ((p.2 j : ℝ) + 1))) := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
          _ = _ := by
              have hc4 : ∀ q : Fin 4 → ℕ, ((box4 q).card : ℝ) = ∏ i : Fin 4, ((q i : ℝ) + 1) := fun q => by
                dsimp only [box4]; rw [Fintype.card_piFinset]; push_cast; exact Finset.prod_congr rfl fun i _ => by simp
              rw [hc4 p.1, hc4 p.2]
              have hsq : ∀ q : Fin 4 → ℕ, (∏ i : Fin 4, ((q i : ℝ) + 1)) * (∏ i : Fin 4, ((q i : ℝ) + 1)) = ∏ i : Fin 4, ((q i : ℝ) + 1) ^ 2 := fun q => by
                rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => (sq _).symm
              calc _ = (qHermiteConst lam) ^ 2 * ((∏ i, ((p.1 i : ℝ) + 1)) * (∏ i, ((p.1 i : ℝ) + 1))) *
                        ((∏ j, ((p.2 j : ℝ) + 1)) * (∏ j, ((p.2 j : ℝ) + 1))) := by ring
                _ = _ := by rw [hsq p.1, hsq p.2]
      calc _ ≤ 1 * (|cK4.coeff p.1| * |cK4.coeff p.2| * ((qHermiteConst lam) ^ 2 * (∏ i, ((p.1 i : ℝ) + 1) ^ 2) * (∏ j, ((p.2 j : ℝ) + 1) ^ 2))) *
              ((qHermiteConst lam) ^ 6 * (∏ i, ((p.1 i : ℝ) + 1)) * (∏ j, ((p.2 j : ℝ) + 1))) := by gcongr
        _ = (qHermiteConst lam) ^ 8 * |cK4.coeff p.1| * |cK4.coeff p.2| *
              ((∏ i, ((p.1 i : ℝ) + 1) ^ 2) * (∏ i, ((p.1 i : ℝ) + 1))) *
              ((∏ j, ((p.2 j : ℝ) + 1) ^ 2) * (∏ j, ((p.2 j : ℝ) + 1))) := by ring
        _ = _ := by
            have hcu : ∀ q : Fin 4 → ℕ, (∏ i : Fin 4, ((q i : ℝ) + 1) ^ 2) * (∏ i : Fin 4, ((q i : ℝ) + 1)) =
                ∏ i : Fin 4, ((q i : ℝ) + 1) ^ 3 := fun q => by
              rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by ring
            rw [hcu p.1, hcu p.2]
    have hcardK : ((boxK p).card : ℝ) ≤ (∏ i : Fin 4, ((p.1 i : ℝ) + 1)) * (∏ j : Fin 4, ((p.2 j : ℝ) + 1)) := by
      dsimp only [boxK]; rw [Fintype.card_piFinset]; push_cast
      rw [Fin.prod_univ_six, Fin.prod_univ_four, Fin.prod_univ_four]
      simp only [Finset.card_range, Nat.cast_add, Nat.cast_one]
      have h0 : (p.1 0 : ℝ) + (p.2 0 : ℝ) + 1 ≤ ((p.1 0 : ℝ) + 1) * ((p.2 0 : ℝ) + 1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (p.1 0), Nat.cast_nonneg (α := ℝ) (p.2 0)]
      have h3 : (p.1 3 : ℝ) + (p.2 3 : ℝ) + 1 ≤ ((p.1 3 : ℝ) + 1) * ((p.2 3 : ℝ) + 1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (p.1 3), Nat.cast_nonneg (α := ℝ) (p.2 3)]
      calc _ ≤ (((p.1 0 : ℝ) + 1) * ((p.2 0 : ℝ) + 1)) * ((p.1 1 : ℝ) + 1) * ((p.1 2 : ℝ) + 1) *
              (((p.1 3 : ℝ) + 1) * ((p.2 3 : ℝ) + 1)) * ((p.2 1 : ℝ) + 1) * ((p.2 2 : ℝ) + 1) := by gcongr
        _ = _ := by ring
    calc ∑ ks ∈ boxK p, |g p ks|
        ≤ ∑ _ks ∈ boxK p, ((qHermiteConst lam) ^ 8 * |cK4.coeff p.1| * |cK4.coeff p.2| *
            (∏ i, ((p.1 i : ℝ) + 1) ^ 3) * (∏ j, ((p.2 j : ℝ) + 1) ^ 3)) := Finset.sum_le_sum hpt
      _ = ((boxK p).card : ℝ) * ((qHermiteConst lam) ^ 8 * |cK4.coeff p.1| * |cK4.coeff p.2| *
            (∏ i, ((p.1 i : ℝ) + 1) ^ 3) * (∏ j, ((p.2 j : ℝ) + 1) ^ 3)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((∏ i, ((p.1 i : ℝ) + 1)) * (∏ j, ((p.2 j : ℝ) + 1))) * ((qHermiteConst lam) ^ 8 * |cK4.coeff p.1| * |cK4.coeff p.2| *
            (∏ i, ((p.1 i : ℝ) + 1) ^ 3) * (∏ j, ((p.2 j : ℝ) + 1) ^ 3)) := mul_le_mul_of_nonneg_right hcardK (by positivity)
      _ ≤ _ := by
          have hp4 : ∀ q : Fin 4 → ℕ, (∏ i : Fin 4, ((q i : ℝ) + 1)) * (∏ i : Fin 4, ((q i : ℝ) + 1) ^ 3) ≤
              ∏ i : Fin 4, ((q i : ℝ) + 1) ^ 5 := fun q => by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => by
              rw [show ((q i : ℝ) + 1) * ((q i : ℝ) + 1) ^ 3 = ((q i : ℝ) + 1) ^ 4 by ring]
              exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (q i)]) (by omega)
          calc _ = (qHermiteConst lam) ^ 8 * ((|cK4.coeff p.1| * ((∏ i, ((p.1 i : ℝ) + 1)) * (∏ i, ((p.1 i : ℝ) + 1) ^ 3))) *
                    (|cK4.coeff p.2| * ((∏ j, ((p.2 j : ℝ) + 1)) * (∏ j, ((p.2 j : ℝ) + 1) ^ 3)))) := by ring
            _ ≤ _ := by gcongr; exact hp4 p.1; exact hp4 p.2
  have hg_sum : Summable (fun q : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × (Fin 6 → ℕ) => g q.1 q.2) :=
    (hg_abs.congr fun _ => (Real.norm_eq_abs _).symm).of_norm
  have h1 : markovKernelPow hl θ (nativeB44Fun hl) xs = ∑' ks : Fin 6 → ℕ, ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ), g p ks := by
    unfold markovKernelPow
    refine tsum_congr fun ks => ?_
    rw [qHermiteCoeff_B44_eq_tsum hl ks, ← tsum_mul_left, ← tsum_mul_right]
  have hcomm : (∑' ks : Fin 6 → ℕ, ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ), g p ks) =
      ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ), ∑' ks : Fin 6 → ℕ, g p ks :=
    ((hg_sum.comp_injective (Equiv.prodComm _ _).injective).tsum_prod.symm).trans
      (((Equiv.prodComm _ _).tsum_eq (fun q : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × (Fin 6 → ℕ) => g q.1 q.2)).trans
        hg_sum.tsum_prod)
  rw [h1, hcomm]
  refine tsum_congr fun p => ?_
  rw [tsum_eq_sum (s := boxK p) (hsupp_g p)]
  -- Pull out `cK4.coeff p.1 * cK4.coeff p.2` and commute `∑ ks ∈ boxK p` inside `∑ qs₁, ∑ qs₂`!
  have hexp_ks : ∀ ks : Fin 6 → ℕ, Real.exp (-((∑ i : Fin 6, ks i : ℕ) : ℝ) * θ) =
      ∏ i : Fin 6, Real.exp (-θ * (ks i : ℝ)) := fun ks => by
    rw [← Real.exp_sum]; congr 1; push_cast; rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hrew_g : ∀ ks : Fin 6 → ℕ, g p ks =
      cK4.coeff p.1 * cK4.coeff p.2 * ∑ qs₁ ∈ box4 p.1, ∑ qs₂ ∈ box4 p.2,
        (∏ j, chebToQHCoeff hl (p.1 j) (qs₁ j)) * (∏ j, chebToQHCoeff hl (p.2 j) (qs₂ j)) *
        ((Real.exp (-θ * (ks 0 : ℝ)) * tripleQH hl (ks 0) (qs₁ 0) (qs₂ 0) * orthoQHermite lam (ks 0) (xs 0)) *
         (Real.exp (-θ * (ks 1 : ℝ)) * (if ks 1 = qs₁ 1 then (1 : ℝ) else 0) * orthoQHermite lam (ks 1) (xs 1)) *
         (Real.exp (-θ * (ks 2 : ℝ)) * (if ks 2 = qs₁ 2 then (1 : ℝ) else 0) * orthoQHermite lam (ks 2) (xs 2)) *
         (Real.exp (-θ * (ks 3 : ℝ)) * tripleQH hl (ks 3) (qs₁ 3) (qs₂ 3) * orthoQHermite lam (ks 3) (xs 3)) *
         (Real.exp (-θ * (ks 4 : ℝ)) * (if ks 4 = qs₂ 1 then (1 : ℝ) else 0) * orthoQHermite lam (ks 4) (xs 4)) *
         (Real.exp (-θ * (ks 5 : ℝ)) * (if ks 5 = qs₂ 2 then (1 : ℝ) else 0) * orthoQHermite lam (ks 5) (xs 5))) := fun ks => by
    dsimp only [g]; rw [hexp_ks ks, Fin.prod_univ_six, Fin.prod_univ_six]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun qs₁ _ => Finset.sum_congr rfl fun qs₂ _ => by ring
  simp_rw [hrew_g]; rw [← Finset.mul_sum]; congr 1
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun qs₁ hqs₁ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun qs₂ hqs₂ => ?_
  rw [← Finset.mul_sum]; congr 1
  let h6 (k : Fin 6) (v : ℕ) : ℝ :=
    match k with
    | 0 => Real.exp (-θ * (v : ℝ)) * tripleQH hl v (qs₁ 0) (qs₂ 0) * orthoQHermite lam v (xs 0)
    | 1 => Real.exp (-θ * (v : ℝ)) * (if v = qs₁ 1 then (1 : ℝ) else 0) * orthoQHermite lam v (xs 1)
    | 2 => Real.exp (-θ * (v : ℝ)) * (if v = qs₁ 2 then (1 : ℝ) else 0) * orthoQHermite lam v (xs 2)
    | 3 => Real.exp (-θ * (v : ℝ)) * tripleQH hl v (qs₁ 3) (qs₂ 3) * orthoQHermite lam v (xs 3)
    | 4 => Real.exp (-θ * (v : ℝ)) * (if v = qs₂ 1 then (1 : ℝ) else 0) * orthoQHermite lam v (xs 4)
    | 5 => Real.exp (-θ * (v : ℝ)) * (if v = qs₂ 2 then (1 : ℝ) else 0) * orthoQHermite lam v (xs 5)
  have hboxK_prod : (∑ ks ∈ boxK p, ∏ k : Fin 6, h6 k (ks k)) =
      ∏ k : Fin 6, ∑ v ∈ (match k with
        | 0 => Finset.range (p.1 0 + p.2 0 + 1) | 1 => Finset.range (p.1 1 + 1) | 2 => Finset.range (p.1 2 + 1)
        | 3 => Finset.range (p.1 3 + p.2 3 + 1) | 4 => Finset.range (p.2 1 + 1) | 5 => Finset.range (p.2 2 + 1)), h6 k v :=
    (Finset.prod_univ_sum _ _).symm
  have h1' : (∑ ks ∈ boxK p, ((Real.exp (-θ * (ks 0 : ℝ)) * tripleQH hl (ks 0) (qs₁ 0) (qs₂ 0) * orthoQHermite lam (ks 0) (xs 0)) *
      (Real.exp (-θ * (ks 1 : ℝ)) * (if ks 1 = qs₁ 1 then (1 : ℝ) else 0) * orthoQHermite lam (ks 1) (xs 1)) *
      (Real.exp (-θ * (ks 2 : ℝ)) * (if ks 2 = qs₁ 2 then (1 : ℝ) else 0) * orthoQHermite lam (ks 2) (xs 2)) *
      (Real.exp (-θ * (ks 3 : ℝ)) * tripleQH hl (ks 3) (qs₁ 3) (qs₂ 3) * orthoQHermite lam (ks 3) (xs 3)) *
      (Real.exp (-θ * (ks 4 : ℝ)) * (if ks 4 = qs₂ 1 then (1 : ℝ) else 0) * orthoQHermite lam (ks 4) (xs 4)) *
      (Real.exp (-θ * (ks 5 : ℝ)) * (if ks 5 = qs₂ 2 then (1 : ℝ) else 0) * orthoQHermite lam (ks 5) (xs 5)))) =
      ∑ ks ∈ boxK p, ∏ k : Fin 6, h6 k (ks k) := Finset.sum_congr rfl fun ks _ => by rw [Fin.prod_univ_six]
  rw [h1', hboxK_prod, Fin.prod_univ_six]
  have hq1 : ∀ j, qs₁ j ≤ p.1 j := fun j => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hqs₁ j))
  have hq2 : ∀ j, qs₂ j ≤ p.2 j := fun j => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hqs₂ j))
  have hs0 : (∑ v ∈ Finset.range (p.1 0 + p.2 0 + 1), h6 0 v) =
      ∑ v ∈ Finset.range (qs₁ 0 + qs₂ 0 + 1), h6 0 v := by
    refine (Finset.sum_subset (Finset.range_mono (by have := hq1 0; have := hq2 0; omega)) fun v _ hv => ?_).symm
    rw [Finset.mem_range, not_lt] at hv
    dsimp only [h6]; rw [htr_zero (by omega), mul_zero, zero_mul]
  have hs3 : (∑ v ∈ Finset.range (p.1 3 + p.2 3 + 1), h6 3 v) =
      ∑ v ∈ Finset.range (qs₁ 3 + qs₂ 3 + 1), h6 3 v := by
    refine (Finset.sum_subset (Finset.range_mono (by have := hq1 3; have := hq2 3; omega)) fun v _ hv => ?_).symm
    rw [Finset.mem_range, not_lt] at hv
    dsimp only [h6]; rw [htr_zero (by omega), mul_zero, zero_mul]
  have hdelta : ∀ (N q : ℕ) (x : ℝ), q ≤ N →
      (∑ v ∈ Finset.range (N + 1), Real.exp (-θ * (v : ℝ)) * (if v = q then (1 : ℝ) else 0) * orthoQHermite lam v x) =
      Real.exp (-θ * (q : ℝ)) * orthoQHermite lam q x := fun N q x hle => by
    rw [Finset.sum_eq_single q (fun v _ hne => by simp [hne]) (fun hnot => absurd (Finset.mem_range.mpr (by omega)) hnot)]
    simp
  rw [hs0, hs3]; dsimp only [h6]
  rw [hdelta (p.1 1) (qs₁ 1) (xs 1) (hq1 1), hdelta (p.1 2) (qs₁ 2) (xs 2) (hq1 2),
      hdelta (p.2 1) (qs₂ 1) (xs 4) (hq2 1), hdelta (p.2 2) (qs₂ 2) (xs 5) (hq2 2)]

/-- Exact `tsum` expansion of `nativeMatB44 hl h θ m n` in terms of `∏ i : Fin 4, nativeB44Factor`
(preserving shared old endpoints `(0, 3)` via `nativeSharedPairKernel`, Kill Criterion #4). -/
theorem nativeMatB44_eq_tsum {lam : ℝ} (hl : 0 < lam) (h : ℕ) {θ : ℝ} (hθ : 0 ≤ θ)
    (m n : HeadIdx4 h) :
    let cG4 := nativeG4_chebRep hl
    let cK4 := nativeQCumulant_chebRep hl 4
    let box4 (q : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
    nativeMatB44 hl h θ m n =
      ∑' t : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × ((Fin 4 → ℕ) × (Fin 4 → ℕ)),
        16 * cG4.coeff t.1.1 * cG4.coeff t.1.2 * cK4.coeff t.2.1 * cK4.coeff t.2.2 *
          ∑ r ∈ box4 t.1.1, ∑ r' ∈ box4 t.1.2, ∑ qs₁ ∈ box4 t.2.1, ∑ qs₂ ∈ box4 t.2.2,
            (∏ i : Fin 4, chebToQHCoeff hl (t.1.1 i) (r i)) *
            (∏ j : Fin 4, chebToQHCoeff hl (t.1.2 j) (r' j)) *
            (∏ i : Fin 4, chebToQHCoeff hl (t.2.1 i) (qs₁ i)) *
            (∏ j : Fin 4, chebToQHCoeff hl (t.2.2 j) (qs₂ j)) *
            ∏ i : Fin 4, nativeB44Factor hl θ r r' qs₁ qs₂ m n i := by
  intro cG4 cK4 box4
  let μ : Measure ℝ := qLaw hl
  let μ6 : Measure (Fin 6 → ℝ) := Measure.pi fun _ : Fin 6 => μ
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : IsProbabilityMeasure μ6 := inferInstance
  have hR : 1 < chebR lam := chebR_gt_one hl
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let R₁ := (1 + chebR lam) / 2
  have hR₁ : 1 < R₁ := by dsimp only [R₁]; linarith
  have hR₁lt : R₁ < chebR lam := by dsimp only [R₁]; linarith
  obtain ⟨cB44θ, _⟩ := markovKernelPow_chebRep hl hR₁.le hR₁lt hθ (nativeB44Fun_chebRep hl)
  have hF1 : ContinuousOn (fun xs : Fin 6 → ℝ => fullDressedBasis4 lam m.val (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.univ.pi fun _ : Fin 6 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
    have heq : (fun xs : Fin 6 → ℝ => fullDressedBasis4 lam m.val (xs 0) (xs 1) (xs 2) (xs 3)) =
        (fun ys : Fin 4 → ℝ => fullDressedBasis4 lam m.val (ys 0) (ys 1) (ys 2) (ys 3)) ∘
        (fun xs : Fin 6 → ℝ => ![xs 0, xs 1, xs 2, xs 3]) := rfl
    rw [heq]
    exact (fullDressedBasis4_continuousOn hl m.val).comp
      (continuous_pi fun i => by fin_cases i <;> exact continuous_apply _).continuousOn
      fun xs hxs i _ => by fin_cases i <;> exact hxs _ (Set.mem_univ _)
  have hF2 : ContinuousOn (fun xs : Fin 6 → ℝ => fullDressedBasis4 lam n.val (xs 0) (xs 4) (xs 5) (xs 3))
      (Set.univ.pi fun _ : Fin 6 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
    have heq : (fun xs : Fin 6 → ℝ => fullDressedBasis4 lam n.val (xs 0) (xs 4) (xs 5) (xs 3)) =
        (fun ys : Fin 4 → ℝ => fullDressedBasis4 lam n.val (ys 0) (ys 1) (ys 2) (ys 3)) ∘
        (fun xs : Fin 6 → ℝ => ![xs 0, xs 4, xs 5, xs 3]) := rfl
    rw [heq]
    exact (fullDressedBasis4_continuousOn hl n.val).comp
      (continuous_pi fun i => by fin_cases i <;> exact continuous_apply _).continuousOn
      fun xs hxs i _ => by fin_cases i <;> exact hxs _ (Set.mem_univ _)
  have hpiB44_cur := pi_integral_fin6_curried hl
    (f := fun x₀ x₁ x₂ x₃ y₁ y₂ => fullDressedBasis4 lam m.val x₀ x₁ x₂ x₃ *
      fullDressedBasis4 lam n.val x₀ y₁ y₂ x₃ * markovKernelPow hl θ (nativeB44Fun hl) ![x₀, x₁, x₂, x₃, y₁, y₂])
    (((hF1.mul hF2).mul (cB44θ.continuousOn_Icc hl hR₁)).congr fun xs _ => by
      have hvec : ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] = xs := by funext i; fin_cases i <;> rfl
      simp only [hvec, Pi.mul_apply])
  have hvec_eq_int : (∫ xs : Fin 6 → ℝ, fullDressedBasis4 lam m.val (xs 0) (xs 1) (xs 2) (xs 3) *
        fullDressedBasis4 lam n.val (xs 0) (xs 4) (xs 5) (xs 3) *
        markovKernelPow hl θ (nativeB44Fun hl) ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] ∂μ6) =
      ∫ xs : Fin 6 → ℝ, fullDressedBasis4 lam m.val (xs 0) (xs 1) (xs 2) (xs 3) *
        fullDressedBasis4 lam n.val (xs 0) (xs 4) (xs 5) (xs 3) *
        markovKernelPow hl θ (nativeB44Fun hl) xs ∂μ6 :=
    integral_congr_ae (Eventually.of_forall fun xs => by
      dsimp only
      have hvec : ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] = xs := by funext i; fin_cases i <;> rfl
      rw [hvec])
  unfold nativeMatB44
  dsimp only
  rw [← hpiB44_cur, hvec_eq_int]
  have hI_ae : ∀ᵐ xs : Fin 6 → ℝ ∂μ6, ∀ k : Fin 6, xs k ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
    ae_all_iff.mpr fun k =>
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 6 => μ) k).quasiMeasurePreserving.ae (qLaw_ae_mem_Icc hl)
  let phiG1 (l : Fin 4 → ℕ) (xs : Fin 6 → ℝ) : ℝ :=
    cG4.coeff l * ∏ i : Fin 4, (T ℝ (l i : ℤ)).eval (xs (![0, 1, 2, 3] i) / bohrRawRadius lam)
  let phiG2 (l' : Fin 4 → ℕ) (xs : Fin 6 → ℝ) : ℝ :=
    cG4.coeff l' * ∏ i : Fin 4, (T ℝ (l' i : ℤ)).eval (xs (![0, 4, 5, 3] i) / bohrRawRadius lam)
  let phiB (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) (xs : Fin 6 → ℝ) : ℝ :=
    cK4.coeff p.1 * cK4.coeff p.2 *
      ∑ qs₁ ∈ box4 p.1, ∑ qs₂ ∈ box4 p.2,
        (∏ j : Fin 4, chebToQHCoeff hl (p.1 j) (qs₁ j)) *
        (∏ j : Fin 4, chebToQHCoeff hl (p.2 j) (qs₂ j)) *
        ((∑ k₀ ∈ Finset.range (qs₁ 0 + qs₂ 0 + 1), Real.exp (-θ * (k₀ : ℝ)) * tripleQH hl k₀ (qs₁ 0) (qs₂ 0) * orthoQHermite lam k₀ (xs 0)) *
         (Real.exp (-θ * (qs₁ 1 : ℝ)) * orthoQHermite lam (qs₁ 1) (xs 1)) *
         (Real.exp (-θ * (qs₁ 2 : ℝ)) * orthoQHermite lam (qs₁ 2) (xs 2)) *
         (∑ k₃ ∈ Finset.range (qs₁ 3 + qs₂ 3 + 1), Real.exp (-θ * (k₃ : ℝ)) * tripleQH hl k₃ (qs₁ 3) (qs₂ 3) * orthoQHermite lam k₃ (xs 3)) *
         (Real.exp (-θ * (qs₂ 1 : ℝ)) * orthoQHermite lam (qs₂ 1) (xs 4)) *
         (Real.exp (-θ * (qs₂ 2 : ℝ)) * orthoQHermite lam (qs₂ 2) (xs 5)))
  let term (t : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (xs : Fin 6 → ℝ) : ℝ :=
    (phiG1 t.1.1 xs * phiG2 t.1.2 xs) * phiB t.2 xs *
      (orthoBasis4 lam m.val ![xs 0, xs 1, xs 2, xs 3] * orthoBasis4 lam n.val ![xs 0, xs 4, xs 5, xs 3])
  let M_mn : ℝ := (qHermiteConst lam) ^ 8 * (∏ i : Fin 4, ((m.val i : ℝ) + 1)) * (∏ j : Fin 4, ((n.val j : ℝ) + 1))
  have hMmn_nn : 0 ≤ M_mn := by dsimp only [M_mn]; positivity
  have hsumG0 : Summable (fun l : Fin 4 → ℕ => |cG4.coeff l|) :=
    cG4.summable_weighted.of_nonneg_of_le (fun _ => abs_nonneg _) fun l => le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR.le)
  have hsumK4 : Summable (fun p : Fin 4 → ℕ => |cK4.coeff p| * ∏ i : Fin 4, ((p i : ℝ) + 1) ^ 4) :=
    chebRep_summable_poly hl cK4 4
  have hphiB_bd : ∀ (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) (xs : Fin 6 → ℝ),
      (∀ k, xs k ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
      |phiB p xs| ≤ (qHermiteConst lam) ^ 8 * ((|cK4.coeff p.1| * ∏ i : Fin 4, ((p.1 i : ℝ) + 1) ^ 4) *
        (|cK4.coeff p.2| * ∏ j : Fin 4, ((p.2 j : ℝ) + 1) ^ 4)) := by
    intro p xs hxs
    dsimp only [phiB]; rw [abs_mul, abs_mul]
    have hbox : |∑ qs₁ ∈ box4 p.1, ∑ qs₂ ∈ box4 p.2,
        (∏ j : Fin 4, chebToQHCoeff hl (p.1 j) (qs₁ j)) *
        (∏ j : Fin 4, chebToQHCoeff hl (p.2 j) (qs₂ j)) *
        ((∑ k₀ ∈ Finset.range (qs₁ 0 + qs₂ 0 + 1), Real.exp (-θ * (k₀ : ℝ)) * tripleQH hl k₀ (qs₁ 0) (qs₂ 0) * orthoQHermite lam k₀ (xs 0)) *
         (Real.exp (-θ * (qs₁ 1 : ℝ)) * orthoQHermite lam (qs₁ 1) (xs 1)) *
         (Real.exp (-θ * (qs₁ 2 : ℝ)) * orthoQHermite lam (qs₁ 2) (xs 2)) *
         (∑ k₃ ∈ Finset.range (qs₁ 3 + qs₂ 3 + 1), Real.exp (-θ * (k₃ : ℝ)) * tripleQH hl k₃ (qs₁ 3) (qs₂ 3) * orthoQHermite lam k₃ (xs 3)) *
         (Real.exp (-θ * (qs₂ 1 : ℝ)) * orthoQHermite lam (qs₂ 1) (xs 4)) *
         (Real.exp (-θ * (qs₂ 2 : ℝ)) * orthoQHermite lam (qs₂ 2) (xs 5)))| ≤
        (qHermiteConst lam) ^ 8 * (∏ i : Fin 4, ((p.1 i : ℝ) + 1) ^ 4) * (∏ j : Fin 4, ((p.2 j : ℝ) + 1) ^ 4) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ qs₁ ∈ box4 p.1, |∑ qs₂ ∈ box4 p.2, _|
          ≤ ∑ qs₁ ∈ box4 p.1, ∑ qs₂ ∈ box4 p.2, |(∏ j, chebToQHCoeff hl (p.1 j) (qs₁ j)) * (∏ j, chebToQHCoeff hl (p.2 j) (qs₂ j)) * _| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _qs₁ ∈ box4 p.1, ∑ _qs₂ ∈ box4 p.2,
              ((qHermiteConst lam) ^ 8 * (∏ i : Fin 4, ((p.1 i : ℝ) + 1) ^ 3) * (∏ j : Fin 4, ((p.2 j : ℝ) + 1) ^ 3)) := by
            refine Finset.sum_le_sum fun qs₁ hqs₁ => Finset.sum_le_sum fun qs₂ hqs₂ => ?_
            have hq1 : ∀ j, ((qs₁ j : ℝ) + 1) ≤ (p.1 j : ℝ) + 1 := fun j => by
              exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hqs₁ j))) 1
            have hq2 : ∀ j, ((qs₂ j : ℝ) + 1) ≤ (p.2 j : ℝ) + 1 := fun j => by
              exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hqs₂ j))) 1
            rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
            have hc1 : (∏ j, |chebToQHCoeff hl (p.1 j) (qs₁ j)|) ≤ 1 := Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => chebToQHCoeff_abs_le_one hl (p.1 j) (qs₁ j)
            have hc2 : (∏ j, |chebToQHCoeff hl (p.2 j) (qs₂ j)|) ≤ 1 := Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => chebToQHCoeff_abs_le_one hl (p.2 j) (qs₂ j)
            have hsum_k : ∀ (a1 a2 b1 b2 : ℕ) (x : ℝ), ((a1 : ℝ) + 1) ≤ (b1 : ℝ) + 1 → ((a2 : ℝ) + 1) ≤ (b2 : ℝ) + 1 →
                x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
                |∑ k ∈ Finset.range (a1 + a2 + 1), Real.exp (-θ * (k : ℝ)) * tripleQH hl k a1 a2 * orthoQHermite lam k x| ≤
                  (qHermiteConst lam) ^ 2 * ((b1 : ℝ) + 1) ^ 3 * ((b2 : ℝ) + 1) ^ 3 := by
              intro a1 a2 b1 b2 x ha1 ha2 hx
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              calc ∑ k ∈ Finset.range (a1 + a2 + 1), |Real.exp (-θ * (k : ℝ)) * tripleQH hl k a1 a2 * orthoQHermite lam k x|
                  ≤ ∑ _k ∈ Finset.range (a1 + a2 + 1), ((qHermiteConst lam) ^ 2 * (((b1 : ℝ) + 1) * ((b2 : ℝ) + 1)) ^ 2) := by
                    refine Finset.sum_le_sum fun k hk => ?_
                    have hkl : ((k : ℝ) + 1) ≤ ((b1 : ℝ) + 1) * ((b2 : ℝ) + 1) := by
                      have : (k : ℝ) ≤ (a1 : ℝ) + (a2 : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                      nlinarith [Nat.cast_nonneg (α := ℝ) a1, Nat.cast_nonneg (α := ℝ) a2]
                    have hexp : Real.exp (-θ * (k : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
                    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
                    calc _ ≤ 1 * (qHermiteConst lam * (((b1 : ℝ) + 1) * ((b2 : ℝ) + 1))) *
                            (qHermiteConst lam * (((b1 : ℝ) + 1) * ((b2 : ℝ) + 1))) :=
                          mul_le_mul (mul_le_mul hexp ((tripleQH_abs_le hl k a1 a2).trans (mul_le_mul_of_nonneg_left hkl hBq.le)) (abs_nonneg _) zero_le_one)
                            ((orthoQHermite_abs_le hl k hx).trans (mul_le_mul_of_nonneg_left hkl hBq.le)) (abs_nonneg _) (by positivity)
                      _ = _ := by ring
                _ = ((a1 + a2 + 1 : ℕ) : ℝ) * ((qHermiteConst lam) ^ 2 * (((b1 : ℝ) + 1) * ((b2 : ℝ) + 1)) ^ 2) := by
                    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                _ ≤ (((b1 : ℝ) + 1) * ((b2 : ℝ) + 1)) * ((qHermiteConst lam) ^ 2 * (((b1 : ℝ) + 1) * ((b2 : ℝ) + 1)) ^ 2) := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a1, Nat.cast_nonneg (α := ℝ) a2]
                _ = _ := by ring
            have h1d : ∀ (q b : ℕ) (x : ℝ), ((q : ℝ) + 1) ≤ (b : ℝ) + 1 → x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
                |Real.exp (-θ * (q : ℝ)) * orthoQHermite lam q x| ≤ qHermiteConst lam * ((b : ℝ) + 1) ^ 3 := fun q b x hqb hx => by
              have hexp : Real.exp (-θ * (q : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) q])
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              have hle3 : ((b : ℝ) + 1) ≤ ((b : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) b]) (by omega)
              calc _ ≤ 1 * (qHermiteConst lam * ((q : ℝ) + 1)) := mul_le_mul hexp (orthoQHermite_abs_le hl q hx) (abs_nonneg _) zero_le_one
                _ ≤ qHermiteConst lam * ((b : ℝ) + 1) ^ 3 := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (hqb.trans hle3) hBq.le
            have h6 : |(∑ k₀ ∈ Finset.range (qs₁ 0 + qs₂ 0 + 1), Real.exp (-θ * (k₀ : ℝ)) * tripleQH hl k₀ (qs₁ 0) (qs₂ 0) * orthoQHermite lam k₀ (xs 0)) *
                  (Real.exp (-θ * (qs₁ 1 : ℝ)) * orthoQHermite lam (qs₁ 1) (xs 1)) *
                  (Real.exp (-θ * (qs₁ 2 : ℝ)) * orthoQHermite lam (qs₁ 2) (xs 2)) *
                  (∑ k₃ ∈ Finset.range (qs₁ 3 + qs₂ 3 + 1), Real.exp (-θ * (k₃ : ℝ)) * tripleQH hl k₃ (qs₁ 3) (qs₂ 3) * orthoQHermite lam k₃ (xs 3)) *
                  (Real.exp (-θ * (qs₂ 1 : ℝ)) * orthoQHermite lam (qs₂ 1) (xs 4)) *
                  (Real.exp (-θ * (qs₂ 2 : ℝ)) * orthoQHermite lam (qs₂ 2) (xs 5))| ≤
                (qHermiteConst lam) ^ 8 * (∏ i : Fin 4, ((p.1 i : ℝ) + 1) ^ 3) * (∏ j : Fin 4, ((p.2 j : ℝ) + 1) ^ 3) := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, Fin.prod_univ_four, Fin.prod_univ_four]
              have h0 := hsum_k (qs₁ 0) (qs₂ 0) (p.1 0) (p.2 0) (xs 0) (hq1 0) (hq2 0) (hxs 0)
              have h1 := h1d (qs₁ 1) (p.1 1) (xs 1) (hq1 1) (hxs 1)
              have h2 := h1d (qs₁ 2) (p.1 2) (xs 2) (hq1 2) (hxs 2)
              have h3 := hsum_k (qs₁ 3) (qs₂ 3) (p.1 3) (p.2 3) (xs 3) (hq1 3) (hq2 3) (hxs 3)
              have h4 := h1d (qs₂ 1) (p.2 1) (xs 4) (hq2 1) (hxs 4)
              have h5 := h1d (qs₂ 2) (p.2 2) (xs 5) (hq2 2) (hxs 5)
              calc _ ≤ ((qHermiteConst lam) ^ 2 * ((p.1 0 : ℝ) + 1) ^ 3 * ((p.2 0 : ℝ) + 1) ^ 3) *
                      (qHermiteConst lam * ((p.1 1 : ℝ) + 1) ^ 3) * (qHermiteConst lam * ((p.1 2 : ℝ) + 1) ^ 3) *
                      ((qHermiteConst lam) ^ 2 * ((p.1 3 : ℝ) + 1) ^ 3 * ((p.2 3 : ℝ) + 1) ^ 3) *
                      (qHermiteConst lam * ((p.2 1 : ℝ) + 1) ^ 3) * (qHermiteConst lam * ((p.2 2 : ℝ) + 1) ^ 3) :=
                    mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h0 h1 (abs_nonneg _) (by positivity))
                      h2 (abs_nonneg _) (by positivity)) h3 (abs_nonneg _) (by positivity))
                      h4 (abs_nonneg _) (by positivity)) h5 (abs_nonneg _) (by positivity)
                _ = _ := by
                    generalize ((p.1 0 : ℝ) + 1) = A0; generalize ((p.1 1 : ℝ) + 1) = A1
                    generalize ((p.1 2 : ℝ) + 1) = A2; generalize ((p.1 3 : ℝ) + 1) = A3
                    generalize ((p.2 0 : ℝ) + 1) = B0; generalize ((p.2 1 : ℝ) + 1) = B1
                    generalize ((p.2 2 : ℝ) + 1) = B2; generalize ((p.2 3 : ℝ) + 1) = B3; ring
            exact (mul_le_mul (mul_le_mul hc1 hc2 (by positivity) zero_le_one) h6 (by positivity) (by norm_num)).trans_eq (by rw [one_mul, one_mul])
        _ = ((box4 p.1).card : ℝ) * ((box4 p.2).card : ℝ) *
              ((qHermiteConst lam) ^ 8 * (∏ i, ((p.1 i : ℝ) + 1) ^ 3) * (∏ j, ((p.2 j : ℝ) + 1) ^ 3)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ = _ := by
            have hc4 : ∀ q : Fin 4 → ℕ, ((box4 q).card : ℝ) = ∏ i : Fin 4, ((q i : ℝ) + 1) := fun q => by
              dsimp only [box4]; rw [Fintype.card_piFinset]; push_cast; exact Finset.prod_congr rfl fun i _ => by simp
            rw [hc4 p.1, hc4 p.2]
            have h4 : ∀ q : Fin 4 → ℕ, (∏ i : Fin 4, ((q i : ℝ) + 1)) * (∏ i : Fin 4, ((q i : ℝ) + 1) ^ 3) =
                ∏ i : Fin 4, ((q i : ℝ) + 1) ^ 4 := fun q => by
              rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by ring
            calc _ = (qHermiteConst lam) ^ 8 * ((∏ i, ((p.1 i : ℝ) + 1)) * (∏ i, ((p.1 i : ℝ) + 1) ^ 3)) *
                      ((∏ j, ((p.2 j : ℝ) + 1)) * (∏ j, ((p.2 j : ℝ) + 1) ^ 3)) := by ring
              _ = _ := by rw [h4 p.1, h4 p.2]
    calc |cK4.coeff p.1| * |cK4.coeff p.2| * _ ≤ |cK4.coeff p.1| * |cK4.coeff p.2| *
          ((qHermiteConst lam) ^ 8 * (∏ i, ((p.1 i : ℝ) + 1) ^ 4) * (∏ j, ((p.2 j : ℝ) + 1) ^ 4)) :=
          mul_le_mul_of_nonneg_left hbox (by positivity)
      _ = _ := by ring
  let B_term (t : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × ((Fin 4 → ℕ) × (Fin 4 → ℕ))) : ℝ :=
    (|cG4.coeff t.1.1| * |cG4.coeff t.1.2|) *
      ((qHermiteConst lam) ^ 8 * ((|cK4.coeff t.2.1| * ∏ i : Fin 4, ((t.2.1 i : ℝ) + 1) ^ 4) *
        (|cK4.coeff t.2.2| * ∏ j : Fin 4, ((t.2.2 j : ℝ) + 1) ^ 4))) * M_mn
  have hB_sum : Summable B_term :=
    ((hsumG0.mul_of_nonneg hsumG0 (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).mul_of_nonneg
      ((hsumK4.mul_of_nonneg hsumK4 (fun _ => by positivity) (fun _ => by positivity)).mul_left ((qHermiteConst lam) ^ 8))
      (fun _ => by positivity) (fun _ => by positivity)).mul_right M_mn
  have hterm_meas : ∀ t, AEStronglyMeasurable (term t) μ6 := fun t => by
    have h1 : Continuous (phiG1 t.1.1) := continuous_const.mul (continuous_finset_prod _ fun i _ =>
      ((T ℝ (t.1.1 i : ℤ)).continuous).comp ((continuous_apply (![0, 1, 2, 3] i)).div_const _))
    have h2 : Continuous (phiG2 t.1.2) := continuous_const.mul (continuous_finset_prod _ fun i _ =>
      ((T ℝ (t.1.2 i : ℤ)).continuous).comp ((continuous_apply (![0, 4, 5, 3] i)).div_const _))
    have h3 : Continuous (phiB t.2) := by
      have hq : ∀ (k : ℕ) (i : Fin 6), Continuous (fun xs : Fin 6 → ℝ => orthoQHermite lam k (xs i)) :=
        fun k i => (orthoQHermite_continuous lam k).comp (continuous_apply i)
      refine continuous_const.mul (continuous_finset_sum _ fun qs₁ _ => continuous_finset_sum _ fun qs₂ _ =>
        continuous_const.mul ((((((continuous_finset_sum _ fun k₀ _ => continuous_const.mul (hq k₀ 0)).mul
          (continuous_const.mul (hq (qs₁ 1) 1))).mul (continuous_const.mul (hq (qs₁ 2) 2))).mul
          (continuous_finset_sum _ fun k₃ _ => continuous_const.mul (hq k₃ 3))).mul
          (continuous_const.mul (hq (qs₂ 1) 4))).mul (continuous_const.mul (hq (qs₂ 2) 5))))
    have h4 : Continuous (fun xs : Fin 6 → ℝ => orthoBasis4 lam m.val ![xs 0, xs 1, xs 2, xs 3]) :=
      continuous_finset_prod _ fun i _ => (orthoQHermite_continuous lam (m.val i)).comp (by fin_cases i <;> exact continuous_apply _)
    have h5 : Continuous (fun xs : Fin 6 → ℝ => orthoBasis4 lam n.val ![xs 0, xs 4, xs 5, xs 3]) :=
      continuous_finset_prod _ fun j _ => (orthoQHermite_continuous lam (n.val j)).comp (by fin_cases j <;> exact continuous_apply _)
    exact (((h1.mul h2).mul h3).mul (h4.mul h5)).aestronglyMeasurable
  have hterm_bd : ∀ t, ∀ᵐ xs : Fin 6 → ℝ ∂μ6, ‖term t xs‖ ≤ B_term t := fun t =>
    hI_ae.mono fun xs hxs => by
      dsimp only [term, B_term]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have hG1 : |phiG1 t.1.1 xs| ≤ |cG4.coeff t.1.1| := by
        dsimp only [phiG1]; rw [abs_mul, Finset.abs_prod]
        exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
          abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs _))
      have hG2 : |phiG2 t.1.2 xs| ≤ |cG4.coeff t.1.2| := by
        dsimp only [phiG2]; rw [abs_mul, Finset.abs_prod]
        exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
          abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs _))
      have hE1 : |orthoBasis4 lam m.val ![xs 0, xs 1, xs 2, xs 3]| ≤ (qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((m.val i : ℝ) + 1) := by
        unfold orthoBasis4; rw [Finset.abs_prod]
        calc _ ≤ ∏ i, (qHermiteConst lam * ((m.val i : ℝ) + 1)) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => orthoQHermite_abs_le hl (m.val i) (by fin_cases i <;> exact hxs _)
          _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      have hE2 : |orthoBasis4 lam n.val ![xs 0, xs 4, xs 5, xs 3]| ≤ (qHermiteConst lam) ^ 4 * ∏ j : Fin 4, ((n.val j : ℝ) + 1) := by
        unfold orthoBasis4; rw [Finset.abs_prod]
        calc _ ≤ ∏ j, (qHermiteConst lam * ((n.val j : ℝ) + 1)) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => orthoQHermite_abs_le hl (n.val j) (by fin_cases j <;> exact hxs _)
          _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      have hE12 : |orthoBasis4 lam m.val ![xs 0, xs 1, xs 2, xs 3] * orthoBasis4 lam n.val ![xs 0, xs 4, xs 5, xs 3]| ≤ M_mn := by
        rw [abs_mul]; exact (mul_le_mul hE1 hE2 (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [M_mn]; ring)
      exact mul_le_mul (mul_le_mul (mul_le_mul hG1 hG2 (abs_nonneg _) (abs_nonneg _)) (hphiB_bd t.2 xs hxs) (abs_nonneg _) (by positivity))
        hE12 (abs_nonneg _) (by positivity)
  have hterm_int : ∀ t, Integrable (term t) μ6 := fun t => Integrable.of_bound (hterm_meas t) (B_term t) (hterm_bd t)
  have hae_eq : (fun xs : Fin 6 → ℝ =>
        fullDressedBasis4 lam m.val (xs 0) (xs 1) (xs 2) (xs 3) *
        fullDressedBasis4 lam n.val (xs 0) (xs 4) (xs 5) (xs 3) *
        markovKernelPow hl θ (nativeB44Fun hl) xs) =ᵐ[μ6]
      fun xs => ∑' t, term t xs := by
    refine hI_ae.mono fun xs hxs => ?_
    have h1 : nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
        nativeGKernel lam (xs 2) (xs 3) * nativeGKernel lam (xs 3) (xs 0) = ∑' l, phiG1 l xs := by
      have hvec : ![xs 0, xs 1, xs 2, xs 3] = fun i : Fin 4 => xs (![0, 1, 2, 3] i) := by funext i; fin_cases i <;> rfl
      simpa only [phiG1, hvec] using cG4.eq_eval ![xs 0, xs 1, xs 2, xs 3] (fun i => by fin_cases i <;> exact hxs _)
    have h2 : nativeGKernel lam (xs 0) (xs 4) * nativeGKernel lam (xs 4) (xs 5) *
        nativeGKernel lam (xs 5) (xs 3) * nativeGKernel lam (xs 3) (xs 0) = ∑' l', phiG2 l' xs := by
      have hvec : ![xs 0, xs 4, xs 5, xs 3] = fun i : Fin 4 => xs (![0, 4, 5, 3] i) := by funext i; fin_cases i <;> rfl
      simpa only [phiG2, hvec] using cG4.eq_eval ![xs 0, xs 4, xs 5, xs 3] (fun i => by fin_cases i <;> exact hxs _)
    have h3 : markovKernelPow hl θ (nativeB44Fun hl) xs = ∑' p, phiB p xs := markovKernelPow_B44_eq_tsum hl hθ hxs
    have hs1 : Summable (fun l => ‖phiG1 l xs‖) :=
      hsumG0.of_nonneg_of_le (fun _ => norm_nonneg _) fun l => by
        rw [Real.norm_eq_abs]; dsimp only [phiG1]; rw [abs_mul, Finset.abs_prod]
        exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
          abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs _))
    have hs2 : Summable (fun l' => ‖phiG2 l' xs‖) :=
      hsumG0.of_nonneg_of_le (fun _ => norm_nonneg _) fun l' => by
        rw [Real.norm_eq_abs]; dsimp only [phiG2]; rw [abs_mul, Finset.abs_prod]
        exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
          abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs _))
    have hs12 : Summable (fun q : (Fin 4 → ℕ) × (Fin 4 → ℕ) => ‖phiG1 q.1 xs * phiG2 q.2 xs‖) := by
      simp_rw [norm_mul]; exact hs1.mul_of_nonneg hs2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hs3 : Summable (fun p => ‖phiB p xs‖) :=
      ((hsumK4.mul_of_nonneg hsumK4 (fun _ => by positivity) (fun _ => by positivity)).mul_left ((qHermiteConst lam) ^ 8)).of_nonneg_of_le
        (fun _ => norm_nonneg _) fun p => by rw [Real.norm_eq_abs]; exact hphiB_bd p xs hxs
    dsimp only; unfold fullDressedBasis4; rw [h1, h2, h3]
    calc ((∑' l, phiG1 l xs) * orthoBasis4 lam m.val ![xs 0, xs 1, xs 2, xs 3]) *
          ((∑' l', phiG2 l' xs) * orthoBasis4 lam n.val ![xs 0, xs 4, xs 5, xs 3]) * (∑' p, phiB p xs)
        = (((∑' l, phiG1 l xs) * (∑' l', phiG2 l' xs)) * (∑' p, phiB p xs)) *
            (orthoBasis4 lam m.val ![xs 0, xs 1, xs 2, xs 3] * orthoBasis4 lam n.val ![xs 0, xs 4, xs 5, xs 3]) := by ring
      _ = ((∑' q : (Fin 4 → ℕ) × (Fin 4 → ℕ), phiG1 q.1 xs * phiG2 q.2 xs) * (∑' p, phiB p xs)) * _ := by
            rw [tsum_mul_tsum_of_summable_norm hs1 hs2]
      _ = (∑' t : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × ((Fin 4 → ℕ) × (Fin 4 → ℕ)), (phiG1 t.1.1 xs * phiG2 t.1.2 xs) * phiB t.2 xs) * _ := by
            rw [tsum_mul_tsum_of_summable_norm hs12 hs3]
      _ = ∑' t, term t xs := by rw [← tsum_mul_right]
  rw [integral_congr_ae hae_eq, MeasureTheory.integral_tsum hterm_meas (by
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun t => ENNReal.ofReal (B_term t)) fun t => ?_) ?_)
    · rw [← ofReal_integral_norm_eq_lintegral_enorm (hterm_int t)]
      exact ENNReal.ofReal_le_ofReal (by
        calc ∫ xs, ‖term t xs‖ ∂μ6 ≤ ∫ _xs, B_term t ∂μ6 := integral_mono_ae (hterm_int t).norm (integrable_const _) (hterm_bd t)
          _ = B_term t := by simp [MeasureTheory.integral_const, probReal_univ])
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by dsimp only [B_term]; positivity) hB_sum]
      exact ENNReal.ofReal_lt_top), ← tsum_mul_left]
  refine tsum_congr fun ⟨⟨l, l'⟩, ⟨p₁, p₂⟩⟩ => ?_
  let piece (r r' qs₁ qs₂ : Fin 4 → ℕ) (xs : Fin 6 → ℝ) : ℝ :=
    (∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
    (∏ i, chebToQHCoeff hl (p₁ i) (qs₁ i)) * (∏ j, chebToQHCoeff hl (p₂ j) (qs₂ j)) *
    ((orthoQHermite lam (r 0) (xs 0) * orthoQHermite lam (r' 0) (xs 0) * orthoQHermite lam (m.val 0) (xs 0) *
        orthoQHermite lam (n.val 0) (xs 0) *
        ∑ k₀ ∈ Finset.range (qs₁ 0 + qs₂ 0 + 1), Real.exp (-θ * (k₀ : ℝ)) * tripleQH hl k₀ (qs₁ 0) (qs₂ 0) * orthoQHermite lam k₀ (xs 0)) *
     (orthoQHermite lam (r 1) (xs 1) * orthoQHermite lam (m.val 1) (xs 1) * (Real.exp (-θ * (qs₁ 1 : ℝ)) * orthoQHermite lam (qs₁ 1) (xs 1))) *
     (orthoQHermite lam (r 2) (xs 2) * orthoQHermite lam (m.val 2) (xs 2) * (Real.exp (-θ * (qs₁ 2 : ℝ)) * orthoQHermite lam (qs₁ 2) (xs 2))) *
     (orthoQHermite lam (r 3) (xs 3) * orthoQHermite lam (r' 3) (xs 3) * orthoQHermite lam (m.val 3) (xs 3) *
        orthoQHermite lam (n.val 3) (xs 3) *
        ∑ k₃ ∈ Finset.range (qs₁ 3 + qs₂ 3 + 1), Real.exp (-θ * (k₃ : ℝ)) * tripleQH hl k₃ (qs₁ 3) (qs₂ 3) * orthoQHermite lam k₃ (xs 3)) *
     (orthoQHermite lam (r' 1) (xs 4) * orthoQHermite lam (n.val 1) (xs 4) * (Real.exp (-θ * (qs₂ 1 : ℝ)) * orthoQHermite lam (qs₂ 1) (xs 4))) *
     (orthoQHermite lam (r' 2) (xs 5) * orthoQHermite lam (n.val 2) (xs 5) * (Real.exp (-θ * (qs₂ 2 : ℝ)) * orthoQHermite lam (qs₂ 2) (xs 5))))
  have hae_exp : term ((l, l'), (p₁, p₂)) =ᵐ[μ6] fun xs =>
      cG4.coeff l * cG4.coeff l' * cK4.coeff p₁ * cK4.coeff p₂ *
        ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs₁ ∈ box4 p₁, ∑ qs₂ ∈ box4 p₂, piece r r' qs₁ qs₂ xs := by
    refine hI_ae.mono fun xs hxs => ?_
    have hT1 : (∏ i : Fin 4, (T ℝ (l i : ℤ)).eval (xs (![0, 1, 2, 3] i) / bohrRawRadius lam)) =
        ∑ r ∈ box4 l, (∏ i, chebToQHCoeff hl (l i) (r i)) * ∏ i, orthoQHermite lam (r i) (xs (![0, 1, 2, 3] i)) := by
      have h1 : ∀ i : Fin 4, (T ℝ (l i : ℤ)).eval (xs (![0, 1, 2, 3] i) / bohrRawRadius lam) =
          ∑ r ∈ Finset.range (l i + 1), chebToQHCoeff hl (l i) r * orthoQHermite lam r (xs (![0, 1, 2, 3] i)) :=
        fun i => chebT_eq_sum_orthoQHermite hl (l i) (hxs _)
      simp_rw [h1, Finset.prod_univ_sum]; dsimp only [box4]
      exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib
    have hT2 : (∏ i : Fin 4, (T ℝ (l' i : ℤ)).eval (xs (![0, 4, 5, 3] i) / bohrRawRadius lam)) =
        ∑ r' ∈ box4 l', (∏ i, chebToQHCoeff hl (l' i) (r' i)) * ∏ i, orthoQHermite lam (r' i) (xs (![0, 4, 5, 3] i)) := by
      have h1 : ∀ i : Fin 4, (T ℝ (l' i : ℤ)).eval (xs (![0, 4, 5, 3] i) / bohrRawRadius lam) =
          ∑ r' ∈ Finset.range (l' i + 1), chebToQHCoeff hl (l' i) r' * orthoQHermite lam r' (xs (![0, 4, 5, 3] i)) :=
        fun i => chebT_eq_sum_orthoQHermite hl (l' i) (hxs _)
      simp_rw [h1, Finset.prod_univ_sum]; dsimp only [box4]
      exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib
    dsimp only [term, phiG1, phiG2, phiB]; rw [hT1, hT2]
    have hpull4 : ∀ (c1 c2 c3 s1 s2 s3 w : ℝ),
        (c1 * s1) * (c2 * s2) * (c3 * s3) * w = (c1 * c2 * c3) * (((s1 * s2) * s3) * w) := by intros; ring
    have hexp4 : ∀ (s₁ s₂ s₃ s₄ : Finset (Fin 4 → ℕ))
        (a b : (Fin 4 → ℕ) → ℝ) (c : (Fin 4 → ℕ) → (Fin 4 → ℕ) → ℝ) (w : ℝ),
        (((∑ x ∈ s₁, a x) * ∑ y ∈ s₂, b y) * ∑ u ∈ s₃, ∑ v ∈ s₄, c u v) * w =
        ∑ x ∈ s₁, ∑ y ∈ s₂, ∑ u ∈ s₃, ∑ v ∈ s₄, a x * b y * c u v * w := by
      intro s₁ s₂ s₃ s₄ a b c w
      rw [Finset.sum_mul (s := s₁), Finset.sum_mul (s := s₁), Finset.sum_mul (s := s₁)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum (s := s₂), Finset.sum_mul (s := s₂), Finset.sum_mul (s := s₂)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum (s := s₃), Finset.sum_mul (s := s₃)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum (s := s₄), Finset.sum_mul (s := s₄)]
    rw [hpull4, show cG4.coeff l * cG4.coeff l' * (cK4.coeff p₁ * cK4.coeff p₂) = cG4.coeff l * cG4.coeff l' * cK4.coeff p₁ * cK4.coeff p₂ by ring]
    congr 1; rw [hexp4 (box4 l) (box4 l') (box4 p₁) (box4 p₂)]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ =>
      Finset.sum_congr rfl fun qs₁ _ => Finset.sum_congr rfl fun qs₂ _ => ?_
    dsimp only [piece]; unfold orthoBasis4
    simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hpiece_int : ∀ r r' qs₁ qs₂, Integrable (piece r r' qs₁ qs₂) μ6 := fun r r' qs₁ qs₂ =>
    qLaw_pi_integrable_of_continuousOn hl (Continuous.continuousOn (by
      have hq : ∀ (k : ℕ) (i : Fin 6), Continuous (fun xs : Fin 6 → ℝ => orthoQHermite lam k (xs i)) :=
        fun k i => (orthoQHermite_continuous lam k).comp (continuous_apply i)
      have h0 : Continuous (fun xs : Fin 6 → ℝ =>
          orthoQHermite lam (r 0) (xs 0) * orthoQHermite lam (r' 0) (xs 0) * orthoQHermite lam (m.val 0) (xs 0) *
          orthoQHermite lam (n.val 0) (xs 0) * ∑ k₀ ∈ Finset.range (qs₁ 0 + qs₂ 0 + 1),
            Real.exp (-θ * (k₀ : ℝ)) * tripleQH hl k₀ (qs₁ 0) (qs₂ 0) * orthoQHermite lam k₀ (xs 0)) :=
        ((((hq (r 0) 0).mul (hq (r' 0) 0)).mul (hq (m.val 0) 0)).mul (hq (n.val 0) 0)).mul
          (continuous_finset_sum _ fun k₀ _ => continuous_const.mul (hq k₀ 0))
      have h1 : Continuous (fun xs : Fin 6 → ℝ =>
          orthoQHermite lam (r 1) (xs 1) * orthoQHermite lam (m.val 1) (xs 1) * (Real.exp (-θ * (qs₁ 1 : ℝ)) * orthoQHermite lam (qs₁ 1) (xs 1))) :=
        ((hq (r 1) 1).mul (hq (m.val 1) 1)).mul (continuous_const.mul (hq (qs₁ 1) 1))
      have h2 : Continuous (fun xs : Fin 6 → ℝ =>
          orthoQHermite lam (r 2) (xs 2) * orthoQHermite lam (m.val 2) (xs 2) * (Real.exp (-θ * (qs₁ 2 : ℝ)) * orthoQHermite lam (qs₁ 2) (xs 2))) :=
        ((hq (r 2) 2).mul (hq (m.val 2) 2)).mul (continuous_const.mul (hq (qs₁ 2) 2))
      have h3 : Continuous (fun xs : Fin 6 → ℝ =>
          orthoQHermite lam (r 3) (xs 3) * orthoQHermite lam (r' 3) (xs 3) * orthoQHermite lam (m.val 3) (xs 3) *
          orthoQHermite lam (n.val 3) (xs 3) * ∑ k₃ ∈ Finset.range (qs₁ 3 + qs₂ 3 + 1),
            Real.exp (-θ * (k₃ : ℝ)) * tripleQH hl k₃ (qs₁ 3) (qs₂ 3) * orthoQHermite lam k₃ (xs 3)) :=
        ((((hq (r 3) 3).mul (hq (r' 3) 3)).mul (hq (m.val 3) 3)).mul (hq (n.val 3) 3)).mul
          (continuous_finset_sum _ fun k₃ _ => continuous_const.mul (hq k₃ 3))
      have h4 : Continuous (fun xs : Fin 6 → ℝ =>
          orthoQHermite lam (r' 1) (xs 4) * orthoQHermite lam (n.val 1) (xs 4) * (Real.exp (-θ * (qs₂ 1 : ℝ)) * orthoQHermite lam (qs₂ 1) (xs 4))) :=
        ((hq (r' 1) 4).mul (hq (n.val 1) 4)).mul (continuous_const.mul (hq (qs₂ 1) 4))
      have h5 : Continuous (fun xs : Fin 6 → ℝ =>
          orthoQHermite lam (r' 2) (xs 5) * orthoQHermite lam (n.val 2) (xs 5) * (Real.exp (-θ * (qs₂ 2 : ℝ)) * orthoQHermite lam (qs₂ 2) (xs 5))) :=
        ((hq (r' 2) 5).mul (hq (n.val 2) 5)).mul (continuous_const.mul (hq (qs₂ 2) 5))
      exact continuous_const.mul (((((h0.mul h1).mul h2).mul h3).mul h4).mul h5)))
  rw [integral_congr_ae hae_exp, integral_const_mul,
    integral_finset_sum _ fun r _ => integrable_finset_sum _ fun r' _ =>
      integrable_finset_sum _ fun qs₁ _ => integrable_finset_sum _ fun qs₂ _ => hpiece_int r r' qs₁ qs₂]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  congr 1; refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finset_sum _ fun r' _ => integrable_finset_sum _ fun qs₁ _ => integrable_finset_sum _ fun qs₂ _ => hpiece_int r r' qs₁ qs₂]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [integral_finset_sum _ fun qs₁ _ => integrable_finset_sum _ fun qs₂ _ => hpiece_int r r' qs₁ qs₂]
  refine Finset.sum_congr rfl fun qs₁ _ => ?_
  rw [integral_finset_sum _ fun qs₂ _ => hpiece_int r r' qs₁ qs₂]
  refine Finset.sum_congr rfl fun qs₂ _ => ?_
  let f6 (k : Fin 6) (x : ℝ) : ℝ :=
    match k with
    | 0 => orthoQHermite lam (r 0) x * orthoQHermite lam (r' 0) x * orthoQHermite lam (m.val 0) x *
             orthoQHermite lam (n.val 0) x *
             ∑ k₀ ∈ Finset.range (qs₁ 0 + qs₂ 0 + 1), Real.exp (-θ * (k₀ : ℝ)) * tripleQH hl k₀ (qs₁ 0) (qs₂ 0) * orthoQHermite lam k₀ x
    | 1 => orthoQHermite lam (r 1) x * orthoQHermite lam (m.val 1) x * (Real.exp (-θ * (qs₁ 1 : ℝ)) * orthoQHermite lam (qs₁ 1) x)
    | 2 => orthoQHermite lam (r 2) x * orthoQHermite lam (m.val 2) x * (Real.exp (-θ * (qs₁ 2 : ℝ)) * orthoQHermite lam (qs₁ 2) x)
    | 3 => orthoQHermite lam (r 3) x * orthoQHermite lam (r' 3) x * orthoQHermite lam (m.val 3) x *
             orthoQHermite lam (n.val 3) x *
             ∑ k₃ ∈ Finset.range (qs₁ 3 + qs₂ 3 + 1), Real.exp (-θ * (k₃ : ℝ)) * tripleQH hl k₃ (qs₁ 3) (qs₂ 3) * orthoQHermite lam k₃ x
    | 4 => orthoQHermite lam (r' 1) x * orthoQHermite lam (n.val 1) x * (Real.exp (-θ * (qs₂ 1 : ℝ)) * orthoQHermite lam (qs₂ 1) x)
    | 5 => orthoQHermite lam (r' 2) x * orthoQHermite lam (n.val 2) x * (Real.exp (-θ * (qs₂ 2 : ℝ)) * orthoQHermite lam (qs₂ 2) x)
  have hpeq : piece r r' qs₁ qs₂ = fun xs =>
      ((∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
       (∏ i, chebToQHCoeff hl (p₁ i) (qs₁ i)) * (∏ j, chebToQHCoeff hl (p₂ j) (qs₂ j))) * ∏ k : Fin 6, f6 k (xs k) := by
    funext xs; dsimp only [piece]; congr 1; rw [Fin.prod_univ_six]
  rw [hpeq, integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod (f := f6)]
  congr 1
  have hshared : ∀ (a1 a2 m1 n1 q1 q2 : ℕ),
      (∫ x, orthoQHermite lam a1 x * orthoQHermite lam a2 x * orthoQHermite lam m1 x * orthoQHermite lam n1 x *
        ∑ k ∈ Finset.range (q1 + q2 + 1), Real.exp (-θ * (k : ℝ)) * tripleQH hl k q1 q2 * orthoQHermite lam k x ∂μ) =
      ∑ p ∈ Finset.range (a1 + a2 + 1), tripleQH hl a1 a2 p * nativeSharedPairKernel hl θ p q1 q2 m1 n1 := by
    intro a1 a2 m1 n1 q1 q2
    have hae1 : (fun x => orthoQHermite lam a1 x * orthoQHermite lam a2 x * orthoQHermite lam m1 x * orthoQHermite lam n1 x *
          ∑ k ∈ Finset.range (q1 + q2 + 1), Real.exp (-θ * (k : ℝ)) * tripleQH hl k q1 q2 * orthoQHermite lam k x) =ᵐ[μ]
        fun x => ∑ p ∈ Finset.range (a1 + a2 + 1), ∑ k ∈ Finset.range (q1 + q2 + 1),
          (tripleQH hl a1 a2 p * (Real.exp (-θ * (k : ℝ)) * tripleQH hl k q1 q2)) *
            (orthoQHermite lam p x * orthoQHermite lam k x * orthoQHermite lam m1 x * orthoQHermite lam n1 x) :=
      (qLaw_ae_mem_Icc hl).mono fun x hx => by
        dsimp only
        rw [orthoQHermite_mul_eq_sum hl a1 a2 hx]
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    have hpk_int : ∀ p k : ℕ, Integrable (fun x =>
        (tripleQH hl a1 a2 p * (Real.exp (-θ * (k : ℝ)) * tripleQH hl k q1 q2)) *
          (orthoQHermite lam p x * orthoQHermite lam k x * orthoQHermite lam m1 x * orthoQHermite lam n1 x)) μ :=
      fun p k => qLaw_integrable_of_continuousOn hl (Continuous.continuousOn (continuous_const.mul
        ((((orthoQHermite_continuous lam p).mul (orthoQHermite_continuous lam k)).mul
          (orthoQHermite_continuous lam m1)).mul (orthoQHermite_continuous lam n1))))
    rw [integral_congr_ae hae1, integral_finset_sum _ fun p _ => integrable_finset_sum _ fun k _ => hpk_int p k]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finset_sum _ fun k _ => hpk_int p k]
    unfold nativeSharedPairKernel; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, ← quadQH_eq_integral hl p k m1 n1, mul_assoc]
  have hsingle : ∀ (a1 m1 q1 : ℕ),
      (∫ x, orthoQHermite lam a1 x * orthoQHermite lam m1 x * (Real.exp (-θ * (q1 : ℝ)) * orthoQHermite lam q1 x) ∂μ) =
      native1DCoeff hl θ a1 m1 q1 := by
    intro a1 m1 q1
    have : (fun x => orthoQHermite lam a1 x * orthoQHermite lam m1 x * (Real.exp (-θ * (q1 : ℝ)) * orthoQHermite lam q1 x)) =
        fun x => Real.exp (-θ * (q1 : ℝ)) * (orthoQHermite lam a1 x * orthoQHermite lam m1 x * orthoQHermite lam q1 x) :=
      funext fun x => by ring
    rw [this, integral_const_mul]; rfl
  rw [Fin.prod_univ_six, Fin.prod_univ_four]
  simp only [f6, nativeB44Factor, hshared, hsingle]; ring

/-- Reusable 1D weighted Schur summation over `p ∈ range (a1 + a2 + 1)` with `tripleQH hl a1 a2 p`. -/
private theorem pairSum_1d_weighted_schur {lam : ℝ} (hl : 0 < lam) (s h a1 a2 l1 l2 : ℕ)
    (K : ℕ → ℕ → ℕ → ℂ) {C_K : ℝ} (hCK : 0 ≤ C_K)
    (hl1 : ((a1 : ℝ) + 1) ≤ (l1 : ℝ) + 1) (hl2 : ((a2 : ℝ) + 1) ≤ (l2 : ℝ) + 1)
    (hK : ∀ p, (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K p j.val q.val‖ ≤
        C_K * ((p : ℝ) + 1) ^ (s + 4)) ∧
      (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K p j.val q.val‖ ≤
        C_K * ((p : ℝ) + 1) ^ (s + 4))) :
    let S (j q : ℕ) : ℂ := ∑ p ∈ Finset.range (a1 + a2 + 1), (tripleQH hl a1 a2 p : ℂ) * K p j q
    (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖S j.val q.val‖ ≤
      C_K * qHermiteConst lam * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5)) ∧
    (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖S j.val q.val‖ ≤
      C_K * qHermiteConst lam * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5)) := by
  intro S
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hp_le : ∀ p ∈ Finset.range (a1 + a2 + 1), ((p : ℝ) + 1) ≤ ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) := by
    intro p hp
    have h1 : (p : ℝ) ≤ (a1 : ℝ) + (a2 : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    nlinarith [Nat.cast_nonneg (α := ℝ) a1, Nat.cast_nonneg (α := ℝ) a2]
  constructor
  · intro j
    calc ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖S j.val q.val‖
        ≤ ∑ p ∈ Finset.range (a1 + a2 + 1), |tripleQH hl a1 a2 p| *
            ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K p j.val q.val‖ := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_le_sum fun q _ => ?_
          calc _ ≤ (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
                  ∑ p ∈ Finset.range (a1 + a2 + 1), ‖(tripleQH hl a1 a2 p : ℂ) * K p j.val q.val‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
            _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
      _ ≤ ∑ _p ∈ Finset.range (a1 + a2 + 1),
            (qHermiteConst lam * ((l1 : ℝ) + 1) * (C_K * (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) ^ (s + 4))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have htr := (tripleQH_abs_le hl a1 a2 p).trans (mul_le_mul_of_nonneg_left hl1 hBq.le)
          have h1 := ((hK p).1 j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hp_le p hp) (s + 4)) hCK)
          exact mul_le_mul htr h1 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = ((a1 + a2 + 1 : ℕ) : ℝ) * (qHermiteConst lam * ((l1 : ℝ) + 1) * (C_K * (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) ^ (s + 4))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) * (qHermiteConst lam * ((l1 : ℝ) + 1) * (C_K * (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) ^ (s + 4))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a1, Nat.cast_nonneg (α := ℝ) a2]
      _ = C_K * qHermiteConst lam * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) := by
          rw [mul_pow, show s + 6 = (s + 4) + 2 by omega, show s + 5 = (s + 4) + 1 by omega, pow_add, pow_succ]; ring
  · intro q
    calc ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖S j.val q.val‖
        ≤ ∑ p ∈ Finset.range (a1 + a2 + 1), |tripleQH hl a1 a2 p| *
            ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K p j.val q.val‖ := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_le_sum fun j _ => ?_
          calc _ ≤ (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
                  ∑ p ∈ Finset.range (a1 + a2 + 1), ‖(tripleQH hl a1 a2 p : ℂ) * K p j.val q.val‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
            _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
      _ ≤ ∑ _p ∈ Finset.range (a1 + a2 + 1),
            (qHermiteConst lam * ((l1 : ℝ) + 1) * (C_K * (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) ^ (s + 4))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have htr := (tripleQH_abs_le hl a1 a2 p).trans (mul_le_mul_of_nonneg_left hl1 hBq.le)
          have h1 := ((hK p).2 q).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hp_le p hp) (s + 4)) hCK)
          exact mul_le_mul htr h1 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = ((a1 + a2 + 1 : ℕ) : ℝ) * (qHermiteConst lam * ((l1 : ℝ) + 1) * (C_K * (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) ^ (s + 4))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) * (qHermiteConst lam * ((l1 : ℝ) + 1) * (C_K * (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) ^ (s + 4))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a1, Nat.cast_nonneg (α := ℝ) a2]
      _ = C_K * qHermiteConst lam * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) := by
          rw [mul_pow, show s + 6 = (s + 4) + 2 by omega, show s + 5 = (s + 4) + 1 by omega, pow_add, pow_succ]; ring

/-- Uniform bound `coarseMeshDiam hl hJ₀ ≤ quantileWidthConst hl` for all `hJ₀ : 0 < J₀`. -/
private theorem coarseMeshDiam_le_widthConst {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) :
    coarseMeshDiam hl hJ₀ ≤ quantileWidthConst hl := by
  have h1 := coarseMeshDiam_le hl hJ₀
  have hJ1 : (1 : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast hJ₀
  have hpow : (J₀ : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hqw : 0 ≤ quantileWidthConst hl := by
    have h0 := coarseMeshDiam_nonneg hl hJ₀
    have hp : 0 < (J₀ : ℝ) ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    nlinarith
  exact h1.trans (mul_le_of_le_one_right hqw hpow)

/-- Helper: absolute summability of `tCont` in 6 variables. -/
private theorem sixVar_tCont_summable_norm {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {τ b : ℝ} (hτ : 0 ≤ τ) (hb : 0 < b) (h : ℕ) (α : Fin 6 → Fin J₀) (m n : HeadIdx4 h) :
    let cG4 := nativeG4_chebRep hl
    let box4 (q : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
    Summable fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
      ‖cG4.coeff p.1 * cG4.coeff p.2 *
        ∑ r ∈ box4 p.1, ∑ r' ∈ box4 p.2,
          (∏ i : Fin 4, chebToQHCoeff hl (p.1 i) (r i)) *
          (∏ j : Fin 4, chebToQHCoeff hl (p.2 j) (r' j)) *
          ∏ k : Fin 6, sixVarContFactor hl hJ₀ τ b α r r' m n k‖ := by
  intro cG4 box4
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hBq1 : 1 ≤ qHermiteConst lam := by
    have h1 := orthoQHermite_abs_le hl 0 (show (0 : ℝ) ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) from
      ⟨by linarith [(bohr_raw_radius_lt_wall hl).1], by linarith [(bohr_raw_radius_lt_wall hl).1]⟩)
    simp only [orthoQHermite_zero, abs_one, Nat.cast_zero, zero_add, mul_one] at h1; exact h1
  let M_fac : ℝ := 2 * (qHermiteConst lam) ^ 4 + 1
  have hMfac_pos : 0 < M_fac := by dsimp only [M_fac]; positivity
  have hS1 : Summable (fun l : Fin 4 → ℕ => |cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ 6) :=
    chebRep_summable_poly hl cG4 6
  have hC_prod : Summable (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
      (M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6) *
      ((|cG4.coeff p.1| * ∏ i : Fin 4, ((p.1 i : ℝ) + 1) ^ 6) *
       (|cG4.coeff p.2| * ∏ j : Fin 4, ((p.2 j : ℝ) + 1) ^ 6))) :=
    (hS1.mul_of_nonneg hS1 (fun _ => by positivity) (fun _ => by positivity)).mul_left _
  refine hC_prod.of_nonneg_of_le (fun _ => norm_nonneg _) fun ⟨l, l'⟩ => ?_
  rw [Real.norm_eq_abs, abs_mul]
  have hhm : ∀ (idx : HeadIdx4 h) (i : Fin 4), ((idx.val i : ℝ) + 1) ≤ (h : ℝ) + 1 := fun idx i => by
    have hi : idx.val i ≤ h :=
      (Finset.single_le_sum (f := fun k => idx.val k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property)
    exact_mod_cast Nat.add_le_add_right hi 1
  have hbox : |∑ r ∈ box4 l, ∑ r' ∈ box4 l', (∏ i, chebToQHCoeff hl (l i) (r i)) *
        (∏ j, chebToQHCoeff hl (l' j) (r' j)) * ∏ k : Fin 6, sixVarContFactor hl hJ₀ τ b α r r' m n k| ≤
      M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6 *
        (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 6) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 6) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r ∈ box4 l, |∑ r' ∈ box4 l', _|
        ≤ ∑ r ∈ box4 l, ∑ r' ∈ box4 l', |(∏ i, chebToQHCoeff hl (l i) (r i)) *
            (∏ j, chebToQHCoeff hl (l' j) (r' j)) * ∏ k, sixVarContFactor hl hJ₀ τ b α r r' m n k| :=
          Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ box4 l, ∑ _r' ∈ box4 l',
            (M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6 *
              (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 5)) := by
          refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' => ?_
          have hrl : ∀ i : Fin 4, ((r i : ℝ) + 1) ≤ (l i : ℝ) + 1 := fun i => by
            exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr i))) 1
          have hr'l : ∀ j : Fin 4, ((r' j : ℝ) + 1) ≤ (l' j : ℝ) + 1 := fun j => by
            exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr' j))) 1
          rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod, Finset.abs_prod]
          have hc1 : (∏ i, |chebToQHCoeff hl (l i) (r i)|) ≤ 1 := Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (l i) (r i)
          have hc2 : (∏ j, |chebToQHCoeff hl (l' j) (r' j)|) ≤ 1 := Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => chebToQHCoeff_abs_le_one hl (l' j) (r' j)
          have hBq2 : 2 * (qHermiteConst lam) ^ 2 ≤ M_fac := by
            have : (qHermiteConst lam) ^ 2 ≤ (qHermiteConst lam) ^ 4 := pow_le_pow_right₀ hBq1 (by omega)
            dsimp only [M_fac]; linarith
          have hBq4 : 2 * (qHermiteConst lam) ^ 4 ≤ M_fac := by dsimp only [M_fac]; linarith
          have hs_le : ∀ (β : Fin J₀) (a1 b1 m1 : ℕ), ((a1 : ℝ) + 1) ≤ (b1 : ℝ) + 1 → ((m1 : ℝ) + 1) ≤ (h : ℝ) + 1 →
              |pmCellCoeff hl hJ₀ τ b β a1 m1| ≤ M_fac * ((b1 : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ := fun β a1 b1 m1 hab hm1 =>
            (pmCellCoeff_abs_le hl hJ₀ hτ hb β a1 m1).trans (by
              have h3 : ((a1 : ℝ) + 1) ^ 3 ≤ ((b1 : ℝ) + 1) ^ 5 :=
                (pow_le_pow_left₀ (by positivity) hab 3).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) b1]) (by omega))
              gcongr)
          have hp_le : ∀ (β : Fin J₀) (a1 a2 b1 b2 m1 n1 : ℕ),
              ((a1 : ℝ) + 1) ≤ (b1 : ℝ) + 1 → ((a2 : ℝ) + 1) ≤ (b2 : ℝ) + 1 →
              ((m1 : ℝ) + 1) ≤ (h : ℝ) + 1 → ((n1 : ℝ) + 1) ≤ (h : ℝ) + 1 →
              |∑ p ∈ Finset.range (a1 + a2 + 1), tripleQH hl a1 a2 p * pmPairKernel hl hJ₀ τ b β p m1 n1| ≤
                M_fac * ((b1 : ℝ) + 1) ^ 5 * ((b2 : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹ := by
            intro β a1 a2 b1 b2 m1 n1 ha1 ha2 hm1 hn1
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ p ∈ Finset.range (a1 + a2 + 1), |tripleQH hl a1 a2 p * pmPairKernel hl hJ₀ τ b β p m1 n1|
                ≤ ∑ _p ∈ Finset.range (a1 + a2 + 1),
                    ((2 * (qHermiteConst lam) ^ 4) * ((b1 : ℝ) + 1) ^ 4 * ((b2 : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹) := by
                  refine Finset.sum_le_sum fun p hp => ?_
                  have hpl : ((p : ℝ) + 1) ≤ ((b1 : ℝ) + 1) * ((b2 : ℝ) + 1) := by
                    have h1 : (p : ℝ) ≤ (a1 : ℝ) + (a2 : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
                    nlinarith [Nat.cast_nonneg (α := ℝ) a1, Nat.cast_nonneg (α := ℝ) a2]
                  rw [abs_mul]
                  have h1 := (tripleQH_abs_le hl a1 a2 p).trans (mul_le_mul_of_nonneg_left ha1 hBq.le)
                  have h2 := pmPairKernel_abs_le hl hJ₀ hτ hb β p m1 n1
                  calc |tripleQH hl a1 a2 p| * |pmPairKernel hl hJ₀ τ b β p m1 n1|
                      ≤ (qHermiteConst lam * ((b1 : ℝ) + 1)) *
                          (2 * (qHermiteConst lam) ^ 3 * (((b1 : ℝ) + 1) * ((b2 : ℝ) + 1)) ^ 3 * ((h : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 3 * (J₀ : ℝ)⁻¹) :=
                        mul_le_mul h1 (h2.trans (by gcongr)) (abs_nonneg _) (by positivity)
                    _ = _ := by
                        rw [mul_pow]; generalize ((b1 : ℝ) + 1) = B1; generalize ((b2 : ℝ) + 1) = B2; generalize ((h : ℝ) + 1) = H1; ring
              _ = ((a1 + a2 + 1 : ℕ) : ℝ) * ((2 * (qHermiteConst lam) ^ 4) * ((b1 : ℝ) + 1) ^ 4 * ((b2 : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹) := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              _ ≤ (((b1 : ℝ) + 1) * ((b2 : ℝ) + 1)) * (M_fac * ((b1 : ℝ) + 1) ^ 4 * ((b2 : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹) := by
                  have hcard : ((a1 + a2 + 1 : ℕ) : ℝ) ≤ ((b1 : ℝ) + 1) * ((b2 : ℝ) + 1) := by
                    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a1, Nat.cast_nonneg (α := ℝ) a2]
                  have hb34 : ((b2 : ℝ) + 1) ^ 3 ≤ ((b2 : ℝ) + 1) ^ 4 :=
                    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) b2]) (by omega)
                  exact mul_le_mul hcard (by gcongr) (by positivity) (by positivity)
              _ = _ := by
                  generalize ((b1 : ℝ) + 1) = B1; generalize ((b2 : ℝ) + 1) = B2; generalize ((h : ℝ) + 1) = H1; ring
          have h6 : (∏ k : Fin 6, |sixVarContFactor hl hJ₀ τ b α r r' m n k|) ≤
              M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6 *
                (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 5) := by
            rw [Fin.prod_univ_six, Fin.prod_univ_four, Fin.prod_univ_four]
            have h0 := hp_le (α 0) (r 0) (r' 0) (l 0) (l' 0) (m.val 0) (n.val 0) (hrl 0) (hr'l 0) (hhm m 0) (hhm n 0)
            have h1 := hs_le (α 1) (r 1) (l 1) (m.val 1) (hrl 1) (hhm m 1)
            have h2 := hs_le (α 2) (r 2) (l 2) (m.val 2) (hrl 2) (hhm m 2)
            have h3 := hp_le (α 3) (r 3) (r' 3) (l 3) (l' 3) (m.val 3) (n.val 3) (hrl 3) (hr'l 3) (hhm m 3) (hhm n 3)
            have h4 := hs_le (α 4) (r' 1) (l' 1) (n.val 1) (hr'l 1) (hhm n 1)
            have h5 := hs_le (α 5) (r' 2) (l' 2) (n.val 2) (hr'l 2) (hhm n 2)
            calc _ ≤ (M_fac * ((l 0 : ℝ) + 1) ^ 5 * ((l' 0 : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹) *
                    (M_fac * ((l 1 : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) *
                    (M_fac * ((l 2 : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) *
                    (M_fac * ((l 3 : ℝ) + 1) ^ 5 * ((l' 3 : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹) *
                    (M_fac * ((l' 1 : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) *
                    (M_fac * ((l' 2 : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) := by dsimp only [sixVarContFactor]; gcongr
              _ = _ := by
                  generalize ((h : ℝ) + 1) = H1
                  generalize ((l 0 : ℝ) + 1) = L0; generalize ((l 1 : ℝ) + 1) = L1
                  generalize ((l 2 : ℝ) + 1) = L2; generalize ((l 3 : ℝ) + 1) = L3
                  generalize ((l' 0 : ℝ) + 1) = R0; generalize ((l' 1 : ℝ) + 1) = R1
                  generalize ((l' 2 : ℝ) + 1) = R2; generalize ((l' 3 : ℝ) + 1) = R3; ring
          exact (mul_le_mul (mul_le_mul hc1 hc2 (by positivity) zero_le_one) h6 (by positivity) (by norm_num)).trans_eq (by rw [one_mul, one_mul])
      _ = ((box4 l).card : ℝ) * ((box4 l').card : ℝ) * (M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6 *
            (∏ i, ((l i : ℝ) + 1) ^ 5) * (∏ j, ((l' j : ℝ) + 1) ^ 5)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; generalize ((h : ℝ) + 1) = H1; ring
      _ = _ := by
          have hc4 : ∀ q : Fin 4 → ℕ, ((box4 q).card : ℝ) = ∏ i : Fin 4, ((q i : ℝ) + 1) := fun q => by
            dsimp only [box4]; rw [Fintype.card_piFinset]; push_cast; exact Finset.prod_congr rfl fun i _ => by simp
          rw [hc4 l, hc4 l']
          have hm : ∀ q : Fin 4 → ℕ, (∏ i : Fin 4, ((q i : ℝ) + 1)) * (∏ i : Fin 4, ((q i : ℝ) + 1) ^ 5) = ∏ i : Fin 4, ((q i : ℝ) + 1) ^ 6 := fun q => by
            rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by ring
          calc _ = M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6 *
                    ((∏ i, ((l i : ℝ) + 1)) * (∏ i, ((l i : ℝ) + 1) ^ 5)) *
                    ((∏ j, ((l' j : ℝ) + 1)) * (∏ j, ((l' j : ℝ) + 1) ^ 5)) := by
                  generalize ((h : ℝ) + 1) = H1; ring
            _ = _ := by rw [hm l, hm l']
  calc |cG4.coeff l * cG4.coeff l'| * _ ≤ (|cG4.coeff l| * |cG4.coeff l'|) *
        (M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6 * (∏ i, ((l i : ℝ) + 1) ^ 6) * (∏ j, ((l' j : ℝ) + 1) ^ 6)) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hbox (by positivity)
    _ = _ := by generalize ((h : ℝ) + 1) = H1; ring

private lemma mul4_le_mul4 {a1 a2 b1 b2 c1 c2 d1 d2 : ℝ}
    (ha : a1 ≤ a2) (ha0 : 0 ≤ a1) (hb : b1 ≤ b2) (hb0 : 0 ≤ b1)
    (hc : c1 ≤ c2) (hc0 : 0 ≤ c1) (hd : d1 ≤ d2) (hd0 : 0 ≤ d1) :
    a1 * b1 * c1 * d1 ≤ a2 * b2 * c2 * d2 :=
  mul_le_mul (mul_le_mul (mul_le_mul ha hb hb0 (ha0.trans ha)) hc hc0 (mul_nonneg (ha0.trans ha) (hb0.trans hb)))
    hd hd0 (mul_nonneg (mul_nonneg (ha0.trans ha) (hb0.trans hb)) (hc0.trans hc))

private lemma rk1_ht_bound {a b c d e f g h1 h2 i1 i2 j1 j2 k1 k2 : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hh : h1 ≤ h2) (hh0 : 0 ≤ h1) (hi : i1 ≤ i2) (hi0 : 0 ≤ i1)
    (hj : j1 ≤ j2) (hj0 : 0 ≤ j1) (hk : k1 ≤ e * k2) (hk0 : 0 ≤ k1) (heq : f * g = j1) :
    (a * c * h1 * f * k1) * (b * d * i1 * g) ≤ (e * (a * b)) * c * d * h2 * i2 * j2 * k2 := by
  have h1 : (a * c * h1 * f * k1) * (b * d * i1 * g) = (a * b * c * d) * (h1 * i1 * (f * g) * k1) := by ring
  have h2 : (e * (a * b)) * c * d * h2 * i2 * j2 * k2 = (a * b * c * d) * (h2 * i2 * j2 * (e * k2)) := by ring
  rw [h1, h2, heq]
  exact mul_le_mul_of_nonneg_left (mul4_le_mul4 hh hh0 hi hi0 hj hj0 hk hk0)
    (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) hd)

private lemma rk1_ht_bound2 {a b c d e f g h1 h2 i1 i2 j1 j2 k1 k2 : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hh : h1 ≤ h2) (hh0 : 0 ≤ h1) (hi : i1 ≤ i2) (hi0 : 0 ≤ i1)
    (hj : j1 ≤ j2) (hj0 : 0 ≤ j1) (hk : k1 ≤ e * k2) (hk0 : 0 ≤ k1) (heq : f * g = j1) :
    (a * c * h1 * f) * (b * d * i1 * g * k1) ≤ (e * (a * b)) * c * d * h2 * i2 * j2 * k2 := by
  have h1 : (a * c * h1 * f) * (b * d * i1 * g * k1) = (a * b * c * d) * (h1 * i1 * (f * g) * k1) := by ring
  have h2 : (e * (a * b)) * c * d * h2 * i2 * j2 * k2 = (a * b * c * d) * (h2 * i2 * j2 * (e * k2)) := by ring
  rw [h1, h2, heq]
  exact mul_le_mul_of_nonneg_left (mul4_le_mul4 hh hh0 hi hi0 hj hj0 hk hk0)
    (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) hd)

private lemma b44_shared_slot_schur {lam : ℝ} (hl : 0 < lam) (s : ℕ)
    {Cd2 Cp3 : ℝ} (hCd2_pos : 0 < Cd2) (hCp3_pos : 0 < Cp3)
    {J₀ : ℕ} (hJ₀ : 0 < J₀) {τ b : ℝ} (hτ : 1 ≤ τ) (hb : 0 < b) (hθ1 : τ * b ≤ 1)
    (h : ℕ) (r r' l l' qs₁ qs₂ p₁ p₂ : ℕ)
    (hrl : ((r : ℝ) + 1) ≤ (l : ℝ) + 1) (hr'l : ((r' : ℝ) + 1) ≤ (l' : ℝ) + 1)
    (hq1 : ((qs₁ : ℝ) + 1) ≤ (p₁ : ℝ) + 1) (hq2 : ((qs₂ : ℝ) + 1) ≤ (p₂ : ℝ) + 1)
    (hpmPair2 : ∀ p,
      (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
        ‖((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j.val q.val *
          cellProbAvg hl hJ₀ α (orthoQHermite lam qs₁) * cellProbAvg hl hJ₀ α (orthoQHermite lam qs₂) : ℝ) : ℂ)‖ ≤
        Cd2 * ((p : ℝ) + 1) ^ (s + 4) * ((qs₁ : ℝ) + 1) * ((qs₂ : ℝ) + 1) * (τ * b) ^ (-(s + 4 : ℤ))) ∧
      (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
        ‖((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j.val q.val *
          cellProbAvg hl hJ₀ α (orthoQHermite lam qs₁) * cellProbAvg hl hJ₀ α (orthoQHermite lam qs₂) : ℝ) : ℂ)‖ ≤
        Cd2 * ((p : ℝ) + 1) ^ (s + 4) * ((qs₁ : ℝ) + 1) * ((qs₂ : ℝ) + 1) * (τ * b) ^ (-(s + 4 : ℤ))))
    (hpmPair2Sub : ∀ p,
      (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
        ‖(((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j.val q.val *
          cellProbAvg hl hJ₀ α (orthoQHermite lam qs₁) * cellProbAvg hl hJ₀ α (orthoQHermite lam qs₂)) -
          nativeSharedPairKernel hl (τ * b) p qs₁ qs₂ j.val q.val : ℝ) : ℂ)‖ ≤
        Cp3 * ((p : ℝ) + 1) ^ (s + 4) * ((qs₁ : ℝ) + 1) ^ 4 * ((qs₂ : ℝ) + 1) ^ 4 *
          (τ * b) ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹)) ∧
      (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
        ‖(((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j.val q.val *
          cellProbAvg hl hJ₀ α (orthoQHermite lam qs₁) * cellProbAvg hl hJ₀ α (orthoQHermite lam qs₂)) -
          nativeSharedPairKernel hl (τ * b) p qs₁ qs₂ j.val q.val : ℝ) : ℂ)‖ ≤
        Cp3 * ((p : ℝ) + 1) ^ (s + 4) * ((qs₁ : ℝ) + 1) ^ 4 * ((qs₂ : ℝ) + 1) ^ 4 *
          (τ * b) ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹))) :
    let M_pair : ℝ := max (Cd2 * qHermiteConst lam) (4 * (qHermiteConst lam) ^ 4)
    let D_pair : ℝ := Cp3 * qHermiteConst lam
    let A (j q : ℕ) : ℂ := ((∑ p ∈ Finset.range (r + r' + 1), tripleQH hl r r' p *
      ∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j q * cellProbAvg hl hJ₀ α (orthoQHermite lam qs₁) *
        cellProbAvg hl hJ₀ α (orthoQHermite lam qs₂) : ℝ) : ℂ)
    let B (j q : ℕ) : ℂ := ((∑ p ∈ Finset.range (r + r' + 1), tripleQH hl r r' p *
      nativeSharedPairKernel hl (τ * b) p qs₁ qs₂ j q : ℝ) : ℂ)
    let M : ℝ := M_pair * ((l : ℝ) + 1) ^ (s + 6) * ((l' : ℝ) + 1) ^ (s + 5) * ((p₁ : ℝ) + 1) ^ (s + 4) * ((p₂ : ℝ) + 1) ^ (s + 4) * (τ * b) ^ (-(s + 4 : ℤ))
    let D : ℝ := D_pair * ((l : ℝ) + 1) ^ (s + 6) * ((l' : ℝ) + 1) ^ (s + 5) * ((p₁ : ℝ) + 1) ^ 4 * ((p₂ : ℝ) + 1) ^ 4 * (τ * b) ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹)
    ((∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖A j.val q.val‖ ≤ M) ∧
     (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖A j.val q.val‖ ≤ M)) ∧
    ((∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖B j.val q.val‖ ≤ M) ∧
     (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖B j.val q.val‖ ≤ M)) ∧
    ((∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖A j.val q.val - B j.val q.val‖ ≤ D) ∧
     (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖A j.val q.val - B j.val q.val‖ ≤ D)) := by
  intro M_pair D_pair A B M D
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let θ : ℝ := τ * b
  have hθpos : 0 < θ := mul_pos (zero_lt_one.trans_le hτ) hb
  have hθ1_s4 : (1 : ℝ) ≤ θ ^ (-(s + 4 : ℤ)) := by
    rw [_root_.zpow_neg]; exact (one_le_inv₀ (zpow_pos hθpos _)).mpr (by exact_mod_cast pow_le_one₀ hθpos.le hθ1)
  have hA_k := pairSum_1d_weighted_schur hl s h r r' l l'
    (fun p j q => ((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j q *
      cellProbAvg hl hJ₀ α (orthoQHermite lam qs₁) * cellProbAvg hl hJ₀ α (orthoQHermite lam qs₂) : ℝ) : ℂ))
    (by have := zpow_nonneg hθpos.le (-(s + 4 : ℤ)); positivity : 0 ≤ Cd2 * ((p₁ : ℝ) + 1) ^ (s + 4) * ((p₂ : ℝ) + 1) ^ (s + 4) * θ ^ (-(s + 4 : ℤ)))
    hrl hr'l (fun p => by
      have h1 := hpmPair2 p
      have hq1' : ((qs₁ : ℝ) + 1) ≤ ((p₁ : ℝ) + 1) ^ (s + 4) := hq1.trans (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) p₁]) (by omega))
      have hq2' : ((qs₂ : ℝ) + 1) ≤ ((p₂ : ℝ) + 1) ^ (s + 4) := hq2.trans (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) p₂]) (by omega))
      have hC : Cd2 * ((p : ℝ) + 1) ^ (s + 4) * ((qs₁ : ℝ) + 1) * ((qs₂ : ℝ) + 1) * θ ^ (-(s + 4 : ℤ)) ≤
          Cd2 * ((p₁ : ℝ) + 1) ^ (s + 4) * ((p₂ : ℝ) + 1) ^ (s + 4) * θ ^ (-(s + 4 : ℤ)) * ((p : ℝ) + 1) ^ (s + 4) := by
        have := zpow_nonneg hθpos.le (-(s + 4 : ℤ))
        calc _ = Cd2 * ((qs₁ : ℝ) + 1) * ((qs₂ : ℝ) + 1) * θ ^ (-(s + 4 : ℤ)) * ((p : ℝ) + 1) ^ (s + 4) := by ring
          _ ≤ _ := by gcongr
      exact ⟨fun j => (h1.1 j).trans hC, fun q => (h1.2 q).trans hC⟩)
  have hB_k := pairSum_1d_weighted_schur hl s h r r' l l'
    (fun p j q => ((nativeSharedPairKernel hl θ p qs₁ qs₂ j q : ℝ) : ℂ))
    (by have := zpow_nonneg hθpos.le (-(s + 4 : ℤ)); positivity : 0 ≤ 4 * (qHermiteConst lam) ^ 3 * ((p₁ : ℝ) + 1) ^ (s + 4) * ((p₂ : ℝ) + 1) ^ (s + 4) * θ ^ (-(s + 4 : ℤ)))
    hrl hr'l (fun p => by
      have h1 := nativeSharedPairKernel_weighted_schur hl s h p qs₁ qs₂ hθpos.le
      have hq1' := pow_le_pow_left₀ (by positivity) hq1 (s + 4)
      have hq2' := (pow_le_pow_left₀ (by positivity) hq2 (s + 3)).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) p₂]) (by omega : s + 3 ≤ s + 4))
      have hC : 4 * (qHermiteConst lam) ^ 3 * ((p : ℝ) + 1) ^ (s + 4) * ((qs₁ : ℝ) + 1) ^ (s + 4) * ((qs₂ : ℝ) + 1) ^ (s + 3) ≤
          4 * (qHermiteConst lam) ^ 3 * ((p₁ : ℝ) + 1) ^ (s + 4) * ((p₂ : ℝ) + 1) ^ (s + 4) * θ ^ (-(s + 4 : ℤ)) * ((p : ℝ) + 1) ^ (s + 4) := by
        calc _ = 4 * (qHermiteConst lam) ^ 3 * ((qs₁ : ℝ) + 1) ^ (s + 4) * ((qs₂ : ℝ) + 1) ^ (s + 3) * 1 * ((p : ℝ) + 1) ^ (s + 4) := by ring
          _ ≤ _ := by gcongr
      exact ⟨fun j => (h1.1 j).trans hC, fun q => (h1.2 q).trans hC⟩)
  have hD_k := pairSum_1d_weighted_schur hl s h r r' l l'
    (fun p j q => (((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j q *
      cellProbAvg hl hJ₀ α (orthoQHermite lam qs₁) * cellProbAvg hl hJ₀ α (orthoQHermite lam qs₂)) -
      nativeSharedPairKernel hl θ p qs₁ qs₂ j q : ℝ) : ℂ))
    (by have := zpow_nonneg hθpos.le (-(s + 7 : ℤ)); have := coarseMeshDiam_nonneg hl hJ₀; positivity :
      0 ≤ Cp3 * ((p₁ : ℝ) + 1) ^ 4 * ((p₂ : ℝ) + 1) ^ 4 * θ ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹))
    hrl hr'l (fun p => by
      have h1 := hpmPair2Sub p
      have hq1' := pow_le_pow_left₀ (by positivity) hq1 4
      have hq2' := pow_le_pow_left₀ (by positivity) hq2 4
      have hC : Cp3 * ((p : ℝ) + 1) ^ (s + 4) * ((qs₁ : ℝ) + 1) ^ 4 * ((qs₂ : ℝ) + 1) ^ 4 * θ ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) ≤
          Cp3 * ((p₁ : ℝ) + 1) ^ 4 * ((p₂ : ℝ) + 1) ^ 4 * θ ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) * ((p : ℝ) + 1) ^ (s + 4) := by
        have := zpow_nonneg hθpos.le (-(s + 7 : ℤ)); have := coarseMeshDiam_nonneg hl hJ₀
        calc _ = Cp3 * ((qs₁ : ℝ) + 1) ^ 4 * ((qs₂ : ℝ) + 1) ^ 4 * θ ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) * ((p : ℝ) + 1) ^ (s + 4) := by ring
          _ ≤ _ := by gcongr
      exact ⟨fun j => (h1.1 j).trans hC, fun q => (h1.2 q).trans hC⟩)
  have hMA : Cd2 * ((p₁ : ℝ) + 1) ^ (s + 4) * ((p₂ : ℝ) + 1) ^ (s + 4) * θ ^ (-(s + 4 : ℤ)) *
        qHermiteConst lam * ((l : ℝ) + 1) ^ (s + 6) * ((l' : ℝ) + 1) ^ (s + 5) ≤ M := by
    dsimp only [M]; have hle : Cd2 * qHermiteConst lam ≤ M_pair := le_max_left _ _
    have hrest_nn : 0 ≤ ((l : ℝ) + 1) ^ (s + 6) * ((l' : ℝ) + 1) ^ (s + 5) *
        ((p₁ : ℝ) + 1) ^ (s + 4) * ((p₂ : ℝ) + 1) ^ (s + 4) * θ ^ (-(s + 4 : ℤ)) :=
      mul_nonneg (by positivity) (zpow_nonneg hθpos.le _)
    have h1 := mul_le_mul_of_nonneg_right hle hrest_nn
    generalize ((l : ℝ) + 1) ^ (s + 6) = xl at h1 ⊢; generalize ((l' : ℝ) + 1) ^ (s + 5) = xl' at h1 ⊢
    generalize ((p₁ : ℝ) + 1) ^ (s + 4) = xp1 at h1 ⊢; generalize ((p₂ : ℝ) + 1) ^ (s + 4) = xp2 at h1 ⊢
    generalize θ ^ (-(s + 4 : ℤ)) = t4 at h1 ⊢; generalize qHermiteConst lam = Bq at h1 ⊢
    calc Cd2 * xp1 * xp2 * t4 * Bq * xl * xl' = (Cd2 * Bq) * (xl * xl' * xp1 * xp2 * t4) := by ring
      _ ≤ M_pair * (xl * xl' * xp1 * xp2 * t4) := h1
      _ = M_pair * xl * xl' * xp1 * xp2 * t4 := by ring
  have hMB : 4 * (qHermiteConst lam) ^ 3 * ((p₁ : ℝ) + 1) ^ (s + 4) * ((p₂ : ℝ) + 1) ^ (s + 4) * θ ^ (-(s + 4 : ℤ)) *
        qHermiteConst lam * ((l : ℝ) + 1) ^ (s + 6) * ((l' : ℝ) + 1) ^ (s + 5) ≤ M := by
    dsimp only [M]; have hle : 4 * (qHermiteConst lam) ^ 4 ≤ M_pair := le_max_right _ _
    have hrest_nn : 0 ≤ ((l : ℝ) + 1) ^ (s + 6) * ((l' : ℝ) + 1) ^ (s + 5) *
        ((p₁ : ℝ) + 1) ^ (s + 4) * ((p₂ : ℝ) + 1) ^ (s + 4) * θ ^ (-(s + 4 : ℤ)) :=
      mul_nonneg (by positivity) (zpow_nonneg hθpos.le _)
    have h1 := mul_le_mul_of_nonneg_right hle hrest_nn
    generalize ((l : ℝ) + 1) ^ (s + 6) = xl at h1 ⊢; generalize ((l' : ℝ) + 1) ^ (s + 5) = xl' at h1 ⊢
    generalize ((p₁ : ℝ) + 1) ^ (s + 4) = xp1 at h1 ⊢; generalize ((p₂ : ℝ) + 1) ^ (s + 4) = xp2 at h1 ⊢
    generalize θ ^ (-(s + 4 : ℤ)) = t4 at h1 ⊢; generalize qHermiteConst lam = Bq at h1 ⊢
    calc 4 * Bq ^ 3 * xp1 * xp2 * t4 * Bq * xl * xl' = (4 * Bq ^ 4) * (xl * xl' * xp1 * xp2 * t4) := by ring
      _ ≤ M_pair * (xl * xl' * xp1 * xp2 * t4) := h1
      _ = M_pair * xl * xl' * xp1 * xp2 * t4 := by ring
  have hDE : Cp3 * ((p₁ : ℝ) + 1) ^ 4 * ((p₂ : ℝ) + 1) ^ 4 * θ ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) *
        qHermiteConst lam * ((l : ℝ) + 1) ^ (s + 6) * ((l' : ℝ) + 1) ^ (s + 5) = D := by
    dsimp only [D, D_pair]
    generalize ((l : ℝ) + 1) ^ (s + 6) = xl; generalize ((l' : ℝ) + 1) ^ (s + 5) = xl'
    generalize ((p₁ : ℝ) + 1) ^ 4 = xp1; generalize ((p₂ : ℝ) + 1) ^ 4 = xp2
    generalize θ ^ (-(s + 7 : ℤ)) = t7; generalize (coarseMeshDiam hl hJ₀ + τ⁻¹) = dt; ring
  have hA_eq : ∀ j q, A j q = ∑ p ∈ Finset.range (r + r' + 1), (tripleQH hl r r' p : ℂ) *
      ((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j q * cellProbAvg hl hJ₀ α (orthoQHermite lam qs₁) *
        cellProbAvg hl hJ₀ α (orthoQHermite lam qs₂) : ℝ) : ℂ) := fun j q => by
    dsimp only [A]; simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  have hB_eq : ∀ j q, B j q = ∑ p ∈ Finset.range (r + r' + 1), (tripleQH hl r r' p : ℂ) *
      ((nativeSharedPairKernel hl θ p qs₁ qs₂ j q : ℝ) : ℂ) := fun j q => by
    dsimp only [B, θ]; simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  have hsub : ∀ j q, A j q - B j q = ∑ p ∈ Finset.range (r + r' + 1), (tripleQH hl r r' p : ℂ) *
      (((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j q * cellProbAvg hl hJ₀ α (orthoQHermite lam qs₁) *
        cellProbAvg hl hJ₀ α (orthoQHermite lam qs₂)) - nativeSharedPairKernel hl θ p qs₁ qs₂ j q : ℝ) : ℂ) := fun j q => by
    rw [hA_eq, hB_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [Complex.ofReal_sub, mul_sub]
  exact ⟨⟨fun j => by simp_rw [hA_eq]; exact (hA_k.1 j).trans hMA,
          fun q => by simp_rw [hA_eq]; exact (hA_k.2 q).trans hMA⟩,
         ⟨fun j => by simp_rw [hB_eq]; exact (hB_k.1 j).trans hMB,
          fun q => by simp_rw [hB_eq]; exact (hB_k.2 q).trans hMB⟩,
         ⟨fun j => by simp_rw [hsub]; exact (hD_k.1 j).trans_eq hDE,
          fun q => by simp_rw [hsub]; exact (hD_k.2 q).trans_eq hDE⟩⟩

set_option maxHeartbeats 800000 in
private lemma b44_rk1_slot_schur {lam : ℝ} (hl : 0 < lam) (s : ℕ)
    {Cc1s Cc10 C2s C20 : ℝ} (hCc1s_pos : 0 < Cc1s) (hCc10_pos : 0 < Cc10) (hC2s_pos : 0 < C2s) (hC20_pos : 0 < C20)
    {J₀ : ℕ} (hJ₀ : 0 < J₀) {τ b : ℝ} (hτ : 1 ≤ τ) (hb : 0 < b) (hθ1 : τ * b ≤ 1)
    (h : ℕ) (r r' l l' qs₁ qs₂ p₁ p₂ : ℕ)
    (hrl : ((r : ℝ) + 1) ≤ (l : ℝ) + 1) (hr'l : ((r' : ℝ) + 1) ≤ (l' : ℝ) + 1)
    (hq1 : ((qs₁ : ℝ) + 1) ≤ (p₁ : ℝ) + 1) (hq2 : ((qs₂ : ℝ) + 1) ≤ (p₂ : ℝ) + 1)
    (hpmCell_s : (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ s *
        |∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r j * cellProbAvg hl hJ₀ α (orthoQHermite lam qs₁)|) ≤
      Cc1s * ((r : ℝ) + 1) ^ (s + 2) * ((qs₁ : ℝ) + 1) * (τ * b) ^ (-(s + 2 : ℤ)))
    (hpmCell_0 : (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ 0 *
        |∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r' j * cellProbAvg hl hJ₀ α (orthoQHermite lam qs₂)|) ≤
      Cc10 * ((r' : ℝ) + 1) ^ (0 + 2) * ((qs₂ : ℝ) + 1) * (τ * b) ^ (-(0 + 2 : ℤ)))
    (hpmCellSub_s : (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ s *
        |(∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r j * cellProbAvg hl hJ₀ α (orthoQHermite lam qs₁)) -
          native1DCoeff hl (τ * b) r j qs₁|) ≤
      C2s * ((r : ℝ) + 1) ^ (s + 2) * ((qs₁ : ℝ) + 1) ^ 3 * (τ * b) ^ (-(s + 4 : ℤ)) *
        (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹))
    (hpmCellSub_0 : (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ 0 *
        |(∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r' j * cellProbAvg hl hJ₀ α (orthoQHermite lam qs₂)) -
          native1DCoeff hl (τ * b) r' j qs₂|) ≤
      C20 * ((r' : ℝ) + 1) ^ (0 + 2) * ((qs₂ : ℝ) + 1) ^ 3 * (τ * b) ^ (-(0 + 4 : ℤ)) *
        (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) :
    let C_w1 : ℝ := max (quantileWidthConst hl) 1 + 1
    let M_rk1 : ℝ := (Cc1s + 2 * qHermiteConst lam) * (Cc10 + 2 * qHermiteConst lam)
    let D_rk1 : ℝ := C_w1 * (C2s * (Cc10 + 2 * qHermiteConst lam) + (Cc1s + 2 * qHermiteConst lam) * C20)
    let A (j q : ℕ) : ℂ := (((∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r j * cellProbAvg hl hJ₀ α (orthoQHermite lam qs₁)) *
      (∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r' q * cellProbAvg hl hJ₀ α (orthoQHermite lam qs₂)) : ℝ) : ℂ)
    let B (j q : ℕ) : ℂ := ((native1DCoeff hl (τ * b) r j qs₁ * native1DCoeff hl (τ * b) r' q qs₂ : ℝ) : ℂ)
    let M : ℝ := M_rk1 * ((l : ℝ) + 1) ^ (s + 2) * ((l' : ℝ) + 1) ^ 2 * ((p₁ : ℝ) + 1) ^ (s + 1) * ((p₂ : ℝ) + 1) * (τ * b) ^ (-(s + 4 : ℤ))
    let D : ℝ := D_rk1 * ((l : ℝ) + 1) ^ (s + 2) * ((l' : ℝ) + 1) ^ 2 * ((p₁ : ℝ) + 1) ^ (s + 3) * ((p₂ : ℝ) + 1) ^ 3 * (τ * b) ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹)
    ((∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖A j.val q.val‖ ≤ M) ∧
     (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖A j.val q.val‖ ≤ M)) ∧
    ((∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖B j.val q.val‖ ≤ M) ∧
     (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖B j.val q.val‖ ≤ M)) ∧
    ((∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖A j.val q.val - B j.val q.val‖ ≤ D) ∧
     (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖A j.val q.val - B j.val q.val‖ ≤ D)) := by
  intro C_w1 M_rk1 D_rk1 A B M D
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let θ : ℝ := τ * b
  have hθpos : 0 < θ := mul_pos (zero_lt_one.trans_le hτ) hb
  have hθ1_s2 : (1 : ℝ) ≤ θ ^ (-(s + 2 : ℤ)) := by
    rw [_root_.zpow_neg]; exact (one_le_inv₀ (zpow_pos hθpos _)).mpr (by exact_mod_cast pow_le_one₀ hθpos.le hθ1)
  have hθ1_2 : (1 : ℝ) ≤ θ ^ (-(2 : ℤ)) := by
    rw [_root_.zpow_neg]; exact (one_le_inv₀ (zpow_pos hθpos _)).mpr (by exact_mod_cast pow_le_one₀ hθpos.le hθ1)
  have hθ67 : θ ^ (-(s + 6 : ℤ)) ≤ θ ^ (-(s + 7 : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg]; exact inv_anti₀ (zpow_pos hθpos _) (by exact_mod_cast pow_le_pow_of_le_one hθpos.le hθ1 (by omega : s + 6 ≤ s + 7))
  have hd0_sq_le : coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹ ≤ C_w1 * (coarseMeshDiam hl hJ₀ + τ⁻¹) := by
    have hd0_le := coarseMeshDiam_le_widthConst hl hJ₀
    have hd0_nn := coarseMeshDiam_nonneg hl hJ₀
    have h1 : coarseMeshDiam hl hJ₀ ^ 2 ≤ C_w1 * coarseMeshDiam hl hJ₀ := by
      have : coarseMeshDiam hl hJ₀ ≤ C_w1 := hd0_le.trans (by dsimp only [C_w1]; linarith [le_max_left (quantileWidthConst hl) 1])
      nlinarith
    have h2 : (1 : ℝ) ≤ C_w1 := by dsimp only [C_w1]; linarith [le_max_right (quantileWidthConst hl) 1]
    have hτinv : 0 ≤ τ⁻¹ := by positivity
    nlinarith
  let uA (j : ℕ) : ℝ := ∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r j * cellProbAvg hl hJ₀ α (orthoQHermite lam qs₁)
  let vA (q : ℕ) : ℝ := ∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r' q * cellProbAvg hl hJ₀ α (orthoQHermite lam qs₂)
  let uB (j : ℕ) : ℝ := native1DCoeff hl θ r j qs₁
  let vB (q : ℕ) : ℝ := native1DCoeff hl θ r' q qs₂
  have hp1_le : ((p₁ : ℝ) + 1) ≤ ((p₁ : ℝ) + 1) ^ (s + 1) := le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) p₁]) (by omega)
  have hp1_s : ((p₁ : ℝ) + 1) ^ s ≤ ((p₁ : ℝ) + 1) ^ (s + 1) := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) p₁]) (by omega)
  have huA : (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ s * |uA j|) ≤
      (Cc1s + 2 * qHermiteConst lam) * ((l : ℝ) + 1) ^ (s + 2) * ((p₁ : ℝ) + 1) ^ (s + 1) * θ ^ (-(s + 2 : ℤ)) :=
    hpmCell_s.trans (by
      have h1 : Cc1s ≤ Cc1s + 2 * qHermiteConst lam := by linarith
      have h2 := hq1.trans hp1_le; have := zpow_nonneg hθpos.le (-(s + 2 : ℤ)); gcongr)
  have hvA : (∑ q ∈ Finset.range (h + 1), |vA q|) ≤
      (Cc10 + 2 * qHermiteConst lam) * ((l' : ℝ) + 1) ^ 2 * ((p₂ : ℝ) + 1) * θ ^ (-(2 : ℤ)) := by
    have h1 := hpmCell_0; simp only [pow_zero, one_mul, zero_add] at h1
    exact h1.trans (by
      have h2 : Cc10 ≤ Cc10 + 2 * qHermiteConst lam := by linarith
      have := zpow_nonneg hθpos.le (-(2 : ℤ)); gcongr)
  have huB : (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ s * |uB j|) ≤
      (Cc1s + 2 * qHermiteConst lam) * ((l : ℝ) + 1) ^ (s + 2) * ((p₁ : ℝ) + 1) ^ (s + 1) * θ ^ (-(s + 2 : ℤ)) :=
    (native1DCoeff_weighted_l1_le hl s h r qs₁ hθpos.le).trans (by
      have h1 : 2 * qHermiteConst lam ≤ Cc1s + 2 * qHermiteConst lam := by linarith
      have h2 := (pow_le_pow_left₀ (by positivity) hq1 s).trans hp1_s
      calc _ ≤ (Cc1s + 2 * qHermiteConst lam) * ((l : ℝ) + 1) ^ (s + 2) * ((p₁ : ℝ) + 1) ^ (s + 1) * 1 := by rw [mul_one]; gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left hθ1_s2 (by positivity))
  have hvB : (∑ q ∈ Finset.range (h + 1), |vB q|) ≤
      (Cc10 + 2 * qHermiteConst lam) * ((l' : ℝ) + 1) ^ 2 * ((p₂ : ℝ) + 1) * θ ^ (-(2 : ℤ)) := by
    have h1 := native1DCoeff_weighted_l1_le hl 0 h r' qs₂ hθpos.le; simp only [pow_zero, one_mul, mul_one, zero_add] at h1
    exact h1.trans (by
      have h2 : 2 * qHermiteConst lam ≤ Cc10 + 2 * qHermiteConst lam := by linarith
      have hp2 : (1 : ℝ) ≤ (p₂ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p₂]
      calc _ ≤ (Cc10 + 2 * qHermiteConst lam) * ((l' : ℝ) + 1) ^ 2 * 1 * 1 := by rw [mul_one, mul_one]; gcongr
        _ ≤ _ := by gcongr)
  have hDu : (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ s * |uA j - uB j|) ≤
      C2s * ((l : ℝ) + 1) ^ (s + 2) * ((p₁ : ℝ) + 1) ^ 3 * θ ^ (-(s + 4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) :=
    hpmCellSub_s.trans (by have := zpow_nonneg hθpos.le (-(s + 4 : ℤ)); gcongr)
  have hDv : (∑ q ∈ Finset.range (h + 1), |vA q - vB q|) ≤
      C20 * ((l' : ℝ) + 1) ^ 2 * ((p₂ : ℝ) + 1) ^ 3 * θ ^ (-(4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) := by
    have h1 := hpmCellSub_0; simp only [pow_zero, one_mul, zero_add] at h1
    exact h1.trans (by have := zpow_nonneg hθpos.le (-(4 : ℤ)); gcongr)
  have hz1 : θ ^ (-(s + 2 : ℤ)) * θ ^ (-(2 : ℤ)) = θ ^ (-(s + 4 : ℤ)) := by
    rw [← zpow_add₀ hθpos.ne']; congr 1
  have hz2 : θ ^ (-(s + 4 : ℤ)) * θ ^ (-(2 : ℤ)) = θ ^ (-(s + 6 : ℤ)) := by
    rw [← zpow_add₀ hθpos.ne']; congr 1
  have hz3 : θ ^ (-(s + 2 : ℤ)) * θ ^ (-(4 : ℤ)) = θ ^ (-(s + 6 : ℤ)) := by
    rw [← zpow_add₀ hθpos.ne']; congr 1
  have hA := rank1_fin_weighted_schur s h uA vA huA hvA
  have hB := rank1_fin_weighted_schur s h uB vB huB hvB
  have hD := rank1_sub_fin_weighted_schur s h uA vA uB vB hDu hDv huB hvA
  have hM_eq : ((Cc1s + 2 * qHermiteConst lam) * ((l : ℝ) + 1) ^ (s + 2) * ((p₁ : ℝ) + 1) ^ (s + 1) * θ ^ (-(s + 2 : ℤ))) *
        ((Cc10 + 2 * qHermiteConst lam) * ((l' : ℝ) + 1) ^ 2 * ((p₂ : ℝ) + 1) * θ ^ (-(2 : ℤ))) = M := by
    dsimp only [M, M_rk1]; rw [← hz1]
    generalize ((l : ℝ) + 1) ^ (s + 2) = xl; generalize ((l' : ℝ) + 1) ^ 2 = xl'
    generalize ((p₁ : ℝ) + 1) ^ (s + 1) = xp1; generalize ((p₂ : ℝ) + 1) = xp2
    generalize θ ^ (-(s + 2 : ℤ)) = t2; generalize θ ^ (-(2 : ℤ)) = t0; ring
  have hD_le : (C2s * ((l : ℝ) + 1) ^ (s + 2) * ((p₁ : ℝ) + 1) ^ 3 * θ ^ (-(s + 4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) *
        ((Cc10 + 2 * qHermiteConst lam) * ((l' : ℝ) + 1) ^ 2 * ((p₂ : ℝ) + 1) * θ ^ (-(2 : ℤ))) +
      ((Cc1s + 2 * qHermiteConst lam) * ((l : ℝ) + 1) ^ (s + 2) * ((p₁ : ℝ) + 1) ^ (s + 1) * θ ^ (-(s + 2 : ℤ))) *
        (C20 * ((l' : ℝ) + 1) ^ 2 * ((p₂ : ℝ) + 1) ^ 3 * θ ^ (-(4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) ≤ D := by
    have hp1_3 : ((p₁ : ℝ) + 1) ^ 3 ≤ ((p₁ : ℝ) + 1) ^ (s + 3) := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) p₁]) (by omega)
    have hp1_s1 : ((p₁ : ℝ) + 1) ^ (s + 1) ≤ ((p₁ : ℝ) + 1) ^ (s + 3) := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) p₁]) (by omega)
    have hp2_1 : ((p₂ : ℝ) + 1) ≤ ((p₂ : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) p₂]) (by omega)
    have hd2_nn : 0 ≤ coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹ := add_nonneg (sq_nonneg _) (inv_nonneg.mpr (zero_le_one.trans hτ))
    have ht1 : (C2s * ((l : ℝ) + 1) ^ (s + 2) * ((p₁ : ℝ) + 1) ^ 3 * θ ^ (-(s + 4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) *
          ((Cc10 + 2 * qHermiteConst lam) * ((l' : ℝ) + 1) ^ 2 * ((p₂ : ℝ) + 1) * θ ^ (-(2 : ℤ))) ≤
        (C_w1 * (C2s * (Cc10 + 2 * qHermiteConst lam))) * ((l : ℝ) + 1) ^ (s + 2) * ((l' : ℝ) + 1) ^ 2 *
          ((p₁ : ℝ) + 1) ^ (s + 3) * ((p₂ : ℝ) + 1) ^ 3 * θ ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) :=
      rk1_ht_bound hC2s_pos.le (by positivity) (by positivity) (by positivity)
        hp1_3 (by positivity) hp2_1 (by positivity) hθ67 (zpow_nonneg hθpos.le _) hd0_sq_le hd2_nn hz2
    have ht2 : ((Cc1s + 2 * qHermiteConst lam) * ((l : ℝ) + 1) ^ (s + 2) * ((p₁ : ℝ) + 1) ^ (s + 1) * θ ^ (-(s + 2 : ℤ))) *
          (C20 * ((l' : ℝ) + 1) ^ 2 * ((p₂ : ℝ) + 1) ^ 3 * θ ^ (-(4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) ≤
        (C_w1 * ((Cc1s + 2 * qHermiteConst lam) * C20)) * ((l : ℝ) + 1) ^ (s + 2) * ((l' : ℝ) + 1) ^ 2 *
          ((p₁ : ℝ) + 1) ^ (s + 3) * ((p₂ : ℝ) + 1) ^ 3 * θ ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) :=
      rk1_ht_bound2 (by positivity) hC20_pos.le (by positivity) (by positivity)
        hp1_s1 (by positivity) le_rfl (by positivity) hθ67 (zpow_nonneg hθpos.le _) hd0_sq_le hd2_nn hz3
    refine (add_le_add ht1 ht2).trans_eq ?_
    dsimp only [D, D_rk1]
    generalize ((l : ℝ) + 1) ^ (s + 2) = xl; generalize ((l' : ℝ) + 1) ^ 2 = xl'
    generalize ((p₁ : ℝ) + 1) ^ (s + 3) = xp1; generalize ((p₂ : ℝ) + 1) ^ 3 = xp2
    generalize θ ^ (-(s + 7 : ℤ)) = t7; generalize (coarseMeshDiam hl hJ₀ + τ⁻¹) = dt; ring
  exact ⟨⟨fun j => (hA.1 j).trans_eq hM_eq, fun q => (hA.2 q).trans_eq hM_eq⟩,
         ⟨fun j => (hB.1 j).trans_eq hM_eq, fun q => (hB.2 q).trans_eq hM_eq⟩,
         ⟨fun j => by simpa only [A, B, uA, vA, uB, vB, θ, ← Complex.ofReal_sub] using (hD.1 j).trans hD_le,
          fun q => by simpa only [A, B, uA, vA, uB, vB, θ, ← Complex.ofReal_sub] using (hD.2 q).trans hD_le⟩⟩

private lemma hbox_quad_step {C a1 a2 b1 b2 c1 c2 d1 d2 : ℝ} (hC : 0 ≤ C)
    (ha : a1 ≤ a2) (ha0 : 0 ≤ a1) (hb : b1 ≤ b2) (hb0 : 0 ≤ b1)
    (hc : c1 ≤ c2) (hc0 : 0 ≤ c1) (hd : d1 ≤ d2) (hd0 : 0 ≤ d1) :
    C * a1 * b1 * c1 * d1 ≤ C * a2 * b2 * c2 * d2 :=
  mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha hC) hb hb0 (mul_nonneg hC (ha0.trans ha)))
    hc hc0 (mul_nonneg (mul_nonneg hC (ha0.trans ha)) (hb0.trans hb)))
    hd hd0 (mul_nonneg (mul_nonneg (mul_nonneg hC (ha0.trans ha)) (hb0.trans hb)) (hc0.trans hc))

set_option maxHeartbeats 800000 in
private lemma b44_hbox_le {lam : ℝ} (hl : 0 < lam) (s : ℕ)
    {Cd2 Cp3 Cc1s Cc10 C2s C20 : ℝ}
    (hCd2_pos : 0 < Cd2) (hCp3_pos : 0 < Cp3) (hCc1s_pos : 0 < Cc1s) (hCc10_pos : 0 < Cc10)
    (hC2s_pos : 0 < C2s) (hC20_pos : 0 < C20)
    {J₀ : ℕ} (hJ₀ : 0 < J₀) {τ b : ℝ} (hτ : 1 ≤ τ) (hb : 0 < b) (hθ1 : τ * b ≤ 1)
    (hpmPair2 : ∀ (h p q₁ q₂ : ℕ),
      (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
        ‖((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j.val q.val *
          cellProbAvg hl hJ₀ α (orthoQHermite lam q₁) * cellProbAvg hl hJ₀ α (orthoQHermite lam q₂) : ℝ) : ℂ)‖ ≤
        Cd2 * ((p : ℝ) + 1) ^ (s + 4) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) * (τ * b) ^ (-(s + 4 : ℤ))) ∧
      (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
        ‖((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j.val q.val *
          cellProbAvg hl hJ₀ α (orthoQHermite lam q₁) * cellProbAvg hl hJ₀ α (orthoQHermite lam q₂) : ℝ) : ℂ)‖ ≤
        Cd2 * ((p : ℝ) + 1) ^ (s + 4) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) * (τ * b) ^ (-(s + 4 : ℤ))))
    (hpmPair2Sub : ∀ (h p q₁ q₂ : ℕ),
      (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
        ‖(((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j.val q.val *
          cellProbAvg hl hJ₀ α (orthoQHermite lam q₁) * cellProbAvg hl hJ₀ α (orthoQHermite lam q₂)) -
          nativeSharedPairKernel hl (τ * b) p q₁ q₂ j.val q.val : ℝ) : ℂ)‖ ≤
        Cp3 * ((p : ℝ) + 1) ^ (s + 4) * ((q₁ : ℝ) + 1) ^ 4 * ((q₂ : ℝ) + 1) ^ 4 *
          (τ * b) ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹)) ∧
      (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
        ‖(((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j.val q.val *
          cellProbAvg hl hJ₀ α (orthoQHermite lam q₁) * cellProbAvg hl hJ₀ α (orthoQHermite lam q₂)) -
          nativeSharedPairKernel hl (τ * b) p q₁ q₂ j.val q.val : ℝ) : ℂ)‖ ≤
        Cp3 * ((p : ℝ) + 1) ^ (s + 4) * ((q₁ : ℝ) + 1) ^ 4 * ((q₂ : ℝ) + 1) ^ 4 *
          (τ * b) ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹)))
    (hpmCell_s : ∀ (h r q : ℕ),
      (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ s *
        |∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r j * cellProbAvg hl hJ₀ α (orthoQHermite lam q)|) ≤
      Cc1s * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) * (τ * b) ^ (-(s + 2 : ℤ)))
    (hpmCell_0 : ∀ (h r q : ℕ),
      (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ 0 *
        |∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r j * cellProbAvg hl hJ₀ α (orthoQHermite lam q)|) ≤
      Cc10 * ((r : ℝ) + 1) ^ (0 + 2) * ((q : ℝ) + 1) * (τ * b) ^ (-(0 + 2 : ℤ)))
    (hpmCellSub_s : ∀ (h r q : ℕ),
      (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ s *
        |(∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r j * cellProbAvg hl hJ₀ α (orthoQHermite lam q)) -
          native1DCoeff hl (τ * b) r j q|) ≤
      C2s * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) ^ 3 * (τ * b) ^ (-(s + 4 : ℤ)) *
        (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹))
    (hpmCellSub_0 : ∀ (h r q : ℕ),
      (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ 0 *
        |(∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r j * cellProbAvg hl hJ₀ α (orthoQHermite lam q)) -
          native1DCoeff hl (τ * b) r j q|) ≤
      C20 * ((r : ℝ) + 1) ^ (0 + 2) * ((q : ℝ) + 1) ^ 3 * (τ * b) ^ (-(0 + 4 : ℤ)) *
        (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹))
    (h : ℕ) (ξ : HeadIdx4 h → ℂ) (l l' p₁ p₂ r r' qs₁ qs₂ : Fin 4 → ℕ)
    (hr : ∀ i, r i ≤ l i) (hr' : ∀ j, r' j ≤ l' j) (hqs₁ : ∀ i, qs₁ i ≤ p₁ i) (hqs₂ : ∀ j, qs₂ j ≤ p₂ j) :
    let C_w1 : ℝ := max (quantileWidthConst hl) 1 + 1
    let M_pair : ℝ := max (Cd2 * qHermiteConst lam) (4 * (qHermiteConst lam) ^ 4)
    let D_pair : ℝ := Cp3 * qHermiteConst lam
    let M_rk1 : ℝ := (Cc1s + 2 * qHermiteConst lam) * (Cc10 + 2 * qHermiteConst lam)
    let D_rk1 : ℝ := C_w1 * (C2s * (Cc10 + 2 * qHermiteConst lam) + (Cc1s + 2 * qHermiteConst lam) * C20)
    hsNorm s (fun m : HeadIdx4 h =>
      (((∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
        (∏ i, chebToQHCoeff hl (p₁ i) (qs₁ i)) * (∏ j, chebToQHCoeff hl (p₂ j) (qs₂ j)) : ℝ) : ℂ) *
      ∑ n : HeadIdx4 h, (((∏ i, pmB44Factor hl hJ₀ τ b r r' qs₁ qs₂ m n i : ℝ) : ℂ) -
        ((∏ i, nativeB44Factor hl (τ * b) r r' qs₁ qs₂ m n i : ℝ) : ℂ)) * ξ n) ≤
    (2 * D_pair * M_pair * M_rk1 ^ 2 + 2 * M_pair ^ 2 * D_rk1 * M_rk1) *
      (τ * b) ^ (-(4 * s + 19 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) *
      (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
      (∏ i : Fin 4, ((p₁ i : ℝ) + 1) ^ (s + 4)) * (∏ j : Fin 4, ((p₂ j : ℝ) + 1) ^ (s + 4)) * hsNorm s ξ := by
  intro C_w1 M_pair D_pair M_rk1 D_rk1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let θ : ℝ := τ * b
  have hθpos : 0 < θ := mul_pos (zero_lt_one.trans_le hτ) hb
  have hCw1_pos : 0 < C_w1 := by dsimp only [C_w1]; positivity
  have hMpair_pos : 0 < M_pair := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hDpair_pos : 0 < D_pair := by dsimp only [D_pair]; positivity
  have hMrk1_pos : 0 < M_rk1 := by dsimp only [M_rk1]; positivity
  have hDrk1_pos : 0 < D_rk1 := by dsimp only [D_rk1]; positivity
  rw [hsNorm_smul_complex, Complex.norm_real, Real.norm_eq_abs]
  have hc_le : |(∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
      (∏ i, chebToQHCoeff hl (p₁ i) (qs₁ i)) * (∏ j, chebToQHCoeff hl (p₂ j) (qs₂ j))| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod, Finset.abs_prod, Finset.abs_prod]
    have h1 : (∏ i, |chebToQHCoeff hl (l i) (r i)|) ≤ 1 := Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (l i) (r i)
    have h2 : (∏ j, |chebToQHCoeff hl (l' j) (r' j)|) ≤ 1 := Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => chebToQHCoeff_abs_le_one hl (l' j) (r' j)
    have h3 : (∏ i, |chebToQHCoeff hl (p₁ i) (qs₁ i)|) ≤ 1 := Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (p₁ i) (qs₁ i)
    have h4 : (∏ j, |chebToQHCoeff hl (p₂ j) (qs₂ j)|) ≤ 1 := Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => chebToQHCoeff_abs_le_one hl (p₂ j) (qs₂ j)
    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ h1 (by positivity) h2) (by positivity) h3) (by positivity) h4
  refine (mul_le_of_le_one_left (hsNorm_nonneg s _) hc_le).trans ?_
  have hrl : ∀ i : Fin 4, ((r i : ℝ) + 1) ≤ (l i : ℝ) + 1 := fun i => by exact_mod_cast Nat.add_le_add_right (hr i) 1
  have hr'l : ∀ j : Fin 4, ((r' j : ℝ) + 1) ≤ (l' j : ℝ) + 1 := fun j => by exact_mod_cast Nat.add_le_add_right (hr' j) 1
  have hq1 : ∀ i : Fin 4, ((qs₁ i : ℝ) + 1) ≤ (p₁ i : ℝ) + 1 := fun i => by exact_mod_cast Nat.add_le_add_right (hqs₁ i) 1
  have hq2 : ∀ j : Fin 4, ((qs₂ j : ℝ) + 1) ≤ (p₂ j : ℝ) + 1 := fun j => by exact_mod_cast Nat.add_le_add_right (hqs₂ j) 1
  let A1d (i : Fin 4) (j q : ℕ) : ℂ :=
    match i with
    | 0 => ((∑ p ∈ Finset.range (r 0 + r' 0 + 1), tripleQH hl (r 0) (r' 0) p *
              ∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j q * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs₁ 0)) *
                cellProbAvg hl hJ₀ α (orthoQHermite lam (qs₂ 0)) : ℝ) : ℂ)
    | 1 => (((∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α (r 1) j * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs₁ 1))) *
             (∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α (r' 1) q * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs₂ 1))) : ℝ) : ℂ)
    | 2 => (((∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α (r 2) j * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs₁ 2))) *
             (∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α (r' 2) q * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs₂ 2))) : ℝ) : ℂ)
    | 3 => ((∑ p ∈ Finset.range (r 3 + r' 3 + 1), tripleQH hl (r 3) (r' 3) p *
              ∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j q * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs₁ 3)) *
                cellProbAvg hl hJ₀ α (orthoQHermite lam (qs₂ 3)) : ℝ) : ℂ)
  let B1d (i : Fin 4) (j q : ℕ) : ℂ :=
    match i with
    | 0 => ((∑ p ∈ Finset.range (r 0 + r' 0 + 1), tripleQH hl (r 0) (r' 0) p * nativeSharedPairKernel hl θ p (qs₁ 0) (qs₂ 0) j q : ℝ) : ℂ)
    | 1 => ((native1DCoeff hl θ (r 1) j (qs₁ 1) * native1DCoeff hl θ (r' 1) q (qs₂ 1) : ℝ) : ℂ)
    | 2 => ((native1DCoeff hl θ (r 2) j (qs₁ 2) * native1DCoeff hl θ (r' 2) q (qs₂ 2) : ℝ) : ℂ)
    | 3 => ((∑ p ∈ Finset.range (r 3 + r' 3 + 1), tripleQH hl (r 3) (r' 3) p * nativeSharedPairKernel hl θ p (qs₁ 3) (qs₂ 3) j q : ℝ) : ℂ)
  let M1d (i : Fin 4) : ℝ :=
    match i with
    | 0 => M_pair * ((l 0 : ℝ) + 1) ^ (s + 6) * ((l' 0 : ℝ) + 1) ^ (s + 5) * ((p₁ 0 : ℝ) + 1) ^ (s + 4) * ((p₂ 0 : ℝ) + 1) ^ (s + 4) * θ ^ (-(s + 4 : ℤ))
    | 1 => M_rk1 * ((l 1 : ℝ) + 1) ^ (s + 2) * ((l' 1 : ℝ) + 1) ^ 2 * ((p₁ 1 : ℝ) + 1) ^ (s + 1) * ((p₂ 1 : ℝ) + 1) * θ ^ (-(s + 4 : ℤ))
    | 2 => M_rk1 * ((l 2 : ℝ) + 1) ^ (s + 2) * ((l' 2 : ℝ) + 1) ^ 2 * ((p₁ 2 : ℝ) + 1) ^ (s + 1) * ((p₂ 2 : ℝ) + 1) * θ ^ (-(s + 4 : ℤ))
    | 3 => M_pair * ((l 3 : ℝ) + 1) ^ (s + 6) * ((l' 3 : ℝ) + 1) ^ (s + 5) * ((p₁ 3 : ℝ) + 1) ^ (s + 4) * ((p₂ 3 : ℝ) + 1) ^ (s + 4) * θ ^ (-(s + 4 : ℤ))
  let D1d (i : Fin 4) : ℝ :=
    match i with
    | 0 => D_pair * ((l 0 : ℝ) + 1) ^ (s + 6) * ((l' 0 : ℝ) + 1) ^ (s + 5) * ((p₁ 0 : ℝ) + 1) ^ 4 * ((p₂ 0 : ℝ) + 1) ^ 4 * θ ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹)
    | 1 => D_rk1 * ((l 1 : ℝ) + 1) ^ (s + 2) * ((l' 1 : ℝ) + 1) ^ 2 * ((p₁ 1 : ℝ) + 1) ^ (s + 3) * ((p₂ 1 : ℝ) + 1) ^ 3 * θ ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹)
    | 2 => D_rk1 * ((l 2 : ℝ) + 1) ^ (s + 2) * ((l' 2 : ℝ) + 1) ^ 2 * ((p₁ 2 : ℝ) + 1) ^ (s + 3) * ((p₂ 2 : ℝ) + 1) ^ 3 * θ ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹)
    | 3 => D_pair * ((l 3 : ℝ) + 1) ^ (s + 6) * ((l' 3 : ℝ) + 1) ^ (s + 5) * ((p₁ 3 : ℝ) + 1) ^ 4 * ((p₂ 3 : ℝ) + 1) ^ 4 * θ ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹)
  have hs0 := b44_shared_slot_schur hl s hCd2_pos hCp3_pos hJ₀ hτ hb hθ1 h (r 0) (r' 0) (l 0) (l' 0) (qs₁ 0) (qs₂ 0) (p₁ 0) (p₂ 0)
    (hrl 0) (hr'l 0) (hq1 0) (hq2 0) (fun p => hpmPair2 h p (qs₁ 0) (qs₂ 0)) (fun p => hpmPair2Sub h p (qs₁ 0) (qs₂ 0))
  have hs3 := b44_shared_slot_schur hl s hCd2_pos hCp3_pos hJ₀ hτ hb hθ1 h (r 3) (r' 3) (l 3) (l' 3) (qs₁ 3) (qs₂ 3) (p₁ 3) (p₂ 3)
    (hrl 3) (hr'l 3) (hq1 3) (hq2 3) (fun p => hpmPair2 h p (qs₁ 3) (qs₂ 3)) (fun p => hpmPair2Sub h p (qs₁ 3) (qs₂ 3))
  have hs1 := b44_rk1_slot_schur hl s hCc1s_pos hCc10_pos hC2s_pos hC20_pos hJ₀ hτ hb hθ1 h (r 1) (r' 1) (l 1) (l' 1) (qs₁ 1) (qs₂ 1) (p₁ 1) (p₂ 1)
    (hrl 1) (hr'l 1) (hq1 1) (hq2 1) (hpmCell_s h (r 1) (qs₁ 1)) (hpmCell_0 h (r' 1) (qs₂ 1)) (hpmCellSub_s h (r 1) (qs₁ 1)) (hpmCellSub_0 h (r' 1) (qs₂ 1))
  have hs2 := b44_rk1_slot_schur hl s hCc1s_pos hCc10_pos hC2s_pos hC20_pos hJ₀ hτ hb hθ1 h (r 2) (r' 2) (l 2) (l' 2) (qs₁ 2) (qs₂ 2) (p₁ 2) (p₂ 2)
    (hrl 2) (hr'l 2) (hq1 2) (hq2 2) (hpmCell_s h (r 2) (qs₁ 2)) (hpmCell_0 h (r' 2) (qs₂ 2)) (hpmCellSub_s h (r 2) (qs₁ 2)) (hpmCellSub_0 h (r' 2) (qs₂ 2))
  have hA_bd : ∀ i : Fin 4,
      (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖A1d i j.val q.val‖ ≤ M1d i) ∧
      (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖A1d i j.val q.val‖ ≤ M1d i) :=
    fun i => by fin_cases i; exact hs0.1; exact hs1.1; exact hs2.1; exact hs3.1
  have hB_bd : ∀ i : Fin 4,
      (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖B1d i j.val q.val‖ ≤ M1d i) ∧
      (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖B1d i j.val q.val‖ ≤ M1d i) :=
    fun i => by fin_cases i; exact hs0.2.1; exact hs1.2.1; exact hs2.2.1; exact hs3.2.1
  have hD_bd : ∀ i : Fin 4,
      (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖A1d i j.val q.val - B1d i j.val q.val‖ ≤ D1d i) ∧
      (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖A1d i j.val q.val - B1d i j.val q.val‖ ≤ D1d i) :=
    fun i => by fin_cases i; exact hs0.2.2; exact hs1.2.2; exact hs2.2.2; exact hs3.2.2
  have hM1d_nn : ∀ i : Fin 4, 0 ≤ M1d i := fun i => by fin_cases i <;> (dsimp only [M1d]; have := zpow_nonneg hθpos.le (-(s + 4 : ℤ)); positivity)
  have hD1d_nn : ∀ i : Fin 4, 0 ≤ D1d i := fun i => by fin_cases i <;> (dsimp only [D1d]; have := zpow_nonneg hθpos.le (-(s + 7 : ℤ)); have := coarseMeshDiam_nonneg hl hJ₀; positivity)
  have htens := tensor4_sub_hs_op_bound s h A1d B1d M1d D1d hM1d_nn hD1d_nn hA_bd hB_bd hD_bd ξ
  have hprod_eq : ∀ m n : HeadIdx4 h,
      ((∏ i : Fin 4, pmB44Factor hl hJ₀ τ b r r' qs₁ qs₂ m n i : ℝ) : ℂ) -
      ((∏ i : Fin 4, nativeB44Factor hl (τ * b) r r' qs₁ qs₂ m n i : ℝ) : ℂ) =
      (∏ i : Fin 4, A1d i (m.val i) (n.val i)) - (∏ i : Fin 4, B1d i (m.val i) (n.val i)) := fun m n => by
    simp only [Fin.prod_univ_four, Complex.ofReal_mul, pmB44Factor, nativeB44Factor, A1d, B1d, θ]
  simp_rw [hprod_eq]
  refine htens.trans (mul_le_mul_of_nonneg_right ?_ (hsNorm_nonneg s ξ))
  have hz4 : θ ^ (-(s + 7 : ℤ)) * θ ^ (-(s + 4 : ℤ)) * θ ^ (-(s + 4 : ℤ)) * θ ^ (-(s + 4 : ℤ)) = θ ^ (-(4 * s + 19 : ℤ)) := by
    rw [← zpow_add₀ hθpos.ne', ← zpow_add₀ hθpos.ne', ← zpow_add₀ hθpos.ne']; congr 1; omega
  have hpl : ∀ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 2) ≤ ((l i : ℝ) + 1) ^ (s + 6) := fun i => pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by omega)
  have hpl' : ∀ j : Fin 4, ((l' j : ℝ) + 1) ^ 2 ≤ ((l' j : ℝ) + 1) ^ (s + 5) := fun j => pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by omega)
  have hpp1 : ∀ (i : Fin 4) (a : ℕ), a ≤ s + 4 → ((p₁ i : ℝ) + 1) ^ a ≤ ((p₁ i : ℝ) + 1) ^ (s + 4) := fun i a ha => pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) ha
  have hpp2 : ∀ (j : Fin 4) (a : ℕ), a ≤ s + 4 → ((p₂ j : ℝ) + 1) ^ a ≤ ((p₂ j : ℝ) + 1) ^ (s + 4) := fun j a ha => pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) ha
  have hP1 := Fin.prod_univ_four (fun i => ((l i : ℝ) + 1) ^ (s + 6))
  have hP2 := Fin.prod_univ_four (fun j => ((l' j : ℝ) + 1) ^ (s + 5))
  have hP3 := Fin.prod_univ_four (fun i => ((p₁ i : ℝ) + 1) ^ (s + 4))
  have hP4 := Fin.prod_univ_four (fun j => ((p₂ j : ℝ) + 1) ^ (s + 4))
  rw [hP1, hP2, hP3, hP4]
  let PL : ℝ := ((l 0 : ℝ) + 1) ^ (s + 6) * ((l 1 : ℝ) + 1) ^ (s + 6) * ((l 2 : ℝ) + 1) ^ (s + 6) * ((l 3 : ℝ) + 1) ^ (s + 6)
  let PL' : ℝ := ((l' 0 : ℝ) + 1) ^ (s + 5) * ((l' 1 : ℝ) + 1) ^ (s + 5) * ((l' 2 : ℝ) + 1) ^ (s + 5) * ((l' 3 : ℝ) + 1) ^ (s + 5)
  let PP1 : ℝ := ((p₁ 0 : ℝ) + 1) ^ (s + 4) * ((p₁ 1 : ℝ) + 1) ^ (s + 4) * ((p₁ 2 : ℝ) + 1) ^ (s + 4) * ((p₁ 3 : ℝ) + 1) ^ (s + 4)
  let PP2 : ℝ := ((p₂ 0 : ℝ) + 1) ^ (s + 4) * ((p₂ 1 : ℝ) + 1) ^ (s + 4) * ((p₂ 2 : ℝ) + 1) ^ (s + 4) * ((p₂ 3 : ℝ) + 1) ^ (s + 4)
  have hnn_p : ∀ (n k : ℕ), (0 : ℝ) ≤ ((n : ℝ) + 1) ^ k := fun _ _ => pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _
  have hnn_1 : ∀ (n : ℕ), (0 : ℝ) ≤ (n : ℝ) + 1 := fun _ => add_nonneg (Nat.cast_nonneg _) zero_le_one
  have hnn_m4 : ∀ (a b c d : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ a * b * c * d :=
    fun _ _ _ _ ha hb hc hd => mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) hd
  have hdt_nn : 0 ≤ coarseMeshDiam hl hJ₀ + τ⁻¹ := add_nonneg (coarseMeshDiam_nonneg hl hJ₀) (inv_nonneg.mpr (zero_le_one.trans hτ))
  have hpref0_nn : 0 ≤ D_pair * M_pair * M_rk1 ^ 2 * θ ^ (-(4 * s + 19 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hDpair_pos.le hMpair_pos.le) (sq_nonneg _)) (zpow_nonneg hθpos.le _)) hdt_nn
  have hpref1_nn : 0 ≤ M_pair ^ 2 * D_rk1 * M_rk1 * θ ^ (-(4 * s + 19 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hDrk1_pos.le) hMrk1_pos.le) (zpow_nonneg hθpos.le _)) hdt_nn
  have h0 : D1d 0 * M1d 1 * M1d 2 * M1d 3 ≤ D_pair * M_pair * M_rk1 ^ 2 * θ ^ (-(4 * s + 19 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) * PL * PL' * PP1 * PP2 := by
    dsimp only [D1d, M1d, PL, PL', PP1, PP2]
    have h21 := hpp2 1 1 (by omega); have h22 := hpp2 2 1 (by omega); simp only [pow_one] at h21 h22
    have hre : (D_pair * ((l 0 : ℝ) + 1) ^ (s + 6) * ((l' 0 : ℝ) + 1) ^ (s + 5) * ((p₁ 0 : ℝ) + 1) ^ 4 * ((p₂ 0 : ℝ) + 1) ^ 4 * θ ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹)) *
          (M_rk1 * ((l 1 : ℝ) + 1) ^ (s + 2) * ((l' 1 : ℝ) + 1) ^ 2 * ((p₁ 1 : ℝ) + 1) ^ (s + 1) * ((p₂ 1 : ℝ) + 1) * θ ^ (-(s + 4 : ℤ))) *
          (M_rk1 * ((l 2 : ℝ) + 1) ^ (s + 2) * ((l' 2 : ℝ) + 1) ^ 2 * ((p₁ 2 : ℝ) + 1) ^ (s + 1) * ((p₂ 2 : ℝ) + 1) * θ ^ (-(s + 4 : ℤ))) *
          (M_pair * ((l 3 : ℝ) + 1) ^ (s + 6) * ((l' 3 : ℝ) + 1) ^ (s + 5) * ((p₁ 3 : ℝ) + 1) ^ (s + 4) * ((p₂ 3 : ℝ) + 1) ^ (s + 4) * θ ^ (-(s + 4 : ℤ))) =
        D_pair * M_pair * M_rk1 ^ 2 * (θ ^ (-(s + 7 : ℤ)) * θ ^ (-(s + 4 : ℤ)) * θ ^ (-(s + 4 : ℤ)) * θ ^ (-(s + 4 : ℤ))) *
          (coarseMeshDiam hl hJ₀ + τ⁻¹) *
          (((l 0 : ℝ) + 1) ^ (s + 6) * ((l 1 : ℝ) + 1) ^ (s + 2) * ((l 2 : ℝ) + 1) ^ (s + 2) * ((l 3 : ℝ) + 1) ^ (s + 6)) *
          (((l' 0 : ℝ) + 1) ^ (s + 5) * ((l' 1 : ℝ) + 1) ^ 2 * ((l' 2 : ℝ) + 1) ^ 2 * ((l' 3 : ℝ) + 1) ^ (s + 5)) *
          (((p₁ 0 : ℝ) + 1) ^ 4 * ((p₁ 1 : ℝ) + 1) ^ (s + 1) * ((p₁ 2 : ℝ) + 1) ^ (s + 1) * ((p₁ 3 : ℝ) + 1) ^ (s + 4)) *
          (((p₂ 0 : ℝ) + 1) ^ 4 * ((p₂ 1 : ℝ) + 1) * ((p₂ 2 : ℝ) + 1) * ((p₂ 3 : ℝ) + 1) ^ (s + 4)) := by
      generalize ((l 0 : ℝ) + 1) ^ (s + 6) = x0; generalize ((l 1 : ℝ) + 1) ^ (s + 2) = x1
      generalize ((l 2 : ℝ) + 1) ^ (s + 2) = x2; generalize ((l 3 : ℝ) + 1) ^ (s + 6) = x3
      generalize ((l' 0 : ℝ) + 1) ^ (s + 5) = y0; generalize ((l' 1 : ℝ) + 1) ^ 2 = y1
      generalize ((l' 2 : ℝ) + 1) ^ 2 = y2; generalize ((l' 3 : ℝ) + 1) ^ (s + 5) = y3
      generalize ((p₁ 0 : ℝ) + 1) ^ 4 = z0; generalize ((p₁ 1 : ℝ) + 1) ^ (s + 1) = z1
      generalize ((p₁ 2 : ℝ) + 1) ^ (s + 1) = z2; generalize ((p₁ 3 : ℝ) + 1) ^ (s + 4) = z3
      generalize ((p₂ 0 : ℝ) + 1) ^ 4 = w0; generalize ((p₂ 1 : ℝ) + 1) = w1
      generalize ((p₂ 2 : ℝ) + 1) = w2; generalize ((p₂ 3 : ℝ) + 1) ^ (s + 4) = w3
      generalize θ ^ (-(s + 7 : ℤ)) = t7; generalize θ ^ (-(s + 4 : ℤ)) = t4
      generalize (coarseMeshDiam hl hJ₀ + τ⁻¹) = dt; ring
    rw [hre, hz4]
    exact hbox_quad_step hpref0_nn
      (mul4_le_mul4 le_rfl (hnn_p _ _) (hpl 1) (hnn_p _ _) (hpl 2) (hnn_p _ _) le_rfl (hnn_p _ _)) (hnn_m4 _ _ _ _ (hnn_p _ _) (hnn_p _ _) (hnn_p _ _) (hnn_p _ _))
      (mul4_le_mul4 le_rfl (hnn_p _ _) (hpl' 1) (hnn_p _ _) (hpl' 2) (hnn_p _ _) le_rfl (hnn_p _ _)) (hnn_m4 _ _ _ _ (hnn_p _ _) (hnn_p _ _) (hnn_p _ _) (hnn_p _ _))
      (mul4_le_mul4 (hpp1 0 4 (by omega)) (hnn_p _ _) (hpp1 1 (s + 1) (by omega)) (hnn_p _ _) (hpp1 2 (s + 1) (by omega)) (hnn_p _ _) le_rfl (hnn_p _ _)) (hnn_m4 _ _ _ _ (hnn_p _ _) (hnn_p _ _) (hnn_p _ _) (hnn_p _ _))
      (mul4_le_mul4 (hpp2 0 4 (by omega)) (hnn_p _ _) h21 (hnn_1 _) h22 (hnn_1 _) le_rfl (hnn_p _ _)) (hnn_m4 _ _ _ _ (hnn_p _ _) (hnn_1 _) (hnn_1 _) (hnn_p _ _))
  have h1 : M1d 0 * D1d 1 * M1d 2 * M1d 3 ≤ M_pair ^ 2 * D_rk1 * M_rk1 * θ ^ (-(4 * s + 19 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) * PL * PL' * PP1 * PP2 := by
    dsimp only [D1d, M1d, PL, PL', PP1, PP2]
    have h22 := hpp2 2 1 (by omega); simp only [pow_one] at h22
    have hre : (M_pair * ((l 0 : ℝ) + 1) ^ (s + 6) * ((l' 0 : ℝ) + 1) ^ (s + 5) * ((p₁ 0 : ℝ) + 1) ^ (s + 4) * ((p₂ 0 : ℝ) + 1) ^ (s + 4) * θ ^ (-(s + 4 : ℤ))) *
          (D_rk1 * ((l 1 : ℝ) + 1) ^ (s + 2) * ((l' 1 : ℝ) + 1) ^ 2 * ((p₁ 1 : ℝ) + 1) ^ (s + 3) * ((p₂ 1 : ℝ) + 1) ^ 3 * θ ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹)) *
          (M_rk1 * ((l 2 : ℝ) + 1) ^ (s + 2) * ((l' 2 : ℝ) + 1) ^ 2 * ((p₁ 2 : ℝ) + 1) ^ (s + 1) * ((p₂ 2 : ℝ) + 1) * θ ^ (-(s + 4 : ℤ))) *
          (M_pair * ((l 3 : ℝ) + 1) ^ (s + 6) * ((l' 3 : ℝ) + 1) ^ (s + 5) * ((p₁ 3 : ℝ) + 1) ^ (s + 4) * ((p₂ 3 : ℝ) + 1) ^ (s + 4) * θ ^ (-(s + 4 : ℤ))) =
        M_pair ^ 2 * D_rk1 * M_rk1 * (θ ^ (-(s + 7 : ℤ)) * θ ^ (-(s + 4 : ℤ)) * θ ^ (-(s + 4 : ℤ)) * θ ^ (-(s + 4 : ℤ))) *
          (coarseMeshDiam hl hJ₀ + τ⁻¹) *
          (((l 0 : ℝ) + 1) ^ (s + 6) * ((l 1 : ℝ) + 1) ^ (s + 2) * ((l 2 : ℝ) + 1) ^ (s + 2) * ((l 3 : ℝ) + 1) ^ (s + 6)) *
          (((l' 0 : ℝ) + 1) ^ (s + 5) * ((l' 1 : ℝ) + 1) ^ 2 * ((l' 2 : ℝ) + 1) ^ 2 * ((l' 3 : ℝ) + 1) ^ (s + 5)) *
          (((p₁ 0 : ℝ) + 1) ^ (s + 4) * ((p₁ 1 : ℝ) + 1) ^ (s + 3) * ((p₁ 2 : ℝ) + 1) ^ (s + 1) * ((p₁ 3 : ℝ) + 1) ^ (s + 4)) *
          (((p₂ 0 : ℝ) + 1) ^ (s + 4) * ((p₂ 1 : ℝ) + 1) ^ 3 * ((p₂ 2 : ℝ) + 1) * ((p₂ 3 : ℝ) + 1) ^ (s + 4)) := by
      generalize ((l 0 : ℝ) + 1) ^ (s + 6) = x0; generalize ((l 1 : ℝ) + 1) ^ (s + 2) = x1
      generalize ((l 2 : ℝ) + 1) ^ (s + 2) = x2; generalize ((l 3 : ℝ) + 1) ^ (s + 6) = x3
      generalize ((l' 0 : ℝ) + 1) ^ (s + 5) = y0; generalize ((l' 1 : ℝ) + 1) ^ 2 = y1
      generalize ((l' 2 : ℝ) + 1) ^ 2 = y2; generalize ((l' 3 : ℝ) + 1) ^ (s + 5) = y3
      generalize ((p₁ 0 : ℝ) + 1) ^ (s + 4) = z0; generalize ((p₁ 1 : ℝ) + 1) ^ (s + 3) = z1
      generalize ((p₁ 2 : ℝ) + 1) ^ (s + 1) = z2; generalize ((p₁ 3 : ℝ) + 1) ^ (s + 4) = z3
      generalize ((p₂ 0 : ℝ) + 1) ^ (s + 4) = w0; generalize ((p₂ 1 : ℝ) + 1) ^ 3 = w1
      generalize ((p₂ 2 : ℝ) + 1) = w2; generalize ((p₂ 3 : ℝ) + 1) ^ (s + 4) = w3
      generalize θ ^ (-(s + 7 : ℤ)) = t7; generalize θ ^ (-(s + 4 : ℤ)) = t4
      generalize (coarseMeshDiam hl hJ₀ + τ⁻¹) = dt; ring
    rw [hre, hz4]
    exact hbox_quad_step hpref1_nn
      (mul4_le_mul4 le_rfl (hnn_p _ _) (hpl 1) (hnn_p _ _) (hpl 2) (hnn_p _ _) le_rfl (hnn_p _ _)) (hnn_m4 _ _ _ _ (hnn_p _ _) (hnn_p _ _) (hnn_p _ _) (hnn_p _ _))
      (mul4_le_mul4 le_rfl (hnn_p _ _) (hpl' 1) (hnn_p _ _) (hpl' 2) (hnn_p _ _) le_rfl (hnn_p _ _)) (hnn_m4 _ _ _ _ (hnn_p _ _) (hnn_p _ _) (hnn_p _ _) (hnn_p _ _))
      (mul4_le_mul4 le_rfl (hnn_p _ _) (hpp1 1 (s + 3) (by omega)) (hnn_p _ _) (hpp1 2 (s + 1) (by omega)) (hnn_p _ _) le_rfl (hnn_p _ _)) (hnn_m4 _ _ _ _ (hnn_p _ _) (hnn_p _ _) (hnn_p _ _) (hnn_p _ _))
      (mul4_le_mul4 le_rfl (hnn_p _ _) (hpp2 1 3 (by omega)) (hnn_p _ _) h22 (hnn_1 _) le_rfl (hnn_p _ _)) (hnn_m4 _ _ _ _ (hnn_p _ _) (hnn_p _ _) (hnn_1 _) (hnn_p _ _))
  have h2 : M1d 0 * M1d 1 * D1d 2 * M1d 3 ≤ M_pair ^ 2 * D_rk1 * M_rk1 * θ ^ (-(4 * s + 19 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) * PL * PL' * PP1 * PP2 := by
    dsimp only [D1d, M1d, PL, PL', PP1, PP2]
    have h21 := hpp2 1 1 (by omega); simp only [pow_one] at h21
    have hre : (M_pair * ((l 0 : ℝ) + 1) ^ (s + 6) * ((l' 0 : ℝ) + 1) ^ (s + 5) * ((p₁ 0 : ℝ) + 1) ^ (s + 4) * ((p₂ 0 : ℝ) + 1) ^ (s + 4) * θ ^ (-(s + 4 : ℤ))) *
          (M_rk1 * ((l 1 : ℝ) + 1) ^ (s + 2) * ((l' 1 : ℝ) + 1) ^ 2 * ((p₁ 1 : ℝ) + 1) ^ (s + 1) * ((p₂ 1 : ℝ) + 1) * θ ^ (-(s + 4 : ℤ))) *
          (D_rk1 * ((l 2 : ℝ) + 1) ^ (s + 2) * ((l' 2 : ℝ) + 1) ^ 2 * ((p₁ 2 : ℝ) + 1) ^ (s + 3) * ((p₂ 2 : ℝ) + 1) ^ 3 * θ ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹)) *
          (M_pair * ((l 3 : ℝ) + 1) ^ (s + 6) * ((l' 3 : ℝ) + 1) ^ (s + 5) * ((p₁ 3 : ℝ) + 1) ^ (s + 4) * ((p₂ 3 : ℝ) + 1) ^ (s + 4) * θ ^ (-(s + 4 : ℤ))) =
        M_pair ^ 2 * D_rk1 * M_rk1 * (θ ^ (-(s + 7 : ℤ)) * θ ^ (-(s + 4 : ℤ)) * θ ^ (-(s + 4 : ℤ)) * θ ^ (-(s + 4 : ℤ))) *
          (coarseMeshDiam hl hJ₀ + τ⁻¹) *
          (((l 0 : ℝ) + 1) ^ (s + 6) * ((l 1 : ℝ) + 1) ^ (s + 2) * ((l 2 : ℝ) + 1) ^ (s + 2) * ((l 3 : ℝ) + 1) ^ (s + 6)) *
          (((l' 0 : ℝ) + 1) ^ (s + 5) * ((l' 1 : ℝ) + 1) ^ 2 * ((l' 2 : ℝ) + 1) ^ 2 * ((l' 3 : ℝ) + 1) ^ (s + 5)) *
          (((p₁ 0 : ℝ) + 1) ^ (s + 4) * ((p₁ 1 : ℝ) + 1) ^ (s + 1) * ((p₁ 2 : ℝ) + 1) ^ (s + 3) * ((p₁ 3 : ℝ) + 1) ^ (s + 4)) *
          (((p₂ 0 : ℝ) + 1) ^ (s + 4) * ((p₂ 1 : ℝ) + 1) * ((p₂ 2 : ℝ) + 1) ^ 3 * ((p₂ 3 : ℝ) + 1) ^ (s + 4)) := by
      generalize ((l 0 : ℝ) + 1) ^ (s + 6) = x0; generalize ((l 1 : ℝ) + 1) ^ (s + 2) = x1
      generalize ((l 2 : ℝ) + 1) ^ (s + 2) = x2; generalize ((l 3 : ℝ) + 1) ^ (s + 6) = x3
      generalize ((l' 0 : ℝ) + 1) ^ (s + 5) = y0; generalize ((l' 1 : ℝ) + 1) ^ 2 = y1
      generalize ((l' 2 : ℝ) + 1) ^ 2 = y2; generalize ((l' 3 : ℝ) + 1) ^ (s + 5) = y3
      generalize ((p₁ 0 : ℝ) + 1) ^ (s + 4) = z0; generalize ((p₁ 1 : ℝ) + 1) ^ (s + 1) = z1
      generalize ((p₁ 2 : ℝ) + 1) ^ (s + 3) = z2; generalize ((p₁ 3 : ℝ) + 1) ^ (s + 4) = z3
      generalize ((p₂ 0 : ℝ) + 1) ^ (s + 4) = w0; generalize ((p₂ 1 : ℝ) + 1) = w1
      generalize ((p₂ 2 : ℝ) + 1) ^ 3 = w2; generalize ((p₂ 3 : ℝ) + 1) ^ (s + 4) = w3
      generalize θ ^ (-(s + 7 : ℤ)) = t7; generalize θ ^ (-(s + 4 : ℤ)) = t4
      generalize (coarseMeshDiam hl hJ₀ + τ⁻¹) = dt; ring
    rw [hre, hz4]
    exact hbox_quad_step hpref1_nn
      (mul4_le_mul4 le_rfl (hnn_p _ _) (hpl 1) (hnn_p _ _) (hpl 2) (hnn_p _ _) le_rfl (hnn_p _ _)) (hnn_m4 _ _ _ _ (hnn_p _ _) (hnn_p _ _) (hnn_p _ _) (hnn_p _ _))
      (mul4_le_mul4 le_rfl (hnn_p _ _) (hpl' 1) (hnn_p _ _) (hpl' 2) (hnn_p _ _) le_rfl (hnn_p _ _)) (hnn_m4 _ _ _ _ (hnn_p _ _) (hnn_p _ _) (hnn_p _ _) (hnn_p _ _))
      (mul4_le_mul4 le_rfl (hnn_p _ _) (hpp1 1 (s + 1) (by omega)) (hnn_p _ _) (hpp1 2 (s + 3) (by omega)) (hnn_p _ _) le_rfl (hnn_p _ _)) (hnn_m4 _ _ _ _ (hnn_p _ _) (hnn_p _ _) (hnn_p _ _) (hnn_p _ _))
      (mul4_le_mul4 le_rfl (hnn_p _ _) h21 (hnn_1 _) (hpp2 2 3 (by omega)) (hnn_p _ _) le_rfl (hnn_p _ _)) (hnn_m4 _ _ _ _ (hnn_p _ _) (hnn_1 _) (hnn_p _ _) (hnn_p _ _))
  have h3 : M1d 0 * M1d 1 * M1d 2 * D1d 3 ≤ D_pair * M_pair * M_rk1 ^ 2 * θ ^ (-(4 * s + 19 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) * PL * PL' * PP1 * PP2 := by
    dsimp only [D1d, M1d, PL, PL', PP1, PP2]
    have h21 := hpp2 1 1 (by omega); have h22 := hpp2 2 1 (by omega); simp only [pow_one] at h21 h22
    have hre : (M_pair * ((l 0 : ℝ) + 1) ^ (s + 6) * ((l' 0 : ℝ) + 1) ^ (s + 5) * ((p₁ 0 : ℝ) + 1) ^ (s + 4) * ((p₂ 0 : ℝ) + 1) ^ (s + 4) * θ ^ (-(s + 4 : ℤ))) *
          (M_rk1 * ((l 1 : ℝ) + 1) ^ (s + 2) * ((l' 1 : ℝ) + 1) ^ 2 * ((p₁ 1 : ℝ) + 1) ^ (s + 1) * ((p₂ 1 : ℝ) + 1) * θ ^ (-(s + 4 : ℤ))) *
          (M_rk1 * ((l 2 : ℝ) + 1) ^ (s + 2) * ((l' 2 : ℝ) + 1) ^ 2 * ((p₁ 2 : ℝ) + 1) ^ (s + 1) * ((p₂ 2 : ℝ) + 1) * θ ^ (-(s + 4 : ℤ))) *
          (D_pair * ((l 3 : ℝ) + 1) ^ (s + 6) * ((l' 3 : ℝ) + 1) ^ (s + 5) * ((p₁ 3 : ℝ) + 1) ^ 4 * ((p₂ 3 : ℝ) + 1) ^ 4 * θ ^ (-(s + 7 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹)) =
        D_pair * M_pair * M_rk1 ^ 2 * (θ ^ (-(s + 7 : ℤ)) * θ ^ (-(s + 4 : ℤ)) * θ ^ (-(s + 4 : ℤ)) * θ ^ (-(s + 4 : ℤ))) *
          (coarseMeshDiam hl hJ₀ + τ⁻¹) *
          (((l 0 : ℝ) + 1) ^ (s + 6) * ((l 1 : ℝ) + 1) ^ (s + 2) * ((l 2 : ℝ) + 1) ^ (s + 2) * ((l 3 : ℝ) + 1) ^ (s + 6)) *
          (((l' 0 : ℝ) + 1) ^ (s + 5) * ((l' 1 : ℝ) + 1) ^ 2 * ((l' 2 : ℝ) + 1) ^ 2 * ((l' 3 : ℝ) + 1) ^ (s + 5)) *
          (((p₁ 0 : ℝ) + 1) ^ (s + 4) * ((p₁ 1 : ℝ) + 1) ^ (s + 1) * ((p₁ 2 : ℝ) + 1) ^ (s + 1) * ((p₁ 3 : ℝ) + 1) ^ 4) *
          (((p₂ 0 : ℝ) + 1) ^ (s + 4) * ((p₂ 1 : ℝ) + 1) * ((p₂ 2 : ℝ) + 1) * ((p₂ 3 : ℝ) + 1) ^ 4) := by
      generalize ((l 0 : ℝ) + 1) ^ (s + 6) = x0; generalize ((l 1 : ℝ) + 1) ^ (s + 2) = x1
      generalize ((l 2 : ℝ) + 1) ^ (s + 2) = x2; generalize ((l 3 : ℝ) + 1) ^ (s + 6) = x3
      generalize ((l' 0 : ℝ) + 1) ^ (s + 5) = y0; generalize ((l' 1 : ℝ) + 1) ^ 2 = y1
      generalize ((l' 2 : ℝ) + 1) ^ 2 = y2; generalize ((l' 3 : ℝ) + 1) ^ (s + 5) = y3
      generalize ((p₁ 0 : ℝ) + 1) ^ (s + 4) = z0; generalize ((p₁ 1 : ℝ) + 1) ^ (s + 1) = z1
      generalize ((p₁ 2 : ℝ) + 1) ^ (s + 1) = z2; generalize ((p₁ 3 : ℝ) + 1) ^ 4 = z3
      generalize ((p₂ 0 : ℝ) + 1) ^ (s + 4) = w0; generalize ((p₂ 1 : ℝ) + 1) = w1
      generalize ((p₂ 2 : ℝ) + 1) = w2; generalize ((p₂ 3 : ℝ) + 1) ^ 4 = w3
      generalize θ ^ (-(s + 7 : ℤ)) = t7; generalize θ ^ (-(s + 4 : ℤ)) = t4
      generalize (coarseMeshDiam hl hJ₀ + τ⁻¹) = dt; ring
    rw [hre, hz4]
    exact hbox_quad_step hpref0_nn
      (mul4_le_mul4 le_rfl (hnn_p _ _) (hpl 1) (hnn_p _ _) (hpl 2) (hnn_p _ _) le_rfl (hnn_p _ _)) (hnn_m4 _ _ _ _ (hnn_p _ _) (hnn_p _ _) (hnn_p _ _) (hnn_p _ _))
      (mul4_le_mul4 le_rfl (hnn_p _ _) (hpl' 1) (hnn_p _ _) (hpl' 2) (hnn_p _ _) le_rfl (hnn_p _ _)) (hnn_m4 _ _ _ _ (hnn_p _ _) (hnn_p _ _) (hnn_p _ _) (hnn_p _ _))
      (mul4_le_mul4 le_rfl (hnn_p _ _) (hpp1 1 (s + 1) (by omega)) (hnn_p _ _) (hpp1 2 (s + 1) (by omega)) (hnn_p _ _) (hpp1 3 4 (by omega)) (hnn_p _ _)) (hnn_m4 _ _ _ _ (hnn_p _ _) (hnn_p _ _) (hnn_p _ _) (hnn_p _ _))
      (mul4_le_mul4 le_rfl (hnn_p _ _) h21 (hnn_1 _) h22 (hnn_1 _) (hpp2 3 4 (by omega)) (hnn_p _ _)) (hnn_m4 _ _ _ _ (hnn_p _ _) (hnn_1 _) (hnn_1 _) (hnn_p _ _))
  change D1d 0 * M1d 1 * M1d 2 * M1d 3 + M1d 0 * D1d 1 * M1d 2 * M1d 3 + M1d 0 * M1d 1 * D1d 2 * M1d 3 + M1d 0 * M1d 1 * M1d 2 * D1d 3 ≤
      (2 * D_pair * M_pair * M_rk1 ^ 2 + 2 * M_pair ^ 2 * D_rk1 * M_rk1) * θ ^ (-(4 * s + 19 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) * PL * PL' * PP1 * PP2
  refine (add_le_add (add_le_add (add_le_add h0 h1) h2) h3).trans_eq ?_
  generalize θ ^ (-(4 * s + 19 : ℤ)) = t19; generalize (coarseMeshDiam hl hJ₀ + τ⁻¹) = dt
  generalize PL = xL; generalize PL' = xL'; generalize PP1 = xP1; generalize PP2 = xP2; ring

private lemma b44_M6_cont_eq_tsum {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {τ b : ℝ} (hτ0 : 0 ≤ τ) (hb : 0 < b) (h : ℕ) (m n : HeadIdx4 h) :
    let cG4 := nativeG4_chebRep hl
    let cK4 := nativeQCumulant_chebRep hl 4
    let box4 (q : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
    let tCont (α : Fin 6 → Fin J₀) (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
      cG4.coeff p.1 * cG4.coeff p.2 *
        ∑ r ∈ box4 p.1, ∑ r' ∈ box4 p.2,
          (∏ i : Fin 4, chebToQHCoeff hl (p.1 i) (r i)) *
          (∏ j : Fin 4, chebToQHCoeff hl (p.2 j) (r' j)) *
          ∏ k : Fin 6, sixVarContFactor hl hJ₀ τ b α r r' m n k
    let termPM (t : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × ((Fin 4 → ℕ) × (Fin 4 → ℕ))) : ℝ :=
      (16 * cG4.coeff t.1.1 * cG4.coeff t.1.2 * cK4.coeff t.2.1 * cK4.coeff t.2.2) *
        ∑ r ∈ box4 t.1.1, ∑ r' ∈ box4 t.1.2, ∑ qs₁ ∈ box4 t.2.1, ∑ qs₂ ∈ box4 t.2.2,
          (∏ i, chebToQHCoeff hl (t.1.1 i) (r i)) * (∏ j, chebToQHCoeff hl (t.1.2 j) (r' j)) *
          (∏ i, chebToQHCoeff hl (t.2.1 i) (qs₁ i)) * (∏ j, chebToQHCoeff hl (t.2.2 j) (qs₂ j)) *
          ∏ i : Fin 4, pmB44Factor hl hJ₀ τ b r r' qs₁ qs₂ m n i
    Summable termPM ∧
      (16 * ∑ α : Fin 6 → Fin J₀,
        (nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 1, α 2, α 3] *
         nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 4, α 5, α 3]) *
        ((∑' p, tCont α p : ℝ) : ℂ)) = ((∑' t, termPM t : ℝ) : ℂ) := by
  intro cG4 cK4 box4 tCont termPM
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hsumK : Summable (fun p : Fin 4 → ℕ => |cK4.coeff p| * ∏ i : Fin 4, ((p i : ℝ) + 1) ^ 2) :=
    chebRep_summable_poly hl cK4 2
  let tK (β : Fin 4 → Fin J₀) (p : Fin 4 → ℕ) : ℝ :=
    cK4.coeff p * ∑ qs ∈ box4 p, (∏ j : Fin 4, chebToQHCoeff hl (p j) (qs j)) *
      ∏ j : Fin 4, cellProbAvg hl hJ₀ (β j) (orthoQHermite lam (qs j))
  have hsum_tK : ∀ β : Fin 4 → Fin J₀, Summable (fun p => ‖tK β p‖) := by
    intro β
    refine (hsumK.mul_left ((qHermiteConst lam) ^ 4)).of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
    rw [Real.norm_eq_abs]; dsimp only [tK]; rw [abs_mul]
    have hbox : |∑ qs ∈ box4 p, (∏ j, chebToQHCoeff hl (p j) (qs j)) * ∏ j, cellProbAvg hl hJ₀ (β j) (orthoQHermite lam (qs j))| ≤
        (qHermiteConst lam) ^ 4 * ∏ j : Fin 4, ((p j : ℝ) + 1) ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ qs ∈ box4 p, |(∏ j, chebToQHCoeff hl (p j) (qs j)) * ∏ j, cellProbAvg hl hJ₀ (β j) (orthoQHermite lam (qs j))|
          ≤ ∑ _qs ∈ box4 p, ((qHermiteConst lam) ^ 4 * ∏ j : Fin 4, ((p j : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun qs hqs => ?_
            rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
            have h1 : (∏ j, |chebToQHCoeff hl (p j) (qs j)|) ≤ 1 := Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => chebToQHCoeff_abs_le_one hl (p j) (qs j)
            have h2 : (∏ j : Fin 4, |cellProbAvg hl hJ₀ (β j) (orthoQHermite lam (qs j))|) ≤ (qHermiteConst lam) ^ 4 * ∏ j : Fin 4, ((p j : ℝ) + 1) := by
              calc ∏ j, |cellProbAvg hl hJ₀ (β j) (orthoQHermite lam (qs j))|
                  ≤ ∏ j, (qHermiteConst lam * ((p j : ℝ) + 1)) :=
                    Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ =>
                      (cellProbAvg_abs_le hl hJ₀ (β j) (by positivity) (orthoQHermite_continuous lam _).aestronglyMeasurable
                        fun x hx => orthoQHermite_abs_le hl _ (coarseCellSet_subset_Icc hl hJ₀ _ hx)).trans
                        (mul_le_mul_of_nonneg_left
                          (by exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hqs j))) 1)
                          hBq.le)
                _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
            exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul _)
        _ = ((box4 p).card : ℝ) * ((qHermiteConst lam) ^ 4 * ∏ j, ((p j : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (qHermiteConst lam) ^ 4 * ∏ j : Fin 4, ((p j : ℝ) + 1) ^ 2 := by
            have hc : ((box4 p).card : ℝ) = ∏ j : Fin 4, ((p j : ℝ) + 1) := by
              dsimp only [box4]; rw [Fintype.card_piFinset]; push_cast; exact Finset.prod_congr rfl fun j _ => by simp
            rw [hc, ← mul_assoc, mul_comm (∏ j, _), mul_assoc, ← Finset.prod_mul_distrib]
            congr 1; exact Finset.prod_congr rfl fun j _ => (sq _).symm
    calc |cK4.coeff p| * _ ≤ |cK4.coeff p| * ((qHermiteConst lam) ^ 4 * ∏ j, ((p j : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hbox (abs_nonneg _)
      _ = (qHermiteConst lam) ^ 4 * (|cK4.coeff p| * ∏ j, ((p j : ℝ) + 1) ^ 2) := by ring
  have hsum_tC_norm : ∀ α : Fin 6 → Fin J₀, Summable (fun p => ‖tCont α p‖) :=
    fun α => sixVar_tCont_summable_norm hl hJ₀ hτ0 hb h α m n
  have hsum_K12 : ∀ α : Fin 6 → Fin J₀, Summable (fun q : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
      ‖tK ![α 0, α 1, α 2, α 3] q.1 * tK ![α 0, α 4, α 5, α 3] q.2‖) := fun α => by
    simp_rw [norm_mul]
    exact (hsum_tK ![α 0, α 1, α 2, α 3]).mul_of_nonneg (hsum_tK ![α 0, α 4, α 5, α 3])
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hprod_sum : ∀ α : Fin 6 → Fin J₀,
      Summable (fun t : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × ((Fin 4 → ℕ) × (Fin 4 → ℕ)) =>
        tCont α t.1 * (tK ![α 0, α 1, α 2, α 3] t.2.1 * tK ![α 0, α 4, α 5, α 3] t.2.2)) := fun α => by
    have hp_norm : Summable (fun t : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × ((Fin 4 → ℕ) × (Fin 4 → ℕ)) =>
        ‖tCont α t.1 * (tK ![α 0, α 1, α 2, α 3] t.2.1 * tK ![α 0, α 4, α 5, α 3] t.2.2)‖) :=
      ((hsum_tC_norm α).mul_of_nonneg (hsum_K12 α) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
        fun _ => (norm_mul _ _).symm
    exact Summable.of_norm hp_norm
  have htermPM_eq : ∀ t : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × ((Fin 4 → ℕ) × (Fin 4 → ℕ)),
      16 * ∑ α : Fin 6 → Fin J₀, tCont α t.1 * (tK ![α 0, α 1, α 2, α 3] t.2.1 * tK ![α 0, α 4, α 5, α 3] t.2.2) =
      termPM t := by
    rintro ⟨⟨l, l'⟩, ⟨p₁, p₂⟩⟩
    dsimp only [tCont, tK, termPM]
    have h16 : ∀ (f : (Fin 6 → Fin J₀) → ℝ), 16 * ∑ α : Fin 6 → Fin J₀, f α = ∑ α : Fin 6 → Fin J₀, 16 * f α :=
      fun f => Finset.mul_sum _ _ _
    have hexp_α : ∀ α : Fin 6 → Fin J₀,
        16 * ((cG4.coeff l * cG4.coeff l' *
          ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ((∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j))) *
            ∏ k : Fin 6, sixVarContFactor hl hJ₀ τ b α r r' m n k) *
          ((cK4.coeff p₁ * ∑ qs₁ ∈ box4 p₁, (∏ j, chebToQHCoeff hl (p₁ j) (qs₁ j)) *
            ∏ j : Fin 4, cellProbAvg hl hJ₀ (![α 0, α 1, α 2, α 3] j) (orthoQHermite lam (qs₁ j))) *
           (cK4.coeff p₂ * ∑ qs₂ ∈ box4 p₂, (∏ j, chebToQHCoeff hl (p₂ j) (qs₂ j)) *
            ∏ j : Fin 4, cellProbAvg hl hJ₀ (![α 0, α 4, α 5, α 3] j) (orthoQHermite lam (qs₂ j))))) =
        ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs₁ ∈ box4 p₁, ∑ qs₂ ∈ box4 p₂,
          16 * ((cG4.coeff l * cG4.coeff l') * (((∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j))) *
            ∏ k : Fin 6, sixVarContFactor hl hJ₀ τ b α r r' m n k) *
            (cK4.coeff p₁ * ((∏ j, chebToQHCoeff hl (p₁ j) (qs₁ j)) * ∏ j : Fin 4, cellProbAvg hl hJ₀ (![α 0, α 1, α 2, α 3] j) (orthoQHermite lam (qs₁ j))) *
             (cK4.coeff p₂ * ((∏ j, chebToQHCoeff hl (p₂ j) (qs₂ j)) * ∏ j : Fin 4, cellProbAvg hl hJ₀ (![α 0, α 4, α 5, α 3] j) (orthoQHermite lam (qs₂ j)))))) := by
      intro α
      have hfactor : ∀ (cG : ℝ) (f1 : (Fin 4 → ℕ) → (Fin 4 → ℕ) → ℝ)
          (c1 : ℝ) (g1 : (Fin 4 → ℕ) → ℝ) (c2 : ℝ) (g2 : (Fin 4 → ℕ) → ℝ),
          16 * ((cG * ∑ r ∈ box4 l, ∑ r' ∈ box4 l', f1 r r') *
            ((c1 * ∑ qs₁ ∈ box4 p₁, g1 qs₁) * (c2 * ∑ qs₂ ∈ box4 p₂, g2 qs₂))) =
          ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs₁ ∈ box4 p₁, ∑ qs₂ ∈ box4 p₂,
            16 * (cG * f1 r r' * (c1 * g1 qs₁ * (c2 * g2 qs₂))) := by
        intro cG f1 c1 g1 c2 g2
        rw [Finset.mul_sum (s := box4 l), Finset.sum_mul (s := box4 l), Finset.mul_sum (s := box4 l)]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum (s := box4 l'), Finset.sum_mul (s := box4 l'), Finset.mul_sum (s := box4 l')]
        refine Finset.sum_congr rfl fun r' _ => ?_
        rw [Finset.mul_sum (s := box4 p₁), Finset.sum_mul (s := box4 p₁), Finset.mul_sum (s := box4 p₁), Finset.mul_sum (s := box4 p₁)]
        refine Finset.sum_congr rfl fun qs₁ _ => ?_
        rw [Finset.mul_sum (s := box4 p₂), Finset.mul_sum (s := box4 p₂), Finset.mul_sum (s := box4 p₂), Finset.mul_sum (s := box4 p₂)]
      exact hfactor _ _ _ _ _ _
    rw [h16]; simp_rw [hexp_α]
    have hpull_α : ∀ (f : (Fin 6 → Fin J₀) → (Fin 4 → ℕ) → (Fin 4 → ℕ) → (Fin 4 → ℕ) → (Fin 4 → ℕ) → ℝ),
        (∑ α : Fin 6 → Fin J₀, ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs₁ ∈ box4 p₁, ∑ qs₂ ∈ box4 p₂, f α r r' qs₁ qs₂) =
        ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs₁ ∈ box4 p₁, ∑ qs₂ ∈ box4 p₂, ∑ α : Fin 6 → Fin J₀, f α r r' qs₁ qs₂ := fun f => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun qs₁ _ => Finset.sum_comm
    rw [hpull_α, Finset.mul_sum (s := box4 l)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum (s := box4 l')]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.mul_sum (s := box4 p₁)]
    refine Finset.sum_congr rfl fun qs₁ _ => ?_
    rw [Finset.mul_sum (s := box4 p₂)]
    refine Finset.sum_congr rfl fun qs₂ _ => ?_
    let g6 (k : Fin 6) (β : Fin J₀) : ℝ :=
      match k with
      | 0 => (∑ p ∈ Finset.range (r 0 + r' 0 + 1), tripleQH hl (r 0) (r' 0) p * pmPairKernel hl hJ₀ τ b β p (m.val 0) (n.val 0)) *
               cellProbAvg hl hJ₀ β (orthoQHermite lam (qs₁ 0)) * cellProbAvg hl hJ₀ β (orthoQHermite lam (qs₂ 0))
      | 1 => pmCellCoeff hl hJ₀ τ b β (r 1) (m.val 1) * cellProbAvg hl hJ₀ β (orthoQHermite lam (qs₁ 1))
      | 2 => pmCellCoeff hl hJ₀ τ b β (r 2) (m.val 2) * cellProbAvg hl hJ₀ β (orthoQHermite lam (qs₁ 2))
      | 3 => (∑ p ∈ Finset.range (r 3 + r' 3 + 1), tripleQH hl (r 3) (r' 3) p * pmPairKernel hl hJ₀ τ b β p (m.val 3) (n.val 3)) *
               cellProbAvg hl hJ₀ β (orthoQHermite lam (qs₁ 3)) * cellProbAvg hl hJ₀ β (orthoQHermite lam (qs₂ 3))
      | 4 => pmCellCoeff hl hJ₀ τ b β (r' 1) (n.val 1) * cellProbAvg hl hJ₀ β (orthoQHermite lam (qs₂ 1))
      | 5 => pmCellCoeff hl hJ₀ τ b β (r' 2) (n.val 2) * cellProbAvg hl hJ₀ β (orthoQHermite lam (qs₂ 2))
    have hconst : ∀ α : Fin 6 → Fin J₀,
        16 * ((cG4.coeff l * cG4.coeff l') * ((∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
          ∏ k : Fin 6, sixVarContFactor hl hJ₀ τ b α r r' m n k) *
          (cK4.coeff p₁ * ((∏ j, chebToQHCoeff hl (p₁ j) (qs₁ j)) * ∏ j : Fin 4, cellProbAvg hl hJ₀ (![α 0, α 1, α 2, α 3] j) (orthoQHermite lam (qs₁ j))) *
           (cK4.coeff p₂ * ((∏ j, chebToQHCoeff hl (p₂ j) (qs₂ j)) * ∏ j : Fin 4, cellProbAvg hl hJ₀ (![α 0, α 4, α 5, α 3] j) (orthoQHermite lam (qs₂ j)))))) =
        ((16 * cG4.coeff l * cG4.coeff l' * cK4.coeff p₁ * cK4.coeff p₂) *
          ((∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
           (∏ i, chebToQHCoeff hl (p₁ i) (qs₁ i)) * (∏ j, chebToQHCoeff hl (p₂ j) (qs₂ j)))) *
          ∏ k : Fin 6, g6 k (α k) := fun α => by
      rw [Fin.prod_univ_six (f := fun k => sixVarContFactor hl hJ₀ τ b α r r' m n k),
          Fin.prod_univ_six (f := fun k => g6 k (α k)),
          Fin.prod_univ_four (f := fun j => cellProbAvg hl hJ₀ (![α 0, α 1, α 2, α 3] j) (orthoQHermite lam (qs₁ j))),
          Fin.prod_univ_four (f := fun j => cellProbAvg hl hJ₀ (![α 0, α 4, α 5, α 3] j) (orthoQHermite lam (qs₂ j)))]
      simp only [g6, sixVarContFactor, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    simp_rw [hconst, ← Finset.mul_sum]; rw [mul_assoc]; congr 2
    rw [← Fintype.prod_sum, Fin.prod_univ_six, Fin.prod_univ_four]
    have h0 : (∑ β : Fin J₀, g6 0 β) = pmB44Factor hl hJ₀ τ b r r' qs₁ qs₂ m n 0 := by
      dsimp only [g6, pmB44Factor]
      have hma : ∀ β : Fin J₀,
          (∑ p ∈ Finset.range (r 0 + r' 0 + 1), tripleQH hl (r 0) (r' 0) p * pmPairKernel hl hJ₀ τ b β p (m.val 0) (n.val 0)) *
            cellProbAvg hl hJ₀ β (orthoQHermite lam (qs₁ 0)) * cellProbAvg hl hJ₀ β (orthoQHermite lam (qs₂ 0)) =
          ∑ p ∈ Finset.range (r 0 + r' 0 + 1), tripleQH hl (r 0) (r' 0) p *
            (pmPairKernel hl hJ₀ τ b β p (m.val 0) (n.val 0) *
              cellProbAvg hl hJ₀ β (orthoQHermite lam (qs₁ 0)) * cellProbAvg hl hJ₀ β (orthoQHermite lam (qs₂ 0))) := fun β => by
        rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => by ring
      simp_rw [hma]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    have h3 : (∑ β : Fin J₀, g6 3 β) = pmB44Factor hl hJ₀ τ b r r' qs₁ qs₂ m n 3 := by
      dsimp only [g6, pmB44Factor]
      have hma : ∀ β : Fin J₀,
          (∑ p ∈ Finset.range (r 3 + r' 3 + 1), tripleQH hl (r 3) (r' 3) p * pmPairKernel hl hJ₀ τ b β p (m.val 3) (n.val 3)) *
            cellProbAvg hl hJ₀ β (orthoQHermite lam (qs₁ 3)) * cellProbAvg hl hJ₀ β (orthoQHermite lam (qs₂ 3)) =
          ∑ p ∈ Finset.range (r 3 + r' 3 + 1), tripleQH hl (r 3) (r' 3) p *
            (pmPairKernel hl hJ₀ τ b β p (m.val 3) (n.val 3) *
              cellProbAvg hl hJ₀ β (orthoQHermite lam (qs₁ 3)) * cellProbAvg hl hJ₀ β (orthoQHermite lam (qs₂ 3))) := fun β => by
        rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => by ring
      simp_rw [hma]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    rw [h0, h3]; dsimp only [g6, pmB44Factor]; ring
  refine ⟨((summable_sum fun α _ => hprod_sum α).mul_left 16).congr htermPM_eq, ?_⟩
  have hper_α : ∀ α : Fin 6 → Fin J₀,
      (nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 1, α 2, α 3] * nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 4, α 5, α 3]) *
      ((∑' p, tCont α p : ℝ) : ℂ) =
      ((∑' t : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × ((Fin 4 → ℕ) × (Fin 4 → ℕ)),
        tCont α t.1 * (tK ![α 0, α 1, α 2, α 3] t.2.1 * tK ![α 0, α 4, α 5, α 3] t.2.2) : ℝ) : ℂ) := by
    intro α
    have havg4 : ∀ β : Fin 4 → Fin J₀, nativeCumulantCellAvg hl hJ₀ 4 β = ((∑' p : Fin 4 → ℕ, tK β p : ℝ) : ℂ) := fun β => by
      have h1 := chebRep_cellAvg_eq_tsum hl cK4 hJ₀ β
      unfold nativeCumulantCellAvg
      rw [if_neg (by decide : (4 : ℕ) ≠ 0), ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      congr 1
    rw [havg4 ![α 0, α 1, α 2, α 3], havg4 ![α 0, α 4, α 5, α 3],
        ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [mul_comm, tsum_mul_tsum_of_summable_norm (hsum_tK ![α 0, α 1, α 2, α 3]) (hsum_tK ![α 0, α 4, α 5, α 3]),
        tsum_mul_tsum_of_summable_norm (hsum_tC_norm α) (hsum_K12 α)]
  simp_rw [hper_α, ← Complex.ofReal_sum, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
  congr 1
  rw [← Summable.tsum_finsetSum (fun α _ => hprod_sum α), ← tsum_mul_left]
  exact tsum_congr htermPM_eq

private lemma b44_hle_shared {lam : ℝ} (hl : 0 < lam) (s h : ℕ) {θ : ℝ} (hθ : 0 ≤ θ)
    (a1 a2 l1 l2 m1 n1 q1 q2 b1 b2 : ℕ)
    (ha1 : ((a1 : ℝ) + 1) ≤ (l1 : ℝ) + 1) (ha2 : ((a2 : ℝ) + 1) ≤ (l2 : ℝ) + 1)
    (hq1 : ((q1 : ℝ) + 1) ≤ (b1 : ℝ) + 1) (hq2 : ((q2 : ℝ) + 1) ≤ (b2 : ℝ) + 1)
    (hm1 : m1 < h + 1) (hn1 : n1 < h + 1) :
    |∑ p ∈ Finset.range (a1 + a2 + 1), tripleQH hl a1 a2 p * nativeSharedPairKernel hl θ p q1 q2 m1 n1| ≤
      4 * (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ s * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) *
        ((b1 : ℝ) + 1) ^ (s + 4) * ((b2 : ℝ) + 1) ^ (s + 4) := by
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ Finset.range (a1 + a2 + 1), |tripleQH hl a1 a2 p * nativeSharedPairKernel hl θ p q1 q2 m1 n1|
      ≤ ∑ _p ∈ Finset.range (a1 + a2 + 1),
          (qHermiteConst lam * ((l1 : ℝ) + 1) * (4 * (qHermiteConst lam) ^ 3 * ((h : ℝ) + 1) ^ s *
            (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) ^ (s + 4) * ((b1 : ℝ) + 1) ^ (s + 4) * ((b2 : ℝ) + 1) ^ (s + 4))) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [abs_mul]
        have htr := (tripleQH_abs_le hl a1 a2 p).trans (mul_le_mul_of_nonneg_left ha1 hBq.le)
        have hsch := (nativeSharedPairKernel_weighted_schur hl s h p q1 q2 hθ).1 ⟨m1, hm1⟩
        have h1 := Finset.single_le_sum (f := fun k : Fin (h + 1) =>
            (((m1 : ℝ) + 1) ^ s / ((k.val : ℝ) + 1) ^ s) * ‖(nativeSharedPairKernel hl θ p q1 q2 m1 k.val : ℂ)‖)
          (fun _ _ => by positivity) (Finset.mem_univ ⟨n1, hn1⟩)
        have hker : |nativeSharedPairKernel hl θ p q1 q2 m1 n1| ≤
            4 * (qHermiteConst lam) ^ 3 * ((h : ℝ) + 1) ^ s * ((p : ℝ) + 1) ^ (s + 4) * ((q1 : ℝ) + 1) ^ (s + 4) * ((q2 : ℝ) + 1) ^ (s + 3) := by
          have h1' : (((m1 : ℝ) + 1) ^ s / ((n1 : ℝ) + 1) ^ s) * |nativeSharedPairKernel hl θ p q1 q2 m1 n1| ≤
              4 * (qHermiteConst lam) ^ 3 * ((p : ℝ) + 1) ^ (s + 4) * ((q1 : ℝ) + 1) ^ (s + 4) * ((q2 : ℝ) + 1) ^ (s + 3) := by
            simpa only [Complex.norm_real, Real.norm_eq_abs] using h1.trans hsch
          have hge1 : (1 : ℝ) ≤ ((m1 : ℝ) + 1) ^ s := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m1])
          have hnle : ((n1 : ℝ) + 1) ^ s ≤ ((h : ℝ) + 1) ^ s := pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp hn1) 1) s
          have hposn : 0 < ((n1 : ℝ) + 1) ^ s := by positivity
          calc |nativeSharedPairKernel hl θ p q1 q2 m1 n1|
              ≤ ((m1 : ℝ) + 1) ^ s * |nativeSharedPairKernel hl θ p q1 q2 m1 n1| := le_mul_of_one_le_left (abs_nonneg _) hge1
            _ = ((n1 : ℝ) + 1) ^ s * ((((m1 : ℝ) + 1) ^ s / ((n1 : ℝ) + 1) ^ s) * |nativeSharedPairKernel hl θ p q1 q2 m1 n1|) := by field_simp [hposn.ne']
            _ ≤ ((h : ℝ) + 1) ^ s * _ := mul_le_mul hnle h1' (by positivity) (by positivity)
            _ = _ := by ring
        have hpl : ((p : ℝ) + 1) ≤ ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) := by
          have : (p : ℝ) ≤ (a1 : ℝ) + (a2 : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          nlinarith [Nat.cast_nonneg (α := ℝ) a1, Nat.cast_nonneg (α := ℝ) a2]
        have hq2' : ((q2 : ℝ) + 1) ^ (s + 3) ≤ ((b2 : ℝ) + 1) ^ (s + 4) :=
          (pow_le_pow_left₀ (by positivity) hq2 (s + 3)).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) b2]) (by omega))
        exact mul_le_mul htr (hker.trans (by gcongr)) (abs_nonneg _) (by positivity)
    _ = ((a1 + a2 + 1 : ℕ) : ℝ) * _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) * _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a1, Nat.cast_nonneg (α := ℝ) a2]
    _ = _ := by
        rw [mul_pow, show s + 6 = (s + 4) + 2 by omega, show s + 5 = (s + 4) + 1 by omega, pow_add, pow_add]
        generalize ((l1 : ℝ) + 1) = x1; generalize ((l2 : ℝ) + 1) = x2
        generalize ((b1 : ℝ) + 1) ^ (s + 4) = y1; generalize ((b2 : ℝ) + 1) ^ (s + 4) = y2
        generalize ((h : ℝ) + 1) ^ s = hs; generalize qHermiteConst lam = B
        ring

set_option maxHeartbeats 800000 in
private lemma b44_termNat_summable {lam : ℝ} (hl : 0 < lam) (s h : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (m n : HeadIdx4 h) :
    let cG4 := nativeG4_chebRep hl
    let cK4 := nativeQCumulant_chebRep hl 4
    let box4 (q : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
    Summable fun t : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × ((Fin 4 → ℕ) × (Fin 4 → ℕ)) =>
      (16 * cG4.coeff t.1.1 * cG4.coeff t.1.2 * cK4.coeff t.2.1 * cK4.coeff t.2.2) *
        ∑ r ∈ box4 t.1.1, ∑ r' ∈ box4 t.1.2, ∑ qs₁ ∈ box4 t.2.1, ∑ qs₂ ∈ box4 t.2.2,
          (∏ i, chebToQHCoeff hl (t.1.1 i) (r i)) * (∏ j, chebToQHCoeff hl (t.1.2 j) (r' j)) *
          (∏ i, chebToQHCoeff hl (t.2.1 i) (qs₁ i)) * (∏ j, chebToQHCoeff hl (t.2.2 j) (qs₂ j)) *
          ∏ i : Fin 4, nativeB44Factor hl θ r r' qs₁ qs₂ m n i := by
  intro cG4 cK4 box4
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let P_deg : ℕ := s + 8
  have hsumG : Summable (fun l : Fin 4 → ℕ => |cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg) :=
    chebRep_summable_poly hl cG4 P_deg
  have hsumK : Summable (fun p : Fin 4 → ℕ => |cK4.coeff p| * ∏ i : Fin 4, ((p i : ℝ) + 1) ^ P_deg) :=
    chebRep_summable_poly hl cK4 P_deg
  let g2 (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    (|cG4.coeff q.1| * ∏ i : Fin 4, ((q.1 i : ℝ) + 1) ^ P_deg) *
    (|cG4.coeff q.2| * ∏ j : Fin 4, ((q.2 j : ℝ) + 1) ^ P_deg)
  let k2 (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    (|cK4.coeff q.1| * ∏ i : Fin 4, ((q.1 i : ℝ) + 1) ^ P_deg) *
    (|cK4.coeff q.2| * ∏ j : Fin 4, ((q.2 j : ℝ) + 1) ^ P_deg)
  have hsumG2 : Summable g2 := hsumG.mul_of_nonneg hsumG (fun _ => by positivity) (fun _ => by positivity)
  have hsumK2 : Summable k2 := hsumK.mul_of_nonneg hsumK (fun _ => by positivity) (fun _ => by positivity)
  let maj4 (t : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × ((Fin 4 → ℕ) × (Fin 4 → ℕ))) : ℝ := g2 t.1 * k2 t.2
  have hsum_maj4 : Summable maj4 := hsumG2.mul_of_nonneg hsumK2 (fun _ => by dsimp only [g2]; positivity) (fun _ => by dsimp only [k2]; positivity)
  have hlt : ∀ (idx : HeadIdx4 h) (i : Fin 4), idx.val i < h + 1 := fun idx i =>
    Nat.lt_succ_iff.mpr ((Finset.single_le_sum (f := fun k => idx.val k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property))
  have hhm : ∀ (idx : HeadIdx4 h) (i : Fin 4), ((idx.val i : ℝ) + 1) ≤ (h : ℝ) + 1 := fun idx i => by
    exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (hlt idx i)) 1
  have hle_single : ∀ (a1 m1 q1 : ℕ), ((m1 : ℝ) + 1) ≤ (h : ℝ) + 1 →
      |native1DCoeff hl θ a1 m1 q1| ≤ 2 * qHermiteConst lam * ((a1 : ℝ) + 1) ^ (s + 2) * ((q1 : ℝ) + 1) ^ s := by
    intro a1 m1 q1 hm1
    have h1 := native1DCoeff_weighted_l1_le hl s h a1 q1 hθ
    have hmem : m1 ∈ Finset.range (h + 1) := Finset.mem_range.mpr (by
      have : (m1 : ℝ) ≤ (h : ℝ) := by linarith
      exact_mod_cast Nat.lt_succ_iff.mpr (by exact_mod_cast this))
    have h2 := Finset.single_le_sum (f := fun k : ℕ => ((k : ℝ) + 1) ^ s * |native1DCoeff hl θ a1 k q1|) (fun _ _ => by positivity) hmem
    exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m1]))).trans (h2.trans h1)
  have hle_shared := b44_hle_shared hl s h hθ
  refine Summable.of_norm_bounded (hsum_maj4.mul_left (16 * (4 * (qHermiteConst lam) ^ 4) ^ 2 * (4 * (qHermiteConst lam) ^ 2) ^ 2 * ((h : ℝ) + 1) ^ (4 * s))) ?_
  rintro ⟨⟨l, l'⟩, ⟨p₁, p₂⟩⟩
  rw [Real.norm_eq_abs]; dsimp only [maj4, g2, k2]
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  have hbox_nat : |∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs₁ ∈ box4 p₁, ∑ qs₂ ∈ box4 p₂,
        (∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
        (∏ i, chebToQHCoeff hl (p₁ i) (qs₁ i)) * (∏ j, chebToQHCoeff hl (p₂ j) (qs₂ j)) *
        ∏ i, nativeB44Factor hl θ r r' qs₁ qs₂ m n i| ≤
      (4 * (qHermiteConst lam) ^ 4) ^ 2 * (4 * (qHermiteConst lam) ^ 2) ^ 2 * ((h : ℝ) + 1) ^ (4 * s) *
        (∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ P_deg) *
        (∏ i : Fin 4, ((p₁ i : ℝ) + 1) ^ P_deg) * (∏ j : Fin 4, ((p₂ j : ℝ) + 1) ^ P_deg) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r ∈ box4 l, |∑ r' ∈ box4 l', ∑ qs₁ ∈ box4 p₁, ∑ qs₂ ∈ box4 p₂, _|
        ≤ ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs₁ ∈ box4 p₁, ∑ qs₂ ∈ box4 p₂,
            |(∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
             (∏ i, chebToQHCoeff hl (p₁ i) (qs₁ i)) * (∏ j, chebToQHCoeff hl (p₂ j) (qs₂ j)) *
             ∏ i, nativeB44Factor hl θ r r' qs₁ qs₂ m n i| :=
          Finset.sum_le_sum fun _ _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ _r ∈ box4 l, ∑ _r' ∈ box4 l', ∑ _qs₁ ∈ box4 p₁, ∑ _qs₂ ∈ box4 p₂,
            ((4 * (qHermiteConst lam) ^ 4) ^ 2 * (4 * (qHermiteConst lam) ^ 2) ^ 2 * ((h : ℝ) + 1) ^ (4 * s) *
              (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
              (∏ i : Fin 4, ((p₁ i : ℝ) + 1) ^ (s + 4)) * (∏ j : Fin 4, ((p₂ j : ℝ) + 1) ^ (s + 4))) := by
          refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' =>
            Finset.sum_le_sum fun qs₁ hqs₁ => Finset.sum_le_sum fun qs₂ hqs₂ => ?_
          have hrl : ∀ i : Fin 4, ((r i : ℝ) + 1) ≤ (l i : ℝ) + 1 := fun i => by exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr i))) 1
          have hr'l : ∀ j : Fin 4, ((r' j : ℝ) + 1) ≤ (l' j : ℝ) + 1 := fun j => by exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr' j))) 1
          have hq1 : ∀ i : Fin 4, ((qs₁ i : ℝ) + 1) ≤ (p₁ i : ℝ) + 1 := fun i => by exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hqs₁ i))) 1
          have hq2 : ∀ j : Fin 4, ((qs₂ j : ℝ) + 1) ≤ (p₂ j : ℝ) + 1 := fun j => by exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hqs₂ j))) 1
          rw [abs_mul, abs_mul, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod, Finset.abs_prod, Finset.abs_prod]
          have hc1 : (∏ i, |chebToQHCoeff hl (l i) (r i)|) ≤ 1 := Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (l i) (r i)
          have hc2 : (∏ j, |chebToQHCoeff hl (l' j) (r' j)|) ≤ 1 := Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => chebToQHCoeff_abs_le_one hl (l' j) (r' j)
          have hc3 : (∏ i, |chebToQHCoeff hl (p₁ i) (qs₁ i)|) ≤ 1 := Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (p₁ i) (qs₁ i)
          have hc4 : (∏ j, |chebToQHCoeff hl (p₂ j) (qs₂ j)|) ≤ 1 := Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => chebToQHCoeff_abs_le_one hl (p₂ j) (qs₂ j)
          have hc14 : (∏ i, |chebToQHCoeff hl (l i) (r i)|) * (∏ j, |chebToQHCoeff hl (l' j) (r' j)|) *
              (∏ i, |chebToQHCoeff hl (p₁ i) (qs₁ i)|) * (∏ j, |chebToQHCoeff hl (p₂ j) (qs₂ j)|) ≤ 1 :=
            mul_le_one₀ (mul_le_one₀ (mul_le_one₀ hc1 (by positivity) hc2) (by positivity) hc3) (by positivity) hc4
          refine (mul_le_of_le_one_left (abs_nonneg _) hc14).trans ?_
          rw [Fin.prod_univ_four, abs_mul, abs_mul, abs_mul]
          dsimp only [nativeB44Factor]
          rw [abs_mul, abs_mul, Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_four]
          have h0 := hle_shared (r 0) (r' 0) (l 0) (l' 0) (m.val 0) (n.val 0) (qs₁ 0) (qs₂ 0) (p₁ 0) (p₂ 0) (hrl 0) (hr'l 0) (hq1 0) (hq2 0) (hlt m 0) (hlt n 0)
          have h3 := hle_shared (r 3) (r' 3) (l 3) (l' 3) (m.val 3) (n.val 3) (qs₁ 3) (qs₂ 3) (p₁ 3) (p₂ 3) (hrl 3) (hr'l 3) (hq1 3) (hq2 3) (hlt m 3) (hlt n 3)
          have h1a : |native1DCoeff hl θ (r 1) (m.val 1) (qs₁ 1)| ≤ 2 * qHermiteConst lam * ((l 1 : ℝ) + 1) ^ (s + 6) * ((p₁ 1 : ℝ) + 1) ^ (s + 4) :=
            (hle_single (r 1) (m.val 1) (qs₁ 1) (hhm m 1)).trans (by
              have := (pow_le_pow_left₀ (by positivity) (hrl 1) (s + 2)).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l 1)]) (by omega : s + 2 ≤ s + 6))
              have := (pow_le_pow_left₀ (by positivity) (hq1 1) s).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (p₁ 1)]) (by omega : s ≤ s + 4))
              gcongr)
          have h1b : |native1DCoeff hl θ (r' 1) (n.val 1) (qs₂ 1)| ≤ 2 * qHermiteConst lam * ((l' 1 : ℝ) + 1) ^ (s + 5) * ((p₂ 1 : ℝ) + 1) ^ (s + 4) :=
            (hle_single (r' 1) (n.val 1) (qs₂ 1) (hhm n 1)).trans (by
              have := (pow_le_pow_left₀ (by positivity) (hr'l 1) (s + 2)).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l' 1)]) (by omega : s + 2 ≤ s + 5))
              have := (pow_le_pow_left₀ (by positivity) (hq2 1) s).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (p₂ 1)]) (by omega : s ≤ s + 4))
              gcongr)
          have h2a : |native1DCoeff hl θ (r 2) (m.val 2) (qs₁ 2)| ≤ 2 * qHermiteConst lam * ((l 2 : ℝ) + 1) ^ (s + 6) * ((p₁ 2 : ℝ) + 1) ^ (s + 4) :=
            (hle_single (r 2) (m.val 2) (qs₁ 2) (hhm m 2)).trans (by
              have := (pow_le_pow_left₀ (by positivity) (hrl 2) (s + 2)).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l 2)]) (by omega : s + 2 ≤ s + 6))
              have := (pow_le_pow_left₀ (by positivity) (hq1 2) s).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (p₁ 2)]) (by omega : s ≤ s + 4))
              gcongr)
          have h2b : |native1DCoeff hl θ (r' 2) (n.val 2) (qs₂ 2)| ≤ 2 * qHermiteConst lam * ((l' 2 : ℝ) + 1) ^ (s + 5) * ((p₂ 2 : ℝ) + 1) ^ (s + 4) :=
            (hle_single (r' 2) (n.val 2) (qs₂ 2) (hhm n 2)).trans (by
              have := (pow_le_pow_left₀ (by positivity) (hr'l 2) (s + 2)).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l' 2)]) (by omega : s + 2 ≤ s + 5))
              have := (pow_le_pow_left₀ (by positivity) (hq2 2) s).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (p₂ 2)]) (by omega : s ≤ s + 4))
              gcongr)
          have h1s : ((h : ℝ) + 1) ^ s * ((h : ℝ) + 1) ^ s ≤ ((h : ℝ) + 1) ^ (4 * s) := by
            rw [← pow_add]; exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) h]) (by omega)
          have hre : (4 * (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ s * ((l 0 : ℝ) + 1) ^ (s + 6) * ((l' 0 : ℝ) + 1) ^ (s + 5) * ((p₁ 0 : ℝ) + 1) ^ (s + 4) * ((p₂ 0 : ℝ) + 1) ^ (s + 4)) *
                ((2 * qHermiteConst lam * ((l 1 : ℝ) + 1) ^ (s + 6) * ((p₁ 1 : ℝ) + 1) ^ (s + 4)) *
                 (2 * qHermiteConst lam * ((l' 1 : ℝ) + 1) ^ (s + 5) * ((p₂ 1 : ℝ) + 1) ^ (s + 4))) *
                ((2 * qHermiteConst lam * ((l 2 : ℝ) + 1) ^ (s + 6) * ((p₁ 2 : ℝ) + 1) ^ (s + 4)) *
                 (2 * qHermiteConst lam * ((l' 2 : ℝ) + 1) ^ (s + 5) * ((p₂ 2 : ℝ) + 1) ^ (s + 4))) *
                (4 * (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ s * ((l 3 : ℝ) + 1) ^ (s + 6) * ((l' 3 : ℝ) + 1) ^ (s + 5) * ((p₁ 3 : ℝ) + 1) ^ (s + 4) * ((p₂ 3 : ℝ) + 1) ^ (s + 4)) =
              (4 * (qHermiteConst lam) ^ 4) ^ 2 * (4 * (qHermiteConst lam) ^ 2) ^ 2 * (((h : ℝ) + 1) ^ s * ((h : ℝ) + 1) ^ s) *
                (((l 0 : ℝ) + 1) ^ (s + 6) * ((l 1 : ℝ) + 1) ^ (s + 6) * ((l 2 : ℝ) + 1) ^ (s + 6) * ((l 3 : ℝ) + 1) ^ (s + 6)) *
                (((l' 0 : ℝ) + 1) ^ (s + 5) * ((l' 1 : ℝ) + 1) ^ (s + 5) * ((l' 2 : ℝ) + 1) ^ (s + 5) * ((l' 3 : ℝ) + 1) ^ (s + 5)) *
                (((p₁ 0 : ℝ) + 1) ^ (s + 4) * ((p₁ 1 : ℝ) + 1) ^ (s + 4) * ((p₁ 2 : ℝ) + 1) ^ (s + 4) * ((p₁ 3 : ℝ) + 1) ^ (s + 4)) *
                (((p₂ 0 : ℝ) + 1) ^ (s + 4) * ((p₂ 1 : ℝ) + 1) ^ (s + 4) * ((p₂ 2 : ℝ) + 1) ^ (s + 4) * ((p₂ 3 : ℝ) + 1) ^ (s + 4)) := by
            generalize ((l 0 : ℝ) + 1) ^ (s + 6) = x0; generalize ((l 1 : ℝ) + 1) ^ (s + 6) = x1
            generalize ((l 2 : ℝ) + 1) ^ (s + 6) = x2; generalize ((l 3 : ℝ) + 1) ^ (s + 6) = x3
            generalize ((l' 0 : ℝ) + 1) ^ (s + 5) = y0; generalize ((l' 1 : ℝ) + 1) ^ (s + 5) = y1
            generalize ((l' 2 : ℝ) + 1) ^ (s + 5) = y2; generalize ((l' 3 : ℝ) + 1) ^ (s + 5) = y3
            generalize ((p₁ 0 : ℝ) + 1) ^ (s + 4) = z0; generalize ((p₁ 1 : ℝ) + 1) ^ (s + 4) = z1
            generalize ((p₁ 2 : ℝ) + 1) ^ (s + 4) = z2; generalize ((p₁ 3 : ℝ) + 1) ^ (s + 4) = z3
            generalize ((p₂ 0 : ℝ) + 1) ^ (s + 4) = w0; generalize ((p₂ 1 : ℝ) + 1) ^ (s + 4) = w1
            generalize ((p₂ 2 : ℝ) + 1) ^ (s + 4) = w2; generalize ((p₂ 3 : ℝ) + 1) ^ (s + 4) = w3
            generalize ((h : ℝ) + 1) ^ s = hs; generalize qHermiteConst lam = B; ring
          calc _ ≤ (4 * (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ s * ((l 0 : ℝ) + 1) ^ (s + 6) * ((l' 0 : ℝ) + 1) ^ (s + 5) * ((p₁ 0 : ℝ) + 1) ^ (s + 4) * ((p₂ 0 : ℝ) + 1) ^ (s + 4)) *
                  ((2 * qHermiteConst lam * ((l 1 : ℝ) + 1) ^ (s + 6) * ((p₁ 1 : ℝ) + 1) ^ (s + 4)) *
                   (2 * qHermiteConst lam * ((l' 1 : ℝ) + 1) ^ (s + 5) * ((p₂ 1 : ℝ) + 1) ^ (s + 4))) *
                  ((2 * qHermiteConst lam * ((l 2 : ℝ) + 1) ^ (s + 6) * ((p₁ 2 : ℝ) + 1) ^ (s + 4)) *
                   (2 * qHermiteConst lam * ((l' 2 : ℝ) + 1) ^ (s + 5) * ((p₂ 2 : ℝ) + 1) ^ (s + 4))) *
                  (4 * (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ s * ((l 3 : ℝ) + 1) ^ (s + 6) * ((l' 3 : ℝ) + 1) ^ (s + 5) * ((p₁ 3 : ℝ) + 1) ^ (s + 4) * ((p₂ 3 : ℝ) + 1) ^ (s + 4)) :=
                mul4_le_mul4 h0 (abs_nonneg _)
                  (mul_le_mul h1a h1b (abs_nonneg _) (by positivity)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                  (mul_le_mul h2a h2b (abs_nonneg _) (by positivity)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                  h3 (abs_nonneg _)
            _ = _ := hre
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h1s (by positivity)) (by positivity)) (by positivity)) (by positivity)) (by positivity)
      _ = ((box4 l).card : ℝ) * ((box4 l').card : ℝ) * ((box4 p₁).card : ℝ) * ((box4 p₂).card : ℝ) *
            ((4 * (qHermiteConst lam) ^ 4) ^ 2 * (4 * (qHermiteConst lam) ^ 2) ^ 2 * ((h : ℝ) + 1) ^ (4 * s) *
              (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
              (∏ i : Fin 4, ((p₁ i : ℝ) + 1) ^ (s + 4)) * (∏ j : Fin 4, ((p₂ j : ℝ) + 1) ^ (s + 4))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          generalize ((box4 l).card : ℝ) = cl; generalize ((box4 l').card : ℝ) = cl'
          generalize ((box4 p₁).card : ℝ) = cp1; generalize ((box4 p₂).card : ℝ) = cp2
          generalize ((4 * (qHermiteConst lam) ^ 4) ^ 2 * (4 * (qHermiteConst lam) ^ 2) ^ 2 * ((h : ℝ) + 1) ^ (4 * s) *
            (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
            (∏ i : Fin 4, ((p₁ i : ℝ) + 1) ^ (s + 4)) * (∏ j : Fin 4, ((p₂ j : ℝ) + 1) ^ (s + 4))) = K; ring
      _ ≤ _ := by
          have hc4 : ∀ q : Fin 4 → ℕ, ((box4 q).card : ℝ) = ∏ i : Fin 4, ((q i : ℝ) + 1) := fun q => by
            dsimp only [box4]; rw [Fintype.card_piFinset]; push_cast; exact Finset.prod_congr rfl fun i _ => by simp
          rw [hc4 l, hc4 l', hc4 p₁, hc4 p₂]
          have hpow : ∀ (q : Fin 4 → ℕ) (a : ℕ), a + 1 ≤ P_deg →
              (∏ i : Fin 4, ((q i : ℝ) + 1)) * (∏ i : Fin 4, ((q i : ℝ) + 1) ^ a) ≤ ∏ i : Fin 4, ((q i : ℝ) + 1) ^ P_deg := fun q a ha => by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => by
              rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (q i)]) ha
          have hl1 := hpow l (s + 6) (by dsimp only [P_deg]; omega)
          have hl2 := hpow l' (s + 5) (by dsimp only [P_deg]; omega)
          have hp1' := hpow p₁ (s + 4) (by dsimp only [P_deg]; omega)
          have hp2' := hpow p₂ (s + 4) (by dsimp only [P_deg]; omega)
          calc _ = (4 * (qHermiteConst lam) ^ 4) ^ 2 * (4 * (qHermiteConst lam) ^ 2) ^ 2 * ((h : ℝ) + 1) ^ (4 * s) *
                    ((∏ i, ((l i : ℝ) + 1)) * (∏ i, ((l i : ℝ) + 1) ^ (s + 6))) *
                    ((∏ j, ((l' j : ℝ) + 1)) * (∏ j, ((l' j : ℝ) + 1) ^ (s + 5))) *
                    ((∏ i, ((p₁ i : ℝ) + 1)) * (∏ i, ((p₁ i : ℝ) + 1) ^ (s + 4))) *
                    ((∏ j, ((p₂ j : ℝ) + 1)) * (∏ j, ((p₂ j : ℝ) + 1) ^ (s + 4))) := by
                  generalize (∏ i : Fin 4, ((l i : ℝ) + 1)) = a1; generalize (∏ j : Fin 4, ((l' j : ℝ) + 1)) = a2
                  generalize (∏ i : Fin 4, ((p₁ i : ℝ) + 1)) = a3; generalize (∏ j : Fin 4, ((p₂ j : ℝ) + 1)) = a4
                  generalize (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) = b1; generalize (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) = b2
                  generalize (∏ i : Fin 4, ((p₁ i : ℝ) + 1) ^ (s + 4)) = b3; generalize (∏ j : Fin 4, ((p₂ j : ℝ) + 1) ^ (s + 4)) = b4
                  generalize ((4 * (qHermiteConst lam) ^ 4) ^ 2 * (4 * (qHermiteConst lam) ^ 2) ^ 2 * ((h : ℝ) + 1) ^ (4 * s)) = C0; ring
            _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hl1 (by positivity))
                  hl2 (by positivity) (by positivity)) hp1' (by positivity) (by positivity)) hp2' (by positivity) (by positivity)
  calc _ ≤ (16 * |cG4.coeff l| * |cG4.coeff l'| * |cK4.coeff p₁| * |cK4.coeff p₂|) * _ := mul_le_mul_of_nonneg_left hbox_nat (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
/-- **Zero-`h`-Loss, Zero-`J₀`-Loss `H^s → H^s` Comparison of `M6_k44` vs `nativeMatB44` (Kill Criterion #4):**
retains shared old endpoints `(α 0, α 3)` BEFORE applying `P_θ`, using `pmPairKernel_dot2_sub_native_weighted_schur`
against `nativeSharedPairKernel`. -/
theorem sixTerms_B_k4k4_sub_native_hs_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_B44 : ℝ, 0 < C_B44 ∧ ∀ {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 → ∀ (h : ℕ) (ξ : HeadIdx4 h → ℂ),
        let M6_k44 (m n : HeadIdx4 h) : ℂ :=
          16 * ∑ α : Fin 6 → Fin J₀,
            (nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 1, α 2, α 3] *
             nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 4, α 5, α 3]) *
            ((∑ a : Fin 6 → Fin J,
                fullDressedBasis4 lam m.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1))
                  (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
                fullDressedBasis4 lam n.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 4))
                  (newCellRep hl hJ (a 5)) (newCellRep hl hJ (a 3)) *
                ∏ k : Fin 6, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ)
        hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (M6_k44 m n - (nativeMatB44 hl h (τ * b) m n : ℂ)) * ξ n) ≤
          C_B44 * ((τ * b) ^ (-(4 * s + 19 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) +
                   ((h : ℝ) + 1) ^ (4 * s + 34) * coarseMeshDiam hl hJ) * hsNorm s ξ := by
  obtain ⟨K_6d, hK6d_pos, hdisc⟩ := sixVar_disc_sub_cont_entry_le hl
  obtain ⟨Cd2, hCd2_pos, hpmPair2⟩ := pmPairKernel_dot2_weighted_schur hl s
  obtain ⟨Cp3, hCp3_pos, hpmPair2Sub⟩ := pmPairKernel_dot2_sub_native_weighted_schur hl s
  obtain ⟨Cc1s, hCc1s_pos, hpmCell_s⟩ := pmCellCoeff_dot1_weighted_l1_le hl s
  obtain ⟨Cc10, hCc10_pos, hpmCell_0⟩ := pmCellCoeff_dot1_weighted_l1_le hl 0
  obtain ⟨C2s, hC2s_pos, hpmCellSub_s⟩ := pmCellCoeff_native_dot_sub_le hl s
  obtain ⟨C20, hC20_pos, hpmCellSub_0⟩ := pmCellCoeff_native_dot_sub_le hl 0
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hR : 1 < chebR lam := chebR_gt_one hl
  let cG4 := nativeG4_chebRep hl
  let cK4 := nativeQCumulant_chebRep hl 4
  let P_deg : ℕ := s + 8
  have hsumG : Summable (fun l : Fin 4 → ℕ => |cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg) :=
    chebRep_summable_poly hl cG4 P_deg
  have hsumK : Summable (fun p : Fin 4 → ℕ => |cK4.coeff p| * ∏ i : Fin 4, ((p i : ℝ) + 1) ^ P_deg) :=
    chebRep_summable_poly hl cK4 P_deg
  let S_G : ℝ := ∑' l : Fin 4 → ℕ, |cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg
  let S_K : ℝ := ∑' p : Fin 4 → ℕ, |cK4.coeff p| * ∏ i : Fin 4, ((p i : ℝ) + 1) ^ P_deg
  have hSG_nn : 0 ≤ S_G := tsum_nonneg fun _ => by positivity
  have hSK_nn : 0 ≤ S_K := tsum_nonneg fun _ => by positivity
  let C_w1 : ℝ := max (quantileWidthConst hl) 1 + 1
  have hCw1_pos : 0 < C_w1 := by dsimp only [C_w1]; positivity
  let M_pair : ℝ := max (Cd2 * qHermiteConst lam) (4 * (qHermiteConst lam) ^ 4)
  let D_pair : ℝ := Cp3 * qHermiteConst lam
  let M_rk1 : ℝ := (Cc1s + 2 * qHermiteConst lam) * (Cc10 + 2 * qHermiteConst lam)
  let D_rk1 : ℝ := C_w1 * (C2s * (Cc10 + 2 * qHermiteConst lam) + (Cc1s + 2 * qHermiteConst lam) * C20)
  let C_env : ℝ := 16 * (2 * D_pair * M_pair * M_rk1 ^ 2 + 2 * M_pair ^ 2 * D_rk1 * M_rk1)
  have hMpair_pos : 0 < M_pair := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hDpair_pos : 0 < D_pair := by dsimp only [D_pair]; positivity
  have hMrk1_pos : 0 < M_rk1 := by dsimp only [M_rk1]; positivity
  have hDrk1_pos : 0 < D_rk1 := by dsimp only [D_rk1]; positivity
  have hCenv_pos : 0 < C_env := by dsimp only [C_env]; positivity
  have hcK4_nn : 0 ≤ cK4.norm := cK4.norm_nonneg (by linarith)
  let K_fast : ℝ := 16 * cK4.norm ^ 2 * K_6d
  let K_slow : ℝ := C_env * S_G ^ 2 * S_K ^ 2
  have hKfast_nn : 0 ≤ K_fast := by dsimp only [K_fast]; positivity
  have hKslow_nn : 0 ≤ K_slow := by dsimp only [K_slow]; positivity
  let C_B44 : ℝ := K_slow + K_fast + 1
  refine ⟨C_B44, by dsimp only [C_B44]; positivity, fun {J₀ J} hJ₀ hJ {τ b} hτ hb hθ1 h ξ => ?_⟩
  intro M6_k44
  let θ : ℝ := τ * b
  have hτ0 : 0 ≤ τ := by linarith
  have hθpos : 0 < θ := mul_pos (zero_lt_one.trans_le hτ) hb
  have hJ₀pos : (0 : ℝ) < J₀ := Nat.cast_pos.mpr hJ₀
  have hJ₀ne : (J₀ : ℝ) ≠ 0 := hJ₀pos.ne'
  let box4 (q : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
  let tCont (α : Fin 6 → Fin J₀) (m n : HeadIdx4 h) (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    cG4.coeff p.1 * cG4.coeff p.2 *
      ∑ r ∈ box4 p.1, ∑ r' ∈ box4 p.2,
        (∏ i : Fin 4, chebToQHCoeff hl (p.1 i) (r i)) *
        (∏ j : Fin 4, chebToQHCoeff hl (p.2 j) (r' j)) *
        ∏ k : Fin 6, sixVarContFactor hl hJ₀ τ b α r r' m n k
  let M6_cont (m n : HeadIdx4 h) : ℂ :=
    16 * ∑ α : Fin 6 → Fin J₀,
      (nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 1, α 2, α 3] *
       nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 4, α 5, α 3]) *
      ((∑' p, tCont α m n p : ℝ) : ℂ)
  -- Step 1: Fine-grid discretization error `M6_k44 - M6_cont`:
  have hdisc_entry : ∀ m n : HeadIdx4 h,
      ‖M6_k44 m n - M6_cont m n‖ ≤ K_fast * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ := by
    intro m n
    dsimp only [M6_k44, M6_cont]
    rw [← mul_sub, norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num, ← Finset.sum_sub_distrib]
    have hcard6 : (Fintype.card (Fin 6 → Fin J₀) : ℝ) = (J₀ : ℝ) ^ 6 := by simp
    calc 16 * ‖∑ α : Fin 6 → Fin J₀, _‖
        ≤ 16 * ∑ α : Fin 6 → Fin J₀, ‖(nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 1, α 2, α 3] *
            nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 4, α 5, α 3]) * _ - _‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
      _ ≤ 16 * ∑ _α : Fin 6 → Fin J₀, (cK4.norm ^ 2 *
            (K_6d * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 6)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => ?_) (by norm_num)
          rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 := nativeCumulantCellAvg_norm_le hl hJ₀ (by decide : 1 ≤ 4) ![α 0, α 1, α 2, α 3]
          have h2 := nativeCumulantCellAvg_norm_le hl hJ₀ (by decide : 1 ≤ 4) ![α 0, α 4, α 5, α 3]
          have h12 : ‖nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 1, α 2, α 3]‖ *
              ‖nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 4, α 5, α 3]‖ ≤ cK4.norm ^ 2 := by
            rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) hcK4_nn
          exact mul_le_mul h12 (hdisc hJ₀ hJ hτ0 hb h α m n).2 (abs_nonneg _) (sq_nonneg _)
      _ = 16 * ((J₀ : ℝ) ^ 6 * (cK4.norm ^ 2 * (K_6d * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 6))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard6]
      _ = K_fast * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ := by
          dsimp only [K_fast]; generalize ((h : ℝ) + 1) = H1; field_simp [hJ₀ne]
  have hdisc_op : hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (M6_k44 m n - M6_cont m n) * ξ n) ≤
      K_fast * ((h : ℝ) + 1) ^ (4 * s + 34) * coarseMeshDiam hl hJ * hsNorm s ξ := by
    refine (op_hsNorm_le_of_entry_bound s h (fun m n => M6_k44 m n - M6_cont m n)
      (by have := coarseMeshDiam_nonneg hl hJ; dsimp only [K_fast]; positivity) hdisc_entry ξ).trans_eq ?_
    rw [show 4 * s + 34 = 26 + (4 * s + 8) by omega, pow_add]; generalize ((h : ℝ) + 1) = H1; ring
  -- Step 2: 4-index majorant and per-term `H^s → H^s` operator bound via hoisted `b44_hbox_le`:
  let g2 (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    (|cG4.coeff q.1| * ∏ i : Fin 4, ((q.1 i : ℝ) + 1) ^ P_deg) *
    (|cG4.coeff q.2| * ∏ j : Fin 4, ((q.2 j : ℝ) + 1) ^ P_deg)
  let k2 (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    (|cK4.coeff q.1| * ∏ i : Fin 4, ((q.1 i : ℝ) + 1) ^ P_deg) *
    (|cK4.coeff q.2| * ∏ j : Fin 4, ((q.2 j : ℝ) + 1) ^ P_deg)
  have hg2_nn : ∀ q, 0 ≤ g2 q := fun q => by dsimp only [g2]; positivity
  have hk2_nn : ∀ q, 0 ≤ k2 q := fun q => by dsimp only [k2]; positivity
  have hsumG2 : Summable g2 := hsumG.mul_of_nonneg hsumG (fun _ => by positivity) (fun _ => by positivity)
  have hsumK2 : Summable k2 := hsumK.mul_of_nonneg hsumK (fun _ => by positivity) (fun _ => by positivity)
  let maj4 (t : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × ((Fin 4 → ℕ) × (Fin 4 → ℕ))) : ℝ := g2 t.1 * k2 t.2
  have hsum_maj4 : Summable maj4 := hsumG2.mul_of_nonneg hsumK2 hg2_nn hk2_nn
  have htsum_maj4 : (∑' t, maj4 t) = S_G ^ 2 * S_K ^ 2 := by
    have hgn : Summable (fun l : Fin 4 → ℕ => ‖|cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg‖) :=
      hsumG.congr fun _ => (Real.norm_of_nonneg (by positivity)).symm
    have hkn : Summable (fun p : Fin 4 → ℕ => ‖|cK4.coeff p| * ∏ i : Fin 4, ((p i : ℝ) + 1) ^ P_deg‖) :=
      hsumK.congr fun _ => (Real.norm_of_nonneg (by positivity)).symm
    have hg2n : Summable (fun q => ‖g2 q‖) := hsumG2.congr fun q => (Real.norm_of_nonneg (hg2_nn q)).symm
    have hk2n : Summable (fun q => ‖k2 q‖) := hsumK2.congr fun q => (Real.norm_of_nonneg (hk2_nn q)).symm
    dsimp only [maj4]
    rw [← tsum_mul_tsum_of_summable_norm hg2n hk2n]
    dsimp only [g2, k2]
    rw [← tsum_mul_tsum_of_summable_norm hgn hgn, ← tsum_mul_tsum_of_summable_norm hkn hkn]
    dsimp only [S_G, S_K]; ring
  let coeff4 (t : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × ((Fin 4 → ℕ) × (Fin 4 → ℕ))) : ℝ :=
    16 * cG4.coeff t.1.1 * cG4.coeff t.1.2 * cK4.coeff t.2.1 * cK4.coeff t.2.2
  let termPM (t : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (m n : HeadIdx4 h) : ℝ :=
    coeff4 t * ∑ r ∈ box4 t.1.1, ∑ r' ∈ box4 t.1.2, ∑ qs₁ ∈ box4 t.2.1, ∑ qs₂ ∈ box4 t.2.2,
      (∏ i, chebToQHCoeff hl (t.1.1 i) (r i)) * (∏ j, chebToQHCoeff hl (t.1.2 j) (r' j)) *
      (∏ i, chebToQHCoeff hl (t.2.1 i) (qs₁ i)) * (∏ j, chebToQHCoeff hl (t.2.2 j) (qs₂ j)) *
      ∏ i : Fin 4, pmB44Factor hl hJ₀ τ b r r' qs₁ qs₂ m n i
  let termNat (t : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (m n : HeadIdx4 h) : ℝ :=
    coeff4 t * ∑ r ∈ box4 t.1.1, ∑ r' ∈ box4 t.1.2, ∑ qs₁ ∈ box4 t.2.1, ∑ qs₂ ∈ box4 t.2.2,
      (∏ i, chebToQHCoeff hl (t.1.1 i) (r i)) * (∏ j, chebToQHCoeff hl (t.1.2 j) (r' j)) *
      (∏ i, chebToQHCoeff hl (t.2.1 i) (qs₁ i)) * (∏ j, chebToQHCoeff hl (t.2.2 j) (qs₂ j)) *
      ∏ i : Fin 4, nativeB44Factor hl θ r r' qs₁ qs₂ m n i
  let termDiff (t : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (m n : HeadIdx4 h) : ℝ :=
    termPM t m n - termNat t m n
  let B_t (t : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × ((Fin 4 → ℕ) × (Fin 4 → ℕ))) : ℝ :=
    (C_env * θ ^ (-(4 * s + 19 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) * hsNorm s ξ) * maj4 t
  have hB_t_nn : ∀ t, 0 ≤ B_t t := fun t => by
    dsimp only [B_t, maj4]
    have := zpow_nonneg hθpos.le (-(4 * s + 19 : ℤ)); have := hsNorm_nonneg s ξ
    have := coarseMeshDiam_nonneg hl hJ₀; have := hg2_nn t.1; have := hk2_nn t.2; positivity
  have htermDiff_op : ∀ t, hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (termDiff t m n : ℂ) * ξ n) ≤ B_t t := by
    rintro ⟨⟨l, l'⟩, ⟨p₁, p₂⟩⟩
    have hpull : (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (termDiff ((l, l'), (p₁, p₂)) m n : ℂ) * ξ n) =
        fun m => (coeff4 ((l, l'), (p₁, p₂)) : ℂ) *
          ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs₁ ∈ box4 p₁, ∑ qs₂ ∈ box4 p₂,
            (((∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
              (∏ i, chebToQHCoeff hl (p₁ i) (qs₁ i)) * (∏ j, chebToQHCoeff hl (p₂ j) (qs₂ j)) : ℝ) : ℂ) *
            ∑ n : HeadIdx4 h,
              (((∏ i : Fin 4, pmB44Factor hl hJ₀ τ b r r' qs₁ qs₂ m n i : ℝ) : ℂ) -
               ((∏ i : Fin 4, nativeB44Factor hl θ r r' qs₁ qs₂ m n i : ℝ) : ℂ)) * ξ n := by
      funext m; dsimp only [termDiff, termPM, termNat]
      have hsub : ∀ n : HeadIdx4 h,
          termPM ((l, l'), (p₁, p₂)) m n - termNat ((l, l'), (p₁, p₂)) m n =
          coeff4 ((l, l'), (p₁, p₂)) * ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs₁ ∈ box4 p₁, ∑ qs₂ ∈ box4 p₂,
            ((∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
             (∏ i, chebToQHCoeff hl (p₁ i) (qs₁ i)) * (∏ j, chebToQHCoeff hl (p₂ j) (qs₂ j))) *
            ((∏ i, pmB44Factor hl hJ₀ τ b r r' qs₁ qs₂ m n i) - (∏ i, nativeB44Factor hl θ r r' qs₁ qs₂ m n i)) := fun n => by
        dsimp only [termPM, termNat]
        rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
        refine Finset.sum_congr rfl fun r _ => ?_; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r' _ => ?_; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun qs₁ _ => ?_; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun qs₂ _ => by ring
      change ∑ n : HeadIdx4 h, ((termPM ((l, l'), (p₁, p₂)) m n - termNat ((l, l'), (p₁, p₂)) m n : ℝ) : ℂ) * ξ n = _
      simp_rw [hsub, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun qs₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun qs₂ _ => ?_
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hpull, hsNorm_smul_complex, Complex.norm_real, Real.norm_eq_abs]
    have hsum_box : hsNorm s (fun m : HeadIdx4 h => ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs₁ ∈ box4 p₁, ∑ qs₂ ∈ box4 p₂,
          (((∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
            (∏ i, chebToQHCoeff hl (p₁ i) (qs₁ i)) * (∏ j, chebToQHCoeff hl (p₂ j) (qs₂ j)) : ℝ) : ℂ) *
          ∑ n : HeadIdx4 h, (((∏ i, pmB44Factor hl hJ₀ τ b r r' qs₁ qs₂ m n i : ℝ) : ℂ) -
            ((∏ i, nativeB44Factor hl θ r r' qs₁ qs₂ m n i : ℝ) : ℂ)) * ξ n) ≤
        ((box4 l).card : ℝ) * ((box4 l').card : ℝ) * ((box4 p₁).card : ℝ) * ((box4 p₂).card : ℝ) *
          ((2 * D_pair * M_pair * M_rk1 ^ 2 + 2 * M_pair ^ 2 * D_rk1 * M_rk1) *
            θ ^ (-(4 * s + 19 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) *
            (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
            (∏ i : Fin 4, ((p₁ i : ℝ) + 1) ^ (s + 4)) * (∏ j : Fin 4, ((p₂ j : ℝ) + 1) ^ (s + 4)) * hsNorm s ξ) := by
      refine (hsNorm_sum_le s (box4 l) _).trans ?_
      calc ∑ r ∈ box4 l, hsNorm s _
          ≤ ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs₁ ∈ box4 p₁, ∑ qs₂ ∈ box4 p₂, hsNorm s _ :=
            Finset.sum_le_sum fun _ _ => (hsNorm_sum_le s (box4 l') _).trans
              (Finset.sum_le_sum fun _ _ => (hsNorm_sum_le s (box4 p₁) _).trans
                (Finset.sum_le_sum fun _ _ => hsNorm_sum_le s (box4 p₂) _))
        _ ≤ ∑ _r ∈ box4 l, ∑ _r' ∈ box4 l', ∑ _qs₁ ∈ box4 p₁, ∑ _qs₂ ∈ box4 p₂, _ :=
            Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' =>
              Finset.sum_le_sum fun qs₁ hqs₁ => Finset.sum_le_sum fun qs₂ hqs₂ =>
                b44_hbox_le hl s hCd2_pos hCp3_pos hCc1s_pos hCc10_pos hC2s_pos hC20_pos hJ₀ hτ hb hθ1
                  (fun h' p q₁ q₂ => hpmPair2 hJ₀ hτ hb hθ1 h' p q₁ q₂)
                  (fun h' p q₁ q₂ => hpmPair2Sub hJ₀ hτ hb hθ1 h' p q₁ q₂)
                  (fun h' r'' q'' => hpmCell_s hJ₀ hτ hb hθ1 h' r'' q'')
                  (fun h' r'' q'' => hpmCell_0 hJ₀ hτ hb hθ1 h' r'' q'')
                  (fun h' r'' q'' => hpmCellSub_s hJ₀ hτ hb hθ1 h' r'' q'')
                  (fun h' r'' q'' => hpmCellSub_0 hJ₀ hτ hb hθ1 h' r'' q'')
                  h ξ l l' p₁ p₂ r r' qs₁ qs₂
                  (fun i => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr i)))
                  (fun j => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr' j)))
                  (fun i => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hqs₁ i)))
                  (fun j => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hqs₂ j)))
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    refine (mul_le_mul_of_nonneg_left hsum_box (abs_nonneg _)).trans ?_
    have hc4 : ∀ q : Fin 4 → ℕ, ((box4 q).card : ℝ) = ∏ i : Fin 4, ((q i : ℝ) + 1) := fun q => by
      dsimp only [box4]; rw [Fintype.card_piFinset]; push_cast; exact Finset.prod_congr rfl fun i _ => by simp
    rw [hc4 l, hc4 l', hc4 p₁, hc4 p₂]
    have hpow : ∀ (q : Fin 4 → ℕ) (a : ℕ), a + 1 ≤ P_deg →
        (∏ i : Fin 4, ((q i : ℝ) + 1)) * (∏ i : Fin 4, ((q i : ℝ) + 1) ^ a) ≤ ∏ i : Fin 4, ((q i : ℝ) + 1) ^ P_deg := fun q a ha => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => by
        rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (q i)]) ha
    dsimp only [coeff4, B_t, maj4, g2, k2]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    have := zpow_nonneg hθpos.le (-(4 * s + 19 : ℤ)); have := hsNorm_nonneg s ξ; have := coarseMeshDiam_nonneg hl hJ₀
    have hl1 := hpow l (s + 6) (by dsimp only [P_deg]; omega)
    have hl2 := hpow l' (s + 5) (by dsimp only [P_deg]; omega)
    have hp1' := hpow p₁ (s + 4) (by dsimp only [P_deg]; omega)
    have hp2' := hpow p₂ (s + 4) (by dsimp only [P_deg]; omega)
    have hCenv_eq : 16 * (2 * D_pair * M_pair * M_rk1 ^ 2 + 2 * M_pair ^ 2 * D_rk1 * M_rk1) = C_env := rfl
    have hmul_prod :
        ((|cG4.coeff l| * ((∏ i, ((l i : ℝ) + 1)) * (∏ i, ((l i : ℝ) + 1) ^ (s + 6)))) *
          (|cG4.coeff l'| * ((∏ j, ((l' j : ℝ) + 1)) * (∏ j, ((l' j : ℝ) + 1) ^ (s + 5))))) *
         ((|cK4.coeff p₁| * ((∏ i, ((p₁ i : ℝ) + 1)) * (∏ i, ((p₁ i : ℝ) + 1) ^ (s + 4)))) *
          (|cK4.coeff p₂| * ((∏ j, ((p₂ j : ℝ) + 1)) * (∏ j, ((p₂ j : ℝ) + 1) ^ (s + 4))))) ≤
        ((|cG4.coeff l| * ∏ i, ((l i : ℝ) + 1) ^ P_deg) * (|cG4.coeff l'| * ∏ j, ((l' j : ℝ) + 1) ^ P_deg)) *
         ((|cK4.coeff p₁| * ∏ i, ((p₁ i : ℝ) + 1) ^ P_deg) * (|cK4.coeff p₂| * ∏ j, ((p₂ j : ℝ) + 1) ^ P_deg)) :=
      mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hl1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left hl2 (abs_nonneg _)) (by positivity) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left hp1' (abs_nonneg _)) (mul_le_mul_of_nonneg_left hp2' (abs_nonneg _)) (by positivity) (by positivity))
        (by positivity) (by positivity)
    have hpref_nn : 0 ≤ C_env * θ ^ (-(4 * s + 19 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) * hsNorm s ξ :=
      mul_nonneg (mul_nonneg (mul_nonneg hCenv_pos.le (zpow_nonneg hθpos.le _))
        (add_nonneg (coarseMeshDiam_nonneg hl hJ₀) (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ τ)))) (hsNorm_nonneg s ξ)
    calc _ = (C_env * θ ^ (-(4 * s + 19 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) * hsNorm s ξ) *
            (((|cG4.coeff l| * ((∏ i, ((l i : ℝ) + 1)) * (∏ i, ((l i : ℝ) + 1) ^ (s + 6)))) *
              (|cG4.coeff l'| * ((∏ j, ((l' j : ℝ) + 1)) * (∏ j, ((l' j : ℝ) + 1) ^ (s + 5))))) *
             ((|cK4.coeff p₁| * ((∏ i, ((p₁ i : ℝ) + 1)) * (∏ i, ((p₁ i : ℝ) + 1) ^ (s + 4)))) *
              (|cK4.coeff p₂| * ((∏ j, ((p₂ j : ℝ) + 1)) * (∏ j, ((p₂ j : ℝ) + 1) ^ (s + 4)))))) := by
          rw [← hCenv_eq]
          generalize (2 * D_pair * M_pair * M_rk1 ^ 2 + 2 * M_pair ^ 2 * D_rk1 * M_rk1) = Kenv
          generalize θ ^ (-(4 * s + 19 : ℤ)) = t19; generalize (coarseMeshDiam hl hJ₀ + τ⁻¹) = dt
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul_prod hpref_nn
  -- Step 3: Entrywise identity AND summability of `termDiff` via hoisted `b44_M6_cont_eq_tsum` & `b44_termNat_summable`:
  have hentry_and_sum : ∀ m n : HeadIdx4 h,
      Summable (fun t => termDiff t m n) ∧ M6_cont m n - (nativeMatB44 hl h θ m n : ℂ) = ∑' t, (termDiff t m n : ℂ) := by
    intro m n
    have hM6_cont_pair := b44_M6_cont_eq_tsum hl hJ₀ hτ0 hb h m n
    have hnat_eq := nativeMatB44_eq_tsum hl h hθpos.le m n
    have hsum_nat := b44_termNat_summable hl s h hθpos.le m n
    refine ⟨hM6_cont_pair.1.sub hsum_nat, ?_⟩
    dsimp only [M6_cont]
    rw [hM6_cont_pair.2, hnat_eq, ← Complex.ofReal_sub, ← hM6_cont_pair.1.tsum_sub hsum_nat, Complex.ofReal_tsum]
  -- Step 4: Sum `htermDiff_op` over `t` via `hsNorm_tsum_le`:
  have hcont_op : hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (M6_cont m n - (nativeMatB44 hl h θ m n : ℂ)) * ξ n) ≤
      K_slow * θ ^ (-(4 * s + 19 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) * hsNorm s ξ := by
    have hrew : (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (M6_cont m n - (nativeMatB44 hl h θ m n : ℂ)) * ξ n) =
        fun m => ∑' t, ∑ n : HeadIdx4 h, (termDiff t m n : ℂ) * ξ n := by
      funext m
      have hsc : ∀ n : HeadIdx4 h, Summable (fun t => (termDiff t m n : ℂ) * ξ n) :=
        fun n => (Complex.ofRealCLM.summable (hentry_and_sum m n).1).mul_right (ξ n)
      simp_rw [(hentry_and_sum m _).2]
      rw [Summable.tsum_finsetSum (fun n _ => hsc n)]
      exact Finset.sum_congr rfl fun n _ => (tsum_mul_right).symm
    rw [hrew]
    have hf_sum : ∀ m : HeadIdx4 h, Summable (fun t => ∑ n : HeadIdx4 h, (termDiff t m n : ℂ) * ξ n) :=
      fun m => summable_sum fun n _ => (Complex.ofRealCLM.summable (hentry_and_sum m n).1).mul_right (ξ n)
    calc hsNorm s _ ≤ ∑' t, B_t t := hsNorm_tsum_le s _ B_t hf_sum (hsum_maj4.mul_left _) hB_t_nn htermDiff_op
      _ = K_slow * θ ^ (-(4 * s + 19 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) * hsNorm s ξ := by
          dsimp only [B_t, K_slow]; rw [tsum_mul_left, htsum_maj4]; ring
  have hsplit : (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (M6_k44 m n - (nativeMatB44 hl h θ m n : ℂ)) * ξ n) =
      fun m => (∑ n : HeadIdx4 h, (M6_cont m n - (nativeMatB44 hl h θ m n : ℂ)) * ξ n) +
               (∑ n : HeadIdx4 h, (M6_k44 m n - M6_cont m n) * ξ n) := by
    funext m; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun n _ => by ring
  rw [hsplit]
  have h1 := (hsNorm_add_le s _ _).trans (add_le_add hcont_op hdisc_op)
  have hθnn := zpow_nonneg hθpos.le (-(4 * s + 19 : ℤ))
  have hd_nn := coarseMeshDiam_nonneg hl hJ; have hd0_nn := coarseMeshDiam_nonneg hl hJ₀; have hξnn := hsNorm_nonneg s ξ
  have htail_nn : 0 ≤ coarseMeshDiam hl hJ₀ + τ⁻¹ := by positivity
  have hH_nn : (0 : ℝ) ≤ ((h : ℝ) + 1) ^ (4 * s + 34) := by positivity
  refine h1.trans ?_
  have hK1_le : K_slow ≤ C_B44 := by dsimp only [C_B44]; linarith
  have hK2_le : K_fast ≤ C_B44 := by dsimp only [C_B44]; linarith
  have ha : K_slow * θ ^ (-(4 * s + 19 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) * hsNorm s ξ ≤
      C_B44 * (θ ^ (-(4 * s + 19 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹)) * hsNorm s ξ := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1_le hθnn) htail_nn) hξnn
    linarith
  have hb : K_fast * ((h : ℝ) + 1) ^ (4 * s + 34) * coarseMeshDiam hl hJ * hsNorm s ξ ≤
      C_B44 * (((h : ℝ) + 1) ^ (4 * s + 34) * coarseMeshDiam hl hJ) * hsNorm s ξ := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2_le hH_nn) hd_nn) hξnn
    linarith
  linarith

/-- **Zero-`h`-Loss, Zero-`J₀`-Loss `H^s → H^s` Comparison of `sixTermMatB` vs `nativeMatB` (Kill Criterion #4):**
combines cumulant replacement (`sixVar_wtPM_hs_op_le`), `sixTerms_B_k6_sub_native_hs_le`, and
`sixTerms_B_k4k4_sub_native_hs_le`. -/
theorem sixTerms_B_sub_native_hs_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_B : ℝ, 0 < C_B ∧ ∀ {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 →
      ∀ (m : List (Fin J₀) → ℂ) {ε_4 ε_6 : ℝ}, 0 ≤ ε_4 → 0 ≤ ε_6 →
        (∀ α : Fin 4 → Fin J₀, ‖normCumulantArray J₀ m 4 α - nativeCumulantCellAvg hl hJ₀ 4 α‖ ≤ ε_4) →
        (∀ α : Fin 6 → Fin J₀, ‖normCumulantArray J₀ m 6 α - nativeCumulantCellAvg hl hJ₀ 6 α‖ ≤ ε_6) →
        ∀ (h : ℕ) (ξ : HeadIdx4 h → ℂ),
        hsNorm s (fun idx₁ : HeadIdx4 h => ∑ idx₂ : HeadIdx4 h,
          (sixTermMatB hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ - (nativeMatB hl h (τ * b) idx₁ idx₂ : ℂ)) * ξ idx₂) ≤
          C_B * ((τ * b) ^ (-(4 * s + 19 : ℤ)) * (ε_4 + ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹) +
                 ((h : ℝ) + 1) ^ (4 * s + 34) * (1 + ε_4 ^ 2 + ε_6) * coarseMeshDiam hl hJ) * hsNorm s ξ := by
  obtain ⟨C6, hC6_pos, hsix⟩ := sixVar_wtPM_hs_op_le hl s
  obtain ⟨CB6, hCB6_pos, hB6⟩ := sixTerms_B_k6_sub_native_hs_le hl s
  obtain ⟨CB44, hCB44_pos, hB44⟩ := sixTerms_B_k4k4_sub_native_hs_le hl s
  have hR : 1 < chebR lam := chebR_gt_one hl
  let cK4 := nativeQCumulant_chebRep hl 4
  have hcK4_nn : 0 ≤ cK4.norm := cK4.norm_nonneg (by linarith)
  let C_w1 : ℝ := max (quantileWidthConst hl) 1 + 1
  have hCw1_pos : 0 < C_w1 := by dsimp only [C_w1]; positivity
  let C_B : ℝ := 16 * C6 * (2 * cK4.norm + 3) + CB6 * C_w1 + CB44 + 1
  refine ⟨C_B, by dsimp only [C_B]; positivity, fun {J₀ J} hJ₀ hJ {τ b} hτ hb hθ1 m {ε_4 ε_6} hε4 hε6 hm4 hm6 h ξ => ?_⟩
  let θ : ℝ := τ * b
  have hθpos : 0 < θ := mul_pos (zero_lt_one.trans_le hτ) hb
  let c (α : Fin 6 → Fin J₀) : ℂ :=
    16 * ((normCumulantArray J₀ m 6 ![α 0, α 4, α 5, α 3, α 2, α 1] -
            nativeCumulantCellAvg hl hJ₀ 6 (fun j => α (b6Perm j))) -
          (star (normCumulantArray J₀ m 4 ![α 0, α 1, α 2, α 3]) * normCumulantArray J₀ m 4 ![α 0, α 4, α 5, α 3] -
            nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 1, α 2, α 3] * nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 4, α 5, α 3]))
  have hc : ∀ α : Fin 6 → Fin J₀, ‖c α‖ ≤ 16 * (ε_6 + (2 * cK4.norm + ε_4) * ε_4) := by
    intro α
    dsimp only [c]; rw [norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h6_sym : nativeCumulantCellAvg hl hJ₀ 6 (fun j => α (b6Perm j)) =
        nativeCumulantCellAvg hl hJ₀ 6 ![α 0, α 4, α 5, α 3, α 2, α 1] := by
      have h1 : (fun j : Fin 6 => α (b6Perm j)) = ![α 0, α 1, α 2, α 3, α 5, α 4] := by funext j; fin_cases j <;> rfl
      rw [h1, (nativeCumulantCellAvg_six_B hl hJ₀ (α 0) (α 1) (α 2) (α 3) (α 4) (α 5)).symm]
    have h6_le : ‖normCumulantArray J₀ m 6 ![α 0, α 4, α 5, α 3, α 2, α 1] -
        nativeCumulantCellAvg hl hJ₀ 6 (fun j => α (b6Perm j))‖ ≤ ε_6 := by
      rw [h6_sym]; exact hm6 _
    have h4a_le : ‖star (normCumulantArray J₀ m 4 ![α 0, α 1, α 2, α 3]) - nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 1, α 2, α 3]‖ ≤ ε_4 := by
      rw [← nativeCumulantCellAvg_conj hl hJ₀ 4 ![α 0, α 1, α 2, α 3], ← star_sub, norm_star]
      exact hm4 _
    have h4b_le : ‖normCumulantArray J₀ m 4 ![α 0, α 4, α 5, α 3] - nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 4, α 5, α 3]‖ ≤ ε_4 := hm4 _
    have h4a_nat : ‖nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 1, α 2, α 3]‖ ≤ cK4.norm := nativeCumulantCellAvg_norm_le hl hJ₀ (by decide : 1 ≤ 4) _
    have h4b_nat : ‖nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 4, α 5, α 3]‖ ≤ cK4.norm := nativeCumulantCellAvg_norm_le hl hJ₀ (by decide : 1 ≤ 4) _
    have h4a_bd : ‖star (normCumulantArray J₀ m 4 ![α 0, α 1, α 2, α 3])‖ ≤ cK4.norm + ε_4 := by
      have := norm_sub_le (star (normCumulantArray J₀ m 4 ![α 0, α 1, α 2, α 3]) - nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 1, α 2, α 3])
        (-nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 1, α 2, α 3])
      simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this; linarith
    have h44_le : ‖star (normCumulantArray J₀ m 4 ![α 0, α 1, α 2, α 3]) * normCumulantArray J₀ m 4 ![α 0, α 4, α 5, α 3] -
        nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 1, α 2, α 3] * nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 4, α 5, α 3]‖ ≤
        (2 * cK4.norm + ε_4) * ε_4 := by
      have htel : star (normCumulantArray J₀ m 4 ![α 0, α 1, α 2, α 3]) * normCumulantArray J₀ m 4 ![α 0, α 4, α 5, α 3] -
          nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 1, α 2, α 3] * nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 4, α 5, α 3] =
          star (normCumulantArray J₀ m 4 ![α 0, α 1, α 2, α 3]) * (normCumulantArray J₀ m 4 ![α 0, α 4, α 5, α 3] - nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 4, α 5, α 3]) +
          (star (normCumulantArray J₀ m 4 ![α 0, α 1, α 2, α 3]) - nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 1, α 2, α 3]) * nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 4, α 5, α 3] := by ring
      rw [htel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have ht1 := mul_le_mul h4a_bd h4b_le (norm_nonneg _) (by positivity)
      have ht2 := mul_le_mul h4a_le h4b_nat (norm_nonneg _) hε4
      linarith
    exact (norm_sub_le _ _).trans (add_le_add h6_le h44_le)
  have h6err := hsix hJ₀ hJ hτ hb hθ1 c (by positivity) hc h ξ
  have hB6_op := hB6 hJ₀ hJ hτ hb hθ1 h ξ
  have hB44_op := hB44 hJ₀ hJ hτ hb hθ1 h ξ
  let M_err (idx₁ idx₂ : HeadIdx4 h) : ℂ :=
    ∑ α : Fin 6 → Fin J₀, c α *
      ((∑ a : Fin 6 → Fin J,
          fullDressedBasis4 lam idx₁.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1)) (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
          fullDressedBasis4 lam idx₂.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 4)) (newCellRep hl hJ (a 5)) (newCellRep hl hJ (a 3)) *
          ∏ k : Fin 6, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ)
  let M_k6 (idx₁ idx₂ : HeadIdx4 h) : ℂ :=
    16 * ∑ α : Fin 6 → Fin J₀, nativeCumulantCellAvg hl hJ₀ 6 (fun j => α (b6Perm j)) *
      ((∑ a : Fin 6 → Fin J,
          fullDressedBasis4 lam idx₁.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1)) (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
          fullDressedBasis4 lam idx₂.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 4)) (newCellRep hl hJ (a 5)) (newCellRep hl hJ (a 3)) *
          ∏ k : Fin 6, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ)
  let M_k44 (idx₁ idx₂ : HeadIdx4 h) : ℂ :=
    16 * ∑ α : Fin 6 → Fin J₀, (nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 1, α 2, α 3] *
      nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 4, α 5, α 3]) *
      ((∑ a : Fin 6 → Fin J,
          fullDressedBasis4 lam idx₁.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1)) (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
          fullDressedBasis4 lam idx₂.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 4)) (newCellRep hl hJ (a 5)) (newCellRep hl hJ (a 3)) *
          ∏ k : Fin 6, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ)
  have hmat_split : ∀ idx₁ idx₂ : HeadIdx4 h,
      sixTermMatB hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ - (nativeMatB hl h θ idx₁ idx₂ : ℂ) =
      M_err idx₁ idx₂ + (M_k6 idx₁ idx₂ - (nativeMatB6 hl h θ idx₁ idx₂ : ℂ)) - (M_k44 idx₁ idx₂ - (nativeMatB44 hl h θ idx₁ idx₂ : ℂ)) := by
    intro idx₁ idx₂
    rw [nativeMatB_eq_sub hl h hθpos.le idx₁ idx₂, Complex.ofReal_sub]
    have hsix_eq : sixTermMatB hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ = M_err idx₁ idx₂ + M_k6 idx₁ idx₂ - M_k44 idx₁ idx₂ := by
      have hcomb : M_err idx₁ idx₂ + M_k6 idx₁ idx₂ - M_k44 idx₁ idx₂ =
          ∑ α : Fin 6 → Fin J₀, (16 * (normCumulantArray J₀ m 6 ![α 0, α 4, α 5, α 3, α 2, α 1] -
            star (normCumulantArray J₀ m 4 ![α 0, α 1, α 2, α 3]) * normCumulantArray J₀ m 4 ![α 0, α 4, α 5, α 3])) *
            ((∑ a : Fin 6 → Fin J,
                fullDressedBasis4 lam idx₁.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1)) (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
                fullDressedBasis4 lam idx₂.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 4)) (newCellRep hl hJ (a 5)) (newCellRep hl hJ (a 3)) *
                ∏ k : Fin 6, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ) := by
        dsimp only [M_err, M_k6, M_k44]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun α _ => by dsimp only [c]; ring
      rw [hcomb]
      let e6 : (Fin 6 → Fin J₀ × Fin J) ≃ ((Fin 6 → Fin J₀) × (Fin 6 → Fin J)) := Equiv.arrowProdEquivProdArrow _ _ _
      let eTuple : ((Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J)) ≃
          (Fin 6 → Fin J₀ × Fin J) :=
        { toFun := fun p => ![p.1, p.2.2.2.2.2, p.2.2.2.2.1, p.2.1, p.2.2.1, p.2.2.2.1]
          invFun := fun z => (z 0, z 3, z 4, z 5, z 2, z 1)
          left_inv := fun ⟨u, v, w, t, t', w'⟩ => rfl
          right_inv := fun z => by funext k; fin_cases k <;> rfl }
      simp_rw [Complex.ofReal_sum, Finset.mul_sum]
      rw [← Fintype.sum_prod_type', ← e6.sum_comp, ← eTuple.sum_comp]
      unfold sixTermMatB; simp_rw [Finset.mul_sum]
      have h6sum : ∀ g : ((Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J)) → ℂ,
          (∑ p, g p) = ∑ u, ∑ v, ∑ w, ∑ t, ∑ t', ∑ w', g (u, v, w, t, t', w') := fun g => by
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => by
          rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => by
            rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => by
              rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
      rw [h6sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun w' _ => ?_
      have h0 : (![u, w', t', v, w, t] : Fin 6 → Fin J₀ × Fin J) 0 = u := rfl
      have h1 : (![u, w', t', v, w, t] : Fin 6 → Fin J₀ × Fin J) 1 = w' := rfl
      have h2 : (![u, w', t', v, w, t] : Fin 6 → Fin J₀ × Fin J) 2 = t' := rfl
      have h3 : (![u, w', t', v, w, t] : Fin 6 → Fin J₀ × Fin J) 3 = v := rfl
      have h4 : (![u, w', t', v, w, t] : Fin 6 → Fin J₀ × Fin J) 4 = w := rfl
      have h5 : (![u, w', t', v, w, t] : Fin 6 → Fin J₀ × Fin J) 5 = t := rfl
      dsimp only [e6, eTuple, Equiv.coe_fn_mk, Equiv.arrowProdEquivProdArrow]
      rw [Fin.prod_univ_six]
      simp only [h0, h1, h2, h3, h4, h5, Complex.ofReal_mul]; ring
    rw [hsix_eq]; ring
  have hvec : (fun idx₁ : HeadIdx4 h => ∑ idx₂ : HeadIdx4 h,
        (sixTermMatB hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ - (nativeMatB hl h θ idx₁ idx₂ : ℂ)) * ξ idx₂) =
      fun idx₁ => ((∑ idx₂, M_err idx₁ idx₂ * ξ idx₂) + (∑ idx₂, (M_k6 idx₁ idx₂ - (nativeMatB6 hl h θ idx₁ idx₂ : ℂ)) * ξ idx₂)) -
        (∑ idx₂, (M_k44 idx₁ idx₂ - (nativeMatB44 hl h θ idx₁ idx₂ : ℂ)) * ξ idx₂) := by
    funext idx₁; rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun idx₂ _ => by rw [hmat_split idx₁ idx₂]; ring
  rw [hvec]
  have htri : hsNorm s (fun idx₁ => ((∑ idx₂, M_err idx₁ idx₂ * ξ idx₂) +
        (∑ idx₂, (M_k6 idx₁ idx₂ - (nativeMatB6 hl h θ idx₁ idx₂ : ℂ)) * ξ idx₂)) -
        (∑ idx₂, (M_k44 idx₁ idx₂ - (nativeMatB44 hl h θ idx₁ idx₂ : ℂ)) * ξ idx₂)) ≤
      hsNorm s (fun idx₁ => ∑ idx₂, M_err idx₁ idx₂ * ξ idx₂) +
      hsNorm s (fun idx₁ => ∑ idx₂, (M_k6 idx₁ idx₂ - (nativeMatB6 hl h θ idx₁ idx₂ : ℂ)) * ξ idx₂) +
      hsNorm s (fun idx₁ => ∑ idx₂, (M_k44 idx₁ idx₂ - (nativeMatB44 hl h θ idx₁ idx₂ : ℂ)) * ξ idx₂) := by
    have hfun : (fun idx₁ : HeadIdx4 h => ((∑ idx₂, M_err idx₁ idx₂ * ξ idx₂) +
          (∑ idx₂, (M_k6 idx₁ idx₂ - (nativeMatB6 hl h θ idx₁ idx₂ : ℂ)) * ξ idx₂)) -
          (∑ idx₂, (M_k44 idx₁ idx₂ - (nativeMatB44 hl h θ idx₁ idx₂ : ℂ)) * ξ idx₂)) =
        (fun idx₁ => (∑ idx₂, M_err idx₁ idx₂ * ξ idx₂) +
          (∑ idx₂, (M_k6 idx₁ idx₂ - (nativeMatB6 hl h θ idx₁ idx₂ : ℂ)) * ξ idx₂)) +
        -(fun idx₁ => ∑ idx₂, (M_k44 idx₁ idx₂ - (nativeMatB44 hl h θ idx₁ idx₂ : ℂ)) * ξ idx₂) := by
      funext idx₁; simp only [Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
    rw [hfun]; refine (hsNorm_add_le s _ _).trans ?_
    have hneg : -(fun idx₁ : HeadIdx4 h => ∑ idx₂, (M_k44 idx₁ idx₂ - (nativeMatB44 hl h θ idx₁ idx₂ : ℂ)) * ξ idx₂) =
        fun idx₁ => (-1 : ℂ) * (∑ idx₂, (M_k44 idx₁ idx₂ - (nativeMatB44 hl h θ idx₁ idx₂ : ℂ)) * ξ idx₂) := by
      funext idx₁; simp only [Pi.neg_apply, neg_one_mul]
    rw [hneg, hsNorm_smul_complex, norm_neg, norm_one, one_mul]
    exact add_le_add (hsNorm_add_le s _ _) le_rfl
  refine htri.trans ((add_le_add (add_le_add h6err hB6_op) hB44_op).trans ?_)
  have hθ16 : θ ^ (-(4 * s + 16 : ℤ)) ≤ θ ^ (-(4 * s + 19 : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg]; exact inv_anti₀ (zpow_pos hθpos _) (by exact_mod_cast pow_le_pow_of_le_one hθpos.le hθ1 (by omega : 4 * s + 16 ≤ 4 * s + 19))
  have hθ18 : θ ^ (-(4 * s + 18 : ℤ)) ≤ θ ^ (-(4 * s + 19 : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg]; exact inv_anti₀ (zpow_pos hθpos _) (by exact_mod_cast pow_le_pow_of_le_one hθpos.le hθ1 (by omega : 4 * s + 18 ≤ 4 * s + 19))
  have hd0_sq : coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹ ≤ C_w1 * (coarseMeshDiam hl hJ₀ + τ⁻¹) := by
    have hd0_le := coarseMeshDiam_le_widthConst hl hJ₀
    have hd0_nn := coarseMeshDiam_nonneg hl hJ₀
    have h1 : coarseMeshDiam hl hJ₀ ≤ C_w1 := hd0_le.trans (by dsimp only [C_w1]; linarith [le_max_left (quantileWidthConst hl) 1])
    have h2 : (1 : ℝ) ≤ C_w1 := by dsimp only [C_w1]; linarith [le_max_right (quantileWidthConst hl) 1]
    have hτinv : 0 ≤ τ⁻¹ := by positivity
    have hsq : coarseMeshDiam hl hJ₀ ^ 2 ≤ C_w1 * coarseMeshDiam hl hJ₀ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right h1 hd0_nn
    have hτ1 : τ⁻¹ ≤ C_w1 * τ⁻¹ := le_mul_of_one_le_left hτinv h2
    linarith
  have hθnn := zpow_nonneg hθpos.le (-(4 * s + 19 : ℤ))
  have hd_nn := coarseMeshDiam_nonneg hl hJ; have hd0_nn := coarseMeshDiam_nonneg hl hJ₀; have hξnn := hsNorm_nonneg s ξ
  have hH_nn : (0 : ℝ) ≤ ((h : ℝ) + 1) ^ (4 * s + 34) := by positivity
  have hε4_le : ε_4 ≤ 1 + ε_4 ^ 2 := by linarith [sq_nonneg (ε_4 - 1)]
  have hε4_sq : 0 ≤ ε_4 ^ 2 := sq_nonneg ε_4
  have hτinv : 0 ≤ τ⁻¹ := by positivity
  have hfac_slow : ε_6 + (2 * cK4.norm + ε_4) * ε_4 ≤ (2 * cK4.norm + 3) * (ε_4 + ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹) := by
    have hc1 : (2 * cK4.norm + ε_4) * ε_4 = 2 * cK4.norm * ε_4 + ε_4 ^ 2 := by ring
    have hc2 : 0 ≤ 2 * cK4.norm * (ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹) := by positivity
    linarith
  have hfac_fast : ε_6 + (2 * cK4.norm + ε_4) * ε_4 ≤ (2 * cK4.norm + 3) * (1 + ε_4 ^ 2 + ε_6) := by
    have hc1 : (2 * cK4.norm + ε_4) * ε_4 = 2 * cK4.norm * ε_4 + ε_4 ^ 2 := by ring
    have hc2 : 2 * cK4.norm * ε_4 ≤ 2 * cK4.norm * (1 + ε_4 ^ 2) := mul_le_mul_of_nonneg_left hε4_le (by positivity)
    have hc3 : 0 ≤ 2 * cK4.norm * ε_6 := by positivity
    linarith
  have h1 : C6 * (16 * (ε_6 + (2 * cK4.norm + ε_4) * ε_4)) * (θ ^ (-(4 * s + 16 : ℤ)) + ((h : ℝ) + 1) ^ (4 * s + 34) * coarseMeshDiam hl hJ) * hsNorm s ξ ≤
      16 * C6 * (2 * cK4.norm + 3) *
        (θ ^ (-(4 * s + 19 : ℤ)) * (ε_4 + ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹) +
         ((h : ℝ) + 1) ^ (4 * s + 34) * (1 + ε_4 ^ 2 + ε_6) * coarseMeshDiam hl hJ) * hsNorm s ξ := by
    have ha1 : (ε_6 + (2 * cK4.norm + ε_4) * ε_4) * θ ^ (-(4 * s + 16 : ℤ)) ≤
        (2 * cK4.norm + 3) * (θ ^ (-(4 * s + 19 : ℤ)) * (ε_4 + ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹)) := by
      have : 0 ≤ ε_6 + (2 * cK4.norm + ε_4) * ε_4 := by positivity
      calc _ ≤ (ε_6 + (2 * cK4.norm + ε_4) * ε_4) * θ ^ (-(4 * s + 19 : ℤ)) := mul_le_mul_of_nonneg_left hθ16 this
        _ ≤ ((2 * cK4.norm + 3) * (ε_4 + ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹)) * θ ^ (-(4 * s + 19 : ℤ)) :=
            mul_le_mul_of_nonneg_right hfac_slow hθnn
        _ = _ := by ring
    have ha2 : (ε_6 + (2 * cK4.norm + ε_4) * ε_4) * (((h : ℝ) + 1) ^ (4 * s + 34) * coarseMeshDiam hl hJ) ≤
        (2 * cK4.norm + 3) * (((h : ℝ) + 1) ^ (4 * s + 34) * (1 + ε_4 ^ 2 + ε_6) * coarseMeshDiam hl hJ) := by
      have := mul_le_mul_of_nonneg_right hfac_fast (mul_nonneg hH_nn hd_nn)
      linarith
    have ha12 := mul_le_mul_of_nonneg_left (add_le_add ha1 ha2) (mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * C6) hξnn)
    linarith
  have h2 : CB6 * (θ ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) + ((h : ℝ) + 1) ^ (4 * s + 34) * coarseMeshDiam hl hJ) * hsNorm s ξ ≤
      CB6 * C_w1 *
        (θ ^ (-(4 * s + 19 : ℤ)) * (ε_4 + ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹) +
         ((h : ℝ) + 1) ^ (4 * s + 34) * (1 + ε_4 ^ 2 + ε_6) * coarseMeshDiam hl hJ) * hsNorm s ξ := by
    have hCw1_ge1 : (1 : ℝ) ≤ C_w1 := by dsimp only [C_w1]; linarith [le_max_right (quantileWidthConst hl) 1]
    have ha1 : θ ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) ≤
        C_w1 * (θ ^ (-(4 * s + 19 : ℤ)) * (ε_4 + ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹)) := by
      have htail : 0 ≤ coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹ := by positivity
      have hb1 : θ ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) ≤ θ ^ (-(4 * s + 19 : ℤ)) * (C_w1 * (coarseMeshDiam hl hJ₀ + τ⁻¹)) :=
        mul_le_mul hθ18 hd0_sq htail hθnn
      have hb2 := mul_le_mul_of_nonneg_left (by linarith : coarseMeshDiam hl hJ₀ + τ⁻¹ ≤ ε_4 + ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹) (mul_nonneg hθnn hCw1_pos.le)
      linarith
    have ha2 : ((h : ℝ) + 1) ^ (4 * s + 34) * coarseMeshDiam hl hJ ≤
        C_w1 * (((h : ℝ) + 1) ^ (4 * s + 34) * (1 + ε_4 ^ 2 + ε_6) * coarseMeshDiam hl hJ) := by
      have h1le : (1 : ℝ) ≤ C_w1 * (1 + ε_4 ^ 2 + ε_6) := one_le_mul_of_one_le_of_one_le hCw1_ge1 (by linarith)
      have := mul_le_mul_of_nonneg_right h1le (mul_nonneg hH_nn hd_nn)
      linarith
    have ha12 := mul_le_mul_of_nonneg_left (add_le_add ha1 ha2) (mul_nonneg hCB6_pos.le hξnn)
    linarith
  have h3 : CB44 * (θ ^ (-(4 * s + 19 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) + ((h : ℝ) + 1) ^ (4 * s + 34) * coarseMeshDiam hl hJ) * hsNorm s ξ ≤
      CB44 *
        (θ ^ (-(4 * s + 19 : ℤ)) * (ε_4 + ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹) +
         ((h : ℝ) + 1) ^ (4 * s + 34) * (1 + ε_4 ^ 2 + ε_6) * coarseMeshDiam hl hJ) * hsNorm s ξ := by
    have ha1 : θ ^ (-(4 * s + 19 : ℤ)) * (coarseMeshDiam hl hJ₀ + τ⁻¹) ≤
        θ ^ (-(4 * s + 19 : ℤ)) * (ε_4 + ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith) hθnn
    have ha2 : ((h : ℝ) + 1) ^ (4 * s + 34) * coarseMeshDiam hl hJ ≤
        ((h : ℝ) + 1) ^ (4 * s + 34) * (1 + ε_4 ^ 2 + ε_6) * coarseMeshDiam hl hJ := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 1 + ε_4 ^ 2 + ε_6) (mul_nonneg hH_nn hd_nn)
      linarith
    have ha12 := mul_le_mul_of_nonneg_left (add_le_add ha1 ha2) (mul_nonneg hCB44_pos.le hξnn)
    linarith
  dsimp only [C_B]
  have hpos_rhs : 0 ≤ (θ ^ (-(4 * s + 19 : ℤ)) * (ε_4 + ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹) +
      ((h : ℝ) + 1) ^ (4 * s + 34) * (1 + ε_4 ^ 2 + ε_6) * coarseMeshDiam hl hJ) * hsNorm s ξ :=
    mul_nonneg (add_nonneg (mul_nonneg hθnn (by linarith)) (mul_nonneg (mul_nonneg hH_nn (by linarith)) hd_nn)) hξnn
  linarith


end BZeroHLossPart2

/-! ### Section 5: Master Exports (`modelDerivOp_sub_cyclicTOp_hs_le` & `modelDerivHsOp_sub_cyclicTOpHs_le`) -/

section MasterExports

set_option maxHeartbeats 1200000 in
/-- **Master `H^s → H^s` Operator Comparison (`modelDerivOp` vs `cyclicTOpRestrict`):**
strictly separates the zero-`h`-loss, zero-`J₀`-loss slow error `E_slow`
(`(τ * b)^{-(4*s + 19)} * (ε_3^2 + ε_4 + ε_4^2 + ε_6 + d₀ + τ⁻¹)`) from the fast error `E_fast`
(`(h + 1)^{4*s + 37} * (1 + ε_3^2 + ε_4^2 + ε_6) * (δ_PM + d_fine + n₀⁻² + J⁻¹)`), satisfying Kill Criteria #4 and #6. -/
theorem modelDerivOp_sub_cyclicTOp_hs_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_op : ℝ, 0 < C_op ∧ ∀ {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
      (hJ₀D : J₀ ∣ D) {τ b : ℝ}, 1 ≤ τ → 0 < b → τ * b ≤ 1 →
      ∀ (nCell : Fin J₀ × Fin J → ℝ) (hnn : ∀ z, 0 ≤ nCell z) (hsum : (∑ z, nCell z) = (D : ℝ))
      (m : List (Fin J₀) → ℂ)
      (hm_cyc : ∀ L₁ L₂, m (L₁ ++ L₂) = m (L₂ ++ L₁))
      (hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
      (hm2 : ∀ α β : Fin J₀, normCumulantArray J₀ m 2 ![α, β] =
        1 - if α = β then (((D / J₀ : ℕ) : ℝ) ^ 2 : ℂ)⁻¹ else 0)
      (hm4_rev : ∀ α₀ α₁ α₂ α₃ : Fin J₀,
        normCumulantArray J₀ m 4 ![α₀, α₃, α₂, α₁] = star (normCumulantArray J₀ m 4 ![α₀, α₁, α₂, α₃]))
      (h : ℕ) (ξ : HermCyclicHead h),
        let ε_3 := projEntryNorm (normCumulantArray J₀ m 3)
        let ε_4 := projEntryNorm (fun αs => normCumulantArray J₀ m 4 αs - nativeCumulantCellAvg hl hJ₀ 4 αs)
        let ε_6 := projEntryNorm (fun αs => normCumulantArray J₀ m 6 αs - nativeCumulantCellAvg hl hJ₀ 6 αs)
        let δ_PM := ∑ u : Fin J₀ × Fin J, |nCell u / (D : ℝ) - wtPM_pos hl hJ₀ hJ τ b u|
        hsNorm s ((modelDerivOp hl (D := D) hJ nCell m h ξ).val -
                  (cyclicTOpRestrict hl h (τ * b) ξ).val) ≤
          C_op *
            ((τ * b) ^ (-(4 * s + 19 : ℤ)) * (ε_3 ^ 2 + ε_4 + ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹) +
             ((h : ℝ) + 1) ^ (4 * s + 37) * (1 + ε_3 ^ 2 + ε_4 ^ 2 + ε_6) *
               (δ_PM + coarseMeshDiam hl hJ + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + (J : ℝ)⁻¹)) *
            hsNorm s ξ.val := by
  obtain ⟨C_fast, hCfast_pos, hfast⟩ := modelDerivOpRaw_sub_sixTermMatAll_wtPM_hs_le hl s
  obtain ⟨C_I, hCI_pos, hI⟩ := sixTerms_I_sub_native_hs_le hl s
  obtain ⟨C_A1, hCA1_pos, hA1⟩ := sixTerms_A1_sub_native_hs_le hl s
  obtain ⟨C_A2, hCA2_pos, hA2⟩ := sixTerms_A2_sub_native_hs_le hl s
  obtain ⟨C_B, hCB_pos, hB⟩ := sixTerms_B_sub_native_hs_le hl s
  obtain ⟨C_oA, hCoA_pos, hoA⟩ := sixTerms_OddA_hs_le hl s
  obtain ⟨C_oB, hCoB_pos, hoB⟩ := sixTerms_OddB_hs_le hl s
  let C_w1 : ℝ := max (quantileWidthConst hl) 1 + 1
  have hCw1_pos : 0 < C_w1 := by dsimp only [C_w1]; positivity
  let C_op : ℝ := C_fast + C_I + (C_A1 + C_A2) * (C_w1 + 1) + C_B + C_oA + C_oB + 1
  refine ⟨C_op, by dsimp only [C_op]; positivity,
    fun {D J₀ J} hD hJ₀ hJ hJ₀D {τ b} hτ hb hθ1 nCell hnn hsum m hm_cyc hm1 hm2 hm4_rev h ξ => ?_⟩
  intro ε_3 ε_4 ε_6 δ_PM
  let θ : ℝ := τ * b
  have hθpos : 0 < θ := mul_pos (zero_lt_one.trans_le hτ) hb
  have hε3 : 0 ≤ ε_3 := projEntryNorm_nonneg _
  have hε4 : 0 ≤ ε_4 := projEntryNorm_nonneg _
  have hε6 : 0 ≤ ε_6 := projEntryNorm_nonneg _
  have hm3 : ∀ α : Fin 3 → Fin J₀, ‖normCumulantArray J₀ m 3 α‖ ≤ ε_3 :=
    fun α => norm_le_projEntryNorm (fun αs => normCumulantArray J₀ m 3 αs) α
  have hm4 : ∀ α : Fin 4 → Fin J₀, ‖normCumulantArray J₀ m 4 α - nativeCumulantCellAvg hl hJ₀ 4 α‖ ≤ ε_4 :=
    fun α => norm_le_projEntryNorm (fun αs => normCumulantArray J₀ m 4 αs - nativeCumulantCellAvg hl hJ₀ 4 αs) α
  have hm6 : ∀ α : Fin 6 → Fin J₀, ‖normCumulantArray J₀ m 6 α - nativeCumulantCellAvg hl hJ₀ 6 α‖ ≤ ε_6 :=
    fun α => norm_le_projEntryNorm (fun αs => normCumulantArray J₀ m 6 αs - nativeCumulantCellAvg hl hJ₀ 6 αs) α
  -- Step 1: Project through `hermCyclicProj` (using `hsNorm_hermCyclicProj_le` and `hermCyclicProj_self_of_mem` on `ξ`):
  have hproj_sub : (modelDerivOp hl (D := D) hJ nCell m h ξ).val - (cyclicTOpRestrict hl h θ ξ).val =
      hermCyclicProj h (opOfBilinRaw (modelDerivForm hl (D := D) hJ nCell m) ξ.val - rawTOp hl h θ ξ.val) := by
    have h1 : (modelDerivOp hl (D := D) hJ nCell m h ξ).val = hermCyclicProj h (opOfBilinRaw (modelDerivForm hl (D := D) hJ nCell m) ξ.val) := rfl
    have h2 : (cyclicTOpRestrict hl h θ ξ).val = hermCyclicProj h (rawTOp hl h θ ξ.val) := by
      change hermCyclicProj h (rawTOp hl h θ (hermCyclicProj h ξ.val)) = _
      rw [hermCyclicProj_self_of_mem ξ.property]
    rw [h1, h2, ← map_sub]
  rw [hproj_sub]
  refine (hsNorm_hermCyclicProj_le s h _).trans ?_
  -- Step 2: Split `opOfBilinRaw - rawTOp` into `fast + I + A1 + A2 + B + OddA + OddB`:
  have hvec_split : (opOfBilinRaw (modelDerivForm hl (D := D) hJ nCell m) ξ.val - rawTOp hl h θ ξ.val) =
      fun idx₁ : HeadIdx4 h =>
        (opOfBilinRaw (modelDerivForm hl (D := D) hJ nCell m) ξ.val idx₁ -
          ∑ idx₂, sixTermMatAll hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ * ξ.val idx₂) +
        (∑ idx₂, (sixTermMatI hl hJ (wtPM_pos hl hJ₀ hJ τ b) idx₁ idx₂ - (nativeMatI hl h idx₁ idx₂ : ℂ)) * ξ.val idx₂) +
        (∑ idx₂, (sixTermMatA1 hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ - (nativeMatA1 hl h θ idx₁ idx₂ : ℂ)) * ξ.val idx₂) +
        (∑ idx₂, (sixTermMatA2 hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ - (nativeMatA2 hl h θ idx₁ idx₂ : ℂ)) * ξ.val idx₂) +
        (∑ idx₂, (sixTermMatB hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ - (nativeMatB hl h θ idx₁ idx₂ : ℂ)) * ξ.val idx₂) +
        (∑ idx₂, sixTermMatOddA hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ * ξ.val idx₂) +
        (∑ idx₂, sixTermMatOddB hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ * ξ.val idx₂) := by
    funext idx₁
    change opOfBilinRaw (modelDerivForm hl (D := D) hJ nCell m) ξ.val idx₁ -
        ∑ idx₂, (rawTMat hl h θ idx₁ idx₂ : ℂ) * ξ.val idx₂ = _
    simp_rw [rawTMat_eq_sum_four hl h θ, sixTermMatAll, Complex.ofReal_add]
    simp_rw [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hvec_split]
  have htri : hsNorm s (fun idx₁ : HeadIdx4 h =>
        (opOfBilinRaw (modelDerivForm hl (D := D) hJ nCell m) ξ.val idx₁ -
          ∑ idx₂, sixTermMatAll hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ * ξ.val idx₂) +
        (∑ idx₂, (sixTermMatI hl hJ (wtPM_pos hl hJ₀ hJ τ b) idx₁ idx₂ - (nativeMatI hl h idx₁ idx₂ : ℂ)) * ξ.val idx₂) +
        (∑ idx₂, (sixTermMatA1 hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ - (nativeMatA1 hl h θ idx₁ idx₂ : ℂ)) * ξ.val idx₂) +
        (∑ idx₂, (sixTermMatA2 hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ - (nativeMatA2 hl h θ idx₁ idx₂ : ℂ)) * ξ.val idx₂) +
        (∑ idx₂, (sixTermMatB hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ - (nativeMatB hl h θ idx₁ idx₂ : ℂ)) * ξ.val idx₂) +
        (∑ idx₂, sixTermMatOddA hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ * ξ.val idx₂) +
        (∑ idx₂, sixTermMatOddB hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ * ξ.val idx₂)) ≤
      hsNorm s (fun idx₁ => opOfBilinRaw (modelDerivForm hl (D := D) hJ nCell m) ξ.val idx₁ -
        ∑ idx₂, sixTermMatAll hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ * ξ.val idx₂) +
      hsNorm s (fun idx₁ => ∑ idx₂, (sixTermMatI hl hJ (wtPM_pos hl hJ₀ hJ τ b) idx₁ idx₂ - (nativeMatI hl h idx₁ idx₂ : ℂ)) * ξ.val idx₂) +
      hsNorm s (fun idx₁ => ∑ idx₂, (sixTermMatA1 hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ - (nativeMatA1 hl h θ idx₁ idx₂ : ℂ)) * ξ.val idx₂) +
      hsNorm s (fun idx₁ => ∑ idx₂, (sixTermMatA2 hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ - (nativeMatA2 hl h θ idx₁ idx₂ : ℂ)) * ξ.val idx₂) +
      hsNorm s (fun idx₁ => ∑ idx₂, (sixTermMatB hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ - (nativeMatB hl h θ idx₁ idx₂ : ℂ)) * ξ.val idx₂) +
      hsNorm s (fun idx₁ => ∑ idx₂, sixTermMatOddA hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ * ξ.val idx₂) +
      hsNorm s (fun idx₁ => ∑ idx₂, sixTermMatOddB hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ * ξ.val idx₂) := by
    refine (hsNorm_add_le s _ _).trans (add_le_add ?_ le_rfl)
    refine (hsNorm_add_le s _ _).trans (add_le_add ?_ le_rfl)
    refine (hsNorm_add_le s _ _).trans (add_le_add ?_ le_rfl)
    refine (hsNorm_add_le s _ _).trans (add_le_add ?_ le_rfl)
    refine (hsNorm_add_le s _ _).trans (add_le_add ?_ le_rfl)
    exact hsNorm_add_le s _ _
  have bFast := hfast hD hJ₀ hJ hJ₀D hτ hb hθ1 nCell hnn hsum m hm_cyc hm1 hm2 hm4_rev h ξ.val
  have bI := hI hJ₀ hJ hτ hb hθ1 h ξ.val
  have bA1 := hA1 hJ₀ hJ hτ hb hθ1 m hε4 hm4 h ξ.val
  have bA2 := hA2 hJ₀ hJ hτ hb hθ1 m hε4 hm4 h ξ.val
  have bB := hB hJ₀ hJ hτ hb hθ1 m hε4 hε6 hm4 hm6 h ξ.val
  have boA := hoA hJ₀ hJ hτ hb hθ1 m hε3 hm3 h ξ.val
  have boB := hoB hJ₀ hJ hτ hb hθ1 m hε3 hm3 h ξ.val
  -- Common dominance inequalities:
  let E_slow : ℝ := θ ^ (-(4 * s + 19 : ℤ)) * (ε_3 ^ 2 + ε_4 + ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹)
  let E_fast : ℝ := ((h : ℝ) + 1) ^ (4 * s + 37) * (1 + ε_3 ^ 2 + ε_4 ^ 2 + ε_6) *
    (δ_PM + coarseMeshDiam hl hJ + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + (J : ℝ)⁻¹)
  have hθnn := zpow_nonneg hθpos.le (-(4 * s + 19 : ℤ))
  have hθ1_ge : (1 : ℝ) ≤ θ ^ (-(4 * s + 19 : ℤ)) := by
    rw [_root_.zpow_neg]; exact (one_le_inv₀ (zpow_pos hθpos _)).mpr (by exact_mod_cast pow_le_one₀ hθpos.le hθ1)
  have hθ16 : θ ^ (-(4 * s + 16 : ℤ)) ≤ θ ^ (-(4 * s + 19 : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg]; exact inv_anti₀ (zpow_pos hθpos _) (by exact_mod_cast pow_le_pow_of_le_one hθpos.le hθ1 (by omega : 4 * s + 16 ≤ 4 * s + 19))
  have hθ18 : θ ^ (-(4 * s + 18 : ℤ)) ≤ θ ^ (-(4 * s + 19 : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg]; exact inv_anti₀ (zpow_pos hθpos _) (by exact_mod_cast pow_le_pow_of_le_one hθpos.le hθ1 (by omega : 4 * s + 18 ≤ 4 * s + 19))
  have hH16 : ((h : ℝ) + 1) ^ (4 * s + 16) ≤ ((h : ℝ) + 1) ^ (4 * s + 37) := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) h]) (by omega)
  have hH19 : ((h : ℝ) + 1) ^ (4 * s + 19) ≤ ((h : ℝ) + 1) ^ (4 * s + 37) := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) h]) (by omega)
  have hH34 : ((h : ℝ) + 1) ^ (4 * s + 34) ≤ ((h : ℝ) + 1) ^ (4 * s + 37) := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) h]) (by omega)
  have hH_nn : (0 : ℝ) ≤ ((h : ℝ) + 1) ^ (4 * s + 37) := by positivity
  have hd_nn := coarseMeshDiam_nonneg hl hJ; have hd0_nn := coarseMeshDiam_nonneg hl hJ₀
  have hδ_nn : 0 ≤ δ_PM := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hξnn := hsNorm_nonneg s ξ.val
  have hε3_sq : 0 ≤ ε_3 ^ 2 := sq_nonneg ε_3
  have hε4_sq : 0 ≤ ε_4 ^ 2 := sq_nonneg ε_4
  have hτinv : 0 ≤ τ⁻¹ := by positivity
  have hε4_le : 1 + ε_4 ≤ 2 * (1 + ε_3 ^ 2 + ε_4 ^ 2 + ε_6) := by linarith [sq_nonneg (ε_4 - 1)]
  have hd0_sq : coarseMeshDiam hl hJ₀ ^ 2 ≤ C_w1 * coarseMeshDiam hl hJ₀ := by
    have hle := coarseMeshDiam_le_widthConst hl hJ₀
    have h1 : coarseMeshDiam hl hJ₀ ≤ C_w1 := hle.trans (by dsimp only [C_w1]; linarith [le_max_left (quantileWidthConst hl) 1])
    rw [sq]; exact mul_le_mul_of_nonneg_right h1 hd0_nn
  have hCw1_ge1 : (1 : ℝ) ≤ C_w1 := by dsimp only [C_w1]; linarith [le_max_right (quantileWidthConst hl) 1]
  have hEs_nn : 0 ≤ E_slow := mul_nonneg hθnn (by linarith)
  have hEf_nn : 0 ≤ E_fast := by
    dsimp only [E_fast]
    have h1 : 0 ≤ (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
    have h2 : 0 ≤ (J : ℝ)⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg hH_nn (by linarith)) (by linarith)
  have h_fast_dom : C_fast * ((h : ℝ) + 1) ^ (4 * s + 16) * (1 + ε_3 ^ 2 + ε_4 ^ 2 + ε_6) *
      (δ_PM + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + (J : ℝ)⁻¹) * hsNorm s ξ.val ≤ C_fast * (E_slow + E_fast) * hsNorm s ξ.val := by
    have h1 : ((h : ℝ) + 1) ^ (4 * s + 16) * (1 + ε_3 ^ 2 + ε_4 ^ 2 + ε_6) * (δ_PM + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + (J : ℝ)⁻¹) ≤ E_fast := by
      dsimp only [E_fast]
      have ha : 0 ≤ 1 + ε_3 ^ 2 + ε_4 ^ 2 + ε_6 := by linarith
      have hb1 : 0 ≤ δ_PM + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + (J : ℝ)⁻¹ := by positivity
      have hb2 : δ_PM + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + (J : ℝ)⁻¹ ≤ δ_PM + coarseMeshDiam hl hJ + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + (J : ℝ)⁻¹ := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_right hH16 ha) hb2 hb1 (mul_nonneg hH_nn ha)
    have h2 := mul_le_mul_of_nonneg_left (by linarith : ((h : ℝ) + 1) ^ (4 * s + 16) * (1 + ε_3 ^ 2 + ε_4 ^ 2 + ε_6) * (δ_PM + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + (J : ℝ)⁻¹) ≤ E_slow + E_fast) (mul_nonneg hCfast_pos.le hξnn)
    linarith
  have h_I_dom : C_I * (τ⁻¹ + ((h : ℝ) + 1) ^ (4 * s + 19) * coarseMeshDiam hl hJ) * hsNorm s ξ.val ≤
      C_I * (E_slow + E_fast) * hsNorm s ξ.val := by
    have h1 : τ⁻¹ ≤ E_slow := by
      dsimp only [E_slow]
      calc τ⁻¹ = 1 * τ⁻¹ := (one_mul _).symm
        _ ≤ θ ^ (-(4 * s + 19 : ℤ)) * (ε_3 ^ 2 + ε_4 + ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹) :=
            mul_le_mul hθ1_ge (by linarith) hτinv hθnn
    have h2 : ((h : ℝ) + 1) ^ (4 * s + 19) * coarseMeshDiam hl hJ ≤ E_fast := by
      dsimp only [E_fast]
      have ha : (1 : ℝ) ≤ 1 + ε_3 ^ 2 + ε_4 ^ 2 + ε_6 := by linarith
      have hb : coarseMeshDiam hl hJ ≤ δ_PM + coarseMeshDiam hl hJ + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + (J : ℝ)⁻¹ := by
        have hdj : (0 : ℝ) ≤ (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
        have hj : (0 : ℝ) ≤ (J : ℝ)⁻¹ := by positivity
        linarith
      calc ((h : ℝ) + 1) ^ (4 * s + 19) * coarseMeshDiam hl hJ
          ≤ (((h : ℝ) + 1) ^ (4 * s + 37) * 1) * coarseMeshDiam hl hJ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hH19 hd_nn
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left ha hH_nn) hb hd_nn (mul_nonneg hH_nn (by linarith))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCI_pos.le) hξnn)
  have h_A_dom : ∀ {C_A : ℝ} (_ : 0 < C_A),
      C_A * (θ ^ (-(4 * s + 18 : ℤ)) * (ε_4 + coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) +
             ((h : ℝ) + 1) ^ (4 * s + 37) * (1 + ε_4) * coarseMeshDiam hl hJ) * hsNorm s ξ.val ≤
      C_A * (C_w1 + 1) * (E_slow + E_fast) * hsNorm s ξ.val := by
    intro C_A hCA
    have h1 : θ ^ (-(4 * s + 18 : ℤ)) * (ε_4 + coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) ≤ (C_w1 + 1) * E_slow := by
      dsimp only [E_slow]
      have hb1 : ε_4 + τ⁻¹ ≤ (C_w1 + 1) * (ε_4 + τ⁻¹) := le_mul_of_one_le_left (add_nonneg hε4 hτinv) (by linarith)
      have hb2 : coarseMeshDiam hl hJ₀ ^ 2 ≤ (C_w1 + 1) * coarseMeshDiam hl hJ₀ :=
        hd0_sq.trans (mul_le_mul_of_nonneg_right (by linarith) hd0_nn)
      have hb3 : 0 ≤ (C_w1 + 1) * (ε_3 ^ 2 + ε_4 ^ 2 + ε_6) := mul_nonneg (by linarith) (by linarith)
      have hb : ε_4 + coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹ ≤ (C_w1 + 1) * (ε_3 ^ 2 + ε_4 + ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹) := by linarith
      calc _ ≤ θ ^ (-(4 * s + 19 : ℤ)) * ((C_w1 + 1) * (ε_3 ^ 2 + ε_4 + ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹)) :=
            mul_le_mul hθ18 hb (add_nonneg (add_nonneg hε4 (sq_nonneg _)) hτinv) hθnn
        _ = _ := by ring
    have h2 : ((h : ℝ) + 1) ^ (4 * s + 37) * (1 + ε_4) * coarseMeshDiam hl hJ ≤ (C_w1 + 1) * E_fast := by
      dsimp only [E_fast]
      have h2' : 1 + ε_4 ≤ (C_w1 + 1) * (1 + ε_3 ^ 2 + ε_4 ^ 2 + ε_6) :=
        hε4_le.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      have hb : coarseMeshDiam hl hJ ≤ δ_PM + coarseMeshDiam hl hJ + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + (J : ℝ)⁻¹ := by
        have hdj : (0 : ℝ) ≤ (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
        have hj : (0 : ℝ) ≤ (J : ℝ)⁻¹ := by positivity
        linarith
      calc ((h : ℝ) + 1) ^ (4 * s + 37) * (1 + ε_4) * coarseMeshDiam hl hJ
          ≤ ((h : ℝ) + 1) ^ (4 * s + 37) * ((C_w1 + 1) * (1 + ε_3 ^ 2 + ε_4 ^ 2 + ε_6)) *
              (δ_PM + coarseMeshDiam hl hJ + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + (J : ℝ)⁻¹) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2' hH_nn) hb hd_nn (mul_nonneg hH_nn (mul_nonneg (by linarith) (by linarith)))
        _ = _ := by ring
    calc _ ≤ C_A * ((C_w1 + 1) * E_slow + (C_w1 + 1) * E_fast) * hsNorm s ξ.val :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCA.le) hξnn
      _ = _ := by ring
  have h_B_dom : C_B * (θ ^ (-(4 * s + 19 : ℤ)) * (ε_4 + ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹) +
      ((h : ℝ) + 1) ^ (4 * s + 34) * (1 + ε_4 ^ 2 + ε_6) * coarseMeshDiam hl hJ) * hsNorm s ξ.val ≤
      C_B * (E_slow + E_fast) * hsNorm s ξ.val := by
    have h1 : θ ^ (-(4 * s + 19 : ℤ)) * (ε_4 + ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹) ≤ E_slow := by
      dsimp only [E_slow]; exact mul_le_mul_of_nonneg_left (by linarith) hθnn
    have h2 : ((h : ℝ) + 1) ^ (4 * s + 34) * (1 + ε_4 ^ 2 + ε_6) * coarseMeshDiam hl hJ ≤ E_fast := by
      dsimp only [E_fast]
      have ha : 1 + ε_4 ^ 2 + ε_6 ≤ 1 + ε_3 ^ 2 + ε_4 ^ 2 + ε_6 := by linarith
      have hb : coarseMeshDiam hl hJ ≤ δ_PM + coarseMeshDiam hl hJ + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + (J : ℝ)⁻¹ := by
        have hdj : (0 : ℝ) ≤ (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
        have hj : (0 : ℝ) ≤ (J : ℝ)⁻¹ := by positivity
        linarith
      exact mul_le_mul (mul_le_mul hH34 ha (by linarith) hH_nn) hb hd_nn (mul_nonneg hH_nn (by linarith))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCB_pos.le) hξnn
  have h_odd_dom : ∀ {C_o : ℝ} (_ : 0 < C_o),
      C_o * ε_3 ^ 2 * (θ ^ (-(4 * s + 16 : ℤ)) + ((h : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl hJ) * hsNorm s ξ.val ≤
      C_o * (E_slow + E_fast) * hsNorm s ξ.val := by
    intro C_o hCo
    have h1 : ε_3 ^ 2 * θ ^ (-(4 * s + 16 : ℤ)) ≤ E_slow := by
      dsimp only [E_slow]
      calc ε_3 ^ 2 * θ ^ (-(4 * s + 16 : ℤ)) ≤ ε_3 ^ 2 * θ ^ (-(4 * s + 19 : ℤ)) := mul_le_mul_of_nonneg_left hθ16 hε3_sq
        _ = θ ^ (-(4 * s + 19 : ℤ)) * ε_3 ^ 2 := mul_comm _ _
        _ ≤ θ ^ (-(4 * s + 19 : ℤ)) * (ε_3 ^ 2 + ε_4 + ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹) :=
            mul_le_mul_of_nonneg_left (by linarith) hθnn
    have h2 : ε_3 ^ 2 * (((h : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl hJ) ≤ E_fast := by
      dsimp only [E_fast]
      have ha : ε_3 ^ 2 ≤ 1 + ε_3 ^ 2 + ε_4 ^ 2 + ε_6 := by linarith
      have hb : coarseMeshDiam hl hJ ≤ δ_PM + coarseMeshDiam hl hJ + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + (J : ℝ)⁻¹ := by
        have hdj : (0 : ℝ) ≤ (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
        have hj : (0 : ℝ) ≤ (J : ℝ)⁻¹ := by positivity
        linarith
      calc ε_3 ^ 2 * (((h : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl hJ)
          = (((h : ℝ) + 1) ^ (4 * s + 37) * ε_3 ^ 2) * coarseMeshDiam hl hJ := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left ha hH_nn) hb hd_nn (mul_nonneg hH_nn (by linarith))
    calc C_o * ε_3 ^ 2 * (θ ^ (-(4 * s + 16 : ℤ)) + ((h : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl hJ) * hsNorm s ξ.val
        = C_o * (ε_3 ^ 2 * θ ^ (-(4 * s + 16 : ℤ)) + ε_3 ^ 2 * (((h : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl hJ)) * hsNorm s ξ.val := by ring
      _ ≤ C_o * (E_slow + E_fast) * hsNorm s ξ.val :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCo.le) hξnn
  have hsum_all := htri.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (bFast.trans h_fast_dom) (bI.trans h_I_dom)) (bA1.trans (h_A_dom hCA1_pos)))
    (bA2.trans (h_A_dom hCA2_pos))) (bB.trans h_B_dom)) (boA.trans (h_odd_dom hCoA_pos))) (boB.trans (h_odd_dom hCoB_pos)))
  refine hsum_all.trans ?_
  have hle_c : C_fast + C_I + C_A1 * (C_w1 + 1) + C_A2 * (C_w1 + 1) + C_B + C_oA + C_oB ≤ C_op := by
    dsimp only [C_op]; linarith
  have hpos_all : 0 ≤ (E_slow + E_fast) * hsNorm s ξ.val := mul_nonneg (add_nonneg hEs_nn hEf_nn) hξnn
  have h1 := mul_le_mul_of_nonneg_right hle_c hpos_all
  change C_fast * (E_slow + E_fast) * hsNorm s ξ.val + C_I * (E_slow + E_fast) * hsNorm s ξ.val +
      C_A1 * (C_w1 + 1) * (E_slow + E_fast) * hsNorm s ξ.val + C_A2 * (C_w1 + 1) * (E_slow + E_fast) * hsNorm s ξ.val +
      C_B * (E_slow + E_fast) * hsNorm s ξ.val + C_oA * (E_slow + E_fast) * hsNorm s ξ.val +
      C_oB * (E_slow + E_fast) * hsNorm s ξ.val ≤ C_op * (E_slow + E_fast) * hsNorm s ξ.val
  generalize (E_slow + E_fast) = E at h1 ⊢
  generalize hsNorm s ξ.val = N at h1 ⊢
  linarith

/-- **Master `HsOp s h` Operator-Norm Comparison (`modelDerivHsOp` vs `cyclicTOpHs`):**
lifts `modelDerivOp_sub_cyclicTOp_hs_le` directly to `‖modelDerivHsOp ... - cyclicTOpHs hl s h (τ * b)‖`. -/
theorem modelDerivHsOp_sub_cyclicTOpHs_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_op : ℝ, 0 < C_op ∧ ∀ {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
      (hJ₀D : J₀ ∣ D) {τ b : ℝ}, 1 ≤ τ → 0 < b → τ * b ≤ 1 →
      ∀ (nCell : Fin J₀ × Fin J → ℝ) (hnn : ∀ z, 0 ≤ nCell z) (hsum : (∑ z, nCell z) = (D : ℝ))
      (m : List (Fin J₀) → ℂ)
      (hm_cyc : ∀ L₁ L₂, m (L₁ ++ L₂) = m (L₂ ++ L₁))
      (hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
      (hm2 : ∀ α β : Fin J₀, normCumulantArray J₀ m 2 ![α, β] =
        1 - if α = β then (((D / J₀ : ℕ) : ℝ) ^ 2 : ℂ)⁻¹ else 0)
      (hm4_rev : ∀ α₀ α₁ α₂ α₃ : Fin J₀,
        normCumulantArray J₀ m 4 ![α₀, α₃, α₂, α₁] = star (normCumulantArray J₀ m 4 ![α₀, α₁, α₂, α₃]))
      (h : ℕ),
        let ε_3 := projEntryNorm (normCumulantArray J₀ m 3)
        let ε_4 := projEntryNorm (fun αs => normCumulantArray J₀ m 4 αs - nativeCumulantCellAvg hl hJ₀ 4 αs)
        let ε_6 := projEntryNorm (fun αs => normCumulantArray J₀ m 6 αs - nativeCumulantCellAvg hl hJ₀ 6 αs)
        let δ_PM := ∑ u : Fin J₀ × Fin J, |nCell u / (D : ℝ) - wtPM_pos hl hJ₀ hJ τ b u|
        ‖modelDerivHsOp hl (D := D) hJ nCell m s h - cyclicTOpHs hl s h (τ * b)‖ ≤
          C_op *
            ((τ * b) ^ (-(4 * s + 19 : ℤ)) * (ε_3 ^ 2 + ε_4 + ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹) +
             ((h : ℝ) + 1) ^ (4 * s + 37) * (1 + ε_3 ^ 2 + ε_4 ^ 2 + ε_6) *
               (δ_PM + coarseMeshDiam hl hJ + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + (J : ℝ)⁻¹)) := by
  obtain ⟨C_op, hCop_pos, hop⟩ := modelDerivOp_sub_cyclicTOp_hs_le hl s
  refine ⟨C_op, hCop_pos, fun {D J₀ J} hD hJ₀ hJ hJ₀D {τ b} hτ hb hθ1 nCell hnn hsum m hm_cyc hm1 hm2 hm4_rev h => ?_⟩
  intro ε_3 ε_4 ε_6 δ_PM
  unfold modelDerivHsOp cyclicTOpHs
  rw [← hsOpOfLinearMap_sub]
  refine hsOpOfLinearMap_opNorm_le _ ?_ fun u => ?_
  · have hθpos : 0 < τ * b := mul_pos (by linarith) hb
    have hθnn := zpow_nonneg hθpos.le (-(4 * s + 19 : ℤ))
    have hε4 := projEntryNorm_nonneg (fun αs => normCumulantArray J₀ m 4 αs - nativeCumulantCellAvg hl hJ₀ 4 αs)
    have hε6 := projEntryNorm_nonneg (fun αs => normCumulantArray J₀ m 6 αs - nativeCumulantCellAvg hl hJ₀ 6 αs)
    have hd0 := coarseMeshDiam_nonneg hl hJ₀; have hd := coarseMeshDiam_nonneg hl hJ
    have hδ : 0 ≤ δ_PM := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : 0 ≤ ε_3 ^ 2 + ε_4 + ε_4 ^ 2 + ε_6 + coarseMeshDiam hl hJ₀ + τ⁻¹ := by positivity
    have h2 : 0 ≤ 1 + ε_3 ^ 2 + ε_4 ^ 2 + ε_6 := by positivity
    have h3 : 0 ≤ δ_PM + coarseMeshDiam hl hJ + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + (J : ℝ)⁻¹ := by positivity
    positivity
  · exact hop hD hJ₀ hJ hJ₀D hτ hb hθ1 nCell hnn hsum m hm_cyc hm1 hm2 hm4_rev h u

end MasterExports

end SixBirdsBH.Replica.Gravitational.WallChart
