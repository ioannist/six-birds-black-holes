import SixBirdsBH.Replica.Gravitational.WallChartResponseOp1

/-!
# M4B.3 Derivative Operator — Part 2: `A1`, `A2`, `B` Zero-`h`-Loss Bounds and Master `modelDerivOp → cyclicTOp` Theorem

Completes the zero-`h`-loss, zero-`J₀`-loss `H^s → H^s` comparison of the finite conditional-NC
derivative operator `modelDerivOp` against the native cyclic response operator `cyclicTOp hl h (τ * b)`:

1. **Section 1 (`nativeCumulantCellAvg` Symmetries, `markovKernelPow` Chebyshev Series & 1D/4D Schur Helpers):**
   - `nativeCumulantCellAvg_perm`, `nativeCumulantCellAvg_four_A1`, `nativeCumulantCellAvg_six_B`,
     `nativeCumulantCellAvg_conj`,
   - `qHermiteCoeff_eq_tsum_cheb`, `markovKernelPow_eq_tsum_cheb`,
   - `nativePairKernel_weighted_schur`, `nativeSharedPairKernel_weighted_schur`,
   - `pmPairKernel_dot1_weighted_schur`, `pmPairKernel_dot2_weighted_schur`,
   - `pmCellCoeff_dot1_weighted_l1_le`, `native1DCoeff_weighted_l1_le`,
   - `rank1_sub_1d_weighted_schur` and `tensor4_sub_hs_op_bound`.
2. **Section 2 (Fixed-Slot 6-Variable Zero-`h`-Loss, Zero-`J₀`-Loss `H^s → H^s` Bound `sixVar_wtPM_hs_op_le`):**
   - Discharges the `ε_6 + (1 + ε_4) * ε_4` cumulant error in `sixTermMatB`.
3. **Section 3 (Unified `A1` / `A2` Zero-`h`-Loss Comparison `sixTerms_A1_sub_native_hs_le` & `sixTerms_A2_sub_native_hs_le`):**
   - Uses `pmPairKernel_dot1_sub_native_weighted_schur` (at `q = qs j` and at `q = 0` for the uncoupled coordinate)
     and `pmCellCoeff_native_dot_sub_le` via `tensor4_sub_hs_op_bound`.
4. **Section 4 (`B` Zero-`h`-Loss Comparison `sixTerms_B_sub_native_hs_le`):**
   - Preserves Kill Criterion #4 (shared old endpoints `(u, v)` BEFORE `P_θ`) via
     `pmPairKernel_dot2_sub_native_weighted_schur` and `nativeSharedPairKernel`.
5. **Section 5 (Master Exports `modelDerivOp_sub_cyclicTOp_hs_le` & `modelDerivHsOp_sub_cyclicTOpHs_le`):**
   - Strictly separates `E_slow` (`(τ * b)^{-(4*s + 24)} * (ε_3^2 + ε_4 + ε_4^2 + ε_6 + d₀ + τ⁻¹)`, ZERO `h, J, J₀, D/n_*`)
     from `E_fast` (`(h + 1)^{4*s + 37} * (1 + ε_3^2 + ε_4^2 + ε_6) * (δ_PM + d_fine + n₀⁻² + J⁻¹)`).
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

set_option maxHeartbeats 400000

/-- Fast helper replacing `nlinarith` inside large theorems: `(a + b + 1 : ℝ) ≤ (a + 1) * (b + 1)`. -/
theorem nat_add_succ_le_mul_succ (a b : ℕ) :
    ((a + b + 1 : ℕ) : ℝ) ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) := by
  have h : a + b + 1 ≤ (a + 1) * (b + 1) := by nlinarith
  exact_mod_cast h

/-- Fast helper replacing `nlinarith`: if `p ≤ a + b` then `(p + 1 : ℝ) ≤ (a + 1) * (b + 1)`. -/
theorem nat_succ_le_mul_succ_of_le {p a b : ℕ} (h : p ≤ a + b) :
    ((p : ℝ) + 1) ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) := by
  have h1 : p + 1 ≤ (a + 1) * (b + 1) := by nlinarith
  exact_mod_cast h1

/-! ### Section 1: `nativeCumulantCellAvg` Symmetries, `markovKernelPow` Expansion, and Schur Helpers -/

section SymAndSchurHelpers

/-- Permutation invariance of `nativeCumulantCellAvg hl hJ₀ k` for any `σ` preserving `nativeQCumulantDensity`. -/
theorem nativeCumulantCellAvg_perm {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {k : ℕ} (σ : Equiv.Perm (Fin k))
    (hQ : ∀ xs : Fin k → ℝ, nativeQCumulantDensity hl (xs ∘ σ) = nativeQCumulantDensity hl xs)
    (αs : Fin k → Fin J₀) :
    nativeCumulantCellAvg hl hJ₀ k (αs ∘ σ) = nativeCumulantCellAvg hl hJ₀ k αs := by
  unfold nativeCumulantCellAvg
  by_cases hk : k = 0
  · simp [hk]
  · simp only [if_neg hk]
    congr 1; congr 1
    rw [← qLaw_pi_perm_eq hl σ (fun xs => nativeQCumulantDensity hl xs *
      ∏ i : Fin k, coarseCellInd hl hJ₀ ((αs ∘ σ) i) (xs i))]
    refine integral_congr_ae (Eventually.of_forall fun xs => ?_)
    dsimp only [Function.comp_apply]
    rw [hQ xs, Equiv.prod_comp σ (fun j : Fin k => coarseCellInd hl hJ₀ (αs j) (xs j))]

/-- Exact `k = 4` reflection-shift symmetry: `κ₄^avg(a, d, c, b) = κ₄^avg(a, b, c, d)`. -/
theorem nativeCumulantCellAvg_four_A1 {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (a b c d : Fin J₀) :
    nativeCumulantCellAvg hl hJ₀ 4 ![a, d, c, b] = nativeCumulantCellAvg hl hJ₀ 4 ![a, b, c, d] := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 3
  have hQ : ∀ xs : Fin 4 → ℝ, nativeQCumulantDensity hl (xs ∘ σ) = nativeQCumulantDensity hl xs := fun xs => by
    have h1 : xs ∘ σ = ![xs 0, xs 3, xs 2, xs 1] := by funext i; fin_cases i <;> rfl
    have h2 : xs = ![xs 0, xs 1, xs 2, xs 3] := by funext i; fin_cases i <;> rfl
    rw [h1, h2]
    calc nativeQCumulantDensity hl ![xs 0, xs 3, xs 2, xs 1]
        = nativeQCumulantDensity hl ![xs 3, xs 2, xs 1, xs 0] := (nativeQCumulant_four_cyc_shift hl _ _ _ _).symm
      _ = nativeQCumulantDensity hl ![xs 0, xs 1, xs 2, xs 3] := nativeQCumulant_four_rev hl _ _ _ _
  have hα : (![a, b, c, d] : Fin 4 → Fin J₀) ∘ σ = ![a, d, c, b] := by funext i; fin_cases i <;> rfl
  rw [← hα]
  exact nativeCumulantCellAvg_perm hl hJ₀ σ hQ ![a, b, c, d]

/-- Exact `k = 6` reflection-shift symmetry for `sixTermMatB`:
`κ₆^avg(x₀, y₁, y₂, x₃, x₂, x₁) = κ₆^avg(x₀, x₁, x₂, x₃, y₂, y₁)`. -/
theorem nativeCumulantCellAvg_six_B {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (x₀ x₁ x₂ x₃ y₁ y₂ : Fin J₀) :
    nativeCumulantCellAvg hl hJ₀ 6 ![x₀, y₁, y₂, x₃, x₂, x₁] =
      nativeCumulantCellAvg hl hJ₀ 6 ![x₀, x₁, x₂, x₃, y₂, y₁] := by
  let σ : Equiv.Perm (Fin 6) := Equiv.swap 1 5 * Equiv.swap 2 4
  have hQ : ∀ xs : Fin 6 → ℝ, nativeQCumulantDensity hl (xs ∘ σ) = nativeQCumulantDensity hl xs := fun xs => by
    have h1 : xs ∘ σ = ![xs 0, xs 5, xs 4, xs 3, xs 2, xs 1] := by
      funext i; fin_cases i <;> simp [σ, Equiv.swap_apply_def]
    have h2 : xs = ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] := by funext i; fin_cases i <;> rfl
    rw [h1, h2]
    calc nativeQCumulantDensity hl ![xs 0, xs 5, xs 4, xs 3, xs 2, xs 1]
        = nativeQCumulantDensity hl ![xs 5, xs 4, xs 3, xs 2, xs 1, xs 0] :=
            (nativeQCumulant_six_cyc_shift hl _ _ _ _ _ _).symm
      _ = nativeQCumulantDensity hl ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] :=
            nativeQCumulant_six_rev hl _ _ _ _ _ _
  have hα : (![x₀, x₁, x₂, x₃, y₂, y₁] : Fin 6 → Fin J₀) ∘ σ = ![x₀, y₁, y₂, x₃, x₂, x₁] := by
    funext i; fin_cases i <;> simp [σ, Equiv.swap_apply_def]
  rw [← hα]
  exact nativeCumulantCellAvg_perm hl hJ₀ σ hQ ![x₀, x₁, x₂, x₃, y₂, y₁]

/-- `nativeCumulantCellAvg` is real-valued, hence fixed under `star`. -/
theorem nativeCumulantCellAvg_conj {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (k : ℕ) (αs : Fin k → Fin J₀) :
    star (nativeCumulantCellAvg hl hJ₀ k αs) = nativeCumulantCellAvg hl hJ₀ k αs := by
  unfold nativeCumulantCellAvg
  split_ifs
  · simp
  · rw [Complex.star_def, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_ofReal]

/-- Exact `q`-Hermite coefficient of any `ChebRep` function `f` as an absolutely summable Chebyshev `tsum`. -/
theorem qHermiteCoeff_eq_tsum_cheb {lam : ℝ} (hl : 0 < lam) {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (c : ChebRep lam k (chebR lam) f) (qs : Fin k → ℕ) :
    qHermiteCoeff hl f qs =
      ∑' ps : Fin k → ℕ, c.coeff ps * ∏ i : Fin k, chebToQHCoeff hl (ps i) (qs i) := by
  let μ : Measure ℝ := qLaw hl
  let μk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => μ
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : IsProbabilityMeasure μk := inferInstance
  have hR : 1 < chebR lam := chebR_gt_one hl
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let Mq : ℝ := (qHermiteConst lam) ^ k * ∏ i : Fin k, ((qs i : ℝ) + 1)
  have hMq_nn : 0 ≤ Mq := by dsimp only [Mq]; positivity
  let g (ps : Fin k → ℕ) (xs : Fin k → ℝ) : ℝ :=
    (c.coeff ps * ∏ i : Fin k, (T ℝ (ps i : ℤ)).eval (xs i / bohrRawRadius lam)) *
      ∏ i : Fin k, orthoQHermite lam (qs i) (xs i)
  have hI_ae : ∀ᵐ xs : Fin k → ℝ ∂μk, ∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
    have h1 : ∀ i : Fin k, ∀ᵐ xs : Fin k → ℝ ∂μk, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun i =>
      (MeasureTheory.measurePreserving_eval (fun _ : Fin k => μ) i).quasiMeasurePreserving.ae (qLaw_ae_mem_Icc hl)
    exact ae_all_iff.mpr h1
  have hg_meas : ∀ ps : Fin k → ℕ, AEStronglyMeasurable (g ps) μk := fun ps => by
    refine ((continuous_const.mul (continuous_finset_prod _ fun i _ =>
      ((T ℝ (ps i : ℤ)).continuous).comp ((continuous_apply i).div_const _))).mul
      (continuous_finset_prod _ fun i _ => (orthoQHermite_continuous lam (qs i)).comp (continuous_apply i))).aestronglyMeasurable
  have hg_bd : ∀ ps : Fin k → ℕ, ∀ᵐ xs : Fin k → ℝ ∂μk, ‖g ps xs‖ ≤ |c.coeff ps| * Mq := fun ps =>
    hI_ae.mono fun xs hxs => by
      dsimp only [g]; rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
      have hT : (∏ i : Fin k, |(T ℝ (ps i : ℤ)).eval (xs i / bohrRawRadius lam)|) ≤ 1 :=
        Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
          abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs i)
      have hE : (∏ i : Fin k, |orthoQHermite lam (qs i) (xs i)|) ≤ Mq := by
        dsimp only [Mq]
        calc ∏ i : Fin k, |orthoQHermite lam (qs i) (xs i)|
            ≤ ∏ i : Fin k, (qHermiteConst lam * ((qs i : ℝ) + 1)) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => orthoQHermite_abs_le hl (qs i) (hxs i)
          _ = (qHermiteConst lam) ^ k * ∏ i : Fin k, ((qs i : ℝ) + 1) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      calc |c.coeff ps| * _ * _ ≤ (|c.coeff ps| * 1) * Mq :=
            mul_le_mul (mul_le_mul_of_nonneg_left hT (abs_nonneg _)) hE (by positivity) (by positivity)
        _ = |c.coeff ps| * Mq := by rw [mul_one]
  have hg_int : ∀ ps : Fin k → ℕ, Integrable (g ps) μk := fun ps =>
    Integrable.of_bound (hg_meas ps) (|c.coeff ps| * Mq) (hg_bd ps)
  have hsum_c : Summable (fun ps : Fin k → ℕ => |c.coeff ps|) := by
    refine c.summable_weighted.of_nonneg_of_le (fun _ => abs_nonneg _) fun ps => ?_
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR.le)
  have hsum_norm : Summable (fun ps : Fin k → ℕ => ∫ xs, ‖g ps xs‖ ∂μk) := by
    refine (hsum_c.mul_right Mq).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) fun ps => ?_
    calc ∫ xs, ‖g ps xs‖ ∂μk ≤ ∫ _xs, (|c.coeff ps| * Mq) ∂μk :=
          integral_mono_ae (hg_int ps).norm (integrable_const _) (hg_bd ps)
      _ = |c.coeff ps| * Mq := by simp [MeasureTheory.integral_const, probReal_univ]
  have hae_eq : (fun xs : Fin k → ℝ => f xs * ∏ i : Fin k, orthoQHermite lam (qs i) (xs i)) =ᵐ[μk]
      fun xs => ∑' ps : Fin k → ℕ, g ps xs :=
    hI_ae.mono fun xs hxs => by
      dsimp only [g]; rw [tsum_mul_right, ← c.eq_eval xs hxs]
  unfold qHermiteCoeff
  rw [integral_congr_ae hae_eq, MeasureTheory.integral_tsum (fun ps => (hg_meas ps)) (by
    refine ne_of_lt (lt_of_le_of_lt
      (ENNReal.tsum_le_tsum (f := fun ps => ∫⁻ a, ‖g ps a‖ₑ ∂μk)
        (g := fun ps => ENNReal.ofReal (|c.coeff ps| * Mq)) fun ps => ?_) ?_)
    · dsimp only
      rw [← ofReal_integral_norm_eq_lintegral_enorm (hg_int ps)]
      exact ENNReal.ofReal_le_ofReal (by
        calc ∫ xs, ‖g ps xs‖ ∂μk ≤ ∫ _xs, (|c.coeff ps| * Mq) ∂μk :=
              integral_mono_ae (hg_int ps).norm (integrable_const _) (hg_bd ps)
          _ = |c.coeff ps| * Mq := by simp [MeasureTheory.integral_const, probReal_univ])
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hsum_c.mul_right Mq)]
      exact ENNReal.ofReal_lt_top)]
  refine tsum_congr fun ps => ?_
  have hrew : g ps = fun xs => c.coeff ps * ∏ i : Fin k,
      ((T ℝ (ps i : ℤ)).eval (xs i / bohrRawRadius lam) * orthoQHermite lam (qs i) (xs i)) := by
    funext xs; dsimp only [g]; rw [mul_assoc, ← Finset.prod_mul_distrib]
  rw [hrew, integral_const_mul,
    MeasureTheory.integral_fintype_prod_eq_prod (f := fun (i : Fin k) (x : ℝ) =>
      (T ℝ (ps i : ℤ)).eval (x / bohrRawRadius lam) * orthoQHermite lam (qs i) x)]
  rfl

/-- Exact Chebyshev-basis expansion of `markovKernelPow hl θ f xs` for any `ChebRep` function `f` and `θ ≥ 0`. -/
theorem markovKernelPow_eq_tsum_cheb {lam : ℝ} (hl : 0 < lam) {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (c : ChebRep lam k (chebR lam) f) {θ : ℝ} (hθ : 0 ≤ θ) {xs : Fin k → ℝ}
    (hxs : ∀ i, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    markovKernelPow hl θ f xs =
      ∑' ps : Fin k → ℕ, c.coeff ps *
        ∏ i : Fin k, ∑ q ∈ Finset.range (ps i + 1),
          chebToQHCoeff hl (ps i) q * Real.exp (-θ * (q : ℝ)) * orthoQHermite lam q (xs i) := by
  have hR : 1 < chebR lam := chebR_gt_one hl
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let g (ps qs : Fin k → ℕ) : ℝ :=
    c.coeff ps * ∏ i : Fin k,
      (chebToQHCoeff hl (ps i) (qs i) * Real.exp (-θ * (qs i : ℝ)) * orthoQHermite lam (qs i) (xs i))
  have hsum_cheb2 : Summable (fun ps : Fin k → ℕ => |c.coeff ps| * ∏ i : Fin k, ((ps i : ℝ) + 1) ^ 2) :=
    chebRep_summable_poly hl c 2
  have hg_abs : Summable (fun p : (Fin k → ℕ) × (Fin k → ℕ) => |g p.1 p.2|) := by
    rw [summable_prod_of_nonneg (fun _ => abs_nonneg _)]
    have hbox : ∀ ps : Fin k → ℕ,
        (∑' qs : Fin k → ℕ, |g ps qs|) ≤
          (qHermiteConst lam) ^ k * (|c.coeff ps| * ∏ i : Fin k, ((ps i : ℝ) + 1) ^ 2) := by
      intro ps
      let box : Finset (Fin k → ℕ) := Fintype.piFinset fun i => Finset.range (ps i + 1)
      have hsupp : ∀ qs, qs ∉ box → |g ps qs| = 0 := fun qs hnot => by
        dsimp only [box] at hnot; rw [Fintype.mem_piFinset] at hnot; push_neg at hnot
        obtain ⟨i, hi⟩ := hnot; rw [Finset.mem_range, not_lt] at hi
        dsimp only [g]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [chebToQHCoeff_eq_zero_of_lt hl (by omega), zero_mul, zero_mul]),
          mul_zero, abs_zero]
      rw [tsum_eq_sum hsupp]
      have hterm : ∀ qs ∈ box, |g ps qs| ≤ |c.coeff ps| * (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ps i : ℝ) + 1) := by
        intro qs hqs
        dsimp only [g]; rw [abs_mul, Finset.abs_prod, mul_assoc |c.coeff ps|]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc ∏ i : Fin k, |chebToQHCoeff hl (ps i) (qs i) * Real.exp (-θ * (qs i : ℝ)) * orthoQHermite lam (qs i) (xs i)|
            ≤ ∏ i : Fin k, (qHermiteConst lam * ((ps i : ℝ) + 1)) := by
              refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
              have hqi : qs i ≤ ps i := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hqs i))
              have hqle : ((qs i : ℝ) + 1) ≤ (ps i : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hqi 1
              have hexp : Real.exp (-θ * (qs i : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (qs i)])
              rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
              calc _ ≤ 1 * 1 * (qHermiteConst lam * ((qs i : ℝ) + 1)) :=
                    mul_le_mul (mul_le_mul (chebToQHCoeff_abs_le_one hl (ps i) (qs i)) hexp (Real.exp_pos _).le zero_le_one)
                      (orthoQHermite_abs_le hl (qs i) (hxs i)) (abs_nonneg _) (by norm_num)
                _ ≤ qHermiteConst lam * ((ps i : ℝ) + 1) := by rw [one_mul, one_mul]; gcongr
          _ = (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ps i : ℝ) + 1) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      calc ∑ qs ∈ box, |g ps qs|
          ≤ ∑ _qs ∈ box, (|c.coeff ps| * (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ps i : ℝ) + 1)) :=
            Finset.sum_le_sum hterm
        _ = (box.card : ℝ) * (|c.coeff ps| * (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ps i : ℝ) + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (qHermiteConst lam) ^ k * (|c.coeff ps| * ∏ i : Fin k, ((ps i : ℝ) + 1) ^ 2) := by
            have hcard : (box.card : ℝ) = ∏ i : Fin k, ((ps i : ℝ) + 1) := by
              dsimp only [box]; rw [Fintype.card_piFinset]; push_cast
              refine Finset.prod_congr rfl fun i _ => by simp
            rw [hcard]
            have hsq : (∏ i : Fin k, ((ps i : ℝ) + 1)) * (∏ i : Fin k, ((ps i : ℝ) + 1)) =
                ∏ i : Fin k, ((ps i : ℝ) + 1) ^ 2 := by
              rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ => (sq _).symm
            calc (∏ i, ((ps i : ℝ) + 1)) * (|c.coeff ps| * (qHermiteConst lam) ^ k * ∏ i, ((ps i : ℝ) + 1))
                = (qHermiteConst lam) ^ k * (|c.coeff ps| * ((∏ i, ((ps i : ℝ) + 1)) * (∏ i, ((ps i : ℝ) + 1)))) := by ring
              _ = _ := by rw [hsq]
    refine ⟨fun ps => summable_of_ne_finset_zero (s := Fintype.piFinset fun i => Finset.range (ps i + 1)) fun qs hnot => ?_,
      (hsum_cheb2.mul_left ((qHermiteConst lam) ^ k)).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) hbox⟩
    rw [Fintype.mem_piFinset] at hnot; push_neg at hnot
    obtain ⟨i, hi⟩ := hnot; rw [Finset.mem_range, not_lt] at hi
    dsimp only [g]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [chebToQHCoeff_eq_zero_of_lt hl (by omega), zero_mul, zero_mul]),
      mul_zero, abs_zero]
  have hg_sum : Summable (fun p : (Fin k → ℕ) × (Fin k → ℕ) => g p.1 p.2) :=
    (hg_abs.congr fun _ => (Real.norm_eq_abs _).symm).of_norm
  have h1 : markovKernelPow hl θ f xs = ∑' qs : Fin k → ℕ, ∑' ps : Fin k → ℕ, g ps qs := by
    unfold markovKernelPow
    refine tsum_congr fun qs => ?_
    rw [qHermiteCoeff_eq_tsum_cheb hl c qs, mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
    refine tsum_congr fun ps => ?_
    dsimp only [g]
    have hexp : Real.exp (-((∑ i : Fin k, qs i : ℕ) : ℝ) * θ) = ∏ i : Fin k, Real.exp (-θ * (qs i : ℝ)) := by
      rw [← Real.exp_sum]; congr 1; push_cast; rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp]
    have hprod : (∏ i : Fin k, Real.exp (-θ * (qs i : ℝ))) *
          ((∏ i : Fin k, chebToQHCoeff hl (ps i) (qs i)) * (∏ i : Fin k, orthoQHermite lam (qs i) (xs i))) =
        ∏ i : Fin k, (chebToQHCoeff hl (ps i) (qs i) * Real.exp (-θ * (qs i : ℝ)) * orthoQHermite lam (qs i) (xs i)) := by
      simp_rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ => by ring
    calc (∏ i, Real.exp (-θ * (qs i : ℝ))) * ((c.coeff ps * ∏ i, chebToQHCoeff hl (ps i) (qs i)) * ∏ i, orthoQHermite lam (qs i) (xs i))
        = c.coeff ps * ((∏ i, Real.exp (-θ * (qs i : ℝ))) * ((∏ i, chebToQHCoeff hl (ps i) (qs i)) * ∏ i, orthoQHermite lam (qs i) (xs i))) := by ring
      _ = _ := by rw [hprod]
  have hcomm : (∑' (qs : Fin k → ℕ) (ps : Fin k → ℕ), g ps qs) = ∑' (ps : Fin k → ℕ) (qs : Fin k → ℕ), g ps qs :=
    hg_sum.prod_symm.tsum_prod.symm.trans
      ((Equiv.tsum_eq (Equiv.prodComm (Fin k → ℕ) (Fin k → ℕ)) (fun p => g p.1 p.2)).trans hg_sum.tsum_prod)
  rw [h1, hcomm]
  refine tsum_congr fun ps => ?_
  let box : Finset (Fin k → ℕ) := Fintype.piFinset fun i => Finset.range (ps i + 1)
  have hsupp : ∀ qs, qs ∉ box → g ps qs = 0 := fun qs hnot => by
    dsimp only [box] at hnot; rw [Fintype.mem_piFinset] at hnot; push_neg at hnot
    obtain ⟨i, hi⟩ := hnot; rw [Finset.mem_range, not_lt] at hi
    dsimp only [g]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [chebToQHCoeff_eq_zero_of_lt hl (by omega), zero_mul, zero_mul]),
      mul_zero]
  rw [tsum_eq_sum hsupp]; dsimp only [g, box]
  rw [← Finset.mul_sum]; congr 1
  exact (Finset.prod_univ_sum (t := fun i => Finset.range (ps i + 1))
    (f := fun i q => chebToQHCoeff hl (ps i) q * Real.exp (-θ * (q : ℝ)) * orthoQHermite lam q (xs i))).symm

/-- Zero-`h`-loss 1D weighted Schur bound for `nativePairKernel hl θ l q`. -/
theorem nativePairKernel_weighted_schur {lam : ℝ} (hl : 0 < lam) (s h l q : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    let K (m n : ℕ) : ℂ := ((nativePairKernel hl θ l q m n : ℝ) : ℂ)
    (∀ j : Fin (h + 1),
      ∑ m : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖ ≤
        4 * (qHermiteConst lam) ^ 2 * ((l : ℝ) + 1) ^ (s + 4) * ((q : ℝ) + 1) ^ (s + 2)) ∧
    (∀ m : Fin (h + 1),
      ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖ ≤
        4 * (qHermiteConst lam) ^ 2 * ((l : ℝ) + 1) ^ (s + 4) * ((q : ℝ) + 1) ^ (s + 2)) := by
  let w (k : ℕ) : ℝ := if k = q then Real.exp (-θ * (q : ℝ)) else 0
  have hw_sum : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (s + 2) * |w k|) :=
    summable_of_ne_finset_zero (s := {q}) fun k hk => by
      have hne : k ≠ q := by simpa using hk
      simp [w, hne]
  have hM : (∑' k : ℕ, ((k : ℝ) + 1) ^ (s + 2) * |w k|) ≤ ((q : ℝ) + 1) ^ (s + 2) := by
    rw [tsum_eq_single q (fun k hne => by simp [w, hne])]
    simp only [w, if_pos rfl, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-θ * (q : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) q])
    exact mul_le_of_le_one_right (by positivity) hexp
  have hK : ∀ m n : ℕ, nativePairKernel hl θ l q m n = ∑' k : ℕ, w k * quadQH hl l k m n := fun m n => by
    rw [tsum_eq_single q (fun k hne => by simp [w, hne])]
    simp [w, nativePairKernel]
  have hsch := mul_mode_pair_1d_weighted_schur hl s h l w hw_sum hM
  simp_rw [← hK] at hsch
  exact hsch

/-- Zero-`h`-loss 1D weighted Schur bound for `nativeSharedPairKernel hl θ l q₁ q₂`. -/
theorem nativeSharedPairKernel_weighted_schur {lam : ℝ} (hl : 0 < lam) (s h l q₁ q₂ : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    let K (m n : ℕ) : ℂ := ((nativeSharedPairKernel hl θ l q₁ q₂ m n : ℝ) : ℂ)
    (∀ j : Fin (h + 1),
      ∑ m : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖ ≤
        4 * (qHermiteConst lam) ^ 3 * ((l : ℝ) + 1) ^ (s + 4) *
          ((q₁ : ℝ) + 1) ^ (s + 4) * ((q₂ : ℝ) + 1) ^ (s + 3)) ∧
    (∀ m : Fin (h + 1),
      ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖ ≤
        4 * (qHermiteConst lam) ^ 3 * ((l : ℝ) + 1) ^ (s + 4) *
          ((q₁ : ℝ) + 1) ^ (s + 4) * ((q₂ : ℝ) + 1) ^ (s + 3)) := by
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let w (k : ℕ) : ℝ := if k < q₁ + q₂ + 1 then Real.exp (-θ * (k : ℝ)) * tripleQH hl k q₁ q₂ else 0
  have hw_sum : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (s + 2) * |w k|) :=
    summable_of_ne_finset_zero (s := Finset.range (q₁ + q₂ + 1)) fun k hk => by
      have hge : ¬ k < q₁ + q₂ + 1 := by simp [Finset.mem_range] at hk; omega
      dsimp only [w]; rw [if_neg hge, abs_zero, mul_zero]
  have hM : (∑' k : ℕ, ((k : ℝ) + 1) ^ (s + 2) * |w k|) ≤
      qHermiteConst lam * ((q₁ : ℝ) + 1) ^ (s + 4) * ((q₂ : ℝ) + 1) ^ (s + 3) := by
    rw [tsum_eq_sum (s := Finset.range (q₁ + q₂ + 1)) fun k hk => by
      have hge : ¬ k < q₁ + q₂ + 1 := by simp [Finset.mem_range] at hk; omega
      dsimp only [w]; rw [if_neg hge, abs_zero, mul_zero]]
    calc ∑ k ∈ Finset.range (q₁ + q₂ + 1), ((k : ℝ) + 1) ^ (s + 2) * |w k|
        ≤ ∑ _k ∈ Finset.range (q₁ + q₂ + 1),
            (qHermiteConst lam * ((q₁ : ℝ) + 1) ^ (s + 3) * ((q₂ : ℝ) + 1) ^ (s + 2)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hlt : k < q₁ + q₂ + 1 := Finset.mem_range.mp hk
          have hkle : k ≤ q₁ + q₂ := Nat.lt_succ_iff.mp hlt
          have hkprod : ((k : ℝ) + 1) ≤ ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) := by
            have h1 : (k : ℝ) ≤ (q₁ : ℝ) + (q₂ : ℝ) := by exact_mod_cast hkle
            nlinarith [Nat.cast_nonneg (α := ℝ) q₁, Nat.cast_nonneg (α := ℝ) q₂]
          have hkp : ((k : ℝ) + 1) ^ (s + 2) ≤ ((q₁ : ℝ) + 1) ^ (s + 2) * ((q₂ : ℝ) + 1) ^ (s + 2) := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hkprod (s + 2)
          have hexp : Real.exp (-θ * (k : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
          dsimp only [w]; rw [if_pos hlt, abs_mul, abs_of_pos (Real.exp_pos _), tripleQH_comm12 hl k q₁ q₂]
          calc ((k : ℝ) + 1) ^ (s + 2) * (Real.exp (-θ * (k : ℝ)) * |tripleQH hl q₁ k q₂|)
              ≤ (((q₁ : ℝ) + 1) ^ (s + 2) * ((q₂ : ℝ) + 1) ^ (s + 2)) * (1 * (qHermiteConst lam * ((q₁ : ℝ) + 1))) :=
                mul_le_mul hkp (mul_le_mul hexp (tripleQH_abs_le hl q₁ k q₂) (abs_nonneg _) zero_le_one)
                  (by positivity) (by positivity)
            _ = qHermiteConst lam * ((q₁ : ℝ) + 1) ^ (s + 3) * ((q₂ : ℝ) + 1) ^ (s + 2) := by
                rw [one_mul, show s + 3 = (s + 2) + 1 by omega, pow_succ]; ring
      _ = ((q₁ + q₂ + 1 : ℕ) : ℝ) * (qHermiteConst lam * ((q₁ : ℝ) + 1) ^ (s + 3) * ((q₂ : ℝ) + 1) ^ (s + 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1)) * (qHermiteConst lam * ((q₁ : ℝ) + 1) ^ (s + 3) * ((q₂ : ℝ) + 1) ^ (s + 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) q₁, Nat.cast_nonneg (α := ℝ) q₂]
      _ = qHermiteConst lam * ((q₁ : ℝ) + 1) ^ (s + 4) * ((q₂ : ℝ) + 1) ^ (s + 3) := by
          rw [show s + 4 = (s + 3) + 1 by omega, show s + 3 = (s + 2) + 1 by omega, pow_succ, pow_succ]; ring
  have hK : ∀ m n : ℕ, nativeSharedPairKernel hl θ l q₁ q₂ m n = ∑' k : ℕ, w k * quadQH hl l k m n := fun m n => by
    rw [tsum_eq_sum (s := Finset.range (q₁ + q₂ + 1)) fun k hk => by
      have hge : ¬ k < q₁ + q₂ + 1 := by simp [Finset.mem_range] at hk; omega
      dsimp only [w]; rw [if_neg hge, zero_mul]]
    unfold nativeSharedPairKernel
    refine Finset.sum_congr rfl fun k hk => by dsimp only [w]; rw [if_pos (Finset.mem_range.mp hk)]
  have hsch := mul_mode_pair_1d_weighted_schur hl s h l w hw_sum hM
  simp_rw [← hK] at hsch
  exact ⟨fun j => (hsch.1 j).trans_eq (by ring), fun m => (hsch.2 m).trans_eq (by ring)⟩

/-- Zero-`h`-loss, zero-`J₀`-loss 1D weighted Schur bound for `∑_α pmPairKernel α l m n * avg_α e_q`. -/
theorem pmPairKernel_dot1_weighted_schur {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_d1 : ℝ, 0 < C_d1 ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 → ∀ (h l q : ℕ),
        let K (m n : ℕ) : ℂ :=
          ((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α l m n * cellProbAvg hl hJ₀ α (orthoQHermite lam q) : ℝ) : ℂ)
        (∀ j : Fin (h + 1),
          ∑ m : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖ ≤
            C_d1 * ((l : ℝ) + 1) ^ (s + 4) * ((q : ℝ) + 1) * (τ * b) ^ (-(s + 4 : ℤ))) ∧
        (∀ m : Fin (h + 1),
          ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖ ≤
            C_d1 * ((l : ℝ) + 1) ^ (s + 4) * ((q : ℝ) + 1) * (τ * b) ^ (-(s + 4 : ℤ))) := by
  obtain ⟨Cp1, hCp1_pos, hpm⟩ := pmPairKernel_weighted_schur hl s
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  refine ⟨Cp1 * qHermiteConst lam, by positivity, fun {J₀} hJ₀ {τ b} hτ hb hθ1 h l q => ?_⟩
  intro K
  have hJ₀ne : (J₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ₀.ne'
  have havg : ∀ α : Fin J₀, |cellProbAvg hl hJ₀ α (orthoQHermite lam q)| ≤ qHermiteConst lam * ((q : ℝ) + 1) :=
    fun α => cellProbAvg_abs_le hl hJ₀ α (by positivity) (orthoQHermite_continuous lam q).aestronglyMeasurable
      fun x hx => orthoQHermite_abs_le hl q (coarseCellSet_subset_Icc hl hJ₀ α hx)
  have hK_le : ∀ j m : ℕ, ‖K j m‖ ≤ (qHermiteConst lam * ((q : ℝ) + 1)) *
      ∑ α : Fin J₀, ‖(pmPairKernel hl hJ₀ τ b α l j m : ℂ)‖ := fun j m => by
    dsimp only [K]; rw [Complex.norm_real, Real.norm_eq_abs, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [abs_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (havg α) (abs_nonneg _)
  constructor
  · intro j
    calc ∑ m : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖
        ≤ (qHermiteConst lam * ((q : ℝ) + 1)) * ∑ α : Fin J₀, ∑ m : Fin (h + 1),
            (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖(pmPairKernel hl hJ₀ τ b α l j.val m.val : ℂ)‖ := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_le_sum fun m _ => ?_
          rw [← Finset.mul_sum, mul_left_comm (qHermiteConst lam * ((q : ℝ) + 1)) _ _]
          exact mul_le_mul_of_nonneg_left (hK_le j.val m.val) (by positivity)
      _ ≤ (qHermiteConst lam * ((q : ℝ) + 1)) * ∑ _α : Fin J₀,
            (Cp1 * ((l : ℝ) + 1) ^ (s + 4) * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => (hpm hJ₀ hτ hb hθ1 h α l).1 j) (by positivity)
      _ = Cp1 * qHermiteConst lam * ((l : ℝ) + 1) ^ (s + 4) * ((q : ℝ) + 1) * (τ * b) ^ (-(s + 4 : ℤ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hJ₀ne]
  · intro m
    calc ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖
        ≤ (qHermiteConst lam * ((q : ℝ) + 1)) * ∑ α : Fin J₀, ∑ j : Fin (h + 1),
            (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖(pmPairKernel hl hJ₀ τ b α l j.val m.val : ℂ)‖ := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Finset.mul_sum, mul_left_comm (qHermiteConst lam * ((q : ℝ) + 1)) _ _]
          exact mul_le_mul_of_nonneg_left (hK_le j.val m.val) (by positivity)
      _ ≤ (qHermiteConst lam * ((q : ℝ) + 1)) * ∑ _α : Fin J₀,
            (Cp1 * ((l : ℝ) + 1) ^ (s + 4) * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => (hpm hJ₀ hτ hb hθ1 h α l).2 m) (by positivity)
      _ = Cp1 * qHermiteConst lam * ((l : ℝ) + 1) ^ (s + 4) * ((q : ℝ) + 1) * (τ * b) ^ (-(s + 4 : ℤ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hJ₀ne]

/-- Zero-`h`-loss, zero-`J₀`-loss 1D weighted Schur bound for `∑_α pmPairKernel α l m n * avg_α e_{q₁} * avg_α e_{q₂}`. -/
theorem pmPairKernel_dot2_weighted_schur {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_d2 : ℝ, 0 < C_d2 ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 → ∀ (h l q₁ q₂ : ℕ),
        let K (m n : ℕ) : ℂ :=
          ((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α l m n *
              cellProbAvg hl hJ₀ α (orthoQHermite lam q₁) *
              cellProbAvg hl hJ₀ α (orthoQHermite lam q₂) : ℝ) : ℂ)
        (∀ j : Fin (h + 1),
          ∑ m : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖ ≤
            C_d2 * ((l : ℝ) + 1) ^ (s + 4) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) * (τ * b) ^ (-(s + 4 : ℤ))) ∧
        (∀ m : Fin (h + 1),
          ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖ ≤
            C_d2 * ((l : ℝ) + 1) ^ (s + 4) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) * (τ * b) ^ (-(s + 4 : ℤ))) := by
  obtain ⟨Cp1, hCp1_pos, hpm⟩ := pmPairKernel_weighted_schur hl s
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  refine ⟨Cp1 * (qHermiteConst lam) ^ 2, by positivity, fun {J₀} hJ₀ {τ b} hτ hb hθ1 h l q₁ q₂ => ?_⟩
  intro K
  have hJ₀ne : (J₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ₀.ne'
  have havg : ∀ (q : ℕ) (α : Fin J₀), |cellProbAvg hl hJ₀ α (orthoQHermite lam q)| ≤ qHermiteConst lam * ((q : ℝ) + 1) :=
    fun q α => cellProbAvg_abs_le hl hJ₀ α (by positivity) (orthoQHermite_continuous lam q).aestronglyMeasurable
      fun x hx => orthoQHermite_abs_le hl q (coarseCellSet_subset_Icc hl hJ₀ α hx)
  let Mq : ℝ := (qHermiteConst lam) ^ 2 * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1)
  have hK_le : ∀ j m : ℕ, ‖K j m‖ ≤ Mq * ∑ α : Fin J₀, ‖(pmPairKernel hl hJ₀ τ b α l j m : ℂ)‖ := fun j m => by
    dsimp only [K]; rw [Complex.norm_real, Real.norm_eq_abs, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [abs_mul, abs_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |pmPairKernel hl hJ₀ τ b α l j m| * |cellProbAvg hl hJ₀ α (orthoQHermite lam q₁)| *
            |cellProbAvg hl hJ₀ α (orthoQHermite lam q₂)|
        ≤ |pmPairKernel hl hJ₀ τ b α l j m| * (qHermiteConst lam * ((q₁ : ℝ) + 1)) *
            (qHermiteConst lam * ((q₂ : ℝ) + 1)) := by
          have h1 := havg q₁ α; have h2 := havg q₂ α; gcongr
      _ = Mq * |pmPairKernel hl hJ₀ τ b α l j m| := by dsimp only [Mq]; ring
  constructor
  · intro j
    calc ∑ m : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖
        ≤ Mq * ∑ α : Fin J₀, ∑ m : Fin (h + 1),
            (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖(pmPairKernel hl hJ₀ τ b α l j.val m.val : ℂ)‖ := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_le_sum fun m _ => ?_
          rw [← Finset.mul_sum, mul_left_comm Mq _ _]
          exact mul_le_mul_of_nonneg_left (hK_le j.val m.val) (by positivity)
      _ ≤ Mq * ∑ _α : Fin J₀, (Cp1 * ((l : ℝ) + 1) ^ (s + 4) * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => (hpm hJ₀ hτ hb hθ1 h α l).1 j) (by dsimp only [Mq]; positivity)
      _ = Cp1 * (qHermiteConst lam) ^ 2 * ((l : ℝ) + 1) ^ (s + 4) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) *
            (τ * b) ^ (-(s + 4 : ℤ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp only [Mq]; field_simp [hJ₀ne]
  · intro m
    calc ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖
        ≤ Mq * ∑ α : Fin J₀, ∑ j : Fin (h + 1),
            (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖(pmPairKernel hl hJ₀ τ b α l j.val m.val : ℂ)‖ := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Finset.mul_sum, mul_left_comm Mq _ _]
          exact mul_le_mul_of_nonneg_left (hK_le j.val m.val) (by positivity)
      _ ≤ Mq * ∑ _α : Fin J₀, (Cp1 * ((l : ℝ) + 1) ^ (s + 4) * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => (hpm hJ₀ hτ hb hθ1 h α l).2 m) (by dsimp only [Mq]; positivity)
      _ = Cp1 * (qHermiteConst lam) ^ 2 * ((l : ℝ) + 1) ^ (s + 4) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) *
            (τ * b) ^ (-(s + 4 : ℤ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp only [Mq]; field_simp [hJ₀ne]

/-- Zero-`h`-loss, zero-`J₀`-loss `s`-weighted `ℓ¹` bound for `∑_α pmCellCoeff α r m * avg_α e_q`. -/
theorem pmCellCoeff_dot1_weighted_l1_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_c1 : ℝ, 0 < C_c1 ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 → ∀ (h r q : ℕ),
        (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s *
          |∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r m * cellProbAvg hl hJ₀ α (orthoQHermite lam q)|) ≤
          C_c1 * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) * (τ * b) ^ (-(s + 2 : ℤ)) := by
  obtain ⟨C1, hC1_pos, hpm⟩ := pmCellCoeff_weighted_l1_le hl s
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  refine ⟨C1 * qHermiteConst lam, by positivity, fun {J₀} hJ₀ {τ b} hτ hb hθ1 h r q => ?_⟩
  have hJ₀ne : (J₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ₀.ne'
  have havg : ∀ α : Fin J₀, |cellProbAvg hl hJ₀ α (orthoQHermite lam q)| ≤ qHermiteConst lam * ((q : ℝ) + 1) :=
    fun α => cellProbAvg_abs_le hl hJ₀ α (by positivity) (orthoQHermite_continuous lam q).aestronglyMeasurable
      fun x hx => orthoQHermite_abs_le hl q (coarseCellSet_subset_Icc hl hJ₀ α hx)
  calc ∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s *
          |∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r m * cellProbAvg hl hJ₀ α (orthoQHermite lam q)|
      ≤ (qHermiteConst lam * ((q : ℝ) + 1)) * ∑ α : Fin J₀, ∑ m ∈ Finset.range (h + 1),
          ((m : ℝ) + 1) ^ s * |pmCellCoeff hl hJ₀ τ b α r m| := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ => ?_
        rw [← Finset.mul_sum, mul_comm (qHermiteConst lam * ((q : ℝ) + 1)) _, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun α _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (havg α) (abs_nonneg _)
    _ ≤ (qHermiteConst lam * ((q : ℝ) + 1)) * ∑ _α : Fin J₀,
          (C1 * ((r : ℝ) + 1) ^ (s + 2) * (τ * b) ^ (-(s + 2 : ℤ)) * (J₀ : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => hpm hJ₀ hτ hb hθ1 h α r) (by positivity)
    _ = C1 * qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) * (τ * b) ^ (-(s + 2 : ℤ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hJ₀ne]

/-- Zero-`h`-loss `s`-weighted `ℓ¹` bound for `native1DCoeff hl θ r m q`. -/
theorem native1DCoeff_weighted_l1_le {lam : ℝ} (hl : 0 < lam) (s h r q : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |native1DCoeff hl θ r m q|) ≤
      2 * qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) ^ s := by
  have hexp : Real.exp (-θ * (q : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) q])
  calc ∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |native1DCoeff hl θ r m q|
      ≤ ∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |tripleQH hl r m q| := by
        refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        unfold native1DCoeff; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _) hexp
    _ ≤ _ := sum_tripleQH_weighted_l1_le hl s h r q

/-- Elementary finite-head rank-1 1D weighted Schur bound (without `tsum` boilerplate). -/
theorem rank1_fin_weighted_schur (s h : ℕ) (u v : ℕ → ℝ) {A B : ℝ}
    (hu : (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ s * |u j|) ≤ A)
    (hv : (∑ q ∈ Finset.range (h + 1), |v q|) ≤ B) :
    let K (j q : ℕ) : ℂ := ((u j * v q : ℝ) : ℂ)
    (∀ j : Fin (h + 1),
      ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K j.val q.val‖ ≤ A * B) ∧
    (∀ q : Fin (h + 1),
      ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K j.val q.val‖ ≤ A * B) := by
  let α (j : ℕ) : ℂ := if j ≤ h then (u j : ℂ) else 0
  let β (q : ℕ) : ℂ := if q ≤ h then (v q : ℂ) else 0
  have hαs : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ s * ‖α j‖) :=
    summable_of_ne_finset_zero (s := Finset.range (h + 1)) fun j hj => by
      have : ¬ j ≤ h := by simp [Finset.mem_range] at hj; omega
      simp [α, if_neg this]
  have hβs : Summable (fun q : ℕ => ‖β q‖) :=
    summable_of_ne_finset_zero (s := Finset.range (h + 1)) fun q hq => by
      have : ¬ q ≤ h := by simp [Finset.mem_range] at hq; omega
      simp [β, if_neg this]
  have hA : (∑' j : ℕ, ((j : ℝ) + 1) ^ s * ‖α j‖) ≤ A := by
    rw [tsum_eq_sum (s := Finset.range (h + 1)) fun j hj => by
      have : ¬ j ≤ h := by simp [Finset.mem_range] at hj; omega
      simp [α, if_neg this]]
    exact (Finset.sum_congr rfl fun j hj => by
      have hle : j ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [α, if_pos hle]).trans_le hu
  have hB : (∑' q : ℕ, ‖β q‖) ≤ B := by
    rw [tsum_eq_sum (s := Finset.range (h + 1)) fun q hq => by
      have : ¬ q ≤ h := by simp [Finset.mem_range] at hq; omega
      simp [β, if_neg this]]
    exact (Finset.sum_congr rfl fun q hq => by
      have hle : q ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      simp [β, if_pos hle]).trans_le hv
  have hr := rank1_1d_weighted_schur s h α β hαs hβs hA hB
  constructor
  · intro j
    refine (Finset.sum_congr rfl fun q _ => ?_).trans_le (hr.1 j)
    have hj : j.val ≤ h := Nat.lt_succ_iff.mp j.isLt
    have hq : q.val ≤ h := Nat.lt_succ_iff.mp q.isLt
    simp [α, β, if_pos hj, if_pos hq]
  · intro q
    refine (Finset.sum_congr rfl fun j _ => ?_).trans_le (hr.2 q)
    have hj : j.val ≤ h := Nat.lt_succ_iff.mp j.isLt
    have hq : q.val ≤ h := Nat.lt_succ_iff.mp q.isLt
    simp [α, β, if_pos hj, if_pos hq]

/-- Rank-1 difference 1D weighted Schur bound: `(uA ⊗ vA) - (uB ⊗ vB) = (uA - uB) ⊗ vA + uB ⊗ (vA - vB)`. -/
theorem rank1_sub_fin_weighted_schur (s h : ℕ) (uA vA uB vB : ℕ → ℝ) {Du Dv Mu Mv : ℝ}
    (hDu : (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ s * |uA j - uB j|) ≤ Du)
    (hDv : (∑ q ∈ Finset.range (h + 1), |vA q - vB q|) ≤ Dv)
    (hMu : (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ s * |uB j|) ≤ Mu)
    (hMv : (∑ q ∈ Finset.range (h + 1), |vA q|) ≤ Mv) :
    let K (j q : ℕ) : ℂ := ((uA j * vA q - uB j * vB q : ℝ) : ℂ)
    (∀ j : Fin (h + 1),
      ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K j.val q.val‖ ≤
        Du * Mv + Mu * Dv) ∧
    (∀ q : Fin (h + 1),
      ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K j.val q.val‖ ≤
        Du * Mv + Mu * Dv) := by
  have h1 := rank1_fin_weighted_schur s h (fun j => uA j - uB j) vA hDu hMv
  have h2 := rank1_fin_weighted_schur s h uB (fun q => vA q - vB q) hMu hDv
  have htri : ∀ j q : ℕ, ‖((uA j * vA q - uB j * vB q : ℝ) : ℂ)‖ ≤
      ‖(((uA j - uB j) * vA q : ℝ) : ℂ)‖ + ‖((uB j * (vA q - vB q) : ℝ) : ℂ)‖ := fun j q => by
    simp only [Complex.norm_real, Real.norm_eq_abs]
    have : uA j * vA q - uB j * vB q = (uA j - uB j) * vA q + uB j * (vA q - vB q) := by ring
    rw [this]; exact abs_add_le _ _
  constructor
  · intro j
    calc ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖((uA j.val * vA q.val - uB j.val * vB q.val : ℝ) : ℂ)‖
        ≤ ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
            (‖(((uA j.val - uB j.val) * vA q.val : ℝ) : ℂ)‖ + ‖((uB j.val * (vA q.val - vB q.val) : ℝ) : ℂ)‖) :=
          Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (htri j.val q.val) (by positivity)
      _ = (∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖(((uA j.val - uB j.val) * vA q.val : ℝ) : ℂ)‖) +
          (∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖((uB j.val * (vA q.val - vB q.val) : ℝ) : ℂ)‖) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ Du * Mv + Mu * Dv := add_le_add (h1.1 j) (h2.1 j)
  · intro q
    calc ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖((uA j.val * vA q.val - uB j.val * vB q.val : ℝ) : ℂ)‖
        ≤ ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
            (‖(((uA j.val - uB j.val) * vA q.val : ℝ) : ℂ)‖ + ‖((uB j.val * (vA q.val - vB q.val) : ℝ) : ℂ)‖) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (htri j.val q.val) (by positivity)
      _ = (∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖(((uA j.val - uB j.val) * vA q.val : ℝ) : ℂ)‖) +
          (∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖((uB j.val * (vA q.val - vB q.val) : ℝ) : ℂ)‖) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ Du * Mv + Mu * Dv := add_le_add (h1.2 q) (h2.2 q)

/-- **Generic 4-Factor Tensor-Product Difference `H^s → H^s` Operator Bound:**
telescopes `∏_{i:Fin 4} A_i - ∏_{i:Fin 4} B_i` into 4 rank-tensor operators and applies
`tensor_hs_op_bound s h (Equiv.refl (Fin 4))` once per coordinate! -/
theorem tensor4_sub_hs_op_bound (s h : ℕ) (A B : Fin 4 → ℕ → ℕ → ℂ) (M D : Fin 4 → ℝ)
    (hM_nn : ∀ i, 0 ≤ M i) (hD_nn : ∀ i, 0 ≤ D i)
    (hA : ∀ i : Fin 4,
      (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖A i j.val q.val‖ ≤ M i) ∧
      (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖A i j.val q.val‖ ≤ M i))
    (hB : ∀ i : Fin 4,
      (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖B i j.val q.val‖ ≤ M i) ∧
      (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖B i j.val q.val‖ ≤ M i))
    (hD : ∀ i : Fin 4,
      (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖A i j.val q.val - B i j.val q.val‖ ≤ D i) ∧
      (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖A i j.val q.val - B i j.val q.val‖ ≤ D i))
    (ξ : HeadIdx4 h → ℂ) :
    hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h,
      ((∏ i : Fin 4, A i (m.val i) (n.val i)) - (∏ i : Fin 4, B i (m.val i) (n.val i))) * ξ n) ≤
      (D 0 * M 1 * M 2 * M 3 + M 0 * D 1 * M 2 * M 3 + M 0 * M 1 * D 2 * M 3 + M 0 * M 1 * M 2 * D 3) *
        hsNorm s ξ := by
  let sliceK (k : Fin 4) (i : Fin 4) (j q : ℕ) : ℂ :=
    if i = k then A i j q - B i j q else if i < k then B i j q else A i j q
  let sliceB (k : Fin 4) (i : Fin 4) : ℝ := if i = k then D i else M i
  have htel : ∀ m n : HeadIdx4 h,
      (∏ i : Fin 4, A i (m.val i) (n.val i)) - (∏ i : Fin 4, B i (m.val i) (n.val i)) =
        ∑ k : Fin 4, ∏ i : Fin 4, sliceK k i (m.val i) (n.val i) := fun m n => by
    simp only [Fin.prod_univ_four, Fin.sum_univ_four, sliceK, Fin.isValue, Fin.lt_def, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
    norm_num; ring
  have hvec : (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h,
        ((∏ i : Fin 4, A i (m.val i) (n.val i)) - (∏ i : Fin 4, B i (m.val i) (n.val i))) * ξ n) =
      fun m => ∑ k : Fin 4, ∑ n : HeadIdx4 h, (∏ i : Fin 4, sliceK k i (m.val i) (n.val i)) * ξ n := by
    funext m; simp_rw [htel, Finset.sum_mul]; rw [Finset.sum_comm]
  rw [hvec]
  refine (hsNorm_sum_le s Finset.univ _).trans ?_
  have hslice : ∀ k : Fin 4,
      hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (∏ i : Fin 4, sliceK k i (m.val i) (n.val i)) * ξ n) ≤
        (∏ i : Fin 4, sliceB k i) * hsNorm s ξ := by
    intro k
    have hnn : ∀ i, 0 ≤ sliceB k i := fun i => by dsimp only [sliceB]; split_ifs <;> [exact hD_nn i; exact hM_nn i]
    have hrow : ∀ i (j : Fin (h + 1)), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
        ‖sliceK k i j.val q.val‖ ≤ sliceB k i := fun i j => by
      dsimp only [sliceK, sliceB]; split_ifs
      · exact (hD i).1 j
      · exact (hB i).1 j
      · exact (hA i).1 j
    have hcol : ∀ i (q : Fin (h + 1)), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
        ‖sliceK k i j.val q.val‖ ≤ sliceB k i := fun i q => by
      dsimp only [sliceK, sliceB]; split_ifs
      · exact (hD i).2 q
      · exact (hB i).2 q
      · exact (hA i).2 q
    simpa only [Equiv.refl_apply] using tensor_hs_op_bound s h (Equiv.refl (Fin 4)) (sliceK k) (sliceB k) hnn hrow hcol ξ
  refine (Finset.sum_le_sum fun k _ => hslice k).trans_eq ?_
  rw [← Finset.sum_mul]
  congr 1
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, sliceB, Fin.isValue, Fin.ext_iff,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
  norm_num

end SymAndSchurHelpers

/-! ### Section 2: Fixed-Slot 6-Variable Zero-`h`-Loss, Zero-`J₀`-Loss `H^s → H^s` Bound (`sixVar_wtPM_hs_op_le`) -/

section SixVarBound

/-- Elementary 6-factor product telescoping bound. -/
private theorem abs_prod6_sub_prod6_le (A B M : Fin 6 → ℝ)
    (hA : ∀ k, |A k| ≤ M k) (hB : ∀ k, |B k| ≤ M k) :
    |(∏ k : Fin 6, A k) - (∏ k : Fin 6, B k)| ≤
      ∑ k : Fin 6, |A k - B k| * ∏ j ∈ Finset.univ.erase k, M j := by
  have hM_nn : ∀ k, 0 ≤ M k := fun k => (abs_nonneg (A k)).trans (hA k)
  simp only [Fin.prod_univ_six, Fin.sum_univ_six]
  have htel : A 0 * A 1 * A 2 * A 3 * A 4 * A 5 - B 0 * B 1 * B 2 * B 3 * B 4 * B 5 =
      (A 0 - B 0) * A 1 * A 2 * A 3 * A 4 * A 5 +
      B 0 * (A 1 - B 1) * A 2 * A 3 * A 4 * A 5 +
      B 0 * B 1 * (A 2 - B 2) * A 3 * A 4 * A 5 +
      B 0 * B 1 * B 2 * (A 3 - B 3) * A 4 * A 5 +
      B 0 * B 1 * B 2 * B 3 * (A 4 - B 4) * A 5 +
      B 0 * B 1 * B 2 * B 3 * B 4 * (A 5 - B 5) := by ring
  rw [htel]
  have htri6 : ∀ u₁ u₂ u₃ u₄ u₅ u₆ : ℝ,
      |u₁ + u₂ + u₃ + u₄ + u₅ + u₆| ≤ |u₁| + |u₂| + |u₃| + |u₄| + |u₅| + |u₆| :=
    fun u₁ u₂ u₃ u₄ u₅ u₆ => (abs_add_le _ _).trans (by
      linarith [abs_add_le (u₁ + u₂ + u₃ + u₄) u₅, abs_add_le (u₁ + u₂ + u₃) u₄,
        abs_add_le (u₁ + u₂) u₃, abs_add_le u₁ u₂])
  refine (htri6 _ _ _ _ _ _).trans ?_
  have he0 : ∏ j ∈ Finset.univ.erase (0 : Fin 6), M j = M 1 * M 2 * M 3 * M 4 * M 5 := by
    have : (Finset.univ.erase (0 : Fin 6)) = {1, 2, 3, 4, 5} := by decide
    rw [this]; simp [mul_assoc]
  have he1 : ∏ j ∈ Finset.univ.erase (1 : Fin 6), M j = M 0 * M 2 * M 3 * M 4 * M 5 := by
    have : (Finset.univ.erase (1 : Fin 6)) = {0, 2, 3, 4, 5} := by decide
    rw [this]; simp [mul_assoc]
  have he2 : ∏ j ∈ Finset.univ.erase (2 : Fin 6), M j = M 0 * M 1 * M 3 * M 4 * M 5 := by
    have : (Finset.univ.erase (2 : Fin 6)) = {0, 1, 3, 4, 5} := by decide
    rw [this]; simp [mul_assoc]
  have he3 : ∏ j ∈ Finset.univ.erase (3 : Fin 6), M j = M 0 * M 1 * M 2 * M 4 * M 5 := by
    have : (Finset.univ.erase (3 : Fin 6)) = {0, 1, 2, 4, 5} := by decide
    rw [this]; simp [mul_assoc]
  have he4 : ∏ j ∈ Finset.univ.erase (4 : Fin 6), M j = M 0 * M 1 * M 2 * M 3 * M 5 := by
    have : (Finset.univ.erase (4 : Fin 6)) = {0, 1, 2, 3, 5} := by decide
    rw [this]; simp [mul_assoc]
  have he5 : ∏ j ∈ Finset.univ.erase (5 : Fin 6), M j = M 0 * M 1 * M 2 * M 3 * M 4 := by
    have : (Finset.univ.erase (5 : Fin 6)) = {0, 1, 2, 3, 4} := by decide
    rw [this]; simp [mul_assoc]
  rw [he0, he1, he2, he3, he4, he5]
  have hmul6 : ∀ a b c d e f a' b' c' d' e' f' : ℝ,
      |a| ≤ a' → |b| ≤ b' → |c| ≤ c' → |d| ≤ d' → |e| ≤ e' → |f| ≤ f' →
      |a * b * c * d * e * f| ≤ a' * b' * c' * d' * e' * f' :=
    fun a b c d e f a' b' c' d' e' f' ha hb hc hd he hf => by
      have ha' := (abs_nonneg a).trans ha; have hb' := (abs_nonneg b).trans hb
      have hc' := (abs_nonneg c).trans hc; have hd' := (abs_nonneg d).trans hd
      have he' := (abs_nonneg e).trans he
      simp only [abs_mul]
      exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul ha hb (abs_nonneg _) ha') hc (abs_nonneg _)
        (mul_nonneg ha' hb')) hd (abs_nonneg _) (mul_nonneg (mul_nonneg ha' hb') hc')) he (abs_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg ha' hb') hc') hd')) hf (abs_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha' hb') hc') hd') he')
  have h0 : |(A 0 - B 0) * A 1 * A 2 * A 3 * A 4 * A 5| ≤ |A 0 - B 0| * (M 1 * M 2 * M 3 * M 4 * M 5) :=
    (hmul6 _ _ _ _ _ _ _ _ _ _ _ _ le_rfl (hA 1) (hA 2) (hA 3) (hA 4) (hA 5)).trans_eq (by ring)
  have h1 : |B 0 * (A 1 - B 1) * A 2 * A 3 * A 4 * A 5| ≤ |A 1 - B 1| * (M 0 * M 2 * M 3 * M 4 * M 5) :=
    (hmul6 _ _ _ _ _ _ _ _ _ _ _ _ (hB 0) le_rfl (hA 2) (hA 3) (hA 4) (hA 5)).trans_eq (by ring)
  have h2 : |B 0 * B 1 * (A 2 - B 2) * A 3 * A 4 * A 5| ≤ |A 2 - B 2| * (M 0 * M 1 * M 3 * M 4 * M 5) :=
    (hmul6 _ _ _ _ _ _ _ _ _ _ _ _ (hB 0) (hB 1) le_rfl (hA 3) (hA 4) (hA 5)).trans_eq (by ring)
  have h3 : |B 0 * B 1 * B 2 * (A 3 - B 3) * A 4 * A 5| ≤ |A 3 - B 3| * (M 0 * M 1 * M 2 * M 4 * M 5) :=
    (hmul6 _ _ _ _ _ _ _ _ _ _ _ _ (hB 0) (hB 1) (hB 2) le_rfl (hA 4) (hA 5)).trans_eq (by ring)
  have h4 : |B 0 * B 1 * B 2 * B 3 * (A 4 - B 4) * A 5| ≤ |A 4 - B 4| * (M 0 * M 1 * M 2 * M 3 * M 5) :=
    (hmul6 _ _ _ _ _ _ _ _ _ _ _ _ (hB 0) (hB 1) (hB 2) (hB 3) le_rfl (hA 5)).trans_eq (by ring)
  have h5 : |B 0 * B 1 * B 2 * B 3 * B 4 * (A 5 - B 5)| ≤ |A 5 - B 5| * (M 0 * M 1 * M 2 * M 3 * M 4) :=
    (hmul6 _ _ _ _ _ _ _ _ _ _ _ _ (hB 0) (hB 1) (hB 2) (hB 3) (hB 4) le_rfl).trans_eq (by ring)
  linarith

/-- Fixed-slot 6-variable continuous kernel (shared slots `0, 3`, rank-1 slots `(1, 4)` and `(2, 5)`). -/
def sixVarContFactor {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (τ b : ℝ)
    (α : Fin 6 → Fin J₀) (r r' : Fin 4 → ℕ) (m n : HeadIdx4 h) (k : Fin 6) : ℝ :=
  match k with
  | 0 => ∑ p ∈ Finset.range (r 0 + r' 0 + 1), tripleQH hl (r 0) (r' 0) p * pmPairKernel hl hJ₀ τ b (α 0) p (m.val 0) (n.val 0)
  | 1 => pmCellCoeff hl hJ₀ τ b (α 1) (r 1) (m.val 1)
  | 2 => pmCellCoeff hl hJ₀ τ b (α 2) (r 2) (m.val 2)
  | 3 => ∑ p ∈ Finset.range (r 3 + r' 3 + 1), tripleQH hl (r 3) (r' 3) p * pmPairKernel hl hJ₀ τ b (α 3) p (m.val 3) (n.val 3)
  | 4 => pmCellCoeff hl hJ₀ τ b (α 4) (r' 1) (n.val 1)
  | 5 => pmCellCoeff hl hJ₀ τ b (α 5) (r' 2) (n.val 2)

/-- Fixed-slot 6-variable discrete fine-grid kernel corresponding to `sixVarContFactor`. -/
def sixVarDiscFactor {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (τ b : ℝ)
    (α : Fin 6 → Fin J₀) (r r' : Fin 4 → ℕ) (m n : HeadIdx4 h) (k : Fin 6) : ℝ :=
  let wt := wtPM_pos hl hJ₀ hJ τ b
  match k with
  | 0 => ∑ a : Fin J, wt (α 0, a) * orthoQHermite lam (r 0) (newCellRep hl hJ a) *
      orthoQHermite lam (r' 0) (newCellRep hl hJ a) *
      orthoQHermite lam (m.val 0) (newCellRep hl hJ a) * orthoQHermite lam (n.val 0) (newCellRep hl hJ a)
  | 1 => ∑ a : Fin J, wt (α 1, a) * orthoQHermite lam (r 1) (newCellRep hl hJ a) *
      orthoQHermite lam (m.val 1) (newCellRep hl hJ a)
  | 2 => ∑ a : Fin J, wt (α 2, a) * orthoQHermite lam (r 2) (newCellRep hl hJ a) *
      orthoQHermite lam (m.val 2) (newCellRep hl hJ a)
  | 3 => ∑ a : Fin J, wt (α 3, a) * orthoQHermite lam (r 3) (newCellRep hl hJ a) *
      orthoQHermite lam (r' 3) (newCellRep hl hJ a) *
      orthoQHermite lam (m.val 3) (newCellRep hl hJ a) * orthoQHermite lam (n.val 3) (newCellRep hl hJ a)
  | 4 => ∑ a : Fin J, wt (α 4, a) * orthoQHermite lam (r' 1) (newCellRep hl hJ a) *
      orthoQHermite lam (n.val 1) (newCellRep hl hJ a)
  | 5 => ∑ a : Fin J, wt (α 5, a) * orthoQHermite lam (r' 2) (newCellRep hl hJ a) *
      orthoQHermite lam (n.val 2) (newCellRep hl hJ a)

/-- Helper: exact `tsum` expansion of the fixed-slot 6-variable fine-grid sum. -/
theorem sixVar_fineSum_eq_tsum {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    {τ b : ℝ} (hτ : 0 ≤ τ) (hb : 0 < b) (h : ℕ) (α : Fin 6 → Fin J₀) (m n : HeadIdx4 h) :
    let cG4 := nativeG4_chebRep hl
    let box (q : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
    (∑ a : Fin 6 → Fin J,
      fullDressedBasis4 lam m.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1))
        (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
      fullDressedBasis4 lam n.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 4))
        (newCellRep hl hJ (a 5)) (newCellRep hl hJ (a 3)) *
      ∏ k : Fin 6, wtPM_pos hl hJ₀ hJ τ b (α k, a k)) =
    ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ),
      cG4.coeff p.1 * cG4.coeff p.2 *
        ∑ r ∈ box p.1, ∑ r' ∈ box p.2,
          (∏ i : Fin 4, chebToQHCoeff hl (p.1 i) (r i)) *
          (∏ j : Fin 4, chebToQHCoeff hl (p.2 j) (r' j)) *
          ∏ k : Fin 6, sixVarDiscFactor hl hJ₀ hJ τ b α r r' m n k := by
  intro cG4 box
  have hR : 1 < chebR lam := chebR_gt_one hl
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  let wt := wtPM_pos hl hJ₀ hJ τ b
  let slotM : Fin 4 → Fin 6 := ![0, 1, 2, 3]
  let slotN : Fin 4 → Fin 6 := ![0, 4, 5, 3]
  let termA (a : Fin 6 → Fin J) (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    (cG4.coeff p.1 * ∏ i : Fin 4, (T ℝ (p.1 i : ℤ)).eval (newCellRep hl hJ (a (slotM i)) / bohrRawRadius lam)) *
    (cG4.coeff p.2 * ∏ j : Fin 4, (T ℝ (p.2 j : ℤ)).eval (newCellRep hl hJ (a (slotN j)) / bohrRawRadius lam)) *
    (orthoBasis4 lam m.val (fun i => newCellRep hl hJ (a (slotM i))) *
     orthoBasis4 lam n.val (fun j => newCellRep hl hJ (a (slotN j))) *
     ∏ k : Fin 6, wt (α k, a k))
  have h1n : ∀ (a : Fin 6 → Fin J) (sl : Fin 4 → Fin 6),
      Summable (fun l : Fin 4 → ℕ => ‖cG4.coeff l * ∏ i : Fin 4, (T ℝ (l i : ℤ)).eval (newCellRep hl hJ (a (sl i)) / bohrRawRadius lam)‖) :=
    fun a sl => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => by
      rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
      have hT : (∏ i : Fin 4, |(T ℝ (l i : ℤ)).eval (newCellRep hl hJ (a (sl i)) / bohrRawRadius lam)|) ≤ 1 :=
        Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
          abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact newCellRep_mem hl hJ _)
      exact (mul_le_of_le_one_right (abs_nonneg _) hT).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR.le)))
      cG4.summable_weighted
  have htermA_sum : ∀ a : Fin 6 → Fin J, Summable (termA a) := fun a => by
    have hp_norm : Summable (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
        ‖(cG4.coeff p.1 * ∏ i : Fin 4, (T ℝ (p.1 i : ℤ)).eval (newCellRep hl hJ (a (slotM i)) / bohrRawRadius lam)) *
         (cG4.coeff p.2 * ∏ j : Fin 4, (T ℝ (p.2 j : ℤ)).eval (newCellRep hl hJ (a (slotN j)) / bohrRawRadius lam))‖) := by
      refine (Summable.mul_of_nonneg (h1n a slotM) (h1n a slotN) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr fun p => ?_
      exact (norm_mul _ _).symm
    exact (Summable.of_norm hp_norm).mul_right _
  have hpt_a : ∀ a : Fin 6 → Fin J,
      fullDressedBasis4 lam m.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1))
        (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
      fullDressedBasis4 lam n.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 4))
        (newCellRep hl hJ (a 5)) (newCellRep hl hJ (a 3)) *
      ∏ k : Fin 6, wt (α k, a k) = ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ), termA a p := fun a => by
    unfold fullDressedBasis4
    have hvecM : ![newCellRep hl hJ (a 0), newCellRep hl hJ (a 1), newCellRep hl hJ (a 2), newCellRep hl hJ (a 3)] =
        fun i => newCellRep hl hJ (a (slotM i)) := by funext i; fin_cases i <;> rfl
    have hvecN : ![newCellRep hl hJ (a 0), newCellRep hl hJ (a 4), newCellRep hl hJ (a 5), newCellRep hl hJ (a 3)] =
        fun j => newCellRep hl hJ (a (slotN j)) := by funext j; fin_cases j <;> rfl
    rw [hvecM, hvecN]
    have hG1 := cG4.eq_eval (fun i => newCellRep hl hJ (a (slotM i))) (fun i => newCellRep_mem hl hJ _)
    have hG2 := cG4.eq_eval (fun j => newCellRep hl hJ (a (slotN j))) (fun j => newCellRep_mem hl hJ _)
    have hmul_tsum := (tsum_mul_tsum_of_summable_norm (h1n a slotM) (h1n a slotN)).symm
    dsimp only [termA]
    rw [tsum_mul_right, hmul_tsum, ← hG1, ← hG2]
    simp only [slotM, slotN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  refine (Finset.sum_congr rfl fun a _ => hpt_a a).trans ?_
  rw [← Summable.tsum_finsetSum (fun a _ => htermA_sum a)]
  refine tsum_congr fun ⟨l, l'⟩ => ?_
  have hexp_a : ∀ a : Fin 6 → Fin J, termA a (l, l') =
      cG4.coeff l * cG4.coeff l' *
        ∑ r ∈ box l, ∑ r' ∈ box l',
          (∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) *
          ((wt (α 0, a 0) * orthoQHermite lam (r 0) (newCellRep hl hJ (a 0)) *
              orthoQHermite lam (r' 0) (newCellRep hl hJ (a 0)) *
              orthoQHermite lam (m.val 0) (newCellRep hl hJ (a 0)) * orthoQHermite lam (n.val 0) (newCellRep hl hJ (a 0))) *
           (wt (α 1, a 1) * orthoQHermite lam (r 1) (newCellRep hl hJ (a 1)) * orthoQHermite lam (m.val 1) (newCellRep hl hJ (a 1))) *
           (wt (α 2, a 2) * orthoQHermite lam (r 2) (newCellRep hl hJ (a 2)) * orthoQHermite lam (m.val 2) (newCellRep hl hJ (a 2))) *
           (wt (α 3, a 3) * orthoQHermite lam (r 3) (newCellRep hl hJ (a 3)) *
              orthoQHermite lam (r' 3) (newCellRep hl hJ (a 3)) *
              orthoQHermite lam (m.val 3) (newCellRep hl hJ (a 3)) * orthoQHermite lam (n.val 3) (newCellRep hl hJ (a 3))) *
           (wt (α 4, a 4) * orthoQHermite lam (r' 1) (newCellRep hl hJ (a 4)) * orthoQHermite lam (n.val 1) (newCellRep hl hJ (a 4))) *
           (wt (α 5, a 5) * orthoQHermite lam (r' 2) (newCellRep hl hJ (a 5)) * orthoQHermite lam (n.val 2) (newCellRep hl hJ (a 5)))) := fun a => by
    dsimp only [termA]
    have hTM : (∏ i : Fin 4, (T ℝ (l i : ℤ)).eval (newCellRep hl hJ (a (slotM i)) / bohrRawRadius lam)) =
        ∑ r ∈ box l, (∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) *
          ∏ i : Fin 4, orthoQHermite lam (r i) (newCellRep hl hJ (a (slotM i))) := by
      have h1 : ∀ i : Fin 4, (T ℝ (l i : ℤ)).eval (newCellRep hl hJ (a (slotM i)) / bohrRawRadius lam) =
          ∑ ri ∈ Finset.range (l i + 1), chebToQHCoeff hl (l i) ri * orthoQHermite lam ri (newCellRep hl hJ (a (slotM i))) :=
        fun i => chebT_eq_sum_orthoQHermite hl (l i) (newCellRep_mem hl hJ _)
      simp_rw [h1, Finset.prod_univ_sum]; dsimp only [box]
      exact Finset.sum_congr rfl fun r _ => Finset.prod_mul_distrib
    have hTN : (∏ j : Fin 4, (T ℝ (l' j : ℤ)).eval (newCellRep hl hJ (a (slotN j)) / bohrRawRadius lam)) =
        ∑ r' ∈ box l', (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) *
          ∏ j : Fin 4, orthoQHermite lam (r' j) (newCellRep hl hJ (a (slotN j))) := by
      have h1 : ∀ j : Fin 4, (T ℝ (l' j : ℤ)).eval (newCellRep hl hJ (a (slotN j)) / bohrRawRadius lam) =
          ∑ rj ∈ Finset.range (l' j + 1), chebToQHCoeff hl (l' j) rj * orthoQHermite lam rj (newCellRep hl hJ (a (slotN j))) :=
        fun j => chebT_eq_sum_orthoQHermite hl (l' j) (newCellRep_mem hl hJ _)
      simp_rw [h1, Finset.prod_univ_sum]; dsimp only [box]
      exact Finset.sum_congr rfl fun r' _ => Finset.prod_mul_distrib
    rw [hTM, hTN]
    have hfactor : ∀ (c1 c2 Z : ℝ) (A : (Fin 4 → ℕ) → ℝ) (B : (Fin 4 → ℕ) → ℝ),
        (c1 * ∑ r ∈ box l, A r) * (c2 * ∑ r' ∈ box l', B r') * Z =
        c1 * c2 * ∑ r ∈ box l, ∑ r' ∈ box l', A r * B r' * Z := by
      intro c1 c2 Z A B
      calc (c1 * ∑ r ∈ box l, A r) * (c2 * ∑ r' ∈ box l', B r') * Z
          = c1 * c2 * (((∑ r ∈ box l, A r) * (∑ r' ∈ box l', B r')) * Z) := by ring
        _ = c1 * c2 * ∑ r ∈ box l, ∑ r' ∈ box l', A r * B r' * Z := by
            congr 1
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
    rw [hfactor]
    congr 1
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
    have hsplit_c : ∀ (c1 c2 u v w : ℝ), (c1 * u) * (c2 * v) * w = (c1 * c2) * (u * v * w) := by intros; ring
    rw [hsplit_c]; congr 1
    unfold orthoBasis4
    simp only [Fin.prod_univ_four, Fin.prod_univ_six, slotM, slotN, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hrearr : ∀ (r0 r1 r2 r3 s0 s1 s2 s3 m0 m1 m2 m3 n0 n1 n2 n3 w0 w1 w2 w3 w4 w5 : ℝ),
        (r0 * r1 * r2 * r3) * (s0 * s1 * s2 * s3) *
          ((m0 * m1 * m2 * m3) * (n0 * n1 * n2 * n3) * (w0 * w1 * w2 * w3 * w4 * w5)) =
        (w0 * r0 * s0 * m0 * n0) * (w1 * r1 * m1) * (w2 * r2 * m2) *
           (w3 * r3 * s3 * m3 * n3) * (w4 * s1 * n1) * (w5 * s2 * n2) := by
      intros; ring
    exact hrearr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  simp_rw [hexp_a]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1; refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [← Finset.mul_sum]; congr 1
  let f6 (k : Fin 6) (ak : Fin J) : ℝ :=
    match k with
    | 0 => wt (α 0, ak) * orthoQHermite lam (r 0) (newCellRep hl hJ ak) *
        orthoQHermite lam (r' 0) (newCellRep hl hJ ak) *
        orthoQHermite lam (m.val 0) (newCellRep hl hJ ak) * orthoQHermite lam (n.val 0) (newCellRep hl hJ ak)
    | 1 => wt (α 1, ak) * orthoQHermite lam (r 1) (newCellRep hl hJ ak) * orthoQHermite lam (m.val 1) (newCellRep hl hJ ak)
    | 2 => wt (α 2, ak) * orthoQHermite lam (r 2) (newCellRep hl hJ ak) * orthoQHermite lam (m.val 2) (newCellRep hl hJ ak)
    | 3 => wt (α 3, ak) * orthoQHermite lam (r 3) (newCellRep hl hJ ak) *
        orthoQHermite lam (r' 3) (newCellRep hl hJ ak) *
        orthoQHermite lam (m.val 3) (newCellRep hl hJ ak) * orthoQHermite lam (n.val 3) (newCellRep hl hJ ak)
    | 4 => wt (α 4, ak) * orthoQHermite lam (r' 1) (newCellRep hl hJ ak) * orthoQHermite lam (n.val 1) (newCellRep hl hJ ak)
    | 5 => wt (α 5, ak) * orthoQHermite lam (r' 2) (newCellRep hl hJ ak) * orthoQHermite lam (n.val 2) (newCellRep hl hJ ak)
  have hprod_eq : (∏ k : Fin 6, sixVarDiscFactor hl hJ₀ hJ τ b α r r' m n k) =
      ∏ k : Fin 6, ∑ ak : Fin J, f6 k ak := Finset.prod_congr rfl fun k _ => by fin_cases k <;> rfl
  rw [hprod_eq, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.prod_univ_six]

/-- Exact fine-cell marginal of `wtPM_pos`:
`∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a) = (1 - exp(-τ)) * J₀⁻¹`. -/
theorem wtPM_pos_sum_fine_eq {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ} (hτ : 0 ≤ τ) (hb : 0 < b) (β : Fin J₀) :
    (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a)) = (1 - Real.exp (-τ)) * (J₀ : ℝ)⁻¹ := by
  have hsym : ∀ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a) = wtPM_pos hl hJ hJ₀ τ b (a, β) := fun a => by
    unfold wtPM_pos
    refine tsum_congr fun m => ?_
    congr 1
    let μ : Measure ℝ := qLaw hl
    let r : ℝ := Real.exp (-(((m + 1 : ℕ) : ℝ) * b))
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (by positivity) hb))
    have hcont := mehlerKernel_continuousOn hl hr0 hr1
    let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
    have hint : Integrable (fun p : ℝ × ℝ => mehlerKernel lam r p.1 p.2)
        ((μ.restrict (coarseCellSet hl hJ₀ β)).prod (μ.restrict (coarseCellSet hl hJ a))) := by
      have h1 : ∀ᵐ p ∂((μ.restrict (coarseCellSet hl hJ₀ β)).prod (μ.restrict (coarseCellSet hl hJ a))), p ∈ I ×ˢ I := by
        have hfst := (Measure.quasiMeasurePreserving_fst (μ := μ.restrict (coarseCellSet hl hJ₀ β))
          (ν := μ.restrict (coarseCellSet hl hJ a))).ae
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => coarseCellSet_subset_Icc hl hJ₀ β hx)
        have hsnd := (Measure.quasiMeasurePreserving_snd (μ := μ.restrict (coarseCellSet hl hJ₀ β))
          (ν := μ.restrict (coarseCellSet hl hJ a))).ae
          (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => coarseCellSet_subset_Icc hl hJ a hy)
        filter_upwards [hfst, hsnd] with p hp1 hp2; exact ⟨hp1, hp2⟩
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => mehlerKernel lam r p.1 p.2)
          ((μ.restrict (coarseCellSet hl hJ₀ β)).prod (μ.restrict (coarseCellSet hl hJ a))) := by
        rw [← Measure.restrict_eq_self_of_ae_mem h1]
        exact hcont.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
      exact (integrable_const M).mono' hmeas (h1.mono fun p hp => hM p hp)
    rw [MeasureTheory.integral_integral_swap hint]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    exact mehlerKernel_symm lam r x y
  simp_rw [hsym]
  exact wtPM_pos_sum_old_eq hl hJ hJ₀ hτ hb β

private lemma sixVar_prod4_le {x0 x1 x2 x3 y0 y1 y2 y3 : ℝ}
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (h0 : x0 ≤ y0) (h1 : x1 ≤ y1) (h2 : x2 ≤ y2) (h3 : x3 ≤ y3) :
    x0 * x1 * x2 * x3 ≤ y0 * y1 * y2 * y3 :=
  mul_le_mul (mul_le_mul (mul_le_mul h0 h1 hx1 (hx0.trans h0)) h2 hx2
    (mul_nonneg (hx0.trans h0) (hx1.trans h1))) h3 hx3
    (mul_nonneg (mul_nonneg (hx0.trans h0) (hx1.trans h1)) (hx2.trans h2))

private lemma sixVar_pow8_le {L0 L1 L2 L3 R0 R1 R2 R3 : ℝ}
    (hL0 : 1 ≤ L0) (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) (hL3 : 1 ≤ L3)
    (hR0 : 1 ≤ R0) (hR1 : 1 ≤ R1) (hR2 : 1 ≤ R2) (hR3 : 1 ≤ R3)
    {p0 p1 p2 p3 q0 q1 q2 q3 : ℕ}
    (hp0 : p0 ≤ 7) (hp1 : p1 ≤ 7) (hp2 : p2 ≤ 7) (hp3 : p3 ≤ 7)
    (hq0 : q0 ≤ 7) (hq1 : q1 ≤ 7) (hq2 : q2 ≤ 7) (hq3 : q3 ≤ 7) :
    (L0 ^ p0 * L1 ^ p1 * L2 ^ p2 * L3 ^ p3) * (R0 ^ q0 * R1 ^ q1 * R2 ^ q2 * R3 ^ q3) ≤
    (L0 ^ 7 * L1 ^ 7 * L2 ^ 7 * L3 ^ 7) * (R0 ^ 7 * R1 ^ 7 * R2 ^ 7 * R3 ^ 7) := by
  have nL0 := zero_le_one.trans hL0; have nL1 := zero_le_one.trans hL1
  have nL2 := zero_le_one.trans hL2; have nL3 := zero_le_one.trans hL3
  have nR0 := zero_le_one.trans hR0; have nR1 := zero_le_one.trans hR1
  have nR2 := zero_le_one.trans hR2; have nR3 := zero_le_one.trans hR3
  exact mul_le_mul
    (sixVar_prod4_le (pow_nonneg nL0 _) (pow_nonneg nL1 _) (pow_nonneg nL2 _) (pow_nonneg nL3 _)
      (pow_le_pow_right₀ hL0 hp0) (pow_le_pow_right₀ hL1 hp1)
      (pow_le_pow_right₀ hL2 hp2) (pow_le_pow_right₀ hL3 hp3))
    (sixVar_prod4_le (pow_nonneg nR0 _) (pow_nonneg nR1 _) (pow_nonneg nR2 _) (pow_nonneg nR3 _)
      (pow_le_pow_right₀ hR0 hq0) (pow_le_pow_right₀ hR1 hq1)
      (pow_le_pow_right₀ hR2 hq2) (pow_le_pow_right₀ hR3 hq3))
    (by positivity) (by positivity)

private def sixVarBump (L0 L1 L2 L3 R0 R1 R2 R3 : ℝ) : Fin 6 → ℝ
  | 0 => L0 ^ 2 * R0 ^ 2
  | 1 => L1 ^ 2
  | 2 => L2 ^ 2
  | 3 => L3 ^ 2 * R3 ^ 2
  | 4 => R1 ^ 2
  | 5 => R2 ^ 2

private lemma sixVar_bump_le (k : Fin 6) {L0 L1 L2 L3 R0 R1 R2 R3 : ℝ}
    (hL0 : 1 ≤ L0) (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) (hL3 : 1 ≤ L3)
    (hR0 : 1 ≤ R0) (hR1 : 1 ≤ R1) (hR2 : 1 ≤ R2) (hR3 : 1 ≤ R3) :
    sixVarBump L0 L1 L2 L3 R0 R1 R2 R3 k *
      ((L0 ^ 5 * L1 ^ 3 * L2 ^ 3 * L3 ^ 5) * (R0 ^ 4 * R1 ^ 3 * R2 ^ 3 * R3 ^ 4)) ≤
    (L0 ^ 7 * L1 ^ 7 * L2 ^ 7 * L3 ^ 7) * (R0 ^ 7 * R1 ^ 7 * R2 ^ 7 * R3 ^ 7) := by
  fin_cases k <;> dsimp only [sixVarBump]
  · exact (by ring : (L0 ^ 2 * R0 ^ 2) * _ = (L0 ^ 7 * L1 ^ 3 * L2 ^ 3 * L3 ^ 5) * (R0 ^ 6 * R1 ^ 3 * R2 ^ 3 * R3 ^ 4)).trans_le
      (sixVar_pow8_le hL0 hL1 hL2 hL3 hR0 hR1 hR2 hR3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact (by ring : L1 ^ 2 * _ = (L0 ^ 5 * L1 ^ 5 * L2 ^ 3 * L3 ^ 5) * (R0 ^ 4 * R1 ^ 3 * R2 ^ 3 * R3 ^ 4)).trans_le
      (sixVar_pow8_le hL0 hL1 hL2 hL3 hR0 hR1 hR2 hR3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact (by ring : L2 ^ 2 * _ = (L0 ^ 5 * L1 ^ 3 * L2 ^ 5 * L3 ^ 5) * (R0 ^ 4 * R1 ^ 3 * R2 ^ 3 * R3 ^ 4)).trans_le
      (sixVar_pow8_le hL0 hL1 hL2 hL3 hR0 hR1 hR2 hR3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact (by ring : (L3 ^ 2 * R3 ^ 2) * _ = (L0 ^ 5 * L1 ^ 3 * L2 ^ 3 * L3 ^ 7) * (R0 ^ 4 * R1 ^ 3 * R2 ^ 3 * R3 ^ 6)).trans_le
      (sixVar_pow8_le hL0 hL1 hL2 hL3 hR0 hR1 hR2 hR3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact (by ring : R1 ^ 2 * _ = (L0 ^ 5 * L1 ^ 3 * L2 ^ 3 * L3 ^ 5) * (R0 ^ 4 * R1 ^ 5 * R2 ^ 3 * R3 ^ 4)).trans_le
      (sixVar_pow8_le hL0 hL1 hL2 hL3 hR0 hR1 hR2 hR3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact (by ring : R2 ^ 2 * _ = (L0 ^ 5 * L1 ^ 3 * L2 ^ 3 * L3 ^ 5) * (R0 ^ 4 * R1 ^ 3 * R2 ^ 5 * R3 ^ 4)).trans_le
      (sixVar_pow8_le hL0 hL1 hL2 hL3 hR0 hR1 hR2 hR3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

private lemma sixVar_rat_pair_eq {D M : ℝ} (hM : M ≠ 0) (a b c d j : ℝ) :
    D * a ^ 7 * b ^ 6 * c ^ 11 * d * j =
    (D / M) * c ^ 4 * d * ((a ^ 2 * b ^ 2) * (M * a ^ 5 * b ^ 4 * c ^ 7 * j)) := by
  field_simp [hM]

private lemma sixVar_rat_sing_eq {D M : ℝ} (hM : M ≠ 0) (a c d j : ℝ) :
    D * a ^ 5 * c ^ 6 * d * j =
    (D / M) * c ^ 4 * d * (a ^ 2 * (M * a ^ 3 * c ^ 2 * j)) := by
  field_simp [hM]

private lemma sixVar_fin_scale_eq {D M : ℝ} (hM : M ≠ 0) (H1 d j P1 P2 : ℝ) :
    (D / M) * H1 ^ 4 * d * (M ^ 6 * H1 ^ 22 * j ^ 6) * (P1 * P2) =
    D * M ^ 5 * H1 ^ 26 * d * j ^ 6 * P1 * P2 := by
  field_simp [hM]

private lemma sixVar_rearr_k (a b c d : ℝ) : a * c * (b * d) = a * b * (c * d) := by ring
private lemma sixVar_assoc_k (a b c d : ℝ) : a * (b * c) * d = (a * b) * (c * d) := by ring
private lemma sixVar_pull_maj (c1 c2 p1 p2 A q1 q2 : ℝ) :
    c1 * c2 * (p1 * (p2 * (A * q1 * q2))) = A * ((c1 * (p1 * q1)) * (c2 * (p2 * q2))) := by ring
private lemma sixVar_pull_tsum (a b c d s : ℝ) : a * b * c * d * s = a * s * b * c * d := by ring

set_option maxHeartbeats 800000 in
/-- Helper: entrywise fine-grid discretization bound for fixed-slot 6-variable matrices. -/
theorem sixVar_disc_sub_cont_entry_le {lam : ℝ} (hl : 0 < lam) :
    ∃ K_6d : ℝ, 0 < K_6d ∧ ∀ {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
      0 ≤ τ → 0 < b → ∀ (h : ℕ) (α : Fin 6 → Fin J₀) (m n : HeadIdx4 h),
        let cG4 := nativeG4_chebRep hl
        let box (q : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
        let tCont (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
          cG4.coeff p.1 * cG4.coeff p.2 *
            ∑ r ∈ box p.1, ∑ r' ∈ box p.2,
              (∏ i : Fin 4, chebToQHCoeff hl (p.1 i) (r i)) *
              (∏ j : Fin 4, chebToQHCoeff hl (p.2 j) (r' j)) *
              ∏ k : Fin 6, sixVarContFactor hl hJ₀ τ b α r r' m n k
        Summable tCont ∧
        |(∑ a : Fin 6 → Fin J,
            fullDressedBasis4 lam m.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1))
              (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
            fullDressedBasis4 lam n.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 4))
              (newCellRep hl hJ (a 5)) (newCellRep hl hJ (a 3)) *
            ∏ k : Fin 6, wtPM_pos hl hJ₀ hJ τ b (α k, a k)) -
          ∑' p, tCont p| ≤
          K_6d * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 6 := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hBq1 : 1 ≤ qHermiteConst lam := by
    have h1 := orthoQHermite_abs_le hl 0 (show (0 : ℝ) ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) from ⟨by linarith, by linarith⟩)
    simp only [orthoQHermite_zero, abs_one, Nat.cast_zero, zero_add, mul_one] at h1; exact h1
  let cG4 := nativeG4_chebRep hl
  have hsumG : Summable (fun l : Fin 4 → ℕ => |cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ 8) :=
    chebRep_summable_poly hl cG4 8
  let S_G : ℝ := ∑' l : Fin 4 → ℕ, |cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ 8
  have hSG_nn : 0 ≤ S_G := tsum_nonneg fun _ => by positivity
  let C_lip : ℝ := (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹
  have hClip_pos : 0 < C_lip := by dsimp only [C_lip]; positivity
  let M_fac : ℝ := 2 * (qHermiteConst lam) ^ 4 + 1
  have hMfac_pos : 0 < M_fac := by dsimp only [M_fac]; positivity
  let D_fac : ℝ := (qHermiteConst lam) ^ 3 * C_lip + 1
  have hDfac_pos : 0 < D_fac := by dsimp only [D_fac]; positivity
  let K_6d : ℝ := 6 * D_fac * M_fac ^ 5 * S_G ^ 2 + 1
  refine ⟨K_6d, by dsimp only [K_6d]; positivity, fun {J₀ J} hJ₀ hJ {τ b} hτ hb h α m n => ?_⟩
  intro cG4' box tCont
  have hJ₀pos : (0 : ℝ) < J₀ := Nat.cast_pos.mpr hJ₀
  have hd_nn : 0 ≤ coarseMeshDiam hl hJ := coarseMeshDiam_nonneg hl hJ
  have hhi_m : ∀ (idx : HeadIdx4 h) (i : Fin 4), ((idx.val i : ℝ) + 1) ≤ (h : ℝ) + 1 := fun idx i => by
    have hi : idx.val i ≤ h :=
      (Finset.single_le_sum (f := fun t => idx.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property)
    exact_mod_cast Nat.add_le_add_right hi 1
  have hwt_sum_old : ∀ β : Fin J₀, (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a)) ≤ (J₀ : ℝ)⁻¹ := fun β =>
    (wtPM_pos_sum_fine_eq hl hJ₀ hJ hτ hb β).le.trans (mul_le_of_le_one_left (by positivity) (by linarith [Real.exp_pos (-τ)]))
  -- Paired and single factor bounds (`M` and `D`):
  have hsingle_bd : ∀ (β : Fin J₀) (r_i m_i : ℕ), ((m_i : ℝ) + 1) ≤ (h : ℝ) + 1 →
      |∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam r_i (newCellRep hl hJ a) *
          orthoQHermite lam m_i (newCellRep hl hJ a)| ≤ M_fac * ((r_i : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ ∧
      |pmCellCoeff hl hJ₀ τ b β r_i m_i| ≤ M_fac * ((r_i : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ ∧
      |(∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam r_i (newCellRep hl hJ a) *
          orthoQHermite lam m_i (newCellRep hl hJ a)) - pmCellCoeff hl hJ₀ τ b β r_i m_i| ≤
        D_fac * ((r_i : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ := fun β r_i m_i hmi => by
    have hBq2 : (qHermiteConst lam) ^ 2 ≤ M_fac := by
      have : (qHermiteConst lam) ^ 2 ≤ (qHermiteConst lam) ^ 4 := pow_le_pow_right₀ hBq1 (by omega)
      dsimp only [M_fac]; linarith
    have hBq2_2 : 2 * (qHermiteConst lam) ^ 2 ≤ M_fac := by
      have : (qHermiteConst lam) ^ 2 ≤ (qHermiteConst lam) ^ 4 := pow_le_pow_right₀ hBq1 (by omega)
      dsimp only [M_fac]; linarith
    have hD1 : qHermiteConst lam * C_lip ≤ D_fac := by
      have h1 : qHermiteConst lam ≤ (qHermiteConst lam) ^ 3 := le_self_pow₀ hBq1 (by omega)
      have h2 := mul_le_mul_of_nonneg_right h1 hClip_pos.le
      dsimp only [D_fac]; linarith
    refine ⟨?_, ?_, ?_⟩
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a : Fin J, |wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam r_i (newCellRep hl hJ a) *
              orthoQHermite lam m_i (newCellRep hl hJ a)|
          ≤ ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a) *
              ((qHermiteConst lam) ^ 2 * ((r_i : ℝ) + 1) * ((h : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (wtPM_pos_nonneg hl hJ₀ hJ hτ hb _)]
            have hwt_nn := wtPM_pos_nonneg hl hJ₀ hJ hτ hb (β, a)
            have h1 := orthoQHermite_abs_le hl r_i (newCellRep_mem hl hJ a)
            have h2 := (orthoQHermite_abs_le hl m_i (newCellRep_mem hl hJ a)).trans (mul_le_mul_of_nonneg_left hmi hBq.le)
            calc _ ≤ wtPM_pos hl hJ₀ hJ τ b (β, a) * (qHermiteConst lam * ((r_i : ℝ) + 1)) * (qHermiteConst lam * ((h : ℝ) + 1)) := by gcongr
              _ = _ := by ring
        _ = (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a)) * ((qHermiteConst lam) ^ 2 * ((r_i : ℝ) + 1) * ((h : ℝ) + 1)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (J₀ : ℝ)⁻¹ * (M_fac * ((r_i : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2) := by
            have hr1 : (r_i : ℝ) + 1 ≤ ((r_i : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r_i]) (by omega)
            have hh1 : (h : ℝ) + 1 ≤ ((h : ℝ) + 1) ^ 2 := le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) h]) (by omega)
            exact mul_le_mul (hwt_sum_old β) (by gcongr) (by positivity) (by positivity)
        _ = _ := by ring
    · have h1 := pmCellCoeff_abs_le hl hJ₀ hτ hb β r_i m_i
      have hm2 : ((m_i : ℝ) + 1) ^ 2 ≤ ((h : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hmi 2
      exact h1.trans (by gcongr)
    · have h1 := sum_wtPM_pos_mul_e_mul_e_sub_pmCellCoeff_le hl hJ₀ hJ hτ hb β r_i m_i
      have hm4 : ((m_i : ℝ) + 1) ^ 4 ≤ ((h : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) hmi 4
      refine h1.trans ?_
      change qHermiteConst lam * C_lip * ((r_i : ℝ) + 1) ^ 5 * ((m_i : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ≤ _
      gcongr
  have hpair_bd : ∀ (β : Fin J₀) (r1 r2 m1 n1 : ℕ), ((m1 : ℝ) + 1) ≤ (h : ℝ) + 1 → ((n1 : ℝ) + 1) ≤ (h : ℝ) + 1 →
      |∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam r1 (newCellRep hl hJ a) *
          orthoQHermite lam r2 (newCellRep hl hJ a) * orthoQHermite lam m1 (newCellRep hl hJ a) *
          orthoQHermite lam n1 (newCellRep hl hJ a)| ≤
        M_fac * ((r1 : ℝ) + 1) ^ 5 * ((r2 : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹ ∧
      |∑ p ∈ Finset.range (r1 + r2 + 1), tripleQH hl r1 r2 p * pmPairKernel hl hJ₀ τ b β p m1 n1| ≤
        M_fac * ((r1 : ℝ) + 1) ^ 5 * ((r2 : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹ ∧
      |(∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam r1 (newCellRep hl hJ a) *
          orthoQHermite lam r2 (newCellRep hl hJ a) * orthoQHermite lam m1 (newCellRep hl hJ a) *
          orthoQHermite lam n1 (newCellRep hl hJ a)) -
       (∑ p ∈ Finset.range (r1 + r2 + 1), tripleQH hl r1 r2 p * pmPairKernel hl hJ₀ τ b β p m1 n1)| ≤
        D_fac * ((r1 : ℝ) + 1) ^ 7 * ((r2 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ :=
    fun β r1 r2 m1 n1 hm1 hn1 => by
      have hBq4 : (qHermiteConst lam) ^ 4 ≤ M_fac := by dsimp only [M_fac]; linarith [pow_nonneg hBq.le 4]
      have hBq4_2 : 2 * (qHermiteConst lam) ^ 4 ≤ M_fac := by dsimp only [M_fac]; linarith
      have hD2 : (qHermiteConst lam) ^ 3 * C_lip ≤ D_fac := by dsimp only [D_fac]; linarith
      have hrew : (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam r1 (newCellRep hl hJ a) *
            orthoQHermite lam r2 (newCellRep hl hJ a) * orthoQHermite lam m1 (newCellRep hl hJ a) *
            orthoQHermite lam n1 (newCellRep hl hJ a)) =
          ∑ p ∈ Finset.range (r1 + r2 + 1), tripleQH hl r1 r2 p *
            ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam p (newCellRep hl hJ a) *
              orthoQHermite lam m1 (newCellRep hl hJ a) * orthoQHermite lam n1 (newCellRep hl hJ a) := by
        have h1 : ∀ a : Fin J,
            wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam r1 (newCellRep hl hJ a) *
              orthoQHermite lam r2 (newCellRep hl hJ a) * orthoQHermite lam m1 (newCellRep hl hJ a) *
              orthoQHermite lam n1 (newCellRep hl hJ a) =
            ∑ p ∈ Finset.range (r1 + r2 + 1), tripleQH hl r1 r2 p *
              (wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam p (newCellRep hl hJ a) *
               orthoQHermite lam m1 (newCellRep hl hJ a) * orthoQHermite lam n1 (newCellRep hl hJ a)) := fun a => by
          have hm := orthoQHermite_mul_eq_sum hl r1 r2 (newCellRep_mem hl hJ a)
          calc _ = (orthoQHermite lam r1 (newCellRep hl hJ a) * orthoQHermite lam r2 (newCellRep hl hJ a)) *
                  (wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam m1 (newCellRep hl hJ a) *
                   orthoQHermite lam n1 (newCellRep hl hJ a)) := by ring
            _ = (∑ p ∈ Finset.range (r1 + r2 + 1), tripleQH hl r1 r2 p * orthoQHermite lam p (newCellRep hl hJ a)) * _ := by rw [hm]
            _ = _ := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
        simp_rw [h1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
      refine ⟨?_, ?_, ?_⟩
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ a : Fin J, |wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam r1 (newCellRep hl hJ a) *
                orthoQHermite lam r2 (newCellRep hl hJ a) * orthoQHermite lam m1 (newCellRep hl hJ a) *
                orthoQHermite lam n1 (newCellRep hl hJ a)|
            ≤ ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a) *
                ((qHermiteConst lam) ^ 4 * ((r1 : ℝ) + 1) * ((r2 : ℝ) + 1) * ((h : ℝ) + 1) ^ 2) := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (wtPM_pos_nonneg hl hJ₀ hJ hτ hb _)]
              have hwt_nn := wtPM_pos_nonneg hl hJ₀ hJ hτ hb (β, a)
              have h1 := orthoQHermite_abs_le hl r1 (newCellRep_mem hl hJ a)
              have h2 := orthoQHermite_abs_le hl r2 (newCellRep_mem hl hJ a)
              have h3 := (orthoQHermite_abs_le hl m1 (newCellRep_mem hl hJ a)).trans (mul_le_mul_of_nonneg_left hm1 hBq.le)
              have h4 := (orthoQHermite_abs_le hl n1 (newCellRep_mem hl hJ a)).trans (mul_le_mul_of_nonneg_left hn1 hBq.le)
              calc _ ≤ wtPM_pos hl hJ₀ hJ τ b (β, a) * (qHermiteConst lam * ((r1 : ℝ) + 1)) *
                    (qHermiteConst lam * ((r2 : ℝ) + 1)) * (qHermiteConst lam * ((h : ℝ) + 1)) *
                    (qHermiteConst lam * ((h : ℝ) + 1)) := by gcongr
                _ = _ := by ring
          _ = (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a)) *
                ((qHermiteConst lam) ^ 4 * ((r1 : ℝ) + 1) * ((r2 : ℝ) + 1) * ((h : ℝ) + 1) ^ 2) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (J₀ : ℝ)⁻¹ * (M_fac * ((r1 : ℝ) + 1) ^ 5 * ((r2 : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7) := by
              have hr1 : (r1 : ℝ) + 1 ≤ ((r1 : ℝ) + 1) ^ 5 := le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r1]) (by omega)
              have hr2 : (r2 : ℝ) + 1 ≤ ((r2 : ℝ) + 1) ^ 4 := le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r2]) (by omega)
              have hh2 : ((h : ℝ) + 1) ^ 2 ≤ ((h : ℝ) + 1) ^ 7 := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) h]) (by omega)
              exact mul_le_mul (hwt_sum_old β) (by gcongr) (by positivity) (by positivity)
          _ = _ := by generalize ((r1 : ℝ) + 1) = R1; generalize ((r2 : ℝ) + 1) = R2; generalize ((h : ℝ) + 1) = H1; ring
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ p ∈ Finset.range (r1 + r2 + 1), |tripleQH hl r1 r2 p * pmPairKernel hl hJ₀ τ b β p m1 n1|
            ≤ ∑ _p ∈ Finset.range (r1 + r2 + 1),
                (2 * (qHermiteConst lam) ^ 4 * ((r1 : ℝ) + 1) ^ 4 * ((r2 : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hple : p ≤ r1 + r2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
              have hpprod : ((p : ℝ) + 1) ≤ ((r1 : ℝ) + 1) * ((r2 : ℝ) + 1) :=
                nat_succ_le_mul_succ_of_le hple
              have hp3 : ((p : ℝ) + 1) ^ 3 ≤ ((r1 : ℝ) + 1) ^ 3 * ((r2 : ℝ) + 1) ^ 3 := by
                rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hpprod 3
              have hm4 : ((m1 : ℝ) + 1) ^ 4 ≤ ((h : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) hm1 4
              have hn3 : ((n1 : ℝ) + 1) ^ 3 ≤ ((h : ℝ) + 1) ^ 3 := pow_le_pow_left₀ (by positivity) hn1 3
              rw [abs_mul]
              have h1 := tripleQH_abs_le hl r1 r2 p
              have h2 : |pmPairKernel hl hJ₀ τ b β p m1 n1| ≤
                  2 * (qHermiteConst lam) ^ 3 * (((r1 : ℝ) + 1) ^ 3 * ((r2 : ℝ) + 1) ^ 3) *
                    ((h : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 3 * (J₀ : ℝ)⁻¹ := by
                refine (pmPairKernel_abs_le hl hJ₀ hτ hb β p m1 n1).trans ?_
                have hA : 2 * (qHermiteConst lam) ^ 3 * ((p : ℝ) + 1) ^ 3 ≤
                    2 * (qHermiteConst lam) ^ 3 * (((r1 : ℝ) + 1) ^ 3 * ((r2 : ℝ) + 1) ^ 3) :=
                  mul_le_mul_of_nonneg_left hp3 (by positivity)
                have hB : 2 * (qHermiteConst lam) ^ 3 * ((p : ℝ) + 1) ^ 3 * ((m1 : ℝ) + 1) ^ 4 ≤
                    2 * (qHermiteConst lam) ^ 3 * (((r1 : ℝ) + 1) ^ 3 * ((r2 : ℝ) + 1) ^ 3) * ((h : ℝ) + 1) ^ 4 :=
                  mul_le_mul hA hm4 (by positivity) (by positivity)
                have hC := mul_le_mul hB hn3 (by positivity) (by positivity)
                exact mul_le_mul_of_nonneg_right hC (by positivity)
              calc _ ≤ (qHermiteConst lam * ((r1 : ℝ) + 1)) * _ := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
                _ = _ := by generalize ((r1 : ℝ) + 1) = R1; generalize ((r2 : ℝ) + 1) = R2; generalize ((h : ℝ) + 1) = H1; ring
          _ = ((r1 + r2 + 1 : ℕ) : ℝ) * (2 * (qHermiteConst lam) ^ 4 * ((r1 : ℝ) + 1) ^ 4 * ((r2 : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (((r1 : ℝ) + 1) * ((r2 : ℝ) + 1)) * (M_fac * ((r1 : ℝ) + 1) ^ 4 * ((r2 : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹) := by
              have hc : ((r1 + r2 + 1 : ℕ) : ℝ) ≤ ((r1 : ℝ) + 1) * ((r2 : ℝ) + 1) :=
                nat_add_succ_le_mul_succ r1 r2
              gcongr
          _ = _ := by generalize ((r1 : ℝ) + 1) = R1; generalize ((r2 : ℝ) + 1) = R2; generalize ((h : ℝ) + 1) = H1; ring
      · rw [hrew, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ p ∈ Finset.range (r1 + r2 + 1),
              |tripleQH hl r1 r2 p * (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam p (newCellRep hl hJ a) *
                  orthoQHermite lam m1 (newCellRep hl hJ a) * orthoQHermite lam n1 (newCellRep hl hJ a)) -
               tripleQH hl r1 r2 p * pmPairKernel hl hJ₀ τ b β p m1 n1|
            ≤ ∑ _p ∈ Finset.range (r1 + r2 + 1),
                ((qHermiteConst lam) ^ 3 * C_lip * ((r1 : ℝ) + 1) ^ 6 * ((r2 : ℝ) + 1) ^ 5 *
                  ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hple : p ≤ r1 + r2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
              have hpprod : ((p : ℝ) + 1) ≤ ((r1 : ℝ) + 1) * ((r2 : ℝ) + 1) :=
                nat_succ_le_mul_succ_of_le hple
              have hp5 : ((p : ℝ) + 1) ^ 5 ≤ ((r1 : ℝ) + 1) ^ 5 * ((r2 : ℝ) + 1) ^ 5 := by
                rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hpprod 5
              have hm6 : ((m1 : ℝ) + 1) ^ 6 ≤ ((h : ℝ) + 1) ^ 6 := pow_le_pow_left₀ (by positivity) hm1 6
              have hn5 : ((n1 : ℝ) + 1) ^ 5 ≤ ((h : ℝ) + 1) ^ 5 := pow_le_pow_left₀ (by positivity) hn1 5
              rw [← mul_sub, abs_mul]
              have h1 := tripleQH_abs_le hl r1 r2 p
              have h2 : |(∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam p (newCellRep hl hJ a) *
                    orthoQHermite lam m1 (newCellRep hl hJ a) * orthoQHermite lam n1 (newCellRep hl hJ a)) -
                  pmPairKernel hl hJ₀ τ b β p m1 n1| ≤
                  (qHermiteConst lam) ^ 2 * C_lip * (((r1 : ℝ) + 1) ^ 5 * ((r2 : ℝ) + 1) ^ 5) *
                    ((h : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 5 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ := by
                refine (pmPairKernel_sub_act_abs_le hl hJ₀ hJ hτ hb β p m1 n1).trans ?_
                have hA : (qHermiteConst lam) ^ 2 * C_lip * ((p : ℝ) + 1) ^ 5 ≤
                    (qHermiteConst lam) ^ 2 * C_lip * (((r1 : ℝ) + 1) ^ 5 * ((r2 : ℝ) + 1) ^ 5) :=
                  mul_le_mul_of_nonneg_left hp5 (by positivity)
                have hB := mul_le_mul hA hm6 (by positivity) (by positivity)
                have hC := mul_le_mul hB hn5 (by positivity) (by positivity)
                have hD := mul_le_mul_of_nonneg_right hC hd_nn
                exact mul_le_mul_of_nonneg_right hD (by positivity)
              calc _ ≤ (qHermiteConst lam * ((r1 : ℝ) + 1)) * _ := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
                _ = _ := by generalize ((r1 : ℝ) + 1) = R1; generalize ((r2 : ℝ) + 1) = R2; generalize ((h : ℝ) + 1) = H1; ring
          _ = ((r1 + r2 + 1 : ℕ) : ℝ) * ((qHermiteConst lam) ^ 3 * C_lip * ((r1 : ℝ) + 1) ^ 6 * ((r2 : ℝ) + 1) ^ 5 *
                ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (((r1 : ℝ) + 1) * ((r2 : ℝ) + 1)) * (D_fac * ((r1 : ℝ) + 1) ^ 6 * ((r2 : ℝ) + 1) ^ 5 *
                ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) := by
              have hc : ((r1 + r2 + 1 : ℕ) : ℝ) ≤ ((r1 : ℝ) + 1) * ((r2 : ℝ) + 1) :=
                nat_add_succ_le_mul_succ r1 r2
              gcongr
          _ = _ := by generalize ((r1 : ℝ) + 1) = R1; generalize ((r2 : ℝ) + 1) = R2; generalize ((h : ℝ) + 1) = H1; ring
  let tDisc (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    cG4.coeff p.1 * cG4.coeff p.2 *
      ∑ r ∈ box p.1, ∑ r' ∈ box p.2,
        (∏ i : Fin 4, chebToQHCoeff hl (p.1 i) (r i)) *
        (∏ j : Fin 4, chebToQHCoeff hl (p.2 j) (r' j)) *
        ∏ k : Fin 6, sixVarDiscFactor hl hJ₀ hJ τ b α r r' m n k
  let maj (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    (|cG4.coeff p.1| * ∏ i : Fin 4, ((p.1 i : ℝ) + 1) ^ 8) *
    (|cG4.coeff p.2| * ∏ j : Fin 4, ((p.2 j : ℝ) + 1) ^ 8)
  have hsum_maj : Summable maj := hsumG.mul_of_nonneg hsumG (fun _ => by positivity) (fun _ => by positivity)
  have htsum_maj : (∑' p, maj p) = S_G ^ 2 := by
    have hgn : Summable (fun l : Fin 4 → ℕ => ‖|cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ 8‖) :=
      hsumG.congr fun l => (Real.norm_of_nonneg (by positivity)).symm
    dsimp only [maj, S_G]; rw [sq, tsum_mul_tsum_of_summable_norm hgn hgn]
  -- Pointwise bounds on `tDisc`, `tCont`, `tDisc - tCont` for each `p = (l, l')`:
  have ht_bd : ∀ p : (Fin 4 → ℕ) × (Fin 4 → ℕ),
      |tDisc p| ≤ (M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6) * maj p ∧
      |tCont p| ≤ (M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6) * maj p ∧
      |tDisc p - tCont p| ≤ (6 * D_fac * M_fac ^ 5 * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 6) * maj p := by
    rintro ⟨l, l'⟩
    have hcard_box : ∀ q : Fin 4 → ℕ, ((box q).card : ℝ) = ∏ i : Fin 4, ((q i : ℝ) + 1) := fun q => by
      dsimp only [box]; rw [Fintype.card_piFinset]; push_cast
      exact Finset.prod_congr rfl fun i _ => by simp
    have hcheb1 : ∀ (q r : Fin 4 → ℕ), |∏ i : Fin 4, chebToQHCoeff hl (q i) (r i)| ≤ 1 := fun q r => by
      rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (q i) (r i)
    have hbox_le : ∀ r ∈ box l, ∀ r' ∈ box l',
        let Mk (k : Fin 6) : ℝ :=
          match k with
          | 0 => M_fac * ((l 0 : ℝ) + 1) ^ 5 * ((l' 0 : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹
          | 1 => M_fac * ((l 1 : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹
          | 2 => M_fac * ((l 2 : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹
          | 3 => M_fac * ((l 3 : ℝ) + 1) ^ 5 * ((l' 3 : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹
          | 4 => M_fac * ((l' 1 : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹
          | 5 => M_fac * ((l' 2 : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹
        (∀ k : Fin 6, |sixVarDiscFactor hl hJ₀ hJ τ b α r r' m n k| ≤ Mk k ∧
                      |sixVarContFactor hl hJ₀ τ b α r r' m n k| ≤ Mk k) ∧
        (∏ k : Fin 6, Mk k) ≤ M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6 *
          (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7) ∧
        |(∏ k : Fin 6, sixVarDiscFactor hl hJ₀ hJ τ b α r r' m n k) -
         (∏ k : Fin 6, sixVarContFactor hl hJ₀ τ b α r r' m n k)| ≤
          6 * D_fac * M_fac ^ 5 * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 6 *
            (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7) := by
      intro r hr r' hr' Mk
      have hrl : ∀ i : Fin 4, ((r i : ℝ) + 1) ≤ (l i : ℝ) + 1 := fun i => by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr i))
        exact_mod_cast Nat.add_le_add_right this 1
      have hr'l : ∀ j : Fin 4, ((r' j : ℝ) + 1) ≤ (l' j : ℝ) + 1 := fun j => by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr' j))
        exact_mod_cast Nat.add_le_add_right this 1
      have h0 := hpair_bd (α 0) (r 0) (r' 0) (m.val 0) (n.val 0) (hhi_m m 0) (hhi_m n 0)
      have h1 := hsingle_bd (α 1) (r 1) (m.val 1) (hhi_m m 1)
      have h2 := hsingle_bd (α 2) (r 2) (m.val 2) (hhi_m m 2)
      have h3 := hpair_bd (α 3) (r 3) (r' 3) (m.val 3) (n.val 3) (hhi_m m 3) (hhi_m n 3)
      have h4 := hsingle_bd (α 4) (r' 1) (n.val 1) (hhi_m n 1)
      have h5 := hsingle_bd (α 5) (r' 2) (n.val 2) (hhi_m n 2)
      have hpair_mono : ∀ {a b a' b' : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a' → b ≤ b' →
          M_fac * a ^ 5 * b ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹ ≤
          M_fac * a' ^ 5 * b' ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹ := fun ha hb ha' hb' =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha ha' 5) hMfac_pos.le)
            (pow_le_pow_left₀ hb hb' 4) (pow_nonneg hb 4) (mul_nonneg hMfac_pos.le (pow_nonneg (ha.trans ha') 5)))
          (by positivity)) (by positivity)
      have hsing_mono : ∀ {a a' : ℝ}, 0 ≤ a → a ≤ a' →
          M_fac * a ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ ≤
          M_fac * a' ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ := fun ha ha' =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha ha' 3) hMfac_pos.le) (by positivity)) (by positivity)
      have hMk : ∀ k : Fin 6, |sixVarDiscFactor hl hJ₀ hJ τ b α r r' m n k| ≤ Mk k ∧
          |sixVarContFactor hl hJ₀ τ b α r r' m n k| ≤ Mk k := fun k => by
        fin_cases k
        · exact ⟨h0.1.trans (hpair_mono (by positivity) (by positivity) (hrl 0) (hr'l 0)),
                 h0.2.1.trans (hpair_mono (by positivity) (by positivity) (hrl 0) (hr'l 0))⟩
        · exact ⟨h1.1.trans (hsing_mono (by positivity) (hrl 1)),
                 h1.2.1.trans (hsing_mono (by positivity) (hrl 1))⟩
        · exact ⟨h2.1.trans (hsing_mono (by positivity) (hrl 2)),
                 h2.2.1.trans (hsing_mono (by positivity) (hrl 2))⟩
        · exact ⟨h3.1.trans (hpair_mono (by positivity) (by positivity) (hrl 3) (hr'l 3)),
                 h3.2.1.trans (hpair_mono (by positivity) (by positivity) (hrl 3) (hr'l 3))⟩
        · exact ⟨h4.1.trans (hsing_mono (by positivity) (hr'l 1)),
                 h4.2.1.trans (hsing_mono (by positivity) (hr'l 1))⟩
        · exact ⟨h5.1.trans (hsing_mono (by positivity) (hr'l 2)),
                 h5.2.1.trans (hsing_mono (by positivity) (hr'l 2))⟩
      have hMprod_eq : (∏ k : Fin 6, Mk k) =
          M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6 *
            (((l 0 : ℝ) + 1) ^ 5 * ((l 1 : ℝ) + 1) ^ 3 * ((l 2 : ℝ) + 1) ^ 3 * ((l 3 : ℝ) + 1) ^ 5) *
            (((l' 0 : ℝ) + 1) ^ 4 * ((l' 1 : ℝ) + 1) ^ 3 * ((l' 2 : ℝ) + 1) ^ 3 * ((l' 3 : ℝ) + 1) ^ 4) := by
        rw [Fin.prod_univ_six]; dsimp only [Mk]
        generalize ((l 0 : ℝ) + 1) = L0; generalize ((l 1 : ℝ) + 1) = L1
        generalize ((l 2 : ℝ) + 1) = L2; generalize ((l 3 : ℝ) + 1) = L3
        generalize ((l' 0 : ℝ) + 1) = R0; generalize ((l' 1 : ℝ) + 1) = R1
        generalize ((l' 2 : ℝ) + 1) = R2; generalize ((l' 3 : ℝ) + 1) = R3
        generalize ((h : ℝ) + 1) = H1; ring
      have hl1 : ∀ i : Fin 4, (1 : ℝ) ≤ (l i : ℝ) + 1 := fun i => le_add_of_nonneg_left (Nat.cast_nonneg _)
      have hl'1 : ∀ j : Fin 4, (1 : ℝ) ≤ (l' j : ℝ) + 1 := fun j => le_add_of_nonneg_left (Nat.cast_nonneg _)
      have hh1 : (1 : ℝ) ≤ (h : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
      have hh_nn : (0 : ℝ) ≤ (h : ℝ) + 1 := zero_le_one.trans hh1
      have hJinv_nn : (0 : ℝ) ≤ (J₀ : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg J₀)
      have hMprod_le : (∏ k : Fin 6, Mk k) ≤ M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6 *
          (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7) := by
        rw [hMprod_eq, Fin.prod_univ_four, Fin.prod_univ_four,
          mul_assoc (M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6),
          mul_assoc (M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6)]
        exact mul_le_mul_of_nonneg_left
          (sixVar_pow8_le (hl1 0) (hl1 1) (hl1 2) (hl1 3) (hl'1 0) (hl'1 1) (hl'1 2) (hl'1 3)
            (p0 := 5) (p1 := 3) (p2 := 3) (p3 := 5) (q0 := 4) (q1 := 3) (q2 := 3) (q3 := 4)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (mul_nonneg (mul_nonneg (pow_nonneg hMfac_pos.le _) (pow_nonneg hh_nn _)) (pow_nonneg hJinv_nn _))
      refine ⟨hMk, hMprod_le, ?_⟩
      refine (abs_prod6_sub_prod6_le _ _ Mk (fun k => (hMk k).1) (fun k => (hMk k).2)).trans ?_
      have hMk_pos : ∀ k : Fin 6, 0 < Mk k := fun k => by fin_cases k <;> dsimp only [Mk] <;> positivity
      have hMne : M_fac ≠ 0 := hMfac_pos.ne'
      have hD_nn : 0 ≤ D_fac := hDfac_pos.le
      have hd_nn : 0 ≤ coarseMeshDiam hl hJ := coarseMeshDiam_nonneg hl hJ
      have htail6_nn : 0 ≤ coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ := mul_nonneg hd_nn hJinv_nn
      have htail_nn : 0 ≤ ((h : ℝ) + 1) ^ 11 * (coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) :=
        mul_nonneg (pow_nonneg hh_nn _) htail6_nn
      have hh46 : ((h : ℝ) + 1) ^ 4 ≤ ((h : ℝ) + 1) ^ 6 := pow_le_pow_right₀ hh1 (by decide)
      have hpair_diff : ∀ {val a b a' b' : ℝ},
          0 ≤ a → 0 ≤ b → a ≤ a' → b ≤ b' →
          val ≤ D_fac * a ^ 7 * b ^ 6 * ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ →
          val ≤ (D_fac / M_fac) * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ *
            ((a' ^ 2 * b' ^ 2) * (M_fac * a' ^ 5 * b' ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹)) := by
        intro val a b a' b' ha hb haa hbb hv
        refine hv.trans ?_
        have hstep : D_fac * a ^ 7 * b ^ 6 * ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ≤
            D_fac * a' ^ 7 * b' ^ 6 * ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ := by
          simp only [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ ha haa 7)
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hbb 6) htail_nn)
            (mul_nonneg (pow_nonneg hb 6) htail_nn) (pow_nonneg (ha.trans haa) 7)) hD_nn
        exact hstep.trans_eq (sixVar_rat_pair_eq hMne a' b' ((h : ℝ) + 1) (coarseMeshDiam hl hJ) (J₀ : ℝ)⁻¹)
      have hsing_diff : ∀ {val a a' : ℝ},
          0 ≤ a → a ≤ a' →
          val ≤ D_fac * a ^ 5 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ →
          val ≤ (D_fac / M_fac) * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ *
            (a' ^ 2 * (M_fac * a' ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹)) := by
        intro val a a' ha haa hv
        refine hv.trans ?_
        have hstep : D_fac * a ^ 5 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ≤
            D_fac * a' ^ 5 * ((h : ℝ) + 1) ^ 6 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ := by
          simp only [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ ha haa 5)
            (mul_le_mul_of_nonneg_right hh46 htail6_nn)
            (mul_nonneg (pow_nonneg hh_nn 4) htail6_nn) (pow_nonneg (ha.trans haa) 5)) hD_nn
        exact hstep.trans_eq (sixVar_rat_sing_eq hMne a' ((h : ℝ) + 1) (coarseMeshDiam hl hJ) (J₀ : ℝ)⁻¹)
      let Bv := sixVarBump ((l 0 : ℝ) + 1) ((l 1 : ℝ) + 1) ((l 2 : ℝ) + 1) ((l 3 : ℝ) + 1)
        ((l' 0 : ℝ) + 1) ((l' 1 : ℝ) + 1) ((l' 2 : ℝ) + 1) ((l' 3 : ℝ) + 1)
      have hterm_k : ∀ k : Fin 6,
          |sixVarDiscFactor hl hJ₀ hJ τ b α r r' m n k - sixVarContFactor hl hJ₀ τ b α r r' m n k| *
            ∏ j ∈ Finset.univ.erase k, Mk j ≤
          D_fac * M_fac ^ 5 * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 6 *
            (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7) := by
        intro k
        have hrat : |sixVarDiscFactor hl hJ₀ hJ τ b α r r' m n k - sixVarContFactor hl hJ₀ τ b α r r' m n k| ≤
            (D_fac / M_fac) * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (Bv k * Mk k) :=
          match k with
          | 0 => hpair_diff (add_nonneg (Nat.cast_nonneg _) zero_le_one) (add_nonneg (Nat.cast_nonneg _) zero_le_one) (hrl 0) (hr'l 0) h0.2.2
          | 1 => hsing_diff (add_nonneg (Nat.cast_nonneg _) zero_le_one) (hrl 1) h1.2.2
          | 2 => hsing_diff (add_nonneg (Nat.cast_nonneg _) zero_le_one) (hrl 2) h2.2.2
          | 3 => hpair_diff (add_nonneg (Nat.cast_nonneg _) zero_le_one) (add_nonneg (Nat.cast_nonneg _) zero_le_one) (hrl 3) (hr'l 3) h3.2.2
          | 4 => hsing_diff (add_nonneg (Nat.cast_nonneg _) zero_le_one) (hr'l 1) h4.2.2
          | 5 => hsing_diff (add_nonneg (Nat.cast_nonneg _) zero_le_one) (hr'l 2) h5.2.2
        have hprod_k : Mk k * ∏ j ∈ Finset.univ.erase k, Mk j = ∏ j : Fin 6, Mk j :=
          Finset.mul_prod_erase Finset.univ Mk (Finset.mem_univ k)
        have hbump : Bv k *
            ((((l 0 : ℝ) + 1) ^ 5 * ((l 1 : ℝ) + 1) ^ 3 * ((l 2 : ℝ) + 1) ^ 3 * ((l 3 : ℝ) + 1) ^ 5) *
             (((l' 0 : ℝ) + 1) ^ 4 * ((l' 1 : ℝ) + 1) ^ 3 * ((l' 2 : ℝ) + 1) ^ 3 * ((l' 3 : ℝ) + 1) ^ 4)) ≤
            (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7) := by
          rw [Fin.prod_univ_four, Fin.prod_univ_four]
          exact sixVar_bump_le k (hl1 0) (hl1 1) (hl1 2) (hl1 3) (hl'1 0) (hl'1 1) (hl'1 2) (hl'1 3)
        calc |sixVarDiscFactor hl hJ₀ hJ τ b α r r' m n k - sixVarContFactor hl hJ₀ τ b α r r' m n k| *
              ∏ j ∈ Finset.univ.erase k, Mk j
            ≤ ((D_fac / M_fac) * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * Bv k) *
              (Mk k * ∏ j ∈ Finset.univ.erase k, Mk j) :=
                (mul_le_mul_of_nonneg_right hrat
                  (Finset.prod_nonneg (s := Finset.univ.erase k) fun j _ => (hMk_pos j).le)).trans_eq
                  (sixVar_assoc_k _ _ _ _)
          _ = (D_fac / M_fac) * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ *
                (M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6) *
                (Bv k * ((((l 0 : ℝ) + 1) ^ 5 * ((l 1 : ℝ) + 1) ^ 3 * ((l 2 : ℝ) + 1) ^ 3 * ((l 3 : ℝ) + 1) ^ 5) *
                 (((l' 0 : ℝ) + 1) ^ 4 * ((l' 1 : ℝ) + 1) ^ 3 * ((l' 2 : ℝ) + 1) ^ 3 * ((l' 3 : ℝ) + 1) ^ 4))) := by
              rw [hprod_k, hMprod_eq, mul_assoc (M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6)]
              exact sixVar_rearr_k _ _ _ _
          _ ≤ (D_fac / M_fac) * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ *
                (M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6) *
                ((∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7)) := by
              exact mul_le_mul_of_nonneg_left hbump (mul_nonneg
                (mul_nonneg (mul_nonneg (div_nonneg hD_nn hMfac_pos.le) (pow_nonneg hh_nn _)) hd_nn)
                (mul_nonneg (mul_nonneg (pow_nonneg hMfac_pos.le _) (pow_nonneg hh_nn _)) (pow_nonneg hJinv_nn _)))
          _ = D_fac * M_fac ^ 5 * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 6 *
                (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7) :=
              sixVar_fin_scale_eq hMne _ _ _ _ _
      exact (Finset.sum_le_sum fun k _ => hterm_k k).trans (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        simp only [mul_assoc]; exact le_rfl)
    have hpow8 : ∀ q : Fin 4 → ℕ, (∏ i : Fin 4, ((q i : ℝ) + 1)) * (∏ i : Fin 4, ((q i : ℝ) + 1) ^ 7) =
        ∏ i : Fin 4, ((q i : ℝ) + 1) ^ 8 := fun q => by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ => by ring
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [tDisc, maj]; rw [abs_mul, abs_mul]
      let B_M := M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6 *
        (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7)
      have hb : |∑ r ∈ box l, ∑ r' ∈ box l', (∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
          ∏ k : Fin 6, sixVarDiscFactor hl hJ₀ hJ τ b α r r' m n k| ≤ ∑ _r ∈ box l, ∑ _r' ∈ box l', B_M :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r' hr' => by
            rw [abs_mul, abs_mul]
            have h3 : |∏ k : Fin 6, sixVarDiscFactor hl hJ₀ hJ τ b α r r' m n k| ≤ B_M := by
              rw [Finset.abs_prod]
              exact (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => ((hbox_le r hr r' hr').1 k).1).trans
                (hbox_le r hr r' hr').2.1
            calc _ ≤ 1 * 1 * B_M := mul_le_mul (mul_le_mul (hcheb1 l r) (hcheb1 l' r') (abs_nonneg _) zero_le_one) h3 (abs_nonneg _) (mul_nonneg zero_le_one zero_le_one)
              _ = B_M := by rw [one_mul, one_mul]))
      refine (mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq ?_
      simp only [Finset.sum_const, nsmul_eq_mul, hcard_box, B_M]
      calc |cG4.coeff l| * |cG4.coeff l'| * ((∏ i, ((l i : ℝ) + 1)) * ((∏ j, ((l' j : ℝ) + 1)) *
              (M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6 * (∏ i, ((l i : ℝ) + 1) ^ 7) * (∏ j, ((l' j : ℝ) + 1) ^ 7))))
          = (M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6) *
              ((|cG4.coeff l| * ((∏ i, ((l i : ℝ) + 1)) * (∏ i, ((l i : ℝ) + 1) ^ 7))) *
               (|cG4.coeff l'| * ((∏ j, ((l' j : ℝ) + 1)) * (∏ j, ((l' j : ℝ) + 1) ^ 7)))) :=
            sixVar_pull_maj _ _ _ _ _ _ _
        _ = _ := by rw [hpow8 l, hpow8 l']
    · dsimp only [tCont, maj]; rw [abs_mul, abs_mul]
      let B_M := M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6 *
        (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7)
      have hb : |∑ r ∈ box l, ∑ r' ∈ box l', (∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
          ∏ k : Fin 6, sixVarContFactor hl hJ₀ τ b α r r' m n k| ≤ ∑ _r ∈ box l, ∑ _r' ∈ box l', B_M :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r' hr' => by
            rw [abs_mul, abs_mul]
            have h3 : |∏ k : Fin 6, sixVarContFactor hl hJ₀ τ b α r r' m n k| ≤ B_M := by
              rw [Finset.abs_prod]
              exact (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => ((hbox_le r hr r' hr').1 k).2).trans
                (hbox_le r hr r' hr').2.1
            calc _ ≤ 1 * 1 * B_M := mul_le_mul (mul_le_mul (hcheb1 l r) (hcheb1 l' r') (abs_nonneg _) zero_le_one) h3 (abs_nonneg _) (mul_nonneg zero_le_one zero_le_one)
              _ = B_M := by rw [one_mul, one_mul]))
      refine (mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq ?_
      simp only [Finset.sum_const, nsmul_eq_mul, hcard_box, B_M]
      calc |cG4.coeff l| * |cG4.coeff l'| * ((∏ i, ((l i : ℝ) + 1)) * ((∏ j, ((l' j : ℝ) + 1)) *
              (M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6 * (∏ i, ((l i : ℝ) + 1) ^ 7) * (∏ j, ((l' j : ℝ) + 1) ^ 7))))
          = (M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6) *
              ((|cG4.coeff l| * ((∏ i, ((l i : ℝ) + 1)) * (∏ i, ((l i : ℝ) + 1) ^ 7))) *
               (|cG4.coeff l'| * ((∏ j, ((l' j : ℝ) + 1)) * (∏ j, ((l' j : ℝ) + 1) ^ 7)))) :=
            sixVar_pull_maj _ _ _ _ _ _ _
        _ = _ := by rw [hpow8 l, hpow8 l']
    · dsimp only [tDisc, tCont, maj]; rw [← mul_sub, abs_mul, abs_mul]
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
      let B_D := 6 * D_fac * M_fac ^ 5 * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 6 *
        (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7)
      have hb : |∑ r ∈ box l, ∑ r' ∈ box l', (∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
          ((∏ k : Fin 6, sixVarDiscFactor hl hJ₀ hJ τ b α r r' m n k) -
           (∏ k : Fin 6, sixVarContFactor hl hJ₀ τ b α r r' m n k))| ≤ ∑ _r ∈ box l, ∑ _r' ∈ box l', B_D :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r' hr' => by
            rw [abs_mul, abs_mul]
            calc _ ≤ 1 * 1 * B_D :=
                  mul_le_mul (mul_le_mul (hcheb1 l r) (hcheb1 l' r') (abs_nonneg _) zero_le_one)
                    (hbox_le r hr r' hr').2.2 (abs_nonneg _) (mul_nonneg zero_le_one zero_le_one)
              _ = B_D := by rw [one_mul, one_mul]))
      refine (mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq ?_
      simp only [Finset.sum_const, nsmul_eq_mul, hcard_box, B_D]
      calc |cG4.coeff l| * |cG4.coeff l'| * ((∏ i, ((l i : ℝ) + 1)) * ((∏ j, ((l' j : ℝ) + 1)) *
              (6 * D_fac * M_fac ^ 5 * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 6 *
                (∏ i, ((l i : ℝ) + 1) ^ 7) * (∏ j, ((l' j : ℝ) + 1) ^ 7))))
          = (6 * D_fac * M_fac ^ 5 * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 6) *
              ((|cG4.coeff l| * ((∏ i, ((l i : ℝ) + 1)) * (∏ i, ((l i : ℝ) + 1) ^ 7))) *
               (|cG4.coeff l'| * ((∏ j, ((l' j : ℝ) + 1)) * (∏ j, ((l' j : ℝ) + 1) ^ 7)))) :=
            sixVar_pull_maj _ _ _ _ _ _ _
        _ = _ := by rw [hpow8 l, hpow8 l']
  have hsum_tD : Summable tDisc :=
    Summable.of_norm_bounded (hsum_maj.mul_left _) fun p => by rw [Real.norm_eq_abs]; exact (ht_bd p).1
  have hsum_tC : Summable tCont :=
    Summable.of_norm_bounded (hsum_maj.mul_left _) fun p => by rw [Real.norm_eq_abs]; exact (ht_bd p).2.1
  refine ⟨hsum_tC, ?_⟩
  rw [sixVar_fineSum_eq_tsum hl hJ₀ hJ hτ hb h α m n, ← hsum_tD.tsum_sub hsum_tC]
  let C_diff : ℝ := 6 * D_fac * M_fac ^ 5 * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 6
  have hle : ∀ p, ‖tDisc p - tCont p‖ ≤ C_diff * maj p := fun p => by
    rw [Real.norm_eq_abs]; exact (ht_bd p).2.2
  have hsum_rhs : Summable (fun p => C_diff * maj p) := hsum_maj.mul_left C_diff
  have hsum_abs : Summable (fun p => ‖tDisc p - tCont p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum_rhs
  have h1 : |∑' p, (tDisc p - tCont p)| ≤ ∑' p, ‖tDisc p - tCont p‖ := by
    rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hsum_abs
  have h2 : (∑' p, ‖tDisc p - tCont p‖) ≤ ∑' p, C_diff * maj p :=
    Summable.tsum_le_tsum hle hsum_abs hsum_rhs
  have h3 : (∑' p, C_diff * maj p) = (6 * D_fac * M_fac ^ 5 * S_G ^ 2) * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 6 := by
    rw [tsum_mul_left, htsum_maj]; exact sixVar_pull_tsum _ _ _ _ _
  refine (h1.trans (h2.trans_eq h3)).trans ?_
  have hK : 6 * D_fac * M_fac ^ 5 * S_G ^ 2 ≤ K_6d := by dsimp only [K_6d]; linarith
  gcongr

/-- **Fixed-Slot 6-Variable Zero-`h`-Loss, Zero-`J₀`-Loss `H^s → H^s` Bound:**
discharges the cumulant-error block of `sixTermMatB`! -/
theorem sixVar_wtPM_hs_op_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_6 : ℝ, 0 < C_6 ∧ ∀ {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 →
      ∀ (c : (Fin 6 → Fin J₀) → ℂ) {M : ℝ} (hM : 0 ≤ M) (hc : ∀ α, ‖c α‖ ≤ M) (h : ℕ) (ξ : HeadIdx4 h → ℂ),
        let M6 (m n : HeadIdx4 h) : ℂ :=
          ∑ α : Fin 6 → Fin J₀, c α *
            ((∑ a : Fin 6 → Fin J,
                fullDressedBasis4 lam m.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1))
                  (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
                fullDressedBasis4 lam n.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 4))
                  (newCellRep hl hJ (a 5)) (newCellRep hl hJ (a 3)) *
                ∏ k : Fin 6, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ)
        hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, M6 m n * ξ n) ≤
          C_6 * M * ((τ * b) ^ (-(4 * s + 16 : ℤ)) + ((h : ℝ) + 1) ^ (4 * s + 34) * coarseMeshDiam hl hJ) *
            hsNorm s ξ := by
  obtain ⟨Cp1, hCp1_pos, hpmPair⟩ := pmPairKernel_weighted_schur hl s
  obtain ⟨C1s, hC1s_pos, hpmCell_s⟩ := pmCellCoeff_weighted_l1_le hl s
  obtain ⟨C10, hC10_pos, hpmCell_0⟩ := pmCellCoeff_weighted_l1_le hl 0
  obtain ⟨K_6d, hK6d_pos, hdisc⟩ := sixVar_disc_sub_cont_entry_le hl
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let cG4 := nativeG4_chebRep hl
  let P_deg : ℕ := s + 8
  have hsumG : Summable (fun l : Fin 4 → ℕ => |cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg) :=
    chebRep_summable_poly hl cG4 P_deg
  let S_G : ℝ := ∑' l : Fin 4 → ℕ, |cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg
  have hSG_nn : 0 ≤ S_G := tsum_nonneg fun _ => by positivity
  let K_cont : ℝ := (Cp1 * qHermiteConst lam) ^ 2 * (C1s * C10) ^ 2 * S_G ^ 2
  have hKcont_nn : 0 ≤ K_cont := by dsimp only [K_cont]; positivity
  let C_6 : ℝ := K_cont + K_6d + 1
  refine ⟨C_6, by dsimp only [C_6]; positivity, fun {J₀ J} hJ₀ hJ {τ b} hτ hb hθ1 c {M} hM hc h ξ => ?_⟩
  intro M6
  have hτ0 : 0 ≤ τ := by linarith
  have hθpos : 0 < τ * b := mul_pos (by linarith) hb
  have hJ₀pos : (0 : ℝ) < J₀ := Nat.cast_pos.mpr hJ₀
  have hJ₀ne : (J₀ : ℝ) ≠ 0 := hJ₀pos.ne'
  let box (q : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
  let tCont (α : Fin 6 → Fin J₀) (m n : HeadIdx4 h) (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    cG4.coeff p.1 * cG4.coeff p.2 *
      ∑ r ∈ box p.1, ∑ r' ∈ box p.2,
        (∏ i : Fin 4, chebToQHCoeff hl (p.1 i) (r i)) *
        (∏ j : Fin 4, chebToQHCoeff hl (p.2 j) (r' j)) *
        ∏ k : Fin 6, sixVarContFactor hl hJ₀ τ b α r r' m n k
  let M6_cont (m n : HeadIdx4 h) : ℂ :=
    ∑ α : Fin 6 → Fin J₀, c α * ((∑' p, tCont α m n p : ℝ) : ℂ)
  -- Part A: discretization error `M6 - M6_cont` via `sixVar_disc_sub_cont_entry_le` + `op_hsNorm_le_of_entry_bound`!
  have hdiff_entry : ∀ m n : HeadIdx4 h,
      ‖M6 m n - M6_cont m n‖ ≤ K_6d * M * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ := by
    intro m n
    dsimp only [M6, M6_cont]; rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hcard6 : (Fintype.card (Fin 6 → Fin J₀) : ℝ) = (J₀ : ℝ) ^ 6 := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    calc ∑ α : Fin 6 → Fin J₀, ‖c α * _ - c α * _‖
        ≤ ∑ _α : Fin 6 → Fin J₀, (M * (K_6d * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 6)) := by
          refine Finset.sum_le_sum fun α _ => ?_
          rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hc α) (hdisc hJ₀ hJ hτ0 hb h α m n).2 (abs_nonneg _) hM
      _ = (J₀ : ℝ) ^ 6 * (M * (K_6d * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 6)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard6]
      _ = K_6d * M * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ := by
          generalize ((h : ℝ) + 1) = H1; field_simp [hJ₀ne]
  have hdiff_op : hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (M6 m n - M6_cont m n) * ξ n) ≤
      K_6d * M * ((h : ℝ) + 1) ^ (4 * s + 34) * coarseMeshDiam hl hJ * hsNorm s ξ := by
    refine (op_hsNorm_le_of_entry_bound s h (fun m n => M6 m n - M6_cont m n)
      (by have := coarseMeshDiam_nonneg hl hJ; positivity) hdiff_entry ξ).trans_eq ?_
    rw [show 4 * s + 34 = 26 + (4 * s + 8) by omega, pow_add]; generalize ((h : ℝ) + 1) = H1; ring
  -- Part B: zero-`h`-loss, zero-`J₀`-loss Schur bound on `M6_cont`!
  let maj (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    (|cG4.coeff p.1| * ∏ i : Fin 4, ((p.1 i : ℝ) + 1) ^ P_deg) *
    (|cG4.coeff p.2| * ∏ j : Fin 4, ((p.2 j : ℝ) + 1) ^ P_deg)
  have hsum_maj : Summable maj := hsumG.mul_of_nonneg hsumG (fun _ => by positivity) (fun _ => by positivity)
  have htsum_maj : (∑' p, maj p) = S_G ^ 2 := by
    have hgn : Summable (fun l : Fin 4 → ℕ => ‖|cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg‖) :=
      hsumG.congr fun l => (Real.norm_of_nonneg (mul_nonneg (abs_nonneg _)
        (Finset.prod_nonneg fun i _ => pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _))).symm
    dsimp only [maj, S_G]; rw [sq, tsum_mul_tsum_of_summable_norm hgn hgn]
  have hcont_op : hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, M6_cont m n * ξ n) ≤
      K_cont * M * (τ * b) ^ (-(4 * s + 16 : ℤ)) * hsNorm s ξ := by
    have hrew : (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, M6_cont m n * ξ n) =
        fun m => ∑ α : Fin 6 → Fin J₀, c α *
          ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ), ∑ n : HeadIdx4 h, ((tCont α m n p : ℝ) : ℂ) * ξ n := by
      funext m; dsimp only [M6_cont]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hma : ∀ n : HeadIdx4 h, c α * ((∑' p, tCont α m n p : ℝ) : ℂ) * ξ n =
          c α * (((∑' p, tCont α m n p : ℝ) : ℂ) * ξ n) := fun n => mul_assoc _ _ _
      simp_rw [hma]; rw [← Finset.mul_sum]; congr 1
      have hsc : ∀ n : HeadIdx4 h, Summable (fun p => ((tCont α m n p : ℝ) : ℂ) * ξ n) :=
        fun n => (Complex.ofRealCLM.summable (hdisc hJ₀ hJ hτ0 hb h α m n).1).mul_right (ξ n)
      rw [Summable.tsum_finsetSum (fun n _ => hsc n)]
      exact Finset.sum_congr rfl fun n _ => by rw [tsum_mul_right, Complex.ofReal_tsum]
    rw [hrew]
    refine (hsNorm_sum_le s Finset.univ _).trans ?_
    have hper_α : ∀ α : Fin 6 → Fin J₀,
        hsNorm s (fun m : HeadIdx4 h => c α *
          ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ), ∑ n : HeadIdx4 h, ((tCont α m n p : ℝ) : ℂ) * ξ n) ≤
          M * ((Cp1 * qHermiteConst lam) ^ 2 * (C1s * C10) ^ 2 * (τ * b) ^ (-(4 * s + 16 : ℤ)) *
            (J₀ : ℝ)⁻¹ ^ 6 * S_G ^ 2 * hsNorm s ξ) := by
      intro α
      rw [hsNorm_smul_complex]
      let B_p (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
        ((Cp1 * qHermiteConst lam) ^ 2 * (C1s * C10) ^ 2 * (τ * b) ^ (-(4 * s + 16 : ℤ)) *
          (J₀ : ℝ)⁻¹ ^ 6 * hsNorm s ξ) * maj p
      have hB_nn : ∀ p, 0 ≤ B_p p := fun p => by
        dsimp only [B_p, maj]
        have := zpow_nonneg hθpos.le (-(4 * s + 16 : ℤ)); have := hsNorm_nonneg s ξ; positivity
      have hf_sum : ∀ m : HeadIdx4 h, Summable (fun p => ∑ n : HeadIdx4 h, ((tCont α m n p : ℝ) : ℂ) * ξ n) :=
        fun m => summable_sum fun n _ => (Complex.ofRealCLM.summable (hdisc hJ₀ hJ hτ0 hb h α m n).1).mul_right (ξ n)
      have hf_le : ∀ p : (Fin 4 → ℕ) × (Fin 4 → ℕ),
          hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, ((tCont α m n p : ℝ) : ℂ) * ξ n) ≤ B_p p := by
        rintro ⟨l, l'⟩
        have hpull : (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, ((tCont α m n (l, l') : ℝ) : ℂ) * ξ n) =
            fun m => ((cG4.coeff l * cG4.coeff l' : ℝ) : ℂ) *
              ∑ r ∈ box l, ∑ r' ∈ box l',
                (((∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) : ℝ) : ℂ) *
                ∑ n : HeadIdx4 h, ((∏ k : Fin 6, sixVarContFactor hl hJ₀ τ b α r r' m n k : ℝ) : ℂ) * ξ n := by
          funext m; dsimp only [tCont]
          simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
          exact Finset.sum_congr rfl fun n _ => by ring
        rw [hpull, hsNorm_smul_complex, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have hbox_inner : ∀ r ∈ box l, ∀ r' ∈ box l',
            hsNorm s (fun m : HeadIdx4 h =>
              (((∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) : ℝ) : ℂ) *
              ∑ n : HeadIdx4 h, ((∏ k : Fin 6, sixVarContFactor hl hJ₀ τ b α r r' m n k : ℝ) : ℂ) * ξ n) ≤
            (Cp1 * qHermiteConst lam) ^ 2 * (C1s * C10) ^ 2 * (τ * b) ^ (-(4 * s + 16 : ℤ)) * (J₀ : ℝ)⁻¹ ^ 6 *
              (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) * hsNorm s ξ := by
          intro r hr r' hr'
          rw [hsNorm_smul_complex, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have hc1 : |∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)| ≤ 1 := by
            rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (l i) (r i)
          have hc2 : |∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)| ≤ 1 := by
            rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => chebToQHCoeff_abs_le_one hl (l' j) (r' j)
          let K1d (i : Fin 4) (j q : ℕ) : ℂ :=
            match i with
            | 0 => ((∑ p ∈ Finset.range (r 0 + r' 0 + 1), tripleQH hl (r 0) (r' 0) p * pmPairKernel hl hJ₀ τ b (α 0) p j q : ℝ) : ℂ)
            | 1 => ((pmCellCoeff hl hJ₀ τ b (α 1) (r 1) j * pmCellCoeff hl hJ₀ τ b (α 4) (r' 1) q : ℝ) : ℂ)
            | 2 => ((pmCellCoeff hl hJ₀ τ b (α 2) (r 2) j * pmCellCoeff hl hJ₀ τ b (α 5) (r' 2) q : ℝ) : ℂ)
            | 3 => ((∑ p ∈ Finset.range (r 3 + r' 3 + 1), tripleQH hl (r 3) (r' 3) p * pmPairKernel hl hJ₀ τ b (α 3) p j q : ℝ) : ℂ)
          let B1d (i : Fin 4) : ℝ :=
            match i with
            | 0 => Cp1 * qHermiteConst lam * ((l 0 : ℝ) + 1) ^ (s + 6) * ((l' 0 : ℝ) + 1) ^ (s + 5) * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹
            | 1 => (C1s * ((l 1 : ℝ) + 1) ^ (s + 6) * (τ * b) ^ (-(s + 2 : ℤ)) * (J₀ : ℝ)⁻¹) *
                   (C10 * ((l' 1 : ℝ) + 1) ^ (s + 5) * (τ * b) ^ (-(2 : ℤ)) * (J₀ : ℝ)⁻¹)
            | 2 => (C1s * ((l 2 : ℝ) + 1) ^ (s + 6) * (τ * b) ^ (-(s + 2 : ℤ)) * (J₀ : ℝ)⁻¹) *
                   (C10 * ((l' 2 : ℝ) + 1) ^ (s + 5) * (τ * b) ^ (-(2 : ℤ)) * (J₀ : ℝ)⁻¹)
            | 3 => Cp1 * qHermiteConst lam * ((l 3 : ℝ) + 1) ^ (s + 6) * ((l' 3 : ℝ) + 1) ^ (s + 5) * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹
          have hfac_eq : ∀ m n : HeadIdx4 h,
              ((∏ k : Fin 6, sixVarContFactor hl hJ₀ τ b α r r' m n k : ℝ) : ℂ) = ∏ i : Fin 4, K1d i (m.val i) (n.val i) := fun m n => by
            rw [Fin.prod_univ_six, Fin.prod_univ_four]
            simp only [sixVarContFactor, K1d, Complex.ofReal_mul]; ring
          have hrl : ∀ i : Fin 4, ((r i : ℝ) + 1) ≤ (l i : ℝ) + 1 := fun i => by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr i))
            exact_mod_cast Nat.add_le_add_right this 1
          have hr'l : ∀ j : Fin 4, ((r' j : ℝ) + 1) ≤ (l' j : ℝ) + 1 := fun j => by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr' j))
            exact_mod_cast Nat.add_le_add_right this 1
          have hpair1d : ∀ (β : Fin J₀) (r1 r2 l1 l2 : ℕ),
              ((r1 : ℝ) + 1) ≤ (l1 : ℝ) + 1 → ((r2 : ℝ) + 1) ≤ (l2 : ℝ) + 1 →
              let K (j q : ℕ) : ℂ := ((∑ p ∈ Finset.range (r1 + r2 + 1), tripleQH hl r1 r2 p * pmPairKernel hl hJ₀ τ b β p j q : ℝ) : ℂ)
              (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K j.val q.val‖ ≤
                Cp1 * qHermiteConst lam * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹) ∧
              (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K j.val q.val‖ ≤
                Cp1 * qHermiteConst lam * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹) := by
              intro β r1 r2 l1 l2 h1l h2l K
              have hpt : ∀ j q : ℕ, ‖K j q‖ ≤ ∑ p ∈ Finset.range (r1 + r2 + 1),
                  |tripleQH hl r1 r2 p| * ‖(pmPairKernel hl hJ₀ τ b β p j q : ℂ)‖ := fun j q => by
                dsimp only [K]; rw [Complex.norm_real, Real.norm_eq_abs]
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => by
                  rw [abs_mul, Complex.norm_real, Real.norm_eq_abs])
              have hθnn := zpow_nonneg hθpos.le (-(s + 4 : ℤ))
              have hbp : ∀ p ∈ Finset.range (r1 + r2 + 1),
                  |tripleQH hl r1 r2 p| * (Cp1 * ((p : ℝ) + 1) ^ (s + 4) * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹) ≤
                  Cp1 * qHermiteConst lam * ((l1 : ℝ) + 1) ^ (s + 5) * ((l2 : ℝ) + 1) ^ (s + 4) * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹ :=
                fun p hp => by
                  have hple := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
                  have hpprod : ((p : ℝ) + 1) ≤ ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) :=
                    (nat_succ_le_mul_succ_of_le hple).trans (mul_le_mul h1l h2l (by positivity) (by positivity))
                  have hpp : ((p : ℝ) + 1) ^ (s + 4) ≤ ((l1 : ℝ) + 1) ^ (s + 4) * ((l2 : ℝ) + 1) ^ (s + 4) := by
                    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hpprod (s + 4)
                  calc _ ≤ (qHermiteConst lam * ((l1 : ℝ) + 1)) *
                        (Cp1 * (((l1 : ℝ) + 1) ^ (s + 4) * ((l2 : ℝ) + 1) ^ (s + 4)) * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹) :=
                      mul_le_mul ((tripleQH_abs_le hl r1 r2 p).trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
                    _ = _ := by rw [show s + 5 = (s + 4) + 1 by omega, pow_succ]; ring
              have hcard : ((r1 + r2 + 1 : ℕ) : ℝ) ≤ ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) :=
                (nat_add_succ_le_mul_succ r1 r2).trans (mul_le_mul h1l h2l (by positivity) (by positivity))
              constructor
              · intro j
                calc ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K j.val q.val‖
                    ≤ ∑ p ∈ Finset.range (r1 + r2 + 1), |tripleQH hl r1 r2 p| *
                        ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖(pmPairKernel hl hJ₀ τ b β p j.val q.val : ℂ)‖ := by
                      refine (Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hpt j.val q.val) (by positivity)).trans_eq ?_
                      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
                  _ ≤ ∑ _p ∈ Finset.range (r1 + r2 + 1),
                        (Cp1 * qHermiteConst lam * ((l1 : ℝ) + 1) ^ (s + 5) * ((l2 : ℝ) + 1) ^ (s + 4) * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹) :=
                      Finset.sum_le_sum fun p hp =>
                        (mul_le_mul_of_nonneg_left ((hpmPair hJ₀ hτ hb hθ1 h β p).1 j) (abs_nonneg _)).trans (hbp p hp)
                  _ ≤ _ := by
                      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                      calc _ ≤ (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) * _ := mul_le_mul_of_nonneg_right hcard (by positivity)
                        _ = _ := by rw [show s + 6 = (s + 5) + 1 by omega, show s + 5 = (s + 4) + 1 by omega, pow_succ, pow_succ]; ring
              · intro q
                calc ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K j.val q.val‖
                    ≤ ∑ p ∈ Finset.range (r1 + r2 + 1), |tripleQH hl r1 r2 p| *
                        ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖(pmPairKernel hl hJ₀ τ b β p j.val q.val : ℂ)‖ := by
                      refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpt j.val q.val) (by positivity)).trans_eq ?_
                      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
                  _ ≤ ∑ _p ∈ Finset.range (r1 + r2 + 1),
                        (Cp1 * qHermiteConst lam * ((l1 : ℝ) + 1) ^ (s + 5) * ((l2 : ℝ) + 1) ^ (s + 4) * (τ * b) ^ (-(s + 4 : ℤ)) * (J₀ : ℝ)⁻¹) :=
                      Finset.sum_le_sum fun p hp =>
                        (mul_le_mul_of_nonneg_left ((hpmPair hJ₀ hτ hb hθ1 h β p).2 q) (abs_nonneg _)).trans (hbp p hp)
                  _ ≤ _ := by
                      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                      calc _ ≤ (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) * _ := mul_le_mul_of_nonneg_right hcard (by positivity)
                        _ = _ := by rw [show s + 6 = (s + 5) + 1 by omega, show s + 5 = (s + 4) + 1 by omega, pow_succ, pow_succ]; ring
          have hsch1d : ∀ i : Fin 4,
              (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K1d i j.val q.val‖ ≤ B1d i) ∧
              (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K1d i j.val q.val‖ ≤ B1d i) := fun i => by
            fin_cases i
            · exact hpair1d (α 0) (r 0) (r' 0) (l 0) (l' 0) (hrl 0) (hr'l 0)
            · refine rank1_fin_weighted_schur s h (pmCellCoeff hl hJ₀ τ b (α 1) (r 1)) (pmCellCoeff hl hJ₀ τ b (α 4) (r' 1)) ?_ ?_
              · have h1 := hpmCell_s hJ₀ hτ hb hθ1 h (α 1) (r 1)
                have h2 : ((r 1 : ℝ) + 1) ^ (s + 2) ≤ ((l 1 : ℝ) + 1) ^ (s + 6) :=
                  (pow_le_pow_left₀ (by positivity) (hrl 1) (s + 2)).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l 1)]) (by omega))
                have := zpow_nonneg hθpos.le (-(s + 2 : ℤ)); exact h1.trans (by gcongr)
              · have h1 : (∑ q ∈ Finset.range (h + 1), |pmCellCoeff hl hJ₀ τ b (α 4) (r' 1) q|) ≤
                    C10 * ((r' 1 : ℝ) + 1) ^ 2 * (τ * b) ^ (-(2 : ℤ)) * (J₀ : ℝ)⁻¹ := by
                  simpa using hpmCell_0 hJ₀ hτ hb hθ1 h (α 4) (r' 1)
                have h2 : ((r' 1 : ℝ) + 1) ^ 2 ≤ ((l' 1 : ℝ) + 1) ^ (s + 5) :=
                  (pow_le_pow_left₀ (by positivity) (hr'l 1) 2).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l' 1)]) (by omega))
                have := zpow_nonneg hθpos.le (-(2 : ℤ)); exact h1.trans (by gcongr)
            · refine rank1_fin_weighted_schur s h (pmCellCoeff hl hJ₀ τ b (α 2) (r 2)) (pmCellCoeff hl hJ₀ τ b (α 5) (r' 2)) ?_ ?_
              · have h1 := hpmCell_s hJ₀ hτ hb hθ1 h (α 2) (r 2)
                have h2 : ((r 2 : ℝ) + 1) ^ (s + 2) ≤ ((l 2 : ℝ) + 1) ^ (s + 6) :=
                  (pow_le_pow_left₀ (by positivity) (hrl 2) (s + 2)).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l 2)]) (by omega))
                have := zpow_nonneg hθpos.le (-(s + 2 : ℤ)); exact h1.trans (by gcongr)
              · have h1 : (∑ q ∈ Finset.range (h + 1), |pmCellCoeff hl hJ₀ τ b (α 5) (r' 2) q|) ≤
                    C10 * ((r' 2 : ℝ) + 1) ^ 2 * (τ * b) ^ (-(2 : ℤ)) * (J₀ : ℝ)⁻¹ := by
                  simpa using hpmCell_0 hJ₀ hτ hb hθ1 h (α 5) (r' 2)
                have h2 : ((r' 2 : ℝ) + 1) ^ 2 ≤ ((l' 2 : ℝ) + 1) ^ (s + 5) :=
                  (pow_le_pow_left₀ (by positivity) (hr'l 2) 2).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l' 2)]) (by omega))
                have := zpow_nonneg hθpos.le (-(2 : ℤ)); exact h1.trans (by gcongr)
            · exact hpair1d (α 3) (r 3) (r' 3) (l 3) (l' 3) (hrl 3) (hr'l 3)
          have hBnn : ∀ i : Fin 4, 0 ≤ B1d i := fun i => by
            have := zpow_nonneg hθpos.le (-(s + 4 : ℤ))
            have := zpow_nonneg hθpos.le (-(s + 2 : ℤ))
            have := zpow_nonneg hθpos.le (-(2 : ℤ))
            fin_cases i <;> dsimp only [B1d] <;> positivity
          have hten := tensor_hs_op_bound s h (Equiv.refl (Fin 4)) K1d B1d hBnn (fun i => (hsch1d i).1) (fun i => (hsch1d i).2) ξ
          simp only [Equiv.refl_apply, ← hfac_eq] at hten
          have hBprod : (∏ i : Fin 4, B1d i) =
              (Cp1 * qHermiteConst lam) ^ 2 * (C1s * C10) ^ 2 * (τ * b) ^ (-(4 * s + 16 : ℤ)) * (J₀ : ℝ)⁻¹ ^ 6 *
                (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) := by
            rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_four]; dsimp only [B1d]
            have hz : (τ * b) ^ (-(s + 4 : ℤ)) * (τ * b) ^ (-(s + 2 : ℤ)) * (τ * b) ^ (-(2 : ℤ)) *
                (τ * b) ^ (-(s + 2 : ℤ)) * (τ * b) ^ (-(2 : ℤ)) * (τ * b) ^ (-(s + 4 : ℤ)) =
                (τ * b) ^ (-(4 * s + 16 : ℤ)) := by
              simp_rw [← zpow_add₀ hθpos.ne']; congr 1; omega
            have hrearr : ∀ (p q u x y z j L0 L1 L2 L3 R0 R1 R2 R3 : ℝ),
                (p * L0 * R0 * x * j) * ((q * L1 * y * j) * (u * R1 * z * j)) *
                  ((q * L2 * y * j) * (u * R2 * z * j)) * (p * L3 * R3 * x * j) =
                p ^ 2 * (q * u) ^ 2 * (x * y * z * y * z * x) * j ^ 6 *
                  (L0 * L1 * L2 * L3) * (R0 * R1 * R2 * R3) := by
              intros; ring
            calc _ = (Cp1 * qHermiteConst lam) ^ 2 * (C1s * C10) ^ 2 *
                  ((τ * b) ^ (-(s + 4 : ℤ)) * (τ * b) ^ (-(s + 2 : ℤ)) * (τ * b) ^ (-(2 : ℤ)) *
                   (τ * b) ^ (-(s + 2 : ℤ)) * (τ * b) ^ (-(2 : ℤ)) * (τ * b) ^ (-(s + 4 : ℤ))) * (J₀ : ℝ)⁻¹ ^ 6 *
                  (((l 0 : ℝ) + 1) ^ (s + 6) * ((l 1 : ℝ) + 1) ^ (s + 6) * ((l 2 : ℝ) + 1) ^ (s + 6) * ((l 3 : ℝ) + 1) ^ (s + 6)) *
                  (((l' 0 : ℝ) + 1) ^ (s + 5) * ((l' 1 : ℝ) + 1) ^ (s + 5) * ((l' 2 : ℝ) + 1) ^ (s + 5) * ((l' 3 : ℝ) + 1) ^ (s + 5)) :=
                hrearr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ = _ := by rw [hz]
          calc _ ≤ 1 * 1 * ((∏ i : Fin 4, B1d i) * hsNorm s ξ) :=
                mul_le_mul (mul_le_mul hc1 hc2 (abs_nonneg _) zero_le_one) hten (hsNorm_nonneg s _) (by norm_num)
            _ = _ := by rw [one_mul, one_mul, hBprod]
        refine (mul_le_mul_of_nonneg_left ((hsNorm_sum_le s (box l) _).trans (Finset.sum_le_sum fun r hr =>
          (hsNorm_sum_le s (box l') _).trans (Finset.sum_le_sum fun r' hr' => hbox_inner r hr r' hr'))) (by positivity)).trans ?_
        have hcard_box : ∀ q : Fin 4 → ℕ, ((box q).card : ℝ) = ∏ i : Fin 4, ((q i : ℝ) + 1) := fun q => by
          dsimp only [box]; rw [Fintype.card_piFinset]; push_cast
          exact Finset.prod_congr rfl fun i _ => by simp
        simp only [Finset.sum_const, nsmul_eq_mul, hcard_box]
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
        have hθnn := zpow_nonneg hθpos.le (-(4 * s + 16 : ℤ)); have hξnn := hsNorm_nonneg s ξ
        dsimp only [B_p, maj]
        calc _ = ((Cp1 * qHermiteConst lam) ^ 2 * (C1s * C10) ^ 2 * (τ * b) ^ (-(4 * s + 16 : ℤ)) * (J₀ : ℝ)⁻¹ ^ 6 * hsNorm s ξ) *
              ((|cG4.coeff l| * ((∏ i, ((l i : ℝ) + 1)) * (∏ i, ((l i : ℝ) + 1) ^ (s + 6)))) *
               (|cG4.coeff l'| * ((∏ j, ((l' j : ℝ) + 1)) * (∏ j, ((l' j : ℝ) + 1) ^ (s + 5))))) := by ring
          _ ≤ _ := by gcongr
      have hts := hsNorm_tsum_le s _ B_p hf_sum (hsum_maj.mul_left _) hB_nn hf_le
      have hts' : ∑' p, B_p p = (Cp1 * qHermiteConst lam) ^ 2 * (C1s * C10) ^ 2 * (τ * b) ^ (-(4 * s + 16 : ℤ)) *
          (J₀ : ℝ)⁻¹ ^ 6 * S_G ^ 2 * hsNorm s ξ := by dsimp only [B_p]; rw [tsum_mul_left, htsum_maj]; ring
      rw [hts'] at hts
      exact mul_le_mul (hc α) hts (hsNorm_nonneg s _) hM
    have hcard6 : (Fintype.card (Fin 6 → Fin J₀) : ℝ) = (J₀ : ℝ) ^ 6 := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    calc ∑ α : Fin 6 → Fin J₀, hsNorm s _
        ≤ ∑ _α : Fin 6 → Fin J₀,
            (M * ((Cp1 * qHermiteConst lam) ^ 2 * (C1s * C10) ^ 2 * (τ * b) ^ (-(4 * s + 16 : ℤ)) *
              (J₀ : ℝ)⁻¹ ^ 6 * S_G ^ 2 * hsNorm s ξ)) := Finset.sum_le_sum fun α _ => hper_α α
      _ = (J₀ : ℝ) ^ 6 * (M * ((Cp1 * qHermiteConst lam) ^ 2 * (C1s * C10) ^ 2 * (τ * b) ^ (-(4 * s + 16 : ℤ)) *
            (J₀ : ℝ)⁻¹ ^ 6 * S_G ^ 2 * hsNorm s ξ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard6]
      _ = K_cont * M * (τ * b) ^ (-(4 * s + 16 : ℤ)) * hsNorm s ξ := by
          dsimp only [K_cont]; field_simp [hJ₀ne]
  have hsplit : (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, M6 m n * ξ n) =
      fun m => (∑ n : HeadIdx4 h, M6_cont m n * ξ n) + (∑ n : HeadIdx4 h, (M6 m n - M6_cont m n) * ξ n) := by
    funext m; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun n _ => by ring
  rw [hsplit]
  refine (hsNorm_add_le s _ _).trans ((add_le_add hcont_op hdiff_op).trans ?_)
  have hθnn := zpow_nonneg hθpos.le (-(4 * s + 16 : ℤ))
  have hd_nn := coarseMeshDiam_nonneg hl hJ; have hξnn := hsNorm_nonneg s ξ
  have hH_nn : (0 : ℝ) ≤ ((h : ℝ) + 1) ^ (4 * s + 34) := by positivity
  have hK1_le : K_cont ≤ C_6 := by dsimp only [C_6]; linarith
  have hK2_le : K_6d ≤ C_6 := by dsimp only [C_6]; linarith
  have h1 : K_cont * M * (τ * b) ^ (-(4 * s + 16 : ℤ)) * hsNorm s ξ ≤
      C_6 * M * (τ * b) ^ (-(4 * s + 16 : ℤ)) * hsNorm s ξ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1_le hM) hθnn) hξnn
  have h2 : K_6d * M * ((h : ℝ) + 1) ^ (4 * s + 34) * coarseMeshDiam hl hJ * hsNorm s ξ ≤
      C_6 * M * (((h : ℝ) + 1) ^ (4 * s + 34) * coarseMeshDiam hl hJ) * hsNorm s ξ := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2_le hM) hH_nn) hd_nn) hξnn
    linarith
  linarith

end SixVarBound

end SixBirdsBH.Replica.Gravitational.WallChart
