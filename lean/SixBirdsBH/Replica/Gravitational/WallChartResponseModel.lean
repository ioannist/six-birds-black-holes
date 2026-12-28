import SixBirdsBH.Replica.Gravitational.WallChartResponseBridge

/-!
# M4B.3 Deterministic Model-to-Native `k = 4` and `k = 6` `H^s` Response Bridge

Establishes the deterministic geodesic-model-to-native comparison for BOTH the `k = 4` mean map
(`modelFourCycleObs`) and the `k = 6` derivative operator (`modelDerivOp`) with strictly separated
error budgets `E_slow + E_fast` (ZERO `h, K, D/n_*` growth factor on `ε_disc, τ⁻¹, d_0, θ`):

1. **Section 1 (Universal `H^s` Tensor-Product Schur Bound, `q`-Hermite Product Expansion, and
   `cellProbAvg` `L¹` Contraction):**
   - `orthoQHermite_mul_eq_sum`: exact pointwise polynomial product identity
     `e_a(x) * e_b(x) = ∑ r ∈ Finset.range (a + b + 1), c1(a, b, r) * e_r(x)`.
   - `tensor_hs_op_bound`: uniform-in-`h` 4D weighted Schur `H^s → H^s` operator norm bound for any
     permuted tensor-product kernel `∏_i K_i(m i, n (σ i))`.
   - `rank1_1d_weighted_schur` & `mul_mode_1d_weighted_schur`: 1D weighted Schur bounds for unpaired
     rank-1 factors and paired multiplication operators.
   - `cellProbAvg_l1_sum_le_one`: `∑ α, J₀⁻¹ * |cellProbAvg α e_r| ≤ 1` (ZERO `J₀`, ZERO `r`).
   - `opOfBilin`: exact representing operator on `HermCyclicHead h` of any real-bilinear form.
2. **Section 2 (`k = 4` Mean-Map Model-to-Native Bridge):**
   - `nativeFourCycleTarget hl h θ`, `nativeFourCycleTarget_sub_zero_hs_le` (`≤ C_s * θ`),
   - `coarseBlockCalibrated_cumulant1_and_2` & `normCumulantArray_herm_rev_four`,
   - `cactus4_noSingletons_classification` (exact 3 surviving `RootedCactus 4` when `κ₁ = 0`),
   - `modelFourCycleObs_sub_native_hs_le` with separated `E_slow + E_fast`.
3. **Section 3 (Exact `k = 6` 15-Cactus Classification & Algebraic 8-Term Cancellation):**
   - `modelGammaBilin`, `modelDerivForm`, `modelDerivOp`, `modelDerivHsOp`,
   - exact classification of all 15 singleton-free `RootedCactus 6`,
   - `modelDerivForm_flat_exact_six_terms`: exact algebraic cancellation of all 8 internal-cup terms
     plus `u ≠ v` deletion of `T_012`, leaving `16 * Re(I + A1 + A2 + B + Odd33_A + Odd33_B)`.
4. **Section 4 (`k = 6` Derivative Model-to-Native `H^s → H^s` Bridge & Coarsening Excess):**
   - `model_coarsening_excess_nonneg_and_le` (exact positive coarsening excess eq. (14a), Kill Criterion #5),
   - `modelDerivOp_sub_cyclicTOp_hs_le` with separated `E_slow + E_fast`.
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

set_option maxHeartbeats 1200000

/-! ### Section 1: Universal `H^s` Tensor-Product Schur Bound, `q`-Hermite Products, and Bilinear Operators -/

section TensorSchurAndHelpers

/-- Exact triple-product integral `c1 lam a b r = ∫ e_a(x) e_b(x) e_r(x) dμ_q(x)`. -/
def tripleQH {lam : ℝ} (hl : 0 < lam) (a b r : ℕ) : ℝ :=
  ∫ x, orthoQHermite lam a x * orthoQHermite lam b x * orthoQHermite lam r x ∂(qLaw hl : Measure ℝ)

theorem tripleQH_comm12 {lam : ℝ} (hl : 0 < lam) (a b r : ℕ) :
    tripleQH hl a b r = tripleQH hl b a r := by
  unfold tripleQH; congr 1; funext x; ring

theorem tripleQH_comm23 {lam : ℝ} (hl : 0 < lam) (a b r : ℕ) :
    tripleQH hl a b r = tripleQH hl a r b := by
  unfold tripleQH; congr 1; funext x; ring

theorem tripleQH_zero_of_gt {lam : ℝ} (hl : 0 < lam) {a b r : ℕ}
    (h : a < Int.natAbs ((b : ℤ) - (r : ℤ))) :
    tripleQH hl a b r = 0 :=
  orthoQHermite_triple_zero_of_lt hl (by omega)

theorem tripleQH_abs_le {lam : ℝ} (hl : 0 < lam) (a b r : ℕ) :
    |tripleQH hl a b r| ≤ qHermiteConst lam * ((a : ℝ) + 1) :=
  orthoQHermite_triple_abs_le hl a b r

/-- **Exact Pointwise `q`-Hermite Product Identity:**
for all `a, b : ℕ` and every `x ∈ [-bohrRawRadius lam, bohrRawRadius lam]`,
`e_a(x) * e_b(x) = ∑ r ∈ Finset.range (a + b + 1), tripleQH hl a b r * e_r(x)`. -/
theorem orthoQHermite_mul_eq_sum {lam : ℝ} (hl : 0 < lam) (a b : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    orthoQHermite lam a x * orthoQHermite lam b x =
      ∑ r ∈ Finset.range (a + b + 1), tripleQH hl a b r * orthoQHermite lam r x := by
  let q : ℝ := canonicalHeatQ lam
  have hq0 : 0 < q := Real.exp_pos _
  have hfa : 0 < Real.sqrt (qFact q a) := Real.sqrt_pos.mpr (qFact_pos hq0.le a)
  have hfb : 0 < Real.sqrt (qFact q b) := Real.sqrt_pos.mpr (qFact_pos hq0.le b)
  let P : Polynomial ℝ :=
    Polynomial.C ((Real.sqrt (qFact q a) * Real.sqrt (qFact q b))⁻¹) *
      (qHermitePoly q a * qHermitePoly q b)
  have hP_deg : P.natDegree ≤ a + b := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact le_trans Polynomial.natDegree_mul_le
      (Nat.add_le_add (qHermitePoly_degree_le q a) (qHermitePoly_degree_le q b))
  have hrec := qHermiteCoeffs_reconstruct q (a + b) P hP_deg
  let coeff (r : Fin (a + b + 1)) : ℝ :=
    (qHermiteCoeffs q (a + b) P).get (r.cast (qHermiteCoeffs_length q (a + b) P).symm) *
      Real.sqrt (qFact q r.val)
  have hPeval : ∀ y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      orthoQHermite lam a y * orthoQHermite lam b y =
        ∑ r : Fin (a + b + 1), coeff r * orthoQHermite lam r.val y := fun y hy => by
    have hL : P.eval y = orthoQHermite lam a y * orthoQHermite lam b y := by
      dsimp only [P, q]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
        qHermitePoly_eval_eq_ortho hl a hy, qHermitePoly_eval_eq_ortho hl b hy]
      have hfa' : Real.sqrt (qFact (canonicalHeatQ lam) a) ≠ 0 := hfa.ne'
      have hfb' : Real.sqrt (qFact (canonicalHeatQ lam) b) ≠ 0 := hfb.ne'
      field_simp [hfa', hfb']
    rw [← hL, hrec, Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [q, coeff]
    rw [Polynomial.eval_mul, Polynomial.eval_C, qHermitePoly_eval_eq_ortho hl r.val hy]
    ring
  have hcoeff_eq : ∀ r : Fin (a + b + 1), coeff r = tripleQH hl a b r.val := fun r => by
    unfold tripleQH
    have hint : (∫ y, orthoQHermite lam a y * orthoQHermite lam b y * orthoQHermite lam r.val y ∂(qLaw hl : Measure ℝ)) =
        ∫ y, (∑ k : Fin (a + b + 1), coeff k * (orthoQHermite lam k.val y * orthoQHermite lam r.val y))
          ∂(qLaw hl : Measure ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [qLaw_ae_mem_Icc hl] with y hy
      rw [hPeval y hy, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hint, MeasureTheory.integral_finset_sum _ (fun k _ =>
      qLaw_integrable_of_continuousOn hl
        (continuous_const.mul ((orthoQHermite_continuous lam k.val).mul (orthoQHermite_continuous lam r.val))).continuousOn)]
    have hterm : ∀ k : Fin (a + b + 1),
        (∫ y, coeff k * (orthoQHermite lam k.val y * orthoQHermite lam r.val y) ∂(qLaw hl : Measure ℝ)) =
          if k = r then coeff r else 0 := fun k => by
      rw [integral_const_mul, orthoQHermite_orthog hl k.val r.val]
      by_cases hkr : k = r
      · subst hkr; simp
      · have hne : k.val ≠ r.val := fun h => hkr (Fin.ext h)
        simp [hkr, hne]
    simp_rw [hterm]
    simp
  rw [hPeval x hx]
  simp_rw [hcoeff_eq]
  rw [Fin.sum_univ_eq_sum_range (fun r => tripleQH hl a b r * orthoQHermite lam r x) (a + b + 1)]

/-- **Exact `L¹` Contraction of `cellProbAvg` on `orthoQHermite`:**
`∑ α : Fin J₀, J₀⁻¹ * |cellProbAvg hl hJ₀ α (orthoQHermite lam r)| ≤ 1` (ZERO `J₀`, ZERO `r`!). -/
theorem cellProbAvg_orthoQHermite_l1_le_one {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (r : ℕ) :
    (∑ α : Fin J₀, (J₀ : ℝ)⁻¹ * |cellProbAvg hl hJ₀ α (orthoQHermite lam r)|) ≤ 1 := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : NoAtoms μ := qLaw_noAtoms hl
  have hJ₀r : (0 : ℝ) < J₀ := Nat.cast_pos.mpr hJ₀
  have hce_le : ∀ {p q : ℕ} (hpq : p ≤ q) (hp : p ≤ J₀) (hq : q ≤ J₀),
      coarseEndpoint hl hJ₀ p hp ≤ coarseEndpoint hl hJ₀ q hq := fun hpq hp hq => by
    rcases lt_or_eq_of_le hpq with hlt | rfl
    · exact (coarseEndpoint_strictMono hl hJ₀ hp hq hlt).le
    · exact le_rfl
  have hterm : ∀ α : Fin J₀,
      (J₀ : ℝ)⁻¹ * |cellProbAvg hl hJ₀ α (orthoQHermite lam r)| ≤
        ∫ x in coarseCellSet hl hJ₀ α, |orthoQHermite lam r x| ∂μ := fun α => by
    unfold cellProbAvg
    rw [abs_mul, abs_of_pos hJ₀r, ← mul_assoc, inv_mul_cancel₀ hJ₀r.ne', one_mul]
    have hind : (∫ x, coarseCellInd hl hJ₀ α x * orthoQHermite lam r x ∂μ) =
        ∫ x in coarseCellSet hl hJ₀ α, orthoQHermite lam r x ∂μ := by
      unfold coarseCellInd
      have hrew : (fun x => (coarseCellSet hl hJ₀ α).indicator (fun _ => (1 : ℝ)) x * orthoQHermite lam r x) =
          (coarseCellSet hl hJ₀ α).indicator (orthoQHermite lam r) := by
        funext x; by_cases hx : x ∈ coarseCellSet hl hJ₀ α <;> simp [hx]
      rw [hrew]; unfold coarseCellSet; exact MeasureTheory.integral_indicator measurableSet_Ioc
    rw [hind]
    exact abs_integral_le_integral_abs
  have hdisj : (↑(Finset.univ : Finset (Fin J₀)) : Set (Fin J₀)).PairwiseDisjoint (coarseCellSet hl hJ₀) := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro y hya hyb
    have hlt_or : a.val + 1 ≤ b.val ∨ b.val + 1 ≤ a.val := by
      have : a.val ≠ b.val := fun h => hab (Fin.ext h); omega
    rcases hlt_or with h | h
    · have hle := hce_le h a.isLt b.isLt.le; linarith [hya.2, hyb.1]
    · have hle := hce_le h b.isLt a.isLt.le; linarith [hyb.2, hya.1]
  have hsum_int : (∑ α : Fin J₀, ∫ x in coarseCellSet hl hJ₀ α, |orthoQHermite lam r x| ∂μ) =
      ∫ x, |orthoQHermite lam r x| ∂μ := by
    have hbiU : (∫ x in ⋃ α ∈ (Finset.univ : Finset (Fin J₀)), coarseCellSet hl hJ₀ α,
          |orthoQHermite lam r x| ∂μ) =
        ∑ α : Fin J₀, ∫ x in coarseCellSet hl hJ₀ α, |orthoQHermite lam r x| ∂μ :=
      MeasureTheory.integral_biUnion_finset (μ := μ) Finset.univ
        (fun α _ => measurableSet_Ioc) hdisj
        (fun α _ => ((orthoQHermite_continuous lam r).abs.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          (coarseCellSet_subset_Icc hl hJ₀ α))
    rw [← hbiU]
    have hunion : (⋃ α ∈ (Finset.univ : Finset (Fin J₀)), coarseCellSet hl hJ₀ α) =
        Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam) := by
      ext y
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
      constructor
      · rintro ⟨α, hα⟩
        exact ⟨(coarseEndpoint_mem hl hJ₀ α.val α.isLt.le).1.trans_lt hα.1,
               hα.2.trans (coarseEndpoint_mem hl hJ₀ (α.val + 1) α.isLt).2⟩
      · intro hy; exact exists_mem_coarseCellSet_of_mem_Ioc hl hJ₀ hy
    rw [hunion]
    exact MeasureTheory.setIntegral_eq_integral_of_ae_compl_eq_zero
      ((qLaw_ae_mem_Ioc hl).mono fun y hy hnot => (hnot hy).elim)
  have hint_le_one : (∫ x, |orthoQHermite lam r x| ∂μ) ≤ 1 := by
    have h1 : Integrable (fun x => |orthoQHermite lam r x|) μ :=
      qLaw_integrable_of_continuousOn hl (orthoQHermite_continuous lam r).abs.continuousOn
    have h2 : Integrable (fun x => ((orthoQHermite lam r x) ^ 2 + 1) / 2) μ :=
      qLaw_integrable_of_continuousOn hl
        ((((orthoQHermite_continuous lam r).pow 2).add continuous_const).div_const 2).continuousOn
    have hint2 : (∫ x, ((orthoQHermite lam r x) ^ 2 + 1) / 2 ∂μ) = 1 := by
      have hrew : (fun x => ((orthoQHermite lam r x) ^ 2 + 1) / 2) =
          fun x => (2 : ℝ)⁻¹ * (orthoQHermite lam r x * orthoQHermite lam r x) + (2 : ℝ)⁻¹ := by
        funext x; ring
      have ha : Integrable (fun x => (2 : ℝ)⁻¹ * (orthoQHermite lam r x * orthoQHermite lam r x)) μ :=
        qLaw_integrable_of_continuousOn hl
          (continuous_const.mul ((orthoQHermite_continuous lam r).mul (orthoQHermite_continuous lam r))).continuousOn
      rw [hrew, integral_add ha (integrable_const _), integral_const_mul, orthoQHermite_orthog hl r r,
        if_pos rfl, integral_const, probReal_univ, one_smul]
      norm_num
    calc ∫ x, |orthoQHermite lam r x| ∂μ
        ≤ ∫ x, ((orthoQHermite lam r x) ^ 2 + 1) / 2 ∂μ := by
          refine integral_mono h1 h2 fun x => ?_
          nlinarith [sq_nonneg (|orthoQHermite lam r x| - 1), sq_abs (orthoQHermite lam r x)]
      _ = 1 := hint2
  calc ∑ α : Fin J₀, (J₀ : ℝ)⁻¹ * |cellProbAvg hl hJ₀ α (orthoQHermite lam r)|
      ≤ ∑ α : Fin J₀, ∫ x in coarseCellSet hl hJ₀ α, |orthoQHermite lam r x| ∂μ :=
        Finset.sum_le_sum fun α _ => hterm α
    _ = ∫ x, |orthoQHermite lam r x| ∂μ := hsum_int
    _ ≤ 1 := hint_le_one

/-- **Universal `H^s` Permuted Tensor-Product Operator Norm Bound (ZERO `h` Loss):**
for any permutation `σ : Equiv.Perm (Fin 4)`, any 4 one-dimensional kernels `K : Fin 4 → ℕ → ℕ → ℂ`
whose `s`-weighted 1D row and column sums are bounded by `B i ≥ 0` uniformly over `0 ≤ j, m ≤ h`,
the compressed 4D operator `(T ξ)_m = ∑_n (∏_i K i (m i) (n (σ i))) * ξ_n` satisfies
`hsNorm s (T ξ) ≤ (∏_i B i) * hsNorm s ξ` for ALL `h : ℕ` and ALL `ξ : HeadIdx4 h → ℂ`. -/
theorem tensor_hs_op_bound (s h : ℕ) (σ : Equiv.Perm (Fin 4))
    (K : Fin 4 → ℕ → ℕ → ℂ) (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hrow : ∀ (i : Fin 4) (j : Fin (h + 1)),
      ∑ m : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K i j.val m.val‖ ≤ B i)
    (hcol : ∀ (i : Fin 4) (m : Fin (h + 1)),
      ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K i j.val m.val‖ ≤ B i)
    (ξ : HeadIdx4 h → ℂ) :
    hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (∏ i : Fin 4, K i (m.val i) (n.val (σ i))) * ξ n) ≤
      (∏ i : Fin 4, B i) * hsNorm s ξ := by
  let M_tot : ℝ := ∏ i : Fin 4, B i
  have hM_nn : 0 ≤ M_tot := Finset.prod_nonneg fun i _ => hB i
  have hstd_perm : ∀ n : Fin 4 → ℕ, stdWeight s (fun i => n (σ i)) = stdWeight s n := fun n => by
    unfold stdWeight
    exact Equiv.prod_comp σ (fun i : Fin 4 => ((n i : ℝ) + 1) ^ s)
  let KW : HeadIdx4 h → HeadIdx4 h → ℝ := fun m n =>
    (stdWeight s m.val / stdWeight s n.val) * ‖∏ i : Fin 4, K i (m.val i) (n.val (σ i))‖
  have hKW_eq : ∀ m n : HeadIdx4 h, KW m n =
      ∏ i : Fin 4, (((m.val i : ℝ) + 1) ^ s / ((n.val (σ i) : ℝ) + 1) ^ s) * ‖K i (m.val i) (n.val (σ i))‖ := fun m n => by
    dsimp only [KW]
    rw [← hstd_perm n.val]; unfold stdWeight
    rw [norm_prod, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  have hKW_nn : ∀ m n, 0 ≤ KW m n := fun m n =>
    mul_nonneg (div_nonneg (stdWeight_pos s m.val).le (stdWeight_pos s n.val).le) (norm_nonneg _)
  have hrow4 : ∀ m : HeadIdx4 h, ∑ n : HeadIdx4 h, |KW m n| ≤ M_tot := fun m => by
    simp_rw [abs_of_nonneg (hKW_nn m _), hKW_eq]
    let emb : HeadIdx4 h ↪ (Fin 4 → Fin (h + 1)) :=
      ⟨fun n i => ⟨n.val (σ i), Nat.lt_succ_of_le
        ((Finset.single_le_sum (f := fun t => n.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (σ i))).trans
          (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp n.property))⟩,
       fun a b hab => Subtype.ext (funext fun t => by
         have := congrArg Fin.val (congrFun hab (σ.symm t))
         simpa using this)⟩
    have hsum_le : (∑ n : HeadIdx4 h, ∏ i : Fin 4,
          (((m.val i : ℝ) + 1) ^ s / ((n.val (σ i) : ℝ) + 1) ^ s) * ‖K i (m.val i) (n.val (σ i))‖) ≤
        ∑ n : Fin 4 → Fin (h + 1), ∏ i : Fin 4,
          (((m.val i : ℝ) + 1) ^ s / ((n i : ℝ) + 1) ^ s) * ‖K i (m.val i) (n i).val‖ := by
      have hImg : (∑ n : HeadIdx4 h, ∏ i : Fin 4,
            (((m.val i : ℝ) + 1) ^ s / ((n.val (σ i) : ℝ) + 1) ^ s) * ‖K i (m.val i) (n.val (σ i))‖) =
          ∑ n ∈ Finset.univ.image emb, ∏ i : Fin 4,
            (((m.val i : ℝ) + 1) ^ s / ((n i : ℝ) + 1) ^ s) * ‖K i (m.val i) (n i).val‖ :=
        (Finset.sum_image (f := fun n : Fin 4 → Fin (h + 1) =>
          ∏ i : Fin 4, (((m.val i : ℝ) + 1) ^ s / ((n i : ℝ) + 1) ^ s) * ‖K i (m.val i) (n i).val‖)
          (fun a _ b _ h => emb.injective h)).symm
      rw [hImg]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity
    refine hsum_le.trans ?_
    rw [← Fintype.prod_sum (fun (i : Fin 4) (ni : Fin (h + 1)) =>
      (((m.val i : ℝ) + 1) ^ s / ((ni.val : ℝ) + 1) ^ s) * ‖K i (m.val i) ni.val‖)]
    exact Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun i _ =>
      hrow i ⟨m.val i, Nat.lt_succ_of_le
        ((Finset.single_le_sum (f := fun t => m.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp m.property))⟩
  have hcol4 : ∀ n : HeadIdx4 h, ∑ m : HeadIdx4 h, |KW m n| ≤ M_tot := fun n => by
    simp_rw [abs_of_nonneg (hKW_nn _ n), hKW_eq]
    let emb : HeadIdx4 h ↪ (Fin 4 → Fin (h + 1)) :=
      ⟨fun m i => ⟨m.val i, Nat.lt_succ_of_le
        ((Finset.single_le_sum (f := fun t => m.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp m.property))⟩,
       fun a b hab => Subtype.ext (funext fun i => congrArg Fin.val (congrFun hab i))⟩
    have hsum_le : (∑ m : HeadIdx4 h, ∏ i : Fin 4,
          (((m.val i : ℝ) + 1) ^ s / ((n.val (σ i) : ℝ) + 1) ^ s) * ‖K i (m.val i) (n.val (σ i))‖) ≤
        ∑ m : Fin 4 → Fin (h + 1), ∏ i : Fin 4,
          (((m i : ℝ) + 1) ^ s / ((n.val (σ i) : ℝ) + 1) ^ s) * ‖K i (m i).val (n.val (σ i))‖ := by
      have hImg : (∑ m : HeadIdx4 h, ∏ i : Fin 4,
            (((m.val i : ℝ) + 1) ^ s / ((n.val (σ i) : ℝ) + 1) ^ s) * ‖K i (m.val i) (n.val (σ i))‖) =
          ∑ m ∈ Finset.univ.image emb, ∏ i : Fin 4,
            (((m i : ℝ) + 1) ^ s / ((n.val (σ i) : ℝ) + 1) ^ s) * ‖K i (m i).val (n.val (σ i))‖ :=
        (Finset.sum_image (f := fun m : Fin 4 → Fin (h + 1) =>
          ∏ i : Fin 4, (((m i : ℝ) + 1) ^ s / ((n.val (σ i) : ℝ) + 1) ^ s) * ‖K i (m i).val (n.val (σ i))‖)
          (fun a _ b _ h => emb.injective h)).symm
      rw [hImg]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity
    refine hsum_le.trans ?_
    rw [← Fintype.prod_sum (fun (i : Fin 4) (mi : Fin (h + 1)) =>
      (((mi.val : ℝ) + 1) ^ s / ((n.val (σ i) : ℝ) + 1) ^ s) * ‖K i mi.val (n.val (σ i))‖)]
    exact Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun i _ =>
      hcol i ⟨n.val (σ i), Nat.lt_succ_of_le
        ((Finset.single_le_sum (f := fun t => n.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (σ i))).trans
          (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp n.property))⟩
  let w : HeadIdx4 h → ℂ := fun n => ((stdWeight s n.val * ‖ξ n‖ : ℝ) : ℂ)
  have hw_eq : l2NormSq4 w = hsNormSq s ξ := by
    unfold l2NormSq4 hsNormSq
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [w]
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (stdWeight_pos s n.val).le (norm_nonneg _)), mul_pow]
  have hschur := schur_test_l2 KW hM_nn hrow4 hcol4 w
  rw [hw_eq] at hschur
  have hnorm_le : hsNormSq s (fun m : HeadIdx4 h =>
        ∑ n : HeadIdx4 h, (∏ i : Fin 4, K i (m.val i) (n.val (σ i))) * ξ n) ≤
      l2NormSq4 (fun m => ∑ n : HeadIdx4 h, (KW m n : ℂ) * w n) := by
    unfold hsNormSq l2NormSq4
    refine Finset.sum_le_sum fun m _ => ?_
    have hsum_abs : stdWeight s m.val * ‖∑ n : HeadIdx4 h, (∏ i : Fin 4, K i (m.val i) (n.val (σ i))) * ξ n‖ ≤
        ∑ n : HeadIdx4 h, KW m n * (stdWeight s n.val * ‖ξ n‖) := by
      calc stdWeight s m.val * ‖∑ n : HeadIdx4 h, (∏ i : Fin 4, K i (m.val i) (n.val (σ i))) * ξ n‖
          ≤ stdWeight s m.val * ∑ n : HeadIdx4 h, ‖(∏ i : Fin 4, K i (m.val i) (n.val (σ i))) * ξ n‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (stdWeight_pos s m.val).le
        _ = ∑ n : HeadIdx4 h, stdWeight s m.val * (‖∏ i : Fin 4, K i (m.val i) (n.val (σ i))‖ * ‖ξ n‖) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by rw [norm_mul]
        _ = ∑ n : HeadIdx4 h, KW m n * (stdWeight s n.val * ‖ξ n‖) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            dsimp only [KW]
            have hwn : stdWeight s n.val ≠ 0 := (stdWeight_pos s n.val).ne'
            field_simp [hwn]
    have hrhs_eq : ‖∑ n : HeadIdx4 h, (KW m n : ℂ) * w n‖ = ∑ n : HeadIdx4 h, KW m n * (stdWeight s n.val * ‖ξ n‖) := by
      have hcast : (∑ n : HeadIdx4 h, (KW m n : ℂ) * w n) =
          ((∑ n : HeadIdx4 h, KW m n * (stdWeight s n.val * ‖ξ n‖) : ℝ) : ℂ) := by
        dsimp only [w]; push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun n _ =>
        mul_nonneg (hKW_nn m n) (mul_nonneg (stdWeight_pos s n.val).le (norm_nonneg _)))]
    have hsq_le : (stdWeight s m.val * ‖∑ n : HeadIdx4 h, (∏ i : Fin 4, K i (m.val i) (n.val (σ i))) * ξ n‖) ^ 2 ≤
        ‖∑ n : HeadIdx4 h, (KW m n : ℂ) * w n‖ ^ 2 := by
      rw [hrhs_eq]
      exact pow_le_pow_left₀ (mul_nonneg (stdWeight_pos s m.val).le (norm_nonneg _)) hsum_abs 2
    simpa only [mul_pow] using hsq_le
  calc hsNorm s _ ≤ Real.sqrt (M_tot ^ 2 * hsNormSq s ξ) := Real.sqrt_le_sqrt (hnorm_le.trans hschur)
    _ = M_tot * hsNorm s ξ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM_nn]; rfl

/-- 1D weighted Schur bound for a rank-1 kernel `K j m = α j * β m`. -/
theorem rank1_1d_weighted_schur (s h : ℕ) (α β : ℕ → ℂ) {A B : ℝ}
    (hα_sum : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ s * ‖α j‖))
    (hβ_sum : Summable (fun m : ℕ => ‖β m‖))
    (hA : (∑' j : ℕ, ((j : ℝ) + 1) ^ s * ‖α j‖) ≤ A)
    (hB : (∑' m : ℕ, ‖β m‖) ≤ B) :
    (∀ j : Fin (h + 1),
      ∑ m : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖α j.val * β m.val‖ ≤ A * B) ∧
    (∀ m : Fin (h + 1),
      ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖α j.val * β m.val‖ ≤ A * B) := by
  have hA_nn : 0 ≤ A := (tsum_nonneg fun _ => by positivity).trans hA
  have hB_nn : 0 ≤ B := (tsum_nonneg fun _ => norm_nonneg _).trans hB
  have hα_le : ∀ j : ℕ, ((j : ℝ) + 1) ^ s * ‖α j‖ ≤ A := fun j =>
    (hα_sum.le_tsum j fun _ _ => by positivity).trans hA
  have hβ_le : ∀ m : ℕ, ‖β m‖ ≤ B := fun m =>
    (hβ_sum.le_tsum m fun _ _ => norm_nonneg _).trans hB
  have hsum_α : (∑ j : Fin (h + 1), ((j.val : ℝ) + 1) ^ s * ‖α j.val‖) ≤ A := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ((j : ℝ) + 1) ^ s * ‖α j‖) (h + 1)]
    exact (hα_sum.sum_le_tsum (Finset.range (h + 1)) fun _ _ => by positivity).trans hA
  have hsum_β : (∑ m : Fin (h + 1), ‖β m.val‖) ≤ B := by
    rw [Fin.sum_univ_eq_sum_range (fun m => ‖β m‖) (h + 1)]
    exact (hβ_sum.sum_le_tsum (Finset.range (h + 1)) fun _ _ => norm_nonneg _).trans hB
  constructor
  · intro j
    calc ∑ m : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖α j.val * β m.val‖
        ≤ ∑ m : Fin (h + 1), (((j.val : ℝ) + 1) ^ s * ‖α j.val‖) * ‖β m.val‖ := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_mul, div_mul_eq_mul_div, mul_assoc]
          refine div_le_self (by positivity) ?_
          exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m.val])
      _ = (((j.val : ℝ) + 1) ^ s * ‖α j.val‖) * ∑ m : Fin (h + 1), ‖β m.val‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ A * B := mul_le_mul (hα_le j.val) hsum_β (Finset.sum_nonneg fun _ _ => norm_nonneg _) hA_nn
  · intro m
    calc ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖α j.val * β m.val‖
        ≤ ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s * ‖α j.val‖) * ‖β m.val‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, div_mul_eq_mul_div, mul_assoc]
          refine div_le_self (by positivity) ?_
          exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m.val])
      _ = (∑ j : Fin (h + 1), ((j.val : ℝ) + 1) ^ s * ‖α j.val‖) * ‖β m.val‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ A * B := mul_le_mul hsum_α (hβ_le m.val) (norm_nonneg _) hA_nn

/-- 1D weighted Schur bound for a `q`-Hermite multiplication kernel `K j m = ∑' r, c r * tripleQH hl r j m`. -/
theorem mul_mode_1d_weighted_schur {lam : ℝ} (hl : 0 < lam) (s h : ℕ) (c : ℕ → ℂ) {M : ℝ}
    (hc_sum : Summable (fun r : ℕ => ((r : ℝ) + 1) ^ (s + 2) * ‖c r‖))
    (hM : (∑' r : ℕ, ((r : ℝ) + 1) ^ (s + 2) * ‖c r‖) ≤ M) :
    let K (j m : ℕ) : ℂ := ∑' r : ℕ, c r * ((tripleQH hl r j m : ℝ) : ℂ)
    (∀ j : Fin (h + 1),
      ∑ m : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖ ≤
        2 * qHermiteConst lam * M) ∧
    (∀ m : Fin (h + 1),
      ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖ ≤
        2 * qHermiteConst lam * M) := by
  intro K
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have h1d_row : ∀ (r : ℕ) (j : Fin (h + 1)),
      ∑ m : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * |tripleQH hl r j.val m.val| ≤
        2 * qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2) := fun r j => by
    let S := Finset.univ.filter (fun m : Fin (h + 1) => Int.natAbs ((j.val : ℤ) - (m.val : ℤ)) ≤ r)
    have hsum_eq : (∑ m : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * |tripleQH hl r j.val m.val|) =
        ∑ m ∈ S, (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * |tripleQH hl r j.val m.val| := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
      have hgt : r < Int.natAbs ((j.val : ℤ) - (m.val : ℤ)) := by simpa [S] using hm
      rw [tripleQH_zero_of_gt hl hgt, abs_zero, mul_zero]
    rw [hsum_eq]
    have hcard : S.card ≤ 2 * (r + 1) := by
      have hsub : S.image (fun m : Fin (h + 1) => m.val) ⊆ Finset.Icc (j.val - r) (j.val + r) := by
        intro x hx; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        have hd : Int.natAbs ((j.val : ℤ) - (m.val : ℤ)) ≤ r := (Finset.mem_filter.mp hm).2
        rw [Finset.mem_Icc]; omega
      have h1 : S.card = (S.image fun m : Fin (h + 1) => m.val).card :=
        (Finset.card_image_of_injective S Fin.val_injective).symm
      rw [h1]
      have h2 := Finset.card_le_card hsub; rw [Nat.card_Icc] at h2; omega
    calc ∑ m ∈ S, (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * |tripleQH hl r j.val m.val|
        ≤ ∑ _m ∈ S, qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 1) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hd : Int.natAbs ((j.val : ℤ) - (m.val : ℤ)) ≤ r := (Finset.mem_filter.mp hm).2
          have hrat : ((j.val : ℝ) + 1) / ((m.val : ℝ) + 1) ≤ (r : ℝ) + 1 := by
            rw [div_le_iff₀ (by positivity)]
            have hjle : (j.val : ℝ) ≤ (m.val : ℝ) + (r : ℝ) := by exact_mod_cast (show j.val ≤ m.val + r by omega)
            nlinarith [Nat.cast_nonneg (α := ℝ) m.val, Nat.cast_nonneg (α := ℝ) r]
          have hrats : ((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s ≤ ((r : ℝ) + 1) ^ s := by
            rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hrat s
          calc _ ≤ ((r : ℝ) + 1) ^ s * (qHermiteConst lam * ((r : ℝ) + 1)) :=
                mul_le_mul hrats (tripleQH_abs_le hl r j.val m.val) (abs_nonneg _) (by positivity)
            _ = qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 1) := by rw [pow_succ]; ring
      _ = (S.card : ℝ) * (qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 1)) := by simp
      _ ≤ (2 * ((r : ℝ) + 1)) * (qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 2 * qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2) := by rw [pow_succ]; ring
  have h1d_col : ∀ (r : ℕ) (m : Fin (h + 1)),
      ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * |tripleQH hl r j.val m.val| ≤
        2 * qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2) := fun r m => by
    let S := Finset.univ.filter (fun j : Fin (h + 1) => Int.natAbs ((m.val : ℤ) - (j.val : ℤ)) ≤ r)
    have hsum_eq : (∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * |tripleQH hl r j.val m.val|) =
        ∑ j ∈ S, (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * |tripleQH hl r j.val m.val| := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      have hgt : r < Int.natAbs ((m.val : ℤ) - (j.val : ℤ)) := by simpa [S] using hj
      rw [tripleQH_comm23 hl r j.val m.val, tripleQH_zero_of_gt hl hgt, abs_zero, mul_zero]
    rw [hsum_eq]
    have hcard : S.card ≤ 2 * (r + 1) := by
      have hsub : S.image (fun j : Fin (h + 1) => j.val) ⊆ Finset.Icc (m.val - r) (m.val + r) := by
        intro x hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        have hd : Int.natAbs ((m.val : ℤ) - (j.val : ℤ)) ≤ r := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_Icc]; omega
      have h1 : S.card = (S.image fun m : Fin (h + 1) => m.val).card :=
        (Finset.card_image_of_injective S Fin.val_injective).symm
      rw [h1]
      have h2 := Finset.card_le_card hsub; rw [Nat.card_Icc] at h2; omega
    calc ∑ j ∈ S, (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * |tripleQH hl r j.val m.val|
        ≤ ∑ _j ∈ S, qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hd : Int.natAbs ((m.val : ℤ) - (j.val : ℤ)) ≤ r := (Finset.mem_filter.mp hj).2
          have hrat : ((j.val : ℝ) + 1) / ((m.val : ℝ) + 1) ≤ (r : ℝ) + 1 := by
            rw [div_le_iff₀ (by positivity)]
            have hjle : (j.val : ℝ) ≤ (m.val : ℝ) + (r : ℝ) := by exact_mod_cast (show j.val ≤ m.val + r by omega)
            nlinarith [Nat.cast_nonneg (α := ℝ) m.val, Nat.cast_nonneg (α := ℝ) r]
          have hrats : ((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s ≤ ((r : ℝ) + 1) ^ s := by
            rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hrat s
          calc _ ≤ ((r : ℝ) + 1) ^ s * (qHermiteConst lam * ((r : ℝ) + 1)) :=
                mul_le_mul hrats (tripleQH_abs_le hl r j.val m.val) (abs_nonneg _) (by positivity)
            _ = qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 1) := by rw [pow_succ]; ring
      _ = (S.card : ℝ) * (qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 1)) := by simp
      _ ≤ (2 * ((r : ℝ) + 1)) * (qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 2 * qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2) := by rw [pow_succ]; ring
  have hK_le : ∀ j m : ℕ, ‖K j m‖ ≤ ∑' r : ℕ, ‖c r‖ * |tripleQH hl r j m| := fun j m => by
    have hs : Summable (fun r : ℕ => ‖c r * ((tripleQH hl r j m : ℝ) : ℂ)‖) := by
      refine (hc_sum.mul_left (qHermiteConst lam)).of_nonneg_of_le (fun _ => norm_nonneg _) fun r => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := tripleQH_abs_le hl r j m
      have hpow : ((r : ℝ) + 1) ≤ ((r : ℝ) + 1) ^ (s + 2) :=
        le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by omega)
      calc ‖c r‖ * |tripleQH hl r j m| ≤ ‖c r‖ * (qHermiteConst lam * ((r : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ ≤ ‖c r‖ * (qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hBq.le) (norm_nonneg _)
        _ = qHermiteConst lam * (((r : ℝ) + 1) ^ (s + 2) * ‖c r‖) := by ring
    refine (norm_tsum_le_tsum_norm hs).trans_eq ?_
    refine tsum_congr fun r => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsum_term : ∀ (j m : Fin (h + 1)),
      Summable (fun r : ℕ => (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * (‖c r‖ * |tripleQH hl r j.val m.val|)) := fun j m => by
    have hs : Summable (fun r : ℕ => ‖c r‖ * |tripleQH hl r j.val m.val|) := by
      refine (hc_sum.mul_left (qHermiteConst lam)).of_nonneg_of_le (fun _ => by positivity) fun r => ?_
      have hpow : ((r : ℝ) + 1) ≤ ((r : ℝ) + 1) ^ (s + 2) :=
        le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by omega)
      calc ‖c r‖ * |tripleQH hl r j.val m.val| ≤ ‖c r‖ * (qHermiteConst lam * ((r : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (tripleQH_abs_le hl r j.val m.val) (norm_nonneg _)
        _ ≤ ‖c r‖ * (qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hBq.le) (norm_nonneg _)
        _ = qHermiteConst lam * (((r : ℝ) + 1) ^ (s + 2) * ‖c r‖) := by ring
    exact hs.mul_left _
  constructor
  · intro j
    calc ∑ m : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖
        ≤ ∑ m : Fin (h + 1), ∑' r : ℕ, (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) *
            (‖c r‖ * |tripleQH hl r j.val m.val|) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (hK_le j.val m.val) (by positivity)
      _ = ∑' r : ℕ, ‖c r‖ * ∑ m : Fin (h + 1),
            (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * |tripleQH hl r j.val m.val| := by
          rw [← Summable.tsum_finsetSum fun m _ => hsum_term j m]
          refine tsum_congr fun r => ?_; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ ∑' r : ℕ, ‖c r‖ * (2 * qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2)) := by
          refine Summable.tsum_le_tsum (fun r => mul_le_mul_of_nonneg_left (h1d_row r j) (norm_nonneg _)) ?_ ?_
          · exact (hc_sum.mul_left (2 * qHermiteConst lam)).of_nonneg_of_le
              (fun _ => mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity))
              (fun r => (mul_le_mul_of_nonneg_left (h1d_row r j) (norm_nonneg _)).trans_eq (by ring))
          · exact (hc_sum.mul_left (2 * qHermiteConst lam)).congr fun r => by ring
      _ = 2 * qHermiteConst lam * ∑' r : ℕ, ((r : ℝ) + 1) ^ (s + 2) * ‖c r‖ := by
          rw [← tsum_mul_left]; refine tsum_congr fun r => by ring
      _ ≤ 2 * qHermiteConst lam * M := mul_le_mul_of_nonneg_left hM (by positivity)
  · intro m
    calc ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * ‖K j.val m.val‖
        ≤ ∑ j : Fin (h + 1), ∑' r : ℕ, (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) *
            (‖c r‖ * |tripleQH hl r j.val m.val|) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (hK_le j.val m.val) (by positivity)
      _ = ∑' r : ℕ, ‖c r‖ * ∑ j : Fin (h + 1),
            (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * |tripleQH hl r j.val m.val| := by
          rw [← Summable.tsum_finsetSum fun j _ => hsum_term j m]
          refine tsum_congr fun r => ?_; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑' r : ℕ, ‖c r‖ * (2 * qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2)) := by
          refine Summable.tsum_le_tsum (fun r => mul_le_mul_of_nonneg_left (h1d_col r m) (norm_nonneg _)) ?_ ?_
          · exact (hc_sum.mul_left (2 * qHermiteConst lam)).of_nonneg_of_le
              (fun _ => mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity))
              (fun r => (mul_le_mul_of_nonneg_left (h1d_col r m) (norm_nonneg _)).trans_eq (by ring))
          · exact (hc_sum.mul_left (2 * qHermiteConst lam)).congr fun r => by ring
      _ = 2 * qHermiteConst lam * ∑' r : ℕ, ((r : ℝ) + 1) ^ (s + 2) * ‖c r‖ := by
          rw [← tsum_mul_left]; refine tsum_congr fun r => by ring
      _ ≤ 2 * qHermiteConst lam * M := mul_le_mul_of_nonneg_left hM (by positivity)

/-- Raw vector representation of any real-bilinear form `B : (HeadIdx4 h → ℂ) → (HeadIdx4 h → ℂ) → ℝ`
via `realInner4`: `(opOfBilinRaw B ξ) m = ⟨B (single m 1) ξ, B (single m I) ξ⟩`. -/
def opOfBilinRaw {h : ℕ} (B : (HeadIdx4 h → ℂ) → (HeadIdx4 h → ℂ) → ℝ)
    (ξ : HeadIdx4 h → ℂ) (m : HeadIdx4 h) : ℂ :=
  Complex.mk (B (Pi.single m (1 : ℂ)) ξ) (B (Pi.single m Complex.I) ξ)

theorem realInner4_opOfBilinRaw {h : ℕ}
    (B : (HeadIdx4 h → ℂ) → (HeadIdx4 h → ℂ) → ℝ)
    (hB_add : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v)
    (hB_smul : ∀ (r : ℝ) u v, B (r • u) v = r * B u v)
    (χ ξ : HeadIdx4 h → ℂ) :
    realInner4 χ (opOfBilinRaw B ξ) = B χ ξ := by
  have hB_sum : ∀ (s : Finset (HeadIdx4 h)) (f : HeadIdx4 h → (HeadIdx4 h → ℂ)),
      B (∑ m ∈ s, f m) ξ = ∑ m ∈ s, B (f m) ξ := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      have h0 : B 0 ξ = 0 := by have := hB_smul 0 0 ξ; simpa using this
      simpa using h0
    | @insert a s ha ih => rw [Finset.sum_insert ha, hB_add, ih, Finset.sum_insert ha]
  have hχ_eq : χ = ∑ m : HeadIdx4 h,
      (((χ m).re : ℝ) • (Pi.single m (1 : ℂ) : HeadIdx4 h → ℂ) +
        ((χ m).im : ℝ) • (Pi.single m Complex.I : HeadIdx4 h → ℂ)) := by
    ext k
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul, Pi.single_apply]
    rw [Finset.sum_eq_single k]
    · simp [Complex.re_add_im]
    · intro m _ hmk; simp [hmk.symm]
    · intro h0; exact (h0 (Finset.mem_univ k)).elim
  conv_rhs => rw [hχ_eq, hB_sum]
  unfold realInner4 opOfBilinRaw
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hB_add, hB_smul, hB_smul]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Hermitian-cyclic representing operator `HermCyclicHead h →ₗ[ℝ] HermCyclicHead h` of any
real-bilinear form `B`. -/
def opOfBilin {h : ℕ} (B : (HeadIdx4 h → ℂ) → (HeadIdx4 h → ℂ) → ℝ)
    (hB_addR : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂)
    (hB_smulR : ∀ (r : ℝ) u v, B u (r • v) = r * B u v) :
    HermCyclicHead h →ₗ[ℝ] HermCyclicHead h where
  toFun ξ := ⟨hermCyclicProj h (opOfBilinRaw B ξ.val), hermCyclicProj_mem h _⟩
  map_add' ξ₁ ξ₂ := by
    apply Subtype.ext
    change hermCyclicProj h (opOfBilinRaw B (ξ₁.val + ξ₂.val)) =
      hermCyclicProj h (opOfBilinRaw B ξ₁.val) + hermCyclicProj h (opOfBilinRaw B ξ₂.val)
    rw [← map_add]; congr 1; funext m
    apply Complex.ext <;> simp [opOfBilinRaw, hB_addR]
  map_smul' r ξ := by
    apply Subtype.ext
    change hermCyclicProj h (opOfBilinRaw B (r • ξ.val)) =
      r • hermCyclicProj h (opOfBilinRaw B ξ.val)
    rw [← map_smul]; congr 1; funext m
    apply Complex.ext <;> simp [opOfBilinRaw, hB_smulR, Complex.real_smul]

theorem realInner4_opOfBilin {h : ℕ}
    (B : (HeadIdx4 h → ℂ) → (HeadIdx4 h → ℂ) → ℝ)
    (hB_addL : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v)
    (hB_smulL : ∀ (r : ℝ) u v, B (r • u) v = r * B u v)
    (hB_addR : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂)
    (hB_smulR : ∀ (r : ℝ) u v, B u (r • v) = r * B u v)
    (χ ξ : HermCyclicHead h) :
    realInner4 χ.val (opOfBilin B hB_addR hB_smulR ξ).val = B χ.val ξ.val := by
  change realInner4 χ.val (hermCyclicProj h (opOfBilinRaw B ξ.val)) = B χ.val ξ.val
  rw [← hermCyclicProj_realInner_symm, hermCyclicProj_self_of_mem χ.property]
  exact realInner4_opOfBilinRaw B hB_addL hB_smulL χ.val ξ.val

/-- If a real-bilinear form has sesquilinear matrix form `B χ ξ = Re (∑ m n, star (χ m) * M m n * ξ n)`,
then `opOfBilinRaw B ξ m = ∑ n, M m n * ξ n` identically! -/
theorem opOfBilinRaw_eq_of_sesqui {h : ℕ}
    (B : (HeadIdx4 h → ℂ) → (HeadIdx4 h → ℂ) → ℝ)
    (M : HeadIdx4 h → HeadIdx4 h → ℂ)
    (hEq : ∀ χ ξ, B χ ξ = (∑ m : HeadIdx4 h, ∑ n : HeadIdx4 h, star (χ m) * M m n * ξ n).re)
    (ξ : HeadIdx4 h → ℂ) (m : HeadIdx4 h) :
    opOfBilinRaw B ξ m = ∑ n : HeadIdx4 h, M m n * ξ n := by
  have h1 : B (Pi.single m (1 : ℂ)) ξ = (∑ n : HeadIdx4 h, M m n * ξ n).re := by
    rw [hEq]
    congr 1
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; simp [Pi.single_eq_of_ne hkm]
    · intro h0; exact (h0 (Finset.mem_univ m)).elim
  have h2 : B (Pi.single m Complex.I) ξ = (∑ n : HeadIdx4 h, M m n * ξ n).im := by
    rw [hEq]
    have hs : (∑ k : HeadIdx4 h, ∑ n : HeadIdx4 h, star ((Pi.single m Complex.I : HeadIdx4 h → ℂ) k) * M k n * ξ n) =
        (-Complex.I) * ∑ n : HeadIdx4 h, M m n * ξ n := by
      rw [Finset.sum_eq_single m]
      · simp only [Pi.single_eq_same, Complex.star_def, Complex.conj_I, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      · intro k _ hkm; simp [Pi.single_eq_of_ne hkm]
      · intro h0; exact (h0 (Finset.mem_univ m)).elim
    rw [hs]
    simp [Complex.mul_re]
  apply Complex.ext <;> simp [opOfBilinRaw, h1, h2]

end TensorSchurAndHelpers

/-! ### Section 2: `k = 4` Mean-Map Model-to-Native Bridge (`modelFourCycleObs_sub_native_hs_le`) -/

section MeanMapBridge

/-- Native `θ`-smoothed 4-cycle target coordinates in the `orthoBasis4` basis:
the two constant pair contractions `∫∫∫ F(x₀,x₁,x₀,x₃)` and `∫∫∫ F(x₀,x₁,x₂,x₁)` plus the
connected 4-cumulant contraction `∫∫∫∫ F(x₀,x₁,x₂,x₃) K_{4,θ}(x₀,x₁,x₂,x₃)`. -/
def nativeFourCycleCoord {lam : ℝ} (hl : 0 < lam) (h : ℕ) (θ : ℝ) (m : HeadIdx4 h) : ℂ :=
  let μ : Measure ℝ := qLaw hl
  let F := fullDressedBasis4 lam m.val
  let p1 : ℝ := ∫ x₀, ∫ x₁, ∫ x₃, F x₀ x₁ x₀ x₃ ∂μ ∂μ ∂μ
  let p2 : ℝ := ∫ x₀, ∫ x₁, ∫ x₂, F x₀ x₁ x₂ x₁ ∂μ ∂μ ∂μ
  let c4 : ℝ := ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, F x₀ x₁ x₂ x₃ * nativeK4Theta hl θ ![x₀, x₁, x₂, x₃] ∂μ ∂μ ∂μ ∂μ
  ((p1 + p2 + c4 : ℝ) : ℂ)

/-- Hermitian-cyclic projected native `θ`-smoothed 4-cycle target in `HermCyclicHead h`. -/
def nativeFourCycleTarget {lam : ℝ} (hl : 0 < lam) (h : ℕ) (θ : ℝ) : HermCyclicHead h :=
  ⟨hermCyclicProj h (nativeFourCycleCoord hl h θ), hermCyclicProj_mem h _⟩

/-- Uniform `ChebRep` of `nativeK4Theta hl θ - nativeK4Theta hl 0` with norm `≤ C_k4 * θ`. -/
theorem nativeK4Theta_sub_zero_chebRep {lam : ℝ} (hl : 0 < lam) :
    let R₁ : ℝ := (1 + chebR lam) / 2
    ∃ C_k4 : ℝ, 0 < C_k4 ∧ ∀ {θ : ℝ}, 0 ≤ θ →
      ∃ cDiff : ChebRep lam 4 R₁ (fun xs => nativeK4Theta hl θ xs - nativeK4Theta hl 0 xs),
        cDiff.norm ≤ C_k4 * θ := by
  let R : ℝ := chebR lam
  have hR : 1 < R := chebR_gt_one hl
  let R₁ : ℝ := (1 + R) / 2
  have hR₁_gt1 : 1 < R₁ := by dsimp only [R₁]; linarith
  have hR₁_ltR : R₁ < R := by dsimp only [R₁]; linarith
  let c4 := nativeQCumulant_chebRep hl 4
  let C_k4 : ℝ := c4.norm * ((canonicalHeatPochhammer lam ^ 3)⁻¹) ^ 4 *
    (∑' ms : Fin 4 → ℕ, ((∑ i : Fin 4, ms i : ℕ) : ℝ) ^ 1 *
      ∏ i : Fin 4, ((ms i : ℝ) + 1) * (R₁ / R) ^ (ms i)) + 1
  have hCk4_pos : 0 < C_k4 := by
    have hBq := (canonical_heat_pochhammer_range lam hl).1
    have hc4 := c4.norm_nonneg (by linarith : (0 : ℝ) ≤ R)
    have hts : 0 ≤ ∑' ms : Fin 4 → ℕ, ((∑ i : Fin 4, ms i : ℕ) : ℝ) ^ 1 *
        ∏ i : Fin 4, ((ms i : ℝ) + 1) * (R₁ / R) ^ (ms i) :=
      tsum_nonneg fun _ => mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
    dsimp only [C_k4]; positivity
  refine ⟨C_k4, hCk4_pos, fun {θ} hθ => ?_⟩
  have hw : ∀ ms : Fin 4 → ℕ,
      |Real.exp (-((∑ i : Fin 4, ms i : ℕ) : ℝ) * θ) - 1| ≤
        θ * ((∑ i : Fin 4, ms i : ℕ) : ℝ) ^ 1 := fun ms => by
    have hx : 0 ≤ ((∑ i : Fin 4, ms i : ℕ) : ℝ) * θ := by positivity
    have h1 : Real.exp (-((∑ i : Fin 4, ms i : ℕ) : ℝ) * θ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 - ((∑ i : Fin 4, ms i : ℕ) : ℝ) * θ ≤ Real.exp (-((∑ i : Fin 4, ms i : ℕ) : ℝ) * θ) := by
      have := Real.add_one_le_exp (-((∑ i : Fin 4, ms i : ℕ) : ℝ) * θ)
      linarith
    rw [abs_of_nonpos (by linarith), pow_one]; linarith
  obtain ⟨c', hc'⟩ := spectralMult_chebRep hl hR₁_gt1.le hR₁_ltR c4
    (fun ms => Real.exp (-((∑ i : Fin 4, ms i : ℕ) : ℝ) * θ) - 1) θ hθ 1 hw
  have hsum_k4 : ∀ (θ' : ℝ) (hθ' : 0 ≤ θ') (xs : Fin 4 → ℝ),
      (∀ i, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
      Summable (fun ms : Fin 4 → ℕ =>
        Real.exp (-((∑ i : Fin 4, ms i : ℕ) : ℝ) * θ') *
          qHermiteCoeff hl (nativeQCumulantDensity hl (k := 4)) ms *
          ∏ i : Fin 4, orthoQHermite lam (ms i) (xs i)) := fun θ' hθ' xs hxs => by
    let M4 : ℝ := c4.norm * (qHermiteConst lam) ^ 4
    have hmaj : Summable (fun ms : Fin 4 → ℕ =>
        M4 * ∏ i : Fin 4, ((ms i : ℝ) + 1) * R⁻¹ ^ (ms i)) := by
      have h1 := (summable_prod_poly_geom (k := 4) 1 (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hR)).mul_left M4
      simpa only [pow_one] using h1
    refine hmaj.of_norm_bounded fun ms => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), Finset.abs_prod]
    have hexp : Real.exp (-((∑ i : Fin 4, ms i : ℕ) : ℝ) * θ') ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (∑ i : Fin 4, ms i)])
    have hcoeff := c4.orthoQHermite_inner_le hl hR.le ms
    have hprod : (∏ i : Fin 4, |orthoQHermite lam (ms i) (xs i)|) ≤
        (qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((ms i : ℝ) + 1) := by
      calc ∏ i : Fin 4, |orthoQHermite lam (ms i) (xs i)|
          ≤ ∏ i : Fin 4, (qHermiteConst lam * ((ms i : ℝ) + 1)) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => orthoQHermite_abs_le hl (ms i) (hxs i)
        _ = (qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((ms i : ℝ) + 1) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have hc4_nn : 0 ≤ c4.norm := c4.norm_nonneg (by linarith)
    calc Real.exp (-((∑ i : Fin 4, ms i : ℕ) : ℝ) * θ') * |qHermiteCoeff hl _ ms| *
            (∏ i : Fin 4, |orthoQHermite lam (ms i) (xs i)|)
        ≤ 1 * (c4.norm * R⁻¹ ^ (∑ i : Fin 4, ms i)) *
            ((qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((ms i : ℝ) + 1)) := by
          refine mul_le_mul (mul_le_mul hexp hcoeff (abs_nonneg _) zero_le_one) hprod
            (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = M4 * ∏ i : Fin 4, ((ms i : ℝ) + 1) * R⁻¹ ^ (ms i) := by
          dsimp only [M4]; rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
  refine ⟨c'.congr fun xs hxs => ?_, ?_⟩
  · unfold nativeK4Theta markovKernelPow
    rw [← (hsum_k4 θ hθ xs hxs).tsum_sub (hsum_k4 0 le_rfl xs hxs)]
    refine tsum_congr fun ms => by simp only [mul_zero, Real.exp_zero]; ring
  · exact hc'.trans (by dsimp only [C_k4]; nlinarith [hθ])

/-- **Uniform-in-`h` `O(θ)` Perturbation of `nativeFourCycleTarget` in `H^s`:**
the two constant pair strata cancel identically in the difference, leaving only `K_{4,θ} - K_{4,0}`
which decays exponentially in `q`-Hermite modes (ZERO `h` dependence!). -/
theorem nativeFourCycleTarget_sub_zero_hs_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_4 : ℝ, 0 < C_4 ∧ ∀ (h : ℕ) {θ : ℝ}, 0 ≤ θ →
      hsNorm s (nativeFourCycleTarget hl h θ - nativeFourCycleTarget hl h 0).val ≤ C_4 * θ := by
  let R : ℝ := chebR lam
  have hR : 1 < R := chebR_gt_one hl
  let R₁ : ℝ := (1 + R) / 2
  have hR₁_gt1 : 1 < R₁ := by dsimp only [R₁]; linarith
  have hR₁_ltR : R₁ < R := by dsimp only [R₁]; linarith
  have hR₁_pos : 0 < R₁ := lt_trans zero_lt_one hR₁_gt1
  obtain ⟨C_k4, hCk4_pos, hcheb_k4⟩ := nativeK4Theta_sub_zero_chebRep hl
  let cG4 := (nativeG4_chebRep hl).weakenRadius hR₁_pos.le hR₁_ltR.le
  have hsum_s : Summable (fun m : Fin 4 → ℕ =>
      (∏ i : Fin 4, ((m i : ℝ) + 1) ^ (2 * s)) * (R₁⁻¹ ^ (∑ i : Fin 4, m i)) ^ 2) := by
    have hrew : (fun m : Fin 4 → ℕ =>
        (∏ i : Fin 4, ((m i : ℝ) + 1) ^ (2 * s)) * (R₁⁻¹ ^ (∑ i : Fin 4, m i)) ^ 2) =
        fun m => ∏ i : Fin 4, ((m i : ℝ) + 1) ^ (2 * s) * (R₁⁻¹ ^ 2) ^ (m i) := by
      funext m; rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_right_comm]
    rw [hrew]
    exact summable_prod_poly_geom (2 * s) (sq_nonneg _) (by nlinarith [inv_lt_one_of_one_lt₀ hR₁_gt1, inv_nonneg.mpr hR₁_pos.le])
  let S_wt : ℝ := ∑' m : Fin 4 → ℕ,
      (∏ i : Fin 4, ((m i : ℝ) + 1) ^ (2 * s)) * (R₁⁻¹ ^ (∑ i : Fin 4, m i)) ^ 2
  let C_4 : ℝ := cG4.norm * C_k4 * Real.sqrt S_wt + 1
  refine ⟨C_4, by have := cG4.norm_nonneg hR₁_pos.le; positivity, fun h θ hθ => ?_⟩
  obtain ⟨cDiff, hcDiff_le⟩ := hcheb_k4 hθ
  obtain ⟨cKθ, _⟩ := markovKernelSubset_chebRep hl Finset.univ hR₁_gt1.le hR₁_ltR hθ (nativeQCumulant_chebRep hl 4)
  obtain ⟨cK0, _⟩ := markovKernelSubset_chebRep hl Finset.univ hR₁_gt1.le hR₁_ltR le_rfl (nativeQCumulant_chebRep hl 4)
  let cProd := cG4.mul hl hR₁_gt1.le cDiff
  have hcProd_norm : cProd.norm ≤ cG4.norm * (C_k4 * θ) :=
    (cG4.mul_norm_le hl hR₁_gt1.le cDiff).trans (mul_le_mul_of_nonneg_left hcDiff_le (cG4.norm_nonneg hR₁_pos.le))
  have hG4_cont : ContinuousOn (fun xs : Fin 4 → ℝ =>
      nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
        nativeGKernel lam (xs 2) (xs 3) * nativeGKernel lam (xs 3) (xs 0))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
    cG4.continuousOn_Icc hl hR₁_gt1
  have hKθ_cont : ContinuousOn (nativeK4Theta hl θ)
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
    cKθ.continuousOn_Icc hl hR₁_gt1
  have hK0_cont : ContinuousOn (nativeK4Theta hl 0)
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
    cK0.continuousOn_Icc hl hR₁_gt1
  have hcoord : ∀ m : HeadIdx4 h,
      ‖nativeFourCycleCoord hl h θ m - nativeFourCycleCoord hl h 0 m‖ ≤
        cProd.norm * R₁⁻¹ ^ (∑ i : Fin 4, m.val i) := fun m => by
    let μ : Measure ℝ := qLaw hl
    haveI : IsProbabilityMeasure μ := inferInstance
    let F := fullDressedBasis4 lam m.val
    have hE_cont : ContinuousOn (fun xs : Fin 4 → ℝ => ∏ i : Fin 4, orthoQHermite lam (m.val i) (xs i))
        (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
      (continuous_finset_prod Finset.univ fun i _ => (orthoQHermite_continuous lam (m.val i)).comp (continuous_apply i)).continuousOn
    have hgθ : ContinuousOn (fun xs : Fin 4 → ℝ => F (xs 0) (xs 1) (xs 2) (xs 3) * nativeK4Theta hl θ ![xs 0, xs 1, xs 2, xs 3])
        (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
      ((hG4_cont.mul hE_cont).mul hKθ_cont).congr fun xs _ => by
        unfold F fullDressedBasis4 orthoBasis4
        have hxs : ![xs 0, xs 1, xs 2, xs 3] = xs := by funext i; fin_cases i <;> rfl
        rw [hxs]; rfl
    have hg0 : ContinuousOn (fun xs : Fin 4 → ℝ => F (xs 0) (xs 1) (xs 2) (xs 3) * nativeK4Theta hl 0 ![xs 0, xs 1, xs 2, xs 3])
        (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
      ((hG4_cont.mul hE_cont).mul hK0_cont).congr fun xs _ => by
        unfold F fullDressedBasis4 orthoBasis4
        have hxs : ![xs 0, xs 1, xs 2, xs 3] = xs := by funext i; fin_cases i <;> rfl
        rw [hxs]; rfl
    have hpiθ := pi_integral_fin4_curried hl (f := fun x₀ x₁ x₂ x₃ => F x₀ x₁ x₂ x₃ * nativeK4Theta hl θ ![x₀, x₁, x₂, x₃]) hgθ
    have hpi0 := pi_integral_fin4_curried hl (f := fun x₀ x₁ x₂ x₃ => F x₀ x₁ x₂ x₃ * nativeK4Theta hl 0 ![x₀, x₁, x₂, x₃]) hg0
    have hdiff_eq : nativeFourCycleCoord hl h θ m - nativeFourCycleCoord hl h 0 m =
        (((∫ xs : Fin 4 → ℝ,
            ((nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
              nativeGKernel lam (xs 2) (xs 3) * nativeGKernel lam (xs 3) (xs 0)) *
            (nativeK4Theta hl θ xs - nativeK4Theta hl 0 xs)) *
            (∏ i : Fin 4, orthoQHermite lam (m.val i) (xs i)) ∂(Measure.pi fun _ : Fin 4 => μ)) : ℝ) : ℂ) := by
      unfold nativeFourCycleCoord
      rw [← Complex.ofReal_sub]; congr 1
      have hsub_int : (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, F x₀ x₁ x₂ x₃ * nativeK4Theta hl θ ![x₀, x₁, x₂, x₃] ∂μ ∂μ ∂μ ∂μ) -
            (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, F x₀ x₁ x₂ x₃ * nativeK4Theta hl 0 ![x₀, x₁, x₂, x₃] ∂μ ∂μ ∂μ ∂μ) =
          ∫ xs : Fin 4 → ℝ,
            ((nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
              nativeGKernel lam (xs 2) (xs 3) * nativeGKernel lam (xs 3) (xs 0)) *
            (nativeK4Theta hl θ xs - nativeK4Theta hl 0 xs)) *
            (∏ i : Fin 4, orthoQHermite lam (m.val i) (xs i)) ∂(Measure.pi fun _ : Fin 4 => μ) := by
        rw [← hpiθ, ← hpi0, ← integral_sub (qLaw_pi_integrable_of_continuousOn hl hgθ) (qLaw_pi_integrable_of_continuousOn hl hg0)]
        refine integral_congr_ae (Eventually.of_forall fun xs => ?_)
        have hxs : ![xs 0, xs 1, xs 2, xs 3] = xs := by funext i; fin_cases i <;> rfl
        dsimp only; unfold F fullDressedBasis4 orthoBasis4; rw [hxs]; ring
      linarith
    rw [hdiff_eq, Complex.norm_real, Real.norm_eq_abs]
    have hinner := cProd.orthoQHermite_pair_inner_le hl hR₁_gt1.le m.val (fun _ => 0)
    have hzero_rew : (fun xs : Fin 4 → ℝ =>
          ((nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
            nativeGKernel lam (xs 2) (xs 3) * nativeGKernel lam (xs 3) (xs 0)) *
          (nativeK4Theta hl θ xs - nativeK4Theta hl 0 xs)) *
          (∏ i : Fin 4, orthoQHermite lam (m.val i) (xs i) * orthoQHermite lam 0 (xs i))) =
        fun xs => ((nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
            nativeGKernel lam (xs 2) (xs 3) * nativeGKernel lam (xs 3) (xs 0)) *
          (nativeK4Theta hl θ xs - nativeK4Theta hl 0 xs)) *
          (∏ i : Fin 4, orthoQHermite lam (m.val i) (xs i)) := by
      funext xs; simp only [orthoQHermite_zero, mul_one]
    rw [hzero_rew] at hinner
    simpa only [Nat.cast_zero, sub_zero, Int.natAbs_natCast] using hinner
  -- Now bound `hsNorm s` using `hsNorm_hermCyclicProj_le`!
  have hproj_sub : (nativeFourCycleTarget hl h θ - nativeFourCycleTarget hl h 0).val =
      hermCyclicProj h (nativeFourCycleCoord hl h θ - nativeFourCycleCoord hl h 0) := by
    change hermCyclicProj h (nativeFourCycleCoord hl h θ) - hermCyclicProj h (nativeFourCycleCoord hl h 0) = _
    rw [map_sub]
  rw [hproj_sub]
  refine (hsNorm_hermCyclicProj_le s h _).trans ?_
  have hsq : hsNormSq s (nativeFourCycleCoord hl h θ - nativeFourCycleCoord hl h 0) ≤ cProd.norm ^ 2 * S_wt := by
    unfold hsNormSq
    calc ∑ m : HeadIdx4 h, stdWeight s m.val ^ 2 * ‖nativeFourCycleCoord hl h θ m - nativeFourCycleCoord hl h 0 m‖ ^ 2
        ≤ ∑ m : HeadIdx4 h, stdWeight s m.val ^ 2 * (cProd.norm * R₁⁻¹ ^ (∑ i : Fin 4, m.val i)) ^ 2 :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hcoord m) 2) (sq_nonneg _)
      _ = cProd.norm ^ 2 * ∑ m : HeadIdx4 h,
            (∏ i : Fin 4, ((m.val i : ℝ) + 1) ^ (2 * s)) * (R₁⁻¹ ^ (∑ i : Fin 4, m.val i)) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
          unfold stdWeight; rw [← Finset.prod_pow]; simp_rw [← pow_mul, mul_comm s 2]; ring
      _ ≤ cProd.norm ^ 2 * S_wt := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hImg : (∑ m : HeadIdx4 h, (∏ i : Fin 4, ((m.val i : ℝ) + 1) ^ (2 * s)) * (R₁⁻¹ ^ (∑ i : Fin 4, m.val i)) ^ 2) =
              ∑ m ∈ headIdx4Finset h, (∏ i : Fin 4, ((m i : ℝ) + 1) ^ (2 * s)) * (R₁⁻¹ ^ (∑ i : Fin 4, m i)) ^ 2 :=
            Finset.sum_coe_sort (headIdx4Finset h)
              (fun m : Fin 4 → ℕ => (∏ i : Fin 4, ((m i : ℝ) + 1) ^ (2 * s)) * (R₁⁻¹ ^ (∑ i : Fin 4, m i)) ^ 2)
          rw [hImg]
          exact hsum_s.sum_le_tsum (headIdx4Finset h) fun _ _ => by positivity
  calc hsNorm s (nativeFourCycleCoord hl h θ - nativeFourCycleCoord hl h 0)
      ≤ Real.sqrt (cProd.norm ^ 2 * S_wt) := Real.sqrt_le_sqrt hsq
    _ = cProd.norm * Real.sqrt S_wt := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (cProd.norm_nonneg hR₁_pos.le)]
    _ ≤ (cG4.norm * (C_k4 * θ)) * Real.sqrt S_wt := mul_le_mul_of_nonneg_right hcProd_norm (Real.sqrt_nonneg _)
    _ ≤ C_4 * θ := by dsimp only [C_4]; nlinarith [hθ, Real.sqrt_nonneg S_wt]

/-- Predicate: a `RootedCactus k` has no singleton blocks (every block has size `≥ 2`). -/
def cactusNoSingletons : {k : ℕ} → RootedCactus k → Bool
  | 0, .empty => true
  | _ + 1, .node V _ children =>
      decide (2 ≤ V.card) && (List.finRange V.card).all fun s => cactusNoSingletons (children s)

/-- If `normCumulantArray J₀ m 1 = 0` and `cactusNoSingletons T = false`, then `cumulantProd J₀ m T αs = 0`. -/
theorem cumulantProd_eq_zero_of_hasSingleton {J₀ : ℕ} {m : List (Fin J₀) → ℂ}
    (hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0) :
    ∀ {k : ℕ} (T : RootedCactus k) (αs : Fin k → Fin J₀),
      cactusNoSingletons T = false → cumulantProd J₀ m T αs = 0
  | 0, .empty, _, h => by simp [cactusNoSingletons] at h
  | k + 1, .node V h0 children, αs, h => by
      simp only [cactusNoSingletons, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at h
      simp only [cumulantProd]
      rcases h with hcard | hall
      · have hpos : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
        have h1 : V.card = 1 := by omega
        have hzero : normCumulantArray J₀ m V.card (outerBlockLabels V αs) = 0 := by
          have haux : ∀ (n : ℕ) (hn : n = 1) (f : Fin n → Fin J₀), normCumulantArray J₀ m n f = 0 := by
            intro n hn f; subst hn; exact hm1 f
          exact haux V.card h1 (outerBlockLabels V αs)
        rw [hzero, zero_mul]
      · have hex : ∃ s : Fin V.card, cactusNoSingletons (children s) = false := by
          by_contra hnone
          push_neg at hnone
          have htrue : ((List.finRange V.card).all fun s => cactusNoSingletons (children s)) = true :=
            List.all_eq_true.mpr fun s _ => Bool.eq_true_of_not_eq_false (hnone s)
          rw [htrue] at hall; simp at hall
        obtain ⟨s, hs⟩ := hex
        have hpos : 0 < gapLen V s := by
          by_contra h0g
          have hge : gapLen V s = 0 := by omega
          have htr : cactusNoSingletons (children s) = true := by
            have haux : ∀ (n : ℕ) (hn : n = 0) (c : RootedCactus n), cactusNoSingletons c = true := by
              intro n hn c; subst hn; cases c; rfl
            exact haux (gapLen V s) hge (children s)
          rw [htr] at hs; simp at hs
        have hzero : cumulantProd J₀ m (children s) (fun i => αs (gapEmbed V s i)) = 0 :=
          cumulantProd_eq_zero_of_hasSingleton hm1 (children s) _ hs
        have hprod0 : (∏ t : Fin V.card,
            if 0 < gapLen V t then cumulantProd J₀ m (children t) (fun i => αs (gapEmbed V t i)) else 1) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ s) (by rw [if_pos hpos, hzero])
        rw [hprod0, mul_zero]

/-- Exact `k = 1` and `k = 2` normalized cumulants of any `CoarseBlockCalibrated hJ₀D Q₀`. -/
theorem coarseBlockCalibrated_cumulant1_and_2 {D J₀ : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀)
    (hJ₀D : J₀ ∣ D) {Q₀ : CMatrix (Fin D) (Fin D)} (hcal : CoarseBlockCalibrated hJ₀D Q₀) :
    (∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ (coarseMoment hJ₀D Q₀) 1 α = 0) ∧
    (∀ α : Fin 2 → Fin J₀, normCumulantArray J₀ (coarseMoment hJ₀D Q₀) 2 α =
      1 - if α 0 = α 1 then ((((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ : ℂ) else 0) := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hJ₀ne : (J₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hJ₀.ne'
  have hDeq : D = J₀ * (D / J₀) := (Nat.mul_div_cancel' hJ₀D).symm
  have hn0_pos : 0 < D / J₀ := Nat.div_pos (Nat.le_of_dvd hD hJ₀D) hJ₀
  have hn0ne : ((D / J₀ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0_pos.ne'
  have hDcast : (D : ℂ) = (J₀ : ℂ) * ((D / J₀ : ℕ) : ℂ) := by exact_mod_cast hDeq
  have hm1 : ∀ α : Fin J₀, coarseMoment hJ₀D Q₀ [α] = 0 := fun α => by
    unfold coarseMoment
    simp only [List.map_singleton, listWordProd, Matrix.mul_one]
    have htr : (oldBlockProj hJ₀D α * Q₀).trace = (coarseBlock hJ₀D Q₀ α α).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, oldBlockProj, Matrix.diagonal_mul]
      rw [← (coarseEquiv hJ₀D).sum_comp, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single α]
      · refine Finset.sum_congr rfl fun r _ => ?_
        have hsym : (coarseEquiv hJ₀D).symm (coarseEquiv hJ₀D (α, r)) = (α, r) :=
          (coarseEquiv hJ₀D).symm_apply_apply (α, r)
        simp only [hsym, ↓reduceIte, one_mul, coarseBlock, Matrix.of_apply]
      · intro β _ hβα
        refine Finset.sum_eq_zero fun r _ => ?_
        have hsym : (coarseEquiv hJ₀D).symm (coarseEquiv hJ₀D (β, r)) = (β, r) :=
          (coarseEquiv hJ₀D).symm_apply_apply (β, r)
        simp only [hsym, if_neg hβα, zero_mul]
      · intro h0; exact (h0 (Finset.mem_univ α)).elim
    rw [htr, hcal.2.1 α, mul_zero]
  have hk1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ (coarseMoment hJ₀D Q₀) 1 α = 0 := fun α => by
    unfold normCumulantArray
    rw [coarseCumulant]
    have hsum0 : (∑ V ∈ ((Finset.univ : Finset (Finset (Fin 1))).filter
          fun V => (⟨0, Nat.succ_pos 0⟩ : Fin 1) ∈ V ∧ V ≠ Finset.univ).attach,
        coarseCumulant J₀ (coarseMoment hJ₀D Q₀) V.1.card (outerBlockLabels V.1 α) *
          ∏ s : Fin V.1.card, outerGapFactor J₀ (coarseMoment hJ₀D Q₀) (Nat.succ_pos 0) V.1 α s) = 0 := by
      refine Finset.sum_eq_zero fun V _ => ?_
      exfalso
      have h0 := (Finset.mem_filter.mp V.2).2.1
      have hne := (Finset.mem_filter.mp V.2).2.2
      apply hne; ext x; fin_cases x
      simpa using h0
    rw [hsum0, sub_zero]
    simp only [coarseCondMoment, List.ofFn_succ, List.ofFn_zero, hm1 (α 0), mul_zero]
  refine ⟨hk1, fun α => ?_⟩
  have h2 : coarseCumulant J₀ (coarseMoment hJ₀D Q₀) 2 α = coarseCondMoment J₀ (coarseMoment hJ₀D Q₀) [α 0, α 1] := by
    rw [coarseCumulant]
    have hsum0 : (∑ V ∈ ((Finset.univ : Finset (Finset (Fin 2))).filter
          fun V => (⟨0, Nat.succ_pos 1⟩ : Fin 2) ∈ V ∧ V ≠ Finset.univ).attach,
        coarseCumulant J₀ (coarseMoment hJ₀D Q₀) V.1.card (outerBlockLabels V.1 α) *
          ∏ s : Fin V.1.card, outerGapFactor J₀ (coarseMoment hJ₀D Q₀) (Nat.succ_pos 1) V.1 α s) = 0 := by
      refine Finset.sum_eq_zero fun V _ => ?_
      have hV0 := (Finset.mem_filter.mp V.2).2.1
      have hVne := (Finset.mem_filter.mp V.2).2.2
      have hcard1 : V.1.card = 1 := by
        have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hVne)
        have hpos : 0 < V.1.card := Finset.card_pos.mpr ⟨_, hV0⟩
        simp at hlt; omega
      have hc0 : coarseCumulant J₀ (coarseMoment hJ₀D Q₀) V.1.card (outerBlockLabels V.1 α) = 0 := by
        have haux : ∀ (n : ℕ) (hn : n = 1) (f : Fin n → Fin J₀),
            coarseCumulant J₀ (coarseMoment hJ₀D Q₀) n f = 0 := by
          intro n hn f; subst hn
          have := hk1 f; unfold normCumulantArray at this; simpa using this
        exact haux V.1.card hcard1 (outerBlockLabels V.1 α)
      rw [hc0, zero_mul]
    rw [hsum0, sub_zero]
    simp [List.ofFn_succ]
  unfold normCumulantArray
  rw [h2]
  simp only [Nat.reduceSub, pow_one, coarseCondMoment]
  have hm2 : coarseMoment hJ₀D Q₀ [α 0, α 1] =
      ((D : ℝ)⁻¹ : ℂ) * ((Joint.mass (coarseBlock hJ₀D Q₀ (α 0) (α 1)) : ℝ) : ℂ) := by
    unfold coarseMoment
    simp only [List.map_cons, List.map_nil, listWordProd, Matrix.mul_one]
    congr 1
    rw [← hsNorm_sq_eq_mass, hsNorm_sq_eq_sum]
    have hmul_diag : ∀ (β : Fin J₀) (i j : Fin D),
        (oldBlockProj hJ₀D β * Q₀) i j = (if ((coarseEquiv hJ₀D).symm i).1 = β then 1 else 0) * Q₀ i j :=
      fun β i j => by unfold oldBlockProj; rw [Matrix.diagonal_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hmul_diag]
    rw [← (coarseEquiv hJ₀D).sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (α 0)]
    · push_cast
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← (coarseEquiv hJ₀D).sum_comp, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (α 1)]
      · refine Finset.sum_congr rfl fun c _ => ?_
        have h1 : (coarseEquiv hJ₀D).symm (coarseEquiv hJ₀D (α 0, r)) = (α 0, r) :=
          (coarseEquiv hJ₀D).symm_apply_apply _
        have h2 : (coarseEquiv hJ₀D).symm (coarseEquiv hJ₀D (α 1, c)) = (α 1, c) :=
          (coarseEquiv hJ₀D).symm_apply_apply _
        rw [h1, h2]
        simp only [↓reduceIte, one_mul, coarseBlock, Matrix.of_apply]
        have hsym : Q₀ (coarseEquiv hJ₀D (α 1, c)) (coarseEquiv hJ₀D (α 0, r)) =
            star (Q₀ (coarseEquiv hJ₀D (α 0, r)) (coarseEquiv hJ₀D (α 1, c))) := by
          simpa [Matrix.conjTranspose_apply] using
            (congrFun (congrFun hcal.1.eq (coarseEquiv hJ₀D (α 1, c))) (coarseEquiv hJ₀D (α 0, r))).symm
        rw [hsym, Complex.star_def, Complex.mul_conj]
      · intro γ _ hγ
        refine Finset.sum_eq_zero fun c _ => ?_
        have h2 : (coarseEquiv hJ₀D).symm (coarseEquiv hJ₀D (γ, c)) = (γ, c) :=
          (coarseEquiv hJ₀D).symm_apply_apply _
        rw [h2, if_neg hγ, zero_mul, mul_zero]
      · intro h0; exact (h0 (Finset.mem_univ (α 1))).elim
    · intro β _ hβ
      refine Finset.sum_eq_zero fun r _ => ?_
      refine Finset.sum_eq_zero fun j _ => ?_
      have h1 : (coarseEquiv hJ₀D).symm (coarseEquiv hJ₀D (β, r)) = (β, r) :=
        (coarseEquiv hJ₀D).symm_apply_apply _
      rw [h1, if_neg hβ, zero_mul, zero_mul]
    · intro h0; exact (h0 (Finset.mem_univ (α 0))).elim
  rw [hm2, hcal.2.2 (α 0) (α 1)]
  by_cases heq : α 0 = α 1
  · rw [if_pos heq, if_pos heq]
    push_cast; rw [hDcast]; field_simp [hJ₀ne, hn0ne]
  · rw [if_neg heq, if_neg heq]
    push_cast; rw [hDcast]; field_simp [hJ₀ne, hn0ne]; ring

/-- Exact geodesic `k = 4` model coordinate on `(D, J₀, J, nCell, m)` (matching `cellFourCycleCoord`
with `wordTrace [.joint u₀, .joint u₃, .joint u₂, .joint u₁]` replaced by `geodesicWordMean`). -/
def modelFourCycleCoord {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) (h : ℕ) (idx : HeadIdx4 h) : ℂ :=
  ∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
    cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
      geodesicWordMean (D / J₀) nCell m [.joint u₀, .joint u₃, .joint u₂, .joint u₁]

/-- Hermitian-cyclic projected geodesic `k = 4` model observable in `HermCyclicHead h`. -/
def modelFourCycleObs {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) (h : ℕ) : HermCyclicHead h :=
  ⟨hermCyclicProj h (modelFourCycleCoord hl (D := D) hJ nCell m h), hermCyclicProj_mem h _⟩

/-! #### Section 2B: Chebyshev-to-`q`-Hermite Conversion, Quadrature, Reversal Symmetry, and Exact 3-Cactus Classification at `k = 4` -/

/-- Exact 1D projection coefficient `∫ T_n(x / a) * e_m(x) dμ(x)`. -/
def chebToQHCoeff {lam : ℝ} (hl : 0 < lam) (n m : ℕ) : ℝ :=
  ∫ y, (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (y / bohrRawRadius lam) * orthoQHermite lam m y
    ∂(qLaw hl : Measure ℝ)

theorem chebToQHCoeff_abs_le_one {lam : ℝ} (hl : 0 < lam) (n m : ℕ) :
    |chebToQHCoeff hl n m| ≤ 1 := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hcont_T : Continuous (fun y : ℝ => (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (y / bohrRawRadius lam)) :=
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).continuous.comp (continuous_id.div_const _)
  have hcont_e : Continuous (orthoQHermite lam m) := orthoQHermite_continuous lam m
  have hint : Integrable (fun y => (1 + (orthoQHermite lam m y) ^ 2) / 2) μ :=
    qLaw_integrable_of_continuousOn hl ((continuous_const.add (hcont_e.pow 2)).div_const 2).continuousOn
  have hmaj : (∫ y, (1 + (orthoQHermite lam m y) ^ 2) / 2 ∂μ) = 1 := by
    have h1 : (fun y => (1 + (orthoQHermite lam m y) ^ 2) / 2) =
        fun y => (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ * (orthoQHermite lam m y * orthoQHermite lam m y) := by
      funext y; ring
    have hi2 : Integrable (fun y => (2 : ℝ)⁻¹ * (orthoQHermite lam m y * orthoQHermite lam m y)) μ :=
      qLaw_integrable_of_continuousOn hl (continuous_const.mul (hcont_e.mul hcont_e)).continuousOn
    rw [h1, integral_add (integrable_const _) hi2, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, orthoQHermite_orthog hl m m, if_pos rfl]
    ring
  have hae : ∀ᵐ y ∂μ, ‖(Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (y / bohrRawRadius lam) * orthoQHermite lam m y‖ ≤
      (1 + (orthoQHermite lam m y) ^ 2) / 2 :=
    (qLaw_ae_mem_Icc hl).mono fun y hy => by
      rw [Real.norm_eq_abs, abs_mul]
      have hdiv : |y / bohrRawRadius lam| ≤ 1 := by
        rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hy
      have hT1 : |(Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (y / bohrRawRadius lam)| ≤ 1 :=
        abs_eval_T_real_le_one (n : ℤ) hdiv
      have he : |orthoQHermite lam m y| ≤ (1 + (orthoQHermite lam m y) ^ 2) / 2 := by
        nlinarith [sq_nonneg (|orthoQHermite lam m y| - 1), sq_abs (orthoQHermite lam m y)]
      calc _ ≤ 1 * |orthoQHermite lam m y| := mul_le_mul_of_nonneg_right hT1 (abs_nonneg _)
        _ = |orthoQHermite lam m y| := one_mul _
        _ ≤ _ := he
  unfold chebToQHCoeff
  simpa only [Real.norm_eq_abs, hmaj] using norm_integral_le_of_norm_le hint hae

theorem cellCheb_eq_sum_cellProbAvg {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (n : ℕ) (α : Fin J₀) :
    cellCheb hl hJ₀ n α =
      ∑ k ∈ Finset.range (n + 1), chebToQHCoeff hl n k * cellProbAvg hl hJ₀ α (orthoQHermite lam k) := by
  let μ : Measure ℝ := qLaw hl
  have hcast : (Polynomial.Chebyshev.T ℝ n) = Polynomial.Chebyshev.T ℝ (n : ℤ) := rfl
  unfold cellCheb cellProbAvg
  have hrew : ∀ᵐ x ∂μ, coarseCellInd hl hJ₀ α x * (Polynomial.Chebyshev.T ℝ n).eval (x / bohrRawRadius lam) =
      ∑ k ∈ Finset.range (n + 1), chebToQHCoeff hl n k * (coarseCellInd hl hJ₀ α x * orthoQHermite lam k x) :=
    (qLaw_ae_mem_Icc hl).mono fun x hx => by
      rw [hcast, chebT_eq_sum_orthoQHermite hl n hx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold chebToQHCoeff; ring
  rw [integral_congr_ae hrew, MeasureTheory.integral_finset_sum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]; ring
  · intro k _
    have hcont : Continuous (orthoQHermite lam k) := orthoQHermite_continuous lam k
    refine (integrable_const (|chebToQHCoeff hl n k| * (qHermiteConst lam * ((k : ℝ) + 1)))).mono'
      ((measurable_const.mul ((coarseCellInd_measurable hl hJ₀ α).mul hcont.measurable)).aestronglyMeasurable) ?_
    exact (qLaw_ae_mem_Icc hl).mono fun x hx => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := coarseCellInd_bounds hl hJ₀ α x
      have h2 := orthoQHermite_abs_le hl k hx
      rw [abs_of_nonneg h1.1]
      calc |chebToQHCoeff hl n k| * (coarseCellInd hl hJ₀ α x * |orthoQHermite lam k x|)
          ≤ |chebToQHCoeff hl n k| * (1 * (qHermiteConst lam * ((k : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1.2 h2 (abs_nonneg _) zero_le_one) (abs_nonneg _)
        _ = _ := by ring

theorem chebT_lipschitz {lam : ℝ} (hl : 0 < lam) (n : ℕ) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hx₂ : x₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    |(Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (x₁ / bohrRawRadius lam) -
      (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (x₂ / bohrRawRadius lam)| ≤
      ((n : ℝ) + 1) ^ 4 * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ * |x₁ - x₂| := by
  rw [chebT_eq_sum_orthoQHermite hl n hx₁, chebT_eq_sum_orthoQHermite hl n hx₂, ← Finset.sum_sub_distrib]
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  calc _ ≤ ∑ m ∈ Finset.range (n + 1),
            |chebToQHCoeff hl n m * orthoQHermite lam m x₁ - chebToQHCoeff hl n m * orthoQHermite lam m x₂| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range (n + 1),
          ((n : ℝ) + 1) ^ 3 * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ * |x₁ - x₂| := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [← mul_sub, abs_mul]
          have hmle : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hc1 : |chebToQHCoeff hl n m| ≤ 1 := chebToQHCoeff_abs_le_one hl n m
          have hlip := orthoQHermite_lipschitz hl m hx₁ hx₂
          have hpow : ((m : ℝ) + 1) ^ 3 ≤ ((n : ℝ) + 1) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
          calc |chebToQHCoeff hl n m| * |orthoQHermite lam m x₁ - orthoQHermite lam m x₂|
              ≤ 1 * (((m : ℝ) + 1) ^ 3 * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ * |x₁ - x₂|) :=
                mul_le_mul hc1 hlip (abs_nonneg _) zero_le_one
            _ ≤ ((n : ℝ) + 1) ^ 3 * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ * |x₁ - x₂| := by
                rw [one_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity)) (abs_nonneg _)
    _ = ((n : ℝ) + 1) ^ 4 * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ * |x₁ - x₂| := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

/-- General 1D fine-cell midpoint quadrature error bound on `qLaw hl`. -/
theorem fineCellAvg_sub_integral_le {lam : ℝ} (hl : 0 < lam) {J : ℕ} (hJ : 0 < J)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      ∀ y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam), |f x - f y| ≤ L * |x - y|) :
    |(J : ℝ)⁻¹ * (∑ a : Fin J, f (newCellRep hl hJ a)) - ∫ x, f x ∂(qLaw hl : Measure ℝ)| ≤
      L * coarseMeshDiam hl hJ := by
  let μ : Measure ℝ := qLaw hl
  haveI : NoAtoms μ := qLaw_noAtoms hl
  have hJr : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hce_le : ∀ {p q : ℕ} (hpq : p ≤ q) (hp : p ≤ J) (hq : q ≤ J),
      coarseEndpoint hl hJ p hp ≤ coarseEndpoint hl hJ q hq := fun hpq hp hq => by
    rcases lt_or_eq_of_le hpq with hlt | rfl
    · exact (coarseEndpoint_strictMono hl hJ hp hq hlt).le
    · exact le_rfl
  have hpart : (∑ a : Fin J, ∫ y in coarseCellSet hl hJ a, f y ∂μ) = ∫ y, f y ∂μ := by
    have hdisj : (↑(Finset.univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint (coarseCellSet hl hJ) := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]
      intro y hya hyb
      have hlt_or : a.val + 1 ≤ b.val ∨ b.val + 1 ≤ a.val := by
        have : a.val ≠ b.val := fun h => hab (Fin.ext h); omega
      rcases hlt_or with h | h
      · have hle := hce_le h a.isLt b.isLt.le; linarith [hya.2, hyb.1]
      · have hle := hce_le h b.isLt a.isLt.le; linarith [hyb.2, hya.1]
    have hbiU : (∫ y in ⋃ a ∈ (Finset.univ : Finset (Fin J)), coarseCellSet hl hJ a, f y ∂μ) =
        ∑ a : Fin J, ∫ y in coarseCellSet hl hJ a, f y ∂μ :=
      MeasureTheory.integral_biUnion_finset (μ := μ) Finset.univ
        (fun a _ => measurableSet_Ioc) hdisj
        (fun a _ => (hf.integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ a))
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
  have hcell_mass : ∀ a : Fin J, (∫ _y in coarseCellSet hl hJ a, (1 : ℝ) ∂μ) = (J : ℝ)⁻¹ := fun a => by
    have h1 : (∫ _y in coarseCellSet hl hJ a, (1 : ℝ) ∂μ) = ∫ y, coarseCellInd hl hJ a y ∂μ := by
      unfold coarseCellInd coarseCellSet
      exact (MeasureTheory.integral_indicator measurableSet_Ioc).symm
    rw [h1]; exact integral_coarseCellInd hl hJ a
  have hlhs_eq : (J : ℝ)⁻¹ * (∑ a : Fin J, f (newCellRep hl hJ a)) =
      ∑ a : Fin J, ∫ _y in coarseCellSet hl hJ a, f (newCellRep hl hJ a) ∂μ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : (∫ _y in coarseCellSet hl hJ a, f (newCellRep hl hJ a) ∂μ) =
        f (newCellRep hl hJ a) * ∫ _y in coarseCellSet hl hJ a, (1 : ℝ) ∂μ := by
      rw [← integral_const_mul]; simp only [mul_one]
    rw [h1, hcell_mass a, mul_comm]
  rw [hlhs_eq, ← hpart, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ a : Fin J, |(∫ _y in coarseCellSet hl hJ a, f (newCellRep hl hJ a) ∂μ) -
            (∫ y in coarseCellSet hl hJ a, f y ∂μ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin J, (L * coarseMeshDiam hl hJ) * (J : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hi1 : IntegrableOn (fun _ : ℝ => f (newCellRep hl hJ a)) (coarseCellSet hl hJ a) μ :=
            integrableOn_const (by simp)
          have hi2 : IntegrableOn f (coarseCellSet hl hJ a) μ :=
            (hf.integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ a)
          rw [← integral_sub hi1 hi2]
          refine abs_integral_le_integral_abs.trans ?_
          calc _ ≤ ∫ _y in coarseCellSet hl hJ a, (L * coarseMeshDiam hl hJ) ∂μ := by
                  refine setIntegral_mono_on (hi1.sub hi2).abs (integrableOn_const (by simp))
                    measurableSet_Ioc fun y hy => ?_
                  have hdist : |newCellRep hl hJ a - y| ≤ coarseMeshDiam hl hJ := by
                    have hrep : coarseEndpoint hl hJ a.val a.isLt.le ≤ newCellRep hl hJ a ∧
                        newCellRep hl hJ a ≤ coarseEndpoint hl hJ (a.val + 1) a.isLt := by
                      have hle := hce_le (Nat.le_succ a.val) a.isLt.le a.isLt
                      unfold newCellRep; constructor <;> linarith
                    have hw : coarseEndpoint hl hJ (a.val + 1) a.isLt - coarseEndpoint hl hJ a.val a.isLt.le ≤
                        coarseMeshDiam hl hJ := by
                      rw [← width_eq_coarseEndpoint_sub hl hJ a]; exact width_le_coarseMeshDiam hl hJ a
                    rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hrep.1, hrep.2, hw]
                  exact (hlip _ (newCellRep_mem hl hJ a) _ (coarseCellSet_subset_Icc hl hJ a hy)).trans
                    (mul_le_mul_of_nonneg_left hdist hL)
            _ = (L * coarseMeshDiam hl hJ) * (J : ℝ)⁻¹ := by
                  have h1 : (∫ _y in coarseCellSet hl hJ a, (L * coarseMeshDiam hl hJ) ∂μ) =
                      (L * coarseMeshDiam hl hJ) * ∫ _y in coarseCellSet hl hJ a, (1 : ℝ) ∂μ := by
                    rw [← integral_const_mul]; simp only [mul_one]
                  rw [h1, hcell_mass a]
    _ = L * coarseMeshDiam hl hJ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hJr.ne']

/-- Exact 1D `E_0` inner-product error for `orthoQHermite` modes (`O(d_0^2)` via `sum_cellProbAvg_cov_le`). -/
theorem cellProbAvg_inner_sub_delta_le {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (k q : ℕ) :
    |(J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
        cellProbAvg hl hJ₀ α (orthoQHermite lam q)) - (if k = q then 1 else 0)| ≤
      (1 / 2 : ℝ) * (((k : ℝ) + 1) ^ 3 * ((q : ℝ) + 1) ^ 3) *
        ((bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹) ^ 2 *
        (coarseMeshDiam hl hJ₀) ^ 2 := by
  let μ : Measure ℝ := qLaw hl
  haveI : NoAtoms μ := qLaw_noAtoms hl
  have hJ₀r : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hpart_fg : (J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α (fun x => orthoQHermite lam k x * orthoQHermite lam q x)) =
      if k = q then 1 else 0 := by
    rw [← orthoQHermite_orthog hl k q]
    have hsum : (J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α (fun x => orthoQHermite lam k x * orthoQHermite lam q x)) =
        ∑ α : Fin J₀, ∫ x, coarseCellInd hl hJ₀ α x * (orthoQHermite lam k x * orthoQHermite lam q x) ∂μ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
      unfold cellProbAvg; dsimp only [μ]; field_simp [hJ₀r.ne']
    rw [hsum, ← MeasureTheory.integral_finset_sum]
    · refine integral_congr_ae ((qLaw_ae_mem_Ioc hl).mono fun x hx => ?_)
      dsimp only; rw [← Finset.sum_mul]
      obtain ⟨α₀, hα₀⟩ := exists_mem_coarseCellSet_of_mem_Ioc hl hJ₀ hx
      rw [Finset.sum_eq_single α₀]
      · unfold coarseCellInd Set.indicator; simp [hα₀]
      · intro β _ hne
        have hnot : x ∉ coarseCellSet hl hJ₀ β := fun hβ =>
          Set.disjoint_left.mp (coarseCellSet_disjoint hl hJ₀ hne.symm) hα₀ hβ
        unfold coarseCellInd Set.indicator; simp [hnot]
      · intro h0; exact (h0 (Finset.mem_univ α₀)).elim
    · intro α _
      have hcont : Continuous (fun x => orthoQHermite lam k x * orthoQHermite lam q x) :=
        (orthoQHermite_continuous lam k).mul (orthoQHermite_continuous lam q)
      refine (integrable_const ((qHermiteConst lam * ((k : ℝ) + 1)) * (qHermiteConst lam * ((q : ℝ) + 1)))).mono'
        ((coarseCellInd_measurable hl hJ₀ α).mul hcont.measurable).aestronglyMeasurable ?_
      exact (qLaw_ae_mem_Icc hl).mono fun x hx => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 := coarseCellInd_bounds hl hJ₀ α x
        rw [abs_of_nonneg h1.1]
        exact (mul_le_of_le_one_left (by positivity) h1.2).trans
          (mul_le_mul (orthoQHermite_abs_le hl k hx) (orthoQHermite_abs_le hl q hx) (abs_nonneg _) (by positivity))
  rw [← hpart_fg, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hJ₀r)]
  have hcov : ∀ α : Fin J₀,
      |cellProbAvg hl hJ₀ α (orthoQHermite lam k) * cellProbAvg hl hJ₀ α (orthoQHermite lam q) -
        cellProbAvg hl hJ₀ α (fun x => orthoQHermite lam k x * orthoQHermite lam q x)| ≤
      (1 / 2 : ℝ) * (((k : ℝ) + 1) ^ 3 * ((q : ℝ) + 1) ^ 3) *
        ((bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹) ^ 2 * (coarseMeshDiam hl hJ₀) ^ 2 := fun α => by
    rw [abs_sub_comm]
    let Lk : ℝ := ((k : ℝ) + 1) ^ 3 * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹
    let Lq : ℝ := ((q : ℝ) + 1) ^ 3 * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹
    have h1 := sum_cellProbAvg_cov_le hl hJ₀ α ({()} : Finset Unit)
      (orthoQHermite lam k) (fun _ => orthoQHermite lam q)
      (Mf := qHermiteConst lam * ((k : ℝ) + 1)) (Mg := qHermiteConst lam * ((q : ℝ) + 1))
      (Lf := Lk) (Lsum := Lq) (by positivity) (by positivity) (by positivity) (by positivity)
      (orthoQHermite_continuous lam k).aestronglyMeasurable
      (fun _ _ => (orthoQHermite_continuous lam q).aestronglyMeasurable)
      (fun x hx => orthoQHermite_abs_le hl k (coarseCellSet_subset_Icc hl hJ₀ α hx))
      (fun _ _ x hx => orthoQHermite_abs_le hl q (coarseCellSet_subset_Icc hl hJ₀ α hx))
      (fun x hx y hy => orthoQHermite_lipschitz hl k (coarseCellSet_subset_Icc hl hJ₀ α hx) (coarseCellSet_subset_Icc hl hJ₀ α hy))
      (fun x hx y hy => by
        simp only [Finset.sum_singleton]
        exact orthoQHermite_lipschitz hl q (coarseCellSet_subset_Icc hl hJ₀ α hx) (coarseCellSet_subset_Icc hl hJ₀ α hy))
    simp only [Finset.sum_singleton] at h1
    refine h1.trans_eq ?_; dsimp only [Lk, Lq]; ring
  calc _ ≤ (J₀ : ℝ)⁻¹ * ∑ α : Fin J₀,
            |cellProbAvg hl hJ₀ α (orthoQHermite lam k) * cellProbAvg hl hJ₀ α (orthoQHermite lam q) -
              cellProbAvg hl hJ₀ α (fun x => orthoQHermite lam k x * orthoQHermite lam q x)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (J₀ : ℝ)⁻¹ * ∑ _α : Fin J₀,
          ((1 / 2 : ℝ) * (((k : ℝ) + 1) ^ 3 * ((q : ℝ) + 1) ^ 3) *
            ((bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹) ^ 2 * (coarseMeshDiam hl hJ₀) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => hcov α) (by positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hJ₀r.ne']

/-- Exact 1D `E_0` triple-product error for `orthoQHermite` modes (`O(d_0)`). -/
theorem cellProbAvg_triple_sub_tripleQH_le {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (k q₁ q₂ : ℕ) :
    |(J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
        cellProbAvg hl hJ₀ α (orthoQHermite lam q₁) * cellProbAvg hl hJ₀ α (orthoQHermite lam q₂)) -
      tripleQH hl k q₁ q₂| ≤
      3 * (qHermiteConst lam) ^ 2 * ((k : ℝ) + 1) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) *
        (((k : ℝ) + 1) ^ 3 + ((q₁ : ℝ) + 1) ^ 3 + ((q₂ : ℝ) + 1) ^ 3) *
        (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ * coarseMeshDiam hl hJ₀ := by
  let μ : Measure ℝ := qLaw hl
  haveI : NoAtoms μ := qLaw_noAtoms hl
  have hJ₀r : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hC : 0 < (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ := by positivity
  let C_lip := (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹
  let d₀ := coarseMeshDiam hl hJ₀
  have hd₀_nn : 0 ≤ d₀ := coarseMeshDiam_nonneg hl hJ₀
  have havg_bd : ∀ (n : ℕ) (α : Fin J₀), |cellProbAvg hl hJ₀ α (orthoQHermite lam n)| ≤ qHermiteConst lam * ((n : ℝ) + 1) :=
    fun n α => cellProbAvg_abs_le hl hJ₀ α (by positivity) (orthoQHermite_continuous lam n).aestronglyMeasurable
      fun x hx => orthoQHermite_abs_le hl n (coarseCellSet_subset_Icc hl hJ₀ α hx)
  let stepE (n : ℕ) (x : ℝ) : ℝ := ∑ α : Fin J₀, coarseCellInd hl hJ₀ α x * cellProbAvg hl hJ₀ α (orthoQHermite lam n)
  have hstep_meas : ∀ n : ℕ, Measurable (stepE n) := fun n =>
    Finset.measurable_sum Finset.univ fun α _ => (coarseCellInd_measurable hl hJ₀ α).mul measurable_const
  have hstep_eq : ∀ (n : ℕ) (α : Fin J₀) (x : ℝ), x ∈ coarseCellSet hl hJ₀ α →
      stepE n x = cellProbAvg hl hJ₀ α (orthoQHermite lam n) := fun n α x hx => by
    dsimp only [stepE]
    rw [Finset.sum_eq_single α]
    · unfold coarseCellInd Set.indicator; simp [hx]
    · intro β _ hne
      have hnot : x ∉ coarseCellSet hl hJ₀ β := fun hβ =>
        Set.disjoint_left.mp (coarseCellSet_disjoint hl hJ₀ hne.symm) hx hβ
      unfold coarseCellInd Set.indicator; simp [hnot]
    · intro h0; exact (h0 (Finset.mem_univ α)).elim
  have hcell_sub : ∀ (n : ℕ) (α : Fin J₀) (x : ℝ), x ∈ coarseCellSet hl hJ₀ α →
      |cellProbAvg hl hJ₀ α (orthoQHermite lam n) - orthoQHermite lam n x| ≤ ((n : ℝ) + 1) ^ 3 * C_lip * d₀ := by
    intro n α x hx
    have hsub : cellProbAvg hl hJ₀ α (orthoQHermite lam n) - orthoQHermite lam n x =
        cellProbAvg hl hJ₀ α (fun y => orthoQHermite lam n y - orthoQHermite lam n x) := by
      have hc := cellProbAvg_const hl hJ₀ α (orthoQHermite lam n x)
      conv_lhs => rw [← hc]
      unfold cellProbAvg; rw [← mul_sub]; congr 1
      have hi1 : Integrable (fun y => coarseCellInd hl hJ₀ α y * orthoQHermite lam n y) μ :=
        (integrable_const (qHermiteConst lam * ((n : ℝ) + 1))).mono'
          ((coarseCellInd_measurable hl hJ₀ α).mul (orthoQHermite_continuous lam n).measurable).aestronglyMeasurable
          ((qLaw_ae_mem_Icc hl).mono fun y hy => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coarseCellInd_bounds hl hJ₀ α y).1]
            exact (mul_le_of_le_one_left (abs_nonneg _) (coarseCellInd_bounds hl hJ₀ α y).2).trans
              (orthoQHermite_abs_le hl n hy))
      have hi2 : Integrable (fun y => coarseCellInd hl hJ₀ α y * orthoQHermite lam n x) μ :=
        (integrable_const |orthoQHermite lam n x|).mono'
          ((coarseCellInd_measurable hl hJ₀ α).mul measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coarseCellInd_bounds hl hJ₀ α y).1]
            exact mul_le_of_le_one_left (abs_nonneg _) (coarseCellInd_bounds hl hJ₀ α y).2)
      rw [← integral_sub hi1 hi2]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [hsub]
    refine cellProbAvg_abs_le hl hJ₀ α (by positivity)
      ((orthoQHermite_continuous lam n).sub continuous_const).aestronglyMeasurable fun y hy => ?_
    have hdist : |y - x| ≤ d₀ := by
      have hw : coarseEndpoint hl hJ₀ (α.val + 1) α.isLt - coarseEndpoint hl hJ₀ α.val α.isLt.le ≤ d₀ := by
        rw [← width_eq_coarseEndpoint_sub hl hJ₀ α]; exact width_le_coarseMeshDiam hl hJ₀ α
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hw]
    exact (orthoQHermite_lipschitz hl n (coarseCellSet_subset_Icc hl hJ₀ α hy) (coarseCellSet_subset_Icc hl hJ₀ α hx)).trans
      (mul_le_mul_of_nonneg_left hdist (by positivity))
  let ek := orthoQHermite lam k; let eq₁ := orthoQHermite lam q₁; let eq₂ := orthoQHermite lam q₂
  let sk := stepE k; let sq₁ := stepE q₁; let sq₂ := stepE q₂
  have hlhs_int : (J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α ek * cellProbAvg hl hJ₀ α eq₁ * cellProbAvg hl hJ₀ α eq₂) =
      ∫ x, sk x * sq₁ x * sq₂ x ∂μ := by
    have hsum : (J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α ek * cellProbAvg hl hJ₀ α eq₁ * cellProbAvg hl hJ₀ α eq₂) =
        ∑ α : Fin J₀, ∫ x, coarseCellInd hl hJ₀ α x * (sk x * sq₁ x * sq₂ x) ∂μ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
      have heq : ∀ x, coarseCellInd hl hJ₀ α x * (sk x * sq₁ x * sq₂ x) =
          (cellProbAvg hl hJ₀ α ek * cellProbAvg hl hJ₀ α eq₁ * cellProbAvg hl hJ₀ α eq₂) * coarseCellInd hl hJ₀ α x := fun x => by
        by_cases hx : x ∈ coarseCellSet hl hJ₀ α
        · dsimp only [sk, sq₁, sq₂]
          rw [hstep_eq k α x hx, hstep_eq q₁ α x hx, hstep_eq q₂ α x hx]; ring
        · unfold coarseCellInd Set.indicator; simp [hx]
      have hint_eq : (∫ x, coarseCellInd hl hJ₀ α x * (sk x * sq₁ x * sq₂ x) ∂μ) =
          (cellProbAvg hl hJ₀ α ek * cellProbAvg hl hJ₀ α eq₁ * cellProbAvg hl hJ₀ α eq₂) * (J₀ : ℝ)⁻¹ := by
        simp_rw [heq]; rw [integral_const_mul, integral_coarseCellInd hl hJ₀ α]
      rw [hint_eq]; ring
    rw [hsum, ← MeasureTheory.integral_finset_sum]
    · refine integral_congr_ae ((qLaw_ae_mem_Ioc hl).mono fun x hx => ?_)
      dsimp only; rw [← Finset.sum_mul]
      obtain ⟨α₀, hα₀⟩ := exists_mem_coarseCellSet_of_mem_Ioc hl hJ₀ hx
      rw [Finset.sum_eq_single α₀]
      · unfold coarseCellInd Set.indicator; simp [hα₀]
      · intro β _ hne
        have hnot : x ∉ coarseCellSet hl hJ₀ β := fun hβ =>
          Set.disjoint_left.mp (coarseCellSet_disjoint hl hJ₀ hne.symm) hα₀ hβ
        unfold coarseCellInd Set.indicator; simp [hnot]
      · intro h0; exact (h0 (Finset.mem_univ α₀)).elim
    · intro α _
      have hm : Measurable (fun x => coarseCellInd hl hJ₀ α x * (sk x * sq₁ x * sq₂ x)) :=
        (coarseCellInd_measurable hl hJ₀ α).mul
          (((hstep_meas k).mul (hstep_meas q₁)).mul (hstep_meas q₂))
      refine (integrable_const ((qHermiteConst lam * ((k : ℝ) + 1)) * (qHermiteConst lam * ((q₁ : ℝ) + 1)) *
        (qHermiteConst lam * ((q₂ : ℝ) + 1)))).mono' hm.aestronglyMeasurable ?_
      exact (qLaw_ae_mem_Ioc hl).mono fun x hx => by
        obtain ⟨β, hβ⟩ := exists_mem_coarseCellSet_of_mem_Ioc hl hJ₀ hx
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        have h1 := coarseCellInd_bounds hl hJ₀ α x
        rw [abs_of_nonneg h1.1]
        dsimp only [sk, sq₁, sq₂]
        rw [hstep_eq k β x hβ, hstep_eq q₁ β x hβ, hstep_eq q₂ β x hβ]
        exact (mul_le_of_le_one_left (by positivity) h1.2).trans
          (mul_le_mul (mul_le_mul (havg_bd k β) (havg_bd q₁ β) (abs_nonneg _) (by positivity))
            (havg_bd q₂ β) (abs_nonneg _) (by positivity))
  have hi_s : Integrable (fun x => sk x * sq₁ x * sq₂ x) μ := by
    have hm : Measurable (fun x => sk x * sq₁ x * sq₂ x) :=
      ((hstep_meas k).mul (hstep_meas q₁)).mul (hstep_meas q₂)
    refine (integrable_const ((qHermiteConst lam * ((k : ℝ) + 1)) * (qHermiteConst lam * ((q₁ : ℝ) + 1)) *
      (qHermiteConst lam * ((q₂ : ℝ) + 1)))).mono' hm.aestronglyMeasurable ?_
    exact (qLaw_ae_mem_Ioc hl).mono fun x hx => by
      obtain ⟨β, hβ⟩ := exists_mem_coarseCellSet_of_mem_Ioc hl hJ₀ hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      dsimp only [sk, sq₁, sq₂]
      rw [hstep_eq k β x hβ, hstep_eq q₁ β x hβ, hstep_eq q₂ β x hβ]
      exact mul_le_mul (mul_le_mul (havg_bd k β) (havg_bd q₁ β) (abs_nonneg _) (by positivity))
        (havg_bd q₂ β) (abs_nonneg _) (by positivity)
  have hi_e : Integrable (fun x => ek x * eq₁ x * eq₂ x) μ :=
    qLaw_integrable_of_continuousOn hl
      (((orthoQHermite_continuous lam k).mul (orthoQHermite_continuous lam q₁)).mul
        (orthoQHermite_continuous lam q₂)).continuousOn
  rw [hlhs_int]; unfold tripleQH; rw [← integral_sub hi_s hi_e]
  have hae : ∀ᵐ x ∂μ, ‖sk x * sq₁ x * sq₂ x - ek x * eq₁ x * eq₂ x‖ ≤
      3 * (qHermiteConst lam) ^ 2 * ((k : ℝ) + 1) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) *
        (((k : ℝ) + 1) ^ 3 + ((q₁ : ℝ) + 1) ^ 3 + ((q₂ : ℝ) + 1) ^ 3) * C_lip * d₀ :=
    (qLaw_ae_mem_Ioc hl).mono fun x hx => by
      have hxI : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := ⟨hx.1.le, hx.2⟩
      obtain ⟨β, hβ⟩ := exists_mem_coarseCellSet_of_mem_Ioc hl hJ₀ hx
      have hdk : |sk x - ek x| ≤ ((k : ℝ) + 1) ^ 3 * C_lip * d₀ := by
        dsimp only [sk, ek]; rw [hstep_eq k β x hβ]; exact hcell_sub k β x hβ
      have hd1 : |sq₁ x - eq₁ x| ≤ ((q₁ : ℝ) + 1) ^ 3 * C_lip * d₀ := by
        dsimp only [sq₁, eq₁]; rw [hstep_eq q₁ β x hβ]; exact hcell_sub q₁ β x hβ
      have hd2 : |sq₂ x - eq₂ x| ≤ ((q₂ : ℝ) + 1) ^ 3 * C_lip * d₀ := by
        dsimp only [sq₂, eq₂]; rw [hstep_eq q₂ β x hβ]; exact hcell_sub q₂ β x hβ
      have hsk : |sk x| ≤ qHermiteConst lam * ((k : ℝ) + 1) := by dsimp only [sk]; rw [hstep_eq k β x hβ]; exact havg_bd k β
      have hsq1 : |sq₁ x| ≤ qHermiteConst lam * ((q₁ : ℝ) + 1) := by dsimp only [sq₁]; rw [hstep_eq q₁ β x hβ]; exact havg_bd q₁ β
      have hsq2 : |sq₂ x| ≤ qHermiteConst lam * ((q₂ : ℝ) + 1) := by dsimp only [sq₂]; rw [hstep_eq q₂ β x hβ]; exact havg_bd q₂ β
      have hek : |ek x| ≤ qHermiteConst lam * ((k : ℝ) + 1) := orthoQHermite_abs_le hl k hxI
      have he1 : |eq₁ x| ≤ qHermiteConst lam * ((q₁ : ℝ) + 1) := orthoQHermite_abs_le hl q₁ hxI
      have he2 : |eq₂ x| ≤ qHermiteConst lam * ((q₂ : ℝ) + 1) := orthoQHermite_abs_le hl q₂ hxI
      have htele : sk x * sq₁ x * sq₂ x - ek x * eq₁ x * eq₂ x =
          (sk x - ek x) * sq₁ x * sq₂ x + ek x * (sq₁ x - eq₁ x) * sq₂ x + ek x * eq₁ x * (sq₂ x - eq₂ x) := by ring
      rw [Real.norm_eq_abs, htele]
      have ht1 : |(sk x - ek x) * sq₁ x * sq₂ x| ≤
          ((qHermiteConst lam) ^ 2 * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) * ((k : ℝ) + 1) ^ 3) * C_lip * d₀ := by
        rw [abs_mul, abs_mul]
        calc |sk x - ek x| * |sq₁ x| * |sq₂ x|
            ≤ (((k : ℝ) + 1) ^ 3 * C_lip * d₀) * (qHermiteConst lam * ((q₁ : ℝ) + 1)) * (qHermiteConst lam * ((q₂ : ℝ) + 1)) :=
              mul_le_mul (mul_le_mul hdk hsq1 (abs_nonneg _) (by positivity)) hsq2 (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have ht2 : |ek x * (sq₁ x - eq₁ x) * sq₂ x| ≤
          ((qHermiteConst lam) ^ 2 * ((k : ℝ) + 1) * ((q₂ : ℝ) + 1) * ((q₁ : ℝ) + 1) ^ 3) * C_lip * d₀ := by
        rw [abs_mul, abs_mul]
        calc |ek x| * |sq₁ x - eq₁ x| * |sq₂ x|
            ≤ (qHermiteConst lam * ((k : ℝ) + 1)) * (((q₁ : ℝ) + 1) ^ 3 * C_lip * d₀) * (qHermiteConst lam * ((q₂ : ℝ) + 1)) :=
              mul_le_mul (mul_le_mul hek hd1 (abs_nonneg _) (by positivity)) hsq2 (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have ht3 : |ek x * eq₁ x * (sq₂ x - eq₂ x)| ≤
          ((qHermiteConst lam) ^ 2 * ((k : ℝ) + 1) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) ^ 3) * C_lip * d₀ := by
        rw [abs_mul, abs_mul]
        calc |ek x| * |eq₁ x| * |sq₂ x - eq₂ x|
            ≤ (qHermiteConst lam * ((k : ℝ) + 1)) * (qHermiteConst lam * ((q₁ : ℝ) + 1)) * (((q₂ : ℝ) + 1) ^ 3 * C_lip * d₀) :=
              mul_le_mul (mul_le_mul hek he1 (abs_nonneg _) (by positivity)) hd2 (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have h1le : (1 : ℝ) ≤ (k : ℝ) + 1 ∧ (1 : ℝ) ≤ (q₁ : ℝ) + 1 ∧ (1 : ℝ) ≤ (q₂ : ℝ) + 1 := by
        refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by linarith [Nat.cast_nonneg (α := ℝ) q₁],
                by linarith [Nat.cast_nonneg (α := ℝ) q₂]⟩
      have htri : |(sk x - ek x) * sq₁ x * sq₂ x + ek x * (sq₁ x - eq₁ x) * sq₂ x + ek x * eq₁ x * (sq₂ x - eq₂ x)| ≤
          |(sk x - ek x) * sq₁ x * sq₂ x| + |ek x * (sq₁ x - eq₁ x) * sq₂ x| + |ek x * eq₁ x * (sq₂ x - eq₂ x)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hsum3 : |(sk x - ek x) * sq₁ x * sq₂ x| + |ek x * (sq₁ x - eq₁ x) * sq₂ x| + |ek x * eq₁ x * (sq₂ x - eq₂ x)| ≤
          (qHermiteConst lam) ^ 2 * ((k : ℝ) + 1) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) *
            (((k : ℝ) + 1) ^ 3 + ((q₁ : ℝ) + 1) ^ 3 + ((q₂ : ℝ) + 1) ^ 3) * C_lip * d₀ := by
        have hA : ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) * ((k : ℝ) + 1) ^ 3 ≤
            ((k : ℝ) + 1) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) * ((k : ℝ) + 1) ^ 3 := by
          nlinarith [h1le.1, mul_nonneg (show 0 ≤ ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) by positivity) (show 0 ≤ ((k : ℝ) + 1) ^ 3 by positivity)]
        have hB' : ((k : ℝ) + 1) * ((q₂ : ℝ) + 1) * ((q₁ : ℝ) + 1) ^ 3 ≤
            ((k : ℝ) + 1) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) * ((q₁ : ℝ) + 1) ^ 3 := by
          nlinarith [h1le.2.1, mul_nonneg (show 0 ≤ ((k : ℝ) + 1) * ((q₂ : ℝ) + 1) by positivity) (show 0 ≤ ((q₁ : ℝ) + 1) ^ 3 by positivity)]
        have hC' : ((k : ℝ) + 1) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) ^ 3 ≤
            ((k : ℝ) + 1) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) * ((q₂ : ℝ) + 1) ^ 3 := by
          nlinarith [h1le.2.2, mul_nonneg (show 0 ≤ ((k : ℝ) + 1) * ((q₁ : ℝ) + 1) by positivity) (show 0 ≤ ((q₂ : ℝ) + 1) ^ 3 by positivity)]
        have hc0 : 0 ≤ (qHermiteConst lam) ^ 2 * C_lip * d₀ := by positivity
        have htot := add_le_add (add_le_add hA hB') hC'
        have hmul := mul_le_mul_of_nonneg_left htot hc0
        have heq_r : (qHermiteConst lam) ^ 2 * C_lip * d₀ *
              (((k : ℝ) + 1) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) * ((k : ℝ) + 1) ^ 3 +
               ((k : ℝ) + 1) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) * ((q₁ : ℝ) + 1) ^ 3 +
               ((k : ℝ) + 1) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) * ((q₂ : ℝ) + 1) ^ 3) =
            (qHermiteConst lam) ^ 2 * ((k : ℝ) + 1) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) *
              (((k : ℝ) + 1) ^ 3 + ((q₁ : ℝ) + 1) ^ 3 + ((q₂ : ℝ) + 1) ^ 3) * C_lip * d₀ := by ring
        have heq_l : (qHermiteConst lam) ^ 2 * C_lip * d₀ *
              (((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) * ((k : ℝ) + 1) ^ 3 +
               ((k : ℝ) + 1) * ((q₂ : ℝ) + 1) * ((q₁ : ℝ) + 1) ^ 3 +
               ((k : ℝ) + 1) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) ^ 3) =
            (qHermiteConst lam) ^ 2 * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) * ((k : ℝ) + 1) ^ 3 * C_lip * d₀ +
            (qHermiteConst lam) ^ 2 * ((k : ℝ) + 1) * ((q₂ : ℝ) + 1) * ((q₁ : ℝ) + 1) ^ 3 * C_lip * d₀ +
            (qHermiteConst lam) ^ 2 * ((k : ℝ) + 1) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) ^ 3 * C_lip * d₀ := by ring
        linarith [ht1, ht2, ht3, hmul, heq_r, heq_l]
      have hnn : 0 ≤ (qHermiteConst lam) ^ 2 * ((k : ℝ) + 1) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) *
          (((k : ℝ) + 1) ^ 3 + ((q₁ : ℝ) + 1) ^ 3 + ((q₂ : ℝ) + 1) ^ 3) * C_lip * d₀ := by positivity
      have h3eq : 3 * (qHermiteConst lam) ^ 2 * ((k : ℝ) + 1) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) *
            (((k : ℝ) + 1) ^ 3 + ((q₁ : ℝ) + 1) ^ 3 + ((q₂ : ℝ) + 1) ^ 3) * C_lip * d₀ =
          3 * ((qHermiteConst lam) ^ 2 * ((k : ℝ) + 1) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) *
            (((k : ℝ) + 1) ^ 3 + ((q₁ : ℝ) + 1) ^ 3 + ((q₂ : ℝ) + 1) ^ 3) * C_lip * d₀) := by ring
      calc |(sk x - ek x) * sq₁ x * sq₂ x + ek x * (sq₁ x - eq₁ x) * sq₂ x + ek x * eq₁ x * (sq₂ x - eq₂ x)|
          ≤ |(sk x - ek x) * sq₁ x * sq₂ x| + |ek x * (sq₁ x - eq₁ x) * sq₂ x| + |ek x * eq₁ x * (sq₂ x - eq₂ x)| := htri
        _ ≤ (qHermiteConst lam) ^ 2 * ((k : ℝ) + 1) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) *
              (((k : ℝ) + 1) ^ 3 + ((q₁ : ℝ) + 1) ^ 3 + ((q₂ : ℝ) + 1) ^ 3) * C_lip * d₀ := hsum3
        _ ≤ 3 * (qHermiteConst lam) ^ 2 * ((k : ℝ) + 1) * ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1) *
              (((k : ℝ) + 1) ^ 3 + ((q₁ : ℝ) + 1) ^ 3 + ((q₂ : ℝ) + 1) ^ 3) * C_lip * d₀ := by
            rw [h3eq]; linarith
  have hbd := norm_integral_le_of_norm_le (integrable_const _) hae
  simpa only [Real.norm_eq_abs, integral_const, probReal_univ, smul_eq_mul, one_mul] using hbd

/-- Universal helper: compute `outerSorted V`, `outerIdx V`, and `gapLen V` from any explicit strictly increasing list `L`. -/
theorem outerSorted_eq_of_sorted {k : ℕ} (V : Finset (Fin k)) (L : List (Fin k))
    (hsort : L.Pairwise (· < ·)) (hmem : ∀ x : Fin k, x ∈ V ↔ x ∈ L) :
    outerSorted V = L := by
  unfold outerSorted
  have hnodup : L.Nodup := hsort.imp (fun {a b} h => ne_of_lt h)
  have hle : L.Pairwise (· ≤ ·) := hsort.imp (fun {a b} h => le_of_lt h)
  have hperm : (V.sort (· ≤ ·)).Perm L := by
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnodup).mpr fun x => ?_
    rw [Finset.mem_sort]; exact hmem x
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) (Finset.pairwise_sort V (· ≤ ·)) hle

theorem outerIdx_eq_of_sorted {k : ℕ} {V : Finset (Fin k)} {L : List (Fin k)}
    (hL : outerSorted V = L) (s : Fin V.card) (hs : s.val < L.length) :
    outerIdx V s = L[s.val] := by
  unfold outerIdx; simp only [List.get_eq_getElem, hL, Fin.val_cast]

theorem gapStart_eq_of_sorted {k : ℕ} {V : Finset (Fin k)} {L : List (Fin k)}
    (hL : outerSorted V = L) (s : Fin V.card) (hs : s.val < L.length) :
    gapStart V s = L[s.val].val := by
  unfold gapStart; rw [outerIdx_eq_of_sorted hL s hs]

theorem gapLen_eq_of_sorted {k : ℕ} {V : Finset (Fin k)} {L : List (Fin k)}
    (hL : outerSorted V = L) (s : Fin V.card) (hs : s.val < L.length) :
    gapLen V s =
      (if hnext : s.val + 1 < L.length then L[s.val + 1].val else k) - L[s.val].val - 1 := by
  have hcard : V.card = L.length := by rw [← outerSorted_length V, hL]
  unfold gapLen gapEnd gapStart
  rw [outerIdx_eq_of_sorted hL s hs]
  by_cases h1 : s.val + 1 < V.card
  · have h2 : s.val + 1 < L.length := by omega
    rw [dif_pos h1, dif_pos h2, outerIdx_eq_of_sorted hL ⟨s.val + 1, h1⟩ h2]
  · have h2 : ¬ s.val + 1 < L.length := by omega
    rw [dif_neg h1, dif_neg h2]

theorem outerSorted_univ_fin2 : outerSorted (Finset.univ : Finset (Fin 2)) = [0, 1] :=
  outerSorted_eq_of_sorted _ _ (by decide) (by intro x; fin_cases x <;> decide)

theorem gapLen_univ_fin2 (s : Fin (Finset.univ : Finset (Fin 2)).card) :
    gapLen (Finset.univ : Finset (Fin 2)) s = 0 := by
  have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
  have hs : s.val < 2 := by have := s.isLt; omega
  rw [gapLen_eq_of_sorted outerSorted_univ_fin2 s hs]
  have : s.val = 0 ∨ s.val = 1 := by omega
  rcases this with h | h <;> simp [h]

def cactus2_full : RootedCactus 2 :=
  RootedCactus.node Finset.univ (Finset.mem_univ _) fun s =>
    RootedCactus.empty.cast (gapLen_univ_fin2 s).symm

/-- Helper: exact evaluation of `condNCCactusVal` on `cactus2_full` with arbitrary accumulator `acc`. -/
theorem condNCCactusValAux_cactus2_full {J₀ J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (m : List (Fin J₀) → ℂ) (w : Fin 2 → WordFactor J₀ J) (acc : FactorProd J₀ J) :
    condNCCactusValAux J₀ n₀ nCell m cactus2_full w acc =
      coarseCumulant J₀ m 2 (fun i => (w i).oldLabel) *
        FactorProd.weight n₀ nCell (.elem (w 1)) *
        FactorProd.weight n₀ nCell (FactorProd.mul acc (.elem (w 0))) := by
  have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
  have h0 : outerIdx (Finset.univ : Finset (Fin 2)) ⟨0, by rw [hcard]; omega⟩ = 0 :=
    outerIdx_eq_of_sorted outerSorted_univ_fin2 _ (by simp)
  have h1 : outerIdx (Finset.univ : Finset (Fin 2)) ⟨1, by rw [hcard]; omega⟩ = 1 :=
    outerIdx_eq_of_sorted outerSorted_univ_fin2 _ (by simp)
  simp only [cactus2_full, condNCCactusValAux]
  have hprod : (∏ s : Fin (Finset.univ : Finset (Fin 2)).card,
      let fR : FactorProd J₀ J :=
        if hs : s.val + 1 < (Finset.univ : Finset (Fin 2)).card then .elem (w (outerIdx Finset.univ ⟨s.val + 1, hs⟩))
        else FactorProd.mul acc (.elem (w ⟨0, Nat.succ_pos 1⟩))
      if _hpos : 0 < gapLen (Finset.univ : Finset (Fin 2)) s then
        condNCCactusValAux J₀ n₀ nCell m (RootedCactus.empty.cast (gapLen_univ_fin2 s).symm) (gapWord Finset.univ w s) fR
      else FactorProd.weight n₀ nCell fR) =
      FactorProd.weight n₀ nCell (.elem (w 1)) * FactorProd.weight n₀ nCell (FactorProd.mul acc (.elem (w 0))) := by
    rw [← Equiv.prod_comp (finCongr hcard).symm, Fin.prod_univ_two]
    dsimp only [finCongr, Equiv.coe_fn_symm_mk, Fin.val_cast]
    simp only [gapLen_univ_fin2, lt_self_iff_false, ↓reduceDIte]
    rw [dif_pos (by simp [hcard]), dif_neg (by simp [hcard])]
    simp only [Fin.val_zero, Nat.zero_add, h1]; rfl
  rw [hprod]
  have hcum : coarseCumulant J₀ m (Finset.univ : Finset (Fin 2)).card (outerBlockLabels Finset.univ (fun i => (w i).oldLabel)) =
      coarseCumulant J₀ m 2 (fun i => (w i).oldLabel) := by
    have haux : ∀ (r : ℕ) (hr : r = 2) (f : Fin r → Fin J₀) (g : Fin 2 → Fin J₀),
        (∀ i : Fin 2, f (i.cast hr.symm) = g i) → coarseCumulant J₀ m r f = coarseCumulant J₀ m 2 g := by
      intro r hr f g hfg; subst hr; congr 1; funext i; exact hfg i
    refine haux _ hcard _ _ fun i => ?_
    fin_cases i
    · unfold outerBlockLabels; simp only [Fin.cast_mk, h0]; rfl
    · unfold outerBlockLabels; simp only [Fin.cast_mk, h1]; rfl
  rw [hcum]; ring

/-- Exact `k = 4` conditional NC moment decomposition when `normCumulantArray J₀ m 1 = 0`:
ONLY the 3 singleton-free cacti (`P1`, `P2`, `C4`) survive! -/
theorem condNCMoment_four_of_cumulant1_zero {J₀ J : ℕ} (hJ₀ : 0 < J₀) (n₀ : ℕ)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
    (u₀ u₁ u₂ u₃ : Fin J₀ × Fin J) :
    condNCMoment J₀ n₀ nCell m [.joint u₀, .joint u₃, .joint u₂, .joint u₁] =
      coarseCumulant J₀ m 2 ![u₀.1, u₃.1] * coarseCumulant J₀ m 2 ![u₂.1, u₁.1] *
        (if u₀ = u₂ then ((nCell u₀ / (n₀ : ℝ) : ℝ) : ℂ) else 0) *
        ((nCell u₁ / (n₀ : ℝ) : ℝ) : ℂ) * ((nCell u₃ / (n₀ : ℝ) : ℝ) : ℂ) +
      coarseCumulant J₀ m 2 ![u₀.1, u₁.1] * coarseCumulant J₀ m 2 ![u₃.1, u₂.1] *
        ((nCell u₀ / (n₀ : ℝ) : ℝ) : ℂ) *
        (if u₁ = u₃ then ((nCell u₁ / (n₀ : ℝ) : ℝ) : ℂ) else 0) *
        ((nCell u₂ / (n₀ : ℝ) : ℝ) : ℂ) +
      coarseCumulant J₀ m 4 ![u₀.1, u₃.1, u₂.1, u₁.1] *
        ((nCell u₀ / (n₀ : ℝ) : ℝ) : ℂ) * ((nCell u₁ / (n₀ : ℝ) : ℝ) : ℂ) *
        ((nCell u₂ / (n₀ : ℝ) : ℝ) : ℂ) * ((nCell u₃ / (n₀ : ℝ) : ℝ) : ℂ) := by
  have hc1_zero : ∀ α : Fin 1 → Fin J₀, coarseCumulant J₀ m 1 α = 0 := fun α => by
    have := hm1 α; unfold normCumulantArray at this; simpa using this
  -- Every cactus `T` with `cactusNoSingletons T = false` has `condNCCactusValAux T w acc = 0`!
  have hval_zero : ∀ {k : ℕ} (T : RootedCactus k) (w : Fin k → WordFactor J₀ J) (acc : FactorProd J₀ J),
      cactusNoSingletons T = false → condNCCactusValAux J₀ n₀ nCell m T w acc = 0 := by
    intro k T
    induction T with
    | empty => intro _ _ h; simp [cactusNoSingletons] at h
    | node V h0 children ih =>
      intro w acc h
      simp only [cactusNoSingletons, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at h
      simp only [condNCCactusValAux]
      rcases h with hcard | hall
      · have hpos : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
        have h1 : V.card = 1 := by omega
        have hzero : coarseCumulant J₀ m V.card (outerBlockLabels V (fun i => (w i).oldLabel)) = 0 := by
          have haux : ∀ (r : ℕ) (hr : r = 1) (f : Fin r → Fin J₀), coarseCumulant J₀ m r f = 0 := by
            intro r hr f; subst hr; exact hc1_zero f
          exact haux V.card h1 _
        rw [hzero, zero_mul]
      · have hex : ∃ s : Fin V.card, cactusNoSingletons (children s) = false := by
          by_contra hnone; push_neg at hnone
          have htr : ((List.finRange V.card).all fun s => cactusNoSingletons (children s)) = true :=
            List.all_eq_true.mpr fun s _ => Bool.eq_true_of_not_eq_false (hnone s)
          rw [htr] at hall; simp at hall
        obtain ⟨s, hs⟩ := hex
        have hpos : 0 < gapLen V s := by
          by_contra h0g
          have hge : gapLen V s = 0 := by omega
          have htr : cactusNoSingletons (children s) = true := by
            have haux : ∀ (r : ℕ) (hr : r = 0) (c : RootedCactus r), cactusNoSingletons c = true := by
              intro r hr c; subst hr; cases c; rfl
            exact haux (gapLen V s) hge (children s)
          rw [htr] at hs; simp at hs
        have hprod0 : (∏ t : Fin V.card,
            let fR : FactorProd J₀ J :=
              if ht : t.val + 1 < V.card then .elem (w (outerIdx V ⟨t.val + 1, ht⟩))
              else FactorProd.mul acc (.elem (w ⟨0, Nat.succ_pos _⟩))
            if _hpos : 0 < gapLen V t then condNCCactusValAux J₀ n₀ nCell m (children t) (gapWord V w t) fR
            else FactorProd.weight n₀ nCell fR) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ s) (by rw [dif_pos hpos]; exact ih s _ _ hs)
        rw [hprod0, mul_zero]
  -- Explicitly classify all `T : RootedCactus 4` by their root block `V`!
  let w : Fin 4 → WordFactor J₀ J := ![.joint u₀, .joint u₃, .joint u₂, .joint u₁]
  have hw_eq : (fun i : Fin ([WordFactor.joint u₀, .joint u₃, .joint u₂, .joint u₁]).length =>
      ([WordFactor.joint u₀, .joint u₃, .joint u₂, .joint u₁]).get i) = w := by
    funext i; fin_cases i <;> rfl
  unfold condNCMoment condNCCactusVal
  have hw_fun : (fun i : Fin 4 => ([WordFactor.joint u₀, .joint u₃, .joint u₂, .joint u₁]).get i) = w := by
    funext i; fin_cases i <;> rfl
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, hw_fun]
  -- Partition `RootedCactus 4` by its root block `V ∈ {V : Finset (Fin 4) | 0 ∈ V}`!
  let rootOf : RootedCactus 4 → Finset (Fin 4) := fun T => match T with | .node V _ _ => V
  let V_P1 : Finset (Fin 4) := {0, 1}
  let V_P2 : Finset (Fin 4) := {0, 3}
  let V_C4 : Finset (Fin 4) := Finset.univ
  have hS_sub : ∀ T : RootedCactus 4, cactusNoSingletons T = true →
      rootOf T = V_P1 ∨ rootOf T = V_P2 ∨ rootOf T = V_C4 := by
    intro T hT
    cases T with | node V h0 children =>
    simp only [cactusNoSingletons, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
      forall_true_left] at hT
    have hnogap1 : ∀ s : Fin V.card, gapLen V s ≠ 1 := fun s h1 => by
      have hs := hT.2 s
      have hbad : ∀ (r : ℕ) (hr : r = 1) (c : RootedCactus r), cactusNoSingletons c = false := by
        intro r hr c; subst hr
        cases c with | node W h0W _ =>
          have hW : W.card = 1 := by
            have hle := Finset.card_le_univ W; have hpos := Finset.card_pos.mpr ⟨_, h0W⟩
            simp at hle; omega
          simp [cactusNoSingletons, hW]
      rw [hbad (gapLen V s) h1 (children s)] at hs; simp at hs
    -- Exhaust the 8 subsets of `Fin 4` containing `0`!
    by_cases h1 : (1 : Fin 4) ∈ V <;> by_cases h2 : (2 : Fin 4) ∈ V <;> by_cases h3 : (3 : Fin 4) ∈ V
    · right; right; change V = V_C4; ext x; fin_cases x <;> simp_all [V_C4]
    · -- `V = {0, 1, 2}` → gap 2 has length 1!
      have hVeq : V = {0, 1, 2} := by ext x; fin_cases x <;> simp_all
      subst hVeq; exfalso
      have hs := outerSorted_eq_of_sorted ({0, 1, 2} : Finset (Fin 4)) [0, 1, 2] (by decide) (by intro x; fin_cases x <;> decide)
      exact hnogap1 ⟨2, by decide⟩ (by rw [gapLen_eq_of_sorted hs _ (by decide)]; decide)
    · -- `V = {0, 1, 3}` → gap 1 has length 1!
      have hVeq : V = {0, 1, 3} := by ext x; fin_cases x <;> simp_all
      subst hVeq; exfalso
      have hs := outerSorted_eq_of_sorted ({0, 1, 3} : Finset (Fin 4)) [0, 1, 3] (by decide) (by intro x; fin_cases x <;> decide)
      exact hnogap1 ⟨1, by decide⟩ (by rw [gapLen_eq_of_sorted hs _ (by decide)]; decide)
    · left; change V = V_P1; ext x; fin_cases x <;> simp_all [V_P1]
    · -- `V = {0, 2, 3}` → gap 0 has length 1!
      have hVeq : V = {0, 2, 3} := by ext x; fin_cases x <;> simp_all
      subst hVeq; exfalso
      have hs := outerSorted_eq_of_sorted ({0, 2, 3} : Finset (Fin 4)) [0, 2, 3] (by decide) (by intro x; fin_cases x <;> decide)
      exact hnogap1 ⟨0, by decide⟩ (by rw [gapLen_eq_of_sorted hs _ (by decide)]; decide)
    · -- `V = {0, 2}` → gap 0 has length 1!
      have hVeq : V = {0, 2} := by ext x; fin_cases x <;> simp_all
      subst hVeq; exfalso
      have hs := outerSorted_eq_of_sorted ({0, 2} : Finset (Fin 4)) [0, 2] (by decide) (by intro x; fin_cases x <;> decide)
      exact hnogap1 ⟨0, by decide⟩ (by rw [gapLen_eq_of_sorted hs _ (by decide)]; decide)
    · right; left; change V = V_P2; ext x; fin_cases x <;> simp_all [V_P2]
    · -- `V = {0}` → `V.card = 1 < 2`!
      have hVeq : V = {0} := by ext x; fin_cases x <;> simp_all
      subst hVeq; exact absurd hT.1 (by decide)
  have hs_P1 : outerSorted V_P1 = [0, 1] :=
    outerSorted_eq_of_sorted V_P1 [0, 1] (by decide) (by intro x; fin_cases x <;> decide)
  have hs_P2 : outerSorted V_P2 = [0, 3] :=
    outerSorted_eq_of_sorted V_P2 [0, 3] (by decide) (by intro x; fin_cases x <;> decide)
  have hs_C4 : outerSorted V_C4 = [0, 1, 2, 3] :=
    outerSorted_eq_of_sorted V_C4 [0, 1, 2, 3] (by decide) (by intro x; fin_cases x <;> decide)
  have hgP1_0 : gapLen V_P1 ⟨0, by decide⟩ = 0 := by rw [gapLen_eq_of_sorted hs_P1 _ (by decide)]; decide
  have hgP1_1 : gapLen V_P1 ⟨1, by decide⟩ = 2 := by rw [gapLen_eq_of_sorted hs_P1 _ (by decide)]; decide
  have hgP2_0 : gapLen V_P2 ⟨0, by decide⟩ = 2 := by rw [gapLen_eq_of_sorted hs_P2 _ (by decide)]; decide
  have hgP2_1 : gapLen V_P2 ⟨1, by decide⟩ = 0 := by rw [gapLen_eq_of_sorted hs_P2 _ (by decide)]; decide
  have hgC4 : ∀ s : Fin V_C4.card, gapLen V_C4 s = 0 := fun s => by
    have hc : V_C4.card = 4 := by decide
    have hlt : s.val < 4 := by have := s.isLt; omega
    rw [gapLen_eq_of_sorted hs_C4 s hlt]
    have : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  -- Define the 3 unique singleton-free cacti of size 4!
  let T_P1 : RootedCactus 4 := RootedCactus.node V_P1 (by decide) fun s =>
    if hs : s.val = 0 then RootedCactus.empty.cast (by
      have hseq : s = ⟨0, by decide⟩ := Fin.ext hs; rw [hseq, hgP1_0])
    else cactus2_full.cast (by
      have hcard : V_P1.card = 2 := by decide
      have hseq : s = ⟨1, by decide⟩ := Fin.ext (by have := s.isLt; change s.val = 1; omega)
      rw [hseq, hgP1_1])
  let T_P2 : RootedCactus 4 := RootedCactus.node V_P2 (by decide) fun s =>
    if hs : s.val = 0 then cactus2_full.cast (by
      have hseq : s = ⟨0, by decide⟩ := Fin.ext hs; rw [hseq, hgP2_0])
    else RootedCactus.empty.cast (by
      have hcard : V_P2.card = 2 := by decide
      have hseq : s = ⟨1, by decide⟩ := Fin.ext (by have := s.isLt; change s.val = 1; omega)
      rw [hseq, hgP2_1])
  let T_C4 : RootedCactus 4 := RootedCactus.node V_C4 (Finset.mem_univ _) fun s =>
    RootedCactus.empty.cast (hgC4 s).symm
  have huniq_c2 : ∀ c : RootedCactus 2, cactusNoSingletons c = true → c = cactus2_full := by
    intro c hc
    cases c with | node W h0W chW =>
    simp only [cactusNoSingletons, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hWeq : W = Finset.univ := by
      ext x; fin_cases x
      · simp only [Finset.mem_univ, iff_true]; exact h0W
      · simp only [Finset.mem_univ, iff_true]
        by_contra h1
        have hW0 : W = {0} := by ext y; fin_cases y <;> simp_all
        subst hW0; exact absurd hc.1 (by decide)
    subst hWeq
    unfold cactus2_full; congr 1; funext s
    have haux : ∀ (r : ℕ) (hr : r = 0) (a b : RootedCactus r), a = b := by
      intro r hr a b; subst hr; cases a; cases b; rfl
    exact haux _ (gapLen_univ_fin2 s) _ _
  have hall_eq : ∀ T : RootedCactus 4, cactusNoSingletons T = true →
      T = T_P1 ∨ T = T_P2 ∨ T = T_C4 := by
    intro T hT
    have hV := hS_sub T hT
    cases T with | node V h0 children =>
    simp only [cactusNoSingletons, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
      forall_true_left] at hT
    have haux0 : ∀ (r : ℕ) (hr : r = 0) (a b : RootedCactus r), a = b := by
      intro r hr a b; subst hr; cases a; cases b; rfl
    have haux2 : ∀ (r : ℕ) (hr : r = 2) (a : RootedCactus r) (ha : cactusNoSingletons a = true),
        a = cactus2_full.cast hr.symm := by
      intro r hr a ha; subst hr; exact huniq_c2 a ha
    rcases hV with hVP1 | hVP2 | hVC4
    · left; dsimp only [rootOf] at hVP1; subst hVP1; dsimp only [T_P1]; congr 1; funext s
      by_cases hs0 : s.val = 0
      · rw [dif_pos hs0]
        have hseq : s = ⟨0, by decide⟩ := Fin.ext hs0
        exact haux0 _ (by rw [hseq, hgP1_0]) _ _
      · rw [dif_neg hs0]
        have hc : V_P1.card = 2 := by decide
        have hseq : s = ⟨1, by decide⟩ := Fin.ext (by have := s.isLt; change s.val = 1; omega)
        exact haux2 _ (by rw [hseq, hgP1_1]) _ (hT.2 s)
    · right; left; dsimp only [rootOf] at hVP2; subst hVP2; dsimp only [T_P2]; congr 1; funext s
      by_cases hs0 : s.val = 0
      · rw [dif_pos hs0]
        have hseq : s = ⟨0, by decide⟩ := Fin.ext hs0
        exact haux2 _ (by rw [hseq, hgP2_0]) _ (hT.2 s)
      · rw [dif_neg hs0]
        have hc : V_P2.card = 2 := by decide
        have hseq : s = ⟨1, by decide⟩ := Fin.ext (by have := s.isLt; change s.val = 1; omega)
        exact haux0 _ (by rw [hseq, hgP2_1]) _ _
    · right; right; dsimp only [rootOf] at hVC4; subst hVC4; dsimp only [T_C4]; congr 1; funext s
      exact haux0 _ (hgC4 s) _ _
  -- Reduce the sum over all `RootedCactus 4` to `{T_P1, T_P2, T_C4}`!
  have hne12 : T_P1 ≠ T_P2 := by
    intro h; have h0 := congrArg (fun T => (1 : Fin 4) ∈ rootOf T) h
    simp [rootOf, T_P1, T_P2, V_P1, V_P2] at h0
  have hne14 : T_P1 ≠ T_C4 := by
    intro h; have h0 := congrArg (fun T => (2 : Fin 4) ∈ rootOf T) h
    simp [rootOf, T_P1, T_C4, V_P1, V_C4] at h0
  have hne24 : T_P2 ≠ T_C4 := by
    intro h; have h0 := congrArg (fun T => (1 : Fin 4) ∈ rootOf T) h
    simp [rootOf, T_P2, T_C4, V_P2, V_C4] at h0
  have hsum_3 : (∑ T : RootedCactus 4, condNCCactusValAux J₀ n₀ nCell m T w .one) =
      condNCCactusValAux J₀ n₀ nCell m T_P1 w .one +
      condNCCactusValAux J₀ n₀ nCell m T_P2 w .one +
      condNCCactusValAux J₀ n₀ nCell m T_C4 w .one := by
    have hsub : (∑ T : RootedCactus 4, condNCCactusValAux J₀ n₀ nCell m T w .one) =
        ∑ T ∈ ({T_P1, T_P2, T_C4} : Finset (RootedCactus 4)), condNCCactusValAux J₀ n₀ nCell m T w .one := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun T _ hnot => ?_
      cases hns : cactusNoSingletons T
      · exact hval_zero T w .one hns
      · exfalso
        rcases hall_eq T hns with rfl | rfl | rfl <;> simp at hnot
    rw [hsub, Finset.sum_insert (by simp [hne12, hne14]), Finset.sum_insert (by simp [hne24]),
      Finset.sum_singleton]; ring
  rw [hsum_3]
  -- Evaluate each of the 3 surviving cacti!
  have haux_cast : ∀ {a b : ℕ} (hab : a = b) (T0 : RootedCactus a) (f1 : Fin b → WordFactor J₀ J)
      (f2 : Fin a → WordFactor J₀ J) (ac : FactorProd J₀ J),
      (∀ j : Fin a, f1 (j.cast hab) = f2 j) →
      condNCCactusValAux J₀ n₀ nCell m (T0.cast hab) f1 ac = condNCCactusValAux J₀ n₀ nCell m T0 f2 ac := by
    intro a b hab T0 f1 f2 ac hf; subst hab; congr 1; funext j; exact hf j
  have haux_cum : ∀ {a b : ℕ} (hab : a = b) (f1 : Fin a → Fin J₀) (f2 : Fin b → Fin J₀),
      (∀ j : Fin b, f1 (j.cast hab.symm) = f2 j) → coarseCumulant J₀ m a f1 = coarseCumulant J₀ m b f2 := by
    intro a b hab f1 f2 hf; subst hab; congr 1; funext j; exact hf j
  have hP1 : condNCCactusValAux J₀ n₀ nCell m T_P1 w .one =
      coarseCumulant J₀ m 2 ![u₀.1, u₃.1] * coarseCumulant J₀ m 2 ![u₂.1, u₁.1] *
        (if u₀ = u₂ then ((nCell u₀ / (n₀ : ℝ) : ℝ) : ℂ) else 0) *
        ((nCell u₁ / (n₀ : ℝ) : ℝ) : ℂ) * ((nCell u₃ / (n₀ : ℝ) : ℝ) : ℂ) := by
    dsimp only [T_P1]; simp only [condNCCactusValAux]
    have hc : V_P1.card = 2 := by decide
    have ho0 : outerIdx V_P1 ⟨0, by decide⟩ = (0 : Fin 4) := outerIdx_eq_of_sorted hs_P1 _ (by decide)
    have ho1 : outerIdx V_P1 ⟨1, by decide⟩ = (1 : Fin 4) := outerIdx_eq_of_sorted hs_P1 _ (by decide)
    have hcum := haux_cum hc (outerBlockLabels V_P1 (fun i => (w i).oldLabel)) ![u₀.1, u₃.1] (by
      intro j; fin_cases j
      · change (w (outerIdx V_P1 ⟨0, by decide⟩)).oldLabel = u₀.1; rw [ho0]; rfl
      · change (w (outerIdx V_P1 ⟨1, by decide⟩)).oldLabel = u₃.1; rw [ho1]; rfl)
    rw [hcum, ← Equiv.prod_comp (finCongr hc).symm, Fin.prod_univ_two]
    dsimp only [finCongr, Equiv.coe_fn_symm_mk, Fin.val_cast]
    have hgp0 : gapLen V_P1 ((0 : Fin 2).cast hc.symm) = 0 := hgP1_0
    have hgp1 : gapLen V_P1 ((1 : Fin 2).cast hc.symm) = 2 := hgP1_1
    rw [dif_neg (by rw [hgp0]; omega), dif_pos (by simp [hc]),
      dif_pos (by rw [hgp1]; omega), dif_neg (by simp), dif_neg (by simp [hc])]
    rw [haux_cast hgp1.symm cactus2_full (gapWord V_P1 w ((1 : Fin 2).cast hc.symm)) ![.joint u₂, .joint u₁] _ (fun j => by
      have hs1 : gapStart V_P1 ((1 : Fin 2).cast hc.symm) = 1 :=
        gapStart_eq_of_sorted hs_P1 _ (by change (1 : ℕ) < [0, 1].length; decide)
      unfold gapWord
      trans w ⟨2 + j.val, by omega⟩
      · exact congrArg w (Fin.ext (by simp only [hs1, Fin.val_cast]))
      · fin_cases j <;> rfl)]
    rw [condNCCactusValAux_cactus2_full]
    have hw_ol : (fun i : Fin 2 => ((![WordFactor.joint u₂, WordFactor.joint u₁] : Fin 2 → WordFactor J₀ J) i).oldLabel) = ![u₂.1, u₁.1] := by
      funext i; fin_cases i <;> rfl
    simp only [Fin.val_zero, Nat.zero_add]
    rw [hw_ol, ho1]
    simp only [FactorProd.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, w]
    change _ * (FactorProd.weight n₀ nCell (.elem (.joint u₃)) *
      (coarseCumulant J₀ m 2 ![u₂.1, u₁.1] * FactorProd.weight n₀ nCell (.elem (.joint u₁)) *
        FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.joint u₀)) (.elem (.joint u₂))))) = _
    have hmul02 : FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.joint u₀)) (.elem (.joint u₂))) =
        if u₀ = u₂ then ((nCell u₀ / (n₀ : ℝ) : ℝ) : ℂ) else 0 := by
      simp only [FactorProd.mul, mulWordFactor]; split_ifs <;> rfl
    rw [hmul02]; unfold FactorProd.weight; ring
  have hP2 : condNCCactusValAux J₀ n₀ nCell m T_P2 w .one =
      coarseCumulant J₀ m 2 ![u₀.1, u₁.1] * coarseCumulant J₀ m 2 ![u₃.1, u₂.1] *
        ((nCell u₀ / (n₀ : ℝ) : ℝ) : ℂ) *
        (if u₁ = u₃ then ((nCell u₁ / (n₀ : ℝ) : ℝ) : ℂ) else 0) *
        ((nCell u₂ / (n₀ : ℝ) : ℝ) : ℂ) := by
    dsimp only [T_P2]; simp only [condNCCactusValAux]
    have hc : V_P2.card = 2 := by decide
    have ho0 : outerIdx V_P2 ⟨0, by decide⟩ = (0 : Fin 4) := outerIdx_eq_of_sorted hs_P2 _ (by decide)
    have ho1 : outerIdx V_P2 ⟨1, by decide⟩ = (3 : Fin 4) := outerIdx_eq_of_sorted hs_P2 _ (by decide)
    have hcum := haux_cum hc (outerBlockLabels V_P2 (fun i => (w i).oldLabel)) ![u₀.1, u₁.1] (by
      intro j; fin_cases j
      · change (w (outerIdx V_P2 ⟨0, by decide⟩)).oldLabel = u₀.1; rw [ho0]; rfl
      · change (w (outerIdx V_P2 ⟨1, by decide⟩)).oldLabel = u₁.1; rw [ho1]; rfl)
    rw [hcum, ← Equiv.prod_comp (finCongr hc).symm, Fin.prod_univ_two]
    dsimp only [finCongr, Equiv.coe_fn_symm_mk, Fin.val_cast]
    have hgp0 : gapLen V_P2 ((0 : Fin 2).cast hc.symm) = 2 := hgP2_0
    have hgp1 : gapLen V_P2 ((1 : Fin 2).cast hc.symm) = 0 := hgP2_1
    rw [dif_pos (by rw [hgp0]; omega), dif_pos (by simp), dif_pos (by simp [hc]),
      dif_neg (by rw [hgp1]; omega), dif_neg (by simp [hc])]
    rw [haux_cast hgp0.symm cactus2_full (gapWord V_P2 w ((0 : Fin 2).cast hc.symm)) ![.joint u₃, .joint u₂] _ (fun j => by
      have hs0 : gapStart V_P2 ((0 : Fin 2).cast hc.symm) = 0 :=
        gapStart_eq_of_sorted hs_P2 _ (by change (0 : ℕ) < [0, 3].length; decide)
      unfold gapWord
      trans w ⟨1 + j.val, by omega⟩
      · exact congrArg w (Fin.ext (by simp only [hs0, Fin.val_cast]))
      · fin_cases j <;> rfl)]
    rw [condNCCactusValAux_cactus2_full]
    have hw_ol : (fun i : Fin 2 => ((![WordFactor.joint u₃, WordFactor.joint u₂] : Fin 2 → WordFactor J₀ J) i).oldLabel) = ![u₃.1, u₂.1] := by
      funext i; fin_cases i <;> rfl
    simp only [Fin.val_zero, Nat.zero_add]
    rw [hw_ol, ho1]
    simp only [FactorProd.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, w]
    change _ * ((coarseCumulant J₀ m 2 ![u₃.1, u₂.1] * FactorProd.weight n₀ nCell (.elem (.joint u₂)) *
        FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.joint u₁)) (.elem (.joint u₃)))) *
      FactorProd.weight n₀ nCell (.elem (.joint u₀))) = _
    have hmul13 : FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.joint u₁)) (.elem (.joint u₃))) =
        if u₁ = u₃ then ((nCell u₁ / (n₀ : ℝ) : ℝ) : ℂ) else 0 := by
      simp only [FactorProd.mul, mulWordFactor]; split_ifs <;> rfl
    rw [hmul13]; unfold FactorProd.weight; ring
  have hC4 : condNCCactusValAux J₀ n₀ nCell m T_C4 w .one =
      coarseCumulant J₀ m 4 ![u₀.1, u₃.1, u₂.1, u₁.1] *
        ((nCell u₀ / (n₀ : ℝ) : ℝ) : ℂ) * ((nCell u₁ / (n₀ : ℝ) : ℝ) : ℂ) *
        ((nCell u₂ / (n₀ : ℝ) : ℝ) : ℂ) * ((nCell u₃ / (n₀ : ℝ) : ℝ) : ℂ) := by
    dsimp only [T_C4]; simp only [condNCCactusValAux]
    have hc : V_C4.card = 4 := by decide
    have ho0 : outerIdx V_C4 ⟨0, by decide⟩ = (0 : Fin 4) := outerIdx_eq_of_sorted hs_C4 _ (by decide)
    have ho1 : outerIdx V_C4 ⟨1, by decide⟩ = (1 : Fin 4) := outerIdx_eq_of_sorted hs_C4 _ (by decide)
    have ho2 : outerIdx V_C4 ⟨2, by decide⟩ = (2 : Fin 4) := outerIdx_eq_of_sorted hs_C4 _ (by decide)
    have ho3 : outerIdx V_C4 ⟨3, by decide⟩ = (3 : Fin 4) := outerIdx_eq_of_sorted hs_C4 _ (by decide)
    have hcum := haux_cum hc (outerBlockLabels V_C4 (fun i => (w i).oldLabel)) ![u₀.1, u₃.1, u₂.1, u₁.1] (by
      intro j; fin_cases j
      · change (w (outerIdx V_C4 ⟨0, by decide⟩)).oldLabel = u₀.1; rw [ho0]; rfl
      · change (w (outerIdx V_C4 ⟨1, by decide⟩)).oldLabel = u₃.1; rw [ho1]; rfl
      · change (w (outerIdx V_C4 ⟨2, by decide⟩)).oldLabel = u₂.1; rw [ho2]; rfl
      · change (w (outerIdx V_C4 ⟨3, by decide⟩)).oldLabel = u₁.1; rw [ho3]; rfl)
    rw [hcum, ← Equiv.prod_comp (finCongr hc).symm, Fin.prod_univ_four]
    dsimp only [finCongr, Equiv.coe_fn_symm_mk, Fin.val_cast]
    simp only [hgC4, lt_self_iff_false, ↓reduceDIte]
    rw [dif_pos (by simp [hc]), dif_pos (by simp [hc]), dif_pos (by simp [hc]), dif_neg (by simp [hc])]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_add, Nat.reduceAdd, ho1, ho2, ho3]
    rw [FactorProd.one_mul]
    change _ * (FactorProd.weight n₀ nCell (.elem (w 1)) * FactorProd.weight n₀ nCell (.elem (w 2)) *
      FactorProd.weight n₀ nCell (.elem (w 3)) * FactorProd.weight n₀ nCell (.elem (w 0))) = _
    simp only [FactorProd.weight, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hP1, hP2, hC4]

/-- Cyclic-reversal symmetry fixing position `0`: `0 ↦ 0` and `(i + 1) ↦ (k - i)`. -/
def finRev0 {k : ℕ} (i : Fin (k + 1)) : Fin (k + 1) :=
  if h : i.val = 0 then ⟨0, Nat.succ_pos k⟩ else ⟨k + 1 - i.val, by have := i.isLt; omega⟩

theorem finRev0_involutive {k : ℕ} (i : Fin (k + 1)) : finRev0 (finRev0 i) = i := by
  unfold finRev0
  by_cases h : i.val = 0
  · rw [dif_pos h]; simp [Fin.ext_iff, h]
  · have hi := i.isLt; rw [dif_neg h]; rw [dif_neg (by dsimp; omega)]; ext; dsimp; omega

/-- Hermiticity of `coarseMoment`: for any Hermitian `Q₀`, reversing after position 0 conjugates `coarseMoment`. -/
theorem coarseMoment_herm_rev {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) {Q₀ : CMatrix (Fin D) (Fin D)}
    (hQ₀ : Q₀.IsHermitian) (a : Fin J₀) (l : List (Fin J₀)) :
    coarseMoment hJ₀D Q₀ (a :: l.reverse) = star (coarseMoment hJ₀D Q₀ (a :: l)) := by
  unfold coarseMoment
  rw [Complex.star_def, map_mul, map_inv₀, Complex.conj_natCast, ← Complex.star_def]
  congr 1
  have hP_herm : ∀ β : Fin J₀, (oldBlockProj hJ₀D β).IsHermitian := fun β => by
    unfold oldBlockProj; rw [Matrix.isHermitian_diagonal_iff]; intro i; split_ifs <;> simp
  have hword_conj : ∀ bs : List (Fin J₀),
      (listWordProd Q₀ (bs.map (oldBlockProj hJ₀D)))ᴴ =
      (bs.reverse.map fun β => Q₀ * oldBlockProj hJ₀D β).prod := by
    intro bs
    induction bs with
    | nil => simp [listWordProd]
    | cons b tl ih =>
      simp only [List.map_cons, List.reverse_cons, List.map_append, List.map_nil, listWordProd,
        Matrix.conjTranspose_mul, ih, (hP_herm b).eq, hQ₀.eq, List.prod_append, List.prod_cons,
        List.prod_nil, Matrix.mul_one, Matrix.mul_assoc]
  have hshift : ∀ bs : List (Fin J₀),
      Q₀ * listWordProd Q₀ (bs.map (oldBlockProj hJ₀D)) =
      (bs.map fun β => Q₀ * oldBlockProj hJ₀D β).prod * Q₀ := by
    intro bs
    induction bs with
    | nil => simp [listWordProd]
    | cons b tl ih =>
      simp only [List.map_cons, listWordProd, List.prod_cons]
      calc Q₀ * (oldBlockProj hJ₀D b * Q₀ * listWordProd Q₀ (tl.map (oldBlockProj hJ₀D)))
          = (Q₀ * oldBlockProj hJ₀D b) * (Q₀ * listWordProd Q₀ (tl.map (oldBlockProj hJ₀D))) := by
            simp only [Matrix.mul_assoc]
        _ = (Q₀ * oldBlockProj hJ₀D b) * ((tl.map fun β => Q₀ * oldBlockProj hJ₀D β).prod * Q₀) := by
            rw [ih]
        _ = (Q₀ * oldBlockProj hJ₀D b) * (tl.map fun β => Q₀ * oldBlockProj hJ₀D β).prod * Q₀ := by
            simp only [Matrix.mul_assoc]
  have hstar_tr : star ((listWordProd Q₀ ((a :: l).map (oldBlockProj hJ₀D))).trace) =
      ((listWordProd Q₀ ((a :: l).map (oldBlockProj hJ₀D)))ᴴ).trace :=
    (Matrix.trace_conjTranspose _).symm
  rw [hstar_tr, hword_conj (a :: l)]
  simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
    List.prod_cons, List.prod_nil, Matrix.mul_one, listWordProd]
  calc ((oldBlockProj hJ₀D a * Q₀) * listWordProd Q₀ (l.reverse.map (oldBlockProj hJ₀D))).trace
      = (oldBlockProj hJ₀D a * (Q₀ * listWordProd Q₀ (l.reverse.map (oldBlockProj hJ₀D)))).trace := by
        rw [Matrix.mul_assoc]
    _ = (oldBlockProj hJ₀D a * ((l.reverse.map fun β => Q₀ * oldBlockProj hJ₀D β).prod * Q₀)).trace := by
        rw [hshift l.reverse]
    _ = (((l.reverse.map fun β => Q₀ * oldBlockProj hJ₀D β).prod * Q₀) * oldBlockProj hJ₀D a).trace := by
        rw [Matrix.trace_mul_comm]
    _ = ((l.reverse.map fun β => Q₀ * oldBlockProj hJ₀D β).prod * (Q₀ * oldBlockProj hJ₀D a)).trace := by
        rw [Matrix.mul_assoc]

/-- Exact `k = 4` reversal-conjugation identity for `normCumulantArray`:
if `m` is Hermitian-reversing (`m (a :: l.reverse) = star (m (a :: l))`) and `κ₁ = 0`, and `κ₂` is real symmetric,
then `κ₄(α₀, α₃, α₂, α₁) = star (κ₄(α₀, α₁, α₂, α₃))`! -/
theorem normCumulantArray_herm_rev_four {J₀ : ℕ} (hJ₀ : 0 < J₀) (m : List (Fin J₀) → ℂ)
    (hm_rev : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l.reverse) = star (m (a :: l)))
    (hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
    (hm2_sym : ∀ α β : Fin J₀, normCumulantArray J₀ m 2 ![β, α] = star (normCumulantArray J₀ m 2 ![α, β]))
    (α₀ α₁ α₂ α₃ : Fin J₀) :
    normCumulantArray J₀ m 4 ![α₀, α₃, α₂, α₁] = star (normCumulantArray J₀ m 4 ![α₀, α₁, α₂, α₃]) := by
  have hJ₀r : (J₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hJ₀.ne'
  have hc1_zero : ∀ α : Fin 1 → Fin J₀, coarseCumulant J₀ m 1 α = 0 := fun α => by
    have := hm1 α; unfold normCumulantArray at this; simpa using this
  -- Express `m [a, b, c, d]` via `condNCMoment_four_of_cumulant1_zero` with `J = 1`, `nCell = 1`, `n₀ = 1`!
  have hmom_decomp : ∀ a b c d : Fin J₀,
      ((J₀ : ℂ) ^ 3) * coarseCondMoment J₀ m [a, d, c, b] =
        (if a = c then (J₀ : ℂ) * normCumulantArray J₀ m 2 ![a, d] * normCumulantArray J₀ m 2 ![c, b] else 0) +
        (if b = d then (J₀ : ℂ) * normCumulantArray J₀ m 2 ![a, b] * normCumulantArray J₀ m 2 ![d, c] else 0) +
        normCumulantArray J₀ m 4 ![a, d, c, b] := by
    intro a b c d
    have h1 := condNCMoment_four_of_cumulant1_zero (J := 1) hJ₀ 1 (fun _ => (1 : ℝ)) m hm1
      (a, ⟨0, zero_lt_one⟩) (b, ⟨0, zero_lt_one⟩) (c, ⟨0, zero_lt_one⟩) (d, ⟨0, zero_lt_one⟩)
    -- Also `condNCMoment` on `(a, 0), ...` with `nCell = 1, n₀ = 1` equals `condNCMoment` on `[old a, old d, old c, old b]` = `coarseCondMoment`!
    have hsame : condNCMoment J₀ (J := 1) 1 (fun _ => (1 : ℝ)) m
          [.joint (a, ⟨0, zero_lt_one⟩), .joint (d, ⟨0, zero_lt_one⟩), .joint (c, ⟨0, zero_lt_one⟩), .joint (b, ⟨0, zero_lt_one⟩)] =
        condNCMoment J₀ (J := 1) 1 (fun _ => (1 : ℝ)) m
          [.old a, .old d, .old c, .old b] := by
      unfold condNCMoment condNCCactusVal
      refine Finset.sum_congr rfl fun T _ => ?_
      -- Every `joint (x, 0)` has the EXACT same `FactorProd.mul` and `FactorProd.weight` (weight = 1) as `old x`!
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
      exact haux T _ _ .one .one (fun i => by fin_cases i <;> exact ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    rw [hsame, condNCMoment_allOld hJ₀ 1 (fun _ => (1 : ℝ)) m (by simp) (by rfl)] at h1
    simp only [List.map_cons, List.map_nil, WordFactor.oldLabel,
      Nat.cast_one, div_one, Complex.ofReal_one,
      mul_one, Prod.mk.injEq, and_true] at h1
    rw [h1]
    have h2_eq : ∀ x y : Fin J₀, coarseCumulant J₀ m 2 ![x, y] = (J₀ : ℂ)⁻¹ * normCumulantArray J₀ m 2 ![x, y] :=
      fun x y => by unfold normCumulantArray; simp only [Nat.reduceSub, pow_one]; field_simp [hJ₀r]
    have h4_eq : coarseCumulant J₀ m 4 ![a, d, c, b] = ((J₀ : ℂ) ^ 3)⁻¹ * normCumulantArray J₀ m 4 ![a, d, c, b] := by
      unfold normCumulantArray; simp only [Nat.reduceSub]; field_simp [hJ₀r]
    rw [h2_eq a d, h2_eq c b, h2_eq a b, h2_eq d c, h4_eq]
    split_ifs <;> field_simp [hJ₀r] <;> ring
  have h1 := hmom_decomp α₀ α₁ α₂ α₃
  have h2 := hmom_decomp α₀ α₃ α₂ α₁
  have hrev_mom : coarseCondMoment J₀ m [α₀, α₃, α₂, α₁] = star (coarseCondMoment J₀ m [α₀, α₁, α₂, α₃]) := by
    unfold coarseCondMoment
    rw [StarMul.star_mul, Complex.star_def, Complex.conj_natCast, ← Complex.star_def, mul_comm (star _)]
    congr 1
    simpa [List.reverse_cons] using hm_rev α₀ [α₁, α₂, α₃]
  have hstar_lhs : ((J₀ : ℂ) ^ 3) * coarseCondMoment J₀ m [α₀, α₃, α₂, α₁] =
      star (((J₀ : ℂ) ^ 3) * coarseCondMoment J₀ m [α₀, α₁, α₂, α₃]) := by
    rw [hrev_mom, StarMul.star_mul, star_pow, Complex.star_def, Complex.conj_natCast, ← Complex.star_def, mul_comm (star _)]
  rw [h1, h2] at hstar_lhs
  simp only [star_add] at hstar_lhs
  have hreal2 : ∀ x y : Fin J₀, normCumulantArray J₀ m 2 ![x, y] = star (normCumulantArray J₀ m 2 ![x, y]) := fun x y => by
    have h2a := hm_rev x [y]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append] at h2a
    have hk2 : normCumulantArray J₀ m 2 ![x, y] = (J₀ : ℂ) ^ 2 * m [x, y] := by
      unfold normCumulantArray; simp only [Nat.reduceSub, pow_one]; rw [coarseCumulant]
      have hsum0 : (∑ V ∈ ((Finset.univ : Finset (Finset (Fin 2))).filter
            fun V => (⟨0, Nat.succ_pos 1⟩ : Fin 2) ∈ V ∧ V ≠ Finset.univ).attach,
          coarseCumulant J₀ m V.1.card (outerBlockLabels V.1 ![x, y]) *
            ∏ s : Fin V.1.card, outerGapFactor J₀ m (Nat.succ_pos 1) V.1 ![x, y] s) = 0 := by
        refine Finset.sum_eq_zero fun V _ => ?_
        have hV0 := (Finset.mem_filter.mp V.2).2.1
        have hVne := (Finset.mem_filter.mp V.2).2.2
        have hcard1 : V.1.card = 1 := by
          have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hVne)
          have hpos : 0 < V.1.card := Finset.card_pos.mpr ⟨_, hV0⟩; simp at hlt; omega
        have hc0 : coarseCumulant J₀ m V.1.card (outerBlockLabels V.1 ![x, y]) = 0 := by
          have haux : ∀ (r : ℕ) (hr : r = 1) (f : Fin r → Fin J₀), coarseCumulant J₀ m r f = 0 := by
            intro r hr f; subst hr; exact hc1_zero f
          exact haux _ hcard1 _
        rw [hc0, zero_mul]
      rw [hsum0, sub_zero]; simp only [coarseCondMoment, List.ofFn_succ, List.ofFn_zero,
        Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hk2, StarMul.star_mul, star_pow, Complex.star_def, Complex.conj_natCast, ← Complex.star_def, ← h2a]; ring
  have hp1 : (if α₀ = α₂ then (J₀ : ℂ) * normCumulantArray J₀ m 2 ![α₀, α₃] * normCumulantArray J₀ m 2 ![α₂, α₁] else 0) =
      star (if α₀ = α₂ then (J₀ : ℂ) * normCumulantArray J₀ m 2 ![α₀, α₁] * normCumulantArray J₀ m 2 ![α₂, α₃] else 0) := by
    split_ifs with heq
    · subst heq
      rw [StarMul.star_mul, StarMul.star_mul, Complex.star_def, Complex.conj_natCast, ← Complex.star_def,
        ← hreal2 α₀ α₃, ← hreal2 α₀ α₁]; ring
    · simp
  have hp2 : (if α₁ = α₃ then (J₀ : ℂ) * normCumulantArray J₀ m 2 ![α₀, α₁] * normCumulantArray J₀ m 2 ![α₃, α₂] else 0) =
      star (if α₃ = α₁ then (J₀ : ℂ) * normCumulantArray J₀ m 2 ![α₀, α₃] * normCumulantArray J₀ m 2 ![α₁, α₂] else 0) := by
    by_cases heq : α₁ = α₃
    · subst heq
      rw [if_pos rfl, StarMul.star_mul, StarMul.star_mul, Complex.star_def, Complex.conj_natCast,
        ← Complex.star_def, ← hreal2 α₀ α₁, ← hreal2 α₁ α₂]; ring
    · rw [if_neg heq, if_neg (Ne.symm heq), star_zero]
  have _ := hm2_sym
  rw [hp1, hp2] at hstar_lhs
  exact add_left_cancel hstar_lhs

/-- Reversal invariance of `nativeCumulantCellAvg hl hJ₀ 4`:
`nativeCumulantCellAvg hl hJ₀ 4 ![α₀, α₃, α₂, α₁] = nativeCumulantCellAvg hl hJ₀ 4 ![α₀, α₁, α₂, α₃]`. -/
theorem nativeCumulantCellAvg_rev_four {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (α₀ α₁ α₂ α₃ : Fin J₀) :
    nativeCumulantCellAvg hl hJ₀ 4 ![α₀, α₃, α₂, α₁] =
      nativeCumulantCellAvg hl hJ₀ 4 ![α₀, α₁, α₂, α₃] := by
  have hm_rev : ∀ (a : Fin J₀) (l : List (Fin J₀)),
      nativeCoarseMoment hl hJ₀ (a :: l.reverse) = star (nativeCoarseMoment hl hJ₀ (a :: l)) := by
    intro a l
    have h1 := nativeContinuousWordMean_bump_tendsto hl hJ₀ (a :: l.reverse)
    have h2 := nativeContinuousWordMean_bump_tendsto hl hJ₀ (a :: l)
    have heq : ∀ n : ℕ,
        nativeContinuousWordMean hl ((a :: l.reverse).map fun α => coarseBump hl hJ₀ α (1 / ((n : ℝ) + 1))) =
        star (nativeContinuousWordMean hl ((a :: l).map fun α => coarseBump hl hJ₀ α (1 / ((n : ℝ) + 1)))) := by
      intro n
      let L := cOriginal hl
      have hl1 := cavg_recRef_continuous_limit hl L.cfrozen
        ((a :: l.reverse).map fun α => coarseBump hl hJ₀ α (1 / ((n : ℝ) + 1)))
      have hl2 := cavg_recRef_continuous_limit hl L.cfrozen
        ((a :: l).map fun α => coarseBump hl hJ₀ α (1 / ((n : ℝ) + 1)))
      have hterm : ∀ j,
          cavg (fieldWord hl (slot L.cfrozen.toFrozen j) (recRef lam (slot L.cfrozen.toFrozen j))
            ((a :: l.reverse).map fun α => coarseBump hl hJ₀ α (1 / ((n : ℝ) + 1)))) =
          star (cavg (fieldWord hl (slot L.cfrozen.toFrozen j) (recRef lam (slot L.cfrozen.toFrozen j))
            ((a :: l).map fun α => coarseBump hl hJ₀ α (1 / ((n : ℝ) + 1))))) := by
        intro j
        let R := slot L.cfrozen.toFrozen j
        let Q := recRef lam R
        have hQ : Q.IsHermitian := recRef_isHermitian hl R
        let D_of : SingleTest lam → CMatrix (Fin (Quenched.dim (L.N j))) (Fin (Quenched.dim (L.N j))) :=
          fun f => Matrix.diagonal fun i => (f (Sslot hl R i) : ℂ)
        have hD_herm : ∀ f : SingleTest lam, (D_of f).IsHermitian := fun f => by
          dsimp only [D_of]; rw [Matrix.isHermitian_diagonal_iff]; intro i
          simp [IsSelfAdjoint]
        have hfw_conj : ∀ fs : List (SingleTest lam),
            (fieldWord hl R Q fs)ᴴ = (fs.reverse.map fun f => Q * D_of f).prod := by
          intro fs; induction fs with
          | nil => simp [fieldWord]
          | cons f tl ih =>
            simp only [fieldWord, List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
              List.prod_append, Matrix.conjTranspose_mul]
            change (fieldWord hl R Q tl)ᴴ * (Qᴴ * (D_of f)ᴴ) = _
            rw [ih, hQ.eq, (hD_herm f).eq]
            simp
        have hshift : ∀ fs : List (SingleTest lam),
            Q * fieldWord hl R Q fs = (fs.map fun f => Q * D_of f).prod * Q := by
          intro fs; induction fs with
          | nil => simp [fieldWord]
          | cons f tl ih =>
            simp only [fieldWord, List.map_cons, List.prod_cons]
            change Q * ((D_of f * Q) * fieldWord hl R Q tl) = (Q * D_of f) * (tl.map fun f => Q * D_of f).prod * Q
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Q * D_of f), ih, ← Matrix.mul_assoc]
        have hfw_cons : ∀ (f : SingleTest lam) (fs : List (SingleTest lam)),
            fieldWord hl R Q (f :: fs) = (D_of f * Q) * fieldWord hl R Q fs := fun f fs => by
          simp only [fieldWord, D_of, List.map_cons, List.prod_cons]
        let f_of : Fin J₀ → SingleTest lam := fun α => coarseBump hl hJ₀ α (1 / ((n : ℝ) + 1))
        unfold cavg
        rw [Complex.star_def, map_div₀, Complex.conj_natCast, ← Complex.star_def]; congr 1
        show (fieldWord hl R Q ((a :: l.reverse).map f_of)).trace =
          star ((fieldWord hl R Q ((a :: l).map f_of)).trace)
        rw [show star ((fieldWord hl R Q ((a :: l).map f_of)).trace) =
            ((fieldWord hl R Q ((a :: l).map f_of))ᴴ).trace from (Matrix.trace_conjTranspose _).symm,
          hfw_conj, List.map_cons, hfw_cons, List.map_cons, List.reverse_cons,
          List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
          List.prod_nil, mul_one]
        calc ((D_of (f_of a) * Q) * fieldWord hl R Q (l.reverse.map f_of)).trace
            = (D_of (f_of a) * (Q * fieldWord hl R Q (l.reverse.map f_of))).trace := by
              rw [Matrix.mul_assoc]
          _ = (D_of (f_of a) * (((l.reverse.map f_of).map fun f => Q * D_of f).prod * Q)).trace := by
              rw [hshift]
          _ = ((((l.map f_of).reverse).map fun f => Q * D_of f).prod * (Q * D_of (f_of a))).trace := by
              rw [List.map_reverse, Matrix.trace_mul_comm, Matrix.mul_assoc]
      simp_rw [hterm] at hl1
      exact tendsto_nhds_unique hl1 (continuous_star.tendsto _ |>.comp hl2)
    simp_rw [heq] at h1
    exact tendsto_nhds_unique h1 (continuous_star.tendsto _ |>.comp h2)
  have hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) 1 α = 0 := fun α => by
    rw [normCumulantArray_native_eq_cellAvg_le_six hl hJ₀ (by omega) α]
    exact nativeCumulantCellAvg_odd_eq_zero hl hJ₀ (by decide) α
  have hm2 : ∀ α β : Fin J₀,
      normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) 2 ![β, α] =
        star (normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) 2 ![α, β]) := fun α β => by
    rw [normCumulantArray_native_eq_cellAvg_le_six hl hJ₀ (by omega),
      normCumulantArray_native_eq_cellAvg_le_six hl hJ₀ (by omega),
      nativeCumulantCellAvg_two_eq_one hl hJ₀, nativeCumulantCellAvg_two_eq_one hl hJ₀, star_one]
  have hrev := normCumulantArray_herm_rev_four hJ₀ (nativeCoarseMoment hl hJ₀) hm_rev hm1 hm2 α₀ α₁ α₂ α₃
  rw [normCumulantArray_native_eq_cellAvg_le_six hl hJ₀ (by omega),
    normCumulantArray_native_eq_cellAvg_le_six hl hJ₀ (by omega)] at hrev
  rw [hrev, nativeCumulantCellAvg_eq_tsum_cheb hl hJ₀ (by omega), Complex.star_def, Complex.conj_ofReal]

/-! #### Section 2C: 1D `pmCellCoeff` Transport, Pair Quadrature, and Complete `k = 4` Model-to-Native `H^s` Bridge -/

/-- Exact coarse-row marginal ceiling for `wtPM_pos`: `∑ a, wtPM_pos(α, a) ≤ J₀⁻¹` (and hence `wtPM_pos u ≤ 1`). -/
theorem wtPM_pos_sum_new_le {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    {τ b : ℝ} (hτ : 0 ≤ τ) (hb : 0 < b) (α : Fin J₀) :
    (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a)) ≤ (J₀ : ℝ)⁻¹ := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : NoAtoms μ := qLaw_noAtoms hl
  have hr0 : ∀ k : ℕ, 0 ≤ Real.exp (-(((k + 1 : ℕ) : ℝ) * b)) := fun _ => (Real.exp_pos _).le
  have hr1 : ∀ k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) * b)) < 1 := fun _ =>
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (by positivity) hb))
  have hJ₀_le1 : (J₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hJ₀)
  have hsum_k : ∀ a : Fin J, Summable (fun k : ℕ => poissonWeight τ (k + 1) *
      ∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a,
        mehlerKernel lam (Real.exp (-(((k + 1 : ℕ) : ℝ) * b))) x y ∂μ ∂μ) := fun a => by
    refine ((poissonWeight_summable τ).comp_injective Nat.succ_injective).of_nonneg_of_le
      (fun k => mul_nonneg (poissonWeight_nonneg hτ _) (setIntegral_nonneg measurableSet_Ioc fun x hx =>
        setIntegral_nonneg measurableSet_Ioc fun y hy =>
          (mehlerKernel_pos_Icc hl (hr0 k) (hr1 k) (coarseCellSet_subset_Icc hl hJ₀ α hx) (coarseCellSet_subset_Icc hl hJ a hy)).le))
      fun k => mul_le_of_le_one_right (poissonWeight_nonneg hτ _) ?_
    have hcont := mehlerKernel_continuousOn hl (hr0 k) (hr1 k)
    have hco := mehlerKernel_mul_setIntegral_continuousOn hl (hr0 k) (hr1 k) measurableSet_Ioc
      (coarseCellSet_subset_Icc hl hJ a) (g := fun _ => (1 : ℝ)) continuousOn_const
    simp only [mul_one] at hco
    calc _ ≤ ∫ x in coarseCellSet hl hJ₀ α, (1 : ℝ) ∂μ := by
          refine setIntegral_mono_on ((hco.integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ₀ α))
            (integrableOn_const (by simp)) measurableSet_Ioc fun x hx => ?_
          have h1 : (∫ y, mehlerKernel lam (Real.exp (-(((k + 1 : ℕ) : ℝ) * b))) x y ∂μ) = 1 := by
            simpa [orthoQHermite_zero] using orthoQHermite_mehler_eigen hl (hr0 k) (hr1 k) 0 (coarseCellSet_subset_Icc hl hJ₀ α hx)
          rw [← h1]
          exact setIntegral_le_integral
            (qLaw_integrable_of_continuousOn hl (hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy =>
              ⟨coarseCellSet_subset_Icc hl hJ₀ α hx, hy⟩))
            ((qLaw_ae_mem_Icc hl).mono fun y hy => (mehlerKernel_pos_Icc hl (hr0 k) (hr1 k) (coarseCellSet_subset_Icc hl hJ₀ α hx) hy).le)
      _ = (J₀ : ℝ)⁻¹ := by
          have h1 : (∫ x in coarseCellSet hl hJ₀ α, (1 : ℝ) ∂μ) = ∫ x, coarseCellInd hl hJ₀ α x ∂μ := by
            unfold coarseCellInd coarseCellSet; exact (MeasureTheory.integral_indicator measurableSet_Ioc).symm
          rw [h1]; exact integral_coarseCellInd hl hJ₀ α
      _ ≤ 1 := hJ₀_le1
  have hterm_le : ∀ k : ℕ, (∑ a : Fin J, ∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a,
        mehlerKernel lam (Real.exp (-(((k + 1 : ℕ) : ℝ) * b))) x y ∂μ ∂μ) = (J₀ : ℝ)⁻¹ := fun k => by
    have hcont := mehlerKernel_continuousOn hl (hr0 k) (hr1 k)
    rw [← MeasureTheory.integral_finset_sum]
    · have hdisj : (↑(Finset.univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint (coarseCellSet hl hJ) :=
        fun a _ b _ hab => coarseCellSet_disjoint hl hJ hab
      have hunion : (⋃ a ∈ (Finset.univ : Finset (Fin J)), coarseCellSet hl hJ a) =
          Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam) := by
        ext y; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
        constructor
        · rintro ⟨a, ha⟩
          exact ⟨(coarseEndpoint_mem hl hJ a.val a.isLt.le).1.trans_lt ha.1,
            ha.2.trans (coarseEndpoint_mem hl hJ (a.val + 1) a.isLt).2⟩
        · intro hy; exact exists_mem_coarseCellSet_of_mem_Ioc hl hJ hy
      have hfx : ∀ x ∈ coarseCellSet hl hJ₀ α, (∑ a : Fin J, ∫ y in coarseCellSet hl hJ a,
            mehlerKernel lam (Real.exp (-(((k + 1 : ℕ) : ℝ) * b))) x y ∂μ) = 1 := fun x hx => by
        have hxI := coarseCellSet_subset_Icc hl hJ₀ α hx
        have hbi : (∫ y in ⋃ a ∈ (Finset.univ : Finset (Fin J)), coarseCellSet hl hJ a,
              mehlerKernel lam (Real.exp (-(((k + 1 : ℕ) : ℝ) * b))) x y ∂μ) =
            ∑ a : Fin J, ∫ y in coarseCellSet hl hJ a,
              mehlerKernel lam (Real.exp (-(((k + 1 : ℕ) : ℝ) * b))) x y ∂μ :=
          MeasureTheory.integral_biUnion_finset (μ := μ) Finset.univ
            (fun _ _ => measurableSet_Ioc) hdisj
            (fun a _ => ((hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hxI, hy⟩).integrableOn_compact
              isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ a))
        rw [← hbi, hunion, MeasureTheory.setIntegral_eq_integral_of_ae_compl_eq_zero
            ((qLaw_ae_mem_Ioc hl).mono fun y hy hnot => (hnot hy).elim)]
        simpa [orthoQHermite_zero] using orthoQHermite_mehler_eigen hl (hr0 k) (hr1 k) 0 hxI
      have hcongr : (∫ x in coarseCellSet hl hJ₀ α, ∑ a : Fin J, ∫ y in coarseCellSet hl hJ a,
            mehlerKernel lam (Real.exp (-(((k + 1 : ℕ) : ℝ) * b))) x y ∂μ ∂μ) =
          ∫ x in coarseCellSet hl hJ₀ α, (1 : ℝ) ∂μ :=
        setIntegral_congr_fun measurableSet_Ioc hfx
      rw [hcongr]
      have h1 : (∫ x in coarseCellSet hl hJ₀ α, (1 : ℝ) ∂μ) = ∫ x, coarseCellInd hl hJ₀ α x ∂μ := by
        unfold coarseCellInd coarseCellSet; exact (MeasureTheory.integral_indicator measurableSet_Ioc).symm
      rw [h1]; exact integral_coarseCellInd hl hJ₀ α
    · intro a _
      have hco := mehlerKernel_mul_setIntegral_continuousOn hl (hr0 k) (hr1 k) measurableSet_Ioc
        (coarseCellSet_subset_Icc hl hJ a) (g := fun _ => (1 : ℝ)) continuousOn_const
      simp only [mul_one] at hco
      exact (hco.integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ₀ α)
  unfold wtPM_pos
  rw [← Summable.tsum_finsetSum fun a _ => hsum_k a]
  have hrew : (fun k : ℕ => ∑ a : Fin J, poissonWeight τ (k + 1) *
        ∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a,
          mehlerKernel lam (Real.exp (-(((k + 1 : ℕ) : ℝ) * b))) x y ∂μ ∂μ) =
      fun k => poissonWeight τ (k + 1) * (J₀ : ℝ)⁻¹ := funext fun k => by rw [← Finset.mul_sum, hterm_le k]
  rw [hrew, tsum_mul_right]
  have h1 := (poissonWeight_summable τ).tsum_eq_zero_add
  rw [poissonWeight_tsum] at h1
  exact mul_le_of_le_one_left (by positivity) (by linarith [poissonWeight_nonneg hτ 0])

theorem wtPM_pos_le_one {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    {τ b : ℝ} (hτ : 0 ≤ τ) (hb : 0 < b) (u : Fin J₀ × Fin J) :
    wtPM_pos hl hJ₀ hJ τ b u ≤ 1 := by
  have h1 : wtPM_pos hl hJ₀ hJ τ b (u.1, u.2) ≤ ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (u.1, a) :=
    Finset.single_le_sum (fun a _ => wtPM_pos_nonneg hl hJ₀ hJ hτ hb (u.1, a)) (Finset.mem_univ u.2)
  exact h1.trans ((wtPM_pos_sum_new_le hl hJ₀ hJ hτ hb u.1).trans (inv_le_one_of_one_le₀ (by exact_mod_cast hJ₀)))

/-- Uniform pointwise bound `‖nativeCumulantCellAvg hl hJ₀ k αs‖ ≤ (nativeQCumulant_chebRep hl k).norm`. -/
theorem nativeCumulantCellAvg_norm_le {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {k : ℕ} (hk : 1 ≤ k) (αs : Fin k → Fin J₀) :
    ‖nativeCumulantCellAvg hl hJ₀ k αs‖ ≤ (nativeQCumulant_chebRep hl k).norm := by
  let c := nativeQCumulant_chebRep hl k
  let R := chebR lam
  have hR : 1 < R := chebR_gt_one hl
  rw [nativeCumulantCellAvg_eq_tsum_cheb hl hJ₀ hk αs, Complex.norm_real, Real.norm_eq_abs]
  have hcell_le1 : ∀ n (α : Fin J₀), |cellCheb hl hJ₀ n α| ≤ 1 := fun n α => by
    unfold cellCheb
    have h1 := cellProbAvg_abs_le hl hJ₀ α zero_le_one
      ((Polynomial.Chebyshev.T ℝ (n : ℤ)).continuous.comp (continuous_id.div_const _)).aestronglyMeasurable
      fun x hx => by
        have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
        have hxI := coarseCellSet_subset_Icc hl hJ₀ α hx
        exact abs_eval_T_real_le_one (n : ℤ) (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxI)
    exact h1
  have hmaj : Summable (fun ns : Fin k → ℕ => |c.coeff ns| * R ^ (∑ i : Fin k, ns i)) := c.summable_weighted
  have hfn : Summable (fun ns : Fin k → ℕ => ‖c.coeff ns * ∏ i : Fin k, cellCheb hl hJ₀ (ns i) (αs i)‖) := by
    refine hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) fun ns => ?_
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    have hprod : (∏ i : Fin k, |cellCheb hl hJ₀ (ns i) (αs i)|) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => hcell_le1 (ns i) (αs i)
    calc |c.coeff ns| * ∏ i : Fin k, |cellCheb hl hJ₀ (ns i) (αs i)|
        ≤ |c.coeff ns| * 1 := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
      _ ≤ |c.coeff ns| * R ^ (∑ i : Fin k, ns i) := mul_le_mul_of_nonneg_left (one_le_pow₀ hR.le) (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hfn).trans (hfn.tsum_le_tsum (fun ns => ?_) hmaj)
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  have hprod : (∏ i : Fin k, |cellCheb hl hJ₀ (ns i) (αs i)|) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => hcell_le1 (ns i) (αs i)
  calc |c.coeff ns| * ∏ i : Fin k, |cellCheb hl hJ₀ (ns i) (αs i)|
      ≤ |c.coeff ns| * 1 := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
    _ ≤ |c.coeff ns| * R ^ (∑ i : Fin k, ns i) := mul_le_mul_of_nonneg_left (one_le_pow₀ hR.le) (abs_nonneg _)

/-- Exact 1D coarse-cell Poisson-Mehler transport coefficient
`pmCellCoeff α r m = ∑_{k ≤ r + m} tripleQH r m k * (pm(k) - exp(-τ)) * J₀⁻¹ * cellProbAvg α e_k`. -/
def pmCellCoeff {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (τ b : ℝ)
    (α : Fin J₀) (r m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (r + m + 1),
    tripleQH hl r m k * (poissonMehlerEigen τ b k - Real.exp (-τ)) *
      (J₀ : ℝ)⁻¹ * cellProbAvg hl hJ₀ α (orthoQHermite lam k)

/-- Exact 1D native `P_θ` triple-product coefficient `exp(-θ * q) * tripleQH r m q`. -/
def native1DCoeff {lam : ℝ} (hl : 0 < lam) (θ : ℝ) (r m q : ℕ) : ℝ :=
  Real.exp (-θ * (q : ℝ)) * tripleQH hl r m q

/-- Exact `d_fine` discrepancy between `∑_a wtPM_pos(α, a) e_r(rep a) e_m(rep a)` and `pmCellCoeff α r m`. -/
theorem sum_wtPM_pos_mul_e_mul_e_sub_pmCellCoeff_le {lam : ℝ} (hl : 0 < lam)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ} (hτ : 0 ≤ τ) (hb : 0 < b)
    (α : Fin J₀) (r m : ℕ) :
    |∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
        orthoQHermite lam r (newCellRep hl hJ a) * orthoQHermite lam m (newCellRep hl hJ a) -
      pmCellCoeff hl hJ₀ τ b α r m| ≤
      qHermiteConst lam * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ *
        ((r : ℝ) + 1) ^ 5 * ((m : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ := by
  have hrew : (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
        orthoQHermite lam r (newCellRep hl hJ a) * orthoQHermite lam m (newCellRep hl hJ a)) =
      ∑ k ∈ Finset.range (r + m + 1), tripleQH hl r m k *
        ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) * orthoQHermite lam k (newCellRep hl hJ a) := by
    have h1 : ∀ a : Fin J,
        wtPM_pos hl hJ₀ hJ τ b (α, a) * orthoQHermite lam r (newCellRep hl hJ a) *
          orthoQHermite lam m (newCellRep hl hJ a) =
        ∑ k ∈ Finset.range (r + m + 1),
          tripleQH hl r m k * (wtPM_pos hl hJ₀ hJ τ b (α, a) * orthoQHermite lam k (newCellRep hl hJ a)) := fun a => by
      rw [mul_assoc, orthoQHermite_mul_eq_sum hl r m (newCellRep_mem hl hJ a), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  rw [hrew]; unfold pmCellCoeff
  rw [← Finset.sum_sub_distrib]
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hd : 0 ≤ coarseMeshDiam hl hJ := coarseMeshDiam_nonneg hl hJ
  have hJ₀r : (0 : ℝ) < J₀ := Nat.cast_pos.mpr hJ₀
  let C_lip : ℝ := (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹
  have hClip : 0 < C_lip := by dsimp only [C_lip]; positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Finset.range (r + m + 1),
        |tripleQH hl r m k * (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) * orthoQHermite lam k (newCellRep hl hJ a)) -
          tripleQH hl r m k * (poissonMehlerEigen τ b k - Real.exp (-τ)) * (J₀ : ℝ)⁻¹ *
            cellProbAvg hl hJ₀ α (orthoQHermite lam k)|
      ≤ ∑ _k ∈ Finset.range (r + m + 1),
          (qHermiteConst lam * ((r : ℝ) + 1) *
            (((r : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 3 * C_lip * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hklt : k ≤ r + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hfactor : tripleQH hl r m k *
              (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) * orthoQHermite lam k (newCellRep hl hJ a)) -
            tripleQH hl r m k * (poissonMehlerEigen τ b k - Real.exp (-τ)) * (J₀ : ℝ)⁻¹ *
              cellProbAvg hl hJ₀ α (orthoQHermite lam k) =
            tripleQH hl r m k *
              ((∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) * orthoQHermite lam k (newCellRep hl hJ a)) -
                (poissonMehlerEigen τ b k - Real.exp (-τ)) * (J₀ : ℝ)⁻¹ *
                  cellProbAvg hl hJ₀ α (orthoQHermite lam k)) := by ring
        rw [hfactor, abs_mul]
        have h1 := tripleQH_abs_le hl r m k
        have h2 := sum_new_wtPM_pos_mul_orthoQHermite_sub hl hJ₀ hJ hτ hb k α
        have hkprod : ((k : ℝ) + 1) ≤ ((r : ℝ) + 1) * ((m : ℝ) + 1) := by
          have hk' : (k : ℝ) ≤ (r : ℝ) + (m : ℝ) := by exact_mod_cast hklt
          nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) m]
        have hk3 : ((k : ℝ) + 1) ^ 3 ≤ ((r : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 3 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hkprod 3
        have h2' : |∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) * orthoQHermite lam k (newCellRep hl hJ a) -
              (poissonMehlerEigen τ b k - Real.exp (-τ)) * (J₀ : ℝ)⁻¹ *
                cellProbAvg hl hJ₀ α (orthoQHermite lam k)| ≤
            ((r : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 3 * C_lip * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ :=
          h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hk3 hClip.le) hd) (by positivity))
        exact mul_le_mul h1 h2' (abs_nonneg _) (by positivity)
    _ = ((r + m + 1 : ℕ) : ℝ) * (qHermiteConst lam * ((r : ℝ) + 1) *
          (((r : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 3 * C_lip * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (((r : ℝ) + 1) * ((m : ℝ) + 1)) * (qHermiteConst lam * ((r : ℝ) + 1) *
          (((r : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 3 * C_lip * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) m]
    _ = qHermiteConst lam * C_lip * ((r : ℝ) + 1) ^ 5 * ((m : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ := by ring

/-- Helper: for fixed `r, k : ℕ`, the `s`-weighted `ℓ¹` sum of `|tripleQH hl r m k|` over all `m ≤ h`
is bounded by `2 * qHermiteConst lam * (r + 1)^{s + 2} * (k + 1)^s` (ZERO `h` dependence!). -/
theorem sum_tripleQH_weighted_l1_le {lam : ℝ} (hl : 0 < lam) (s h r k : ℕ) :
    (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |tripleQH hl r m k|) ≤
      2 * qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2) * ((k : ℝ) + 1) ^ s := by
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let S : Finset ℕ := (Finset.range (h + 1)).filter fun m => Int.natAbs ((m : ℤ) - (k : ℤ)) ≤ r
  have hsub : (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |tripleQH hl r m k|) =
      ∑ m ∈ S, ((m : ℝ) + 1) ^ s * |tripleQH hl r m k| := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
    have hgt : r < Int.natAbs ((m : ℤ) - (k : ℤ)) := by
      simp only [S, Finset.mem_filter, hm, true_and, not_le] at hnot; exact hnot
    rw [tripleQH_zero_of_gt hl hgt, abs_zero, mul_zero]
  have hS_sub : S ⊆ Finset.Icc (k - r) (k + r) := by
    intro m hm
    have hle : Int.natAbs ((m : ℤ) - (k : ℤ)) ≤ r := (Finset.mem_filter.mp hm).2
    rw [Finset.mem_Icc]; omega
  have hcard : (S.card : ℝ) ≤ 2 * ((r : ℝ) + 1) := by
    have hc : S.card ≤ (Finset.Icc (k - r) (k + r)).card := Finset.card_le_card hS_sub
    have hc2 : (Finset.Icc (k - r) (k + r)).card ≤ 2 * (r + 1) := by rw [Nat.card_Icc]; omega
    exact_mod_cast hc.trans hc2
  rw [hsub]
  calc ∑ m ∈ S, ((m : ℝ) + 1) ^ s * |tripleQH hl r m k|
      ≤ ∑ _m ∈ S, ((((r : ℝ) + 1) ^ s * ((k : ℝ) + 1) ^ s) * (qHermiteConst lam * ((r : ℝ) + 1))) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hle : Int.natAbs ((m : ℤ) - (k : ℤ)) ≤ r := (Finset.mem_filter.mp hm).2
        have hmk : m ≤ k + r := by omega
        have hmprod : ((m : ℝ) + 1) ≤ ((r : ℝ) + 1) * ((k : ℝ) + 1) := by
          have h' : (m : ℝ) ≤ (k : ℝ) + (r : ℝ) := by exact_mod_cast hmk
          nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k]
        have hms : ((m : ℝ) + 1) ^ s ≤ ((r : ℝ) + 1) ^ s * ((k : ℝ) + 1) ^ s := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hmprod s
        exact mul_le_mul hms (tripleQH_abs_le hl r m k) (abs_nonneg _) (by positivity)
    _ = (S.card : ℝ) * ((((r : ℝ) + 1) ^ s * ((k : ℝ) + 1) ^ s) * (qHermiteConst lam * ((r : ℝ) + 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * ((r : ℝ) + 1)) * ((((r : ℝ) + 1) ^ s * ((k : ℝ) + 1) ^ s) * (qHermiteConst lam * ((r : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2) * ((k : ℝ) + 1) ^ s := by
        rw [show s + 2 = s + 1 + 1 by omega, pow_succ, pow_succ]; ring

/-- **Zero-`h`-Loss `s`-Weighted `ℓ¹` Bound on `pmCellCoeff`:**
for every `s : ℕ`, there exists `C_1 > 0` (independent of `J₀, τ, b, h, α, r`) such that
for all `1 ≤ τ, 0 < b, τ * b ≤ 1`:
`∑ m ≤ h, (m + 1)^s * |pmCellCoeff α r m| ≤ C_1 * (r + 1)^{s + 2} * (τ * b)^{-(s + 2)} * J₀⁻¹`. -/
theorem pmCellCoeff_weighted_l1_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_1 : ℝ, 0 < C_1 ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 → ∀ (h : ℕ) (α : Fin J₀) (r : ℕ),
        (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |pmCellCoeff hl hJ₀ τ b α r m|) ≤
          C_1 * ((r : ℝ) + 1) ^ (s + 2) * (τ * b) ^ (-(s + 2 : ℤ)) * (J₀ : ℝ)⁻¹ := by
  obtain ⟨Cp, hCp_pos, hpm⟩ := poissonMehler_pos_spectral_tsum_le (s + 1)
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  refine ⟨2 * (qHermiteConst lam) ^ 2 * Cp, by positivity, fun {J₀} hJ₀ {τ b} hτ hb hθ1 h α r => ?_⟩
  obtain ⟨hs_pm, hbd_pm, _, _⟩ := hpm hτ hb hθ1
  have havg : ∀ k : ℕ, |cellProbAvg hl hJ₀ α (orthoQHermite lam k)| ≤ qHermiteConst lam * ((k : ℝ) + 1) :=
    fun k => cellProbAvg_abs_le hl hJ₀ α (by positivity) (orthoQHermite_continuous lam k).aestronglyMeasurable
      fun x hx => orthoQHermite_abs_le hl k (coarseCellSet_subset_Icc hl hJ₀ α hx)
  have hJ₀pos : (0 : ℝ) < J₀ := Nat.cast_pos.mpr hJ₀
  have hstep1 : (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |pmCellCoeff hl hJ₀ τ b α r m|) ≤
      ∑ m ∈ Finset.range (h + 1), ∑ k ∈ Finset.range (r + h + 1),
        ((m : ℝ) + 1) ^ s * |tripleQH hl r m k| * |poissonMehlerEigen τ b k - Real.exp (-τ)| *
          (J₀ : ℝ)⁻¹ * (qHermiteConst lam * ((k : ℝ) + 1)) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hmle : m ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    unfold pmCellCoeff
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    have hsub : Finset.range (r + m + 1) ⊆ Finset.range (r + h + 1) := Finset.range_mono (by omega)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hJ₀pos)]
    have h1 := mul_le_mul_of_nonneg_left (havg k)
      (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ s) (abs_nonneg (tripleQH hl r m k)))
        (mul_nonneg (abs_nonneg (poissonMehlerEigen τ b k - Real.exp (-τ))) (by positivity : (0 : ℝ) ≤ (J₀ : ℝ)⁻¹)))
    linarith [h1]
  refine hstep1.trans ?_
  rw [Finset.sum_comm]
  calc ∑ k ∈ Finset.range (r + h + 1), ∑ m ∈ Finset.range (h + 1),
        ((m : ℝ) + 1) ^ s * |tripleQH hl r m k| * |poissonMehlerEigen τ b k - Real.exp (-τ)| *
          (J₀ : ℝ)⁻¹ * (qHermiteConst lam * ((k : ℝ) + 1))
      = ∑ k ∈ Finset.range (r + h + 1),
          (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |tripleQH hl r m k|) *
            (|poissonMehlerEigen τ b k - Real.exp (-τ)| * (J₀ : ℝ)⁻¹ * (qHermiteConst lam * ((k : ℝ) + 1))) := by
        refine Finset.sum_congr rfl fun k _ => by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ ∑ k ∈ Finset.range (r + h + 1),
          (2 * qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2) * ((k : ℝ) + 1) ^ s) *
            (|poissonMehlerEigen τ b k - Real.exp (-τ)| * (J₀ : ℝ)⁻¹ * (qHermiteConst lam * ((k : ℝ) + 1))) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (sum_tripleQH_weighted_l1_le hl s h r k) (by positivity)
    _ = 2 * (qHermiteConst lam) ^ 2 * ((r : ℝ) + 1) ^ (s + 2) * (J₀ : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (r + h + 1), ((k : ℝ) + 1) ^ (s + 1) * |poissonMehlerEigen τ b k - Real.exp (-τ)| := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
    _ ≤ 2 * (qHermiteConst lam) ^ 2 * ((r : ℝ) + 1) ^ (s + 2) * (J₀ : ℝ)⁻¹ *
          (∑' k : ℕ, ((k : ℝ) + 1) ^ (s + 1) * |poissonMehlerEigen τ b k - Real.exp (-τ)|) :=
        mul_le_mul_of_nonneg_left (hs_pm.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
    _ ≤ 2 * (qHermiteConst lam) ^ 2 * ((r : ℝ) + 1) ^ (s + 2) * (J₀ : ℝ)⁻¹ * (Cp * (τ * b) ^ (-(s + 2 : ℤ))) := by
        have hpow : -(((s + 1 : ℕ) : ℤ) + 1) = -(s + 2 : ℤ) := by omega
        rw [hpow] at hbd_pm
        exact mul_le_mul_of_nonneg_left hbd_pm (by positivity)
    _ = (2 * (qHermiteConst lam) ^ 2 * Cp) * ((r : ℝ) + 1) ^ (s + 2) * (τ * b) ^ (-(s + 2 : ℤ)) * (J₀ : ℝ)⁻¹ := by ring

/-- **Zero-`h`-Loss `s`-Weighted `ℓ¹` Bound on the 1D Coarse-to-Native Contraction:**
`∑_{m ≤ h} (m + 1)^s * |∑_α pmCellCoeff α r m * cellProbAvg α e_q - native1DCoeff (τ*b) r m q|
  ≤ C_2 * (r + 1)^{s + 2} * (q + 1)^3 * (τ * b)^{-(s + 4)} * (d_0^2 + τ⁻¹)`. -/
theorem pmCellCoeff_native_dot_sub_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_2 : ℝ, 0 < C_2 ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 → ∀ (h r q : ℕ),
        (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s *
          |∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r m * cellProbAvg hl hJ₀ α (orthoQHermite lam q) -
            native1DCoeff hl (τ * b) r m q|) ≤
          C_2 * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) ^ 3 *
            (τ * b) ^ (-(s + 4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) := by
  obtain ⟨Cp3, hCp3_pos, hpm3⟩ := poissonMehler_pos_spectral_tsum_le (s + 3)
  obtain ⟨Cp0, hCp0_pos, hpm0⟩ := poissonMehler_pos_spectral_tsum_le s
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let C_in : ℝ := (1 / 2 : ℝ) * ((bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹) ^ 2
  have hCin_pos : 0 < C_in := by dsimp only [C_in]; positivity
  let C_2 : ℝ := 2 * qHermiteConst lam * (C_in * Cp3 + Cp0)
  refine ⟨C_2, by dsimp only [C_2]; positivity, fun {J₀} hJ₀ {τ b} hτ hb hθ1 h r q => ?_⟩
  let θ : ℝ := τ * b
  have hθpos : 0 < θ := mul_pos (by linarith) hb
  obtain ⟨hs3, hbd3, _, _⟩ := hpm3 hτ hb hθ1
  obtain ⟨_, _, hs0, hbd0⟩ := hpm0 hτ hb hθ1
  have hterm_eq : ∀ m : ℕ,
      (∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r m * cellProbAvg hl hJ₀ α (orthoQHermite lam q)) -
        native1DCoeff hl θ r m q =
      (∑ k ∈ Finset.range (r + m + 1), tripleQH hl r m k * (poissonMehlerEigen τ b k - Real.exp (-τ)) *
        ((J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
          cellProbAvg hl hJ₀ α (orthoQHermite lam q)) - if k = q then 1 else 0)) +
      tripleQH hl r m q * ((poissonMehlerEigen τ b q - Real.exp (-τ)) - Real.exp (-θ * (q : ℝ))) := fun m => by
    have h1 : (∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r m * cellProbAvg hl hJ₀ α (orthoQHermite lam q)) =
        ∑ k ∈ Finset.range (r + m + 1), tripleQH hl r m k * (poissonMehlerEigen τ b k - Real.exp (-τ)) *
          ((J₀ : ℝ)⁻¹ * ∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
            cellProbAvg hl hJ₀ α (orthoQHermite lam q)) := by
      unfold pmCellCoeff
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
    have hdelta : (∑ k ∈ Finset.range (r + m + 1),
          tripleQH hl r m k * (poissonMehlerEigen τ b k - Real.exp (-τ)) * (if k = q then (1 : ℝ) else 0)) =
        tripleQH hl r m q * (poissonMehlerEigen τ b q - Real.exp (-τ)) := by
      by_cases hq : q ∈ Finset.range (r + m + 1)
      · rw [Finset.sum_eq_single q]
        · simp
        · intro k _ hne; simp [hne]
        · intro h0; exact (h0 hq).elim
      · have hgt : r + m < q := by rw [Finset.mem_range, not_lt] at hq; omega
        have hzero : tripleQH hl r m q = 0 := tripleQH_zero_of_gt hl (by omega)
        rw [hzero, zero_mul]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : k ≠ q := by rw [Finset.mem_range] at hk; omega
        simp [hne]
    rw [h1, show (∑ k ∈ Finset.range (r + m + 1), tripleQH hl r m k * (poissonMehlerEigen τ b k - Real.exp (-τ)) *
          ((J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
            cellProbAvg hl hJ₀ α (orthoQHermite lam q)) - if k = q then 1 else 0)) =
        (∑ k ∈ Finset.range (r + m + 1), tripleQH hl r m k * (poissonMehlerEigen τ b k - Real.exp (-τ)) *
          ((J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
            cellProbAvg hl hJ₀ α (orthoQHermite lam q)))) -
        (∑ k ∈ Finset.range (r + m + 1), tripleQH hl r m k * (poissonMehlerEigen τ b k - Real.exp (-τ)) *
          (if k = q then 1 else 0)) by rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring]
    rw [hdelta]; unfold native1DCoeff; ring
  change (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s *
    |∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r m * cellProbAvg hl hJ₀ α (orthoQHermite lam q) -
      native1DCoeff hl θ r m q|) ≤ _
  simp_rw [hterm_eq]
  have hsplit : (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s *
        |(∑ k ∈ Finset.range (r + m + 1), tripleQH hl r m k * (poissonMehlerEigen τ b k - Real.exp (-τ)) *
            ((J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
              cellProbAvg hl hJ₀ α (orthoQHermite lam q)) - if k = q then 1 else 0)) +
          tripleQH hl r m q * ((poissonMehlerEigen τ b q - Real.exp (-τ)) - Real.exp (-θ * (q : ℝ)))|) ≤
      (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s *
        |∑ k ∈ Finset.range (r + m + 1), tripleQH hl r m k * (poissonMehlerEigen τ b k - Real.exp (-τ)) *
            ((J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
              cellProbAvg hl hJ₀ α (orthoQHermite lam q)) - if k = q then 1 else 0)|) +
      (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s *
        |tripleQH hl r m q * ((poissonMehlerEigen τ b q - Real.exp (-τ)) - Real.exp (-θ * (q : ℝ)))|) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
  have hpart1 : (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s *
        |∑ k ∈ Finset.range (r + m + 1), tripleQH hl r m k * (poissonMehlerEigen τ b k - Real.exp (-τ)) *
            ((J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
              cellProbAvg hl hJ₀ α (orthoQHermite lam q)) - if k = q then 1 else 0)|) ≤
      2 * qHermiteConst lam * C_in * Cp3 * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) ^ 3 *
        θ ^ (-(s + 4 : ℤ)) * coarseMeshDiam hl hJ₀ ^ 2 := by
    have hstep : (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s *
          |∑ k ∈ Finset.range (r + m + 1), tripleQH hl r m k * (poissonMehlerEigen τ b k - Real.exp (-τ)) *
            ((J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
              cellProbAvg hl hJ₀ α (orthoQHermite lam q)) - if k = q then 1 else 0)|) ≤
        ∑ m ∈ Finset.range (h + 1), ∑ k ∈ Finset.range (r + h + 1),
          ((m : ℝ) + 1) ^ s * |tripleQH hl r m k| * |poissonMehlerEigen τ b k - Real.exp (-τ)| *
            (C_in * ((k : ℝ) + 1) ^ 3 * ((q : ℝ) + 1) ^ 3 * coarseMeshDiam hl hJ₀ ^ 2) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hmle : m ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.range (r + m + 1)) (t := Finset.range (r + h + 1))
        (Finset.range_mono (by omega)) fun _ _ _ => by positivity).trans ?_
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul, abs_mul]
      have hin := cellProbAvg_inner_sub_delta_le hl hJ₀ k q
      have hin' : |(J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
            cellProbAvg hl hJ₀ α (orthoQHermite lam q)) - if k = q then 1 else 0| ≤
          C_in * ((k : ℝ) + 1) ^ 3 * ((q : ℝ) + 1) ^ 3 * coarseMeshDiam hl hJ₀ ^ 2 :=
        hin.trans_eq (by dsimp only [C_in]; ring)
      have h1 := mul_le_mul_of_nonneg_left hin'
        (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ s)
          (abs_nonneg (tripleQH hl r m k))) (abs_nonneg (poissonMehlerEigen τ b k - Real.exp (-τ))))
      linarith [h1]
    refine hstep.trans ?_
    rw [Finset.sum_comm]
    calc _ = ∑ k ∈ Finset.range (r + h + 1),
              (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |tripleQH hl r m k|) *
                (|poissonMehlerEigen τ b k - Real.exp (-τ)| *
                  (C_in * ((k : ℝ) + 1) ^ 3 * ((q : ℝ) + 1) ^ 3 * coarseMeshDiam hl hJ₀ ^ 2)) := by
            refine Finset.sum_congr rfl fun k _ => by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ ∑ k ∈ Finset.range (r + h + 1),
            (2 * qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2) * ((k : ℝ) + 1) ^ s) *
              (|poissonMehlerEigen τ b k - Real.exp (-τ)| *
                (C_in * ((k : ℝ) + 1) ^ 3 * ((q : ℝ) + 1) ^ 3 * coarseMeshDiam hl hJ₀ ^ 2)) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (sum_tripleQH_weighted_l1_le hl s h r k) (by positivity)
      _ = 2 * qHermiteConst lam * C_in * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) ^ 3 * coarseMeshDiam hl hJ₀ ^ 2 *
            ∑ k ∈ Finset.range (r + h + 1), ((k : ℝ) + 1) ^ (s + 3) * |poissonMehlerEigen τ b k - Real.exp (-τ)| := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
      _ ≤ 2 * qHermiteConst lam * C_in * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) ^ 3 * coarseMeshDiam hl hJ₀ ^ 2 *
            (∑' k : ℕ, ((k : ℝ) + 1) ^ (s + 3) * |poissonMehlerEigen τ b k - Real.exp (-τ)|) :=
            mul_le_mul_of_nonneg_left (hs3.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
      _ ≤ 2 * qHermiteConst lam * C_in * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) ^ 3 * coarseMeshDiam hl hJ₀ ^ 2 *
            (Cp3 * θ ^ (-(s + 4 : ℤ))) := by
            have hpow : -(((s + 3 : ℕ) : ℤ) + 1) = -(s + 4 : ℤ) := by omega
            rw [hpow] at hbd3
            exact mul_le_mul_of_nonneg_left hbd3 (by positivity)
      _ = 2 * qHermiteConst lam * C_in * Cp3 * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) ^ 3 *
            θ ^ (-(s + 4 : ℤ)) * coarseMeshDiam hl hJ₀ ^ 2 := by ring
  have hpart2 : (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s *
        |tripleQH hl r m q * ((poissonMehlerEigen τ b q - Real.exp (-τ)) - Real.exp (-θ * (q : ℝ)))|) ≤
      2 * qHermiteConst lam * Cp0 * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) ^ 3 *
        θ ^ (-(s + 4 : ℤ)) * τ⁻¹ := by
    have hq_le : ((q : ℝ) + 1) ^ s * |(poissonMehlerEigen τ b q - Real.exp (-τ)) - Real.exp (-θ * (q : ℝ))| ≤
        Cp0 * θ ^ (-(s + 1 : ℤ)) * τ⁻¹ :=
      (Summable.le_tsum hs0 q fun _ _ => by positivity).trans hbd0
    have hθ_mono : θ ^ (-(s + 1 : ℤ)) ≤ θ ^ (-(s + 4 : ℤ)) := by
      rw [show -(s + 1 : ℤ) = -((s + 1 : ℕ) : ℤ) by omega, show -(s + 4 : ℤ) = -((s + 4 : ℕ) : ℤ) by omega,
        _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
      exact pow_le_pow_right₀ (one_le_inv₀ hθpos |>.mpr hθ1) (by omega)
    have h1q3 : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) q])
    calc ∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s *
            |tripleQH hl r m q * ((poissonMehlerEigen τ b q - Real.exp (-τ)) - Real.exp (-θ * (q : ℝ)))|
        = (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |tripleQH hl r m q|) *
            |(poissonMehlerEigen τ b q - Real.exp (-τ)) - Real.exp (-θ * (q : ℝ))| := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by rw [abs_mul]; ring
      _ ≤ (2 * qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) ^ s) *
            |(poissonMehlerEigen τ b q - Real.exp (-τ)) - Real.exp (-θ * (q : ℝ))| :=
          mul_le_mul_of_nonneg_right (sum_tripleQH_weighted_l1_le hl s h r q) (abs_nonneg _)
      _ = 2 * qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2) *
            (((q : ℝ) + 1) ^ s * |(poissonMehlerEigen τ b q - Real.exp (-τ)) - Real.exp (-θ * (q : ℝ))|) := by ring
      _ ≤ 2 * qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2) * (Cp0 * θ ^ (-(s + 1 : ℤ)) * τ⁻¹) :=
          mul_le_mul_of_nonneg_left hq_le (by positivity)
      _ ≤ 2 * qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2) * (Cp0 * θ ^ (-(s + 4 : ℤ)) * τ⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_mono hCp0_pos.le) (by positivity)) (by positivity)
      _ ≤ (2 * qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2) * (Cp0 * θ ^ (-(s + 4 : ℤ)) * τ⁻¹)) * ((q : ℝ) + 1) ^ 3 :=
          le_mul_of_one_le_right (by positivity) h1q3
      _ = 2 * qHermiteConst lam * Cp0 * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) ^ 3 * θ ^ (-(s + 4 : ℤ)) * τ⁻¹ := by ring
  refine hsplit.trans ((add_le_add hpart1 hpart2).trans ?_)
  have hd2_nn : 0 ≤ coarseMeshDiam hl hJ₀ ^ 2 := sq_nonneg _
  have hτi_nn : 0 ≤ τ⁻¹ := inv_nonneg.mpr (by linarith)
  have hfac_nn : 0 ≤ 2 * qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) ^ 3 * θ ^ (-(s + 4 : ℤ)) :=
    by positivity
  have heq : C_2 * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) ^ 3 * θ ^ (-(s + 4 : ℤ)) *
        (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) =
      (2 * qHermiteConst lam * C_in * Cp3 * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) ^ 3 * θ ^ (-(s + 4 : ℤ))) *
        (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) +
      (2 * qHermiteConst lam * Cp0 * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) ^ 3 * θ ^ (-(s + 4 : ℤ))) *
        (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) := by dsimp only [C_2]; ring
  rw [heq]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hτi_nn) (by positivity))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd2_nn) (by positivity))

/-- Exact 3D fine-cell quadrature bound for the pair terms `P1` and `P2` of `modelFourCycleCoord`
against `nativeFourCycleCoord` (pure `E_fast`: `C * (h + 1)^7 * coarseMeshDiam hl hJ`). -/
theorem nativeFourCyclePair_quad_le {lam : ℝ} (hl : 0 < lam) :
    ∃ C_pair : ℝ, 0 < C_pair ∧ ∀ {J : ℕ} (hJ : 0 < J) (h : ℕ) (idx : HeadIdx4 h),
      |(J : ℝ)⁻¹ ^ 3 * (∑ a₀ : Fin J, ∑ a₁ : Fin J, ∑ a₃ : Fin J,
          fullDressedBasis4 lam idx.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁)
            (newCellRep hl hJ a₀) (newCellRep hl hJ a₃)) -
        ∫ x₀, ∫ x₁, ∫ x₃, fullDressedBasis4 lam idx.val x₀ x₁ x₀ x₃
          ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)| ≤
        C_pair * ((h : ℝ) + 1) ^ 7 * coarseMeshDiam hl hJ ∧
      |(J : ℝ)⁻¹ ^ 3 * (∑ a₀ : Fin J, ∑ a₁ : Fin J, ∑ a₂ : Fin J,
          fullDressedBasis4 lam idx.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁)
            (newCellRep hl hJ a₂) (newCellRep hl hJ a₁)) -
        ∫ x₀, ∫ x₁, ∫ x₂, fullDressedBasis4 lam idx.val x₀ x₁ x₂ x₁
          ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)| ≤
        C_pair * ((h : ℝ) + 1) ^ 7 * coarseMeshDiam hl hJ := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  have hR : 1 < chebR lam := chebR_gt_one hl
  let cG4 := nativeG4_chebRep hl
  have hG4_nn : 0 ≤ cG4.norm := cG4.norm_nonneg (by linarith)
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let L_G4 : ℝ := ((1 + 4 / (chebR lam - 1) ^ 2) / bohrRawRadius lam) * cG4.norm
  let M_G4 : ℝ := cG4.norm
  let C_e : ℝ := (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹
  have hLG4_nn : 0 ≤ L_G4 := by dsimp only [L_G4]; positivity
  have hCe_pos : 0 < C_e := by dsimp only [C_e]; positivity
  -- Helper: Lipschitz bound on `fullDressedBasis4 lam m` in all 4 variables!
  have hG4_val : ∀ xs : Fin 4 → ℝ, (∀ i, xs i ∈ I) →
      |nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
        nativeGKernel lam (xs 2) (xs 3) * nativeGKernel lam (xs 3) (xs 0)| ≤ M_G4 := fun xs hxs =>
    cG4.eval_abs_le hl hR.le hxs
  have hG4_lip : ∀ xs ys : Fin 4 → ℝ, (∀ i, xs i ∈ I) → (∀ i, ys i ∈ I) →
      |(nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
          nativeGKernel lam (xs 2) (xs 3) * nativeGKernel lam (xs 3) (xs 0)) -
        (nativeGKernel lam (ys 0) (ys 1) * nativeGKernel lam (ys 1) (ys 2) *
          nativeGKernel lam (ys 2) (ys 3) * nativeGKernel lam (ys 3) (ys 0))| ≤
        L_G4 * ∑ i : Fin 4, |xs i - ys i| := fun xs ys hxs hys =>
    cG4.lipschitz hl hR hxs hys
  let L_base : ℝ := (L_G4 * (qHermiteConst lam) ^ 4 + 4 * M_G4 * (qHermiteConst lam) ^ 3 * C_e + 1)
  have hLbase_pos : 0 < L_base := by dsimp only [L_base]; positivity
  have hF_lip : ∀ {h : ℕ} (idx : HeadIdx4 h) (xs ys : Fin 4 → ℝ),
      (∀ i, xs i ∈ I) → (∀ i, ys i ∈ I) →
      |fullDressedBasis4 lam idx.val (xs 0) (xs 1) (xs 2) (xs 3) -
        fullDressedBasis4 lam idx.val (ys 0) (ys 1) (ys 2) (ys 3)| ≤
        L_base * ((h : ℝ) + 1) ^ 7 * ∑ i : Fin 4, |xs i - ys i| := by
    intro h idx xs ys hxs hys
    have hmi : ∀ i : Fin 4, ((idx.val i : ℝ) + 1) ≤ (h : ℝ) + 1 := fun i => by
      have h1 : idx.val i ≤ h :=
        (Finset.single_le_sum (f := fun t => idx.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property)
      exact_mod_cast Nat.add_le_add_right h1 1
    have he_bd : ∀ (i : Fin 4) (z : ℝ), z ∈ I → |orthoQHermite lam (idx.val i) z| ≤ qHermiteConst lam * ((h : ℝ) + 1) :=
      fun i z hz => (orthoQHermite_abs_le hl (idx.val i) hz).trans
        (mul_le_mul_of_nonneg_left (hmi i) hBq.le)
    have he_lip : ∀ (i : Fin 4) (z₁ z₂ : ℝ), z₁ ∈ I → z₂ ∈ I →
        |orthoQHermite lam (idx.val i) z₁ - orthoQHermite lam (idx.val i) z₂| ≤
          ((h : ℝ) + 1) ^ 3 * C_e * |z₁ - z₂| := fun i z₁ z₂ hz₁ hz₂ =>
      (orthoQHermite_lipschitz hl (idx.val i) hz₁ hz₂).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hmi i) 3) hCe_pos.le) (abs_nonneg _))
    let gX := nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
        nativeGKernel lam (xs 2) (xs 3) * nativeGKernel lam (xs 3) (xs 0)
    let gY := nativeGKernel lam (ys 0) (ys 1) * nativeGKernel lam (ys 1) (ys 2) *
        nativeGKernel lam (ys 2) (ys 3) * nativeGKernel lam (ys 3) (ys 0)
    let pX := ∏ i : Fin 4, orthoQHermite lam (idx.val i) (xs i)
    let pY := ∏ i : Fin 4, orthoQHermite lam (idx.val i) (ys i)
    have hpX : |pX| ≤ (qHermiteConst lam * ((h : ℝ) + 1)) ^ 4 := by
      dsimp only [pX]; rw [Finset.abs_prod]
      calc ∏ i : Fin 4, |orthoQHermite lam (idx.val i) (xs i)|
          ≤ ∏ _i : Fin 4, (qHermiteConst lam * ((h : ℝ) + 1)) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => he_bd i (xs i) (hxs i)
        _ = _ := by simp
    have hp_diff : |pX - pY| ≤ (qHermiteConst lam) ^ 3 * ((h : ℝ) + 1) ^ 6 * C_e * ∑ i : Fin 4, |xs i - ys i| := by
      let a (i : Fin 4) := orthoQHermite lam (idx.val i) (xs i)
      let b (i : Fin 4) := orthoQHermite lam (idx.val i) (ys i)
      have htele : pX - pY =
          (a 0 - b 0) * a 1 * a 2 * a 3 + b 0 * (a 1 - b 1) * a 2 * a 3 +
          b 0 * b 1 * (a 2 - b 2) * a 3 + b 0 * b 1 * b 2 * (a 3 - b 3) := by
        dsimp only [pX, pY, a, b]; rw [Fin.prod_univ_four, Fin.prod_univ_four]; ring
      rw [htele]
      let hB3 : ℝ := qHermiteConst lam * ((h : ℝ) + 1)
      have hB3_nn : 0 ≤ hB3 := by dsimp only [hB3]; positivity
      have hterm : ∀ (d0 d1 d2 d3 : ℝ), |d0| ≤ ((h : ℝ) + 1) ^ 3 * C_e * |xs 0 - ys 0| →
          |d1| ≤ hB3 → |d2| ≤ hB3 → |d3| ≤ hB3 →
          |d0 * d1 * d2 * d3| ≤ (qHermiteConst lam) ^ 3 * ((h : ℝ) + 1) ^ 6 * C_e * |xs 0 - ys 0| := fun d0 d1 d2 d3 h0 h1 h2 h3 => by
        rw [abs_mul, abs_mul, abs_mul]
        calc |d0| * |d1| * |d2| * |d3|
            ≤ (((h : ℝ) + 1) ^ 3 * C_e * |xs 0 - ys 0|) * hB3 * hB3 * hB3 :=
              mul_le_mul (mul_le_mul (mul_le_mul h0 h1 (abs_nonneg _) (by positivity)) h2 (abs_nonneg _) (by positivity)) h3 (abs_nonneg _) (by positivity)
          _ = _ := by dsimp only [hB3]; ring
      have ht0 : |(a 0 - b 0) * a 1 * a 2 * a 3| ≤ (qHermiteConst lam) ^ 3 * ((h : ℝ) + 1) ^ 6 * C_e * |xs 0 - ys 0| :=
        hterm _ _ _ _ (he_lip 0 _ _ (hxs 0) (hys 0)) (he_bd 1 _ (hxs 1)) (he_bd 2 _ (hxs 2)) (he_bd 3 _ (hxs 3))
      have ht1 : |b 0 * (a 1 - b 1) * a 2 * a 3| ≤ (qHermiteConst lam) ^ 3 * ((h : ℝ) + 1) ^ 6 * C_e * |xs 1 - ys 1| := by
        rw [abs_mul, abs_mul, abs_mul]
        calc |b 0| * |a 1 - b 1| * |a 2| * |a 3|
            ≤ hB3 * (((h : ℝ) + 1) ^ 3 * C_e * |xs 1 - ys 1|) * hB3 * hB3 :=
              mul_le_mul (mul_le_mul (mul_le_mul (he_bd 0 _ (hys 0)) (he_lip 1 _ _ (hxs 1) (hys 1)) (abs_nonneg _) (by positivity))
                (he_bd 2 _ (hxs 2)) (abs_nonneg _) (by positivity)) (he_bd 3 _ (hxs 3)) (abs_nonneg _) (by positivity)
          _ = _ := by dsimp only [hB3]; ring
      have ht2 : |b 0 * b 1 * (a 2 - b 2) * a 3| ≤ (qHermiteConst lam) ^ 3 * ((h : ℝ) + 1) ^ 6 * C_e * |xs 2 - ys 2| := by
        rw [abs_mul, abs_mul, abs_mul]
        calc |b 0| * |b 1| * |a 2 - b 2| * |a 3|
            ≤ hB3 * hB3 * (((h : ℝ) + 1) ^ 3 * C_e * |xs 2 - ys 2|) * hB3 :=
              mul_le_mul (mul_le_mul (mul_le_mul (he_bd 0 _ (hys 0)) (he_bd 1 _ (hys 1)) (abs_nonneg _) (by positivity))
                (he_lip 2 _ _ (hxs 2) (hys 2)) (abs_nonneg _) (by positivity)) (he_bd 3 _ (hxs 3)) (abs_nonneg _) (by positivity)
          _ = _ := by dsimp only [hB3]; ring
      have ht3 : |b 0 * b 1 * b 2 * (a 3 - b 3)| ≤ (qHermiteConst lam) ^ 3 * ((h : ℝ) + 1) ^ 6 * C_e * |xs 3 - ys 3| := by
        rw [abs_mul, abs_mul, abs_mul]
        calc |b 0| * |b 1| * |b 2| * |a 3 - b 3|
            ≤ hB3 * hB3 * hB3 * (((h : ℝ) + 1) ^ 3 * C_e * |xs 3 - ys 3|) :=
              mul_le_mul (mul_le_mul (mul_le_mul (he_bd 0 _ (hys 0)) (he_bd 1 _ (hys 1)) (abs_nonneg _) (by positivity))
                (he_bd 2 _ (hys 2)) (abs_nonneg _) (by positivity)) (he_lip 3 _ _ (hxs 3) (hys 3)) (abs_nonneg _) (by positivity)
          _ = _ := by dsimp only [hB3]; ring
      have htri4 : ∀ u0 u1 u2 u3 : ℝ, |u0 + u1 + u2 + u3| ≤ |u0| + |u1| + |u2| + |u3| := fun u0 u1 u2 u3 =>
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      rw [Fin.sum_univ_four]
      linarith [htri4 ((a 0 - b 0) * a 1 * a 2 * a 3) (b 0 * (a 1 - b 1) * a 2 * a 3)
        (b 0 * b 1 * (a 2 - b 2) * a 3) (b 0 * b 1 * b 2 * (a 3 - b 3)), ht0, ht1, ht2, ht3]
    have hF_eq : fullDressedBasis4 lam idx.val (xs 0) (xs 1) (xs 2) (xs 3) -
        fullDressedBasis4 lam idx.val (ys 0) (ys 1) (ys 2) (ys 3) =
        (gX - gY) * pX + gY * (pX - pY) := by
      unfold fullDressedBasis4 orthoBasis4; dsimp only [gX, gY, pX, pY]
      simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
    rw [hF_eq]
    have h1h : (1 : ℝ) ≤ (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
    have hpow47 : ((h : ℝ) + 1) ^ 4 ≤ ((h : ℝ) + 1) ^ 7 := pow_le_pow_right₀ h1h (by omega)
    have hpow67 : ((h : ℝ) + 1) ^ 6 ≤ ((h : ℝ) + 1) ^ 7 := pow_le_pow_right₀ h1h (by omega)
    have hsum_nn : 0 ≤ ∑ i : Fin 4, |xs i - ys i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc |(gX - gY) * pX + gY * (pX - pY)|
        ≤ |gX - gY| * |pX| + |gY| * |pX - pY| := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ (L_G4 * ∑ i : Fin 4, |xs i - ys i|) * (qHermiteConst lam * ((h : ℝ) + 1)) ^ 4 +
            M_G4 * ((qHermiteConst lam) ^ 3 * ((h : ℝ) + 1) ^ 6 * C_e * ∑ i : Fin 4, |xs i - ys i|) :=
          add_le_add (mul_le_mul (hG4_lip xs ys hxs hys) hpX (abs_nonneg _) (by positivity))
            (mul_le_mul (hG4_val ys hys) hp_diff (abs_nonneg _) (by positivity))
      _ = (L_G4 * (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ 4 +
            M_G4 * (qHermiteConst lam) ^ 3 * C_e * ((h : ℝ) + 1) ^ 6) * ∑ i : Fin 4, |xs i - ys i| := by ring
      _ ≤ (L_base * ((h : ℝ) + 1) ^ 7) * ∑ i : Fin 4, |xs i - ys i| := by
          refine mul_le_mul_of_nonneg_right ?_ hsum_nn
          dsimp only [L_base]
          nlinarith [mul_nonneg hLG4_nn (pow_nonneg hBq.le 4),
            mul_nonneg (mul_nonneg hG4_nn (pow_nonneg hBq.le 3)) hCe_pos.le,
            pow_pos (show (0 : ℝ) < (h : ℝ) + 1 by positivity) 7]
  -- General 3D quadrature helper on `I × I × I` for any continuous Lipschitz `G : ℝ → ℝ → ℝ → ℝ`!
  have hquad3 : ∀ {J : ℕ} (hJ : 0 < J) (G : ℝ → ℝ → ℝ → ℝ) (L : ℝ), 0 ≤ L →
      ContinuousOn (fun p : Fin 3 → ℝ => G (p 0) (p 1) (p 2)) (Set.pi Set.univ fun _ : Fin 3 => I) →
      (∀ x y z x' y' z', x ∈ I → y ∈ I → z ∈ I → x' ∈ I → y' ∈ I → z' ∈ I →
        |G x y z - G x' y' z'| ≤ L * (|x - x'| + |y - y'| + |z - z'|)) →
      |(J : ℝ)⁻¹ ^ 3 * (∑ a : Fin J, ∑ b : Fin J, ∑ c : Fin J,
          G (newCellRep hl hJ a) (newCellRep hl hJ b) (newCellRep hl hJ c)) -
        ∫ x, ∫ y, ∫ z, G x y z ∂μ ∂μ ∂μ| ≤ 3 * L * coarseMeshDiam hl hJ := by
    intro J hJ G L hL hGc hGlip
    have hJr : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
    let r (a : Fin J) := newCellRep hl hJ a
    have hrI : ∀ a : Fin J, r a ∈ I := fun a => newCellRep_mem hl hJ a
    let I1 (x y : ℝ) : ℝ := ∫ z, G x y z ∂μ
    let I2 (x : ℝ) : ℝ := ∫ y, I1 x y ∂μ
    have hGc_z : ∀ x y, x ∈ I → y ∈ I → ContinuousOn (fun z => G x y z) I := fun x y hx hy =>
      hGc.comp (continuous_pi (f := fun z : ℝ => ![x, y, z]) fun i => by
        fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact continuous_id).continuousOn
        fun z hz i _ => by
          fin_cases i
          · exact hx
          · exact hy
          · exact hz
    have hI1_cont : ContinuousOn (fun p : ℝ × ℝ => I1 p.1 p.2) (I ×ˢ I) := by
      refine qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) ?_
      refine hGc.comp (continuous_pi (f := fun q : (ℝ × ℝ) × ℝ => ![q.1.1, q.1.2, q.2]) fun i => by
        fin_cases i
        · exact continuous_fst.comp continuous_fst
        · exact continuous_snd.comp continuous_fst
        · exact continuous_snd).continuousOn fun p hp i _ => by
        fin_cases i
        · exact hp.1.1
        · exact hp.1.2
        · exact hp.2
    have hI2_cont : ContinuousOn I2 I :=
      qLaw_integral_continuousOn hl isCompact_Icc hI1_cont
    have hI1_lip : ∀ x y x' y', x ∈ I → y ∈ I → x' ∈ I → y' ∈ I →
        |I1 x y - I1 x' y'| ≤ L * (|x - x'| + |y - y'|) := fun x y x' y' hx hy hx' hy' => by
      dsimp only [I1]
      rw [← integral_sub (qLaw_integrable_of_continuousOn hl (hGc_z x y hx hy))
        (qLaw_integrable_of_continuousOn hl (hGc_z x' y' hx' hy'))]
      have hbd := norm_integral_le_of_norm_le (integrable_const (L * (|x - x'| + |y - y'|)))
        ((qLaw_ae_mem_Icc hl).mono fun z hz => by
          rw [Real.norm_eq_abs]
          simpa [sub_self, abs_zero, add_zero] using hGlip x y z x' y' z hx hy hz hx' hy' hz)
      simpa only [Real.norm_eq_abs, integral_const, probReal_univ, smul_eq_mul, one_mul] using hbd
    have hI2_lip : ∀ x x', x ∈ I → x' ∈ I → |I2 x - I2 x'| ≤ L * |x - x'| := fun x x' hx hx' => by
      dsimp only [I2]
      have hc1 : ContinuousOn (I1 x) I := hI1_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hx, hy⟩
      have hc2 : ContinuousOn (I1 x') I := hI1_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hx', hy⟩
      rw [← integral_sub (qLaw_integrable_of_continuousOn hl hc1) (qLaw_integrable_of_continuousOn hl hc2)]
      have hbd := norm_integral_le_of_norm_le (integrable_const (L * |x - x'|))
        ((qLaw_ae_mem_Icc hl).mono fun y hy => by
          rw [Real.norm_eq_abs]
          simpa [sub_self, abs_zero, add_zero] using hI1_lip x y x' y hx hy hx' hy)
      simpa only [Real.norm_eq_abs, integral_const, probReal_univ, smul_eq_mul, one_mul] using hbd
    let S3 := (J : ℝ)⁻¹ ^ 3 * ∑ a : Fin J, ∑ b : Fin J, ∑ c : Fin J, G (r a) (r b) (r c)
    let S2 := (J : ℝ)⁻¹ ^ 2 * ∑ a : Fin J, ∑ b : Fin J, I1 (r a) (r b)
    let S1 := (J : ℝ)⁻¹ * ∑ a : Fin J, I2 (r a)
    let S0 := ∫ x, I2 x ∂μ
    have h32 : |S3 - S2| ≤ L * coarseMeshDiam hl hJ := by
      have hrew : S3 - S2 = (J : ℝ)⁻¹ ^ 2 * ∑ a : Fin J, ∑ b : Fin J,
          ((J : ℝ)⁻¹ * (∑ c : Fin J, G (r a) (r b) (r c)) - I1 (r a) (r b)) := by
        dsimp only [S3, S2]
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
      rw [hrew, abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc (J : ℝ)⁻¹ ^ 2 * |∑ a : Fin J, ∑ b : Fin J, _|
          ≤ (J : ℝ)⁻¹ ^ 2 * ∑ a : Fin J, ∑ b : Fin J, (L * coarseMeshDiam hl hJ) := by
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun b _ => ?_))) (sq_nonneg _)
            exact fineCellAvg_sub_integral_le hl hJ (hGc_z (r a) (r b) (hrI a) (hrI b)) hL
              (fun z₁ hz₁ z₂ hz₂ => by simpa [_root_.sub_self, abs_zero, zero_add] using
                (hGlip (r a) (r b) z₁ (r a) (r b) z₂ (hrI a) (hrI b) hz₁ (hrI a) (hrI b) hz₂))
        _ = L * coarseMeshDiam hl hJ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hJr.ne']
    have h21 : |S2 - S1| ≤ L * coarseMeshDiam hl hJ := by
      have hrew : S2 - S1 = (J : ℝ)⁻¹ * ∑ a : Fin J,
          ((J : ℝ)⁻¹ * (∑ b : Fin J, I1 (r a) (r b)) - I2 (r a)) := by
        dsimp only [S2, S1]
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
      rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hJr)]
      calc (J : ℝ)⁻¹ * |∑ a : Fin J, _|
          ≤ (J : ℝ)⁻¹ * ∑ a : Fin J, (L * coarseMeshDiam hl hJ) := by
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun a _ => ?_)) (by positivity)
            exact fineCellAvg_sub_integral_le hl hJ
              (hI1_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hrI a, hy⟩) hL
              (fun y₁ hy₁ y₂ hy₂ => by simpa [_root_.sub_self, abs_zero, zero_add] using
                (hI1_lip (r a) y₁ (r a) y₂ (hrI a) hy₁ (hrI a) hy₂))
        _ = L * coarseMeshDiam hl hJ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hJr.ne']
    have h10 : |S1 - S0| ≤ L * coarseMeshDiam hl hJ :=
      fineCellAvg_sub_integral_le hl hJ hI2_cont hL (fun x hx y hy => hI2_lip x y hx hy)
    have htri : |S3 - S0| ≤ |S3 - S2| + |S2 - S1| + |S1 - S0| := by
      have h1 : S3 - S0 = (S3 - S2) + (S2 - S1) + (S1 - S0) := by ring
      rw [h1]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith [htri, h32, h21, h10]
  refine ⟨6 * L_base, by positivity, fun {J} hJ h idx => ?_⟩
  have hFc := fullDressedBasis4_continuousOn hl idx.val
  constructor
  · have hc1 : ContinuousOn (fun p : Fin 3 → ℝ => fullDressedBasis4 lam idx.val (p 0) (p 1) (p 0) (p 2))
        (Set.pi Set.univ fun _ : Fin 3 => I) := by
      refine (hFc.comp (continuous_pi (f := fun p : Fin 3 → ℝ => ![p 0, p 1, p 0, p 2]) fun i : Fin 4 => by
        fin_cases i
        · exact continuous_apply 0
        · exact continuous_apply 1
        · exact continuous_apply 0
        · exact continuous_apply 2).continuousOn fun p hp i _ => by
        fin_cases i
        · exact hp 0 (Set.mem_univ _)
        · exact hp 1 (Set.mem_univ _)
        · exact hp 0 (Set.mem_univ _)
        · exact hp 2 (Set.mem_univ _)).congr fun p _ => by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    refine (hquad3 hJ (fun x y z => fullDressedBasis4 lam idx.val x y x z) (2 * L_base * ((h : ℝ) + 1) ^ 7)
      (by positivity) hc1 fun x y z x' y' z' hx hy hz hx' hy' hz' => ?_).trans_eq
      (by generalize ((h : ℝ) + 1) ^ 7 = hh; ring)
    have h1 := hF_lip idx ![x, y, x, z] ![x', y', x', z']
      (fun i => by fin_cases i <;> assumption)
      (fun i => by fin_cases i <;> assumption)
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1
    refine h1.trans ?_
    nlinarith [abs_nonneg (x - x'), abs_nonneg (y - y'), abs_nonneg (z - z'),
      show (0 : ℝ) ≤ L_base * ((h : ℝ) + 1) ^ 7 by positivity]
  · have hc2 : ContinuousOn (fun p : Fin 3 → ℝ => fullDressedBasis4 lam idx.val (p 0) (p 1) (p 2) (p 1))
        (Set.pi Set.univ fun _ : Fin 3 => I) := by
      refine (hFc.comp (continuous_pi (f := fun p : Fin 3 → ℝ => ![p 0, p 1, p 2, p 1]) fun i : Fin 4 => by
        fin_cases i
        · exact continuous_apply 0
        · exact continuous_apply 1
        · exact continuous_apply 2
        · exact continuous_apply 1).continuousOn fun p hp i _ => by
        fin_cases i
        · exact hp 0 (Set.mem_univ _)
        · exact hp 1 (Set.mem_univ _)
        · exact hp 2 (Set.mem_univ _)
        · exact hp 1 (Set.mem_univ _)).congr fun p _ => by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    refine (hquad3 hJ (fun x y z => fullDressedBasis4 lam idx.val x y z y) (2 * L_base * ((h : ℝ) + 1) ^ 7)
      (by positivity) hc2 fun x y z x' y' z' hx hy hz hx' hy' hz' => ?_).trans_eq
      (by generalize ((h : ℝ) + 1) ^ 7 = hh; ring)
    have h1 := hF_lip idx ![x, y, z, y] ![x', y', z', y']
      (fun i => by fin_cases i <;> assumption)
      (fun i => by fin_cases i <;> assumption)
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1
    refine h1.trans ?_
    nlinarith [abs_nonneg (x - x'), abs_nonneg (y - y'), abs_nonneg (z - z'),
      show (0 : ℝ) ≤ L_base * ((h : ℝ) + 1) ^ 7 by positivity]

/-- Helper: `hsNorm s v ≤ ∑ idx : HeadIdx4 h, stdWeight s idx.val * ‖v idx‖`. -/
theorem hsNorm_le_sum_weighted {s h : ℕ} (v : HeadIdx4 h → ℂ) :
    hsNorm s v ≤ ∑ idx : HeadIdx4 h, stdWeight s idx.val * ‖v idx‖ := by
  unfold hsNorm hsNormSq
  have hnn : 0 ≤ ∑ idx : HeadIdx4 h, stdWeight s idx.val * ‖v idx‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (stdWeight_pos s _).le (norm_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨hnn, ?_⟩
  have hsq : ∀ (S : Finset (HeadIdx4 h)) (f : HeadIdx4 h → ℝ), (∀ x ∈ S, 0 ≤ f x) →
      (∑ x ∈ S, (f x) ^ 2) ≤ (∑ x ∈ S, f x) ^ 2 := by
    intro S f hf
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hfs : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
      have hih := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
      nlinarith
  have h1 := hsq Finset.univ (fun idx => stdWeight s idx.val * ‖v idx‖)
    (fun idx _ => mul_nonneg (stdWeight_pos s idx.val).le (norm_nonneg _))
  refine (le_of_eq ?_).trans h1
  refine Finset.sum_congr rfl fun idx _ => by ring

/-- Helper: `chebToQHCoeff hl n q = 0` whenever `n < q`. -/
theorem chebToQHCoeff_eq_zero_of_lt {lam : ℝ} (hl : 0 < lam) {n q : ℕ} (h : n < q) :
    chebToQHCoeff hl n q = 0 := by
  have hdegT : ∀ m : ℕ, (Polynomial.Chebyshev.T ℝ (m : ℤ)).natDegree ≤ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp [Polynomial.Chebyshev.T_zero]
      | 1 => simp [Polynomial.Chebyshev.T_one]
      | j + 2 =>
        have hrec : Polynomial.Chebyshev.T ℝ ((j + 2 : ℕ) : ℤ) =
            2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((j + 1 : ℕ) : ℤ) -
              Polynomial.Chebyshev.T ℝ (j : ℤ) := by
          have ht := Polynomial.Chebyshev.T_add_two ℝ (j : ℤ); push_cast at ht ⊢
          simpa only [add_assoc] using ht
        rw [hrec]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ((ih j (by omega)).trans (by omega)))
        refine Polynomial.natDegree_mul_le.trans ?_
        have h2x : (2 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
          refine Polynomial.natDegree_mul_le.trans ?_
          rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, Polynomial.natDegree_C, Polynomial.natDegree_X]
        have hj1 := ih (j + 1) (by omega); omega
  let P : Polynomial ℝ := (Polynomial.Chebyshev.T ℝ (n : ℤ)).comp (Polynomial.C (bohrRawRadius lam)⁻¹ * Polynomial.X)
  have hdeg : P.natDegree < q := by
    have h1 : P.natDegree ≤ (Polynomial.Chebyshev.T ℝ (n : ℤ)).natDegree *
        (Polynomial.C (bohrRawRadius lam)⁻¹ * Polynomial.X).natDegree := Polynomial.natDegree_comp_le
    have h2 : (Polynomial.C (bohrRawRadius lam)⁻¹ * Polynomial.X).natDegree ≤ 1 := by
      refine Polynomial.natDegree_mul_le.trans ?_; rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
    have h3 : (Polynomial.Chebyshev.T ℝ (n : ℤ)).natDegree ≤ n := hdegT n
    exact lt_of_le_of_lt (h1.trans (by nlinarith)) h
  have h0 := integral_poly_mul_orthoQHermite_eq_zero_of_natDegree_lt hl q P hdeg
  unfold chebToQHCoeff
  convert h0 using 2
  funext y
  dsimp only [P]
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, div_eq_inv_mul]

/-- **Zero-`h`-Loss `H^s` Bound for 4D `wtPM_pos`-Dressed Array `Δ : (Fin 4 → Fin J₀) → ℂ`:**
for any `Δ : (Fin 4 → Fin J₀) → ℂ`,
`hsNorm s (fun idx => ∑ u₀..u₃, F_idx(a₀..a₃) * ∏ wtPM_pos(u_i) * Δ(α₀..α₃))
  ≤ C_s * (θ^{-4(s+2)} + (h+1)^{4s+18} * d_fine) * projEntryNorm Δ`. -/
theorem pm_pos_4d_dressed_hs_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_s : ℝ, 0 < C_s ∧ ∀ {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 → ∀ (h : ℕ) (Δ : (Fin 4 → Fin J₀) → ℂ),
        hsNorm s (fun idx : HeadIdx4 h =>
          ∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
            (fullDressedBasis4 lam idx.val (newCellRep hl hJ u₀.2) (newCellRep hl hJ u₁.2)
              (newCellRep hl hJ u₂.2) (newCellRep hl hJ u₃.2) : ℂ) *
            ((wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ *
              wtPM_pos hl hJ₀ hJ τ b u₂ * wtPM_pos hl hJ₀ hJ τ b u₃ : ℝ) : ℂ) *
            Δ ![u₀.1, u₁.1, u₂.1, u₃.1]) ≤
          C_s * ((τ * b) ^ (-(4 * (s + 2) : ℤ)) + ((h : ℝ) + 1) ^ (4 * s + 18) * coarseMeshDiam hl hJ) *
            projEntryNorm Δ := by
  let R : ℝ := chebR lam
  have hR : 1 < R := chebR_gt_one hl
  let cG4 := nativeG4_chebRep hl
  have hcG4_nn : 0 ≤ cG4.norm := cG4.norm_nonneg (by linarith)
  obtain ⟨C_1, hC1_pos, hpm1⟩ := pmCellCoeff_weighted_l1_le hl s
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let C_f : ℝ := qHermiteConst lam * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹
  have hCf_pos : 0 < C_f := by dsimp only [C_f]; positivity
  -- Summability of Chebyshev-weighted polynomial factors of `cG4`:
  have hsum_G4 : ∀ (p : ℕ), Summable (fun ns : Fin 4 → ℕ =>
      |cG4.coeff ns| * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ p) := fun p => by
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
    refine (cG4.summable_weighted.mul_left ((R * K_p) ^ 4)).of_nonneg_of_le (fun _ => by positivity) fun ns => ?_
    have hprod : (∏ i : Fin 4, ((ns i : ℝ) + 1) ^ p) ≤ (R * K_p) ^ 4 * R ^ (∑ i : Fin 4, ns i) := by
      calc ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ p
          ≤ ∏ i : Fin 4, (R * K_p * R ^ (ns i)) := Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => hpow_le (ns i)
        _ = (R * K_p) ^ 4 * R ^ (∑ i : Fin 4, ns i) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_pow_eq_pow_sum]
    calc |cG4.coeff ns| * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ p
        ≤ |cG4.coeff ns| * ((R * K_p) ^ 4 * R ^ (∑ i : Fin 4, ns i)) := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
      _ = (R * K_p) ^ 4 * (|cG4.coeff ns| * R ^ (∑ i : Fin 4, ns i)) := by ring
  let S_slow : ℝ := ∑' ns : Fin 4 → ℕ, |cG4.coeff ns| * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ (s + 3)
  let S_fast : ℝ := ∑' ns : Fin 4 → ℕ, |cG4.coeff ns| * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 6
  have hS_slow_nn : 0 ≤ S_slow := tsum_nonneg fun _ => by positivity
  have hS_fast_nn : 0 ≤ S_fast := tsum_nonneg fun _ => by positivity
  let M_1 : ℝ := (qHermiteConst lam) ^ 2
  let C_s : ℝ := C_1 ^ 4 * S_slow + 4 * C_f * (M_1 + 1) ^ 3 * S_fast + 1
  refine ⟨C_s, by dsimp only [C_s]; positivity, fun {J₀ J} hJ₀ hJ {τ b} hτ hb hθ1 h Δ => ?_⟩
  have hτ0 : 0 ≤ τ := by linarith
  have hJ₀pos : (0 : ℝ) < J₀ := Nat.cast_pos.mpr hJ₀
  have hJ₀_le1 : (J₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hJ₀)
  -- For fixed `idx`, expand `G₄` in `ChebRep` + `chebToQHCoeff` to factor the 4 fine-cell sums `a₀..a₃`!
  let T_act (α : Fin J₀) (r m : ℕ) : ℝ :=
    ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
      orthoQHermite lam r (newCellRep hl hJ a) * orthoQHermite lam m (newCellRep hl hJ a)
  let T_mod (α : Fin J₀) (r m : ℕ) : ℝ := pmCellCoeff hl hJ₀ τ b α r m
  have hT_act_bd : ∀ (α : Fin J₀) (r m : ℕ),
      |T_act α r m| ≤ M_1 * ((r : ℝ) + 1) * ((m : ℝ) + 1) * (J₀ : ℝ)⁻¹ := fun α r m => by
    dsimp only [T_act, M_1]
    have hsum_wt : (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a)) ≤ (J₀ : ℝ)⁻¹ :=
      wtPM_pos_sum_new_le hl hJ₀ hJ hτ0 hb α
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : Fin J, |wtPM_pos hl hJ₀ hJ τ b (α, a) *
          orthoQHermite lam r (newCellRep hl hJ a) * orthoQHermite lam m (newCellRep hl hJ a)|
        ≤ ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
            ((qHermiteConst lam * ((r : ℝ) + 1)) * (qHermiteConst lam * ((m : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb (α, a)), mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (orthoQHermite_abs_le hl r (newCellRep_mem hl hJ a))
              (orthoQHermite_abs_le hl m (newCellRep_mem hl hJ a)) (abs_nonneg _) (by positivity))
            (wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb (α, a))
      _ = (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a)) *
            ((qHermiteConst lam * ((r : ℝ) + 1)) * (qHermiteConst lam * ((m : ℝ) + 1))) := (Finset.sum_mul _ _ _).symm
      _ ≤ (J₀ : ℝ)⁻¹ * ((qHermiteConst lam * ((r : ℝ) + 1)) * (qHermiteConst lam * ((m : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hsum_wt (by positivity)
      _ = (qHermiteConst lam) ^ 2 * ((r : ℝ) + 1) * ((m : ℝ) + 1) * (J₀ : ℝ)⁻¹ := by ring
  have hT_mod_bd' : ∀ (α : Fin J₀) (r m : ℕ),
      |T_mod α r m| ≤ M_1 * ((r : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ := fun α r m => by
    dsimp only [T_mod, pmCellCoeff, M_1]
    have havg : ∀ k : ℕ, |cellProbAvg hl hJ₀ α (orthoQHermite lam k)| ≤ qHermiteConst lam * ((k : ℝ) + 1) :=
      fun k => cellProbAvg_abs_le hl hJ₀ α (by positivity) (orthoQHermite_continuous lam k).aestronglyMeasurable
        fun x hx => orthoQHermite_abs_le hl k (coarseCellSet_subset_Icc hl hJ₀ α hx)
    have hpm_le1 : ∀ k : ℕ, |poissonMehlerEigen τ b k - Real.exp (-τ)| ≤ 1 := fun k => by
      have h1 : poissonMehlerEigen τ b k - Real.exp (-τ) =
          ∑' j : ℕ, poissonWeight τ (j + 1) * Real.exp (-((j + 1 : ℕ) : ℝ) * b * (k : ℝ)) := by
        have hs : Summable (fun j : ℕ => poissonWeight τ j * Real.exp (-(j : ℝ) * b * (k : ℝ))) :=
          (poissonWeight_summable τ).of_nonneg_of_le (fun _ => mul_nonneg (poissonWeight_nonneg hτ0 _) (Real.exp_pos _).le)
            (fun j => mul_le_of_le_one_right (poissonWeight_nonneg hτ0 _)
              (Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ (j : ℝ) * b * (k : ℝ) by positivity])))
        unfold poissonMehlerEigen; rw [hs.tsum_eq_zero_add]
        simp only [poissonWeight, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
          Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, add_sub_cancel_left]
      rw [h1]
      have hnn : 0 ≤ ∑' j : ℕ, poissonWeight τ (j + 1) * Real.exp (-((j + 1 : ℕ) : ℝ) * b * (k : ℝ)) :=
        tsum_nonneg fun j => mul_nonneg (poissonWeight_nonneg hτ0 _) (Real.exp_pos _).le
      rw [abs_of_nonneg hnn]
      have hhs : Summable (fun j : ℕ => poissonWeight τ (j + 1) * Real.exp (-((j + 1 : ℕ) : ℝ) * b * (k : ℝ))) :=
        ((poissonWeight_summable τ).comp_injective Nat.succ_injective).of_nonneg_of_le
          (fun _ => mul_nonneg (poissonWeight_nonneg hτ0 _) (Real.exp_pos _).le)
          (fun j => mul_le_of_le_one_right (poissonWeight_nonneg hτ0 _)
            (Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * b * (k : ℝ) by positivity])))
      refine (hhs.tsum_le_tsum (fun j => mul_le_of_le_one_right (poissonWeight_nonneg hτ0 _)
        (Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * b * (k : ℝ) by positivity])))
        ((poissonWeight_summable τ).comp_injective Nat.succ_injective)).trans ?_
      have htot := (poissonWeight_summable τ).tsum_eq_zero_add
      rw [poissonWeight_tsum] at htot; linarith [poissonWeight_nonneg hτ0 0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range (r + m + 1),
          |tripleQH hl r m k * (poissonMehlerEigen τ b k - Real.exp (-τ)) * (J₀ : ℝ)⁻¹ *
            cellProbAvg hl hJ₀ α (orthoQHermite lam k)|
        ≤ ∑ _k ∈ Finset.range (r + m + 1),
            ((qHermiteConst lam) ^ 2 * ((r : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) * (J₀ : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hJ₀pos)]
          have hkle : ((k : ℝ) + 1) ≤ ((r : ℝ) + 1) * ((m : ℝ) + 1) := by
            have h1 : k ≤ r + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have h2 : (k : ℝ) ≤ (r : ℝ) + (m : ℝ) := by exact_mod_cast h1
            nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) m]
          calc |tripleQH hl r m k| * |poissonMehlerEigen τ b k - Real.exp (-τ)| * (J₀ : ℝ)⁻¹ *
                  |cellProbAvg hl hJ₀ α (orthoQHermite lam k)|
              ≤ (qHermiteConst lam * ((r : ℝ) + 1)) * 1 * (J₀ : ℝ)⁻¹ *
                  (qHermiteConst lam * (((r : ℝ) + 1) * ((m : ℝ) + 1))) :=
                mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul (tripleQH_abs_le hl r m k) (hpm_le1 k) (abs_nonneg _) (by positivity)) (by positivity))
                  ((havg k).trans (mul_le_mul_of_nonneg_left hkle hBq.le)) (abs_nonneg _) (by positivity)
            _ = (qHermiteConst lam) ^ 2 * ((r : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) * (J₀ : ℝ)⁻¹ := by ring
      _ = ((r + m + 1 : ℕ) : ℝ) * ((qHermiteConst lam) ^ 2 * ((r : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) * (J₀ : ℝ)⁻¹) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (((r : ℝ) + 1) * ((m : ℝ) + 1)) * ((qHermiteConst lam) ^ 2 * ((r : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) * (J₀ : ℝ)⁻¹) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) m]
      _ = (qHermiteConst lam) ^ 2 * ((r : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ := by ring
  -- Expand the 4D sum for each `idx` as a `tsum` over `ns : Fin 4 → ℕ`!
  let F_act (idx : HeadIdx4 h) : ℂ :=
    ∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
      (fullDressedBasis4 lam idx.val (newCellRep hl hJ u₀.2) (newCellRep hl hJ u₁.2)
        (newCellRep hl hJ u₂.2) (newCellRep hl hJ u₃.2) : ℂ) *
      ((wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ *
        wtPM_pos hl hJ₀ hJ τ b u₂ * wtPM_pos hl hJ₀ hJ τ b u₃ : ℝ) : ℂ) *
      Δ ![u₀.1, u₁.1, u₂.1, u₃.1]
  -- Define the `pmCellCoeff`-approximated vector `F_mod`:
  let term_mod (idx : HeadIdx4 h) (ns : Fin 4 → ℕ) : ℂ :=
    (cG4.coeff ns : ℂ) * ∑ αs : Fin 4 → Fin J₀, Δ αs *
      ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_mod (αs i) r (idx.val i) : ℝ) : ℂ)
  let term_act (idx : HeadIdx4 h) (ns : Fin 4 → ℕ) : ℂ :=
    (cG4.coeff ns : ℂ) * ∑ αs : Fin 4 → Fin J₀, Δ αs *
      ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_act (αs i) r (idx.val i) : ℝ) : ℂ)
  have hmi_le : ∀ (idx : HeadIdx4 h) (i : Fin 4), ((idx.val i : ℝ) + 1) ≤ (h : ℝ) + 1 := fun idx i => by
    have h1 : idx.val i ≤ h :=
      (Finset.single_le_sum (f := fun t => idx.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property)
    exact_mod_cast Nat.add_le_add_right h1 1
  have hfac_act_bd : ∀ (idx : HeadIdx4 h) (α : Fin J₀) (n : ℕ) (i : Fin 4),
      |∑ r ∈ Finset.range (n + 1), chebToQHCoeff hl n r * T_act α r (idx.val i)| ≤
        M_1 * ((n : ℝ) + 1) ^ 2 * ((h : ℝ) + 1) * (J₀ : ℝ)⁻¹ := fun idx α n i => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r ∈ Finset.range (n + 1), |chebToQHCoeff hl n r * T_act α r (idx.val i)|
        ≤ ∑ _r ∈ Finset.range (n + 1), (M_1 * ((n : ℝ) + 1) * ((h : ℝ) + 1) * (J₀ : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [abs_mul]
          have hrle : ((r : ℝ) + 1) ≤ (n : ℝ) + 1 := by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); exact_mod_cast Nat.add_le_add_right this 1
          calc |chebToQHCoeff hl n r| * |T_act α r (idx.val i)|
              ≤ 1 * (M_1 * ((r : ℝ) + 1) * ((idx.val i : ℝ) + 1) * (J₀ : ℝ)⁻¹) :=
                mul_le_mul (chebToQHCoeff_abs_le_one hl n r) (hT_act_bd α r (idx.val i)) (abs_nonneg _) zero_le_one
            _ ≤ M_1 * ((n : ℝ) + 1) * ((h : ℝ) + 1) * (J₀ : ℝ)⁻¹ := by
                have hmi := hmi_le idx i; rw [one_mul]; gcongr
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  have hfac_mod_bd : ∀ (idx : HeadIdx4 h) (α : Fin J₀) (n : ℕ) (i : Fin 4),
      |∑ r ∈ Finset.range (n + 1), chebToQHCoeff hl n r * T_mod α r (idx.val i)| ≤
        M_1 * ((n : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ := fun idx α n i => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r ∈ Finset.range (n + 1), |chebToQHCoeff hl n r * T_mod α r (idx.val i)|
        ≤ ∑ _r ∈ Finset.range (n + 1), (M_1 * ((n : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [abs_mul]
          have hrle : ((r : ℝ) + 1) ≤ (n : ℝ) + 1 := by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); exact_mod_cast Nat.add_le_add_right this 1
          calc |chebToQHCoeff hl n r| * |T_mod α r (idx.val i)|
              ≤ 1 * (M_1 * ((r : ℝ) + 1) ^ 3 * ((idx.val i : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) :=
                mul_le_mul (chebToQHCoeff_abs_le_one hl n r) (hT_mod_bd' α r (idx.val i)) (abs_nonneg _) zero_le_one
            _ ≤ M_1 * ((n : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ := by
                have hmi := hmi_le idx i; rw [one_mul]; gcongr
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  have hfac_diff_bd : ∀ (idx : HeadIdx4 h) (α : Fin J₀) (n : ℕ) (i : Fin 4),
      |(∑ r ∈ Finset.range (n + 1), chebToQHCoeff hl n r * T_act α r (idx.val i)) -
        (∑ r ∈ Finset.range (n + 1), chebToQHCoeff hl n r * T_mod α r (idx.val i))| ≤
        C_f * ((n : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ := fun idx α n i => by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r ∈ Finset.range (n + 1), |chebToQHCoeff hl n r * T_act α r (idx.val i) - chebToQHCoeff hl n r * T_mod α r (idx.val i)|
        ≤ ∑ _r ∈ Finset.range (n + 1), (C_f * ((n : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [← mul_sub, abs_mul]
          have hrle : ((r : ℝ) + 1) ≤ (n : ℝ) + 1 := by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); exact_mod_cast Nat.add_le_add_right this 1
          have hd := sum_wtPM_pos_mul_e_mul_e_sub_pmCellCoeff_le hl hJ₀ hJ hτ0 hb α r (idx.val i)
          calc |chebToQHCoeff hl n r| * |T_act α r (idx.val i) - T_mod α r (idx.val i)|
              ≤ 1 * (C_f * ((r : ℝ) + 1) ^ 5 * ((idx.val i : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) :=
                mul_le_mul (chebToQHCoeff_abs_le_one hl n r) hd (abs_nonneg _) zero_le_one
            _ ≤ C_f * ((n : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ := by
                have hmi := hmi_le idx i; have hdn := coarseMeshDiam_nonneg hl hJ; rw [one_mul]; gcongr
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  have hF_act_eq : ∀ idx : HeadIdx4 h, F_act idx = ∑' ns : Fin 4 → ℕ, term_act idx ns := fun idx => by
    -- Expand `G₄` at each `(u₀..u₃)` via `cG4.eq_eval`, pull out `tsum`, and factor `a₀..a₃`!
    have hsum_u : ∀ (u₀ u₁ u₂ u₃ : Fin J₀ × Fin J), Summable (fun ns : Fin 4 → ℕ =>
        (cG4.coeff ns : ℂ) *
        (∏ i : Fin 4, (((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2) / bohrRawRadius lam) *
          orthoQHermite lam (idx.val i) (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2)) *
          wtPM_pos hl hJ₀ hJ τ b (![u₀, u₁, u₂, u₃] i) : ℝ) : ℂ)) * Δ ![u₀.1, u₁.1, u₂.1, u₃.1]) := fun u₀ u₁ u₂ u₃ => by
      let C_u : ℝ := (qHermiteConst lam * ((h : ℝ) + 1)) ^ 4 * ‖Δ ![u₀.1, u₁.1, u₂.1, u₃.1]‖
      refine (cG4.summable_weighted.mul_right C_u).of_norm_bounded fun ns => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
      have hprod : (∏ i : Fin 4, ‖(((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2) / bohrRawRadius lam) *
            orthoQHermite lam (idx.val i) (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2)) *
            wtPM_pos hl hJ₀ hJ τ b (![u₀, u₁, u₂, u₃] i) : ℝ) : ℂ)‖) ≤ (qHermiteConst lam * ((h : ℝ) + 1)) ^ 4 := by
        calc ∏ i : Fin 4, _ ≤ ∏ _i : Fin 4, (qHermiteConst lam * ((h : ℝ) + 1)) := by
              refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
              rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
              have hT1 : |(Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2) / bohrRawRadius lam)| ≤ 1 :=
                abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact newCellRep_mem hl hJ _)
              have he1 : |orthoQHermite lam (idx.val i) (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2))| ≤
                  qHermiteConst lam * ((h : ℝ) + 1) :=
                (orthoQHermite_abs_le hl (idx.val i) (newCellRep_mem hl hJ _)).trans
                  (mul_le_mul_of_nonneg_left (hmi_le idx i) hBq.le)
              have hw1 : |wtPM_pos hl hJ₀ hJ τ b (![u₀, u₁, u₂, u₃] i)| ≤ 1 := by
                rw [abs_of_nonneg (wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb _)]
                have hle := wtPM_pos_le_one hl hJ₀ hJ hτ0 hb (![u₀, u₁, u₂, u₃] i)
                exact hle
              calc _ ≤ 1 * (qHermiteConst lam * ((h : ℝ) + 1)) * 1 :=
                    mul_le_mul (mul_le_mul hT1 he1 (abs_nonneg _) zero_le_one) hw1 (abs_nonneg _) (by positivity)
                _ = qHermiteConst lam * ((h : ℝ) + 1) := by ring
          _ = (qHermiteConst lam * ((h : ℝ) + 1)) ^ 4 := by simp
      calc |cG4.coeff ns| * (∏ i : Fin 4, _) * ‖Δ ![u₀.1, u₁.1, u₂.1, u₃.1]‖
          ≤ (|cG4.coeff ns| * R ^ (∑ i : Fin 4, ns i)) * ((qHermiteConst lam * ((h : ℝ) + 1)) ^ 4 * ‖Δ ![u₀.1, u₁.1, u₂.1, u₃.1]‖) := by
            have h1 : |cG4.coeff ns| ≤ |cG4.coeff ns| * R ^ (∑ i : Fin 4, ns i) := le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR.le)
            rw [mul_assoc]
            exact mul_le_mul h1 (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)) (by positivity) (by positivity)
        _ = _ := rfl
    have heq_u : ∀ u₀ u₁ u₂ u₃ : Fin J₀ × Fin J,
        (fullDressedBasis4 lam idx.val (newCellRep hl hJ u₀.2) (newCellRep hl hJ u₁.2)
          (newCellRep hl hJ u₂.2) (newCellRep hl hJ u₃.2) : ℂ) *
        ((wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ *
          wtPM_pos hl hJ₀ hJ τ b u₂ * wtPM_pos hl hJ₀ hJ τ b u₃ : ℝ) : ℂ) *
        Δ ![u₀.1, u₁.1, u₂.1, u₃.1] =
        ∑' ns : Fin 4 → ℕ, (cG4.coeff ns : ℂ) *
          (∏ i : Fin 4, (((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2) / bohrRawRadius lam) *
            orthoQHermite lam (idx.val i) (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2)) *
            wtPM_pos hl hJ₀ hJ τ b (![u₀, u₁, u₂, u₃] i) : ℝ) : ℂ)) * Δ ![u₀.1, u₁.1, u₂.1, u₃.1] := fun u₀ u₁ u₂ u₃ => by
      have hg4 := cG4.eq_eval ![newCellRep hl hJ u₀.2, newCellRep hl hJ u₁.2, newCellRep hl hJ u₂.2, newCellRep hl hJ u₃.2]
        (fun i => by fin_cases i <;> exact newCellRep_mem hl hJ _)
      dsimp only [cG4] at hg4
      have hG4_cast : ((nativeGKernel lam (newCellRep hl hJ u₀.2) (newCellRep hl hJ u₁.2) *
            nativeGKernel lam (newCellRep hl hJ u₁.2) (newCellRep hl hJ u₂.2) *
            nativeGKernel lam (newCellRep hl hJ u₂.2) (newCellRep hl hJ u₃.2) *
            nativeGKernel lam (newCellRep hl hJ u₃.2) (newCellRep hl hJ u₀.2) : ℝ) : ℂ) =
          ∑' ns : Fin 4 → ℕ, (cG4.coeff ns : ℂ) *
            ∏ i : Fin 4, (((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval
              (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2) / bohrRawRadius lam) : ℝ) : ℂ) := by
        have hG4_real : nativeGKernel lam (newCellRep hl hJ u₀.2) (newCellRep hl hJ u₁.2) *
              nativeGKernel lam (newCellRep hl hJ u₁.2) (newCellRep hl hJ u₂.2) *
              nativeGKernel lam (newCellRep hl hJ u₂.2) (newCellRep hl hJ u₃.2) *
              nativeGKernel lam (newCellRep hl hJ u₃.2) (newCellRep hl hJ u₀.2) =
            ∑' ns : Fin 4 → ℕ, cG4.coeff ns * ∏ i : Fin 4, (Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval
              (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2) / bohrRawRadius lam) := by
          simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons] using hg4.trans (tsum_congr fun ns => by congr 1)
        rw [hG4_real, Complex.ofReal_tsum]
        refine tsum_congr fun ns => by rw [Complex.ofReal_mul, Complex.ofReal_prod]
      unfold fullDressedBasis4 orthoBasis4
      rw [Complex.ofReal_mul, hG4_cast, ← tsum_mul_right, ← tsum_mul_right, ← tsum_mul_right]
      refine tsum_congr fun ns => ?_
      simp only [Fin.prod_univ_four, Complex.ofReal_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring
    dsimp only [F_act]
    simp_rw [heq_u]
    -- Collapse the 4 nested finite sums over `Fin J₀ × Fin J` into one `Fin 4 → Fin J₀ × Fin J` sum and swap with `tsum`!
    let eqv4 : (Fin 4 → Fin J₀ × Fin J) ≃
        (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) :=
      { toFun := fun f => (f 0, f 1, f 2, f 3),
        invFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2],
        left_inv := fun f => funext fun i => by fin_cases i <;> rfl,
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have h4sum : (∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
          ∑' ns : Fin 4 → ℕ, (cG4.coeff ns : ℂ) *
            (∏ i : Fin 4, (((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2) / bohrRawRadius lam) *
              orthoQHermite lam (idx.val i) (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2)) *
              wtPM_pos hl hJ₀ hJ τ b (![u₀, u₁, u₂, u₃] i) : ℝ) : ℂ)) * Δ ![u₀.1, u₁.1, u₂.1, u₃.1]) =
        ∑ us : Fin 4 → Fin J₀ × Fin J, ∑' ns : Fin 4 → ℕ, (cG4.coeff ns : ℂ) *
          (∏ i : Fin 4, (((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ (us i).2 / bohrRawRadius lam) *
            orthoQHermite lam (idx.val i) (newCellRep hl hJ (us i).2) *
            wtPM_pos hl hJ₀ hJ τ b (us i) : ℝ) : ℂ)) * Δ (fun i => (us i).1) := by
      symm
      rw [← eqv4.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u₀ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun u₃ _ => ?_
      refine tsum_congr fun ns => ?_
      have heq1 : (fun i : Fin 4 => (eqv4.symm (u₀, u₁, u₂, u₃) i).1) = ![u₀.1, u₁.1, u₂.1, u₃.1] := by
        funext i; fin_cases i <;> rfl
      rw [heq1]; rfl
    rw [h4sum, ← Summable.tsum_finsetSum (fun us _ => by
      have := hsum_u (us 0) (us 1) (us 2) (us 3)
      have heq1 : ![us 0, us 1, us 2, us 3] = us := by funext i; fin_cases i <;> rfl
      have heq2 : ![(us 0).1, (us 1).1, (us 2).1, (us 3).1] = fun i => (us i).1 := by funext i; fin_cases i <;> rfl
      simpa only [heq1, heq2] using this)]
    refine tsum_congr fun ns => ?_
    dsimp only [term_act]
    rw [Finset.mul_sum]
    -- Split `us : Fin 4 → Fin J₀ × Fin J` into `(αs : Fin 4 → Fin J₀, as : Fin 4 → Fin J)`!
    let eqvSplit : (Fin 4 → Fin J₀ × Fin J) ≃ (Fin 4 → Fin J₀) × (Fin 4 → Fin J) :=
      { toFun := fun f => (fun i => (f i).1, fun i => (f i).2),
        invFun := fun p i => (p.1 i, p.2 i),
        left_inv := fun f => funext fun _ => rfl,
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← eqvSplit.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun αs _ => ?_
    calc ∑ as : Fin 4 → Fin J, (cG4.coeff ns : ℂ) *
            (∏ i : Fin 4, (((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ (as i) / bohrRawRadius lam) *
              orthoQHermite lam (idx.val i) (newCellRep hl hJ (as i)) *
              wtPM_pos hl hJ₀ hJ τ b (αs i, as i) : ℝ) : ℂ)) * Δ αs
        = (cG4.coeff ns : ℂ) * (Δ αs * ∑ as : Fin 4 → Fin J,
            ∏ i : Fin 4, (((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ (as i) / bohrRawRadius lam) *
              orthoQHermite lam (idx.val i) (newCellRep hl hJ (as i)) *
              wtPM_pos hl hJ₀ hJ τ b (αs i, as i) : ℝ) : ℂ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun as _ => by ring
      _ = _ := by
          congr 1; congr 1
          rw [← Fintype.prod_sum (f := fun (i : Fin 4) (a : Fin J) =>
            (((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ a / bohrRawRadius lam) *
              orthoQHermite lam (idx.val i) (newCellRep hl hJ a) *
              wtPM_pos hl hJ₀ hJ τ b (αs i, a) : ℝ) : ℂ))]
          refine Finset.prod_congr rfl fun i _ => ?_
          have h1d : (∑ a : Fin J, ((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ a / bohrRawRadius lam) *
                orthoQHermite lam (idx.val i) (newCellRep hl hJ a) * wtPM_pos hl hJ₀ hJ τ b (αs i, a) : ℝ)) =
              ∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_act (αs i) r (idx.val i) := by
            have hch : ∀ a : Fin J, (Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ a / bohrRawRadius lam) *
                  orthoQHermite lam (idx.val i) (newCellRep hl hJ a) * wtPM_pos hl hJ₀ hJ τ b (αs i, a) =
                ∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r *
                  (wtPM_pos hl hJ₀ hJ τ b (αs i, a) * orthoQHermite lam r (newCellRep hl hJ a) *
                    orthoQHermite lam (idx.val i) (newCellRep hl hJ a)) := fun a => by
              rw [chebT_eq_sum_orthoQHermite hl (ns i) (newCellRep_mem hl hJ a), Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => by unfold chebToQHCoeff; ring
            simp_rw [hch]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => by dsimp only [T_act]; rw [Finset.mul_sum]
          rw [← Complex.ofReal_sum, h1d]
  -- Summability of `term_act` and `term_mod` for each `idx`:
  have hsum_act : ∀ idx : HeadIdx4 h, Summable (fun ns => ‖term_act idx ns‖) := fun idx => by
    refine ((hsum_G4 2).mul_right (projEntryNorm Δ * (M_1 * ((h : ℝ) + 1) * (J₀ : ℝ)⁻¹) ^ 4)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun ns => ?_
    dsimp only [term_act]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hα : ‖∑ αs : Fin 4 → Fin J₀, Δ αs *
          ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_act (αs i) r (idx.val i) : ℝ) : ℂ)‖ ≤
        projEntryNorm Δ * (M_1 * ((h : ℝ) + 1) * (J₀ : ℝ)⁻¹) ^ 4 * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ αs : Fin 4 → Fin J₀, ‖Δ αs *
              ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_act (αs i) r (idx.val i) : ℝ) : ℂ)‖
          ≤ ∑ αs : Fin 4 → Fin J₀, ‖Δ αs‖ * ((M_1 * ((h : ℝ) + 1) * (J₀ : ℝ)⁻¹) ^ 4 * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 2) := by
            refine Finset.sum_le_sum fun αs _ => ?_
            rw [norm_mul, norm_prod]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc ∏ i : Fin 4, ‖((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_act (αs i) r (idx.val i) : ℝ) : ℂ)‖
                ≤ ∏ i : Fin 4, (M_1 * ((ns i : ℝ) + 1) ^ 2 * ((h : ℝ) + 1) * (J₀ : ℝ)⁻¹) :=
                  Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => by
                    rw [Complex.norm_real, Real.norm_eq_abs]; exact hfac_act_bd idx (αs i) (ns i) i
              _ = (M_1 * ((h : ℝ) + 1) * (J₀ : ℝ)⁻¹) ^ 4 * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 2 := by
                  simp_rw [show ∀ x : ℝ, M_1 * x * ((h : ℝ) + 1) * (J₀ : ℝ)⁻¹ = (M_1 * ((h : ℝ) + 1) * (J₀ : ℝ)⁻¹) * x by intro _; ring]
                  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        _ = projEntryNorm Δ * (M_1 * ((h : ℝ) + 1) * (J₀ : ℝ)⁻¹) ^ 4 * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 2 := by
            rw [← Finset.sum_mul]; unfold projEntryNorm; ring
    exact (mul_le_mul_of_nonneg_left hα (abs_nonneg _)).trans_eq (by ring)
  have hsum_mod : ∀ idx : HeadIdx4 h, Summable (fun ns => ‖term_mod idx ns‖) := fun idx => by
    refine ((hsum_G4 4).mul_right (projEntryNorm Δ * (M_1 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) ^ 4)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun ns => ?_
    dsimp only [term_mod]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hα : ‖∑ αs : Fin 4 → Fin J₀, Δ αs *
          ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_mod (αs i) r (idx.val i) : ℝ) : ℂ)‖ ≤
        projEntryNorm Δ * (M_1 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) ^ 4 * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 4 := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ αs : Fin 4 → Fin J₀, ‖Δ αs *
              ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_mod (αs i) r (idx.val i) : ℝ) : ℂ)‖
          ≤ ∑ αs : Fin 4 → Fin J₀, ‖Δ αs‖ * ((M_1 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) ^ 4 * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 4) := by
            refine Finset.sum_le_sum fun αs _ => ?_
            rw [norm_mul, norm_prod]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc ∏ i : Fin 4, ‖((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_mod (αs i) r (idx.val i) : ℝ) : ℂ)‖
                ≤ ∏ i : Fin 4, (M_1 * ((ns i : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) :=
                  Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => by
                    rw [Complex.norm_real, Real.norm_eq_abs]; exact hfac_mod_bd idx (αs i) (ns i) i
              _ = (M_1 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) ^ 4 * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 4 := by
                  simp_rw [show ∀ x : ℝ, M_1 * x * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ = (M_1 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) * x by intro _; ring]
                  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        _ = projEntryNorm Δ * (M_1 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) ^ 4 * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 4 := by
            rw [← Finset.sum_mul]; unfold projEntryNorm; ring
    exact (mul_le_mul_of_nonneg_left hα (abs_nonneg _)).trans_eq (by ring)
  let F_mod (idx : HeadIdx4 h) : ℂ := ∑' ns : Fin 4 → ℕ, term_mod idx ns
  -- Bound 1: `hsNorm s F_mod ≤ C_1^4 * S_slow * θ^{-4(s+2)} * projEntryNorm Δ` (ZERO `h` loss!!).
  have hbd_mod : hsNorm s F_mod ≤ C_1 ^ 4 * S_slow * (τ * b) ^ (-(4 * (s + 2) : ℤ)) * projEntryNorm Δ := by
    refine (hsNorm_le_sum_weighted F_mod).trans ?_
    have hstep : (∑ idx : HeadIdx4 h, stdWeight s idx.val * ‖F_mod idx‖) ≤
        ∑ idx : HeadIdx4 h, ∑' ns : Fin 4 → ℕ, stdWeight s idx.val * ‖term_mod idx ns‖ := by
      refine Finset.sum_le_sum fun idx _ => ?_
      dsimp only [F_mod]; rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hsum_mod idx)) (stdWeight_pos s idx.val).le
    refine hstep.trans ?_
    rw [← Summable.tsum_finsetSum fun idx _ => (hsum_mod idx).mul_left (stdWeight s idx.val)]
    have hns_le : ∀ ns : Fin 4 → ℕ,
        (∑ idx : HeadIdx4 h, stdWeight s idx.val * ‖term_mod idx ns‖) ≤
          (C_1 ^ 4 * (τ * b) ^ (-(4 * (s + 2) : ℤ)) * projEntryNorm Δ) *
            (|cG4.coeff ns| * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ (s + 3)) := fun ns => by
      have hterm_le : ∀ idx : HeadIdx4 h, stdWeight s idx.val * ‖term_mod idx ns‖ ≤
          |cG4.coeff ns| * ∑ αs : Fin 4 → Fin J₀, ‖Δ αs‖ *
            ∏ i : Fin 4, (((idx.val i : ℝ) + 1) ^ s *
              ∑ r ∈ Finset.range (ns i + 1), |T_mod (αs i) r (idx.val i)|) := fun idx => by
        dsimp only [term_mod]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : ‖∑ αs : Fin 4 → Fin J₀, Δ αs *
              ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_mod (αs i) r (idx.val i) : ℝ) : ℂ)‖ ≤
            ∑ αs : Fin 4 → Fin J₀, ‖Δ αs‖ *
              ∏ i : Fin 4, (∑ r ∈ Finset.range (ns i + 1), |T_mod (αs i) r (idx.val i)|) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun αs _ => ?_)
          rw [norm_mul, norm_prod]
          refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_) (norm_nonneg _)
          rw [Complex.norm_real, Real.norm_eq_abs]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (chebToQHCoeff_abs_le_one hl (ns i) r)
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (stdWeight_pos s idx.val).le).trans_eq ?_
        rw [mul_left_comm, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun αs _ => by
          unfold stdWeight; rw [mul_left_comm, ← Finset.prod_mul_distrib]
      refine (Finset.sum_le_sum fun idx _ => hterm_le idx).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hα_le : ∀ αs : Fin 4 → Fin J₀,
          (∑ idx : HeadIdx4 h, ∏ i : Fin 4, (((idx.val i : ℝ) + 1) ^ s *
              ∑ r ∈ Finset.range (ns i + 1), |T_mod (αs i) r (idx.val i)|)) ≤
            C_1 ^ 4 * (τ * b) ^ (-(4 * (s + 2) : ℤ)) * (∏ i : Fin 4, ((ns i : ℝ) + 1) ^ (s + 3)) := fun αs => by
        let emb : HeadIdx4 h ↪ (Fin 4 → Fin (h + 1)) :=
          ⟨fun idx i => ⟨idx.val i, Nat.lt_succ_of_le
            ((Finset.single_le_sum (f := fun t => idx.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
              (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property))⟩,
           fun a b hab => Subtype.ext (funext fun i => congrArg Fin.val (congrFun hab i))⟩
        have hsub : (∑ idx : HeadIdx4 h, ∏ i : Fin 4, (((idx.val i : ℝ) + 1) ^ s *
              ∑ r ∈ Finset.range (ns i + 1), |T_mod (αs i) r (idx.val i)|)) ≤
            ∑ ms : Fin 4 → Fin (h + 1), ∏ i : Fin 4, (((ms i : ℝ) + 1) ^ s *
              ∑ r ∈ Finset.range (ns i + 1), |T_mod (αs i) r (ms i).val|) := by
          have hImg : (∑ idx : HeadIdx4 h, ∏ i : Fin 4, (((idx.val i : ℝ) + 1) ^ s *
                ∑ r ∈ Finset.range (ns i + 1), |T_mod (αs i) r (idx.val i)|)) =
              ∑ ms ∈ Finset.univ.image emb, ∏ i : Fin 4, (((ms i : ℝ) + 1) ^ s *
                ∑ r ∈ Finset.range (ns i + 1), |T_mod (αs i) r (ms i).val|) :=
            (Finset.sum_image (f := fun ms : Fin 4 → Fin (h + 1) => ∏ i : Fin 4, (((ms i : ℝ) + 1) ^ s *
              ∑ r ∈ Finset.range (ns i + 1), |T_mod (αs i) r (ms i).val|))
              fun _ _ _ _ h' => emb.injective h').symm
          rw [hImg]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity
        refine hsub.trans ?_
        rw [← Fintype.prod_sum (f := fun (i : Fin 4) (m : Fin (h + 1)) =>
          ((m.val : ℝ) + 1) ^ s * ∑ r ∈ Finset.range (ns i + 1), |T_mod (αs i) r m.val|)]
        have h1d_s : ∀ i : Fin 4,
            (∑ m : Fin (h + 1), ((m.val : ℝ) + 1) ^ s * ∑ r ∈ Finset.range (ns i + 1), |T_mod (αs i) r m.val|) ≤
              C_1 * ((ns i : ℝ) + 1) ^ (s + 3) * (τ * b) ^ (-(s + 2 : ℤ)) := fun i => by
          rw [Fin.sum_univ_eq_sum_range (fun m => ((m : ℝ) + 1) ^ s * ∑ r ∈ Finset.range (ns i + 1), |T_mod (αs i) r m|)]
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          calc ∑ r ∈ Finset.range (ns i + 1), ∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |T_mod (αs i) r m|
              ≤ ∑ r ∈ Finset.range (ns i + 1), (C_1 * ((r : ℝ) + 1) ^ (s + 2) * (τ * b) ^ (-(s + 2 : ℤ)) * (J₀ : ℝ)⁻¹) :=
                Finset.sum_le_sum fun r _ => hpm1 hJ₀ hτ hb hθ1 h (αs i) r
            _ ≤ ∑ _r ∈ Finset.range (ns i + 1), (C_1 * ((ns i : ℝ) + 1) ^ (s + 2) * (τ * b) ^ (-(s + 2 : ℤ))) := by
                refine Finset.sum_le_sum fun r hr => ?_
                have hrle : ((r : ℝ) + 1) ≤ (ns i : ℝ) + 1 := by
                  have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); exact_mod_cast Nat.add_le_add_right this 1
                refine (mul_le_of_le_one_right (by positivity) hJ₀_le1).trans ?_
                gcongr
            _ = C_1 * ((ns i : ℝ) + 1) ^ (s + 3) * (τ * b) ^ (-(s + 2 : ℤ)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
                  show s + 3 = (s + 2) + 1 by omega, pow_succ]; ring
        calc ∏ i : Fin 4, _ ≤ ∏ i : Fin 4, (C_1 * ((ns i : ℝ) + 1) ^ (s + 3) * (τ * b) ^ (-(s + 2 : ℤ))) :=
              Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun i _ => h1d_s i
          _ = C_1 ^ 4 * (τ * b) ^ (-(4 * (s + 2) : ℤ)) * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ (s + 3) := by
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
                Finset.card_fin, ← zpow_natCast ((τ * b) ^ _), ← _root_.zpow_mul]
              have hexp : -(s + 2 : ℤ) * (4 : ℕ) = -(4 * (s + 2) : ℤ) := by omega
              rw [hexp]; ring
      calc |cG4.coeff ns| * ∑ αs : Fin 4 → Fin J₀, ∑ idx : HeadIdx4 h,
              ‖Δ αs‖ * ∏ i : Fin 4, (((idx.val i : ℝ) + 1) ^ s * ∑ r ∈ Finset.range (ns i + 1), |T_mod (αs i) r (idx.val i)|)
          = |cG4.coeff ns| * ∑ αs : Fin 4 → Fin J₀, ‖Δ αs‖ *
              ∑ idx : HeadIdx4 h, ∏ i : Fin 4, (((idx.val i : ℝ) + 1) ^ s * ∑ r ∈ Finset.range (ns i + 1), |T_mod (αs i) r (idx.val i)|) := by
            congr 1; refine Finset.sum_congr rfl fun αs _ => (Finset.mul_sum _ _ _).symm
        _ ≤ |cG4.coeff ns| * ∑ αs : Fin 4 → Fin J₀, ‖Δ αs‖ *
              (C_1 ^ 4 * (τ * b) ^ (-(4 * (s + 2) : ℤ)) * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ (s + 3)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun αs _ => mul_le_mul_of_nonneg_left (hα_le αs) (norm_nonneg _)) (abs_nonneg _)
        _ = (C_1 ^ 4 * (τ * b) ^ (-(4 * (s + 2) : ℤ)) * projEntryNorm Δ) *
              (|cG4.coeff ns| * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ (s + 3)) := by
            rw [← Finset.sum_mul]; unfold projEntryNorm; ring
    refine (Summable.tsum_le_tsum hns_le
      (summable_sum fun idx _ => (hsum_mod idx).mul_left (stdWeight s idx.val))
      ((hsum_G4 (s + 3)).mul_left _)).trans ?_
    rw [tsum_mul_left]; dsimp only [S_slow]; ring_nf; exact le_rfl
  -- Bound 2: `hsNorm s (F_act - F_mod) ≤ 4 * C_f * (M_1 + 1)^3 * S_fast * (h+1)^{4s+18} * d_fine * projEntryNorm Δ`!
  have hbd_diff : hsNorm s (F_act - F_mod) ≤
      4 * C_f * (M_1 + 1) ^ 3 * S_fast * ((h : ℝ) + 1) ^ (4 * s + 18) * coarseMeshDiam hl hJ * projEntryNorm Δ := by
    refine (hsNorm_le_sum_weighted (F_act - F_mod)).trans ?_
    have hidx_le : ∀ idx : HeadIdx4 h,
        ‖F_act idx - F_mod idx‖ ≤
          4 * C_f * (M_1 + 1) ^ 3 * S_fast * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ * projEntryNorm Δ := fun idx => by
      rw [hF_act_eq idx]; dsimp only [F_mod]
      rw [← (hsum_act idx).of_norm.tsum_sub (hsum_mod idx).of_norm]
      have hterm_d : ∀ ns : Fin 4 → ℕ, ‖term_act idx ns - term_mod idx ns‖ ≤
          (4 * C_f * (M_1 + 1) ^ 3 * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ * projEntryNorm Δ) *
            (|cG4.coeff ns| * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 6) := fun ns => by
        dsimp only [term_act, term_mod]
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Finset.sum_sub_distrib]
        have hαd : ‖∑ αs : Fin 4 → Fin J₀,
              (Δ αs * ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_act (αs i) r (idx.val i) : ℝ) : ℂ) -
               Δ αs * ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_mod (αs i) r (idx.val i) : ℝ) : ℂ))‖ ≤
            (4 * C_f * (M_1 + 1) ^ 3 * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ * projEntryNorm Δ) *
              ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 6 := by
          refine (norm_sum_le _ _).trans ?_
          have h4tele : ∀ (a b : Fin 4 → ℝ),
              |∏ i : Fin 4, a i - ∏ i : Fin 4, b i| ≤
                |a 0 - b 0| * |a 1| * |a 2| * |a 3| + |b 0| * |a 1 - b 1| * |a 2| * |a 3| +
                |b 0| * |b 1| * |a 2 - b 2| * |a 3| + |b 0| * |b 1| * |b 2| * |a 3 - b 3| := fun a b => by
            have heq : ∏ i : Fin 4, a i - ∏ i : Fin 4, b i =
                (a 0 - b 0) * a 1 * a 2 * a 3 + b 0 * (a 1 - b 1) * a 2 * a 3 +
                b 0 * b 1 * (a 2 - b 2) * a 3 + b 0 * b 1 * b 2 * (a 3 - b 3) := by
              rw [Fin.prod_univ_four, Fin.prod_univ_four]; ring
            rw [heq]
            have htri4 : ∀ u0 u1 u2 u3 : ℝ, |u0 + u1 + u2 + u3| ≤ |u0| + |u1| + |u2| + |u3| := fun u0 u1 u2 u3 =>
              (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
            refine (htri4 _ _ _ _).trans_eq (by simp only [abs_mul])
          calc ∑ αs : Fin 4 → Fin J₀,
                ‖Δ αs * ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_act (αs i) r (idx.val i) : ℝ) : ℂ) -
                 Δ αs * ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_mod (αs i) r (idx.val i) : ℝ) : ℂ)‖
              ≤ ∑ αs : Fin 4 → Fin J₀, ‖Δ αs‖ *
                  ((4 * C_f * (M_1 + 1) ^ 3 * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ) *
                    ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 6) := by
                refine Finset.sum_le_sum fun αs _ => ?_
                rw [← mul_sub, norm_mul, ← Complex.ofReal_prod, ← Complex.ofReal_prod,
                  ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                let fa (i : Fin 4) := ∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_act (αs i) r (idx.val i)
                let fb (i : Fin 4) := ∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_mod (αs i) r (idx.val i)
                have h1h : (1 : ℝ) ≤ (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
                have hfa_le : ∀ i : Fin 4, |fa i| ≤ (M_1 + 1) * ((ns i : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2 := fun i => by
                  have h1 := hfac_act_bd idx (αs i) (ns i) i
                  have h1n : (1 : ℝ) ≤ (ns i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (ns i)]
                  calc |fa i| ≤ M_1 * ((ns i : ℝ) + 1) ^ 2 * ((h : ℝ) + 1) * (J₀ : ℝ)⁻¹ := h1
                    _ ≤ M_1 * ((ns i : ℝ) + 1) ^ 2 * ((h : ℝ) + 1) := mul_le_of_le_one_right (by positivity) hJ₀_le1
                    _ ≤ (M_1 + 1) * ((ns i : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2 := by
                        have hp1 : ((ns i : ℝ) + 1) ^ 2 ≤ ((ns i : ℝ) + 1) ^ 6 := pow_le_pow_right₀ h1n (by omega)
                        have hp2 : ((h : ℝ) + 1) ≤ ((h : ℝ) + 1) ^ 2 := by nlinarith
                        have hM : M_1 ≤ M_1 + 1 := by linarith
                        gcongr
                have hfb_le : ∀ i : Fin 4, |fb i| ≤ (M_1 + 1) * ((ns i : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2 := fun i => by
                  have h1 := hfac_mod_bd idx (αs i) (ns i) i
                  have h1n : (1 : ℝ) ≤ (ns i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (ns i)]
                  calc |fb i| ≤ M_1 * ((ns i : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ := h1
                    _ ≤ M_1 * ((ns i : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 2 := mul_le_of_le_one_right (by positivity) hJ₀_le1
                    _ ≤ (M_1 + 1) * ((ns i : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2 := by
                        have hp1 : ((ns i : ℝ) + 1) ^ 4 ≤ ((ns i : ℝ) + 1) ^ 6 := pow_le_pow_right₀ h1n (by omega)
                        have hM : M_1 ≤ M_1 + 1 := by linarith
                        gcongr
                have hfd_le : ∀ i : Fin 4, |fa i - fb i| ≤ C_f * ((ns i : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ := fun i =>
                  (hfac_diff_bd idx (αs i) (ns i) i).trans (mul_le_of_le_one_right (by have := coarseMeshDiam_nonneg hl hJ; positivity) hJ₀_le1)
                have hprod4 : ((ns 0 : ℝ) + 1) ^ 6 * ((ns 1 : ℝ) + 1) ^ 6 * ((ns 2 : ℝ) + 1) ^ 6 * ((ns 3 : ℝ) + 1) ^ 6 =
                    ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 6 := by rw [Fin.prod_univ_four]
                refine (h4tele fa fb).trans ?_
                have hdn := coarseMeshDiam_nonneg hl hJ
                have hM1_nn : 0 ≤ M_1 := by dsimp only [M_1]; positivity
                have hCf_nn : 0 ≤ C_f := hCf_pos.le
                have ht0 : |fa 0 - fb 0| * |fa 1| * |fa 2| * |fa 3| ≤
                    C_f * (M_1 + 1) ^ 3 * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 6 := by
                  rw [← hprod4]
                  calc _ ≤ (C_f * ((ns 0 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ) *
                        ((M_1 + 1) * ((ns 1 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2) *
                        ((M_1 + 1) * ((ns 2 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2) *
                        ((M_1 + 1) * ((ns 3 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2) := by
                          gcongr; exact hfd_le 0; exact hfa_le 1; exact hfa_le 2; exact hfa_le 3
                    _ = _ := by
                          generalize ((ns 0 : ℝ) + 1) ^ 6 = a0; generalize ((ns 1 : ℝ) + 1) ^ 6 = a1
                          generalize ((ns 2 : ℝ) + 1) ^ 6 = a2; generalize ((ns 3 : ℝ) + 1) ^ 6 = a3
                          generalize ((h : ℝ) + 1) = hh; generalize (M_1 + 1) = MM; ring
                have ht1 : |fb 0| * |fa 1 - fb 1| * |fa 2| * |fa 3| ≤
                    C_f * (M_1 + 1) ^ 3 * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 6 := by
                  rw [← hprod4]
                  calc _ ≤ ((M_1 + 1) * ((ns 0 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2) *
                        (C_f * ((ns 1 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ) *
                        ((M_1 + 1) * ((ns 2 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2) *
                        ((M_1 + 1) * ((ns 3 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2) := by
                          gcongr; exact hfb_le 0; exact hfd_le 1; exact hfa_le 2; exact hfa_le 3
                    _ = _ := by
                          generalize ((ns 0 : ℝ) + 1) ^ 6 = a0; generalize ((ns 1 : ℝ) + 1) ^ 6 = a1
                          generalize ((ns 2 : ℝ) + 1) ^ 6 = a2; generalize ((ns 3 : ℝ) + 1) ^ 6 = a3
                          generalize ((h : ℝ) + 1) = hh; generalize (M_1 + 1) = MM; ring
                have ht2 : |fb 0| * |fb 1| * |fa 2 - fb 2| * |fa 3| ≤
                    C_f * (M_1 + 1) ^ 3 * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 6 := by
                  rw [← hprod4]
                  calc _ ≤ ((M_1 + 1) * ((ns 0 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2) *
                        ((M_1 + 1) * ((ns 1 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2) *
                        (C_f * ((ns 2 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ) *
                        ((M_1 + 1) * ((ns 3 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2) := by
                          gcongr; exact hfb_le 0; exact hfb_le 1; exact hfd_le 2; exact hfa_le 3
                    _ = _ := by
                          generalize ((ns 0 : ℝ) + 1) ^ 6 = a0; generalize ((ns 1 : ℝ) + 1) ^ 6 = a1
                          generalize ((ns 2 : ℝ) + 1) ^ 6 = a2; generalize ((ns 3 : ℝ) + 1) ^ 6 = a3
                          generalize ((h : ℝ) + 1) = hh; generalize (M_1 + 1) = MM; ring
                have ht3 : |fb 0| * |fb 1| * |fb 2| * |fa 3 - fb 3| ≤
                    C_f * (M_1 + 1) ^ 3 * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 6 := by
                  rw [← hprod4]
                  calc _ ≤ ((M_1 + 1) * ((ns 0 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2) *
                        ((M_1 + 1) * ((ns 1 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2) *
                        ((M_1 + 1) * ((ns 2 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2) *
                        (C_f * ((ns 3 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ) := by
                          gcongr; exact hfb_le 0; exact hfb_le 1; exact hfb_le 2; exact hfd_le 3
                    _ = _ := by
                          generalize ((ns 0 : ℝ) + 1) ^ 6 = a0; generalize ((ns 1 : ℝ) + 1) ^ 6 = a1
                          generalize ((ns 2 : ℝ) + 1) ^ 6 = a2; generalize ((ns 3 : ℝ) + 1) ^ 6 = a3
                          generalize ((h : ℝ) + 1) = hh; generalize (M_1 + 1) = MM; ring
                linarith [ht0, ht1, ht2, ht3]
            _ = (4 * C_f * (M_1 + 1) ^ 3 * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ * projEntryNorm Δ) *
                  ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 6 := by
                  rw [← Finset.sum_mul]; unfold projEntryNorm
                  generalize ((h : ℝ) + 1) ^ 10 = hh; generalize (M_1 + 1) ^ 3 = MM; ring
        exact (mul_le_mul_of_nonneg_left hαd (abs_nonneg _)).trans_eq
          (by generalize ((h : ℝ) + 1) ^ 10 = hh; generalize (M_1 + 1) ^ 3 = MM; ring)
      have hfn_d : Summable (fun ns => ‖term_act idx ns - term_mod idx ns‖) :=
        ((hsum_G4 6).mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) hterm_d
      refine (norm_tsum_le_tsum_norm hfn_d).trans ((hfn_d.tsum_le_tsum hterm_d ((hsum_G4 6).mul_left _)).trans ?_)
      rw [tsum_mul_left]; dsimp only [S_fast]
      exact le_of_eq (by generalize ((h : ℝ) + 1) ^ 10 = hh; generalize (M_1 + 1) ^ 3 = MM; ring)
    have hcard_head : ((Finset.univ : Finset (HeadIdx4 h)).card : ℝ) ≤ ((h : ℝ) + 1) ^ 4 := by
      let emb : HeadIdx4 h ↪ (Fin 4 → Fin (h + 1)) :=
        ⟨fun idx i => ⟨idx.val i, Nat.lt_succ_of_le
          ((Finset.single_le_sum (f := fun t => idx.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
            (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property))⟩,
         fun a b hab => Subtype.ext (funext fun i => congrArg Fin.val (congrFun hab i))⟩
      have hc : Fintype.card (HeadIdx4 h) ≤ Fintype.card (Fin 4 → Fin (h + 1)) := Fintype.card_le_of_injective _ emb.injective
      simp only [Fintype.card_fun, Fintype.card_fin] at hc
      have hc' : (Finset.univ : Finset (HeadIdx4 h)).card ≤ (h + 1) ^ 4 := hc
      exact_mod_cast hc'
    have hstd_le : ∀ idx : HeadIdx4 h, stdWeight s idx.val ≤ ((h : ℝ) + 1) ^ (4 * s) := fun idx => by
      unfold stdWeight
      calc ∏ i : Fin 4, ((idx.val i : ℝ) + 1) ^ s
          ≤ ∏ _i : Fin 4, ((h : ℝ) + 1) ^ s := Finset.prod_le_prod (fun _ _ => by positivity) fun i _ =>
            pow_le_pow_left₀ (by positivity) (hmi_le idx i) s
        _ = ((h : ℝ) + 1) ^ (4 * s) := by rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
    have hdn := coarseMeshDiam_nonneg hl hJ
    have hpn := projEntryNorm_nonneg Δ
    calc ∑ idx : HeadIdx4 h, stdWeight s idx.val * ‖(F_act - F_mod) idx‖
        ≤ ∑ _idx : HeadIdx4 h, (((h : ℝ) + 1) ^ (4 * s) *
            (4 * C_f * (M_1 + 1) ^ 3 * S_fast * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ * projEntryNorm Δ)) :=
          Finset.sum_le_sum fun idx _ => mul_le_mul (hstd_le idx) (hidx_le idx) (norm_nonneg _) (by positivity)
      _ = ((Finset.univ : Finset (HeadIdx4 h)).card : ℝ) * (((h : ℝ) + 1) ^ (4 * s) *
            (4 * C_f * (M_1 + 1) ^ 3 * S_fast * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ * projEntryNorm Δ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((h : ℝ) + 1) ^ 4 * (((h : ℝ) + 1) ^ (4 * s) *
            (4 * C_f * (M_1 + 1) ^ 3 * S_fast * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ * projEntryNorm Δ)) :=
          mul_le_mul_of_nonneg_right hcard_head (by positivity)
      _ = 4 * C_f * (M_1 + 1) ^ 3 * S_fast * ((h : ℝ) + 1) ^ (4 * s + 14) * coarseMeshDiam hl hJ * projEntryNorm Δ := by
          rw [show 4 * s + 14 = 4 + 4 * s + 10 by omega, pow_add, pow_add]
          generalize ((h : ℝ) + 1) = hh; generalize (M_1 + 1) ^ 3 = MM; ring
      _ ≤ 4 * C_f * (M_1 + 1) ^ 3 * S_fast * ((h : ℝ) + 1) ^ (4 * s + 18) * coarseMeshDiam hl hJ * projEntryNorm Δ := by
          have h1h : (1 : ℝ) ≤ (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
          have hp : ((h : ℝ) + 1) ^ (4 * s + 14) ≤ ((h : ℝ) + 1) ^ (4 * s + 18) := pow_le_pow_right₀ h1h (by omega)
          gcongr
  -- Combine `F_act = F_mod + (F_act - F_mod)` by triangle inequality!
  have htri : hsNorm s F_act ≤ hsNorm s F_mod + hsNorm s (F_act - F_mod) := by
    have heq : F_act = F_mod + (F_act - F_mod) := by ext idx; simp
    conv_lhs => rw [heq]
    exact hsNorm_add_le s F_mod (F_act - F_mod)
  refine htri.trans ((add_le_add hbd_mod hbd_diff).trans ?_)
  have hdn := coarseMeshDiam_nonneg hl hJ; have hpn := projEntryNorm_nonneg Δ
  have hθp : (0 : ℝ) ≤ (τ * b) ^ (-(4 * (s + 2) : ℤ)) := zpow_nonneg (mul_nonneg hτ0 hb.le) _
  have hC1_le : C_1 ^ 4 * S_slow ≤ C_s := by dsimp only [C_s]; linarith [show (0 : ℝ) ≤ 4 * C_f * (M_1 + 1) ^ 3 * S_fast by positivity]
  have hC2_le : 4 * C_f * (M_1 + 1) ^ 3 * S_fast ≤ C_s := by dsimp only [C_s]; linarith [show (0 : ℝ) ≤ C_1 ^ 4 * S_slow by positivity]
  nlinarith [mul_nonneg hθp hpn, mul_nonneg (mul_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ (h : ℝ) + 1) (4 * s + 18)) hdn) hpn]

set_option maxHeartbeats 3000000 in
/-- **Zero-`h`-Loss `H^s` Bound on the Native `k = 4` Connected Term (`κ₄^nat` → `nativeK4Theta hl θ`):**
`hsNorm s (C4_native_wtPM_pos - nativeC4_theta)
  ≤ C_s * (θ^{-(4s + 11)} * (d_0^2 + τ⁻¹) + (h + 1)^{4s + 18} * d_fine)`. -/
theorem pm_pos_4d_native_sub_c4_hs_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_s : ℝ, 0 < C_s ∧ ∀ {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 → ∀ (h : ℕ),
        hsNorm s (fun idx : HeadIdx4 h =>
          (∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
            (fullDressedBasis4 lam idx.val (newCellRep hl hJ u₀.2) (newCellRep hl hJ u₁.2)
              (newCellRep hl hJ u₂.2) (newCellRep hl hJ u₃.2) : ℂ) *
            ((wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ *
              wtPM_pos hl hJ₀ hJ τ b u₂ * wtPM_pos hl hJ₀ hJ τ b u₃ : ℝ) : ℂ) *
            nativeCumulantCellAvg hl hJ₀ 4 ![u₀.1, u₁.1, u₂.1, u₃.1]) -
          ((∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃,
            fullDressedBasis4 lam idx.val x₀ x₁ x₂ x₃ *
              nativeK4Theta hl (τ * b) ![x₀, x₁, x₂, x₃]
            ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) : ℝ) : ℂ)) ≤
          C_s * ((τ * b) ^ (-(4 * s + 11 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) +
            ((h : ℝ) + 1) ^ (4 * s + 18) * coarseMeshDiam hl hJ) := by
  let R : ℝ := chebR lam
  have hR : 1 < R := chebR_gt_one hl
  let cG4 := nativeG4_chebRep hl
  let cK4 := nativeQCumulant_chebRep hl 4
  have hcG4_nn : 0 ≤ cG4.norm := cG4.norm_nonneg (by linarith)
  have hcK4_nn : 0 ≤ cK4.norm := cK4.norm_nonneg (by linarith)
  obtain ⟨C_1, hC1_pos, hpm1⟩ := pmCellCoeff_weighted_l1_le hl s
  obtain ⟨C_2, hC2_pos, hpm2⟩ := pmCellCoeff_native_dot_sub_le hl s
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let C_f : ℝ := qHermiteConst lam * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹
  have hCf_pos : 0 < C_f := by dsimp only [C_f]; positivity
  -- Summability of Chebyshev-weighted polynomial factors for any `ChebRep lam 4 R f`:
  have hsum_cheb : ∀ {f : (Fin 4 → ℝ) → ℝ} (c : ChebRep lam 4 R f) (p : ℕ),
      Summable (fun ns : Fin 4 → ℕ => |c.coeff ns| * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ p) := fun c p => by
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
    refine (c.summable_weighted.mul_left ((R * K_p) ^ 4)).of_nonneg_of_le (fun _ => by positivity) fun ns => ?_
    have hprod : (∏ i : Fin 4, ((ns i : ℝ) + 1) ^ p) ≤ (R * K_p) ^ 4 * R ^ (∑ i : Fin 4, ns i) := by
      calc ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ p
          ≤ ∏ i : Fin 4, (R * K_p * R ^ (ns i)) := Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => hpow_le (ns i)
        _ = (R * K_p) ^ 4 * R ^ (∑ i : Fin 4, ns i) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_pow_eq_pow_sum]
    calc |c.coeff ns| * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ p
        ≤ |c.coeff ns| * ((R * K_p) ^ 4 * R ^ (∑ i : Fin 4, ns i)) := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
      _ = (R * K_p) ^ 4 * (|c.coeff ns| * R ^ (∑ i : Fin 4, ns i)) := by ring
  let SG_s : ℝ := ∑' ns : Fin 4 → ℕ, |cG4.coeff ns| * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ (s + 3)
  let SK_s : ℝ := ∑' ps : Fin 4 → ℕ, |cK4.coeff ps| * ∏ i : Fin 4, ((ps i : ℝ) + 1) ^ (s + 4)
  let SG_f : ℝ := ∑' ns : Fin 4 → ℕ, |cG4.coeff ns| * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 6
  let M_1 : ℝ := (qHermiteConst lam) ^ 2
  let M_A : ℝ := max C_1 (2 * qHermiteConst lam)
  have hMA_pos : 0 < M_A := lt_of_lt_of_le hC1_pos (le_max_left _ _)
  let C_s : ℝ := 4 * C_2 * M_A ^ 3 * SG_s * SK_s + 4 * C_f * (M_1 + 1) ^ 3 * SG_f * cK4.norm + 1
  have hSG_s : 0 ≤ SG_s := tsum_nonneg fun _ => by positivity
  have hSK_s : 0 ≤ SK_s := tsum_nonneg fun _ => by positivity
  have hSG_f : 0 ≤ SG_f := tsum_nonneg fun _ => by positivity
  refine ⟨C_s, by dsimp only [C_s]; positivity, fun {J₀ J} hJ₀ hJ {τ b} hτ hb hθ1 h => ?_⟩
  let θ : ℝ := τ * b
  have hτ0 : 0 ≤ τ := by linarith
  have hθpos : 0 < θ := mul_pos (by linarith) hb
  have hJ₀pos : (0 : ℝ) < J₀ := Nat.cast_pos.mpr hJ₀
  let T_act (α : Fin J₀) (r m : ℕ) : ℝ :=
    ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
      orthoQHermite lam r (newCellRep hl hJ a) * orthoQHermite lam m (newCellRep hl hJ a)
  let T_mod (α : Fin J₀) (r m : ℕ) : ℝ := pmCellCoeff hl hJ₀ τ b α r m
  -- Define the intermediate `F_mod` replacing `T_act` by `T_mod` on `nativeCumulantCellAvg`:
  let F_act (idx : HeadIdx4 h) : ℂ :=
    ∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
      (fullDressedBasis4 lam idx.val (newCellRep hl hJ u₀.2) (newCellRep hl hJ u₁.2)
        (newCellRep hl hJ u₂.2) (newCellRep hl hJ u₃.2) : ℂ) *
      ((wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ *
        wtPM_pos hl hJ₀ hJ τ b u₂ * wtPM_pos hl hJ₀ hJ τ b u₃ : ℝ) : ℂ) *
      nativeCumulantCellAvg hl hJ₀ 4 ![u₀.1, u₁.1, u₂.1, u₃.1]
  let F_nat (idx : HeadIdx4 h) : ℂ :=
    ((∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃,
      fullDressedBasis4 lam idx.val x₀ x₁ x₂ x₃ *
        nativeK4Theta hl θ ![x₀, x₁, x₂, x₃]
      ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) : ℝ) : ℂ)
  -- Helper 1D real functions:
  let A1D (n p m : ℕ) : ℝ :=
    ∑ r ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (p + 1),
      chebToQHCoeff hl n r * chebToQHCoeff hl p q *
        (∑ α : Fin J₀, T_mod α r m * cellProbAvg hl hJ₀ α (orthoQHermite lam q))
  let B1D (n p m : ℕ) : ℝ :=
    ∑ r ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (p + 1),
      chebToQHCoeff hl n r * chebToQHCoeff hl p q * native1DCoeff hl θ r m q
  let term_M (idx : HeadIdx4 h) (ns ps : Fin 4 → ℕ) : ℝ :=
    cG4.coeff ns * cK4.coeff ps * ∏ i : Fin 4, A1D (ns i) (ps i) (idx.val i)
  let term_N (idx : HeadIdx4 h) (ns ps : Fin 4 → ℕ) : ℝ :=
    cG4.coeff ns * cK4.coeff ps * ∏ i : Fin 4, B1D (ns i) (ps i) (idx.val i)
  -- 1D `s`-weighted `ℓ¹` bounds on `A1D`, `B1D`, and `A1D - B1D` (ZERO `h`, ZERO `J₀` loss!):
  have hA1D_l1 : ∀ n p : ℕ, (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |A1D n p m|) ≤
      M_A * ((n : ℝ) + 1) ^ (s + 3) * ((p : ℝ) + 1) * θ ^ (-(s + 2 : ℤ)) := fun n p => by
    have hstep : (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |A1D n p m|) ≤
        ∑ r ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (p + 1), ∑ α : Fin J₀,
          |cellProbAvg hl hJ₀ α (orthoQHermite lam q)| *
            ∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |T_mod α r m| := by
      have h1 : ∀ m : ℕ, ((m : ℝ) + 1) ^ s * |A1D n p m| ≤
          ∑ r ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (p + 1), ∑ α : Fin J₀,
            |cellProbAvg hl hJ₀ α (orthoQHermite lam q)| * (((m : ℝ) + 1) ^ s * |T_mod α r m|) := fun m => by
        dsimp only [A1D]
        refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
        refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q _ => ?_
        rw [abs_mul, abs_mul]
        have hch : |chebToQHCoeff hl n r| * |chebToQHCoeff hl p q| ≤ 1 :=
          mul_le_one₀ (chebToQHCoeff_abs_le_one hl n r) (abs_nonneg _) (chebToQHCoeff_abs_le_one hl p q)
        refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hch).trans (Finset.abs_sum_le_sum_abs _ _))
          (by positivity)).trans ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun α _ => by rw [abs_mul]; ring_nf; exact le_rfl
      refine (Finset.sum_le_sum fun m _ => h1 m).trans_eq ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => (Finset.mul_sum _ _ _).symm
    refine hstep.trans ?_
    calc ∑ r ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (p + 1), ∑ α : Fin J₀,
          |cellProbAvg hl hJ₀ α (orthoQHermite lam q)| * ∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |T_mod α r m|
        ≤ ∑ r ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (p + 1), ∑ α : Fin J₀,
            |cellProbAvg hl hJ₀ α (orthoQHermite lam q)| *
              (C_1 * ((r : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 2 : ℤ)) * (J₀ : ℝ)⁻¹) :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun α _ =>
            mul_le_mul_of_nonneg_left (hpm1 hJ₀ hτ hb hθ1 h α r) (abs_nonneg _)
      _ ≤ ∑ r ∈ Finset.range (n + 1), ∑ _q ∈ Finset.range (p + 1),
            (C_1 * ((r : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 2 : ℤ))) := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun q _ => ?_
          have hrew : (∑ α : Fin J₀, |cellProbAvg hl hJ₀ α (orthoQHermite lam q)| *
                (C_1 * ((r : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 2 : ℤ)) * (J₀ : ℝ)⁻¹)) =
              (∑ α : Fin J₀, (J₀ : ℝ)⁻¹ * |cellProbAvg hl hJ₀ α (orthoQHermite lam q)|) *
                (C_1 * ((r : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 2 : ℤ))) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => by ring
          rw [hrew]
          exact mul_le_of_le_one_left (by positivity) (cellProbAvg_orthoQHermite_l1_le_one hl hJ₀ q)
      _ ≤ ∑ _r ∈ Finset.range (n + 1), ∑ _q ∈ Finset.range (p + 1),
            (M_A * ((n : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 2 : ℤ))) := by
          refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun _ _ => ?_
          have hrle : ((r : ℝ) + 1) ≤ (n : ℝ) + 1 := by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); exact_mod_cast Nat.add_le_add_right this 1
          have hC1M : C_1 ≤ M_A := le_max_left _ _
          have hθnn : (0 : ℝ) ≤ θ ^ (-(s + 2 : ℤ)) := zpow_nonneg hθpos.le _
          gcongr
      _ = M_A * ((n : ℝ) + 1) ^ (s + 3) * ((p : ℝ) + 1) * θ ^ (-(s + 2 : ℤ)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          rw [show s + 3 = (s + 2) + 1 by omega, pow_succ]; ring
  have hB1D_l1 : ∀ n p : ℕ, (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |B1D n p m|) ≤
      M_A * ((n : ℝ) + 1) ^ (s + 3) * ((p : ℝ) + 1) ^ (s + 1) := fun n p => by
    have hstep : (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |B1D n p m|) ≤
        ∑ r ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (p + 1),
          ∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |tripleQH hl r m q| := by
      have h1 : ∀ m : ℕ, ((m : ℝ) + 1) ^ s * |B1D n p m| ≤
          ∑ r ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (p + 1), ((m : ℝ) + 1) ^ s * |tripleQH hl r m q| := fun m => by
        dsimp only [B1D]
        refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
        refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q _ => ?_
        unfold native1DCoeff; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hch : |chebToQHCoeff hl n r| * |chebToQHCoeff hl p q| ≤ 1 :=
          mul_le_one₀ (chebToQHCoeff_abs_le_one hl n r) (abs_nonneg _) (chebToQHCoeff_abs_le_one hl p q)
        have hexp : Real.exp (-θ * (q : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) q])
        have hle : |chebToQHCoeff hl n r| * |chebToQHCoeff hl p q| * (Real.exp (-θ * (q : ℝ)) * |tripleQH hl r m q|) ≤
            |tripleQH hl r m q| := by
          calc _ ≤ 1 * (1 * |tripleQH hl r m q|) :=
                mul_le_mul hch (mul_le_mul_of_nonneg_right hexp (abs_nonneg _)) (by positivity) zero_le_one
            _ = _ := by ring
        exact mul_le_mul_of_nonneg_left hle (by positivity)
      refine (Finset.sum_le_sum fun m _ => h1 m).trans_eq ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
    refine hstep.trans ?_
    calc ∑ r ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (p + 1),
          ∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |tripleQH hl r m q|
        ≤ ∑ r ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (p + 1),
            (2 * qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) ^ s) :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun q _ => sum_tripleQH_weighted_l1_le hl s h r q
      _ ≤ ∑ _r ∈ Finset.range (n + 1), ∑ _q ∈ Finset.range (p + 1),
            (M_A * ((n : ℝ) + 1) ^ (s + 2) * ((p : ℝ) + 1) ^ s) := by
          refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun q hq => ?_
          have hrle : ((r : ℝ) + 1) ≤ (n : ℝ) + 1 := by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); exact_mod_cast Nat.add_le_add_right this 1
          have hqle : ((q : ℝ) + 1) ≤ (p : ℝ) + 1 := by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq); exact_mod_cast Nat.add_le_add_right this 1
          have h2M : 2 * qHermiteConst lam ≤ M_A := le_max_right _ _
          gcongr
      _ = M_A * ((n : ℝ) + 1) ^ (s + 3) * ((p : ℝ) + 1) ^ (s + 1) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          rw [show s + 3 = (s + 2) + 1 by omega, pow_succ, pow_succ]; ring
  have hAB1D_diff : ∀ n p : ℕ, (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |A1D n p m - B1D n p m|) ≤
      C_2 * ((n : ℝ) + 1) ^ (s + 3) * ((p : ℝ) + 1) ^ 4 * θ ^ (-(s + 4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) := fun n p => by
    have hstep : (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |A1D n p m - B1D n p m|) ≤
        ∑ r ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (p + 1),
          ∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s *
            |∑ α : Fin J₀, T_mod α r m * cellProbAvg hl hJ₀ α (orthoQHermite lam q) - native1DCoeff hl θ r m q| := by
      have h1 : ∀ m : ℕ, ((m : ℝ) + 1) ^ s * |A1D n p m - B1D n p m| ≤
          ∑ r ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (p + 1), ((m : ℝ) + 1) ^ s *
            |∑ α : Fin J₀, T_mod α r m * cellProbAvg hl hJ₀ α (orthoQHermite lam q) - native1DCoeff hl θ r m q| := fun m => by
        dsimp only [A1D, B1D]
        rw [← Finset.sum_sub_distrib]
        refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q _ => ?_
        rw [← mul_sub, abs_mul, abs_mul]
        have hch : |chebToQHCoeff hl n r| * |chebToQHCoeff hl p q| ≤ 1 :=
          mul_le_one₀ (chebToQHCoeff_abs_le_one hl n r) (abs_nonneg _) (chebToQHCoeff_abs_le_one hl p q)
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hch) (by positivity)
      refine (Finset.sum_le_sum fun m _ => h1 m).trans_eq ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
    refine hstep.trans ?_
    calc _ ≤ ∑ r ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (p + 1),
              (C_2 * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) ^ 3 * θ ^ (-(s + 4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun q _ => hpm2 hJ₀ hτ hb hθ1 h r q
      _ ≤ ∑ _r ∈ Finset.range (n + 1), ∑ _q ∈ Finset.range (p + 1),
            (C_2 * ((n : ℝ) + 1) ^ (s + 2) * ((p : ℝ) + 1) ^ 3 * θ ^ (-(s + 4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) := by
          refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun q hq => ?_
          have hrle : ((r : ℝ) + 1) ≤ (n : ℝ) + 1 := by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); exact_mod_cast Nat.add_le_add_right this 1
          have hqle : ((q : ℝ) + 1) ≤ (p : ℝ) + 1 := by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq); exact_mod_cast Nat.add_le_add_right this 1
          have hθnn : (0 : ℝ) ≤ θ ^ (-(s + 4 : ℤ)) := zpow_nonneg hθpos.le _
          have hdnn : 0 ≤ coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹ := by positivity
          gcongr
      _ = C_2 * ((n : ℝ) + 1) ^ (s + 3) * ((p : ℝ) + 1) ^ 4 * θ ^ (-(s + 4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          rw [show s + 3 = (s + 2) + 1 by omega, pow_succ, show (4 : ℕ) = 3 + 1 by omega, pow_succ]; ring
  -- Summability of `term_M` and `term_N` over `(Fin 4 → ℕ) × (Fin 4 → ℕ)`:
  have hsum_MN_maj : Summable (fun q : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
      (|cG4.coeff q.1| * ∏ i : Fin 4, ((q.1 i : ℝ) + 1) ^ (s + 3)) *
      (|cK4.coeff q.2| * ∏ i : Fin 4, ((q.2 i : ℝ) + 1) ^ (s + 4))) :=
    (hsum_cheb cG4 (s + 3)).mul_of_nonneg (hsum_cheb cK4 (s + 4)) (fun _ => by positivity) (fun _ => by positivity)
  have h1le_θ : (1 : ℝ) ≤ θ ^ (-(s + 2 : ℤ)) := by
    rw [show -(s + 2 : ℤ) = -((s + 2 : ℕ) : ℤ) by omega, _root_.zpow_neg, zpow_natCast, ← inv_pow]
    exact one_le_pow₀ ((one_le_inv₀ hθpos).mpr hθ1)
  have h1D_pt_A : ∀ (n p : ℕ) (m : Fin (h + 1)),
      |A1D n p m.val| ≤ M_A * ((n : ℝ) + 1) ^ (s + 3) * ((p : ℝ) + 1) ^ (s + 4) * θ ^ (-(s + 2 : ℤ)) := fun n p m => by
    have h1 : |A1D n p m.val| ≤ ((m.val : ℝ) + 1) ^ s * |A1D n p m.val| :=
      le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m.val]))
    have h2 : ((m.val : ℝ) + 1) ^ s * |A1D n p m.val| ≤
        ∑ k ∈ Finset.range (h + 1), ((k : ℝ) + 1) ^ s * |A1D n p k| :=
      Finset.single_le_sum (f := fun k : ℕ => ((k : ℝ) + 1) ^ s * |A1D n p k|) (fun _ _ => by positivity) (Finset.mem_range.mpr m.isLt)
    have hp14 : ((p : ℝ) + 1) ≤ ((p : ℝ) + 1) ^ (s + 4) := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) p] : (1 : ℝ) ≤ (p : ℝ) + 1) (by omega : 1 ≤ s + 4)
    have hθnn : (0 : ℝ) ≤ θ ^ (-(s + 2 : ℤ)) := zpow_nonneg hθpos.le _
    refine (h1.trans (h2.trans (hA1D_l1 n p))).trans ?_; gcongr
  have h1D_pt_B : ∀ (n p : ℕ) (m : Fin (h + 1)),
      |B1D n p m.val| ≤ M_A * ((n : ℝ) + 1) ^ (s + 3) * ((p : ℝ) + 1) ^ (s + 4) := fun n p m => by
    have h1 : |B1D n p m.val| ≤ ((m.val : ℝ) + 1) ^ s * |B1D n p m.val| :=
      le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m.val]))
    have h2 : ((m.val : ℝ) + 1) ^ s * |B1D n p m.val| ≤
        ∑ k ∈ Finset.range (h + 1), ((k : ℝ) + 1) ^ s * |B1D n p k| :=
      Finset.single_le_sum (f := fun k : ℕ => ((k : ℝ) + 1) ^ s * |B1D n p k|) (fun _ _ => by positivity) (Finset.mem_range.mpr m.isLt)
    have hp14 : ((p : ℝ) + 1) ^ (s + 1) ≤ ((p : ℝ) + 1) ^ (s + 4) :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) p] : (1 : ℝ) ≤ (p : ℝ) + 1) (by omega)
    refine (h1.trans (h2.trans (hB1D_l1 n p))).trans ?_; gcongr
  have hsum_M : ∀ idx : HeadIdx4 h, Summable (fun q : (Fin 4 → ℕ) × (Fin 4 → ℕ) => |term_M idx q.1 q.2|) := fun idx => by
    refine (hsum_MN_maj.mul_left ((M_A * θ ^ (-(s + 2 : ℤ))) ^ 4)).of_nonneg_of_le (fun _ => abs_nonneg _) fun q => ?_
    dsimp only [term_M]; rw [abs_mul, abs_mul, Finset.abs_prod]
    have hmi : ∀ i : Fin 4, idx.val i < h + 1 := fun i => Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := fun t => idx.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property))
    have hprod : (∏ i : Fin 4, |A1D (q.1 i) (q.2 i) (idx.val i)|) ≤
        (M_A * θ ^ (-(s + 2 : ℤ))) ^ 4 * (∏ i : Fin 4, ((q.1 i : ℝ) + 1) ^ (s + 3)) *
          (∏ i : Fin 4, ((q.2 i : ℝ) + 1) ^ (s + 4)) := by
      calc ∏ i : Fin 4, |A1D (q.1 i) (q.2 i) (idx.val i)|
          ≤ ∏ i : Fin 4, (M_A * ((q.1 i : ℝ) + 1) ^ (s + 3) * ((q.2 i : ℝ) + 1) ^ (s + 4) * θ ^ (-(s + 2 : ℤ))) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => h1D_pt_A (q.1 i) (q.2 i) ⟨idx.val i, hmi i⟩
        _ = _ := by
            simp_rw [show ∀ a b : ℝ, M_A * a * b * θ ^ (-(s + 2 : ℤ)) = (M_A * θ ^ (-(s + 2 : ℤ))) * (a * b) by intro _ _; ring]
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_mul_distrib]; ring
    calc |cG4.coeff q.1| * |cK4.coeff q.2| * ∏ i : Fin 4, |A1D (q.1 i) (q.2 i) (idx.val i)|
        ≤ |cG4.coeff q.1| * |cK4.coeff q.2| *
            ((M_A * θ ^ (-(s + 2 : ℤ))) ^ 4 * (∏ i : Fin 4, ((q.1 i : ℝ) + 1) ^ (s + 3)) *
              (∏ i : Fin 4, ((q.2 i : ℝ) + 1) ^ (s + 4))) := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by ring
  have hsum_N : ∀ idx : HeadIdx4 h, Summable (fun q : (Fin 4 → ℕ) × (Fin 4 → ℕ) => |term_N idx q.1 q.2|) := fun idx => by
    refine (hsum_MN_maj.mul_left (M_A ^ 4)).of_nonneg_of_le (fun _ => abs_nonneg _) fun q => ?_
    dsimp only [term_N]; rw [abs_mul, abs_mul, Finset.abs_prod]
    have hmi : ∀ i : Fin 4, idx.val i < h + 1 := fun i => Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := fun t => idx.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property))
    have hprod : (∏ i : Fin 4, |B1D (q.1 i) (q.2 i) (idx.val i)|) ≤
        M_A ^ 4 * (∏ i : Fin 4, ((q.1 i : ℝ) + 1) ^ (s + 3)) * (∏ i : Fin 4, ((q.2 i : ℝ) + 1) ^ (s + 4)) := by
      calc ∏ i : Fin 4, |B1D (q.1 i) (q.2 i) (idx.val i)|
          ≤ ∏ i : Fin 4, (M_A * ((q.1 i : ℝ) + 1) ^ (s + 3) * ((q.2 i : ℝ) + 1) ^ (s + 4)) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => h1D_pt_B (q.1 i) (q.2 i) ⟨idx.val i, hmi i⟩
        _ = _ := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    calc |cG4.coeff q.1| * |cK4.coeff q.2| * ∏ i : Fin 4, |B1D (q.1 i) (q.2 i) (idx.val i)|
        ≤ |cG4.coeff q.1| * |cK4.coeff q.2| *
            (M_A ^ 4 * (∏ i : Fin 4, ((q.1 i : ℝ) + 1) ^ (s + 3)) * (∏ i : Fin 4, ((q.2 i : ℝ) + 1) ^ (s + 4))) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by ring
  let F_M (idx : HeadIdx4 h) : ℂ := ((∑' q : (Fin 4 → ℕ) × (Fin 4 → ℕ), term_M idx q.1 q.2 : ℝ) : ℂ)
  let F_N (idx : HeadIdx4 h) : ℂ := ((∑' q : (Fin 4 → ℕ) × (Fin 4 → ℕ), term_N idx q.1 q.2 : ℝ) : ℂ)
  -- Identity 1: `F_N idx = F_nat idx`!
  have hFN_eq : ∀ idx : HeadIdx4 h, F_N idx = F_nat idx := fun idx => by
    dsimp only [F_N, F_nat]; congr 1
    let μ : Measure ℝ := qLaw hl
    haveI : IsProbabilityMeasure μ := inferInstance
    let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
    -- Rewrite `F_nat` as a `Measure.pi` integral over `Fin 4 → ℝ` and expand both `G₄` and `nativeK4Theta`!
    obtain ⟨cKθ, _⟩ := markovKernelSubset_chebRep hl Finset.univ (by linarith : (1 : ℝ) ≤ (1 + R) / 2)
      (by linarith : (1 + R) / 2 < R) hθpos.le cK4
    have hKθ_c : ContinuousOn (nativeK4Theta hl θ) (Set.pi Set.univ fun _ : Fin 4 => I) :=
      cKθ.continuousOn_Icc hl (by linarith)
    have hF_c : ContinuousOn (fun xs : Fin 4 → ℝ => fullDressedBasis4 lam idx.val (xs 0) (xs 1) (xs 2) (xs 3) *
          nativeK4Theta hl θ ![xs 0, xs 1, xs 2, xs 3]) (Set.pi Set.univ fun _ : Fin 4 => I) :=
      ((fullDressedBasis4_continuousOn hl idx.val).mul hKθ_c).congr fun xs _ => by
        have hxs : ![xs 0, xs 1, xs 2, xs 3] = xs := by funext i; fin_cases i <;> rfl
        rw [hxs]; rfl
    rw [← pi_integral_fin4_curried hl (f := fun x₀ x₁ x₂ x₃ => fullDressedBasis4 lam idx.val x₀ x₁ x₂ x₃ *
        nativeK4Theta hl θ ![x₀, x₁, x₂, x₃]) hF_c]
    -- First prove `qHermiteCoeff hl (nativeQCumulantDensity hl (k := 4)) qs = ∑' ps, cK4.coeff ps * ∏ i, chebToQHCoeff (ps i) (qs i)`!
    have hqhc : ∀ qs : Fin 4 → ℕ, qHermiteCoeff hl (nativeQCumulantDensity hl (k := 4)) qs =
        ∑' ps : Fin 4 → ℕ, cK4.coeff ps * ∏ i : Fin 4, chebToQHCoeff hl (ps i) (qs i) := fun qs => by
      unfold qHermiteCoeff
      have hts_int : ∀ xs : Fin 4 → ℝ, (∀ i, xs i ∈ I) →
          nativeQCumulantDensity hl xs * (∏ i : Fin 4, orthoQHermite lam (qs i) (xs i)) =
          ∑' ps : Fin 4 → ℕ, cK4.coeff ps * ∏ i : Fin 4,
            ((Polynomial.Chebyshev.T ℝ (ps i : ℤ)).eval (xs i / bohrRawRadius lam) * orthoQHermite lam (qs i) (xs i)) := fun xs hxs => by
        rw [cK4.eq_eval xs hxs, ← tsum_mul_right]
        refine tsum_congr fun ps => by rw [mul_assoc, ← Finset.prod_mul_distrib]
      have hterm_bd : ∀ ps : Fin 4 → ℕ, ∀ xs : Fin 4 → ℝ, (∀ i, xs i ∈ I) →
          ‖cK4.coeff ps * ∏ i : Fin 4, ((Polynomial.Chebyshev.T ℝ (ps i : ℤ)).eval (xs i / bohrRawRadius lam) *
            orthoQHermite lam (qs i) (xs i))‖ ≤
          (|cK4.coeff ps| * R ^ (∑ i : Fin 4, ps i)) * (∏ i : Fin 4, (qHermiteConst lam * ((qs i : ℝ) + 1))) := fun ps xs hxs => by
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
        have hprod : (∏ i : Fin 4, |(Polynomial.Chebyshev.T ℝ (ps i : ℤ)).eval (xs i / bohrRawRadius lam) *
              orthoQHermite lam (qs i) (xs i)|) ≤ ∏ i : Fin 4, (qHermiteConst lam * ((qs i : ℝ) + 1)) := by
          refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
          rw [abs_mul]
          have hT1 : |(Polynomial.Chebyshev.T ℝ (ps i : ℤ)).eval (xs i / bohrRawRadius lam)| ≤ 1 :=
            abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs i)
          exact (mul_le_of_le_one_left (abs_nonneg _) hT1).trans (orthoQHermite_abs_le hl (qs i) (hxs i))
        have h1 : |cK4.coeff ps| ≤ |cK4.coeff ps| * R ^ (∑ i : Fin 4, ps i) := le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR.le)
        exact mul_le_mul h1 hprod (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
      rw [integral_congr_ae ((qLaw_pi_ae_mem_Icc hl 4).mono fun xs hxs => hts_int xs hxs)]
      rw [MeasureTheory.integral_tsum
        (f := fun (ps : Fin 4 → ℕ) (xs : Fin 4 → ℝ) => cK4.coeff ps * ∏ i : Fin 4,
          ((Polynomial.Chebyshev.T ℝ (ps i : ℤ)).eval (xs i / bohrRawRadius lam) * orthoQHermite lam (qs i) (xs i)))
        (fun ps => (qLaw_pi_integrable_of_continuousOn hl (continuousOn_const.mul (continuousOn_finset_prod _ fun i _ =>
          (((Polynomial.Chebyshev.T ℝ (ps i : ℤ)).continuous.comp ((continuous_apply i).div_const _)).mul
            ((orthoQHermite_continuous lam (qs i)).comp (continuous_apply i))).continuousOn))).aestronglyMeasurable)
        (by
          have hbm : Summable (fun ps : Fin 4 → ℕ =>
              (|cK4.coeff ps| * R ^ (∑ i : Fin 4, ps i)) * ∏ i : Fin 4, (qHermiteConst lam * ((qs i : ℝ) + 1))) :=
            cK4.summable_weighted.mul_right _
          have hfin : (∑' ps : Fin 4 → ℕ, ∫⁻ xs, ‖cK4.coeff ps * ∏ i : Fin 4,
                ((Polynomial.Chebyshev.T ℝ (ps i : ℤ)).eval (xs i / bohrRawRadius lam) *
                  orthoQHermite lam (qs i) (xs i))‖ₑ ∂(Measure.pi fun _ : Fin 4 => μ)) ≤
              ∑' ps : Fin 4 → ℕ, ENNReal.ofReal ((|cK4.coeff ps| * R ^ (∑ i : Fin 4, ps i)) *
                ∏ i : Fin 4, (qHermiteConst lam * ((qs i : ℝ) + 1))) := by
            refine ENNReal.tsum_le_tsum fun ps => ?_
            calc ∫⁻ xs, ‖cK4.coeff ps * ∏ i : Fin 4,
                    ((Polynomial.Chebyshev.T ℝ (ps i : ℤ)).eval (xs i / bohrRawRadius lam) *
                      orthoQHermite lam (qs i) (xs i))‖ₑ ∂(Measure.pi fun _ : Fin 4 => μ)
                ≤ ∫⁻ _xs, ENNReal.ofReal ((|cK4.coeff ps| * R ^ (∑ i : Fin 4, ps i)) *
                    ∏ i : Fin 4, (qHermiteConst lam * ((qs i : ℝ) + 1))) ∂(Measure.pi fun _ : Fin 4 => μ) := by
                  refine lintegral_mono_ae ((qLaw_pi_ae_mem_Icc hl 4).mono fun xs hxs => ?_)
                  rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (hterm_bd ps xs hxs)
              _ = _ := by simp [Measure.pi_univ]
          exact ne_of_lt (hfin.trans_lt (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hbm]; exact ENNReal.ofReal_lt_top)))]
      refine tsum_congr fun ps => ?_
      rw [integral_const_mul]; congr 1
      have hpi := MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin 4 => μ)
        (f := fun i x => (Polynomial.Chebyshev.T ℝ (ps i : ℤ)).eval (x / bohrRawRadius lam) * orthoQHermite lam (qs i) x)
      exact hpi
    -- Second, expand `nativeK4Theta hl θ xs` as `∑' qs, exp(-θ ∑ qs) * qHermiteCoeff qs * ∏ e_{qs_i}` and integrate!
    have hK4_expand : (∫ xs : Fin 4 → ℝ,
          fullDressedBasis4 lam idx.val (xs 0) (xs 1) (xs 2) (xs 3) * nativeK4Theta hl θ ![xs 0, xs 1, xs 2, xs 3]
          ∂(Measure.pi fun _ : Fin 4 => μ)) =
        ∑' qs : Fin 4 → ℕ, Real.exp (-((∑ i : Fin 4, qs i : ℕ) : ℝ) * θ) *
          qHermiteCoeff hl (nativeQCumulantDensity hl (k := 4)) qs *
          ∫ xs : Fin 4 → ℝ, fullDressedBasis4 lam idx.val (xs 0) (xs 1) (xs 2) (xs 3) *
            (∏ i : Fin 4, orthoQHermite lam (qs i) (xs i)) ∂(Measure.pi fun _ : Fin 4 => μ) := by
      have hF_bd : ∀ xs : Fin 4 → ℝ, (∀ i, xs i ∈ I) →
          |fullDressedBasis4 lam idx.val (xs 0) (xs 1) (xs 2) (xs 3)| ≤
            cG4.norm * ∏ i : Fin 4, (qHermiteConst lam * ((idx.val i : ℝ) + 1)) := fun xs hxs => by
        unfold fullDressedBasis4 orthoBasis4; rw [abs_mul, Finset.abs_prod]
        have h1 := cG4.eval_abs_le hl hR.le hxs
        have h2 : (∏ i : Fin 4, |orthoQHermite lam (idx.val i) ((![xs 0, xs 1, xs 2, xs 3] : Fin 4 → ℝ) i)|) ≤
            ∏ i : Fin 4, (qHermiteConst lam * ((idx.val i : ℝ) + 1)) :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ =>
            orthoQHermite_abs_le hl (idx.val i) (by fin_cases i <;> exact hxs _)
        exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) hcG4_nn
      have hae : ∀ᵐ xs ∂(Measure.pi fun _ : Fin 4 => μ),
          fullDressedBasis4 lam idx.val (xs 0) (xs 1) (xs 2) (xs 3) * nativeK4Theta hl θ ![xs 0, xs 1, xs 2, xs 3] =
          ∑' qs : Fin 4 → ℕ, Real.exp (-((∑ i : Fin 4, qs i : ℕ) : ℝ) * θ) *
            qHermiteCoeff hl (nativeQCumulantDensity hl (k := 4)) qs *
            (fullDressedBasis4 lam idx.val (xs 0) (xs 1) (xs 2) (xs 3) * ∏ i : Fin 4, orthoQHermite lam (qs i) (xs i)) :=
        (qLaw_pi_ae_mem_Icc hl 4).mono fun xs _ => by
          have hxs4 : ![xs 0, xs 1, xs 2, xs 3] = xs := by funext i; fin_cases i <;> rfl
          rw [hxs4]; unfold nativeK4Theta markovKernelPow; rw [← tsum_mul_left]
          refine tsum_congr fun qs => by ring
      rw [integral_congr_ae hae]
      let M_F : ℝ := cG4.norm * ∏ i : Fin 4, (qHermiteConst lam * ((idx.val i : ℝ) + 1))
      have hbm : Summable (fun qs : Fin 4 → ℕ =>
          (cK4.norm * M_F * (qHermiteConst lam) ^ 4) * ∏ i : Fin 4, (((qs i : ℝ) + 1) * R⁻¹ ^ (qs i))) := by
        simpa only [pow_one] using (summable_prod_poly_geom (k := 4) 1 (inv_nonneg.mpr (by linarith))
          (inv_lt_one_of_one_lt₀ hR)).mul_left (cK4.norm * M_F * (qHermiteConst lam) ^ 4)
      rw [MeasureTheory.integral_tsum
        (f := fun (qs : Fin 4 → ℕ) (xs : Fin 4 → ℝ) => Real.exp (-((∑ i : Fin 4, qs i : ℕ) : ℝ) * θ) *
          qHermiteCoeff hl (nativeQCumulantDensity hl (k := 4)) qs *
          (fullDressedBasis4 lam idx.val (xs 0) (xs 1) (xs 2) (xs 3) * ∏ i : Fin 4, orthoQHermite lam (qs i) (xs i)))
        (fun qs => (qLaw_pi_integrable_of_continuousOn hl (continuousOn_const.mul
          ((fullDressedBasis4_continuousOn hl idx.val).mul (continuousOn_finset_prod _ fun i _ =>
            (orthoQHermite_continuous lam (qs i)).comp (continuous_apply i) |>.continuousOn)))).aestronglyMeasurable)
        (by
          have hfin : (∑' qs : Fin 4 → ℕ, ∫⁻ xs, ‖Real.exp (-((∑ i : Fin 4, qs i : ℕ) : ℝ) * θ) *
                qHermiteCoeff hl (nativeQCumulantDensity hl (k := 4)) qs *
                (fullDressedBasis4 lam idx.val (xs 0) (xs 1) (xs 2) (xs 3) *
                  ∏ i : Fin 4, orthoQHermite lam (qs i) (xs i))‖ₑ ∂(Measure.pi fun _ : Fin 4 => μ)) ≤
              ∑' qs : Fin 4 → ℕ, ENNReal.ofReal ((cK4.norm * M_F * (qHermiteConst lam) ^ 4) *
                ∏ i : Fin 4, (((qs i : ℝ) + 1) * R⁻¹ ^ (qs i))) := by
            refine ENNReal.tsum_le_tsum fun qs => ?_
            calc _ ≤ ∫⁻ _xs, ENNReal.ofReal ((cK4.norm * M_F * (qHermiteConst lam) ^ 4) *
                    ∏ i : Fin 4, (((qs i : ℝ) + 1) * R⁻¹ ^ (qs i))) ∂(Measure.pi fun _ : Fin 4 => μ) := by
                  refine lintegral_mono_ae ((qLaw_pi_ae_mem_Icc hl 4).mono fun xs hxs => ?_)
                  rw [← ofReal_norm_eq_enorm]; refine ENNReal.ofReal_le_ofReal ?_
                  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), Finset.abs_prod]
                  have hexp : Real.exp (-((∑ i : Fin 4, qs i : ℕ) : ℝ) * θ) ≤ 1 :=
                    Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (∑ i : Fin 4, qs i)])
                  have hc := cK4.orthoQHermite_inner_le hl hR.le qs
                  have hp : (∏ i : Fin 4, |orthoQHermite lam (qs i) (xs i)|) ≤
                      (qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((qs i : ℝ) + 1) := by
                    calc _ ≤ ∏ i : Fin 4, (qHermiteConst lam * ((qs i : ℝ) + 1)) :=
                          Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => orthoQHermite_abs_le hl (qs i) (hxs i)
                      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
                  calc _ ≤ 1 * (cK4.norm * R⁻¹ ^ (∑ i : Fin 4, qs i)) * (M_F * ((qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((qs i : ℝ) + 1))) :=
                        mul_le_mul (mul_le_mul hexp hc (abs_nonneg _) zero_le_one)
                          (mul_le_mul (hF_bd xs hxs) hp (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity))
                          (by positivity) (by positivity)
                    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
              _ = _ := by simp [Measure.pi_univ]
          exact ne_of_lt (hfin.trans_lt (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hbm]; exact ENNReal.ofReal_lt_top)))]
      refine tsum_congr fun qs => by rw [integral_const_mul]
    -- Third, expand `∫ fullDressedBasis4 * ∏ e_{qs_i}` using `cG4`!
    have hG4_int : ∀ qs : Fin 4 → ℕ,
        (∫ xs : Fin 4 → ℝ, fullDressedBasis4 lam idx.val (xs 0) (xs 1) (xs 2) (xs 3) *
          (∏ i : Fin 4, orthoQHermite lam (qs i) (xs i)) ∂(Measure.pi fun _ : Fin 4 => μ)) =
        ∑' ns : Fin 4 → ℕ, cG4.coeff ns * ∏ i : Fin 4,
          (∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * tripleQH hl r (idx.val i) (qs i)) := fun qs => by
      have hae : ∀ᵐ xs ∂(Measure.pi fun _ : Fin 4 => μ),
          fullDressedBasis4 lam idx.val (xs 0) (xs 1) (xs 2) (xs 3) * (∏ i : Fin 4, orthoQHermite lam (qs i) (xs i)) =
          ∑' ns : Fin 4 → ℕ, cG4.coeff ns * ∏ i : Fin 4,
            ((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam) *
              orthoQHermite lam (idx.val i) (xs i) * orthoQHermite lam (qs i) (xs i)) :=
        (qLaw_pi_ae_mem_Icc hl 4).mono fun xs hxs => by
          unfold fullDressedBasis4 orthoBasis4
          have hxs4 : ![xs 0, xs 1, xs 2, xs 3] = xs := by funext i; fin_cases i <;> rfl
          rw [hxs4, cG4.eq_eval xs hxs, ← tsum_mul_right, ← tsum_mul_right]
          refine tsum_congr fun ns => by
            rw [mul_assoc, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            congr 1; refine Finset.prod_congr rfl fun i _ => by ring
      rw [integral_congr_ae hae]
      let M_iq : ℝ := ∏ i : Fin 4, (qHermiteConst lam * ((idx.val i : ℝ) + 1) * (qHermiteConst lam * ((qs i : ℝ) + 1)))
      rw [MeasureTheory.integral_tsum
        (f := fun (ns : Fin 4 → ℕ) (xs : Fin 4 → ℝ) => cG4.coeff ns * ∏ i : Fin 4,
          ((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam) *
            orthoQHermite lam (idx.val i) (xs i) * orthoQHermite lam (qs i) (xs i)))
        (fun ns => (qLaw_pi_integrable_of_continuousOn hl (continuousOn_const.mul (continuousOn_finset_prod _ fun i _ =>
          ((((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).continuous.comp ((continuous_apply i).div_const _)).mul
            ((orthoQHermite_continuous lam (idx.val i)).comp (continuous_apply i))).mul
            ((orthoQHermite_continuous lam (qs i)).comp (continuous_apply i))).continuousOn))).aestronglyMeasurable)
        (by
          have hbm : Summable (fun ns : Fin 4 → ℕ => (|cG4.coeff ns| * R ^ (∑ i : Fin 4, ns i)) * M_iq) :=
            cG4.summable_weighted.mul_right M_iq
          have hfin : (∑' ns : Fin 4 → ℕ, ∫⁻ xs, ‖cG4.coeff ns * ∏ i : Fin 4,
                ((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam) *
                  orthoQHermite lam (idx.val i) (xs i) * orthoQHermite lam (qs i) (xs i))‖ₑ ∂(Measure.pi fun _ : Fin 4 => μ)) ≤
              ∑' ns : Fin 4 → ℕ, ENNReal.ofReal ((|cG4.coeff ns| * R ^ (∑ i : Fin 4, ns i)) * M_iq) := by
            refine ENNReal.tsum_le_tsum fun ns => ?_
            calc _ ≤ ∫⁻ _xs, ENNReal.ofReal ((|cG4.coeff ns| * R ^ (∑ i : Fin 4, ns i)) * M_iq) ∂(Measure.pi fun _ : Fin 4 => μ) := by
                  refine lintegral_mono_ae ((qLaw_pi_ae_mem_Icc hl 4).mono fun xs hxs => ?_)
                  rw [← ofReal_norm_eq_enorm]; refine ENNReal.ofReal_le_ofReal ?_
                  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
                  have hp : (∏ i : Fin 4, |(Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam) *
                        orthoQHermite lam (idx.val i) (xs i) * orthoQHermite lam (qs i) (xs i)|) ≤ M_iq := by
                    refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
                    rw [abs_mul, abs_mul]
                    have hT1 : |(Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam)| ≤ 1 :=
                      abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs i)
                    exact (mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) hT1 |>.trans (orthoQHermite_abs_le hl (idx.val i) (hxs i)))
                      (orthoQHermite_abs_le hl (qs i) (hxs i)) (abs_nonneg _) (by positivity))
                  exact mul_le_mul (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR.le)) hp (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
              _ = _ := by simp [Measure.pi_univ]
          exact ne_of_lt (hfin.trans_lt (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hbm]; exact ENNReal.ofReal_lt_top)))]
      refine tsum_congr fun ns => ?_
      rw [integral_const_mul]; congr 1
      rw [MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin 4 => μ)
        (f := fun i x => (Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (x / bohrRawRadius lam) *
          orthoQHermite lam (idx.val i) x * orthoQHermite lam (qs i) x)]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hae1 : ∀ᵐ x ∂μ, (Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (x / bohrRawRadius lam) *
            orthoQHermite lam (idx.val i) x * orthoQHermite lam (qs i) x =
          ∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r *
            (orthoQHermite lam r x * orthoQHermite lam (idx.val i) x * orthoQHermite lam (qs i) x) :=
        (qLaw_ae_mem_Icc hl).mono fun x hx => by
          rw [chebT_eq_sum_orthoQHermite hl (ns i) hx, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by unfold chebToQHCoeff; ring
      rw [integral_congr_ae hae1, MeasureTheory.integral_finset_sum (Finset.range (ns i + 1))
        (f := fun r x => chebToQHCoeff hl (ns i) r *
          (orthoQHermite lam r x * orthoQHermite lam (idx.val i) x * orthoQHermite lam (qs i) x))
        (fun r _ =>
          qLaw_integrable_of_continuousOn hl (continuous_const.mul
            (((orthoQHermite_continuous lam r).mul (orthoQHermite_continuous lam (idx.val i))).mul
              (orthoQHermite_continuous lam (qs i)))).continuousOn)]
      refine Finset.sum_congr rfl fun r _ => by rw [integral_const_mul]; rfl
    -- Now combine `hK4_expand`, `hqhc`, `hG4_int`, and Fubini on `(ns, ps, qs)`!
    rw [hK4_expand]
    let g3 (ns ps qs : Fin 4 → ℕ) : ℝ :=
      cG4.coeff ns * cK4.coeff ps * ∏ i : Fin 4,
        (chebToQHCoeff hl (ps i) (qs i) *
          (∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * native1DCoeff hl θ r (idx.val i) (qs i)))
    have hg3_abs : Summable (fun t : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × (Fin 4 → ℕ) => |g3 t.1.1 t.1.2 t.2|) := by
      -- For fixed `(ns, ps)`, `g3 ns ps qs = 0` unless `∀ i, qs i ≤ ps i` (by `chebToQHCoeff_eq_zero_of_lt`)!
      rw [summable_prod_of_nonneg (fun _ => abs_nonneg _)]
      have hfin_qs : ∀ ns ps : Fin 4 → ℕ,
          (∑' qs : Fin 4 → ℕ, |g3 ns ps qs|) ≤
            |cG4.coeff ns| * |cK4.coeff ps| *
              (qHermiteConst lam) ^ 4 * (∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 2) * (∏ i : Fin 4, ((ps i : ℝ) + 1)) := fun ns ps => by
        let box : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (ps i + 1)
        have hsupp : ∀ qs : Fin 4 → ℕ, qs ∉ box → |g3 ns ps qs| = 0 := fun qs hnot => by
          dsimp only [box] at hnot; rw [Fintype.mem_piFinset] at hnot; push_neg at hnot
          obtain ⟨i, hi⟩ := hnot; rw [Finset.mem_range, not_lt] at hi
          dsimp only [g3]
          have h0 : chebToQHCoeff hl (ps i) (qs i) = 0 := chebToQHCoeff_eq_zero_of_lt hl (by omega)
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, zero_mul]), mul_zero, abs_zero]
        rw [tsum_eq_sum hsupp]
        have hterm : ∀ qs ∈ box, |g3 ns ps qs| ≤
            |cG4.coeff ns| * |cK4.coeff ps| * (qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 2 := fun qs _ => by
          dsimp only [g3]; rw [abs_mul, abs_mul, Finset.abs_prod, mul_assoc (|cG4.coeff ns| * |cK4.coeff ps|)]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          calc ∏ i : Fin 4, |chebToQHCoeff hl (ps i) (qs i) * ∑ r ∈ Finset.range (ns i + 1),
                chebToQHCoeff hl (ns i) r * native1DCoeff hl θ r (idx.val i) (qs i)|
              ≤ ∏ i : Fin 4, (qHermiteConst lam * ((ns i : ℝ) + 1) ^ 2) := by
                refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
                rw [abs_mul]
                refine (mul_le_of_le_one_left (abs_nonneg _) (chebToQHCoeff_abs_le_one hl (ps i) (qs i))).trans ?_
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                calc ∑ r ∈ Finset.range (ns i + 1), |chebToQHCoeff hl (ns i) r * native1DCoeff hl θ r (idx.val i) (qs i)|
                    ≤ ∑ _r ∈ Finset.range (ns i + 1), (qHermiteConst lam * ((ns i : ℝ) + 1)) := by
                      refine Finset.sum_le_sum fun r hr => ?_
                      unfold native1DCoeff; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
                      have hexp : Real.exp (-θ * (qs i : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (qs i)])
                      have hrle : ((r : ℝ) + 1) ≤ (ns i : ℝ) + 1 := by
                        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); exact_mod_cast Nat.add_le_add_right this 1
                      calc _ ≤ 1 * (1 * (qHermiteConst lam * ((r : ℝ) + 1))) :=
                            mul_le_mul (chebToQHCoeff_abs_le_one hl (ns i) r)
                              (mul_le_mul hexp (tripleQH_abs_le hl r (idx.val i) (qs i)) (abs_nonneg _) zero_le_one)
                              (by positivity) zero_le_one
                        _ ≤ qHermiteConst lam * ((ns i : ℝ) + 1) := by rw [one_mul, one_mul]; gcongr
                  _ = qHermiteConst lam * ((ns i : ℝ) + 1) ^ 2 := by
                      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
            _ = (qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 2 := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        calc ∑ qs ∈ box, |g3 ns ps qs|
            ≤ ∑ _qs ∈ box, (|cG4.coeff ns| * |cK4.coeff ps| * (qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 2) :=
              Finset.sum_le_sum hterm
          _ = (box.card : ℝ) * (|cG4.coeff ns| * |cK4.coeff ps| * (qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = _ := by
              have hcard : (box.card : ℝ) = ∏ i : Fin 4, ((ps i : ℝ) + 1) := by
                dsimp only [box]; rw [Fintype.card_piFinset]; push_cast
                refine Finset.prod_congr rfl fun i _ => by simp
              rw [hcard]; ring
      refine ⟨fun p => ?_, ?_⟩
      · refine summable_of_ne_finset_zero (s := Fintype.piFinset fun i => Finset.range (p.2 i + 1)) fun qs hnot => ?_
        rw [Fintype.mem_piFinset] at hnot; push_neg at hnot
        obtain ⟨i, hi⟩ := hnot; rw [Finset.mem_range, not_lt] at hi
        dsimp only [g3]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [chebToQHCoeff_eq_zero_of_lt hl (by omega), zero_mul]),
          mul_zero, abs_zero]
      · refine (((hsum_cheb cG4 2).mul_of_nonneg (hsum_cheb cK4 1) (fun _ => by positivity) (fun _ => by positivity)).mul_left
          ((qHermiteConst lam) ^ 4)).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) fun p =>
          (hfin_qs p.1 p.2).trans_eq (by ring)
    have hsum_qs_eq : ∀ p : (Fin 4 → ℕ) × (Fin 4 → ℕ),
        term_N idx p.1 p.2 = ∑' qs : Fin 4 → ℕ, g3 p.1 p.2 qs := fun ⟨ns, ps⟩ => by
      let box : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (ps i + 1)
      have hsupp : ∀ qs : Fin 4 → ℕ, qs ∉ box → g3 ns ps qs = 0 := fun qs hnot => by
        dsimp only [box] at hnot; rw [Fintype.mem_piFinset] at hnot; push_neg at hnot
        obtain ⟨i, hi⟩ := hnot; rw [Finset.mem_range, not_lt] at hi
        dsimp only [g3]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [chebToQHCoeff_eq_zero_of_lt hl (by omega), zero_mul]), mul_zero]
      rw [tsum_eq_sum hsupp]; dsimp only [term_N, g3]
      rw [← Finset.mul_sum]; congr 1
      dsimp only [box]
      rw [← Finset.prod_univ_sum (t := fun i : Fin 4 => Finset.range (ps i + 1))
        (f := fun i q => chebToQHCoeff hl (ps i) q *
          ∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * native1DCoeff hl θ r (idx.val i) q)]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [B1D]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    have hsum_np_eq : ∀ qs : Fin 4 → ℕ,
        Real.exp (-((∑ i : Fin 4, qs i : ℕ) : ℝ) * θ) *
          qHermiteCoeff hl (nativeQCumulantDensity hl (k := 4)) qs *
          (∫ xs : Fin 4 → ℝ, fullDressedBasis4 lam idx.val (xs 0) (xs 1) (xs 2) (xs 3) *
            (∏ i : Fin 4, orthoQHermite lam (qs i) (xs i)) ∂(Measure.pi fun _ : Fin 4 => μ)) =
        ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ), g3 p.1 p.2 qs := fun qs => by
      rw [hqhc qs, hG4_int qs]
      have hs1 : Summable (fun ns : Fin 4 → ℕ => ‖cG4.coeff ns * ∏ i : Fin 4,
          (∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * tripleQH hl r (idx.val i) (qs i))‖) := by
        refine ((hsum_cheb cG4 2).mul_left ((qHermiteConst lam) ^ 4)).of_nonneg_of_le (fun _ => norm_nonneg _) fun ns => ?_
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
        have hp : (∏ i : Fin 4, |∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * tripleQH hl r (idx.val i) (qs i)|) ≤
            (qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 2 := by
          calc _ ≤ ∏ i : Fin 4, (qHermiteConst lam * ((ns i : ℝ) + 1) ^ 2) := by
                refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
                calc ∑ r ∈ Finset.range (ns i + 1), |chebToQHCoeff hl (ns i) r * tripleQH hl r (idx.val i) (qs i)|
                    ≤ ∑ _r ∈ Finset.range (ns i + 1), (qHermiteConst lam * ((ns i : ℝ) + 1)) := by
                      refine Finset.sum_le_sum fun r hr => ?_
                      rw [abs_mul]
                      have hrle : ((r : ℝ) + 1) ≤ (ns i : ℝ) + 1 := by
                        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); exact_mod_cast Nat.add_le_add_right this 1
                      calc _ ≤ 1 * (qHermiteConst lam * ((r : ℝ) + 1)) :=
                            mul_le_mul (chebToQHCoeff_abs_le_one hl (ns i) r) (tripleQH_abs_le hl r (idx.val i) (qs i)) (abs_nonneg _) zero_le_one
                        _ ≤ qHermiteConst lam * ((ns i : ℝ) + 1) := by rw [one_mul]; gcongr
                  _ = qHermiteConst lam * ((ns i : ℝ) + 1) ^ 2 := by
                      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
            _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        calc |cG4.coeff ns| * _ ≤ |cG4.coeff ns| * ((qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left hp (abs_nonneg _)
          _ = _ := by ring
      have hs2 : Summable (fun ps : Fin 4 → ℕ => ‖cK4.coeff ps * ∏ i : Fin 4, chebToQHCoeff hl (ps i) (qs i)‖) := by
        refine cK4.summable_weighted.of_nonneg_of_le (fun _ => norm_nonneg _) fun ps => ?_
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
        have hp : (∏ i : Fin 4, |chebToQHCoeff hl (ps i) (qs i)|) ≤ 1 :=
          Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (ps i) (qs i)
        exact (mul_le_of_le_one_right (abs_nonneg _) hp).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR.le))
      have htsum_mul : (∑' ps : Fin 4 → ℕ, cK4.coeff ps * ∏ i : Fin 4, chebToQHCoeff hl (ps i) (qs i)) *
            (∑' ns : Fin 4 → ℕ, cG4.coeff ns * ∏ i : Fin 4, ∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * tripleQH hl r (idx.val i) (qs i)) =
          ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ),
            (cG4.coeff p.1 * ∏ i : Fin 4, ∑ r ∈ Finset.range (p.1 i + 1), chebToQHCoeff hl (p.1 i) r * tripleQH hl r (idx.val i) (qs i)) *
            (cK4.coeff p.2 * ∏ i : Fin 4, chebToQHCoeff hl (p.2 i) (qs i)) := by
        rw [mul_comm, tsum_mul_tsum_of_summable_norm hs1 hs2]
      rw [mul_assoc, htsum_mul, ← tsum_mul_left]
      refine tsum_congr fun ⟨ns, ps⟩ => ?_
      dsimp only [g3]; unfold native1DCoeff
      have hexp : Real.exp (-((∑ i : Fin 4, qs i : ℕ) : ℝ) * θ) = ∏ i : Fin 4, Real.exp (-θ * (qs i : ℝ)) := by
        rw [← Real.exp_sum]; congr 1; push_cast; rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp]
      have hprod_eq : (∏ i : Fin 4, Real.exp (-θ * (qs i : ℝ))) *
            (∏ i : Fin 4, ∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * tripleQH hl r (idx.val i) (qs i)) *
            (∏ i : Fin 4, chebToQHCoeff hl (ps i) (qs i)) =
          ∏ i : Fin 4, (chebToQHCoeff hl (ps i) (qs i) *
            ∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * (Real.exp (-θ * (qs i : ℝ)) * tripleQH hl r (idx.val i) (qs i))) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      calc (∏ i : Fin 4, Real.exp (-θ * (qs i : ℝ))) *
            (cG4.coeff ns * (∏ i : Fin 4, ∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * tripleQH hl r (idx.val i) (qs i)) *
             (cK4.coeff ps * ∏ i : Fin 4, chebToQHCoeff hl (ps i) (qs i)))
          = cG4.coeff ns * cK4.coeff ps * ((∏ i : Fin 4, Real.exp (-θ * (qs i : ℝ))) *
              (∏ i : Fin 4, ∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * tripleQH hl r (idx.val i) (qs i)) *
              (∏ i : Fin 4, chebToQHCoeff hl (ps i) (qs i))) := by ring
        _ = _ := by rw [hprod_eq]
    simp_rw [hsum_qs_eq, hsum_np_eq]
    have hnorm_g3 : Summable (Function.uncurry fun (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) (qs : Fin 4 → ℕ) => g3 p.1 p.2 qs) :=
      (hg3_abs.congr fun _ => (Real.norm_eq_abs _).symm).of_norm
    have hrow : ∀ p : (Fin 4 → ℕ) × (Fin 4 → ℕ), Summable (fun qs : Fin 4 → ℕ => g3 p.1 p.2 qs) := fun p =>
      (((summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp hg3_abs).1 p |>.congr fun _ => (Real.norm_eq_abs _).symm).of_norm
    have hcol : ∀ qs : Fin 4 → ℕ, Summable (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) => g3 p.1 p.2 qs) := fun qs =>
      (((summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp hg3_abs.prod_symm).1 qs |>.congr fun _ => (Real.norm_eq_abs _).symm).of_norm
    exact Summable.tsum_comm' hnorm_g3.prod_symm hcol hrow
  -- Bound 1: `hsNorm s (F_M - F_N) ≤ 4 * C_2 * M_A^3 * SG_s * SK_s * θ^{-(4s+11)} * (d_0^2 + τ⁻¹)` (ZERO `h` loss!!).
  have hbd_MN : hsNorm s (F_M - F_N) ≤
      4 * C_2 * M_A ^ 3 * SG_s * SK_s * θ ^ (-(4 * s + 11 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) := by
    refine (hsNorm_le_sum_weighted (F_M - F_N)).trans ?_
    have hidx_step : ∀ idx : HeadIdx4 h, stdWeight s idx.val * ‖F_M idx - F_N idx‖ ≤
        ∑' q : (Fin 4 → ℕ) × (Fin 4 → ℕ), stdWeight s idx.val * |term_M idx q.1 q.2 - term_N idx q.1 q.2| := fun idx => by
      dsimp only [F_M, F_N]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        ← (hsum_M idx |>.congr fun _ => (Real.norm_eq_abs _).symm).of_norm.tsum_sub
          (hsum_N idx |>.congr fun _ => (Real.norm_eq_abs _).symm).of_norm]
      have hsub_s : Summable (fun q : (Fin 4 → ℕ) × (Fin 4 → ℕ) => ‖term_M idx q.1 q.2 - term_N idx q.1 q.2‖) :=
        ((hsum_M idx).add (hsum_N idx)).of_nonneg_of_le (fun _ => norm_nonneg _) fun q => by
          rw [Real.norm_eq_abs]; exact abs_sub _ _
      rw [← Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsub_s).trans_eq
        (tsum_congr fun _ => Real.norm_eq_abs _)) (stdWeight_pos s idx.val).le).trans_eq ?_
      rw [tsum_mul_left]
    have hsum_sub_w : ∀ idx : HeadIdx4 h, Summable (fun q : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
        stdWeight s idx.val * |term_M idx q.1 q.2 - term_N idx q.1 q.2|) := fun idx =>
      (((hsum_M idx).add (hsum_N idx)).of_nonneg_of_le (fun _ => abs_nonneg _) fun q => abs_sub _ _).mul_left _
    refine (Finset.sum_le_sum fun idx _ => hidx_step idx).trans ?_
    rw [← Summable.tsum_finsetSum fun idx _ => hsum_sub_w idx]
    have hq_le : ∀ q : (Fin 4 → ℕ) × (Fin 4 → ℕ),
        (∑ idx : HeadIdx4 h, stdWeight s idx.val * |term_M idx q.1 q.2 - term_N idx q.1 q.2|) ≤
          (4 * C_2 * M_A ^ 3 * θ ^ (-(4 * s + 11 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) *
            ((|cG4.coeff q.1| * ∏ i : Fin 4, ((q.1 i : ℝ) + 1) ^ (s + 3)) *
             (|cK4.coeff q.2| * ∏ i : Fin 4, ((q.2 i : ℝ) + 1) ^ (s + 4))) := fun ⟨ns, ps⟩ => by
      let emb : HeadIdx4 h ↪ (Fin 4 → Fin (h + 1)) :=
        ⟨fun idx i => ⟨idx.val i, Nat.lt_succ_of_le
          ((Finset.single_le_sum (f := fun t => idx.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
            (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property))⟩,
         fun a b hab => Subtype.ext (funext fun i => congrArg Fin.val (congrFun hab i))⟩
      have h4tele : ∀ (a b : Fin 4 → ℝ),
          |∏ i : Fin 4, a i - ∏ i : Fin 4, b i| ≤
            |a 0 - b 0| * |a 1| * |a 2| * |a 3| + |b 0| * |a 1 - b 1| * |a 2| * |a 3| +
            |b 0| * |b 1| * |a 2 - b 2| * |a 3| + |b 0| * |b 1| * |b 2| * |a 3 - b 3| := fun a b => by
        have heq : ∏ i : Fin 4, a i - ∏ i : Fin 4, b i =
            (a 0 - b 0) * a 1 * a 2 * a 3 + b 0 * (a 1 - b 1) * a 2 * a 3 +
            b 0 * b 1 * (a 2 - b 2) * a 3 + b 0 * b 1 * b 2 * (a 3 - b 3) := by
          rw [Fin.prod_univ_four, Fin.prod_univ_four]; ring
        rw [heq]
        have htri4 : ∀ u0 u1 u2 u3 : ℝ, |u0 + u1 + u2 + u3| ≤ |u0| + |u1| + |u2| + |u3| := fun u0 u1 u2 u3 =>
          (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
        exact (htri4 _ _ _ _).trans_eq (by simp only [abs_mul])
      have hsub : ∀ g : Fin 4 → ℕ → ℝ, (∀ i m, 0 ≤ g i m) →
          (∑ idx : HeadIdx4 h, ∏ i : Fin 4, g i (idx.val i)) ≤
            ∏ i : Fin 4, ∑ m ∈ Finset.range (h + 1), g i m := fun g hgnn => by
        have hImg : (∑ idx : HeadIdx4 h, ∏ i : Fin 4, g i (idx.val i)) =
            ∑ ms ∈ Finset.univ.image emb, ∏ i : Fin 4, g i (ms i).val :=
          (Finset.sum_image (f := fun ms : Fin 4 → Fin (h + 1) => ∏ i : Fin 4, g i (ms i).val)
            fun _ _ _ _ h' => emb.injective h').symm
        rw [hImg]
        refine (Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => hgnn _ _).trans_eq ?_
        rw [← Fintype.prod_sum (f := fun (i : Fin 4) (m : Fin (h + 1)) => g i m.val)]
        refine Finset.prod_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (g i) (h + 1)
      have hA_b : ∀ i : Fin 4, (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |A1D (ns i) (ps i) m|) ≤
          M_A * ((ns i : ℝ) + 1) ^ (s + 3) * ((ps i : ℝ) + 1) ^ (s + 4) * θ ^ (-(s + 2 : ℤ)) := fun i => by
        have hp14 : ((ps i : ℝ) + 1) ≤ ((ps i : ℝ) + 1) ^ (s + 4) := by
          simpa only [pow_one] using pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ps i)] : (1 : ℝ) ≤ (ps i : ℝ) + 1) (by omega : 1 ≤ s + 4)
        have hθnn : (0 : ℝ) ≤ θ ^ (-(s + 2 : ℤ)) := zpow_nonneg hθpos.le _
        exact (hA1D_l1 (ns i) (ps i)).trans (by gcongr)
      have hB_b : ∀ i : Fin 4, (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |B1D (ns i) (ps i) m|) ≤
          M_A * ((ns i : ℝ) + 1) ^ (s + 3) * ((ps i : ℝ) + 1) ^ (s + 4) * θ ^ (-(s + 2 : ℤ)) := fun i => by
        have hp14 : ((ps i : ℝ) + 1) ^ (s + 1) ≤ ((ps i : ℝ) + 1) ^ (s + 4) :=
          pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ps i)] : (1 : ℝ) ≤ (ps i : ℝ) + 1) (by omega)
        exact (hB1D_l1 (ns i) (ps i)).trans
          (le_mul_of_one_le_right (by positivity) h1le_θ |>.trans' (by gcongr))
      have hD_b : ∀ i : Fin 4, (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s * |A1D (ns i) (ps i) m - B1D (ns i) (ps i) m|) ≤
          C_2 * ((ns i : ℝ) + 1) ^ (s + 3) * ((ps i : ℝ) + 1) ^ (s + 4) * θ ^ (-(s + 4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) := fun i => by
        have hp44 : ((ps i : ℝ) + 1) ^ 4 ≤ ((ps i : ℝ) + 1) ^ (s + 4) :=
          pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ps i)] : (1 : ℝ) ≤ (ps i : ℝ) + 1) (by omega)
        have hθnn : (0 : ℝ) ≤ θ ^ (-(s + 4 : ℤ)) := zpow_nonneg hθpos.le _
        have hdnn : 0 ≤ coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹ := by positivity
        exact (hAB1D_diff (ns i) (ps i)).trans (by gcongr)
      have hθ_comb : θ ^ (-(s + 4 : ℤ)) * (θ ^ (-(s + 2 : ℤ))) ^ 3 ≤ θ ^ (-(4 * s + 11 : ℤ)) := by
        rw [← zpow_natCast (θ ^ _), ← _root_.zpow_mul, ← zpow_add₀ hθpos.ne']
        have hexp : -(s + 4 : ℤ) + -(s + 2 : ℤ) * (3 : ℕ) = -(4 * s + 10 : ℤ) := by omega
        rw [hexp, show -(4 * s + 10 : ℤ) = -((4 * s + 10 : ℕ) : ℤ) by omega,
          show -(4 * s + 11 : ℤ) = -((4 * s + 11 : ℕ) : ℤ) by omega,
          _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
        exact pow_le_pow_right₀ ((one_le_inv₀ hθpos).mpr hθ1) (by omega)
      have hslice : ∀ k : Fin 4,
          (∑ idx : HeadIdx4 h, ∏ i : Fin 4, (((idx.val i : ℝ) + 1) ^ s *
            if i = k then |A1D (ns i) (ps i) (idx.val i) - B1D (ns i) (ps i) (idx.val i)|
            else if i < k then |B1D (ns i) (ps i) (idx.val i)| else |A1D (ns i) (ps i) (idx.val i)|)) ≤
          C_2 * M_A ^ 3 * θ ^ (-(4 * s + 11 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) *
            (∏ i : Fin 4, ((ns i : ℝ) + 1) ^ (s + 3)) * (∏ i : Fin 4, ((ps i : ℝ) + 1) ^ (s + 4)) := fun k => by
        refine (hsub (fun i m => ((m : ℝ) + 1) ^ s *
            if i = k then |A1D (ns i) (ps i) m - B1D (ns i) (ps i) m|
            else if i < k then |B1D (ns i) (ps i) m| else |A1D (ns i) (ps i) m|)
          fun i m => by dsimp only; split_ifs <;> positivity).trans ?_
        have hf : ∀ i : Fin 4, (∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ s *
              (if i = k then |A1D (ns i) (ps i) m - B1D (ns i) (ps i) m|
               else if i < k then |B1D (ns i) (ps i) m| else |A1D (ns i) (ps i) m|)) ≤
            (if i = k then C_2 * θ ^ (-(s + 4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) else M_A * θ ^ (-(s + 2 : ℤ))) *
              (((ns i : ℝ) + 1) ^ (s + 3) * ((ps i : ℝ) + 1) ^ (s + 4)) := fun i => by
          by_cases hik : i = k
          · subst hik; simp only [↓reduceIte]; exact (hD_b i).trans_eq (by ring)
          · by_cases hlt : i < k
            · simp only [hik, hlt, ↓reduceIte]; exact (hB_b i).trans_eq (by ring)
            · simp only [hik, hlt, ↓reduceIte]; exact (hA_b i).trans_eq (by ring)
        refine (Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) fun i _ => hf i).trans ?_
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        have hconst : (∏ i : Fin 4, if i = k then C_2 * θ ^ (-(s + 4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)
              else M_A * θ ^ (-(s + 2 : ℤ))) =
            (C_2 * θ ^ (-(s + 4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) * (M_A * θ ^ (-(s + 2 : ℤ))) ^ 3 := by
          fin_cases k <;> simp [Fin.prod_univ_four] <;> ring
        rw [hconst]
        have hc_le : (C_2 * θ ^ (-(s + 4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) * (M_A * θ ^ (-(s + 2 : ℤ))) ^ 3 ≤
            C_2 * M_A ^ 3 * θ ^ (-(4 * s + 11 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) := by
          rw [mul_pow]
          have heq : (C_2 * θ ^ (-(s + 4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) * (M_A ^ 3 * (θ ^ (-(s + 2 : ℤ))) ^ 3) =
              C_2 * M_A ^ 3 * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) * (θ ^ (-(s + 4 : ℤ)) * (θ ^ (-(s + 2 : ℤ))) ^ 3) := by ring
          rw [heq]
          exact (mul_le_mul_of_nonneg_left hθ_comb (by positivity)).trans_eq (by ring)
        exact (mul_le_mul_of_nonneg_right hc_le (by positivity)).trans_eq (by ring)
      have hsum_idx : (∑ idx : HeadIdx4 h, stdWeight s idx.val * |term_M idx ns ps - term_N idx ns ps|) ≤
          |cG4.coeff ns| * |cK4.coeff ps| *
            ∑ k : Fin 4, ∑ idx : HeadIdx4 h, ∏ i : Fin 4, (((idx.val i : ℝ) + 1) ^ s *
              if i = k then |A1D (ns i) (ps i) (idx.val i) - B1D (ns i) (ps i) (idx.val i)|
              else if i < k then |B1D (ns i) (ps i) (idx.val i)| else |A1D (ns i) (ps i) (idx.val i)|) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun idx _ => ?_
        dsimp only [term_M, term_N]
        have hlhs : stdWeight s idx.val *
              |cG4.coeff ns * cK4.coeff ps * ∏ i, A1D (ns i) (ps i) (idx.val i) -
               cG4.coeff ns * cK4.coeff ps * ∏ i, B1D (ns i) (ps i) (idx.val i)| =
            (|cG4.coeff ns| * |cK4.coeff ps|) * (stdWeight s idx.val *
              |∏ i, A1D (ns i) (ps i) (idx.val i) - ∏ i, B1D (ns i) (ps i) (idx.val i)|) := by
          rw [← mul_sub, abs_mul, abs_mul]; ring
        rw [hlhs]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        have h1 := h4tele (fun i => A1D (ns i) (ps i) (idx.val i)) (fun i => B1D (ns i) (ps i) (idx.val i))
        refine (mul_le_mul_of_nonneg_left h1 (stdWeight_pos s idx.val).le).trans_eq ?_
        unfold stdWeight
        simp only [Fin.sum_univ_four, Fin.prod_univ_four, Fin.isValue, Fin.lt_def, Fin.ext_iff,
          Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
        norm_num; ring
      refine hsum_idx.trans ?_
      have hsum4 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) fun k _ => hslice k
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum4
      exact (mul_le_mul_of_nonneg_left hsum4 (by positivity)).trans_eq (by ring)
    refine (Summable.tsum_le_tsum hq_le (summable_sum fun idx _ => hsum_sub_w idx) (hsum_MN_maj.mul_left _)).trans ?_
    rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm
      ((hsum_cheb cG4 (s + 3)).congr fun ns => (Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity))).symm)
      ((hsum_cheb cK4 (s + 4)).congr fun ps => (Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity))).symm)]
    dsimp only [SG_s, SK_s]; ring_nf; exact le_rfl
  -- Bound 2: `hsNorm s (F_act - F_M) ≤ 4 * C_f * (M_1 + 1)^3 * SG_f * cK4.norm * (h+1)^{4s+18} * d_fine`!
  -- Notice `F_act - F_M` is literally the `d_fine` bound from `pm_pos_4d_dressed_hs_le` applied to `Δ = nativeCumulantCellAvg`
  -- WITHOUT `projEntryNorm Δ` (using `‖nativeCumulantCellAvg‖ ≤ cK4.norm` AND `J₀⁻⁴` from the 4 `T_act`/`T_mod` factors!!)!
  have hbd_actM : hsNorm s (F_act - F_M) ≤
      4 * C_f * (M_1 + 1) ^ 3 * SG_f * cK4.norm * ((h : ℝ) + 1) ^ (4 * s + 18) * coarseMeshDiam hl hJ := by
    -- First identify `F_M idx` with the `ns`-sum of `∑ αs, nativeCumulantCellAvg αs * ∏_i ∑_r chebToQHCoeff * T_mod`!
    have hFM_eq : ∀ idx : HeadIdx4 h, F_M idx =
        ∑' ns : Fin 4 → ℕ, (cG4.coeff ns : ℂ) * ∑ αs : Fin 4 → Fin J₀,
          nativeCumulantCellAvg hl hJ₀ 4 αs *
          ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_mod (αs i) r (idx.val i) : ℝ) : ℂ) := fun idx => by
      dsimp only [F_M]
      have hsw := (hsum_M idx |>.congr fun _ => (Real.norm_eq_abs _).symm).of_norm
      rw [Summable.tsum_prod' hsw (fun ns =>
        (((summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp (hsum_M idx)).1 ns |>.congr fun _ => (Real.norm_eq_abs _).symm).of_norm),
        Complex.ofReal_tsum]
      refine tsum_congr fun ns => ?_
      have hps_sum : Summable (fun ps : Fin 4 → ℕ => |term_M idx ns ps|) :=
        ((summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp (hsum_M idx)).1 ns
      rw [Complex.ofReal_tsum]
      have hps_rew : ∀ ps : Fin 4 → ℕ, (term_M idx ns ps : ℂ) =
          (cG4.coeff ns : ℂ) * ∑ αs : Fin 4 → Fin J₀,
            ((cK4.coeff ps * ∏ i : Fin 4, cellCheb hl hJ₀ (ps i) (αs i) : ℝ) : ℂ) *
            ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_mod (αs i) r (idx.val i) : ℝ) : ℂ) := fun ps => by
        dsimp only [term_M]; push_cast
        rw [Finset.mul_sum]
        have hprod_A : (∏ i : Fin 4, (A1D (ns i) (ps i) (idx.val i) : ℂ)) =
            ∑ αs : Fin 4 → Fin J₀, (∏ i : Fin 4, (cellCheb hl hJ₀ (ps i) (αs i) : ℂ)) *
              ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_mod (αs i) r (idx.val i) : ℝ) : ℂ) := by
          have h1d : ∀ i : Fin 4, (A1D (ns i) (ps i) (idx.val i) : ℂ) =
              ∑ α : Fin J₀, (cellCheb hl hJ₀ (ps i) α : ℂ) *
                ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_mod α r (idx.val i) : ℝ) : ℂ) := fun i => by
            simp_rw [← Complex.ofReal_mul]; rw [← Complex.ofReal_sum]; congr 1
            dsimp only [A1D]; simp_rw [cellCheb_eq_sum_cellProbAvg hl hJ₀]
            have hsw1 : (∑ r ∈ Finset.range (ns i + 1), ∑ q ∈ Finset.range (ps i + 1),
                  chebToQHCoeff hl (ns i) r * chebToQHCoeff hl (ps i) q *
                    ∑ α : Fin J₀, T_mod α r (idx.val i) * cellProbAvg hl hJ₀ α (orthoQHermite lam q)) =
                ∑ α : Fin J₀, ∑ r ∈ Finset.range (ns i + 1), ∑ q ∈ Finset.range (ps i + 1),
                  chebToQHCoeff hl (ns i) r * chebToQHCoeff hl (ps i) q *
                    (T_mod α r (idx.val i) * cellProbAvg hl hJ₀ α (orthoQHermite lam q)) := by
              simp_rw [Finset.mul_sum]
              trans (∑ r ∈ Finset.range (ns i + 1), ∑ α : Fin J₀, ∑ q ∈ Finset.range (ps i + 1),
                chebToQHCoeff hl (ns i) r * chebToQHCoeff hl (ps i) q *
                  (T_mod α r (idx.val i) * cellProbAvg hl hJ₀ α (orthoQHermite lam q)))
              · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
              · exact Finset.sum_comm
            rw [hsw1]; refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
          simp_rw [h1d]; rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun αs _ => Finset.prod_mul_distrib
        rw [hprod_A, Finset.mul_sum]
        refine Finset.sum_congr rfl fun αs _ => by push_cast; ring
      simp_rw [hps_rew]
      have hsumm_c : ∀ αs : Fin 4 → Fin J₀, Summable (fun ps : Fin 4 → ℕ =>
          (cG4.coeff ns : ℂ) * ((cK4.coeff ps * ∏ i : Fin 4, cellCheb hl hJ₀ (ps i) (αs i) : ℝ) : ℂ) *
            ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_mod (αs i) r (idx.val i) : ℝ) : ℂ)) := fun αs => by
        have hc : Summable (fun ps : Fin 4 → ℕ => ((cK4.coeff ps * ∏ i : Fin 4, cellCheb hl hJ₀ (ps i) (αs i) : ℝ) : ℂ)) := by
          have hreal : Summable (fun ps : Fin 4 → ℕ => cK4.coeff ps * ∏ i : Fin 4, cellCheb hl hJ₀ (ps i) (αs i)) := by
            refine cK4.summable_weighted.of_norm_bounded fun ps => ?_
            rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
            have hcell : (∏ i : Fin 4, |cellCheb hl hJ₀ (ps i) (αs i)|) ≤ 1 :=
              Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => by
                unfold cellCheb
                exact cellProbAvg_abs_le hl hJ₀ (αs i) zero_le_one
                  ((Polynomial.Chebyshev.T ℝ (ps i : ℤ)).continuous.comp (continuous_id.div_const _)).aestronglyMeasurable
                  fun x hx => abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact coarseCellSet_subset_Icc hl hJ₀ (αs i) hx)
            exact (mul_le_of_le_one_right (abs_nonneg _) hcell).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR.le))
          exact (Complex.ofRealCLM.hasSum hreal.hasSum).summable
        exact (hc.mul_left _).mul_right _
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Summable.tsum_finsetSum fun αs _ => hsumm_c αs]
      refine Finset.sum_congr rfl fun αs _ => ?_
      rw [tsum_mul_right, tsum_mul_left, nativeCumulantCellAvg_eq_tsum_cheb hl hJ₀ (by omega), Complex.ofReal_tsum]
    -- Now compare `F_act idx` and `F_M idx` term-by-term in `ns` using `J₀⁻⁴ * ∑_{αs} cK4.norm = cK4.norm`!
    -- Reuse the exact same `hT_act_bd`, `hT_mod_bd'`, `hfac_diff_bd` pattern as in `pm_pos_4d_dressed_hs_le`!
    -- Notice `hsNorm_le_sum_weighted` + `‖nativeCumulantCellAvg αs‖ ≤ cK4.norm` + `∑_{αs : Fin 4 → Fin J₀} (J₀⁻¹)^4 = 1`!
    have hmi_le : ∀ (idx : HeadIdx4 h) (i : Fin 4), ((idx.val i : ℝ) + 1) ≤ (h : ℝ) + 1 := fun idx i => by
      have h1 : idx.val i ≤ h :=
        (Finset.single_le_sum (f := fun t => idx.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property)
      exact_mod_cast Nat.add_le_add_right h1 1
    -- Express `F_act idx` as the `ns`-tsum (same 10-line expansion as above, specializing `Δ = nativeCumulantCellAvg`)!
    let t_act (idx : HeadIdx4 h) (ns : Fin 4 → ℕ) : ℂ :=
      (cG4.coeff ns : ℂ) * ∑ αs : Fin 4 → Fin J₀, nativeCumulantCellAvg hl hJ₀ 4 αs *
        ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_act (αs i) r (idx.val i) : ℝ) : ℂ)
    let t_mod (idx : HeadIdx4 h) (ns : Fin 4 → ℕ) : ℂ :=
      (cG4.coeff ns : ℂ) * ∑ αs : Fin 4 → Fin J₀, nativeCumulantCellAvg hl hJ₀ 4 αs *
        ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_mod (αs i) r (idx.val i) : ℝ) : ℂ)
    -- Both `T_act` and `T_mod` carry `(J₀ : ℝ)⁻¹` in each of the 4 coordinates, cancelling `J₀^4` from `∑ αs`!
    have hT_act_bd : ∀ (α : Fin J₀) (r m : ℕ), |T_act α r m| ≤ M_1 * ((r : ℝ) + 1) * ((m : ℝ) + 1) * (J₀ : ℝ)⁻¹ := by
      intro α r m; dsimp only [T_act, M_1]
      have hsum_wt : (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a)) ≤ (J₀ : ℝ)⁻¹ :=
        wtPM_pos_sum_new_le hl hJ₀ hJ hτ0 hb α
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
              ((qHermiteConst lam * ((r : ℝ) + 1)) * (qHermiteConst lam * ((m : ℝ) + 1))) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb (α, a)), mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (orthoQHermite_abs_le hl r (newCellRep_mem hl hJ a))
              (orthoQHermite_abs_le hl m (newCellRep_mem hl hJ a)) (abs_nonneg _) (by positivity))
              (wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb (α, a))
        _ = (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a)) * ((qHermiteConst lam * ((r : ℝ) + 1)) * (qHermiteConst lam * ((m : ℝ) + 1))) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ _ := (mul_le_mul_of_nonneg_right hsum_wt (by positivity)).trans_eq (by ring)
    have hT_mod_bd' : ∀ (α : Fin J₀) (r m : ℕ), |T_mod α r m| ≤ M_1 * ((r : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ := by
      intro α r m; dsimp only [T_mod, pmCellCoeff, M_1]
      have havg : ∀ k : ℕ, |cellProbAvg hl hJ₀ α (orthoQHermite lam k)| ≤ qHermiteConst lam * ((k : ℝ) + 1) :=
        fun k => cellProbAvg_abs_le hl hJ₀ α (by positivity) (orthoQHermite_continuous lam k).aestronglyMeasurable
          fun x hx => orthoQHermite_abs_le hl k (coarseCellSet_subset_Icc hl hJ₀ α hx)
      have hpm_le1 : ∀ k : ℕ, |poissonMehlerEigen τ b k - Real.exp (-τ)| ≤ 1 := fun k => by
        have h1 : poissonMehlerEigen τ b k - Real.exp (-τ) =
            ∑' j : ℕ, poissonWeight τ (j + 1) * Real.exp (-((j + 1 : ℕ) : ℝ) * b * (k : ℝ)) := by
          have hs : Summable (fun j : ℕ => poissonWeight τ j * Real.exp (-(j : ℝ) * b * (k : ℝ))) :=
            (poissonWeight_summable τ).of_nonneg_of_le (fun _ => mul_nonneg (poissonWeight_nonneg hτ0 _) (Real.exp_pos _).le)
              (fun j => mul_le_of_le_one_right (poissonWeight_nonneg hτ0 _)
                (Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ (j : ℝ) * b * (k : ℝ) by positivity])))
          unfold poissonMehlerEigen; rw [hs.tsum_eq_zero_add]
          simp only [poissonWeight, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
            Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, add_sub_cancel_left]
        rw [h1, abs_of_nonneg (tsum_nonneg fun j => mul_nonneg (poissonWeight_nonneg hτ0 _) (Real.exp_pos _).le)]
        have hhs : Summable (fun j : ℕ => poissonWeight τ (j + 1) * Real.exp (-((j + 1 : ℕ) : ℝ) * b * (k : ℝ))) :=
          ((poissonWeight_summable τ).comp_injective Nat.succ_injective).of_nonneg_of_le
            (fun _ => mul_nonneg (poissonWeight_nonneg hτ0 _) (Real.exp_pos _).le)
            (fun j => mul_le_of_le_one_right (poissonWeight_nonneg hτ0 _)
              (Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * b * (k : ℝ) by positivity])))
        refine (hhs.tsum_le_tsum (fun j => mul_le_of_le_one_right (poissonWeight_nonneg hτ0 _)
          (Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * b * (k : ℝ) by positivity])))
          ((poissonWeight_summable τ).comp_injective Nat.succ_injective)).trans ?_
        have htot := (poissonWeight_summable τ).tsum_eq_zero_add; rw [poissonWeight_tsum] at htot; linarith [poissonWeight_nonneg hτ0 0]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _k ∈ Finset.range (r + m + 1), ((qHermiteConst lam) ^ 2 * ((r : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) * (J₀ : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hJ₀pos)]
            have hkle : ((k : ℝ) + 1) ≤ ((r : ℝ) + 1) * ((m : ℝ) + 1) := by
              have h1 : k ≤ r + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have h2 : (k : ℝ) ≤ (r : ℝ) + (m : ℝ) := by exact_mod_cast h1
              nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) m]
            calc _ ≤ (qHermiteConst lam * ((r : ℝ) + 1)) * 1 * (J₀ : ℝ)⁻¹ * (qHermiteConst lam * (((r : ℝ) + 1) * ((m : ℝ) + 1))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right
                    (mul_le_mul (tripleQH_abs_le hl r m k) (hpm_le1 k) (abs_nonneg _) (by positivity)) (by positivity))
                    ((havg k).trans (mul_le_mul_of_nonneg_left hkle hBq.le)) (abs_nonneg _) (by positivity)
              _ = _ := by ring
        _ = ((r + m + 1 : ℕ) : ℝ) * ((qHermiteConst lam) ^ 2 * ((r : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) * (J₀ : ℝ)⁻¹) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (((r : ℝ) + 1) * ((m : ℝ) + 1)) * ((qHermiteConst lam) ^ 2 * ((r : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) * (J₀ : ℝ)⁻¹) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) m]
        _ = _ := by ring
    have hF_act_eq : ∀ idx : HeadIdx4 h, F_act idx = ∑' ns : Fin 4 → ℕ, t_act idx ns := fun idx => by
      have hsum_u : ∀ (u₀ u₁ u₂ u₃ : Fin J₀ × Fin J), Summable (fun ns : Fin 4 → ℕ =>
          (cG4.coeff ns : ℂ) *
          (∏ i : Fin 4, (((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2) / bohrRawRadius lam) *
            orthoQHermite lam (idx.val i) (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2)) *
            wtPM_pos hl hJ₀ hJ τ b (![u₀, u₁, u₂, u₃] i) : ℝ) : ℂ)) *
          nativeCumulantCellAvg hl hJ₀ 4 ![u₀.1, u₁.1, u₂.1, u₃.1]) := fun u₀ u₁ u₂ u₃ => by
        refine (cG4.summable_weighted.mul_right ((qHermiteConst lam * ((h : ℝ) + 1)) ^ 4 * cK4.norm)).of_norm_bounded fun ns => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
        have hp : (∏ i : Fin 4, ‖(((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2) / bohrRawRadius lam) *
              orthoQHermite lam (idx.val i) (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2)) *
              wtPM_pos hl hJ₀ hJ τ b (![u₀, u₁, u₂, u₃] i) : ℝ) : ℂ)‖) ≤ (qHermiteConst lam * ((h : ℝ) + 1)) ^ 4 := by
          have hstep : (∏ i : Fin 4, ‖(((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2) / bohrRawRadius lam) *
                orthoQHermite lam (idx.val i) (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2)) *
                wtPM_pos hl hJ₀ hJ τ b (![u₀, u₁, u₂, u₃] i) : ℝ) : ℂ)‖) ≤
              ∏ _i : Fin 4, (qHermiteConst lam * ((h : ℝ) + 1)) := by
            refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
            have hT1 : |(Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2) / bohrRawRadius lam)| ≤ 1 :=
              abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact newCellRep_mem hl hJ ((![u₀, u₁, u₂, u₃] i).2))
            have he1 : |orthoQHermite lam (idx.val i) (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2))| ≤ qHermiteConst lam * ((h : ℝ) + 1) :=
              (orthoQHermite_abs_le hl (idx.val i) (newCellRep_mem hl hJ ((![u₀, u₁, u₂, u₃] i).2))).trans
                (mul_le_mul_of_nonneg_left (hmi_le idx i) hBq.le)
            have hw1 : |wtPM_pos hl hJ₀ hJ τ b (![u₀, u₁, u₂, u₃] i)| ≤ 1 := by
              rw [abs_of_nonneg (wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb _)]; exact wtPM_pos_le_one hl hJ₀ hJ hτ0 hb _
            exact (mul_le_mul (mul_le_mul hT1 he1 (abs_nonneg _) zero_le_one) hw1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
          exact hstep.trans_eq (by rw [Finset.prod_const, Finset.card_fin])
        have hkn := nativeCumulantCellAvg_norm_le hl hJ₀ (by omega) ![u₀.1, u₁.1, u₂.1, u₃.1]
        rw [mul_assoc]
        exact mul_le_mul (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR.le))
          (mul_le_mul hp hkn (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      have heq_u : ∀ u₀ u₁ u₂ u₃ : Fin J₀ × Fin J,
          (fullDressedBasis4 lam idx.val (newCellRep hl hJ u₀.2) (newCellRep hl hJ u₁.2)
            (newCellRep hl hJ u₂.2) (newCellRep hl hJ u₃.2) : ℂ) *
          ((wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ *
            wtPM_pos hl hJ₀ hJ τ b u₂ * wtPM_pos hl hJ₀ hJ τ b u₃ : ℝ) : ℂ) *
          nativeCumulantCellAvg hl hJ₀ 4 ![u₀.1, u₁.1, u₂.1, u₃.1] =
          ∑' ns : Fin 4 → ℕ, (cG4.coeff ns : ℂ) *
            (∏ i : Fin 4, (((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2) / bohrRawRadius lam) *
              orthoQHermite lam (idx.val i) (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2)) *
              wtPM_pos hl hJ₀ hJ τ b (![u₀, u₁, u₂, u₃] i) : ℝ) : ℂ)) *
            nativeCumulantCellAvg hl hJ₀ 4 ![u₀.1, u₁.1, u₂.1, u₃.1] := fun u₀ u₁ u₂ u₃ => by
        have hg4 := cG4.eq_eval ![newCellRep hl hJ u₀.2, newCellRep hl hJ u₁.2, newCellRep hl hJ u₂.2, newCellRep hl hJ u₃.2]
          (fun i => by fin_cases i <;> exact newCellRep_mem hl hJ _)
        have hG4_cast : ((nativeGKernel lam (newCellRep hl hJ u₀.2) (newCellRep hl hJ u₁.2) *
              nativeGKernel lam (newCellRep hl hJ u₁.2) (newCellRep hl hJ u₂.2) *
              nativeGKernel lam (newCellRep hl hJ u₂.2) (newCellRep hl hJ u₃.2) *
              nativeGKernel lam (newCellRep hl hJ u₃.2) (newCellRep hl hJ u₀.2) : ℝ) : ℂ) =
            ∑' ns : Fin 4 → ℕ, (cG4.coeff ns : ℂ) *
              ∏ i : Fin 4, (((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval
                (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2) / bohrRawRadius lam) : ℝ) : ℂ) := by
          have hG4_real : nativeGKernel lam (newCellRep hl hJ u₀.2) (newCellRep hl hJ u₁.2) *
                nativeGKernel lam (newCellRep hl hJ u₁.2) (newCellRep hl hJ u₂.2) *
                nativeGKernel lam (newCellRep hl hJ u₂.2) (newCellRep hl hJ u₃.2) *
                nativeGKernel lam (newCellRep hl hJ u₃.2) (newCellRep hl hJ u₀.2) =
              ∑' ns : Fin 4 → ℕ, cG4.coeff ns * ∏ i : Fin 4, (Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval
                (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2) / bohrRawRadius lam) := by
            simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
              Matrix.head_cons, Matrix.tail_cons] using hg4.trans (tsum_congr fun ns => by congr 1)
          rw [hG4_real, Complex.ofReal_tsum]; refine tsum_congr fun ns => by rw [Complex.ofReal_mul, Complex.ofReal_prod]
        unfold fullDressedBasis4 orthoBasis4
        rw [Complex.ofReal_mul, hG4_cast, ← tsum_mul_right, ← tsum_mul_right, ← tsum_mul_right]
        refine tsum_congr fun ns => by
          simp only [Fin.prod_univ_four, Complex.ofReal_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
      dsimp only [F_act]; simp_rw [heq_u]
      let eqv4 : (Fin 4 → Fin J₀ × Fin J) ≃
          (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) :=
        { toFun := fun f => (f 0, f 1, f 2, f 3), invFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2],
          left_inv := fun f => funext fun i => by fin_cases i <;> rfl, right_inv := fun ⟨_, _, _, _⟩ => rfl }
      have h4sum : (∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
            ∑' ns : Fin 4 → ℕ, (cG4.coeff ns : ℂ) *
              (∏ i : Fin 4, (((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2) / bohrRawRadius lam) *
                orthoQHermite lam (idx.val i) (newCellRep hl hJ ((![u₀, u₁, u₂, u₃] i).2)) *
                wtPM_pos hl hJ₀ hJ τ b (![u₀, u₁, u₂, u₃] i) : ℝ) : ℂ)) *
              nativeCumulantCellAvg hl hJ₀ 4 ![u₀.1, u₁.1, u₂.1, u₃.1]) =
          ∑ us : Fin 4 → Fin J₀ × Fin J, ∑' ns : Fin 4 → ℕ, (cG4.coeff ns : ℂ) *
            (∏ i : Fin 4, (((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ (us i).2 / bohrRawRadius lam) *
              orthoQHermite lam (idx.val i) (newCellRep hl hJ (us i).2) *
              wtPM_pos hl hJ₀ hJ τ b (us i) : ℝ) : ℂ)) * nativeCumulantCellAvg hl hJ₀ 4 (fun i => (us i).1) := by
        symm
        rw [← eqv4.symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u₀ _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u₁ _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun u₃ _ => tsum_congr fun ns => by
            have heq1 : (fun i : Fin 4 => (eqv4.symm (u₀, u₁, u₂, u₃) i).1) = ![u₀.1, u₁.1, u₂.1, u₃.1] := by
              funext i; fin_cases i <;> rfl
            rw [heq1]; rfl
      rw [h4sum, ← Summable.tsum_finsetSum (fun us _ => by
        have := hsum_u (us 0) (us 1) (us 2) (us 3)
        have heq1 : ![us 0, us 1, us 2, us 3] = us := by funext i; fin_cases i <;> rfl
        have heq2 : ![(us 0).1, (us 1).1, (us 2).1, (us 3).1] = fun i => (us i).1 := by funext i; fin_cases i <;> rfl
        simpa only [heq1, heq2] using this)]
      refine tsum_congr fun ns => ?_
      dsimp only [t_act]; rw [Finset.mul_sum]
      let eqvSplit : (Fin 4 → Fin J₀ × Fin J) ≃ (Fin 4 → Fin J₀) × (Fin 4 → Fin J) :=
        { toFun := fun f => (fun i => (f i).1, fun i => (f i).2),
          invFun := fun p i => (p.1 i, p.2 i),
          left_inv := fun f => funext fun _ => rfl,
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← eqvSplit.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun αs _ => ?_
      calc ∑ as : Fin 4 → Fin J, (cG4.coeff ns : ℂ) *
              (∏ i : Fin 4, (((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ (as i) / bohrRawRadius lam) *
                orthoQHermite lam (idx.val i) (newCellRep hl hJ (as i)) *
                wtPM_pos hl hJ₀ hJ τ b (αs i, as i) : ℝ) : ℂ)) * nativeCumulantCellAvg hl hJ₀ 4 αs
          = (cG4.coeff ns : ℂ) * (nativeCumulantCellAvg hl hJ₀ 4 αs * ∑ as : Fin 4 → Fin J,
              ∏ i : Fin 4, (((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ (as i) / bohrRawRadius lam) *
                orthoQHermite lam (idx.val i) (newCellRep hl hJ (as i)) *
                wtPM_pos hl hJ₀ hJ τ b (αs i, as i) : ℝ) : ℂ)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun as _ => by ring
        _ = _ := by
            congr 1; congr 1
            rw [← Fintype.prod_sum (f := fun (i : Fin 4) (a : Fin J) =>
              (((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ a / bohrRawRadius lam) *
                orthoQHermite lam (idx.val i) (newCellRep hl hJ a) *
                wtPM_pos hl hJ₀ hJ τ b (αs i, a) : ℝ) : ℂ))]
            refine Finset.prod_congr rfl fun i _ => ?_
            have h1d : (∑ a : Fin J, ((Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ a / bohrRawRadius lam) *
                  orthoQHermite lam (idx.val i) (newCellRep hl hJ a) * wtPM_pos hl hJ₀ hJ τ b (αs i, a) : ℝ)) =
                ∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_act (αs i) r (idx.val i) := by
              have hch : ∀ a : Fin J, (Polynomial.Chebyshev.T ℝ (ns i : ℤ)).eval (newCellRep hl hJ a / bohrRawRadius lam) *
                    orthoQHermite lam (idx.val i) (newCellRep hl hJ a) * wtPM_pos hl hJ₀ hJ τ b (αs i, a) =
                  ∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r *
                    (wtPM_pos hl hJ₀ hJ τ b (αs i, a) * orthoQHermite lam r (newCellRep hl hJ a) *
                      orthoQHermite lam (idx.val i) (newCellRep hl hJ a)) := fun a => by
                rw [chebT_eq_sum_orthoQHermite hl (ns i) (newCellRep_mem hl hJ a), Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun r _ => by unfold chebToQHCoeff; ring
              simp_rw [hch]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => by dsimp only [T_act]; rw [Finset.mul_sum]
            rw [← Complex.ofReal_sum, h1d]
    have ht_act_s : ∀ idx : HeadIdx4 h, Summable (fun ns => ‖t_act idx ns‖) := fun idx => by
      refine ((hsum_cheb cG4 2).mul_right (cK4.norm * (M_1 * ((h : ℝ) + 1)) ^ 4)).of_nonneg_of_le (fun _ => norm_nonneg _) fun ns => ?_
      dsimp only [t_act]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hα : ‖∑ αs : Fin 4 → Fin J₀, nativeCumulantCellAvg hl hJ₀ 4 αs *
            ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_act (αs i) r (idx.val i) : ℝ) : ℂ)‖ ≤
          cK4.norm * (M_1 * ((h : ℝ) + 1)) ^ 4 * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 2 := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ αs : Fin 4 → Fin J₀, ‖nativeCumulantCellAvg hl hJ₀ 4 αs *
                ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_act (αs i) r (idx.val i) : ℝ) : ℂ)‖
            ≤ ∑ _αs : Fin 4 → Fin J₀, (cK4.norm * ((M_1 * ((h : ℝ) + 1) * (J₀ : ℝ)⁻¹) ^ 4 * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 2)) := by
              refine Finset.sum_le_sum fun αs _ => ?_
              rw [norm_mul, norm_prod]
              refine mul_le_mul (nativeCumulantCellAvg_norm_le hl hJ₀ (by omega) αs) ?_ (by positivity) hcK4_nn
              calc ∏ i : Fin 4, ‖((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_act (αs i) r (idx.val i) : ℝ) : ℂ)‖
                  ≤ ∏ i : Fin 4, (M_1 * ((ns i : ℝ) + 1) ^ 2 * ((h : ℝ) + 1) * (J₀ : ℝ)⁻¹) := by
                    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
                    rw [Complex.norm_real, Real.norm_eq_abs]
                    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                    calc _ ≤ ∑ _r ∈ Finset.range (ns i + 1), (M_1 * ((ns i : ℝ) + 1) * ((h : ℝ) + 1) * (J₀ : ℝ)⁻¹) := by
                          refine Finset.sum_le_sum fun r hr => ?_
                          rw [abs_mul]
                          have hrle : ((r : ℝ) + 1) ≤ (ns i : ℝ) + 1 := by
                            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); exact_mod_cast Nat.add_le_add_right this 1
                          calc _ ≤ 1 * (M_1 * ((r : ℝ) + 1) * ((idx.val i : ℝ) + 1) * (J₀ : ℝ)⁻¹) :=
                                mul_le_mul (chebToQHCoeff_abs_le_one hl (ns i) r) (hT_act_bd (αs i) r (idx.val i)) (abs_nonneg _) zero_le_one
                            _ ≤ _ := by have hmi := hmi_le idx i; rw [one_mul]; gcongr
                      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
                _ = _ := by
                    simp_rw [show ∀ x : ℝ, M_1 * x * ((h : ℝ) + 1) * (J₀ : ℝ)⁻¹ = (M_1 * ((h : ℝ) + 1) * (J₀ : ℝ)⁻¹) * x by intro _; ring]
                    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
          _ = ((J₀ : ℝ) ^ 4) * (cK4.norm * ((M_1 * ((h : ℝ) + 1) * (J₀ : ℝ)⁻¹) ^ 4 * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 2)) := by
              simp [Fintype.card_fun]
          _ = cK4.norm * (M_1 * ((h : ℝ) + 1)) ^ 4 * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 2 := by
              rw [mul_pow]; field_simp [hJ₀pos.ne']
      exact (mul_le_mul_of_nonneg_left hα (abs_nonneg _)).trans_eq (by ring)
    have ht_mod_s : ∀ idx : HeadIdx4 h, Summable (fun ns => ‖t_mod idx ns‖) := fun idx => by
      refine ((hsum_cheb cG4 4).mul_right (cK4.norm * (M_1 * ((h : ℝ) + 1) ^ 2) ^ 4)).of_nonneg_of_le (fun _ => norm_nonneg _) fun ns => ?_
      dsimp only [t_mod]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hα : ‖∑ αs : Fin 4 → Fin J₀, nativeCumulantCellAvg hl hJ₀ 4 αs *
            ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_mod (αs i) r (idx.val i) : ℝ) : ℂ)‖ ≤
          cK4.norm * (M_1 * ((h : ℝ) + 1) ^ 2) ^ 4 * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 4 := by
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ _αs : Fin 4 → Fin J₀, (cK4.norm * ((M_1 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) ^ 4 * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 4)) := by
              refine Finset.sum_le_sum fun αs _ => ?_
              rw [norm_mul, norm_prod]
              refine mul_le_mul (nativeCumulantCellAvg_norm_le hl hJ₀ (by omega) αs) ?_ (by positivity) hcK4_nn
              calc ∏ i : Fin 4, ‖((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_mod (αs i) r (idx.val i) : ℝ) : ℂ)‖
                  ≤ ∏ i : Fin 4, (M_1 * ((ns i : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) := by
                    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
                    rw [Complex.norm_real, Real.norm_eq_abs]
                    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                    calc _ ≤ ∑ _r ∈ Finset.range (ns i + 1), (M_1 * ((ns i : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) := by
                          refine Finset.sum_le_sum fun r hr => ?_
                          rw [abs_mul]
                          have hrle : ((r : ℝ) + 1) ≤ (ns i : ℝ) + 1 := by
                            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); exact_mod_cast Nat.add_le_add_right this 1
                          calc _ ≤ 1 * (M_1 * ((r : ℝ) + 1) ^ 3 * ((idx.val i : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) :=
                                mul_le_mul (chebToQHCoeff_abs_le_one hl (ns i) r) (hT_mod_bd' (αs i) r (idx.val i)) (abs_nonneg _) zero_le_one
                            _ ≤ _ := by have hmi := hmi_le idx i; rw [one_mul]; gcongr
                      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
                _ = _ := by
                    simp_rw [show ∀ x : ℝ, M_1 * x * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ = (M_1 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) * x by intro _; ring]
                    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
          _ = ((J₀ : ℝ) ^ 4) * (cK4.norm * ((M_1 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) ^ 4 * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 4)) := by
              simp [Fintype.card_fun]
          _ = _ := by rw [mul_pow]; field_simp [hJ₀pos.ne']
      exact (mul_le_mul_of_nonneg_left hα (abs_nonneg _)).trans_eq (by ring)
    refine (hsNorm_le_sum_weighted (F_act - F_M)).trans ?_
    have hidx_le : ∀ idx : HeadIdx4 h,
        ‖F_act idx - F_M idx‖ ≤
          4 * C_f * (M_1 + 1) ^ 3 * SG_f * cK4.norm * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ := fun idx => by
      rw [hF_act_eq idx, hFM_eq idx, ← (ht_act_s idx).of_norm.tsum_sub (ht_mod_s idx).of_norm]
      have hterm_d : ∀ ns : Fin 4 → ℕ, ‖t_act idx ns - t_mod idx ns‖ ≤
          (4 * C_f * (M_1 + 1) ^ 3 * cK4.norm * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ) *
            (|cG4.coeff ns| * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 6) := fun ns => by
        dsimp only [t_act, t_mod]
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Finset.sum_sub_distrib]
        have hαd : ‖∑ αs : Fin 4 → Fin J₀,
              (nativeCumulantCellAvg hl hJ₀ 4 αs * ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_act (αs i) r (idx.val i) : ℝ) : ℂ) -
               nativeCumulantCellAvg hl hJ₀ 4 αs * ∏ i : Fin 4, ((∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_mod (αs i) r (idx.val i) : ℝ) : ℂ))‖ ≤
            (4 * C_f * (M_1 + 1) ^ 3 * cK4.norm * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ) *
              ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 6 := by
          refine (norm_sum_le _ _).trans ?_
          have h4tele : ∀ (a b : Fin 4 → ℝ),
              |∏ i : Fin 4, a i - ∏ i : Fin 4, b i| ≤
                |a 0 - b 0| * |a 1| * |a 2| * |a 3| + |b 0| * |a 1 - b 1| * |a 2| * |a 3| +
                |b 0| * |b 1| * |a 2 - b 2| * |a 3| + |b 0| * |b 1| * |b 2| * |a 3 - b 3| := fun a b => by
            have heq : ∏ i : Fin 4, a i - ∏ i : Fin 4, b i =
                (a 0 - b 0) * a 1 * a 2 * a 3 + b 0 * (a 1 - b 1) * a 2 * a 3 +
                b 0 * b 1 * (a 2 - b 2) * a 3 + b 0 * b 1 * b 2 * (a 3 - b 3) := by
              rw [Fin.prod_univ_four, Fin.prod_univ_four]; ring
            rw [heq]
            have htri4 : ∀ u0 u1 u2 u3 : ℝ, |u0 + u1 + u2 + u3| ≤ |u0| + |u1| + |u2| + |u3| := fun u0 u1 u2 u3 =>
              (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
            exact (htri4 _ _ _ _).trans_eq (by simp only [abs_mul])
          calc _ ≤ ∑ _αs : Fin 4 → Fin J₀, (cK4.norm * ((J₀ : ℝ)⁻¹ ^ 4 *
                  (4 * C_f * (M_1 + 1) ^ 3 * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 6))) := by
                refine Finset.sum_le_sum fun αs _ => ?_
                rw [← mul_sub, norm_mul, ← Complex.ofReal_prod, ← Complex.ofReal_prod,
                  ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
                refine mul_le_mul (nativeCumulantCellAvg_norm_le hl hJ₀ (by omega) αs) ?_ (abs_nonneg _) hcK4_nn
                let fa (i : Fin 4) := ∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_act (αs i) r (idx.val i)
                let fb (i : Fin 4) := ∑ r ∈ Finset.range (ns i + 1), chebToQHCoeff hl (ns i) r * T_mod (αs i) r (idx.val i)
                have h1h : (1 : ℝ) ≤ (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
                have hfa_le : ∀ i : Fin 4, |fa i| ≤ (M_1 + 1) * ((ns i : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ := fun i => by
                  have h1n : (1 : ℝ) ≤ (ns i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (ns i)]
                  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                  calc _ ≤ ∑ _r ∈ Finset.range (ns i + 1), (M_1 * ((ns i : ℝ) + 1) * ((h : ℝ) + 1) * (J₀ : ℝ)⁻¹) := by
                        refine Finset.sum_le_sum fun r hr => ?_
                        rw [abs_mul]
                        have hrle : ((r : ℝ) + 1) ≤ (ns i : ℝ) + 1 := by
                          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); exact_mod_cast Nat.add_le_add_right this 1
                        calc _ ≤ 1 * (M_1 * ((r : ℝ) + 1) * ((idx.val i : ℝ) + 1) * (J₀ : ℝ)⁻¹) :=
                              mul_le_mul (chebToQHCoeff_abs_le_one hl (ns i) r) (hT_act_bd (αs i) r (idx.val i)) (abs_nonneg _) zero_le_one
                          _ ≤ _ := by have hmi := hmi_le idx i; rw [one_mul]; gcongr
                    _ = M_1 * ((ns i : ℝ) + 1) ^ 2 * ((h : ℝ) + 1) * (J₀ : ℝ)⁻¹ := by
                        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
                    _ ≤ (M_1 + 1) * ((ns i : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ := by
                        have hp1 : ((ns i : ℝ) + 1) ^ 2 ≤ ((ns i : ℝ) + 1) ^ 6 := pow_le_pow_right₀ h1n (by omega)
                        have hp2 : ((h : ℝ) + 1) ≤ ((h : ℝ) + 1) ^ 2 := by nlinarith
                        have hM : M_1 ≤ M_1 + 1 := by linarith
                        gcongr
                have hfb_le : ∀ i : Fin 4, |fb i| ≤ (M_1 + 1) * ((ns i : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ := fun i => by
                  have h1n : (1 : ℝ) ≤ (ns i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (ns i)]
                  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                  calc _ ≤ ∑ _r ∈ Finset.range (ns i + 1), (M_1 * ((ns i : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) := by
                        refine Finset.sum_le_sum fun r hr => ?_
                        rw [abs_mul]
                        have hrle : ((r : ℝ) + 1) ≤ (ns i : ℝ) + 1 := by
                          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); exact_mod_cast Nat.add_le_add_right this 1
                        calc _ ≤ 1 * (M_1 * ((r : ℝ) + 1) ^ 3 * ((idx.val i : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) :=
                              mul_le_mul (chebToQHCoeff_abs_le_one hl (ns i) r) (hT_mod_bd' (αs i) r (idx.val i)) (abs_nonneg _) zero_le_one
                          _ ≤ _ := by have hmi := hmi_le idx i; rw [one_mul]; gcongr
                    _ = M_1 * ((ns i : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ := by
                        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
                    _ ≤ (M_1 + 1) * ((ns i : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ := by
                        have hp1 : ((ns i : ℝ) + 1) ^ 4 ≤ ((ns i : ℝ) + 1) ^ 6 := pow_le_pow_right₀ h1n (by omega)
                        have hM : M_1 ≤ M_1 + 1 := by linarith
                        gcongr
                have hfd_le : ∀ i : Fin 4, |fa i - fb i| ≤ C_f * ((ns i : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ := fun i => by
                  dsimp only [fa, fb]; rw [← Finset.sum_sub_distrib]
                  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                  calc _ ≤ ∑ _r ∈ Finset.range (ns i + 1), (C_f * ((ns i : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) := by
                        refine Finset.sum_le_sum fun r hr => ?_
                        rw [← mul_sub, abs_mul]
                        have hrle : ((r : ℝ) + 1) ≤ (ns i : ℝ) + 1 := by
                          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); exact_mod_cast Nat.add_le_add_right this 1
                        have hd := sum_wtPM_pos_mul_e_mul_e_sub_pmCellCoeff_le hl hJ₀ hJ hτ0 hb (αs i) r (idx.val i)
                        calc _ ≤ 1 * (C_f * ((r : ℝ) + 1) ^ 5 * ((idx.val i : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) :=
                              mul_le_mul (chebToQHCoeff_abs_le_one hl (ns i) r) hd (abs_nonneg _) zero_le_one
                          _ ≤ _ := by have hmi := hmi_le idx i; have hdn := coarseMeshDiam_nonneg hl hJ; rw [one_mul]; gcongr
                    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
                have hprod4 : ((ns 0 : ℝ) + 1) ^ 6 * ((ns 1 : ℝ) + 1) ^ 6 * ((ns 2 : ℝ) + 1) ^ 6 * ((ns 3 : ℝ) + 1) ^ 6 =
                    ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 6 := by rw [Fin.prod_univ_four]
                refine (h4tele fa fb).trans ?_
                have hdn := coarseMeshDiam_nonneg hl hJ
                have hM1_nn : 0 ≤ M_1 := by dsimp only [M_1]; positivity
                have hCf_nn : 0 ≤ C_f := hCf_pos.le
                have ht0 : |fa 0 - fb 0| * |fa 1| * |fa 2| * |fa 3| ≤
                    (J₀ : ℝ)⁻¹ ^ 4 * (C_f * (M_1 + 1) ^ 3 * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 6) := by
                  rw [← hprod4]
                  calc _ ≤ (C_f * ((ns 0 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) *
                        ((M_1 + 1) * ((ns 1 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) *
                        ((M_1 + 1) * ((ns 2 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) *
                        ((M_1 + 1) * ((ns 3 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) := by
                          gcongr; exact hfd_le 0; exact hfa_le 1; exact hfa_le 2; exact hfa_le 3
                    _ = _ := by
                          generalize ((ns 0 : ℝ) + 1) ^ 6 = a0; generalize ((ns 1 : ℝ) + 1) ^ 6 = a1
                          generalize ((ns 2 : ℝ) + 1) ^ 6 = a2; generalize ((ns 3 : ℝ) + 1) ^ 6 = a3
                          generalize ((h : ℝ) + 1) = hh; generalize (M_1 + 1) = MM; ring
                have ht1 : |fb 0| * |fa 1 - fb 1| * |fa 2| * |fa 3| ≤
                    (J₀ : ℝ)⁻¹ ^ 4 * (C_f * (M_1 + 1) ^ 3 * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 6) := by
                  rw [← hprod4]
                  calc _ ≤ ((M_1 + 1) * ((ns 0 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) *
                        (C_f * ((ns 1 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) *
                        ((M_1 + 1) * ((ns 2 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) *
                        ((M_1 + 1) * ((ns 3 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) := by
                          gcongr; exact hfb_le 0; exact hfd_le 1; exact hfa_le 2; exact hfa_le 3
                    _ = _ := by
                          generalize ((ns 0 : ℝ) + 1) ^ 6 = a0; generalize ((ns 1 : ℝ) + 1) ^ 6 = a1
                          generalize ((ns 2 : ℝ) + 1) ^ 6 = a2; generalize ((ns 3 : ℝ) + 1) ^ 6 = a3
                          generalize ((h : ℝ) + 1) = hh; generalize (M_1 + 1) = MM; ring
                have ht2 : |fb 0| * |fb 1| * |fa 2 - fb 2| * |fa 3| ≤
                    (J₀ : ℝ)⁻¹ ^ 4 * (C_f * (M_1 + 1) ^ 3 * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 6) := by
                  rw [← hprod4]
                  calc _ ≤ ((M_1 + 1) * ((ns 0 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) *
                        ((M_1 + 1) * ((ns 1 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) *
                        (C_f * ((ns 2 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) *
                        ((M_1 + 1) * ((ns 3 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) := by
                          gcongr; exact hfb_le 0; exact hfb_le 1; exact hfd_le 2; exact hfa_le 3
                    _ = _ := by
                          generalize ((ns 0 : ℝ) + 1) ^ 6 = a0; generalize ((ns 1 : ℝ) + 1) ^ 6 = a1
                          generalize ((ns 2 : ℝ) + 1) ^ 6 = a2; generalize ((ns 3 : ℝ) + 1) ^ 6 = a3
                          generalize ((h : ℝ) + 1) = hh; generalize (M_1 + 1) = MM; ring
                have ht3 : |fb 0| * |fb 1| * |fb 2| * |fa 3 - fb 3| ≤
                    (J₀ : ℝ)⁻¹ ^ 4 * (C_f * (M_1 + 1) ^ 3 * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 6) := by
                  rw [← hprod4]
                  calc _ ≤ ((M_1 + 1) * ((ns 0 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) *
                        ((M_1 + 1) * ((ns 1 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) *
                        ((M_1 + 1) * ((ns 2 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹) *
                        (C_f * ((ns 3 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) := by
                          gcongr; exact hfb_le 0; exact hfb_le 1; exact hfb_le 2; exact hfd_le 3
                    _ = _ := by
                          generalize ((ns 0 : ℝ) + 1) ^ 6 = a0; generalize ((ns 1 : ℝ) + 1) ^ 6 = a1
                          generalize ((ns 2 : ℝ) + 1) ^ 6 = a2; generalize ((ns 3 : ℝ) + 1) ^ 6 = a3
                          generalize ((h : ℝ) + 1) = hh; generalize (M_1 + 1) = MM; ring
                linarith [ht0, ht1, ht2, ht3]
            _ = ((J₀ : ℝ) ^ 4) * (cK4.norm * ((J₀ : ℝ)⁻¹ ^ 4 *
                  (4 * C_f * (M_1 + 1) ^ 3 * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ * ∏ i : Fin 4, ((ns i : ℝ) + 1) ^ 6))) := by
                simp [Fintype.card_fun]
            _ = _ := by
                generalize ((h : ℝ) + 1) ^ 10 = hh; generalize (M_1 + 1) ^ 3 = MM; field_simp [hJ₀pos.ne']
        exact (mul_le_mul_of_nonneg_left hαd (abs_nonneg _)).trans_eq
          (by generalize ((h : ℝ) + 1) ^ 10 = hh; generalize (M_1 + 1) ^ 3 = MM; ring)
      have hfn_d : Summable (fun ns => ‖t_act idx ns - t_mod idx ns‖) :=
        ((hsum_cheb cG4 6).mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) hterm_d
      refine (norm_tsum_le_tsum_norm hfn_d).trans ((hfn_d.tsum_le_tsum hterm_d ((hsum_cheb cG4 6).mul_left _)).trans ?_)
      rw [tsum_mul_left]; dsimp only [SG_f]
      exact le_of_eq (by generalize ((h : ℝ) + 1) ^ 10 = hh; generalize (M_1 + 1) ^ 3 = MM; ring)
    have hcard_head : ((Finset.univ : Finset (HeadIdx4 h)).card : ℝ) ≤ ((h : ℝ) + 1) ^ 4 := by
      let emb : HeadIdx4 h ↪ (Fin 4 → Fin (h + 1)) :=
        ⟨fun idx i => ⟨idx.val i, Nat.lt_succ_of_le
          ((Finset.single_le_sum (f := fun t => idx.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
            (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property))⟩,
         fun a b hab => Subtype.ext (funext fun i => congrArg Fin.val (congrFun hab i))⟩
      have hc : (Finset.univ : Finset (HeadIdx4 h)).card ≤ (h + 1) ^ 4 := by
        simpa [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective _ emb.injective
      exact_mod_cast hc
    have hstd_le : ∀ idx : HeadIdx4 h, stdWeight s idx.val ≤ ((h : ℝ) + 1) ^ (4 * s) := fun idx => by
      unfold stdWeight
      calc ∏ i : Fin 4, ((idx.val i : ℝ) + 1) ^ s
          ≤ ∏ _i : Fin 4, ((h : ℝ) + 1) ^ s := Finset.prod_le_prod (fun _ _ => by positivity) fun i _ =>
            pow_le_pow_left₀ (by positivity) (hmi_le idx i) s
        _ = ((h : ℝ) + 1) ^ (4 * s) := by rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
    have hdn := coarseMeshDiam_nonneg hl hJ
    calc ∑ idx : HeadIdx4 h, stdWeight s idx.val * ‖(F_act - F_M) idx‖
        ≤ ∑ _idx : HeadIdx4 h, (((h : ℝ) + 1) ^ (4 * s) *
            (4 * C_f * (M_1 + 1) ^ 3 * SG_f * cK4.norm * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ)) :=
          Finset.sum_le_sum fun idx _ => mul_le_mul (hstd_le idx) (hidx_le idx) (norm_nonneg _) (by positivity)
      _ = ((Finset.univ : Finset (HeadIdx4 h)).card : ℝ) * (((h : ℝ) + 1) ^ (4 * s) *
            (4 * C_f * (M_1 + 1) ^ 3 * SG_f * cK4.norm * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((h : ℝ) + 1) ^ 4 * (((h : ℝ) + 1) ^ (4 * s) *
            (4 * C_f * (M_1 + 1) ^ 3 * SG_f * cK4.norm * ((h : ℝ) + 1) ^ 10 * coarseMeshDiam hl hJ)) :=
          mul_le_mul_of_nonneg_right hcard_head (by positivity)
      _ = 4 * C_f * (M_1 + 1) ^ 3 * SG_f * cK4.norm * ((h : ℝ) + 1) ^ (4 * s + 14) * coarseMeshDiam hl hJ := by
          rw [show 4 * s + 14 = 4 + 4 * s + 10 by omega, pow_add, pow_add]
          generalize ((h : ℝ) + 1) = hh; generalize (M_1 + 1) ^ 3 = MM; ring
      _ ≤ 4 * C_f * (M_1 + 1) ^ 3 * SG_f * cK4.norm * ((h : ℝ) + 1) ^ (4 * s + 18) * coarseMeshDiam hl hJ := by
          have h1h : (1 : ℝ) ≤ (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
          have hp : ((h : ℝ) + 1) ^ (4 * s + 14) ≤ ((h : ℝ) + 1) ^ (4 * s + 18) := pow_le_pow_right₀ h1h (by omega)
          gcongr
  -- Combine `F_act - F_nat = (F_act - F_M) + (F_M - F_N)` since `F_N = F_nat`!
  have heq_tot : (F_act - F_nat) = (F_act - F_M) + (F_M - F_N) := by
    ext idx; simp [hFN_eq idx]
  change hsNorm s (F_act - F_nat) ≤ _
  rw [heq_tot]
  refine (hsNorm_add_le s (F_act - F_M) (F_M - F_N)).trans ((add_le_add hbd_actM hbd_MN).trans ?_)
  have hdn := coarseMeshDiam_nonneg hl hJ
  have hd0 := coarseMeshDiam_nonneg hl hJ₀
  have hθp : (0 : ℝ) ≤ θ ^ (-(4 * s + 11 : ℤ)) := zpow_nonneg hθpos.le _
  have h1 : 4 * C_2 * M_A ^ 3 * SG_s * SK_s ≤ C_s := by dsimp only [C_s]; linarith [show (0 : ℝ) ≤ 4 * C_f * (M_1 + 1) ^ 3 * SG_f * cK4.norm by positivity]
  have h2 : 4 * C_f * (M_1 + 1) ^ 3 * SG_f * cK4.norm ≤ C_s := by dsimp only [C_s]; linarith [show (0 : ℝ) ≤ 4 * C_2 * M_A ^ 3 * SG_s * SK_s by positivity]
  nlinarith [mul_nonneg hθp (show 0 ≤ coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹ by positivity),
    mul_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ (h : ℝ) + 1) (4 * s + 18)) hdn]

set_option maxHeartbeats 3000000 in
/-- **Complete Zero-`h`-Loss `k = 4` Model-to-Native `H^s` Bridge (`modelFourCycleObs` → `nativeFourCycleTarget hl h 0`):**
for every calibrated coarse moment array `m` (`κ₁ = 0`, `κ₂(α, β) = 1 - δ_{α,β} n₀⁻²`) and every
nonnegative occupancy table `nCell` with exact fine marginal `∑_α nCell(α, a) / D = J⁻¹`:
`hsNorm s (modelFourCycleObs hl hJ nCell m h - nativeFourCycleTarget hl h 0).val
  ≤ C_s * (θ^{-(4s + 11)} * (ε_4 + d_0^2 + τ⁻¹) + θ +
           (h + 1)^{4s + 18} * (1 + ε_4) * (δ_PM + d_fine + n₀⁻²))`
with ZERO `h`, `J`, `J₀`, `D/n_*` loss on ANY `E_slow` term (`ε_4`, `d_0^2`, `τ⁻¹`, `θ`)! -/
theorem modelFourCycleObs_sub_native_hs_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_s : ℝ, 0 < C_s ∧ ∀ {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
      {τ b : ℝ}, 1 ≤ τ → 0 < b → τ * b ≤ 1 →
      ∀ (nCell : Fin J₀ × Fin J → ℝ),
        (∀ u, 0 ≤ nCell u) →
        (∀ a : Fin J, (∑ α : Fin J₀, nCell (α, a) / (D : ℝ)) = (J : ℝ)⁻¹) →
      ∀ (m : List (Fin J₀) → ℂ),
        (∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a])) →
        (∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0) →
        (∀ α : Fin 2 → Fin J₀, normCumulantArray J₀ m 2 α =
          1 - if α 0 = α 1 then ((((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ : ℂ) else 0) →
      ∀ (h : ℕ),
        let ε_4 := projEntryNorm (fun αs : Fin 4 → Fin J₀ =>
          normCumulantArray J₀ m 4 αs - nativeCumulantCellAvg hl hJ₀ 4 αs)
        let δ_PM := ∑ u : Fin J₀ × Fin J, |nCell u / (D : ℝ) - wtPM_pos hl hJ₀ hJ τ b u|
        hsNorm s (modelFourCycleObs hl (D := D) hJ nCell m h - nativeFourCycleTarget hl h 0).val ≤
          C_s * ((τ * b) ^ (-(4 * s + 11 : ℤ)) * (ε_4 + coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) + (τ * b) +
            ((h : ℝ) + 1) ^ (4 * s + 18) * (1 + ε_4) *
              (δ_PM + coarseMeshDiam hl hJ + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹)) := by
  obtain ⟨C_θ, hCθ_pos, hθ_bd⟩ := nativeFourCycleTarget_sub_zero_hs_le hl s
  obtain ⟨C_pair, hCpair_pos, hpair_bd⟩ := nativeFourCyclePair_quad_le hl
  obtain ⟨C_Δ, hCΔ_pos, hΔ_bd⟩ := pm_pos_4d_dressed_hs_le hl s
  obtain ⟨C_nat, hCnat_pos, hnat_bd⟩ := pm_pos_4d_native_sub_c4_hs_le hl s
  have hR : 1 < chebR lam := chebR_gt_one hl
  let cG4 := nativeG4_chebRep hl
  let cK4 := nativeQCumulant_chebRep hl 4
  have hcG4_nn : 0 ≤ cG4.norm := cG4.norm_nonneg (by linarith)
  have hcK4_nn : 0 ≤ cK4.norm := cK4.norm_nonneg (by linarith)
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let M_F0 : ℝ := cG4.norm * (qHermiteConst lam) ^ 4
  let C_s : ℝ := C_θ + 2 * C_pair + 8 * M_F0 * (cK4.norm + 1) + C_Δ + C_nat + 1
  refine ⟨C_s, by dsimp only [C_s, M_F0]; positivity,
    fun {D J₀ J} hD hJ₀ hJ hJ₀D {τ b} hτ hb hθ1 nCell hnn hmarg m hm_cyc hm1 hm2 h => ?_⟩
  intro ε_4 δ_PM
  let θ : ℝ := τ * b
  have hτ0 : 0 ≤ τ := by linarith
  have hθpos : 0 < θ := mul_pos (by linarith) hb
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hJ₀pos : (0 : ℝ) < J₀ := Nat.cast_pos.mpr hJ₀
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hn0_pos : 0 < D / J₀ := Nat.div_pos (Nat.le_of_dvd hD hJ₀D) hJ₀
  have hn0r : (0 : ℝ) < ((D / J₀ : ℕ) : ℝ) := Nat.cast_pos.mpr hn0_pos
  have hDeq : (D : ℝ) = (J₀ : ℝ) * ((D / J₀ : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hJ₀D).symm
  -- Triangle inequality: `model - native(0) = (model - native(θ)) + (native(θ) - native(0))`!
  have htri_0 : hsNorm s (modelFourCycleObs hl (D := D) hJ nCell m h - nativeFourCycleTarget hl h 0).val ≤
      hsNorm s (modelFourCycleObs hl (D := D) hJ nCell m h - nativeFourCycleTarget hl h θ).val +
      hsNorm s (nativeFourCycleTarget hl h θ - nativeFourCycleTarget hl h 0).val := by
    have heq : (modelFourCycleObs hl (D := D) hJ nCell m h - nativeFourCycleTarget hl h 0).val =
        (modelFourCycleObs hl (D := D) hJ nCell m h - nativeFourCycleTarget hl h θ).val +
        (nativeFourCycleTarget hl h θ - nativeFourCycleTarget hl h 0).val := by ext idx; simp
    rw [heq]; exact hsNorm_add_le s _ _
  -- Reduce `modelFourCycleObs - nativeFourCycleTarget θ` via `hsNorm_hermCyclicProj_le`!
  have hproj : hsNorm s (modelFourCycleObs hl (D := D) hJ nCell m h - nativeFourCycleTarget hl h θ).val ≤
      hsNorm s (modelFourCycleCoord hl (D := D) hJ nCell m h - nativeFourCycleCoord hl h θ) := by
    have heq : (modelFourCycleObs hl (D := D) hJ nCell m h - nativeFourCycleTarget hl h θ).val =
        hermCyclicProj h (modelFourCycleCoord hl (D := D) hJ nCell m h - nativeFourCycleCoord hl h θ) := by
      change hermCyclicProj h _ - hermCyclicProj h _ = _; rw [map_sub]
    rw [heq]; exact hsNorm_hermCyclicProj_le s h _
  -- Exact decomposition of `modelFourCycleCoord` via `geodesicWordMean_mul_J0_eq_condNCMoment` + `condNCMoment_four_of_cumulant1_zero`!
  let wt (u : Fin J₀ × Fin J) : ℝ := nCell u / (D : ℝ)
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => div_nonneg (hnn u) hDpos.le
  have hwt_sum : (∑ u : Fin J₀ × Fin J, wt u) = 1 := by
    rw [Fintype.sum_prod_type_right]; dsimp only [wt]
    simp_rw [hmarg]; simp [hJpos.ne']
  have hwtPM_nn : ∀ u, 0 ≤ wtPM_pos hl hJ₀ hJ τ b u := fun u => wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb u
  have hwtPM_sum : (∑ u : Fin J₀ × Fin J, wtPM_pos hl hJ₀ hJ τ b u) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    calc ∑ α : Fin J₀, ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a)
        ≤ ∑ _α : Fin J₀, (J₀ : ℝ)⁻¹ :=
          Finset.sum_le_sum fun α _ => wtPM_pos_sum_new_le hl hJ₀ hJ hτ0 hb α
      _ = 1 := by simp [hJ₀pos.ne']
  have hgeo_decomp : ∀ u₀ u₁ u₂ u₃ : Fin J₀ × Fin J,
      geodesicWordMean (D / J₀) nCell m [.joint u₀, .joint u₃, .joint u₂, .joint u₁] =
      (if u₀ = u₂ then ((wt u₀ * wt u₁ * wt u₃ : ℝ) : ℂ) *
        normCumulantArray J₀ m 2 ![u₀.1, u₃.1] * normCumulantArray J₀ m 2 ![u₂.1, u₁.1] else 0) +
      (if u₁ = u₃ then ((wt u₀ * wt u₁ * wt u₂ : ℝ) : ℂ) *
        normCumulantArray J₀ m 2 ![u₀.1, u₁.1] * normCumulantArray J₀ m 2 ![u₃.1, u₂.1] else 0) +
      ((wt u₀ * wt u₁ * wt u₂ * wt u₃ : ℝ) : ℂ) * normCumulantArray J₀ m 4 ![u₀.1, u₃.1, u₂.1, u₁.1] := fun u₀ u₁ u₂ u₃ => by
    have hmul := geodesicWordMean_mul_J0_eq_condNCMoment hJ₀ (D / J₀) nCell m hm_cyc
      (w := [.joint u₀, .joint u₃, .joint u₂, .joint u₁]) (by simp)
    have hJ₀c : (J₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hJ₀.ne'
    have h1 : geodesicWordMean (D / J₀) nCell m [.joint u₀, .joint u₃, .joint u₂, .joint u₁] =
        (J₀ : ℂ)⁻¹ * condNCMoment J₀ (D / J₀) nCell m [.joint u₀, .joint u₃, .joint u₂, .joint u₁] := by
      rw [← hmul]; field_simp [hJ₀c]
    rw [h1, condNCMoment_four_of_cumulant1_zero hJ₀ (D / J₀) nCell m hm1 u₀ u₁ u₂ u₃]
    have hw_eq : ∀ u : Fin J₀ × Fin J, ((nCell u / ((D / J₀ : ℕ) : ℝ) : ℝ) : ℂ) = (J₀ : ℂ) * (wt u : ℂ) := fun u => by
      dsimp only [wt]; rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]; congr 1
      rw [hDeq]; field_simp [hJ₀pos.ne', hn0r.ne']
    have hc2 : ∀ x y : Fin J₀, coarseCumulant J₀ m 2 ![x, y] = (J₀ : ℂ)⁻¹ * normCumulantArray J₀ m 2 ![x, y] := fun x y => by
      unfold normCumulantArray; simp only [Nat.reduceSub, pow_one]; field_simp [hJ₀c]
    have hc4 : coarseCumulant J₀ m 4 ![u₀.1, u₃.1, u₂.1, u₁.1] =
        ((J₀ : ℂ) ^ 3)⁻¹ * normCumulantArray J₀ m 4 ![u₀.1, u₃.1, u₂.1, u₁.1] := by
      unfold normCumulantArray; simp only [Nat.reduceSub]; field_simp [hJ₀c]
    simp_rw [hc2, hc4, hw_eq]
    split_ifs <;> push_cast <;> field_simp [hJ₀c] <;> ring
  -- Split `modelFourCycleCoord - nativeFourCycleCoord θ` into 5 clean vectors:
  -- `V_P1`, `V_P2`, `V_PM`, `V_Δ`, `V_nat`!
  let F_val (idx : HeadIdx4 h) (u₀ u₁ u₂ u₃ : Fin J₀ × Fin J) : ℂ :=
    (fullDressedBasis4 lam idx.val (newCellRep hl hJ u₀.2) (newCellRep hl hJ u₁.2)
      (newCellRep hl hJ u₂.2) (newCellRep hl hJ u₃.2) : ℂ)
  have hcell_eq : ∀ (idx : HeadIdx4 h) (u₀ u₁ u₂ u₃ : Fin J₀ × Fin J),
      cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ = F_val idx u₀ u₁ u₂ u₃ := fun idx u₀ u₁ u₂ u₃ => by
    unfold cellDressedTensor profileVal F_val fullDressedBasis4 orthoBasis4; dsimp only
    rw [Finset.sum_eq_single idx]
    · simp only [Pi.single_eq_same, one_mul]; push_cast
      simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h0; exact (h0 (Finset.mem_univ idx)).elim
  let μ : Measure ℝ := qLaw hl
  let V_P1 (idx : HeadIdx4 h) : ℂ :=
    (∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
      F_val idx u₀ u₁ u₀ u₃ * ((wt u₀ * wt u₁ * wt u₃ : ℝ) : ℂ) *
        normCumulantArray J₀ m 2 ![u₀.1, u₃.1] * normCumulantArray J₀ m 2 ![u₀.1, u₁.1]) -
    ((∫ x₀, ∫ x₁, ∫ x₃, fullDressedBasis4 lam idx.val x₀ x₁ x₀ x₃ ∂μ ∂μ ∂μ : ℝ) : ℂ)
  let V_P2 (idx : HeadIdx4 h) : ℂ :=
    (∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J,
      F_val idx u₀ u₁ u₂ u₁ * ((wt u₀ * wt u₁ * wt u₂ : ℝ) : ℂ) *
        normCumulantArray J₀ m 2 ![u₀.1, u₁.1] * normCumulantArray J₀ m 2 ![u₁.1, u₂.1]) -
    ((∫ x₀, ∫ x₁, ∫ x₂, fullDressedBasis4 lam idx.val x₀ x₁ x₂ x₁ ∂μ ∂μ ∂μ : ℝ) : ℂ)
  let V_PM (idx : HeadIdx4 h) : ℂ :=
    ∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
      F_val idx u₀ u₁ u₂ u₃ *
      (((wt u₀ * wt u₁ * wt u₂ * wt u₃ : ℝ) : ℂ) -
       ((wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ *
         wtPM_pos hl hJ₀ hJ τ b u₂ * wtPM_pos hl hJ₀ hJ τ b u₃ : ℝ) : ℂ)) *
      normCumulantArray J₀ m 4 ![u₀.1, u₃.1, u₂.1, u₁.1]
  let Δ_rev (αs : Fin 4 → Fin J₀) : ℂ :=
    normCumulantArray J₀ m 4 ![αs 0, αs 3, αs 2, αs 1] - nativeCumulantCellAvg hl hJ₀ 4 ![αs 0, αs 3, αs 2, αs 1]
  let V_Δ (idx : HeadIdx4 h) : ℂ :=
    ∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
      F_val idx u₀ u₁ u₂ u₃ *
      ((wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ *
        wtPM_pos hl hJ₀ hJ τ b u₂ * wtPM_pos hl hJ₀ hJ τ b u₃ : ℝ) : ℂ) *
      Δ_rev ![u₀.1, u₁.1, u₂.1, u₃.1]
  let V_nat (idx : HeadIdx4 h) : ℂ :=
    (∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
      F_val idx u₀ u₁ u₂ u₃ *
      ((wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ *
        wtPM_pos hl hJ₀ hJ τ b u₂ * wtPM_pos hl hJ₀ hJ τ b u₃ : ℝ) : ℂ) *
      nativeCumulantCellAvg hl hJ₀ 4 ![u₀.1, u₁.1, u₂.1, u₃.1]) -
    ((∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, fullDressedBasis4 lam idx.val x₀ x₁ x₂ x₃ *
        nativeK4Theta hl θ ![x₀, x₁, x₂, x₃] ∂μ ∂μ ∂μ ∂μ : ℝ) : ℂ)
  have hdecomp_vec : (modelFourCycleCoord hl (D := D) hJ nCell m h - nativeFourCycleCoord hl h θ) =
      V_P1 + V_P2 + V_PM + V_Δ + V_nat := by
    ext idx
    simp only [Pi.sub_apply, Pi.add_apply]
    unfold modelFourCycleCoord nativeFourCycleCoord
    simp_rw [hcell_eq, hgeo_decomp]
    simp only [mul_add, Finset.sum_add_distrib]
    have hp1_eq : (∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
          F_val idx u₀ u₁ u₂ u₃ *
            if u₀ = u₂ then ((wt u₀ * wt u₁ * wt u₃ : ℝ) : ℂ) *
              normCumulantArray J₀ m 2 ![u₀.1, u₃.1] * normCumulantArray J₀ m 2 ![u₂.1, u₁.1] else 0) =
        ∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
          F_val idx u₀ u₁ u₀ u₃ * ((wt u₀ * wt u₁ * wt u₃ : ℝ) : ℂ) *
            normCumulantArray J₀ m 2 ![u₀.1, u₃.1] * normCumulantArray J₀ m 2 ![u₀.1, u₁.1] := by
      refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₃ _ => ?_
      rw [Finset.sum_eq_single u₀]
      · simp [mul_assoc]
      · intro u₂ _ hne; simp [Ne.symm hne]
      · intro h0; exact (h0 (Finset.mem_univ u₀)).elim
    have hp2_eq : (∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
          F_val idx u₀ u₁ u₂ u₃ *
            if u₁ = u₃ then ((wt u₀ * wt u₁ * wt u₂ : ℝ) : ℂ) *
              normCumulantArray J₀ m 2 ![u₀.1, u₁.1] * normCumulantArray J₀ m 2 ![u₃.1, u₂.1] else 0) =
        ∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J,
          F_val idx u₀ u₁ u₂ u₁ * ((wt u₀ * wt u₁ * wt u₂ : ℝ) : ℂ) *
            normCumulantArray J₀ m 2 ![u₀.1, u₁.1] * normCumulantArray J₀ m 2 ![u₁.1, u₂.1] := by
      refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
      rw [Finset.sum_eq_single u₁]
      · simp [mul_assoc]
      · intro u₃ _ hne; simp [Ne.symm hne]
      · intro h0; exact (h0 (Finset.mem_univ u₁)).elim
    have hc4_split : (∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
          F_val idx u₀ u₁ u₂ u₃ * (((wt u₀ * wt u₁ * wt u₂ * wt u₃ : ℝ) : ℂ) *
            normCumulantArray J₀ m 4 ![u₀.1, u₃.1, u₂.1, u₁.1])) =
        V_PM idx + V_Δ idx +
          (∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
            F_val idx u₀ u₁ u₂ u₃ *
            ((wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ *
              wtPM_pos hl hJ₀ hJ τ b u₂ * wtPM_pos hl hJ₀ hJ τ b u₃ : ℝ) : ℂ) *
            nativeCumulantCellAvg hl hJ₀ 4 ![u₀.1, u₁.1, u₂.1, u₃.1]) := by
      dsimp only [V_PM, V_Δ, Δ_rev]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun u₁ _ =>
        Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun u₃ _ => ?_
      have hrev := nativeCumulantCellAvg_rev_four hl hJ₀ u₀.1 u₁.1 u₂.1 u₃.1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      rw [hrev]; ring
    rw [hp1_eq, hp2_eq, hc4_split]
    dsimp only [V_P1, V_P2, V_nat]; push_cast; ring
  -- Bound each of the 5 pieces cleanly!
  have hF_pt : ∀ (idx : HeadIdx4 h) (u₀ u₁ u₂ u₃ : Fin J₀ × Fin J),
      ‖F_val idx u₀ u₁ u₂ u₃‖ ≤ M_F0 * ((h : ℝ) + 1) ^ 4 := fun idx u₀ u₁ u₂ u₃ => by
    dsimp only [F_val, M_F0]; unfold fullDressedBasis4 orthoBasis4
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    have hmi : ∀ i : Fin 4, ((idx.val i : ℝ) + 1) ≤ (h : ℝ) + 1 := fun i => by
      have h1 : idx.val i ≤ h :=
        (Finset.single_le_sum (f := fun t => idx.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property)
      exact_mod_cast Nat.add_le_add_right h1 1
    have hg := cG4.eval_abs_le hl hR.le (xs := ![newCellRep hl hJ u₀.2, newCellRep hl hJ u₁.2, newCellRep hl hJ u₂.2, newCellRep hl hJ u₃.2])
      (fun i => by fin_cases i <;> exact newCellRep_mem hl hJ _)
    have hp : (∏ i : Fin 4, |orthoQHermite lam (idx.val i) ((![newCellRep hl hJ u₀.2, newCellRep hl hJ u₁.2,
          newCellRep hl hJ u₂.2, newCellRep hl hJ u₃.2] : Fin 4 → ℝ) i)|) ≤ (qHermiteConst lam * ((h : ℝ) + 1)) ^ 4 := by
      calc _ ≤ ∏ _i : Fin 4, (qHermiteConst lam * ((h : ℝ) + 1)) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ =>
              (orthoQHermite_abs_le hl (idx.val i) (by fin_cases i <;> exact newCellRep_mem hl hJ _)).trans
                (mul_le_mul_of_nonneg_left (hmi i) hBq.le)
        _ = _ := by simp
    exact (mul_le_mul hg hp (Finset.prod_nonneg fun _ _ => abs_nonneg _) hcG4_nn).trans_eq (by rw [mul_pow]; ring)
  have hhs_from_pt : ∀ (v : HeadIdx4 h → ℂ) (B : ℝ), 0 ≤ B → (∀ idx, ‖v idx‖ ≤ B) →
      hsNorm s v ≤ ((h : ℝ) + 1) ^ (4 * s + 4) * B := fun v B hB hv => by
    refine (hsNorm_le_sum_weighted v).trans ?_
    have hmi : ∀ (idx : HeadIdx4 h) (i : Fin 4), ((idx.val i : ℝ) + 1) ≤ (h : ℝ) + 1 := fun idx i => by
      have h1 : idx.val i ≤ h :=
        (Finset.single_le_sum (f := fun t => idx.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property)
      exact_mod_cast Nat.add_le_add_right h1 1
    have hcard_head : ((Finset.univ : Finset (HeadIdx4 h)).card : ℝ) ≤ ((h : ℝ) + 1) ^ 4 := by
      let emb : HeadIdx4 h ↪ (Fin 4 → Fin (h + 1)) :=
        ⟨fun idx i => ⟨idx.val i, Nat.lt_succ_of_le
          ((Finset.single_le_sum (f := fun t => idx.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
            (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property))⟩,
         fun a b hab => Subtype.ext (funext fun i => congrArg Fin.val (congrFun hab i))⟩
      exact_mod_cast (show (Finset.univ : Finset (HeadIdx4 h)).card ≤ (h + 1) ^ 4 by
        simpa [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective _ emb.injective)
    have hstd : ∀ idx : HeadIdx4 h, stdWeight s idx.val ≤ ((h : ℝ) + 1) ^ (4 * s) := fun idx => by
      unfold stdWeight
      calc ∏ i : Fin 4, ((idx.val i : ℝ) + 1) ^ s
          ≤ ∏ _i : Fin 4, ((h : ℝ) + 1) ^ s := Finset.prod_le_prod (fun _ _ => by positivity) fun i _ =>
            pow_le_pow_left₀ (by positivity) (hmi idx i) s
        _ = ((h : ℝ) + 1) ^ (4 * s) := by rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
    calc _ ≤ ∑ _idx : HeadIdx4 h, (((h : ℝ) + 1) ^ (4 * s) * B) :=
          Finset.sum_le_sum fun idx _ => mul_le_mul (hstd idx) (hv idx) (norm_nonneg _) (by positivity)
      _ = ((Finset.univ : Finset (HeadIdx4 h)).card : ℝ) * (((h : ℝ) + 1) ^ (4 * s) * B) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((h : ℝ) + 1) ^ 4 * (((h : ℝ) + 1) ^ (4 * s) * B) := mul_le_mul_of_nonneg_right hcard_head (by positivity)
      _ = ((h : ℝ) + 1) ^ (4 * s + 4) * B := by rw [pow_add]; ring
  have hk2_diff : ∀ α β γ δ : Fin J₀,
      ‖normCumulantArray J₀ m 2 ![α, β] * normCumulantArray J₀ m 2 ![γ, δ] - 1‖ ≤
        2 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ := fun α β γ δ => by
    rw [hm2 ![α, β], hm2 ![γ, δ]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    let e : ℝ := (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹
    have he0 : 0 ≤ e := by dsimp only [e]; positivity
    have he1 : e ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hn0_pos))
    have heC : ((((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ : ℂ) = (e : ℂ) := by dsimp only [e]; push_cast; rfl
    by_cases h1 : α = β <;> by_cases h2 : γ = δ <;> simp only [h1, h2, ↓reduceIte, heC]
    · have hcast : ((1 : ℂ) - (e : ℂ)) * ((1 : ℂ) - (e : ℂ)) - 1 = (((e * (e - 2) : ℝ)) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg he0, abs_of_nonpos (by linarith)]
      nlinarith
    · have hcast : ((1 : ℂ) - (e : ℂ)) * (1 - 0) - 1 = (((-e : ℝ)) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg he0]; linarith
    · have hcast : ((1 : ℂ) - 0) * ((1 : ℂ) - (e : ℂ)) - 1 = (((-e : ℝ)) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg he0]; linarith
    · norm_num
  -- (a) `V_P1` and `V_P2` bounds:
  have hVP1_bd : hsNorm s V_P1 ≤
      ((h : ℝ) + 1) ^ (4 * s + 11) * (2 * M_F0 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + C_pair * coarseMeshDiam hl hJ) := by
    have hpt : ∀ idx : HeadIdx4 h, ‖V_P1 idx‖ ≤
        ((h : ℝ) + 1) ^ 7 * (2 * M_F0 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + C_pair * coarseMeshDiam hl hJ) := fun idx => by
      dsimp only [V_P1]
      have h1sum : (∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
            F_val idx u₀ u₁ u₀ u₃ * ((wt u₀ * wt u₁ * wt u₃ : ℝ) : ℂ)) =
          (((J : ℝ)⁻¹ ^ 3 * ∑ a₀ : Fin J, ∑ a₁ : Fin J, ∑ a₃ : Fin J,
            fullDressedBasis4 lam idx.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁)
              (newCellRep hl hJ a₀) (newCellRep hl hJ a₃) : ℝ) : ℂ) := by
        simp_rw [Fintype.sum_prod_type_right]
        calc (∑ a₀ : Fin J, ∑ α₀ : Fin J₀, ∑ a₁ : Fin J, ∑ α₁ : Fin J₀, ∑ a₃ : Fin J, ∑ α₃ : Fin J₀,
                F_val idx (α₀, a₀) (α₁, a₁) (α₀, a₀) (α₃, a₃) * ((wt (α₀, a₀) * wt (α₁, a₁) * wt (α₃, a₃) : ℝ) : ℂ))
            = ∑ a₀ : Fin J, ∑ a₁ : Fin J, ∑ a₃ : Fin J,
                (fullDressedBasis4 lam idx.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁)
                  (newCellRep hl hJ a₀) (newCellRep hl hJ a₃) : ℂ) *
                (((J : ℝ)⁻¹ ^ 3 : ℝ) : ℂ) := by
              have hstep : ∀ a₀ a₁ a₃ : Fin J,
                  (∑ α₀ : Fin J₀, ∑ α₁ : Fin J₀, ∑ α₃ : Fin J₀,
                    F_val idx (α₀, a₀) (α₁, a₁) (α₀, a₀) (α₃, a₃) * ((wt (α₀, a₀) * wt (α₁, a₁) * wt (α₃, a₃) : ℝ) : ℂ)) =
                  (fullDressedBasis4 lam idx.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁)
                    (newCellRep hl hJ a₀) (newCellRep hl hJ a₃) : ℂ) * (((J : ℝ)⁻¹ ^ 3 : ℝ) : ℂ) := fun a₀ a₁ a₃ => by
                dsimp only [F_val]; simp_rw [← Finset.mul_sum]; congr 1
                simp_rw [← Complex.ofReal_sum]; congr 1
                calc ∑ α₀ : Fin J₀, ∑ α₁ : Fin J₀, ∑ α₃ : Fin J₀, wt (α₀, a₀) * wt (α₁, a₁) * wt (α₃, a₃)
                    = (∑ α₀ : Fin J₀, wt (α₀, a₀)) * (∑ α₁ : Fin J₀, wt (α₁, a₁)) * (∑ α₃ : Fin J₀, wt (α₃, a₃)) := by
                      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
                  _ = (J : ℝ)⁻¹ ^ 3 := by rw [hmarg a₀, hmarg a₁, hmarg a₃]; ring
              refine Finset.sum_congr rfl fun a₀ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a₁ _ => ?_
              have h2 : (∑ α₀ : Fin J₀, ∑ α₁ : Fin J₀, ∑ a₃ : Fin J, ∑ α₃ : Fin J₀,
                    F_val idx (α₀, a₀) (α₁, a₁) (α₀, a₀) (α₃, a₃) * ((wt (α₀, a₀) * wt (α₁, a₁) * wt (α₃, a₃) : ℝ) : ℂ)) =
                  ∑ a₃ : Fin J, ∑ α₀ : Fin J₀, ∑ α₁ : Fin J₀, ∑ α₃ : Fin J₀,
                    F_val idx (α₀, a₀) (α₁, a₁) (α₀, a₀) (α₃, a₃) * ((wt (α₀, a₀) * wt (α₁, a₁) * wt (α₃, a₃) : ℝ) : ℂ) := by
                trans (∑ α₀ : Fin J₀, ∑ a₃ : Fin J, ∑ α₁ : Fin J₀, ∑ α₃ : Fin J₀,
                  F_val idx (α₀, a₀) (α₁, a₁) (α₀, a₀) (α₃, a₃) * ((wt (α₀, a₀) * wt (α₁, a₁) * wt (α₃, a₃) : ℝ) : ℂ))
                · refine Finset.sum_congr rfl fun α₀ _ => Finset.sum_comm
                · exact Finset.sum_comm
              rw [h2]; exact Finset.sum_congr rfl fun a₃ _ => hstep a₀ a₁ a₃
          _ = _ := by
              push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₀ _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₃ _ => by ring
      have hsplit : (∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
            F_val idx u₀ u₁ u₀ u₃ * ((wt u₀ * wt u₁ * wt u₃ : ℝ) : ℂ) *
              normCumulantArray J₀ m 2 ![u₀.1, u₃.1] * normCumulantArray J₀ m 2 ![u₀.1, u₁.1]) -
          ((∫ x₀, ∫ x₁, ∫ x₃, fullDressedBasis4 lam idx.val x₀ x₁ x₀ x₃ ∂μ ∂μ ∂μ : ℝ) : ℂ) =
        (∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
          F_val idx u₀ u₁ u₀ u₃ * ((wt u₀ * wt u₁ * wt u₃ : ℝ) : ℂ) *
            (normCumulantArray J₀ m 2 ![u₀.1, u₃.1] * normCumulantArray J₀ m 2 ![u₀.1, u₁.1] - 1)) +
        ((((J : ℝ)⁻¹ ^ 3 * ∑ a₀ : Fin J, ∑ a₁ : Fin J, ∑ a₃ : Fin J,
          fullDressedBasis4 lam idx.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁)
            (newCellRep hl hJ a₀) (newCellRep hl hJ a₃) : ℝ) : ℂ) -
         ((∫ x₀, ∫ x₁, ∫ x₃, fullDressedBasis4 lam idx.val x₀ x₁ x₀ x₃ ∂μ ∂μ ∂μ : ℝ) : ℂ)) := by
        rw [← h1sum]; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, mul_assoc]; ring
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
            F_val idx u₀ u₁ u₀ u₃ * ((wt u₀ * wt u₁ * wt u₃ : ℝ) : ℂ) *
              (normCumulantArray J₀ m 2 ![u₀.1, u₃.1] * normCumulantArray J₀ m 2 ![u₀.1, u₁.1] - 1)‖ ≤
          M_F0 * ((h : ℝ) + 1) ^ 4 * (2 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹) := by
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
                (wt u₀ * wt u₁ * wt u₃) * (M_F0 * ((h : ℝ) + 1) ^ 4 * (2 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹)) := by
              refine Finset.sum_le_sum fun u₀ _ => (norm_sum_le _ _).trans
                (Finset.sum_le_sum fun u₁ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun u₃ _ => ?_))
              rw [norm_mul, norm_mul]
              have hwn : ‖((wt u₀ * wt u₁ * wt u₃ : ℝ) : ℂ)‖ = wt u₀ * wt u₁ * wt u₃ := by
                rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hwt_nn u₀) (hwt_nn u₁)) (hwt_nn u₃))]
              rw [hwn]
              have hM0_nn : 0 ≤ M_F0 := by dsimp only [M_F0]; positivity
              have hwt3_nn : 0 ≤ wt u₀ * wt u₁ * wt u₃ := mul_nonneg (mul_nonneg (hwt_nn u₀) (hwt_nn u₁)) (hwt_nn u₃)
              calc ‖F_val idx u₀ u₁ u₀ u₃‖ * (wt u₀ * wt u₁ * wt u₃) * ‖_‖
                  ≤ (M_F0 * ((h : ℝ) + 1) ^ 4) * (wt u₀ * wt u₁ * wt u₃) * (2 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹) :=
                    mul_le_mul (mul_le_mul_of_nonneg_right (hF_pt idx u₀ u₁ u₀ u₃) hwt3_nn)
                      (hk2_diff u₀.1 u₃.1 u₀.1 u₁.1) (norm_nonneg _) (mul_nonneg (by positivity) hwt3_nn)
                _ = _ := by ring
          _ = (∑ u₀, wt u₀) * (∑ u₁, wt u₁) * (∑ u₃, wt u₃) * (M_F0 * ((h : ℝ) + 1) ^ 4 * (2 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹)) := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          _ = _ := by rw [hwt_sum]; ring
      have h2 : ‖(((J : ℝ)⁻¹ ^ 3 * ∑ a₀ : Fin J, ∑ a₁ : Fin J, ∑ a₃ : Fin J,
            fullDressedBasis4 lam idx.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁)
              (newCellRep hl hJ a₀) (newCellRep hl hJ a₃) : ℝ) : ℂ) -
           ((∫ x₀, ∫ x₁, ∫ x₃, fullDressedBasis4 lam idx.val x₀ x₁ x₀ x₃ ∂μ ∂μ ∂μ : ℝ) : ℂ)‖ ≤
          C_pair * ((h : ℝ) + 1) ^ 7 * coarseMeshDiam hl hJ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact (hpair_bd hJ h idx).1
      have h1h : (1 : ℝ) ≤ (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
      have hp47 : ((h : ℝ) + 1) ^ 4 ≤ ((h : ℝ) + 1) ^ 7 := pow_le_pow_right₀ h1h (by omega)
      have hM0_nn : 0 ≤ M_F0 := by dsimp only [M_F0]; positivity
      have h1' : M_F0 * ((h : ℝ) + 1) ^ 4 * (2 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹) ≤
          ((h : ℝ) + 1) ^ 7 * (2 * M_F0 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹) := by
        have := mul_le_mul_of_nonneg_right hp47 (show 0 ≤ 2 * M_F0 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ by positivity)
        linarith
      linarith [h1, h1', h2]
    refine (hhs_from_pt V_P1 _ (by dsimp only [M_F0]; have := coarseMeshDiam_nonneg hl hJ; positivity) hpt).trans_eq ?_
    rw [show 4 * s + 11 = (4 * s + 4) + 7 by omega, pow_add]; ring
  have hVP2_bd : hsNorm s V_P2 ≤
      ((h : ℝ) + 1) ^ (4 * s + 11) * (2 * M_F0 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + C_pair * coarseMeshDiam hl hJ) := by
    have hpt : ∀ idx : HeadIdx4 h, ‖V_P2 idx‖ ≤
        ((h : ℝ) + 1) ^ 7 * (2 * M_F0 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + C_pair * coarseMeshDiam hl hJ) := fun idx => by
      dsimp only [V_P2]
      have h1sum : (∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J,
            F_val idx u₀ u₁ u₂ u₁ * ((wt u₀ * wt u₁ * wt u₂ : ℝ) : ℂ)) =
          (((J : ℝ)⁻¹ ^ 3 * ∑ a₀ : Fin J, ∑ a₁ : Fin J, ∑ a₂ : Fin J,
            fullDressedBasis4 lam idx.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁)
              (newCellRep hl hJ a₂) (newCellRep hl hJ a₁) : ℝ) : ℂ) := by
        simp_rw [Fintype.sum_prod_type_right]
        calc (∑ a₀ : Fin J, ∑ α₀ : Fin J₀, ∑ a₁ : Fin J, ∑ α₁ : Fin J₀, ∑ a₂ : Fin J, ∑ α₂ : Fin J₀,
                F_val idx (α₀, a₀) (α₁, a₁) (α₂, a₂) (α₁, a₁) * ((wt (α₀, a₀) * wt (α₁, a₁) * wt (α₂, a₂) : ℝ) : ℂ))
            = ∑ a₀ : Fin J, ∑ a₁ : Fin J, ∑ a₂ : Fin J,
                (fullDressedBasis4 lam idx.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁)
                  (newCellRep hl hJ a₂) (newCellRep hl hJ a₁) : ℂ) *
                (((J : ℝ)⁻¹ ^ 3 : ℝ) : ℂ) := by
              have hstep : ∀ a₀ a₁ a₂ : Fin J,
                  (∑ α₀ : Fin J₀, ∑ α₁ : Fin J₀, ∑ α₂ : Fin J₀,
                    F_val idx (α₀, a₀) (α₁, a₁) (α₂, a₂) (α₁, a₁) * ((wt (α₀, a₀) * wt (α₁, a₁) * wt (α₂, a₂) : ℝ) : ℂ)) =
                  (fullDressedBasis4 lam idx.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁)
                    (newCellRep hl hJ a₂) (newCellRep hl hJ a₁) : ℂ) * (((J : ℝ)⁻¹ ^ 3 : ℝ) : ℂ) := fun a₀ a₁ a₂ => by
                dsimp only [F_val]; simp_rw [← Finset.mul_sum]; congr 1
                simp_rw [← Complex.ofReal_sum]; congr 1
                calc ∑ α₀ : Fin J₀, ∑ α₁ : Fin J₀, ∑ α₂ : Fin J₀, wt (α₀, a₀) * wt (α₁, a₁) * wt (α₂, a₂)
                    = (∑ α₀ : Fin J₀, wt (α₀, a₀)) * (∑ α₁ : Fin J₀, wt (α₁, a₁)) * (∑ α₂ : Fin J₀, wt (α₂, a₂)) := by
                      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
                  _ = (J : ℝ)⁻¹ ^ 3 := by rw [hmarg a₀, hmarg a₁, hmarg a₂]; ring
              refine Finset.sum_congr rfl fun a₀ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a₁ _ => ?_
              have h2 : (∑ α₀ : Fin J₀, ∑ α₁ : Fin J₀, ∑ a₂ : Fin J, ∑ α₂ : Fin J₀,
                    F_val idx (α₀, a₀) (α₁, a₁) (α₂, a₂) (α₁, a₁) * ((wt (α₀, a₀) * wt (α₁, a₁) * wt (α₂, a₂) : ℝ) : ℂ)) =
                  ∑ a₂ : Fin J, ∑ α₀ : Fin J₀, ∑ α₁ : Fin J₀, ∑ α₂ : Fin J₀,
                    F_val idx (α₀, a₀) (α₁, a₁) (α₂, a₂) (α₁, a₁) * ((wt (α₀, a₀) * wt (α₁, a₁) * wt (α₂, a₂) : ℝ) : ℂ) := by
                trans (∑ α₀ : Fin J₀, ∑ a₂ : Fin J, ∑ α₁ : Fin J₀, ∑ α₂ : Fin J₀,
                  F_val idx (α₀, a₀) (α₁, a₁) (α₂, a₂) (α₁, a₁) * ((wt (α₀, a₀) * wt (α₁, a₁) * wt (α₂, a₂) : ℝ) : ℂ))
                · refine Finset.sum_congr rfl fun α₀ _ => Finset.sum_comm
                · exact Finset.sum_comm
              rw [h2]; exact Finset.sum_congr rfl fun a₂ _ => hstep a₀ a₁ a₂
          _ = _ := by
              push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₀ _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => by ring
      have hsplit : (∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J,
            F_val idx u₀ u₁ u₂ u₁ * ((wt u₀ * wt u₁ * wt u₂ : ℝ) : ℂ) *
              normCumulantArray J₀ m 2 ![u₀.1, u₁.1] * normCumulantArray J₀ m 2 ![u₁.1, u₂.1]) -
          ((∫ x₀, ∫ x₁, ∫ x₂, fullDressedBasis4 lam idx.val x₀ x₁ x₂ x₁ ∂μ ∂μ ∂μ : ℝ) : ℂ) =
        (∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J,
          F_val idx u₀ u₁ u₂ u₁ * ((wt u₀ * wt u₁ * wt u₂ : ℝ) : ℂ) *
            (normCumulantArray J₀ m 2 ![u₀.1, u₁.1] * normCumulantArray J₀ m 2 ![u₁.1, u₂.1] - 1)) +
        ((((J : ℝ)⁻¹ ^ 3 * ∑ a₀ : Fin J, ∑ a₁ : Fin J, ∑ a₂ : Fin J,
          fullDressedBasis4 lam idx.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁)
            (newCellRep hl hJ a₂) (newCellRep hl hJ a₁) : ℝ) : ℂ) -
         ((∫ x₀, ∫ x₁, ∫ x₂, fullDressedBasis4 lam idx.val x₀ x₁ x₂ x₁ ∂μ ∂μ ∂μ : ℝ) : ℂ)) := by
        rw [← h1sum]; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, mul_assoc]; ring
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J,
            F_val idx u₀ u₁ u₂ u₁ * ((wt u₀ * wt u₁ * wt u₂ : ℝ) : ℂ) *
              (normCumulantArray J₀ m 2 ![u₀.1, u₁.1] * normCumulantArray J₀ m 2 ![u₁.1, u₂.1] - 1)‖ ≤
          M_F0 * ((h : ℝ) + 1) ^ 4 * (2 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹) := by
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J,
                (wt u₀ * wt u₁ * wt u₂) * (M_F0 * ((h : ℝ) + 1) ^ 4 * (2 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹)) := by
              refine Finset.sum_le_sum fun u₀ _ => (norm_sum_le _ _).trans
                (Finset.sum_le_sum fun u₁ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun u₂ _ => ?_))
              rw [norm_mul, norm_mul]
              have hwn : ‖((wt u₀ * wt u₁ * wt u₂ : ℝ) : ℂ)‖ = wt u₀ * wt u₁ * wt u₂ := by
                rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hwt_nn u₀) (hwt_nn u₁)) (hwt_nn u₂))]
              rw [hwn]
              have hM0_nn : 0 ≤ M_F0 := by dsimp only [M_F0]; positivity
              have hwt3_nn : 0 ≤ wt u₀ * wt u₁ * wt u₂ := mul_nonneg (mul_nonneg (hwt_nn u₀) (hwt_nn u₁)) (hwt_nn u₂)
              calc ‖F_val idx u₀ u₁ u₂ u₁‖ * (wt u₀ * wt u₁ * wt u₂) * ‖_‖
                  ≤ (M_F0 * ((h : ℝ) + 1) ^ 4) * (wt u₀ * wt u₁ * wt u₂) * (2 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹) :=
                    mul_le_mul (mul_le_mul_of_nonneg_right (hF_pt idx u₀ u₁ u₂ u₁) hwt3_nn)
                      (hk2_diff u₀.1 u₁.1 u₁.1 u₂.1) (norm_nonneg _) (mul_nonneg (by positivity) hwt3_nn)
                _ = _ := by ring
          _ = (∑ u₀, wt u₀) * (∑ u₁, wt u₁) * (∑ u₂, wt u₂) * (M_F0 * ((h : ℝ) + 1) ^ 4 * (2 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹)) := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          _ = _ := by rw [hwt_sum]; ring
      have h2 : ‖(((J : ℝ)⁻¹ ^ 3 * ∑ a₀ : Fin J, ∑ a₁ : Fin J, ∑ a₂ : Fin J,
            fullDressedBasis4 lam idx.val (newCellRep hl hJ a₀) (newCellRep hl hJ a₁)
              (newCellRep hl hJ a₂) (newCellRep hl hJ a₁) : ℝ) : ℂ) -
           ((∫ x₀, ∫ x₁, ∫ x₂, fullDressedBasis4 lam idx.val x₀ x₁ x₂ x₁ ∂μ ∂μ ∂μ : ℝ) : ℂ)‖ ≤
          C_pair * ((h : ℝ) + 1) ^ 7 * coarseMeshDiam hl hJ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact (hpair_bd hJ h idx).2
      have h1h : (1 : ℝ) ≤ (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
      have hp47 : ((h : ℝ) + 1) ^ 4 ≤ ((h : ℝ) + 1) ^ 7 := pow_le_pow_right₀ h1h (by omega)
      have hM0_nn : 0 ≤ M_F0 := by dsimp only [M_F0]; positivity
      have h1' : M_F0 * ((h : ℝ) + 1) ^ 4 * (2 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹) ≤
          ((h : ℝ) + 1) ^ 7 * (2 * M_F0 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹) := by
        have := mul_le_mul_of_nonneg_right hp47 (show 0 ≤ 2 * M_F0 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ by positivity)
        linarith
      linarith [h1, h1', h2]
    refine (hhs_from_pt V_P2 _ (by dsimp only [M_F0]; have := coarseMeshDiam_nonneg hl hJ; positivity) hpt).trans_eq ?_
    rw [show 4 * s + 11 = (4 * s + 4) + 7 by omega, pow_add]; ring
  -- (b) `V_PM` bound (`≤ 4 * M_F0 * (cK4.norm + 1) * (1 + ε_4) * (h + 1)^{4s + 8} * δ_PM`):
  have hVPM_bd : hsNorm s V_PM ≤
      4 * M_F0 * (cK4.norm + 1) * (1 + ε_4) * ((h : ℝ) + 1) ^ (4 * s + 8) * δ_PM := by
    have h4diff : (∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
          |wt u₀ * wt u₁ * wt u₂ * wt u₃ -
            wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ *
              wtPM_pos hl hJ₀ hJ τ b u₂ * wtPM_pos hl hJ₀ hJ τ b u₃|) ≤ 4 * δ_PM := by
      have htele : ∀ u₀ u₁ u₂ u₃,
          |wt u₀ * wt u₁ * wt u₂ * wt u₃ -
            wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ *
              wtPM_pos hl hJ₀ hJ τ b u₂ * wtPM_pos hl hJ₀ hJ τ b u₃| ≤
          |wt u₀ - wtPM_pos hl hJ₀ hJ τ b u₀| * wt u₁ * wt u₂ * wt u₃ +
          wtPM_pos hl hJ₀ hJ τ b u₀ * |wt u₁ - wtPM_pos hl hJ₀ hJ τ b u₁| * wt u₂ * wt u₃ +
          wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ * |wt u₂ - wtPM_pos hl hJ₀ hJ τ b u₂| * wt u₃ +
          wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ * wtPM_pos hl hJ₀ hJ τ b u₂ * |wt u₃ - wtPM_pos hl hJ₀ hJ τ b u₃| := by
        intro u₀ u₁ u₂ u₃
        have heq : wt u₀ * wt u₁ * wt u₂ * wt u₃ -
            wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ *
              wtPM_pos hl hJ₀ hJ τ b u₂ * wtPM_pos hl hJ₀ hJ τ b u₃ =
            (wt u₀ - wtPM_pos hl hJ₀ hJ τ b u₀) * wt u₁ * wt u₂ * wt u₃ +
            wtPM_pos hl hJ₀ hJ τ b u₀ * (wt u₁ - wtPM_pos hl hJ₀ hJ τ b u₁) * wt u₂ * wt u₃ +
            wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ * (wt u₂ - wtPM_pos hl hJ₀ hJ τ b u₂) * wt u₃ +
            wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ * wtPM_pos hl hJ₀ hJ τ b u₂ * (wt u₃ - wtPM_pos hl hJ₀ hJ τ b u₃) := by ring
        rw [heq]
        have htri4 : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d =>
          (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
        refine (htri4 _ _ _ _).trans_eq ?_
        simp only [abs_mul, abs_of_nonneg (hwt_nn _), abs_of_nonneg (hwtPM_nn _)]
      refine (Finset.sum_le_sum fun u₀ _ => Finset.sum_le_sum fun u₁ _ =>
        Finset.sum_le_sum fun u₂ _ => Finset.sum_le_sum fun u₃ _ => htele u₀ u₁ u₂ u₃).trans ?_
      have hsum4 : ∀ (f₀ f₁ f₂ f₃ : Fin J₀ × Fin J → ℝ),
          (∑ u₀, ∑ u₁, ∑ u₂, ∑ u₃, f₀ u₀ * f₁ u₁ * f₂ u₂ * f₃ u₃) =
          (∑ u₀, f₀ u₀) * (∑ u₁, f₁ u₁) * (∑ u₂, f₂ u₂) * (∑ u₃, f₃ u₃) := fun f₀ f₁ f₂ f₃ => by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
          ← Finset.mul_sum, ← Finset.sum_mul]
      simp_rw [Finset.sum_add_distrib, hsum4]
      have hδ_nn : 0 ≤ δ_PM := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hPM_nn : 0 ≤ ∑ u, wtPM_pos hl hJ₀ hJ τ b u := Finset.sum_nonneg fun _ _ => hwtPM_nn _
      have h1 : δ_PM * 1 * 1 * 1 = δ_PM := by ring
      have h2 : (∑ u, wtPM_pos hl hJ₀ hJ τ b u) * δ_PM * 1 * 1 ≤ δ_PM := by
        simpa [mul_one] using mul_le_of_le_one_left hδ_nn hwtPM_sum
      have h3 : (∑ u, wtPM_pos hl hJ₀ hJ τ b u) * (∑ u, wtPM_pos hl hJ₀ hJ τ b u) * δ_PM * 1 ≤ δ_PM := by
        calc _ ≤ 1 * 1 * δ_PM * 1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul hwtPM_sum hwtPM_sum hPM_nn zero_le_one) hδ_nn) zero_le_one
          _ = δ_PM := by ring
      have h4 : (∑ u, wtPM_pos hl hJ₀ hJ τ b u) * (∑ u, wtPM_pos hl hJ₀ hJ τ b u) * (∑ u, wtPM_pos hl hJ₀ hJ τ b u) * δ_PM ≤ δ_PM := by
        calc _ ≤ 1 * 1 * 1 * δ_PM := mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul hwtPM_sum hwtPM_sum hPM_nn zero_le_one) hwtPM_sum hPM_nn (by norm_num)) hδ_nn
          _ = δ_PM := by ring
      rw [hwt_sum]
      dsimp only [δ_PM, wt] at *
      linarith
    have hk4_pt : ∀ αs : Fin 4 → Fin J₀, ‖normCumulantArray J₀ m 4 αs‖ ≤ (cK4.norm + 1) * (1 + ε_4) := fun αs => by
      have h1 : ‖normCumulantArray J₀ m 4 αs‖ ≤
          ‖nativeCumulantCellAvg hl hJ₀ 4 αs‖ + ‖normCumulantArray J₀ m 4 αs - nativeCumulantCellAvg hl hJ₀ 4 αs‖ := by
        have h := norm_add_le (nativeCumulantCellAvg hl hJ₀ 4 αs)
          (normCumulantArray J₀ m 4 αs - nativeCumulantCellAvg hl hJ₀ 4 αs)
        rwa [add_sub_cancel] at h
      have h2 := nativeCumulantCellAvg_norm_le hl hJ₀ (by omega) αs
      have h3 : ‖normCumulantArray J₀ m 4 αs - nativeCumulantCellAvg hl hJ₀ 4 αs‖ ≤ ε_4 :=
        norm_le_projEntryNorm (fun βs => normCumulantArray J₀ m 4 βs - nativeCumulantCellAvg hl hJ₀ 4 βs) αs
      have hε_nn : 0 ≤ ε_4 := projEntryNorm_nonneg _
      nlinarith
    have hpt : ∀ idx : HeadIdx4 h, ‖V_PM idx‖ ≤ 4 * M_F0 * (cK4.norm + 1) * (1 + ε_4) * ((h : ℝ) + 1) ^ 4 * δ_PM := fun idx => by
      dsimp only [V_PM]
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
              |wt u₀ * wt u₁ * wt u₂ * wt u₃ -
                wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ *
                  wtPM_pos hl hJ₀ hJ τ b u₂ * wtPM_pos hl hJ₀ hJ τ b u₃| *
              (M_F0 * ((h : ℝ) + 1) ^ 4 * ((cK4.norm + 1) * (1 + ε_4))) := by
            refine Finset.sum_le_sum fun u₀ _ => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun u₁ _ => (norm_sum_le _ _).trans
                (Finset.sum_le_sum fun u₂ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun u₃ _ => ?_)))
            rw [norm_mul, norm_mul, ← Complex.ofReal_sub]
            have hwn : ‖((wt u₀ * wt u₁ * wt u₂ * wt u₃ -
                wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ *
                  wtPM_pos hl hJ₀ hJ τ b u₂ * wtPM_pos hl hJ₀ hJ τ b u₃ : ℝ) : ℂ)‖ =
                |wt u₀ * wt u₁ * wt u₂ * wt u₃ -
                  wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ *
                    wtPM_pos hl hJ₀ hJ τ b u₂ * wtPM_pos hl hJ₀ hJ τ b u₃| := by
              rw [Complex.norm_real, Real.norm_eq_abs]
            rw [hwn]
            have hM0_nn : 0 ≤ M_F0 := by dsimp only [M_F0]; positivity
            have hε_nn : 0 ≤ ε_4 := projEntryNorm_nonneg _
            calc ‖F_val idx u₀ u₁ u₂ u₃‖ *
                    |wt u₀ * wt u₁ * wt u₂ * wt u₃ -
                      wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ *
                        wtPM_pos hl hJ₀ hJ τ b u₂ * wtPM_pos hl hJ₀ hJ τ b u₃| *
                    ‖normCumulantArray J₀ m 4 ![u₀.1, u₃.1, u₂.1, u₁.1]‖
                ≤ (M_F0 * ((h : ℝ) + 1) ^ 4) *
                    |wt u₀ * wt u₁ * wt u₂ * wt u₃ -
                      wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ *
                        wtPM_pos hl hJ₀ hJ τ b u₂ * wtPM_pos hl hJ₀ hJ τ b u₃| *
                    ((cK4.norm + 1) * (1 + ε_4)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (hF_pt idx u₀ u₁ u₂ u₃) (abs_nonneg _))
                    (hk4_pt _) (norm_nonneg _) (by positivity)
              _ = _ := by ring
        _ = (∑ u₀, ∑ u₁, ∑ u₂, ∑ u₃,
              |wt u₀ * wt u₁ * wt u₂ * wt u₃ -
                wtPM_pos hl hJ₀ hJ τ b u₀ * wtPM_pos hl hJ₀ hJ τ b u₁ *
                  wtPM_pos hl hJ₀ hJ τ b u₂ * wtPM_pos hl hJ₀ hJ τ b u₃|) *
            (M_F0 * ((h : ℝ) + 1) ^ 4 * ((cK4.norm + 1) * (1 + ε_4))) := by
            simp_rw [← Finset.sum_mul]
        _ ≤ (4 * δ_PM) * (M_F0 * ((h : ℝ) + 1) ^ 4 * ((cK4.norm + 1) * (1 + ε_4))) := by
            have hM0_nn : 0 ≤ M_F0 := by dsimp only [M_F0]; positivity
            have hε_nn : 0 ≤ ε_4 := projEntryNorm_nonneg _
            exact mul_le_mul_of_nonneg_right h4diff (by positivity)
        _ = _ := by ring
    have hM0_nn : 0 ≤ M_F0 := by dsimp only [M_F0]; positivity
    have hε_nn : 0 ≤ ε_4 := projEntryNorm_nonneg _
    have hδ_nn : 0 ≤ δ_PM := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine (hhs_from_pt V_PM _ (by positivity) hpt).trans_eq ?_
    rw [show 4 * s + 8 = (4 * s + 4) + 4 by omega, pow_add]; ring
  -- (c) `V_Δ` bound (`projEntryNorm Δ_rev = ε_4` by bijection!):
  have hproj_Δ : projEntryNorm Δ_rev = ε_4 := by
    let rev4 : (Fin 4 → Fin J₀) ≃ (Fin 4 → Fin J₀) :=
      { toFun := fun αs => ![αs 0, αs 3, αs 2, αs 1],
        invFun := fun αs => ![αs 0, αs 3, αs 2, αs 1],
        left_inv := fun αs => by ext i; fin_cases i <;> rfl,
        right_inv := fun αs => by ext i; fin_cases i <;> rfl }
    unfold projEntryNorm ε_4 Δ_rev
    exact rev4.sum_comp fun αs => ‖normCumulantArray J₀ m 4 αs - nativeCumulantCellAvg hl hJ₀ 4 αs‖
  have hVΔ_bd : hsNorm s V_Δ ≤
      C_Δ * (θ ^ (-(4 * s + 11 : ℤ)) + ((h : ℝ) + 1) ^ (4 * s + 18) * coarseMeshDiam hl hJ) * ε_4 := by
    have h1 := hΔ_bd hJ₀ hJ hτ hb hθ1 h Δ_rev
    rw [hproj_Δ] at h1
    have hθ_mono : θ ^ (-(4 * (s + 2) : ℤ)) ≤ θ ^ (-(4 * s + 11 : ℤ)) := by
      rw [show -(4 * (s + 2) : ℤ) = -((4 * s + 8 : ℕ) : ℤ) by omega,
        show -(4 * s + 11 : ℤ) = -((4 * s + 11 : ℕ) : ℤ) by omega,
        _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
      exact pow_le_pow_right₀ ((one_le_inv₀ hθpos).mpr hθ1) (by omega)
    have hε_nn : 0 ≤ ε_4 := projEntryNorm_nonneg _
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hθ_mono le_rfl) hCΔ_pos.le) hε_nn)
  -- (d) `V_nat` bound:
  have hVnat_bd : hsNorm s V_nat ≤
      C_nat * (θ ^ (-(4 * s + 11 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) +
        ((h : ℝ) + 1) ^ (4 * s + 18) * coarseMeshDiam hl hJ) :=
    hnat_bd hJ₀ hJ hτ hb hθ1 h
  -- Combine all 5 + `O(θ)` bounds cleanly!
  have h5tri : hsNorm s (V_P1 + V_P2 + V_PM + V_Δ + V_nat) ≤
      hsNorm s V_P1 + hsNorm s V_P2 + hsNorm s V_PM + hsNorm s V_Δ + hsNorm s V_nat := by
    have h1 := hsNorm_add_le s (V_P1 + V_P2 + V_PM + V_Δ) V_nat
    have h2 := hsNorm_add_le s (V_P1 + V_P2 + V_PM) V_Δ
    have h3 := hsNorm_add_le s (V_P1 + V_P2) V_PM
    have h4 := hsNorm_add_le s V_P1 V_P2
    linarith
  have h0_bd := hθ_bd h hθpos.le
  have hdecomp_hs : hsNorm s (modelFourCycleCoord hl (D := D) hJ nCell m h - nativeFourCycleCoord hl h θ) ≤
      hsNorm s V_P1 + hsNorm s V_P2 + hsNorm s V_PM + hsNorm s V_Δ + hsNorm s V_nat := by
    rw [hdecomp_vec]; exact h5tri
  have htot := htri_0.trans (add_le_add (hproj.trans hdecomp_hs) h0_bd)
  -- Compare each term to `C_s * (θ^{-(4s+11)} * (ε_4 + d_0^2 + τ⁻¹) + θ + (h+1)^{4s+18} * (1 + ε_4) * (δ_PM + d_fine + n0⁻²))`!
  have h1h : (1 : ℝ) ≤ (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
  have hp11 : ((h : ℝ) + 1) ^ (4 * s + 11) ≤ ((h : ℝ) + 1) ^ (4 * s + 18) := pow_le_pow_right₀ h1h (by omega)
  have hp8 : ((h : ℝ) + 1) ^ (4 * s + 8) ≤ ((h : ℝ) + 1) ^ (4 * s + 18) := pow_le_pow_right₀ h1h (by omega)
  have hε_nn : 0 ≤ ε_4 := projEntryNorm_nonneg _
  have hδ_nn : 0 ≤ δ_PM := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdf_nn : 0 ≤ coarseMeshDiam hl hJ := coarseMeshDiam_nonneg hl hJ
  have hd0_nn : 0 ≤ coarseMeshDiam hl hJ₀ ^ 2 := sq_nonneg _
  have hτi_nn : 0 ≤ τ⁻¹ := inv_nonneg.mpr hτ0
  have hn02_nn : 0 ≤ (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
  have hM0_nn : 0 ≤ M_F0 := by dsimp only [M_F0]; positivity
  have hθp : (0 : ℝ) ≤ θ ^ (-(4 * s + 11 : ℤ)) := zpow_nonneg hθpos.le _
  let S_slow := θ ^ (-(4 * s + 11 : ℤ)) * (ε_4 + coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)
  let S_fast := ((h : ℝ) + 1) ^ (4 * s + 18) * (1 + ε_4) *
      (δ_PM + coarseMeshDiam hl hJ + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹)
  have hS_slow_nn : 0 ≤ S_slow := by dsimp only [S_slow]; positivity
  have hS_fast_nn : 0 ≤ S_fast := by dsimp only [S_fast]; positivity
  have hP12_le : hsNorm s V_P1 + hsNorm s V_P2 ≤ (4 * M_F0 + 2 * C_pair) * S_fast := by
    have h1 : 2 * (((h : ℝ) + 1) ^ (4 * s + 11) * (2 * M_F0 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + C_pair * coarseMeshDiam hl hJ)) ≤
        (4 * M_F0 + 2 * C_pair) * S_fast := by
      have ha1 : ((h : ℝ) + 1) ^ (4 * s + 11) ≤ ((h : ℝ) + 1) ^ (4 * s + 18) * (1 + ε_4) :=
        hp11.trans (le_mul_of_one_le_right (by positivity) (by linarith))
      have hb1 : 4 * M_F0 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + 2 * C_pair * coarseMeshDiam hl hJ ≤
          (4 * M_F0 + 2 * C_pair) * (δ_PM + coarseMeshDiam hl hJ + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹) := by
        nlinarith [hM0_nn, hCpair_pos, hδ_nn, hdf_nn, hn02_nn]
      have hmul := mul_le_mul ha1 hb1 (by positivity) (by positivity)
      dsimp only [S_fast]; linarith
    linarith [hVP1_bd, hVP2_bd, h1]
  have hPM_le : hsNorm s V_PM ≤ 4 * M_F0 * (cK4.norm + 1) * S_fast := by
    refine hVPM_bd.trans ?_
    have hmul := mul_le_mul hp8 (show δ_PM ≤ δ_PM + coarseMeshDiam hl hJ + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ by linarith)
      hδ_nn (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 4 * M_F0 * (cK4.norm + 1) * (1 + ε_4) by positivity)
    dsimp only [S_fast]; linarith
  have hΔ_le : hsNorm s V_Δ ≤ C_Δ * (S_slow + S_fast) := by
    refine hVΔ_bd.trans ?_
    have ha1 : θ ^ (-(4 * s + 11 : ℤ)) * ε_4 ≤ S_slow := by
      dsimp only [S_slow]; exact mul_le_mul_of_nonneg_left (by linarith) hθp
    have hb1 : ((h : ℝ) + 1) ^ (4 * s + 18) * coarseMeshDiam hl hJ * ε_4 ≤ S_fast := by
      dsimp only [S_fast]
      have h1 : ε_4 ≤ 1 + ε_4 := by linarith
      have h2 : coarseMeshDiam hl hJ ≤ δ_PM + coarseMeshDiam hl hJ + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ := by linarith
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (pow_nonneg (by positivity : (0 : ℝ) ≤ (h : ℝ) + 1) (4 * s + 18)))
        h2 hdf_nn (by positivity)
      linarith
    have := mul_le_mul_of_nonneg_left (add_le_add ha1 hb1) hCΔ_pos.le
    linarith
  have hnat_le : hsNorm s V_nat ≤ C_nat * (S_slow + S_fast) := by
    refine hVnat_bd.trans ?_
    have ha1 : θ ^ (-(4 * s + 11 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) ≤ S_slow := by
      dsimp only [S_slow]; exact mul_le_mul_of_nonneg_left (by linarith) hθp
    have hb1 : ((h : ℝ) + 1) ^ (4 * s + 18) * coarseMeshDiam hl hJ ≤ S_fast := by
      dsimp only [S_fast]
      have h1 := le_mul_of_one_le_right (pow_nonneg (by positivity : (0 : ℝ) ≤ (h : ℝ) + 1) (4 * s + 18)) (by linarith : (1 : ℝ) ≤ 1 + ε_4)
      have h2 : coarseMeshDiam hl hJ ≤ δ_PM + coarseMeshDiam hl hJ + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ := by linarith
      exact mul_le_mul h1 h2 hdf_nn (by positivity)
    exact mul_le_mul_of_nonneg_left (add_le_add ha1 hb1) hCnat_pos.le
  have hC_sum : (4 * M_F0 + 2 * C_pair) + 4 * M_F0 * (cK4.norm + 1) + C_Δ + C_nat + C_θ ≤ 2 * C_s := by
    dsimp only [C_s]; nlinarith [hcK4_nn, hM0_nn, hCθ_pos, hCpair_pos, hCΔ_pos, hCnat_pos]
  -- Cleanly bound using `C_s`: notice `4 * M_F0 ≤ 4 * M_F0 * (cK4.norm + 1)`, so let's compare coefficients directly!
  have hc_slow : C_Δ + C_nat ≤ C_s := by dsimp only [C_s]; linarith [hCθ_pos, hCpair_pos, mul_nonneg hM0_nn (show 0 ≤ cK4.norm + 1 by linarith)]
  have hc_θ : C_θ ≤ C_s := by dsimp only [C_s]; linarith [hCpair_pos, hCΔ_pos, hCnat_pos, mul_nonneg hM0_nn (show 0 ≤ cK4.norm + 1 by linarith)]
  -- Note `4*M_F0 + 4*M_F0*(cK4+1) ≤ 8*M_F0*(cK4+1)`: bump `4` to `8` in `C_s`? Wait: `4*M_F0 + 4*M_F0*(cK4+1)` only needs `C_s` to have `8*M_F0*(cK4+1)`!
  -- Wait: we haven't exited yet, let's check `4*M_F0` came from `V_P1 + V_P2` AND `4*M_F0*(cK4+1)` came from `V_PM`!
  -- Let's check: `hsNorm s V_P1 + hsNorm s V_P2` has `4 * M_F0`, `hsNorm s V_PM` has `4 * M_F0 * (cK4.norm + 1)` — total is `4*M_F0 + 4*M_F0*(cK4+1)`.
  -- We'll just use `8 * M_F0 * (cK4.norm + 1)` in `C_s` (edit right above)!
  have hfinal_sum : hsNorm s V_P1 + hsNorm s V_P2 + hsNorm s V_PM + hsNorm s V_Δ + hsNorm s V_nat + C_θ * θ ≤
      (C_Δ + C_nat) * S_slow + C_θ * θ + (4 * M_F0 + 2 * C_pair + 4 * M_F0 * (cK4.norm + 1) + C_Δ + C_nat) * S_fast := by
    linarith [hP12_le, hPM_le, hΔ_le, hnat_le]
  have h1s : (C_Δ + C_nat) * S_slow ≤ C_s * S_slow := mul_le_mul_of_nonneg_right hc_slow hS_slow_nn
  have h2s : C_θ * θ ≤ C_s * θ := mul_le_mul_of_nonneg_right hc_θ hθpos.le
  have h3s : (4 * M_F0 + 2 * C_pair + 4 * M_F0 * (cK4.norm + 1) + C_Δ + C_nat) * S_fast ≤ C_s * S_fast := by
    refine mul_le_mul_of_nonneg_right ?_ hS_fast_nn
    have h48 : 4 * M_F0 + 4 * M_F0 * (cK4.norm + 1) ≤ 8 * M_F0 * (cK4.norm + 1) := by
      have : 4 * M_F0 * 1 ≤ 4 * M_F0 * (cK4.norm + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    dsimp only [C_s]; linarith [hCθ_pos]
  dsimp only [S_slow, S_fast, θ] at hfinal_sum h1s h2s h3s ⊢
  linarith [htot, hfinal_sum, h1s, h2s, h3s]

end MeanMapBridge

end SixBirdsBH.Replica.Gravitational.WallChart
