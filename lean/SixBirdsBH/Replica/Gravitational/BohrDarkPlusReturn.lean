import SixBirdsBH.Replica.Gravitational.BohrDarkPlusPreservation
import SixBirdsBH.Replica.Gravitational.BohrMarkedHistory

/-! End-to-end return theorems for DARK and PLUS preservation (`prop:cooling` (vi),
`app_o.tex:1382-1388`, `app_g.tex:362-378`), closing the three bridges on top of
`BohrDarkPlusPreservation.lean`:

1. **PLUS-vs-ORIGINAL kinetic bridges on both carriers:**
   - Discrete-tick `L¹` population agreement (`plus_orig_tick_population_l1_bound`,
     `plus_orig_tick_population_tendsto_zero`) and exact quantum-density marginal
     identity (`bohrTickDensity_diag_eq_tickLaw`).
   - Continuous-time Markov semigroup `exp (t • L)` agreement against ORIGINAL for
     both DARK and PLUS (`dark_orig_semigroup_bound`, `plus_orig_semigroup_bound`,
     `plus_orig_semigroup_tendsto_zero`) via killed-generator Duhamel positivity
     and the column-sum `e^{t C}` estimate.
2. **Fixed-horizon quantum Born emission-record preservation (`retainedEmissionSequence`):**
   - Exact quantum-to-classical Born record identity on simple spectra (ORIGINAL &
     almost-sure PLUS, `bohrQuantumRecordExpectation_eq_path`) and on literal DARK
     (`bohrQuantumRecordExpectation_dark_eq_path`), using `retained_bohr_record_prefix`,
     `finite_bohr_labelled_born_probability`, and `retained_emission_sequence_vacuum_column`.
   - Fixed-horizon `L¹` path-law and bounded / Lipschitz quantum Born emission-record
     agreement for DARK vs ORIGINAL and PLUS vs ORIGINAL
     (`dark_orig_quantum_record_bound`, `dark_orig_quantum_record_tendsto_zero`,
     `plus_orig_quantum_record_bound`, `plus_orig_quantum_record_tendsto_zero`).
3. **Direct exact-mean centered covariance preservation on literal DARK & PLUS trace words:**
   - `dark_trace_word_centered_cov_tendsto_zero` and
     `plus_trace_word_centered_cov_tendsto_zero` directly on
     `Tr(bohrEvalWord (diagonal (darkBohrEnergy / plusBohrEnergy ...)) (selectedBohrCoupling ...))`. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open Matrix Finset MeasureTheory ProbabilityTheory Set NormedSpace Filter Topology
open SixBirdsQGGR
open scoped Matrix BigOperators Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

section PlusOrigKineticBridges

/-- `selectedBohrCoupling` commutes with `darkBohrCoupling`. -/
theorem selectedBohrCoupling_dark {D : ℕ} (q : ℝ) (B : Matrix (Fin D) (Fin D) ℂ) :
    selectedBohrCoupling q (darkBohrCoupling B) = darkBohrCoupling (selectedBohrCoupling q B) := by
  ext j i
  simp only [selectedBohrCoupling, darkBohrCoupling, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- For any injective spectrum `E` and arbitrary (possibly coherent) density `ρ`, the
diagonal populations of the `N`-tick quantum channel `bohrTickDensity` equal the
classical `bohrTickLaw` identically. -/
theorem bohrTickDensity_diag_eq_tickLaw {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) {g Ω δ : ℝ} (hΩ : 0 < Ω) (hδ : 0 ≤ δ)
    (hs : Function.Injective E) (ρ : Density I) (N : ℕ) (j : I) :
    ((bohrTickDensity E O g Ω hδ ρ N).matrix j j).re =
      bohrTickLaw E O g Ω δ (fun i => (ρ.matrix i i).re) N j := by
  induction N generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [bohrTickDensity, bohr_coherent_population_update E O hΩ hδ hs, bohrTickLaw]
    exact Finset.sum_congr rfl fun i _ => by rw [ih i]

/-- Exact finite-`D` discrete-tick `L¹` population agreement between PLUS and ORIGINAL
(`app_o.tex:1382-1383`, `app_g.tex:372-377`), combining PLUS-vs-DARK and DARK-vs-ORIGINAL. -/
theorem plus_orig_tick_population_l1_bound {D : ℕ} (hD : 2 ≤ D)
    (E : Fin D → ℝ) (B : Matrix (Fin D) (Fin D) ℂ)
    {q Φ g Ω ξ δ P T : ℝ} (hΦ : 0 < Φ) (hΩ : 0 < Ω) (hξ : ξ ∈ Set.Icc 1 2)
    (hδ : 0 ≤ δ) (hP : 0 ≤ P)
    (prior : Fin D → ℝ) (hprior : ∀ i, 0 ≤ prior i ∧ prior i ≤ P)
    (hprior_sum : ∑ i, prior i = 1)
    (N : ℕ) (hT : (N : ℝ) * δ ≤ T) :
    let Oorig := selectedBohrCoupling q B
    let Od := selectedBohrCoupling q (darkBohrCoupling B)
    let Op := selectedBohrCoupling q (plusBohrCoupling B)
    let Corig := g ^ 2 * ‖Oorig‖ ^ 2
    let Cplus := g ^ 2 * ‖Op‖ ^ 2
    let err := g ^ 2 * ‖Od‖ ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D +
        g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2
    ∑ j : Fin D, |bohrTickLaw (plusBohrEnergy E Φ ξ) Op g Ω δ prior N j -
        bohrTickLaw E Oorig g Ω δ prior N j| ≤
      (N : ℝ) * (2 * δ + δ ^ 2 * Cplus / 2) * err +
        4 * P * (1 + Corig * T * Real.exp (T * Corig)) := by
  dsimp only
  let Oorig := selectedBohrCoupling q B
  let Od := selectedBohrCoupling q (darkBohrCoupling B)
  let Op := selectedBohrCoupling q (plusBohrCoupling B)
  have h1 := plus_dark_tick_population_l1_bound hD E B (q := q) (g := g) hΦ hΩ hξ hδ
    prior (fun i => (hprior i).1) hprior_sum N
  have h2 := dark_tick_population_l1_bound hD E Oorig g hΩ hδ hP prior hprior N hT
  rw [← selectedBohrCoupling_dark q B] at h2
  calc ∑ j : Fin D, |bohrTickLaw (plusBohrEnergy E Φ ξ) Op g Ω δ prior N j -
          bohrTickLaw E Oorig g Ω δ prior N j|
      ≤ ∑ j : Fin D, (|bohrTickLaw (plusBohrEnergy E Φ ξ) Op g Ω δ prior N j -
            bohrTickLaw (darkBohrEnergy E) Od g Ω δ prior N j| +
          |bohrTickLaw (darkBohrEnergy E) Od g Ω δ prior N j -
            bohrTickLaw E Oorig g Ω δ prior N j|) :=
        Finset.sum_le_sum fun j _ => abs_sub_le _ _ _
    _ = (∑ j, |bohrTickLaw (plusBohrEnergy E Φ ξ) Op g Ω δ prior N j -
            bohrTickLaw (darkBohrEnergy E) Od g Ω δ prior N j|) +
        (∑ j, |bohrTickLaw (darkBohrEnergy E) Od g Ω δ prior N j -
            bohrTickLaw E Oorig g Ω δ prior N j|) :=
        Finset.sum_add_distrib
    _ ≤ _ := add_le_add h1 h2

/-- Asymptotic fixed-horizon discrete-tick population agreement between PLUS and ORIGINAL:
for any uniformly norm-bounded coupling sequence and vanishing maximum per-level prior `P_D → 0`,
the `L¹` distance between the PLUS and ORIGINAL `N`-tick populations vanishes as `D → ∞`. -/
theorem plus_orig_tick_population_tendsto_zero
    (E : ∀ D, Fin D → ℝ) (B : ∀ D, Matrix (Fin D) (Fin D) ℂ)
    {q Φ g Ω δ T M : ℝ} (hΦ : 0 < Φ) (hΩ : 0 < Ω) (hδ : 0 < δ) (_hM : 0 ≤ M)
    (ξ : ℕ → ℝ) (hξ : ∀ D, ξ D ∈ Set.Icc 1 2)
    (P : ℕ → ℝ) (hP_nn : ∀ D, 0 ≤ P D) (hP_lim : Tendsto P atTop (𝓝 0))
    (prior : ∀ D, Fin D → ℝ) (hprior : ∀ D i, 0 ≤ prior D i ∧ prior D i ≤ P D)
    (hprior_sum : ∀ D, 2 ≤ D → ∑ i, prior D i = 1)
    (hO : ∀ D, ‖selectedBohrCoupling q (B D)‖ ≤ M)
    (N : ℕ → ℕ) (hT : ∀ D, (N D : ℝ) * δ ≤ T) :
    Tendsto (fun D =>
      if 2 ≤ D then
        ∑ j : Fin D, |bohrTickLaw (plusBohrEnergy (E D) Φ (ξ D))
              (selectedBohrCoupling q (plusBohrCoupling (B D))) g Ω δ (prior D) (N D) j -
            bohrTickLaw (E D) (selectedBohrCoupling q (B D)) g Ω δ (prior D) (N D) j|
      else 0) atTop (𝓝 0) := by
  let Mplus := M + |selectedBohrCouplingScale q|
  let Corig := g ^ 2 * M ^ 2
  let Cplus := g ^ 2 * Mplus ^ 2
  have hT_nn : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg (N 0)) hδ.le).trans (hT 0)
  let ub (D : ℕ) : ℝ :=
    (T / δ) * (2 * δ + δ ^ 2 * Cplus / 2) *
      (g ^ 2 * M ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D +
        g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2) +
    4 * P D * (1 + Corig * T * Real.exp (T * Corig))
  have hub_lim : Tendsto ub atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := g ^ 2 * M ^ 2 * (1 / (2 * Φ * Ω)))).mul
      plusBohrEpsilon_tendsto_zero
    have h2 := (tendsto_const_nhds (x := g ^ 2 * selectedBohrCouplingScale q ^ 2)).mul
      (plusBohrEpsilon_tendsto_zero.pow 2)
    have hA := (tendsto_const_nhds (x := (T / δ) * (2 * δ + δ ^ 2 * Cplus / 2))).mul (h1.add h2)
    have hB := ((tendsto_const_nhds (x := (4 : ℝ))).mul hP_lim).mul
      (tendsto_const_nhds (x := 1 + Corig * T * Real.exp (T * Corig)))
    simpa [ub] using hA.add hB
  refine squeeze_zero
    (fun D => by split_ifs; exact Finset.sum_nonneg fun _ _ => abs_nonneg _; exact le_rfl)
    (fun D => ?_) hub_lim
  split_ifs with hD
  · have hb := plus_orig_tick_population_l1_bound hD (E D) (B D) (q := q) (g := g)
      hΦ hΩ (hξ D) hδ.le (hP_nn D) (prior D) (hprior D) (hprior_sum D hD) (N D) (hT D)
    have hOd_le : ‖selectedBohrCoupling q (darkBohrCoupling (B D))‖ ≤ M := by
      rw [selectedBohrCoupling_dark]
      exact (darkBohrCoupling_norm_le _).trans (hO D)
    have hOp_le : ‖selectedBohrCoupling q (plusBohrCoupling (B D))‖ ≤ Mplus := by
      have hdiff : ‖selectedBohrCoupling q (plusBohrCoupling (B D)) -
          selectedBohrCoupling q (darkBohrCoupling (B D))‖ ≤
          |selectedBohrCouplingScale q| * plusBohrEpsilon D := by
        have hsub : selectedBohrCoupling q (plusBohrCoupling (B D)) -
            selectedBohrCoupling q (darkBohrCoupling (B D)) =
            (selectedBohrCouplingScale q : ℂ) • (plusBohrCoupling (B D) - darkBohrCoupling (B D)) := by
          simp [selectedBohrCoupling, smul_sub]
        rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (plusBohrCoupling_diff_norm_le hD (B D)) (abs_nonneg _)
      have heps1 : plusBohrEpsilon D ≤ 1 := by
        unfold plusBohrEpsilon
        have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hD1)
      calc ‖selectedBohrCoupling q (plusBohrCoupling (B D))‖
          = ‖(selectedBohrCoupling q (plusBohrCoupling (B D)) -
                selectedBohrCoupling q (darkBohrCoupling (B D))) +
              selectedBohrCoupling q (darkBohrCoupling (B D))‖ := by abel_nf
        _ ≤ ‖selectedBohrCoupling q (plusBohrCoupling (B D)) -
                selectedBohrCoupling q (darkBohrCoupling (B D))‖ +
              ‖selectedBohrCoupling q (darkBohrCoupling (B D))‖ := norm_add_le _ _
        _ ≤ |selectedBohrCouplingScale q| * 1 + M :=
            add_le_add (hdiff.trans (mul_le_mul_of_nonneg_left heps1 (abs_nonneg _))) hOd_le
        _ = Mplus := by dsimp [Mplus]; ring
    have hN_le : (N D : ℝ) ≤ T / δ := (le_div_iff₀ hδ).mpr (hT D)
    have hCorig_le : g ^ 2 * ‖selectedBohrCoupling q (B D)‖ ^ 2 ≤ Corig :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hO D) 2) (sq_nonneg g)
    have hCplus_le : g ^ 2 * ‖selectedBohrCoupling q (plusBohrCoupling (B D))‖ ^ 2 ≤ Cplus :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hOp_le 2) (sq_nonneg g)
    have herr_le : g ^ 2 * ‖selectedBohrCoupling q (darkBohrCoupling (B D))‖ ^ 2 *
          (1 / (2 * Φ * Ω)) * plusBohrEpsilon D +
        g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2 ≤
        g ^ 2 * M ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D +
        g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2 := by
      have hsq : ‖selectedBohrCoupling q (darkBohrCoupling (B D))‖ ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hOd_le 2
      have heps_nn : 0 ≤ plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
      have h1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg g)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / (2 * Φ * Ω))
      have h3 := mul_le_mul_of_nonneg_right h2 heps_nn
      linarith
    have hterm1 : (N D : ℝ) * (2 * δ + δ ^ 2 * (g ^ 2 * ‖selectedBohrCoupling q (plusBohrCoupling (B D))‖ ^ 2) / 2) *
        (g ^ 2 * ‖selectedBohrCoupling q (darkBohrCoupling (B D))‖ ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D +
          g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2) ≤
        (T / δ) * (2 * δ + δ ^ 2 * Cplus / 2) *
        (g ^ 2 * M ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D +
          g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2) := by
      have hmid : 2 * δ + δ ^ 2 * (g ^ 2 * ‖selectedBohrCoupling q (plusBohrCoupling (B D))‖ ^ 2) / 2 ≤
          2 * δ + δ ^ 2 * Cplus / 2 := by
        have : δ ^ 2 * (g ^ 2 * ‖selectedBohrCoupling q (plusBohrCoupling (B D))‖ ^ 2) ≤ δ ^ 2 * Cplus :=
          mul_le_mul_of_nonneg_left hCplus_le (sq_nonneg δ)
        linarith
      have heps_nn : 0 ≤ plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
      have h1 : (N D : ℝ) * (2 * δ + δ ^ 2 * (g ^ 2 * ‖selectedBohrCoupling q (plusBohrCoupling (B D))‖ ^ 2) / 2) ≤
          (T / δ) * (2 * δ + δ ^ 2 * Cplus / 2) :=
        mul_le_mul hN_le hmid (by positivity) (div_nonneg hT_nn hδ.le)
      exact mul_le_mul h1 herr_le (by positivity) (mul_nonneg (div_nonneg hT_nn hδ.le) (by dsimp [Cplus]; positivity))
    have hterm2 : 4 * P D * (1 + g ^ 2 * ‖selectedBohrCoupling q (B D)‖ ^ 2 * T *
          Real.exp (T * (g ^ 2 * ‖selectedBohrCoupling q (B D)‖ ^ 2))) ≤
        4 * P D * (1 + Corig * T * Real.exp (T * Corig)) := by
      have h1 := mul_le_mul_of_nonneg_right hCorig_le hT_nn
      have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hCorig_le hT_nn)
      have h3 := mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg (by dsimp [Corig]; positivity) hT_nn)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [hP_nn D])
    exact hb.trans (add_le_add hterm1 hterm2)
  · have hP0 := hP_nn D
    have hC0 : 0 ≤ Corig := by dsimp [Corig]; positivity
    have hCp0 : 0 ≤ Cplus := by dsimp [Cplus]; positivity
    dsimp [ub, plusBohrEpsilon]
    positivity

/-! ### Continuous-time Markov semigroup `exp (t • L)` bridges against ORIGINAL -/

private theorem exp_entrywise_nonneg_of_offdiag {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℝ) (hoff : ∀ i j, i ≠ j → 0 ≤ L i j) {t : ℝ} (ht : 0 ≤ t) (i j : I) :
    0 ≤ exp (t • L) i j := by
  letI : NormedAlgebra ℚ (Matrix I I ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let c : ℝ := ∑ a, ∑ b, |L a b|
  let M : Matrix I I ℝ := L + c • 1
  have hM_nn (a b : I) : 0 ≤ M a b := by
    by_cases hab : a = b
    · subst hab
      simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have hle : |L a a| ≤ c :=
        (Finset.single_le_sum (fun b _ => abs_nonneg (L a b)) (Finset.mem_univ a)).trans
          (Finset.single_le_sum (f := fun k => ∑ b, |L k b|)
            (fun k _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a))
      linarith [neg_abs_le (L a a)]
    · simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hab, smul_zero, add_zero]
      exact hoff a b hab
  have hpow_nn (k : ℕ) (a b : I) : 0 ≤ ((t • M) ^ k) a b := by
    induction k generalizing a b with
    | zero => by_cases h : a = b <;> simp [h]
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih a l) (mul_nonneg ht (hM_nn l b))
  have hexpM_nn : 0 ≤ exp (t • M) i j := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    dsimp only
    have hsum : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (t • M) ^ k) := by
      simpa only [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_summable (𝕂 := ℝ) (t • M)
    let evLin : Matrix I I ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let ev : Matrix I I ℝ →L[ℝ] ℝ :=
      { toLinearMap := evLin, cont := LinearMap.continuous_of_finiteDimensional evLin }
    change 0 ≤ ev (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • (t • M) ^ k)
    rw [ev.map_tsum hsum]
    apply tsum_nonneg
    intro k
    change 0 ≤ ((k.factorial : ℝ)⁻¹ • (t • M) ^ k) i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (hpow_nn k i j)
  have hL_eq : t • L = t • M + (-(t * c)) • (1 : Matrix I I ℝ) := by
    ext a b; simp [M, smul_add]; ring
  have hcomm : Commute (t • M) ((-(t * c)) • (1 : Matrix I I ℝ)) :=
    Commute.smul_right (Commute.one_right _) _
  have h1 : exp ((-(t * c)) • (1 : Matrix I I ℝ)) = Real.exp (-(t * c)) • (1 : Matrix I I ℝ) := by
    let f : ℝ →ₐ[ℝ] Matrix I I ℝ := Algebra.ofId ℝ (Matrix I I ℝ)
    have hf_cont : Continuous f := LinearMap.continuous_of_finiteDimensional f.toLinearMap
    have hm := NormedSpace.map_exp f hf_cont (-(t * c))
    rw [← Real.exp_eq_exp_ℝ] at hm
    simpa [f, Algebra.algebraMap_eq_smul_one] using hm.symm
  have hsplit : exp (t • L) = Real.exp (-(t * c)) • exp (t • M) := by
    rw [hL_eq, NormedSpace.exp_add_of_commute hcomm, h1, Matrix.mul_smul, Matrix.mul_one]
  rw [hsplit, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le hexpM_nn

private theorem exp_entrywise_mono {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℝ)
    (hoffA : ∀ i j, i ≠ j → 0 ≤ A i j) (hoffB : ∀ i j, i ≠ j → 0 ≤ B i j)
    (hle : ∀ i j, A i j ≤ B i j) {t : ℝ} (ht : 0 ≤ t) (i j : I) :
    exp (t • A) i j ≤ exp (t • B) i j := by
  letI : NormedAlgebra ℚ (Matrix I I ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let φ : ℝ → Matrix I I ℝ := fun s => exp ((t - s) • B) * exp (s • A)
  have hφ_deriv (s : ℝ) :
      HasDerivAt φ (-(exp ((t - s) • B) * (B - A) * exp (s • A))) s := by
    have h1 : HasDerivAt (fun x : ℝ => exp (x • A)) (A * exp (s • A)) s := by
      have hcomm : exp (s • A) * A = A * exp (s • A) :=
        (Commute.exp_right (Commute.smul_right (Commute.refl A) s)).symm
      convert hasDerivAt_exp_smul_const A s using 1
      exact hcomm.symm
    have h2 : HasDerivAt (fun x : ℝ => exp ((t - x) • B)) (-(exp ((t - s) • B) * B)) s := by
      have hlin : HasDerivAt (fun x : ℝ => t - x) (-1) s := by
        simpa using (hasDerivAt_const s t).sub (hasDerivAt_id s)
      have hexp := HasDerivAt.scomp s (hasDerivAt_exp_smul_const B (t - s)) hlin
      convert hexp using 1
      simp [neg_smul]
    convert h2.mul h1 using 1
    simp [mul_sub, sub_mul, Matrix.mul_assoc]
    abel
  have hcont : Continuous (fun s : ℝ => exp ((t - s) • B) * (B - A) * exp (s • A)) :=
    ((NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)).mul
      continuous_const).mul
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
  have hftc : ∫ s in (0 : ℝ)..t, exp ((t - s) • B) * (B - A) * exp (s • A) =
      exp (t • B) - exp (t • A) := by
    have hneg := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hφ_deriv s)
      (hcont.neg.intervalIntegrable 0 t)
    rw [intervalIntegral.integral_neg] at hneg
    simp only [φ, sub_self, zero_smul, NormedSpace.exp_zero, one_mul, sub_zero, mul_one] at hneg
    have := congrArg Neg.neg hneg
    simpa [neg_sub] using this
  let evLin : Matrix I I ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let ev : Matrix I I ℝ →L[ℝ] ℝ :=
    { toLinearMap := evLin, cont := LinearMap.continuous_of_finiteDimensional evLin }
  have hentry : exp (t • B) i j - exp (t • A) i j =
      ∫ s in (0 : ℝ)..t, (exp ((t - s) • B) * (B - A) * exp (s • A)) i j := by
    have h1 := ContinuousLinearMap.intervalIntegral_comp_comm ev
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
    change ev (exp (t • B) - exp (t • A)) = _
    rw [← hftc, ← h1]
    rfl
  have hnonneg : 0 ≤ exp (t • B) i j - exp (t • A) i j := by
    rw [hentry]
    apply intervalIntegral.integral_nonneg ht
    intro s hs
    simp only [Matrix.mul_apply, Matrix.sub_apply]
    refine Finset.sum_nonneg fun l _ => mul_nonneg ?_
      (exp_entrywise_nonneg_of_offdiag A hoffA hs.1 l j)
    exact Finset.sum_nonneg fun k _ => mul_nonneg
      (exp_entrywise_nonneg_of_offdiag B hoffB (by linarith [hs.2]) i k)
      (sub_nonneg.mpr (hle k l))
  linarith

private theorem exp_col_sum_le_exp_bound {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℝ) (hoff : ∀ i j, i ≠ j → 0 ≤ L i j)
    (hdiag : ∀ i, L i i ≤ 0) {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hcol : ∀ j, ∑ i, (if i = j then 0 else L i j) ≤ C) (j : I) :
    ∑ i, exp (t • L) i j ≤ Real.exp (t * C) := by
  letI : NormedAlgebra ℚ (Matrix I I ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let R : Matrix I I ℝ := fun i k => if i = k then 0 else L i k
  have hR_nn (i k : I) : 0 ≤ R i k := by
    dsimp [R]; split_ifs with h
    · exact le_rfl
    · exact hoff i k h
  have hLR (i k : I) : L i k ≤ R i k := by
    dsimp [R]; split_ifs with h
    · subst h; exact hdiag i
    · exact le_rfl
  have hpow_col (n : ℕ) (k : I) : ∑ i, (R ^ n) i k ≤ C ^ n := by
    induction n generalizing k with
    | zero => simp [Matrix.one_apply]
    | succ n ih =>
      simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      calc ∑ l, (∑ i, (R ^ n) i l) * R l k
          ≤ ∑ l, C ^ n * R l k :=
            Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (ih l) (hR_nn l k)
        _ = C ^ n * ∑ l, R l k := (Finset.mul_sum _ _ _).symm
        _ ≤ C ^ n * C := mul_le_mul_of_nonneg_left (hcol k) (pow_nonneg hC n)
        _ = C ^ (n + 1) := by rw [pow_succ]
  have hsum : Summable (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (t • R) ^ n) := by
    simpa only [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) (t • R)
  let colSumLin : Matrix I I ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A => ∑ i, A i j
      map_add' := fun _ _ => Finset.sum_add_distrib
      map_smul' := fun r A => by simp [Finset.mul_sum] }
  let colSumCLM : Matrix I I ℝ →L[ℝ] ℝ :=
    { toLinearMap := colSumLin, cont := LinearMap.continuous_of_finiteDimensional colSumLin }
  have hexpR_col : ∑ i, exp (t • R) i j ≤ Real.exp (t * C) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    change colSumCLM (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (t • R) ^ n) ≤ _
    rw [colSumCLM.map_tsum hsum, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    have hsumR : Summable (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (t * C) ^ n) := by
      simpa only [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_summable (𝕂 := ℝ) (t * C)
    apply Summable.tsum_le_tsum _ (hsum.map colSumCLM.toAddMonoidHom colSumCLM.continuous) hsumR
    intro n
    change ∑ i, ((n.factorial : ℝ)⁻¹ • (t • R) ^ n) i j ≤ (n.factorial : ℝ)⁻¹ * (t * C) ^ n
    rw [smul_pow]
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hpow_le : (n.factorial : ℝ)⁻¹ * (t ^ n * ∑ i, (R ^ n) i j) ≤
        (n.factorial : ℝ)⁻¹ * (t ^ n * C ^ n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow_col n j) (pow_nonneg ht n))
        (by positivity)
    simpa [mul_pow, mul_assoc] using hpow_le
  exact (Finset.sum_le_sum fun i _ =>
    exp_entrywise_mono L R hoff (fun a b _ => hR_nn a b) hLR ht i j).trans hexpR_col

/-- Exact finite-`D` continuous-time Markov semigroup `L¹` agreement between DARK and
ORIGINAL (`app_g.tex:372-374`) averaged over any initial law `prior` with `prior i ≤ P`:
bounded by `4 P (1 + C t e^{t C})`. -/
theorem dark_orig_semigroup_bound {D : ℕ} (hD : 2 ≤ D)
    (E : Fin D → ℝ) (O : Matrix (Fin D) (Fin D) ℂ) (g : ℝ)
    {Ω P t : ℝ} (hΩ : 0 < Ω) (hP : 0 ≤ P) (ht : 0 ≤ t)
    (prior : Fin D → ℝ) (hprior : ∀ i, 0 ≤ prior i ∧ prior i ≤ P)
    (hprior_sum : ∑ i, prior i = 1) :
    let Lorig := bohrGeneratorMatrix E O g Ω
    let Ldark := bohrGeneratorMatrix (darkBohrEnergy E) (darkBohrCoupling O) g Ω
    let C := g ^ 2 * ‖O‖ ^ 2
    ∑ j : Fin D, |(∑ i, prior i * exp (t • Ldark) i j) - (∑ i, prior i * exp (t • Lorig) i j)| ≤
      4 * P * (1 + C * t * Real.exp (t * C)) := by
  dsimp only
  letI : NormedAlgebra ℚ (Matrix (Fin D) (Fin D) ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let Lorig := bohrGeneratorMatrix E O g Ω
  let Ldark := bohrGeneratorMatrix (darkBohrEnergy E) (darkBohrCoupling O) g Ω
  let Lkill : Matrix (Fin D) (Fin D) ℝ :=
    fun i j => if i = j then Lorig i i else if i.val < 2 ∨ j.val < 2 then 0 else Lorig i j
  let C := g ^ 2 * ‖O‖ ^ 2
  have htr_nn (E' : Fin D → ℝ) (O' : Matrix (Fin D) (Fin D) ℂ) (i j : Fin D) :
      0 ≤ bohrSimpleTransitionRate E' O' g Ω i j := by
    unfold bohrSimpleTransitionRate emissionBath
    have hm : 0 ≤ max (E' i - E' j) 0 := le_max_right _ _
    exact mul_nonneg (mul_nonneg (sq_nonneg g) (div_nonneg hm (add_nonneg hΩ.le hm)))
      (Complex.normSq_nonneg _)
  have hgen_off (E' : Fin D → ℝ) (O' : Matrix (Fin D) (Fin D) ℂ) (i j : Fin D) (hij : i ≠ j) :
      0 ≤ bohrGeneratorMatrix E' O' g Ω i j := by
    simp only [bohrGeneratorMatrix, if_neg hij]; exact htr_nn E' O' i j
  have hgen_row (E' : Fin D → ℝ) (O' : Matrix (Fin D) (Fin D) ℂ) (i : Fin D) :
      ∑ j, bohrGeneratorMatrix E' O' g Ω i j = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hoff : ∑ j ∈ univ.erase i, bohrGeneratorMatrix E' O' g Ω i j =
        ∑ k : Fin D, if k = i then 0 else bohrSimpleTransitionRate E' O' g Ω i k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [if_true, zero_add]
      exact Finset.sum_congr rfl fun j hj => by
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [bohrGeneratorMatrix, hne, Ne.symm hne]
    rw [hoff]; simp [bohrGeneratorMatrix]
  have hkill_off (i j : Fin D) (hij : i ≠ j) : 0 ≤ Lkill i j := by
    dsimp [Lkill]; rw [if_neg hij]; split_ifs
    · exact le_rfl
    · exact hgen_off E O i j hij
  have hkill_le_orig (i j : Fin D) : Lkill i j ≤ Lorig i j := by
    dsimp [Lkill]; split_ifs with hij hbad
    · subst hij; exact le_rfl
    · exact hgen_off E O i j hij
    · exact le_rfl
  have hrate_dark_le (i j : Fin D) :
      bohrSimpleTransitionRate (darkBohrEnergy E) (darkBohrCoupling O) g Ω i j ≤
        bohrSimpleTransitionRate E O g Ω i j := by
    by_cases hbad : i.val < 2 ∨ j.val < 2
    · have h0 : darkBohrCoupling O j i = 0 := by
        unfold darkBohrCoupling; simp [hbad.symm]
      simp only [bohrSimpleTransitionRate, h0, Complex.normSq_zero, mul_zero]
      exact htr_nn E O i j
    · push_neg at hbad
      have hEi : darkBohrEnergy E i = E i := by unfold darkBohrEnergy; simp [not_lt.mpr hbad.1]
      have hEj : darkBohrEnergy E j = E j := by unfold darkBohrEnergy; simp [not_lt.mpr hbad.2]
      have hOij : darkBohrCoupling O j i = O j i := by
        unfold darkBohrCoupling; simp [not_lt.mpr hbad.1, not_lt.mpr hbad.2]
      simp [bohrSimpleTransitionRate, hEi, hEj, hOij]
  have hkill_le_dark (i j : Fin D) : Lkill i j ≤ Ldark i j := by
    dsimp [Lkill]
    by_cases hij : i = j
    · subst hij
      simp only [if_true, Lorig, Ldark, bohrGeneratorMatrix]
      rw [neg_le_neg_iff]
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs
      · exact le_rfl
      · exact hrate_dark_le i k
    · rw [if_neg hij]
      by_cases hbad : i.val < 2 ∨ j.val < 2
      · rw [if_pos hbad]; exact hgen_off _ _ i j hij
      · rw [if_neg hbad]
        push_neg at hbad
        have hEi : darkBohrEnergy E i = E i := by unfold darkBohrEnergy; simp [not_lt.mpr hbad.1]
        have hEj : darkBohrEnergy E j = E j := by unfold darkBohrEnergy; simp [not_lt.mpr hbad.2]
        have hOij : darkBohrCoupling O j i = O j i := by
          unfold darkBohrCoupling; simp [not_lt.mpr hbad.1, not_lt.mpr hbad.2]
        simp [Lorig, Ldark, bohrGeneratorMatrix, hij, bohrSimpleTransitionRate, hEi, hEj, hOij]
  -- Initial vector zeroed on {0, 1}
  let q0 : Fin D → ℝ := fun i => if i.val < 2 then 0 else prior i
  have hq0_nn (i : Fin D) : 0 ≤ q0 i := by dsimp [q0]; split_ifs; exact le_rfl; exact (hprior i).1
  have hq0_le (i : Fin D) : q0 i ≤ prior i := by dsimp [q0]; split_ifs; exact (hprior i).1; exact le_rfl
  -- Killed vector stays 0 on {0, 1} for all s ≥ 0
  have hkill_pow_zero (n : ℕ) (i j : Fin D) (hi : ¬ i.val < 2) (hj : j.val < 2) :
      (Lkill ^ n) i j = 0 := by
    induction n generalizing i with
    | zero =>
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      simp [hne]
    | succ n ih =>
      rw [pow_succ', Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hl : l.val < 2
      · have hne : i ≠ l := fun h => hi (h ▸ hl)
        have h0 : Lkill i l = 0 := by dsimp [Lkill]; simp [hne, hl]
        rw [h0, zero_mul]
      · rw [ih l hl, mul_zero]
  have hkill_exp_zero (s : ℝ) (i j : Fin D) (hi : ¬ i.val < 2) (hj : j.val < 2) :
      exp (s • Lkill) i j = 0 := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    dsimp only
    have hsum : Summable (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (s • Lkill) ^ n) := by
      simpa only [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_summable (𝕂 := ℝ) (s • Lkill)
    let evLin : Matrix (Fin D) (Fin D) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let ev : Matrix (Fin D) (Fin D) ℝ →L[ℝ] ℝ :=
      { toLinearMap := evLin, cont := LinearMap.continuous_of_finiteDimensional evLin }
    change ev (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (s • Lkill) ^ n) = 0
    rw [ev.map_tsum hsum]
    have hzero (n : ℕ) : ev ((n.factorial : ℝ)⁻¹ • (s • Lkill) ^ n) = 0 := by
      change ((n.factorial : ℝ)⁻¹ • (s • Lkill) ^ n) i j = 0
      rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        hkill_pow_zero n i j hi hj, mul_zero, mul_zero]
    simp_rw [hzero, tsum_zero]
  -- Entrywise bounds: q0 · exp(t Lkill) ≤ prior · exp(t Lorig) and ≤ prior · exp(t Ldark)
  let vKill (s : ℝ) (j : Fin D) : ℝ := ∑ i, q0 i * exp (s • Lkill) i j
  let vOrig (s : ℝ) (j : Fin D) : ℝ := ∑ i, prior i * exp (s • Lorig) i j
  let vDark (s : ℝ) (j : Fin D) : ℝ := ∑ i, prior i * exp (s • Ldark) i j
  have hvKill_zero (s : ℝ) (j : Fin D) (hj : j.val < 2) : vKill s j = 0 := by
    apply Finset.sum_eq_zero; intro i _
    by_cases hi : i.val < 2
    · simp [q0, hi]
    · rw [hkill_exp_zero s i j hi hj, mul_zero]
  have hvKill_le_orig (s : ℝ) (hs : 0 ≤ s) (j : Fin D) : vKill s j ≤ vOrig s j :=
    Finset.sum_le_sum fun i _ => mul_le_mul (hq0_le i)
      (exp_entrywise_mono Lkill Lorig hkill_off (hgen_off E O) hkill_le_orig hs i j)
      (exp_entrywise_nonneg_of_offdiag Lkill hkill_off hs i j) (hprior i).1
  have hvKill_le_dark (s : ℝ) (hs : 0 ≤ s) (j : Fin D) : vKill s j ≤ vDark s j :=
    Finset.sum_le_sum fun i _ => mul_le_mul (hq0_le i)
      (exp_entrywise_mono Lkill Ldark hkill_off (hgen_off _ _) hkill_le_dark hs i j)
      (exp_entrywise_nonneg_of_offdiag Lkill hkill_off hs i j) (hprior i).1
  -- Stochasticity of Lorig and Ldark
  have hstOrig := markov_semigroup_stochastic Lorig (hgen_off E O) (hgen_row E O) ht
  have hstDark := markov_semigroup_stochastic Ldark (hgen_off _ _) (hgen_row _ _) ht
  have hvOrig_sum : ∑ j, vOrig t j = 1 := by
    dsimp [vOrig]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hstOrig.2, mul_one]; exact hprior_sum
  have hvDark_sum : ∑ j, vDark t j = 1 := by
    dsimp [vDark]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hstDark.2, mul_one]; exact hprior_sum
  -- Mass loss of vKill via FTC
  let Mlin : Matrix (Fin D) (Fin D) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A => ∑ i, ∑ j, q0 i * A i j
      map_add' := fun A B => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r A => by simp [Finset.mul_sum, mul_left_comm] }
  let MCLM : Matrix (Fin D) (Fin D) ℝ →L[ℝ] ℝ :=
    { toLinearMap := Mlin, cont := LinearMap.continuous_of_finiteDimensional Mlin }
  have hmass_deriv (s : ℝ) :
      HasDerivAt (fun x => ∑ j, vKill x j)
        (-(∑ k : Fin D, ∑ j ∈ univ.filter (fun l : Fin D => l.val < 2),
          vKill s k * Lorig k j)) s := by
    have hfun : (fun x => ∑ j, vKill x j) = fun x => MCLM (exp (x • Lkill)) := by
      funext x; dsimp [vKill, MCLM, Mlin]; exact Finset.sum_comm
    rw [hfun]
    have hd := MCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const Lkill s)
    convert hd using 1
    change -(∑ k : Fin D, ∑ j ∈ univ.filter (fun l : Fin D => l.val < 2), vKill s k * Lorig k j) =
      ∑ i, ∑ j, q0 i * (exp (s • Lkill) * Lkill) i j
    have hmul : ∑ i, ∑ j, q0 i * (exp (s • Lkill) * Lkill) i j =
        ∑ k, vKill s k * (∑ j, Lkill k j) := by
      simp_rw [Matrix.mul_apply, Finset.mul_sum]
      calc ∑ i, ∑ j, ∑ k, q0 i * (exp (s • Lkill) i k * Lkill k j)
          = ∑ k, ∑ j, ∑ i, q0 i * exp (s • Lkill) i k * Lkill k j := by
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ k, ∑ j, vKill s k * Lkill k j := by
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
              simp [vKill, Finset.sum_mul]
    rw [hmul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro k _
    by_cases hk : k.val < 2
    · rw [hvKill_zero s k hk, zero_mul]
      simp
    · rw [← Finset.mul_sum, ← mul_neg]
      congr 1
      have hrow0 := hgen_row E O k
      have hsplit : (∑ j, Lkill k j) + (∑ j ∈ univ.filter (fun l : Fin D => l.val < 2), Lorig k j) =
          ∑ j, Lorig k j := by
        rw [← Finset.sum_filter_add_sum_filter_not univ (fun l : Fin D => l.val < 2) (fun j => Lorig k j)]
        rw [add_comm]
        congr 1
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro j _
        by_cases hj : j.val < 2
        · have hne : k ≠ j := fun h => hk (h ▸ hj)
          simp [Lkill, hne, hj]
        · by_cases hkj : k = j
          · simp [Lkill, hkj, hj]
          · simp [Lkill, hkj, hk, hj]
      linarith
  have hloss_cont : Continuous (fun s : ℝ =>
      ∑ k : Fin D, ∑ j ∈ univ.filter (fun l : Fin D => l.val < 2), vKill s k * Lorig k j) := by
    refine continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun j _ => ?_
    refine Continuous.mul ?_ continuous_const
    refine continuous_finset_sum _ fun i _ => Continuous.mul continuous_const ?_
    let evLin : Matrix (Fin D) (Fin D) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun A => A i k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact (LinearMap.continuous_of_finiteDimensional evLin).comp
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
  have hftc : (∑ j, vKill t j) - (∑ j, vKill 0 j) =
      -(∫ s in (0 : ℝ)..t, ∑ k : Fin D, ∑ j ∈ univ.filter (fun l : Fin D => l.val < 2),
        vKill s k * Lorig k j) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hmass_deriv s)
      (hloss_cont.neg.intervalIntegrable 0 t)
    rw [intervalIntegral.integral_neg] at h
    exact h.symm
  -- Bound initial mass loss and integrand loss
  have hvKill0 : 1 - ∑ j, vKill 0 j ≤ 2 * P := by
    have h0 : ∑ j, vKill 0 j = ∑ i, q0 i := by
      dsimp [vKill]
      rw [Finset.sum_comm]
      simp [zero_smul, NormedSpace.exp_zero, Matrix.one_apply]
    rw [h0, ← hprior_sum, ← Finset.sum_sub_distrib]
    have hcard : (univ.filter (fun i : Fin D => i.val < 2)).card ≤ 2 := by
      let S : Finset (Fin D) := {⟨0, by omega⟩, ⟨1, by omega⟩}
      have hsub : univ.filter (fun i : Fin D => i.val < 2) ⊆ S := by
        intro i hi
        have hlt : i.val < 2 := (Finset.mem_filter.mp hi).2
        have : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0' | h1'
          · left; exact Fin.ext (Nat.lt_one_iff.mp h0')
          · right; exact Fin.ext h1'
        simpa [S] using this
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    calc ∑ i : Fin D, (prior i - q0 i)
        = ∑ i ∈ univ.filter (fun i : Fin D => i.val < 2), prior i := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro i _
          by_cases hi : i.val < 2 <;> simp [q0, hi]
      _ ≤ ∑ _i ∈ univ.filter (fun i : Fin D => i.val < 2), P :=
          Finset.sum_le_sum fun i _ => (hprior i).2
      _ = (univ.filter (fun i : Fin D => i.val < 2)).card * P := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * P := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hP
  have hcol_orig (j : Fin D) : ∑ k, (if k = j then 0 else Lorig k j) ≤ C := by
    calc ∑ k, (if k = j then 0 else Lorig k j)
        ≤ ∑ k, bohrSimpleTransitionRate E O g Ω k j := by
          apply Finset.sum_le_sum; intro k _
          split_ifs with h
          · exact htr_nn E O k j
          · simp [Lorig, bohrGeneratorMatrix, h]
      _ ≤ C := bohr_rate_column_operator_bound E O g hΩ j
  have hdiag_orig (i : Fin D) : Lorig i i ≤ 0 := by
    simp only [Lorig, bohrGeneratorMatrix, if_true, Left.neg_nonpos_iff]
    exact Finset.sum_nonneg fun k _ => by split_ifs; exact le_rfl; exact htr_nn E O i k
  have hint_bound (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) t) :
      ∑ k : Fin D, ∑ j ∈ univ.filter (fun l : Fin D => l.val < 2), vKill s k * Lorig k j ≤
        2 * P * C * Real.exp (t * C) := by
    have hvOrig_le (k : Fin D) : vOrig s k ≤ P * Real.exp (t * C) := by
      calc vOrig s k
          = ∑ i, prior i * exp (s • Lorig) i k := rfl
        _ ≤ ∑ i, P * exp (s • Lorig) i k :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (hprior i).2
                (exp_entrywise_nonneg_of_offdiag Lorig (hgen_off E O) hs.1 i k)
        _ = P * ∑ i, exp (s • Lorig) i k := (Finset.mul_sum _ _ _).symm
        _ ≤ P * Real.exp (s * C) :=
            mul_le_mul_of_nonneg_left
              (exp_col_sum_le_exp_bound Lorig (hgen_off E O) hdiag_orig (by dsimp [C]; positivity) hs.1 hcol_orig k) hP
        _ ≤ P * Real.exp (t * C) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_right hs.2 (by dsimp [C]; positivity))) hP
    have hcard : (univ.filter (fun l : Fin D => l.val < 2)).card ≤ 2 := by
      let S : Finset (Fin D) := {⟨0, by omega⟩, ⟨1, by omega⟩}
      have hsub : univ.filter (fun l : Fin D => l.val < 2) ⊆ S := by
        intro i hi
        have hlt : i.val < 2 := (Finset.mem_filter.mp hi).2
        have : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0' | h1'
          · left; exact Fin.ext (Nat.lt_one_iff.mp h0')
          · right; exact Fin.ext h1'
        simpa [S] using this
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    rw [Finset.sum_comm]
    calc ∑ j ∈ univ.filter (fun l : Fin D => l.val < 2), ∑ k : Fin D, vKill s k * Lorig k j
        ≤ ∑ j ∈ univ.filter (fun l : Fin D => l.val < 2), ∑ k : Fin D,
            (P * Real.exp (t * C)) * (if k = j then 0 else Lorig k j) := by
          refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k _ => ?_
          have hj2 : j.val < 2 := (Finset.mem_filter.mp hj).2
          by_cases hkj : k = j
          · subst hkj; rw [hvKill_zero s k hj2, zero_mul, if_pos rfl, mul_zero]
          · rw [if_neg hkj]
            exact mul_le_mul_of_nonneg_right ((hvKill_le_orig s hs.1 k).trans (hvOrig_le k))
              (hgen_off E O k j hkj)
      _ ≤ ∑ _j ∈ univ.filter (fun l : Fin D => l.val < 2), (P * Real.exp (t * C)) * C := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hcol_orig j) (mul_nonneg hP (Real.exp_pos _).le)
      _ = (univ.filter (fun l : Fin D => l.val < 2)).card * ((P * Real.exp (t * C)) * C) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((P * Real.exp (t * C)) * C) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by dsimp [C]; positivity)
      _ = 2 * P * C * Real.exp (t * C) := by ring
  have hloss_le : 1 - ∑ j, vKill t j ≤ 2 * P * (1 + C * t * Real.exp (t * C)) := by
    have hint_le : ∫ s in (0 : ℝ)..t,
        (∑ k : Fin D, ∑ j ∈ univ.filter (fun l : Fin D => l.val < 2), vKill s k * Lorig k j) ≤
        ∫ _s in (0 : ℝ)..t, (2 * P * C * Real.exp (t * C)) :=
      intervalIntegral.integral_mono_on ht (hloss_cont.intervalIntegrable 0 t)
        intervalIntegrable_const hint_bound
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
    linarith
  calc ∑ j : Fin D, |vDark t j - vOrig t j|
      ≤ ∑ j : Fin D, ((vDark t j - vKill t j) + (vOrig t j - vKill t j)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := hvKill_le_dark t ht j
        have h2 := hvKill_le_orig t ht j
        rw [abs_le]
        constructor <;> linarith
    _ = (∑ j, vDark t j) + (∑ j, vOrig t j) - 2 * ∑ j, vKill t j := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    _ = 2 * (1 - ∑ j, vKill t j) := by rw [hvDark_sum, hvOrig_sum]; ring
    _ ≤ 2 * (2 * P * (1 + C * t * Real.exp (t * C))) := by linarith
    _ = 4 * P * (1 + C * t * Real.exp (t * C)) := by ring

/-- Exact finite-`D` continuous-time Markov semigroup `L¹` agreement between PLUS and
ORIGINAL (`app_o.tex:1382-1383`, `app_g.tex:372-377`). -/
theorem plus_orig_semigroup_bound {D : ℕ} (hD : 2 ≤ D)
    (E : Fin D → ℝ) (B : Matrix (Fin D) (Fin D) ℂ)
    {q Φ g Ω ξ P t : ℝ} (hΦ : 0 < Φ) (hΩ : 0 < Ω) (hξ : ξ ∈ Set.Icc 1 2)
    (hP : 0 ≤ P) (ht : 0 ≤ t)
    (prior : Fin D → ℝ) (hprior : ∀ i, 0 ≤ prior i ∧ prior i ≤ P)
    (hprior_sum : ∑ i, prior i = 1) :
    let Oorig := selectedBohrCoupling q B
    let Od := selectedBohrCoupling q (darkBohrCoupling B)
    let Op := selectedBohrCoupling q (plusBohrCoupling B)
    let Lorig := bohrGeneratorMatrix E Oorig g Ω
    let Lplus := bohrGeneratorMatrix (plusBohrEnergy E Φ ξ) Op g Ω
    let Corig := g ^ 2 * ‖Oorig‖ ^ 2
    let err := g ^ 2 * ‖Od‖ ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D +
        g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2
    ∑ j : Fin D, |(∑ i, prior i * exp (t • Lplus) i j) - (∑ i, prior i * exp (t • Lorig) i j)| ≤
      2 * t * err + 4 * P * (1 + Corig * t * Real.exp (t * Corig)) := by
  dsimp only
  let Oorig := selectedBohrCoupling q B
  let Od := selectedBohrCoupling q (darkBohrCoupling B)
  let Op := selectedBohrCoupling q (plusBohrCoupling B)
  let Lorig := bohrGeneratorMatrix E Oorig g Ω
  let Ldark := bohrGeneratorMatrix (darkBohrEnergy E) Od g Ω
  let Lplus := bohrGeneratorMatrix (plusBohrEnergy E Φ ξ) Op g Ω
  let err := g ^ 2 * ‖Od‖ ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D +
      g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2
  have h1 : ∑ j : Fin D, |(∑ i, prior i * exp (t • Lplus) i j) -
        (∑ i, prior i * exp (t • Ldark) i j)| ≤ 2 * t * err := by
    calc ∑ j : Fin D, |(∑ i, prior i * exp (t • Lplus) i j) -
            (∑ i, prior i * exp (t • Ldark) i j)|
        ≤ ∑ j : Fin D, ∑ i : Fin D, prior i * |exp (t • Lplus) i j - exp (t • Ldark) i j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (hprior i).1]
      _ = ∑ i : Fin D, prior i * ∑ j : Fin D, |exp (t • Lplus) i j - exp (t • Ldark) i j| := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i : Fin D, prior i * (2 * t * err) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left
              (plus_dark_semigroup_bound hD E B (q := q) (g := g) hΦ hΩ hξ ht i) (hprior i).1
      _ = 2 * t * err := by rw [← Finset.sum_mul, hprior_sum, one_mul]
  have h2 := dark_orig_semigroup_bound hD E Oorig g hΩ hP ht prior hprior hprior_sum
  rw [← selectedBohrCoupling_dark q B] at h2
  calc ∑ j : Fin D, |(∑ i, prior i * exp (t • Lplus) i j) - (∑ i, prior i * exp (t • Lorig) i j)|
      ≤ ∑ j : Fin D, (|(∑ i, prior i * exp (t • Lplus) i j) - (∑ i, prior i * exp (t • Ldark) i j)| +
          |(∑ i, prior i * exp (t • Ldark) i j) - (∑ i, prior i * exp (t • Lorig) i j)|) :=
        Finset.sum_le_sum fun j _ => abs_sub_le _ _ _
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add h1 h2

/-- Asymptotic fixed-horizon continuous-time semigroup agreement between PLUS and ORIGINAL. -/
theorem plus_orig_semigroup_tendsto_zero
    (E : ∀ D, Fin D → ℝ) (B : ∀ D, Matrix (Fin D) (Fin D) ℂ)
    {q Φ g Ω t M : ℝ} (hΦ : 0 < Φ) (hΩ : 0 < Ω) (ht : 0 ≤ t) (_hM : 0 ≤ M)
    (ξ : ℕ → ℝ) (hξ : ∀ D, ξ D ∈ Set.Icc 1 2)
    (P : ℕ → ℝ) (hP_nn : ∀ D, 0 ≤ P D) (hP_lim : Tendsto P atTop (𝓝 0))
    (prior : ∀ D, Fin D → ℝ) (hprior : ∀ D i, 0 ≤ prior D i ∧ prior D i ≤ P D)
    (hprior_sum : ∀ D, 2 ≤ D → ∑ i, prior D i = 1)
    (hO : ∀ D, ‖selectedBohrCoupling q (B D)‖ ≤ M) :
    Tendsto (fun D =>
      if 2 ≤ D then
        ∑ j : Fin D,
          |(∑ i, prior D i * exp (t • bohrGeneratorMatrix (plusBohrEnergy (E D) Φ (ξ D))
                (selectedBohrCoupling q (plusBohrCoupling (B D))) g Ω) i j) -
           (∑ i, prior D i * exp (t • bohrGeneratorMatrix (E D)
                (selectedBohrCoupling q (B D)) g Ω) i j)|
      else 0) atTop (𝓝 0) := by
  let Corig := g ^ 2 * M ^ 2
  let ub (D : ℕ) : ℝ :=
    2 * t * (g ^ 2 * M ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D +
      g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2) +
    4 * P D * (1 + Corig * t * Real.exp (t * Corig))
  have hub_lim : Tendsto ub atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := g ^ 2 * M ^ 2 * (1 / (2 * Φ * Ω)))).mul
      plusBohrEpsilon_tendsto_zero
    have h2 := (tendsto_const_nhds (x := g ^ 2 * selectedBohrCouplingScale q ^ 2)).mul
      (plusBohrEpsilon_tendsto_zero.pow 2)
    have hA := (tendsto_const_nhds (x := 2 * t)).mul (h1.add h2)
    have hB := ((tendsto_const_nhds (x := (4 : ℝ))).mul hP_lim).mul
      (tendsto_const_nhds (x := 1 + Corig * t * Real.exp (t * Corig)))
    simpa [ub] using hA.add hB
  refine squeeze_zero
    (fun D => by split_ifs; exact Finset.sum_nonneg fun _ _ => abs_nonneg _; exact le_rfl)
    (fun D => ?_) hub_lim
  split_ifs with hD
  · have hb := plus_orig_semigroup_bound hD (E D) (B D) (q := q) (g := g)
      hΦ hΩ (hξ D) (hP_nn D) ht (prior D) (hprior D) (hprior_sum D hD)
    have hOd_le : ‖selectedBohrCoupling q (darkBohrCoupling (B D))‖ ≤ M := by
      rw [selectedBohrCoupling_dark]
      exact (darkBohrCoupling_norm_le _).trans (hO D)
    have hCorig_le : g ^ 2 * ‖selectedBohrCoupling q (B D)‖ ^ 2 ≤ Corig :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hO D) 2) (sq_nonneg g)
    have hterm1 : 2 * t * (g ^ 2 * ‖selectedBohrCoupling q (darkBohrCoupling (B D))‖ ^ 2 *
          (1 / (2 * Φ * Ω)) * plusBohrEpsilon D +
        g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2) ≤
        2 * t * (g ^ 2 * M ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D +
          g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2) := by
      have heps_nn : 0 ≤ plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
      have hsq : ‖selectedBohrCoupling q (darkBohrCoupling (B D))‖ ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hOd_le 2
      have h1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg g)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / (2 * Φ * Ω))
      have h3 := mul_le_mul_of_nonneg_right h2 heps_nn
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hterm2 : 4 * P D * (1 + g ^ 2 * ‖selectedBohrCoupling q (B D)‖ ^ 2 * t *
          Real.exp (t * (g ^ 2 * ‖selectedBohrCoupling q (B D)‖ ^ 2))) ≤
        4 * P D * (1 + Corig * t * Real.exp (t * Corig)) := by
      have h1 := mul_le_mul_of_nonneg_right hCorig_le ht
      have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hCorig_le ht)
      have h3 := mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg (by dsimp [Corig]; positivity) ht)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [hP_nn D])
    exact hb.trans (add_le_add hterm1 hterm2)
  · have hP0 := hP_nn D
    have hC0 : 0 ≤ Corig := by dsimp [Corig]; positivity
    dsimp [ub, plusBohrEpsilon]
    positivity

end PlusOrigKineticBridges

section QuantumEmissionRecordPreservation

/-- Real-valued `N`-tick emission frequency record pushed forward from the retained quantum
isometry `retainedEmissionSequence E O g Ω δ N` via `bohrRadiationChart E N`. -/
def bohrQuantumRecordExpectation {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) (prior : I → ℝ) (N : ℕ)
    (Φ : (Fin N → Option ℝ) → ℝ) : ℝ :=
  ∑ f : BohrRadiation E N, ∑ j : I,
    (∑ i : I, prior i *
      Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N (f, j)) i)) *
    Φ (fun m => (f m).map Subtype.val)

/-- Classical `N`-tick trajectory probability under `bohrTickPopulation`. -/
def bohrPathLaw {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) (prior : I → ℝ) (N : ℕ)
    (path : Fin (N + 1) → I) : ℝ :=
  prior (path 0) * ∏ m : Fin N, bohrTickPopulation E O g Ω δ (path m.castSucc) (path m.succ)

/-- Real-valued emission frequency record along a classical trajectory `path : Fin (N + 1) → I`. -/
def bohrPathFreqRecord {I : Type*} [DecidableEq I] (E : I → ℝ) {N : ℕ}
    (path : Fin (N + 1) → I) : Fin N → Option ℝ :=
  fun m => if path m.succ = path m.castSucc then none else some (E (path m.castSucc) - E (path m.succ))

/-- Classical `N`-tick emission-record expectation under `bohrPathLaw`. -/
def bohrPathRecordExpectation {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) (prior : I → ℝ) (N : ℕ)
    (Φ : (Fin N → Option ℝ) → ℝ) : ℝ :=
  ∑ path : Fin (N + 1) → I, bohrPathLaw E O g Ω δ prior N path * Φ (bohrPathFreqRecord E path)

/-- Coordinatewise frequency-shift distance on `Option ℝ` for records with matched jump support. -/
def bohrOptFreqDist : Option ℝ → Option ℝ → ℝ
  | some x, some y => |x - y|
  | _, _ => 0

/-- A test `Φ : (Fin N → Option ℝ) → ℝ` is `L`-Lipschitz on frequency values whenever any two
records with the same emission/vacuum pattern satisfy `|Φ r₁ - Φ r₂| ≤ L ∑_m |ω₁(m) - ω₂(m)|`. -/
def IsBohrRecordLipschitz {N : ℕ} (L : ℝ) (Φ : (Fin N → Option ℝ) → ℝ) : Prop :=
  ∀ r₁ r₂ : Fin N → Option ℝ, (∀ m, (r₁ m).isSome = (r₂ m).isSome) →
    |Φ r₁ - Φ r₂| ≤ L * ∑ m : Fin N, bohrOptFreqDist (r₁ m) (r₂ m)

private theorem bohrTickPopulation_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ) {Ω δ : ℝ} (hΩ : 0 < Ω) (hδ : 0 ≤ δ) (i j : I) :
    0 ≤ bohrTickPopulation E O g Ω δ i j := by
  unfold bohrTickPopulation
  have hr : 0 ≤ bohrSimpleRate E O g Ω i :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hF : 0 ≤ emissionTickFactor δ (bohrSimpleRate E O g Ω i) :=
    (div_nonneg hδ (by positivity)).trans (bohr_tick_factor_bounds hδ hr).1
  have htr : 0 ≤ bohrSimpleTransitionRate E O g Ω i j := by
    unfold bohrSimpleTransitionRate emissionBath
    have hm : 0 ≤ max (E i - E j) 0 := le_max_right _ _
    exact mul_nonneg (mul_nonneg (sq_nonneg g) (div_nonneg hm (add_nonneg hΩ.le hm)))
      (Complex.normSq_nonneg _)
  split_ifs <;> positivity

private theorem bohrTickPopulation_diag_eq {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ) {Ω : ℝ} (δ : ℝ) (i : I) :
    bohrTickPopulation E O g Ω δ i i = Real.exp (-δ * bohrSimpleRate E O g Ω i) := by
  have h0 : bohrSimpleTransitionRate E O g Ω i i = 0 := by
    unfold bohrSimpleTransitionRate emissionBath
    simp [sub_self]
  simp [bohrTickPopulation, h0]

private theorem bohr_single_tick_record_step {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) {g Ω δ : ℝ} (hΩ : 0 < Ω) (hδ : 0 ≤ δ)
    {i : I} (hsimple : ∀ l, E l = E i → l = i)
    (l : I) (gfun : Option ℝ → ℝ) :
    ∑ k : Option (EmissionFrequency E),
        Complex.normSq (finiteEmissionOperations E O g Ω δ k l i) * gfun (k.map Subtype.val) =
      bohrTickPopulation E O g Ω δ i l *
        gfun (if l = i then none else some (E i - E l)) := by
  rw [Fintype.sum_option]
  have hnone := finite_bohr_labelled_born_probability E O (g := g) hΩ hδ hsimple l none
  have hsome (ω : EmissionFrequency E) :=
    finite_bohr_labelled_born_probability E O (g := g) hΩ hδ hsimple l (some ω)
  dsimp only at hnone hsome
  rw [hnone]
  simp_rw [hsome, Option.map_none, Option.map_some]
  by_cases hli : l = i
  · subst hli
    simp only [if_true, sub_self, bohrTickPopulation_diag_eq E O g δ l]
    have hsum0 : ∑ ω : EmissionFrequency E,
        (if (0 : ℝ) = ω.val then emissionTickFactor δ (bohrSimpleRate E O g Ω l) *
          bohrSimpleTransitionRate E O g Ω l l else 0) * gfun (some ω.val) = 0 := by
      apply Finset.sum_eq_zero; intro ω _
      have hne : (0 : ℝ) ≠ ω.val := ne_of_lt (mem_emission_frequencies.mp ω.property).1
      simp [hne]
    rw [hsum0, add_zero]
  · simp only [if_neg hli, zero_mul, zero_add]
    by_cases hpos : 0 < E i - E l
    · let ω₀ : EmissionFrequency E := ⟨E i - E l, mem_emission_frequencies.mpr ⟨hpos, i, l, rfl⟩⟩
      rw [Finset.sum_eq_single ω₀]
      · simp [ω₀, bohrTickPopulation, hli]
      · intro ω _ hne
        have hval : E i - E l ≠ ω.val := fun heq => hne (Subtype.ext heq.symm)
        simp [hval]
      · intro h; exact absurd (Finset.mem_univ ω₀) h
    · have hsum0 : ∑ ω : EmissionFrequency E,
          (if E i - E l = ω.val then emissionTickFactor δ (bohrSimpleRate E O g Ω i) *
            bohrSimpleTransitionRate E O g Ω i l else 0) * gfun (some ω.val) = 0 := by
        apply Finset.sum_eq_zero; intro ω _
        have hne : E i - E l ≠ ω.val := by linarith [(mem_emission_frequencies.mp ω.property).1]
        simp [hne]
      have hrate0 : bohrSimpleTransitionRate E O g Ω i l = 0 := by
        unfold bohrSimpleTransitionRate emissionBath
        have hm : max (E i - E l) 0 = 0 := max_eq_right (not_lt.mp hpos)
        simp [hm]
      rw [hsum0, bohrTickPopulation, if_neg hli, hrate0, mul_zero, zero_add, zero_mul]

private theorem bohr_quantum_vs_path_single_init {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) {g Ω δ : ℝ} (hΩ : 0 < Ω) (hδ : 0 ≤ δ)
    (admit : Finset I)
    (hsimple : ∀ i ∈ admit, ∀ l, E l = E i → l = i)
    (hclosed : ∀ i ∈ admit, ∀ k l, l ∉ admit → finiteEmissionOperations E O g Ω δ k l i = 0)
    (hclosed_pop : ∀ i ∈ admit, ∀ l, l ∉ admit → bohrTickPopulation E O g Ω δ i l = 0)
    (N : ℕ) :
    ∀ (i : I), i ∈ admit → ∀ (Φ : (Fin N → Option ℝ) → ℝ),
      (∑ f : BohrRadiation E N, ∑ j : I,
          Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N (f, j)) i) *
            Φ (fun m => (f m).map Subtype.val)) =
        ∑ path : Fin (N + 1) → I,
          (if path 0 = i then ∏ m : Fin N, bohrTickPopulation E O g Ω δ (path m.castSucc) (path m.succ)
            else 0) * Φ (bohrPathFreqRecord E path) := by
  induction N with
  | zero =>
    intro i _ Φ
    have hfun : ∀ f : BohrRadiation E 0, (fun m => (f m).map Subtype.val) = Fin.elim0 :=
      fun _ => funext fun m => Fin.elim0 m
    have hpath : ∀ path : Fin 1 → I, bohrPathFreqRecord E path = Fin.elim0 :=
      fun _ => funext fun m => Fin.elim0 m
    simp_rw [hfun, hpath, Fin.prod_univ_zero]
    have hL : (∑ f : BohrRadiation E 0, ∑ j : I,
        Complex.normSq (retainedEmissionSequence E O g Ω δ 0 (bohrRadiationChart E 0 (f, j)) i) *
          Φ Fin.elim0) = Φ Fin.elim0 := by
      have huniq : (Finset.univ : Finset (BohrRadiation E 0)) = {Fin.elim0} := by
        ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim f Fin.elim0
      rw [huniq, Finset.sum_singleton]
      have hentry (j : I) :
          Complex.normSq (retainedEmissionSequence E O g Ω δ 0 (bohrRadiationChart E 0 (Fin.elim0, j)) i) =
            if j = i then 1 else 0 := by
        change Complex.normSq ((1 : Matrix I I ℂ) j i) = _
        by_cases h : j = i <;> simp [Matrix.one_apply, h]
      simp_rw [hentry, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hR : (∑ path : Fin 1 → I, (if path 0 = i then (1 : ℝ) else 0) * Φ Fin.elim0) = Φ Fin.elim0 := by
      rw [Finset.sum_eq_single (fun _ : Fin 1 => i)]
      · simp
      · intro path _ hne
        have h0 : path 0 ≠ i := fun h => hne (funext fun x => by rw [Fin.eq_zero x, h])
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR]
  | succ n ih =>
    intro i hi Φ
    let eRad : Option (EmissionFrequency E) × BohrRadiation E n ≃ BohrRadiation E (n + 1) :=
      Fin.consEquiv (fun _ : Fin (n + 1) => Option (EmissionFrequency E))
    let ePath : I × (Fin (n + 1) → I) ≃ (Fin (n + 2) → I) :=
      Fin.consEquiv (fun _ : Fin (n + 2) => I)
    -- Step 1: split LHS by Fin.consEquiv
    rw [← Fintype.sum_equiv eRad _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hstep_lhs (k : Option (EmissionFrequency E)) (f' : BohrRadiation E n) (j : I) :
        Complex.normSq (retainedEmissionSequence E O g Ω δ (n + 1)
            (bohrRadiationChart E (n + 1) (eRad (k, f'), j)) i) =
          ∑ l : I, Complex.normSq (retainedEmissionSequence E O g Ω δ n
              (bohrRadiationChart E n (f', j)) l) *
            Complex.normSq (finiteEmissionOperations E O g Ω δ k l i) := by
      have hchart : bohrRadiationChart E (n + 1) (eRad (k, f'), j) =
          (k, bohrRadiationChart E n (f', j)) := by
        change (eRad (k, f') 0, bohrRadiationChart E n (Fin.tail (eRad (k, f')), j)) = _
        simp [eRad, Fin.consEquiv]
      rw [hchart, retained_bohr_record_prefix]
      by_cases hex : ∃ l : I, finiteEmissionOperations E O g Ω δ k l i ≠ 0
      · obtain ⟨l₀, hl₀⟩ := hex
        have hl₀_adm : l₀ ∈ admit := by
          by_contra hnot; exact hl₀ (hclosed i hi k l₀ hnot)
        have hzero (l : I) (hne : l ≠ l₀) : finiteEmissionOperations E O g Ω δ k l i = 0 := by
          by_contra hne0
          have hl_adm : l ∈ admit := by
            by_contra hnot; exact hne0 (hclosed i hi k l hnot)
          have he1 := finite_emission_entry_energy E O g Ω δ k hne0
          have he2 := finite_emission_entry_energy E O g Ω δ k hl₀
          exact hne (hsimple l₀ hl₀_adm l (by linarith))
        rw [Finset.sum_eq_single l₀, Finset.sum_eq_single l₀, Complex.normSq_mul]
        · intro l _ hne; rw [hzero l hne, Complex.normSq_zero, mul_zero]
        · simp
        · intro l _ hne; rw [hzero l hne, mul_zero]
        · simp
      · push_neg at hex
        simp [hex]
    have hmap_cons (k : Option (EmissionFrequency E)) (f' : BohrRadiation E n) :
        (fun m : Fin (n + 1) => (eRad (k, f') m).map Subtype.val) =
          Fin.cons (k.map Subtype.val) (fun m : Fin n => (f' m).map Subtype.val) := by
      funext m; refine Fin.cases ?_ ?_ m <;> simp [eRad, Fin.consEquiv]
    simp_rw [hstep_lhs, hmap_cons]
    -- Rearrange sums on LHS to isolate the inner IH sum over (f', j)
    have hlhs_rearr :
        (∑ k : Option (EmissionFrequency E), ∑ f' : BohrRadiation E n, ∑ j : I,
            (∑ l : I, Complex.normSq (retainedEmissionSequence E O g Ω δ n
                (bohrRadiationChart E n (f', j)) l) *
              Complex.normSq (finiteEmissionOperations E O g Ω δ k l i)) *
            Φ (Fin.cons (k.map Subtype.val) (fun m => (f' m).map Subtype.val))) =
        ∑ l : I, ∑ k : Option (EmissionFrequency E),
          Complex.normSq (finiteEmissionOperations E O g Ω δ k l i) *
          (∑ f' : BohrRadiation E n, ∑ j : I,
            Complex.normSq (retainedEmissionSequence E O g Ω δ n
              (bohrRadiationChart E n (f', j)) l) *
            Φ (Fin.cons (k.map Subtype.val) (fun m => (f' m).map Subtype.val))) := by
      simp_rw [Finset.sum_mul]
      calc ∑ k, ∑ f', ∑ j, ∑ l,
              Complex.normSq (retainedEmissionSequence E O g Ω δ n (bohrRadiationChart E n (f', j)) l) *
                Complex.normSq (finiteEmissionOperations E O g Ω δ k l i) *
                Φ (Fin.cons (k.map Subtype.val) (fun m => (f' m).map Subtype.val))
          = ∑ k, ∑ l, ∑ f', ∑ j,
              Complex.normSq (finiteEmissionOperations E O g Ω δ k l i) *
                (Complex.normSq (retainedEmissionSequence E O g Ω δ n (bohrRadiationChart E n (f', j)) l) *
                  Φ (Fin.cons (k.map Subtype.val) (fun m => (f' m).map Subtype.val))) := by
            apply Finset.sum_congr rfl; intro k _
            conv_lhs => arg 2; ext f'; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun f' _ =>
              Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by
              simp_rw [← Finset.mul_sum]
    rw [hlhs_rearr]
    -- Apply IH for l ∈ admit (and zero out l ∉ admit)
    have hlhs_ih :
        (∑ l : I, ∑ k : Option (EmissionFrequency E),
            Complex.normSq (finiteEmissionOperations E O g Ω δ k l i) *
            (∑ f' : BohrRadiation E n, ∑ j : I,
              Complex.normSq (retainedEmissionSequence E O g Ω δ n
                (bohrRadiationChart E n (f', j)) l) *
              Φ (Fin.cons (k.map Subtype.val) (fun m => (f' m).map Subtype.val)))) =
        ∑ l : I, bohrTickPopulation E O g Ω δ i l *
          (∑ path' : Fin (n + 1) → I,
            (if path' 0 = l then ∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)
              else 0) *
            Φ (Fin.cons (if l = i then none else some (E i - E l)) (bohrPathFreqRecord E path'))) := by
      apply Finset.sum_congr rfl; intro l _
      by_cases hl : l ∈ admit
      · have hinner (k : Option (EmissionFrequency E)) :=
          ih l hl (fun r => Φ (Fin.cons (k.map Subtype.val) r))
        simp_rw [hinner]
        exact bohr_single_tick_record_step E O hΩ hδ (hsimple i hi) l
          (fun opt => ∑ path' : Fin (n + 1) → I,
            (if path' 0 = l then ∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)
              else 0) * Φ (Fin.cons opt (bohrPathFreqRecord E path')))
      · rw [hclosed_pop i hi l hl, zero_mul]
        apply Finset.sum_eq_zero; intro k _
        rw [hclosed i hi k l hl, Complex.normSq_zero, zero_mul]
    rw [hlhs_ih]
    -- Now split RHS by ePath = Fin.consEquiv
    rw [← Fintype.sum_equiv ePath _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hrhs_cons (i₀ : I) (path' : Fin (n + 1) → I) :
        (if ePath (i₀, path') 0 = i then
            ∏ m : Fin (n + 1), bohrTickPopulation E O g Ω δ
              (ePath (i₀, path') m.castSucc) (ePath (i₀, path') m.succ) else 0) *
          Φ (bohrPathFreqRecord E (ePath (i₀, path'))) =
        if i₀ = i then
          bohrTickPopulation E O g Ω δ i (path' 0) *
            (∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)) *
            Φ (Fin.cons (if path' 0 = i then none else some (E i - E (path' 0)))
              (bohrPathFreqRecord E path'))
        else 0 := by
      have h0 : ePath (i₀, path') 0 = i₀ := by simp [ePath, Fin.consEquiv]
      rw [h0]
      by_cases hi₀ : i₀ = i
      · subst hi₀
        rw [if_pos rfl, if_pos rfl]
        have hprod : (∏ m : Fin (n + 1), bohrTickPopulation E O g Ω δ
            (ePath (i₀, path') m.castSucc) (ePath (i₀, path') m.succ)) =
            bohrTickPopulation E O g Ω δ i₀ (path' 0) *
              ∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ) := by
          rw [Fin.prod_univ_succ]
          rfl
        have hrec : bohrPathFreqRecord E (ePath (i₀, path')) =
            Fin.cons (if path' 0 = i₀ then none else some (E i₀ - E (path' 0)))
              (bohrPathFreqRecord E path') := by
          funext m; refine Fin.cases ?_ ?_ m <;> simp [bohrPathFreqRecord, ePath, Fin.consEquiv]
        rw [hprod, hrec]
      · simp [hi₀]
    simp_rw [hrhs_cons]
    have hrhs_collapse :
        (∑ i₀ : I, ∑ path' : Fin (n + 1) → I,
          if i₀ = i then
            bohrTickPopulation E O g Ω δ i (path' 0) *
              (∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)) *
              Φ (Fin.cons (if path' 0 = i then none else some (E i - E (path' 0)))
                (bohrPathFreqRecord E path'))
          else 0) =
        ∑ path' : Fin (n + 1) → I,
          bohrTickPopulation E O g Ω δ i (path' 0) *
            (∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)) *
            Φ (Fin.cons (if path' 0 = i then none else some (E i - E (path' 0)))
              (bohrPathFreqRecord E path')) := by
      rw [Finset.sum_eq_single i]
      · simp only [if_true]
      · intro i₀ _ hne
        apply Finset.sum_eq_zero; intro path' _; simp [hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hrhs_collapse]
    -- Collapse ∑ l over path' 0 = l
    calc ∑ l : I, bohrTickPopulation E O g Ω δ i l *
            (∑ path' : Fin (n + 1) → I,
              (if path' 0 = l then ∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)
                else 0) *
              Φ (Fin.cons (if l = i then none else some (E i - E l)) (bohrPathFreqRecord E path')))
        = ∑ path' : Fin (n + 1) → I, ∑ l : I,
            if path' 0 = l then
              bohrTickPopulation E O g Ω δ i l *
                (∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)) *
                Φ (Fin.cons (if l = i then none else some (E i - E l)) (bohrPathFreqRecord E path'))
            else 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun path' _ => Finset.sum_congr rfl fun l _ => by
            split_ifs <;> ring
      _ = _ := by
          apply Finset.sum_congr rfl; intro path' _
          rw [Finset.sum_eq_single (path' 0)]
          · simp
          · intro l _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact quantum-to-classical Born emission-record identity on any simple spectrum `E`
(covering both simple ORIGINAL sources and almost-sure PLUS sources via
`plus_bohr_simple_almost_sure`): the `N`-tick Born expectation of any test `Φ` on the
actual retained quantum isometry `retainedEmissionSequence` equals `bohrPathRecordExpectation`
identically. -/
theorem bohrQuantumRecordExpectation_eq_path {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) {g Ω δ : ℝ} (hΩ : 0 < Ω) (hδ : 0 ≤ δ)
    (hs : Function.Injective E) (prior : I → ℝ) (N : ℕ) (Φ : (Fin N → Option ℝ) → ℝ) :
    bohrQuantumRecordExpectation E O g Ω δ prior N Φ =
      bohrPathRecordExpectation E O g Ω δ prior N Φ := by
  unfold bohrQuantumRecordExpectation bohrPathRecordExpectation bohrPathLaw
  have hL : (∑ f : BohrRadiation E N, ∑ j : I,
      (∑ i : I, prior i *
        Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N (f, j)) i)) *
      Φ (fun m => (f m).map Subtype.val)) =
      ∑ i : I, prior i * (∑ f : BohrRadiation E N, ∑ j : I,
        Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N (f, j)) i) *
          Φ (fun m => (f m).map Subtype.val)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext f; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun f _ =>
      Finset.sum_congr rfl fun j _ => by ring
  rw [hL]
  have hsingle (i : I) :=
    bohr_quantum_vs_path_single_init E O (g := g) hΩ hδ Finset.univ
      (fun a _ l he => hs he) (fun _ _ _ _ h => absurd (Finset.mem_univ _) h)
      (fun _ _ _ h => absurd (Finset.mem_univ _) h) N i (Finset.mem_univ i) Φ
  simp_rw [hsingle, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro path _
  rw [Finset.sum_eq_single (path 0)]
  · simp [mul_assoc]
  · intro i _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact quantum-to-classical Born emission-record identity on literal DARK
`(darkBohrEnergy E, darkBohrCoupling O)` whenever `E ≥ 0`, `E > 0` on `{i ≥ 2}`, and
`E` is injective on `{i ≥ 2}`: the protected `{0, 1}` subspace stays identically in the
vacuum (`retained_emission_sequence_vacuum_column`) while `{i ≥ 2}` is completely
decoupled and simple. -/
theorem bohrQuantumRecordExpectation_dark_eq_path {D : ℕ}
    (E : Fin D → ℝ) (O : Matrix (Fin D) (Fin D) ℂ) {g Ω δ : ℝ} (hΩ : 0 < Ω) (hδ : 0 ≤ δ)
    (hE_nn : ∀ i, 0 ≤ E i) (hE_pos : ∀ i : Fin D, 2 ≤ i.val → 0 < E i)
    (hE_inj : Set.InjOn E {i : Fin D | 2 ≤ i.val})
    (prior : Fin D → ℝ) (N : ℕ) (Φ : (Fin N → Option ℝ) → ℝ) :
    bohrQuantumRecordExpectation (darkBohrEnergy E) (darkBohrCoupling O) g Ω δ prior N Φ =
      bohrPathRecordExpectation (darkBohrEnergy E) (darkBohrCoupling O) g Ω δ prior N Φ := by
  let Ed := darkBohrEnergy E
  let Od := darkBohrCoupling O
  let admit : Finset (Fin D) := univ.filter (fun i : Fin D => 2 ≤ i.val)
  have hEd_nn (i : Fin D) : 0 ≤ Ed i := by
    dsimp [Ed, darkBohrEnergy]; split_ifs; exact le_rfl; exact hE_nn i
  have hsimple : ∀ i ∈ admit, ∀ l, Ed l = Ed i → l = i := by
    intro i hi l he
    have hi2 : 2 ≤ i.val := (Finset.mem_filter.mp hi).2
    have hEi : Ed i = E i := by simp [Ed, darkBohrEnergy, not_lt.mpr hi2]
    by_cases hl : l.val < 2
    · have hEl : Ed l = 0 := by simp [Ed, darkBohrEnergy, hl]
      linarith [hE_pos i hi2]
    · have hl2 : 2 ≤ l.val := not_lt.mp hl
      have hEl : Ed l = E l := by simp [Ed, darkBohrEnergy, hl]
      exact hE_inj hl2 hi2 (by linarith)
  have hclosed : ∀ i ∈ admit, ∀ k l, l ∉ admit →
      finiteEmissionOperations Ed Od g Ω δ k l i = 0 := by
    intro i hi k l hl
    have hl2 : l.val < 2 := Nat.lt_of_not_ge (fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hne : l ≠ i := fun h => hl (h ▸ hi)
    obtain ⟨h0, h1⟩ := finite_emission_simple_columns Ed Od g Ω δ (hsimple i hi) l
    cases k with
    | none => rw [h0, if_neg hne]
    | some ω =>
      rw [h1 ω]
      have hO0 : Od l i = 0 := by simp [Od, darkBohrCoupling, hl2]
      have hL0 : bohrEmissionOperator Ed Od g Ω ω l i = 0 := by
        simp [bohrEmissionOperator, hO0]
      simp [hL0]
  have hclosed_pop : ∀ i ∈ admit, ∀ l, l ∉ admit →
      bohrTickPopulation Ed Od g Ω δ i l = 0 := by
    intro i hi l hl
    have hl2 : l.val < 2 := Nat.lt_of_not_ge (fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hne : l ≠ i := fun h => hl (h ▸ hi)
    have hO0 : Od l i = 0 := by simp [Od, darkBohrCoupling, hl2]
    simp [bohrTickPopulation, hne, bohrSimpleTransitionRate, hO0]
  have hchart_vac_gen (i : Fin D) (f : BohrRadiation Ed N) (j : Fin D) :
      bohrRadiationChart Ed N (f, j) = emissionVacuumHistory Ed N i ↔
        f = bohrVacuumLabel Ed N ∧ j = i := by
    have hv (m : ℕ) : bohrRadiationChart Ed m (bohrVacuumLabel Ed m, i) = emissionVacuumHistory Ed m i := by
      induction m with
      | zero => rfl
      | succ m ihm =>
        change (none, bohrRadiationChart Ed m (bohrVacuumLabel Ed m, i)) =
          (none, emissionVacuumHistory Ed m i)
        rw [ihm]
    rw [← hv N, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  have hsingle_dark (i : Fin D) :
      (∑ f : BohrRadiation Ed N, ∑ j : Fin D,
          Complex.normSq (retainedEmissionSequence Ed Od g Ω δ N (bohrRadiationChart Ed N (f, j)) i) *
            Φ (fun m => (f m).map Subtype.val)) =
        ∑ path : Fin (N + 1) → Fin D,
          (if path 0 = i then ∏ m : Fin N, bohrTickPopulation Ed Od g Ω δ (path m.castSucc) (path m.succ)
            else 0) * Φ (bohrPathFreqRecord Ed path) := by
    by_cases hi : i ∈ admit
    · exact bohr_quantum_vs_path_single_init Ed Od hΩ hδ admit hsimple hclosed hclosed_pop N i hi Φ
    · have hi2 : i.val < 2 := Nat.lt_of_not_ge (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have hEdi : Ed i = 0 := by simp [Ed, darkBohrEnergy, hi2]
      -- LHS: vacuum column gives Φ (fun _ => none)
      have hchart_vac := hchart_vac_gen i
      have hL : (∑ f : BohrRadiation Ed N, ∑ j : Fin D,
          Complex.normSq (retainedEmissionSequence Ed Od g Ω δ N (bohrRadiationChart Ed N (f, j)) i) *
            Φ (fun m => (f m).map Subtype.val)) = Φ (fun _ => none) := by
        rw [Finset.sum_eq_single (bohrVacuumLabel Ed N)]
        · rw [Finset.sum_eq_single i]
          · rw [retained_emission_sequence_vacuum_column Ed Od g Ω δ hEd_nn hEdi]
            have hmem := (hchart_vac (bohrVacuumLabel Ed N) i).mpr ⟨rfl, rfl⟩
            simp [hmem, bohrVacuumLabel]
          · intro j _ hne
            rw [retained_emission_sequence_vacuum_column Ed Od g Ω δ hEd_nn hEdi]
            have hnot : bohrRadiationChart Ed N (bohrVacuumLabel Ed N, j) ≠ emissionVacuumHistory Ed N i :=
              fun heq => hne ((hchart_vac _ _).mp heq).2
            simp [hnot]
          · intro h; exact absurd (Finset.mem_univ i) h
        · intro f _ hne
          apply Finset.sum_eq_zero; intro j _
          rw [retained_emission_sequence_vacuum_column Ed Od g Ω δ hEd_nn hEdi]
          have hnot : bohrRadiationChart Ed N (f, j) ≠ emissionVacuumHistory Ed N i :=
            fun heq => hne ((hchart_vac _ _).mp heq).1
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      -- RHS: bohrTickPopulation Ed Od i l = if l = i then 1 else 0, so only constant path survives
      have hpop_dark_i (l : Fin D) : bohrTickPopulation Ed Od g Ω δ i l = if l = i then 1 else 0 := by
        have htr0 (a : Fin D) : bohrSimpleTransitionRate Ed Od g Ω i a = 0 := by
          have hO0 : Od a i = 0 := by simp [Od, darkBohrCoupling, hi2]
          simp [bohrSimpleTransitionRate, hO0]
        have hr0 : bohrSimpleRate Ed Od g Ω i = 0 := by
          rw [bohr_simple_rate_eq_transition_sum Ed Od hΩ]; simp [htr0]
        simp [bohrTickPopulation, htr0, hr0]
      have hR : (∑ path : Fin (N + 1) → Fin D,
          (if path 0 = i then ∏ m : Fin N, bohrTickPopulation Ed Od g Ω δ (path m.castSucc) (path m.succ)
            else 0) * Φ (bohrPathFreqRecord Ed path)) = Φ (fun _ => none) := by
        rw [Finset.sum_eq_single (fun _ : Fin (N + 1) => i)]
        · simp only [if_true, hpop_dark_i, Finset.prod_const_one, one_mul]
          congr 1; funext m; simp [bohrPathFreqRecord]
        · intro path _ hne
          by_cases h0 : path 0 = i
          · rw [if_pos h0]
            -- There is a first step where path leaves i
            have hex : ∃ m : Fin N, path m.castSucc = i ∧ path m.succ ≠ i := by
              by_contra hall
              push_neg at hall
              have hconst : ∀ k : Fin (N + 1), path k = i := by
                intro k
                induction k using Fin.induction with
                | zero => exact h0
                | succ m ih => exact hall m ih
              exact hne (funext hconst)
            obtain ⟨m₀, hm0, hm1⟩ := hex
            have hprod0 : ∏ m : Fin N, bohrTickPopulation Ed Od g Ω δ (path m.castSucc) (path m.succ) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ m₀) (by rw [hm0, hpop_dark_i, if_neg hm1])
            rw [hprod0, zero_mul]
          · simp [h0]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR]
  unfold bohrQuantumRecordExpectation bohrPathRecordExpectation bohrPathLaw
  have hL : (∑ f : BohrRadiation Ed N, ∑ j : Fin D,
      (∑ i : Fin D, prior i *
        Complex.normSq (retainedEmissionSequence Ed Od g Ω δ N (bohrRadiationChart Ed N (f, j)) i)) *
      Φ (fun m => (f m).map Subtype.val)) =
      ∑ i : Fin D, prior i * (∑ f : BohrRadiation Ed N, ∑ j : Fin D,
        Complex.normSq (retainedEmissionSequence Ed Od g Ω δ N (bohrRadiationChart Ed N (f, j)) i) *
          Φ (fun m => (f m).map Subtype.val)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext f; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun f _ =>
      Finset.sum_congr rfl fun j _ => by ring
  rw [hL]
  simp_rw [hsingle_dark, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro path _
  rw [Finset.sum_eq_single (path 0)]
  · simp [Ed, Od, mul_assoc]
  · intro i _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem bohrPathLaw_sum {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) (δ : ℝ)
    (prior : I → ℝ) (N : ℕ) :
    ∑ path : Fin (N + 1) → I, bohrPathLaw E O g Ω δ prior N path = ∑ i, prior i := by
  induction N with
  | zero =>
    let e : I ≃ (Fin 1 → I) :=
      { toFun := fun i _ => i
        invFun := fun p => p 0
        left_inv := fun _ => rfl
        right_inv := fun p => funext fun x => by rw [Fin.eq_zero x] }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    simp [e, bohrPathLaw]
  | succ n ih =>
    let e : (Fin (n + 1) → I) × I ≃ (Fin (n + 2) → I) :=
      { toFun := fun ⟨p, x⟩ => Fin.snoc p x
        invFun := fun q => (Fin.init q, q (Fin.last (n + 1)))
        left_inv := fun ⟨p, x⟩ => Prod.ext (by simp) (by simp)
        right_inv := fun q => Fin.snoc_init_self q }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hsplit (p : Fin (n + 1) → I) (x : I) :
        bohrPathLaw E O g Ω δ prior (n + 1) (e (p, x)) =
          bohrPathLaw E O g Ω δ prior n p * bohrTickPopulation E O g Ω δ (p (Fin.last n)) x := by
      unfold bohrPathLaw
      rw [Fin.prod_univ_castSucc, mul_assoc]
      have h0 : e (p, x) 0 = p 0 := by simp [e]
      rw [h0]
      congr 1; congr 1
      · apply Finset.prod_congr rfl; intro m _
        have h1 : e (p, x) m.castSucc.castSucc = p m.castSucc := by simp [e]
        have h2 : e (p, x) m.castSucc.succ = p m.succ := by
          rw [Fin.succ_castSucc]; simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc]
        rw [h1, h2]
      · have h1 : e (p, x) (Fin.last n).castSucc = p (Fin.last n) := by simp [e]
        have h2 : e (p, x) (Fin.last n).succ = x := by simp [e]
        rw [h1, h2]
    simp_rw [hsplit, ← Finset.mul_sum, bohrTickPopulation_row_sum E O g hΩ δ, mul_one]
    exact ih

private theorem bohrPathLaw_admit_sum_eq_before_first_visit {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) (bad : Finset I) (prior : I → ℝ) (N : ℕ) :
    ∀ j : I,
      (∑ path : Fin (N + 1) → I,
        if (∀ m : Fin (N + 1), path m ∉ bad) ∧ path (Fin.last N) = j then
          bohrPathLaw E O g Ω δ prior N path else 0) =
      bohrBeforeFirstVisit E O g Ω δ bad prior N j := by
  induction N with
  | zero =>
    intro j
    rw [Finset.sum_eq_single (fun _ : Fin 1 => j)]
    · by_cases hj : j ∈ bad
      · simp [bohrBeforeFirstVisit, hj]
      · simp [bohrBeforeFirstVisit, bohrPathLaw, hj]
    · intro p _ hne
      have h0 : p (Fin.last 0) ≠ j := fun h => hne (funext fun x => by rw [Fin.eq_zero x]; exact h)
      rw [if_neg (fun h => h0 h.2)]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ n ih =>
    intro j
    let e : (Fin (n + 1) → I) × I ≃ (Fin (n + 2) → I) :=
      { toFun := fun ⟨p, x⟩ => Fin.snoc p x
        invFun := fun q => (Fin.init q, q (Fin.last (n + 1)))
        left_inv := fun ⟨p, x⟩ => Prod.ext (by simp) (by simp)
        right_inv := fun q => Fin.snoc_init_self q }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    by_cases hj : j ∈ bad
    · simp only [bohrBeforeFirstVisit, if_pos hj]
      apply Finset.sum_eq_zero; intro p _
      apply Finset.sum_eq_zero; intro x _
      split_ifs with h
      · exfalso
        have hl : e (p, x) (Fin.last (n + 1)) = x := by simp [e]
        exact h.1 (Fin.last (n + 1)) (by rw [h.2]; exact hj)
      · rfl
    · simp only [bohrBeforeFirstVisit, if_neg hj]
      have hterm (p : Fin (n + 1) → I) (x : I) :
          (if (∀ m : Fin (n + 2), e (p, x) m ∉ bad) ∧ e (p, x) (Fin.last (n + 1)) = j then
            bohrPathLaw E O g Ω δ prior (n + 1) (e (p, x)) else 0) =
          if x = j then
            (if ∀ m : Fin (n + 1), p m ∉ bad then bohrPathLaw E O g Ω δ prior n p else 0) *
              bohrTickPopulation E O g Ω δ (p (Fin.last n)) j
          else 0 := by
        have hlast : e (p, x) (Fin.last (n + 1)) = x := by simp [e]
        rw [hlast]
        by_cases hxj : x = j
        · subst hxj
          rw [if_pos rfl]
          have hall : (∀ m : Fin (n + 2), e (p, x) m ∉ bad) ↔ (∀ m : Fin (n + 1), p m ∉ bad) := by
            constructor
            · intro h m
              simpa [e] using h m.castSucc
            · intro h m
              refine Fin.lastCases ?_ ?_ m
              · rw [hlast]; exact hj
              · intro m'; simpa [e] using h m'
          have hlaw : bohrPathLaw E O g Ω δ prior (n + 1) (e (p, x)) =
              bohrPathLaw E O g Ω δ prior n p * bohrTickPopulation E O g Ω δ (p (Fin.last n)) x := by
            unfold bohrPathLaw
            rw [Fin.prod_univ_castSucc, mul_assoc]
            have h0 : e (p, x) 0 = p 0 := by simp [e]
            rw [h0]
            congr 1; congr 1
            · apply Finset.prod_congr rfl; intro m _
              have h1 : e (p, x) m.castSucc.castSucc = p m.castSucc := by simp [e]
              have h2 : e (p, x) m.castSucc.succ = p m.succ := by
                rw [Fin.succ_castSucc]; simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc]
              rw [h1, h2]
            · have h1 : e (p, x) (Fin.last n).castSucc = p (Fin.last n) := by simp [e]
              have h2 : e (p, x) (Fin.last n).succ = x := by simp [e]
              rw [h1, h2]
          by_cases hp : ∀ m : Fin (n + 1), p m ∉ bad
          · rw [if_pos ⟨hall.mpr hp, rfl⟩, if_pos hp, hlaw]
          · rw [if_neg (fun h => hp (hall.mp h.1)), if_neg hp, zero_mul]
        · simp [hxj]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      calc ∑ p : Fin (n + 1) → I,
              (if ∀ m : Fin (n + 1), p m ∉ bad then bohrPathLaw E O g Ω δ prior n p else 0) *
                bohrTickPopulation E O g Ω δ (p (Fin.last n)) j
          = ∑ i : I, (∑ p : Fin (n + 1) → I,
              if (∀ m : Fin (n + 1), p m ∉ bad) ∧ p (Fin.last n) = i then
                bohrPathLaw E O g Ω δ prior n p else 0) * bohrTickPopulation E O g Ω δ i j := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro p _
            rw [Finset.sum_eq_single (p (Fin.last n))]
            · by_cases hp : ∀ m : Fin (n + 1), p m ∉ bad <;> simp [hp]
            · intro i _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ i : I, bohrBeforeFirstVisit E O g Ω δ bad prior n i *
              bohrTickPopulation E O g Ω δ i j :=
            Finset.sum_congr rfl fun i _ => by rw [ih i]

/-- Good-path classical Born emission-record expectation over paths never visiting `bad`. -/
def bohrGoodPathRecordExpectation {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) (bad : Finset I) (prior : I → ℝ) (N : ℕ)
    (Φ : (Fin N → Option ℝ) → ℝ) : ℝ :=
  ∑ path : Fin (N + 1) → I,
    (if ∀ m : Fin (N + 1), path m ∉ bad then bohrPathLaw E O g Ω δ prior N path else 0) *
      Φ (bohrPathFreqRecord E path)

private theorem isometry_mulVec_normSq_sum {J I : Type*} [Fintype J] [Fintype I] [DecidableEq I]
    {V : Matrix J I ℂ} (hV : IsEncoding V) (v : I → ℂ) :
    ∑ p : J, Complex.normSq ((V *ᵥ v) p) = ∑ i : I, Complex.normSq (v i) := by
  have hdot : (star (V *ᵥ v)) ⬝ᵥ (V *ᵥ v) = (star v) ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      show Vᴴ * V = 1 from hV, Matrix.vecMul_one]
  have hre := congrArg Complex.re hdot
  have hsumJ : ((star (V *ᵥ v)) ⬝ᵥ (V *ᵥ v)).re = ∑ p : J, Complex.normSq ((V *ᵥ v) p) := by
    simp [dotProduct, Complex.conj_mul', Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsumI : ((star v) ⬝ᵥ v).re = ∑ i : I, Complex.normSq (v i) := by
    simp [dotProduct, Complex.conj_mul', Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
  rwa [hsumJ, hsumI] at hre

private theorem bohr_rate_row_operator_bound {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) (i : I) :
    bohrSimpleRate E O g Ω i ≤ g ^ 2 * ‖O‖ ^ 2 := by
  rw [bohr_simple_rate_eq_transition_sum E O hΩ]
  have hcol : (∑ j, Complex.normSq (O j i)) ≤ ‖O‖ ^ 2 := by
    let b : EuclideanSpace ℂ I := EuclideanSpace.basisFun I ℂ i
    have hb : ‖b‖ = 1 := (EuclideanSpace.basisFun I ℂ).orthonormal.norm_eq_one i
    have hmul := Matrix.l2_opNorm_mulVec O b
    have hfun : (b : I → ℂ) = Pi.single i 1 := by
      ext j; simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply, Pi.single_apply]
    rw [hb, mul_one, hfun, Matrix.mulVec_single_one] at hmul
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hmul 2
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [EuclideanSpace.equiv, Complex.normSq_eq_norm_sq] using hsq
  have hb (x : ℝ) : emissionBath Ω x ≤ 1 := by
    unfold emissionBath
    exact (div_le_one (add_pos_of_pos_of_nonneg hΩ (le_max_right _ _))).mpr (by linarith)
  calc ∑ j, bohrSimpleTransitionRate E O g Ω i j
      ≤ ∑ j, g ^ 2 * Complex.normSq (O j i) :=
        Finset.sum_le_sum fun j _ => by
          unfold bohrSimpleTransitionRate
          simpa only [mul_one] using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hb (E i - E j)) (sq_nonneg g)) (Complex.normSq_nonneg _)
    _ ≤ g ^ 2 * ‖O‖ ^ 2 := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hcol (sq_nonneg _)

private theorem bohr_quantum_vs_good_path_single_init {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) {g Ω δ F : ℝ} (hΩ : 0 < Ω) (hδ : 0 ≤ δ) (_hF : 0 ≤ F)
    (bad : Finset I) (hsimple : ∀ i ∉ bad, ∀ l, E l = E i → l = i) (N : ℕ) :
    ∀ (i : I) (Φ : (Fin N → Option ℝ) → ℝ), (∀ r, |Φ r| ≤ F) →
      |(∑ f : BohrRadiation E N, ∑ j : I,
          Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N (f, j)) i) *
            Φ (fun m => (f m).map Subtype.val)) -
        (∑ path : Fin (N + 1) → I,
          (if path 0 = i ∧ ∀ m : Fin (N + 1), path m ∉ bad then
            ∏ m : Fin N, bohrTickPopulation E O g Ω δ (path m.castSucc) (path m.succ)
          else 0) * Φ (bohrPathFreqRecord E path))| ≤
      F * (1 - ∑ path : Fin (N + 1) → I,
          if path 0 = i ∧ ∀ m : Fin (N + 1), path m ∉ bad then
            ∏ m : Fin N, bohrTickPopulation E O g Ω δ (path m.castSucc) (path m.succ)
          else 0) := by
  induction N with
  | zero =>
    intro i Φ hΦ
    have hfun : ∀ f : BohrRadiation E 0, (fun m => (f m).map Subtype.val) = Fin.elim0 :=
      fun _ => funext fun m => Fin.elim0 m
    have hpath : ∀ path : Fin 1 → I, bohrPathFreqRecord E path = Fin.elim0 :=
      fun _ => funext fun m => Fin.elim0 m
    simp_rw [hfun, hpath, Fin.prod_univ_zero]
    have hL : (∑ f : BohrRadiation E 0, ∑ j : I,
        Complex.normSq (retainedEmissionSequence E O g Ω δ 0 (bohrRadiationChart E 0 (f, j)) i) *
          Φ Fin.elim0) = Φ Fin.elim0 := by
      have huniq : (Finset.univ : Finset (BohrRadiation E 0)) = {Fin.elim0} := by
        ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim f Fin.elim0
      rw [huniq, Finset.sum_singleton]
      have hentry (j : I) :
          Complex.normSq (retainedEmissionSequence E O g Ω δ 0 (bohrRadiationChart E 0 (Fin.elim0, j)) i) =
            if j = i then 1 else 0 := by
        change Complex.normSq ((1 : Matrix I I ℂ) j i) = _
        by_cases h : j = i <;> simp [Matrix.one_apply, h]
      simp_rw [hentry, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hR (c : ℝ) : (∑ path : Fin 1 → I,
        (if path 0 = i ∧ ∀ m : Fin 1, path m ∉ bad then (1 : ℝ) else 0) * c) =
        if i ∉ bad then c else 0 := by
      rw [Finset.sum_eq_single (fun _ : Fin 1 => i)]
      · by_cases hi : i ∉ bad
        · simp [hi]
        · simp [hi]
      · intro path _ hne
        have h0 : path 0 ≠ i := fun h => hne (funext fun x => by rw [Fin.eq_zero x, h])
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR1 : (∑ path : Fin 1 → I,
        if path 0 = i ∧ ∀ m : Fin 1, path m ∉ bad then (1 : ℝ) else 0) =
        if i ∉ bad then 1 else 0 := by
      simpa using hR 1
    rw [hL, hR (Φ Fin.elim0), hR1]
    by_cases hi : i ∉ bad
    · simp [hi]
    · simp [hi, hΦ Fin.elim0]
  | succ n ih =>
    intro i Φ hΦ
    let eRad : Option (EmissionFrequency E) × BohrRadiation E n ≃ BohrRadiation E (n + 1) :=
      Fin.consEquiv (fun _ : Fin (n + 1) => Option (EmissionFrequency E))
    let ePath : I × (Fin (n + 1) → I) ≃ (Fin (n + 2) → I) :=
      Fin.consEquiv (fun _ : Fin (n + 2) => I)
    by_cases hi : i ∈ bad
    · -- Starting in `bad`: good-path sum and good-path mass both vanish
      have hG0 : ∀ path : Fin (n + 2) → I,
          ¬(path 0 = i ∧ ∀ m : Fin (n + 2), path m ∉ bad) := fun path h => h.2 0 (h.1.symm ▸ hi)
      simp_rw [if_neg (hG0 _), zero_mul, Finset.sum_const_zero, sub_zero]
      have hiso := isometry_mulVec_normSq_sum (retained_emission_sequence_isometry E O g Ω hδ (n + 1))
        (Pi.single i (1 : ℂ))
      have hcol_sum : ∑ f : BohrRadiation E (n + 1), ∑ j : I,
          Complex.normSq (retainedEmissionSequence E O g Ω δ (n + 1)
            (bohrRadiationChart E (n + 1) (f, j)) i) = 1 := by
        rw [← Fintype.sum_prod_type', Fintype.sum_equiv (bohrRadiationChart E (n + 1)) _
          (fun p => Complex.normSq (retainedEmissionSequence E O g Ω δ (n + 1) p i)) (fun _ => rfl)]
        have hmul (p : EmissionRetention E (n + 1)) :
            (retainedEmissionSequence E O g Ω δ (n + 1) *ᵥ Pi.single i (1 : ℂ)) p =
              retainedEmissionSequence E O g Ω δ (n + 1) p i := by
          rw [Matrix.mulVec_single_one]; rfl
        simp_rw [← hmul, hiso]
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      calc |∑ f : BohrRadiation E (n + 1), ∑ j : I,
              Complex.normSq (retainedEmissionSequence E O g Ω δ (n + 1)
                (bohrRadiationChart E (n + 1) (f, j)) i) *
                Φ (fun m => (f m).map Subtype.val)|
          ≤ ∑ f : BohrRadiation E (n + 1), ∑ j : I,
              |Complex.normSq (retainedEmissionSequence E O g Ω δ (n + 1)
                (bohrRadiationChart E (n + 1) (f, j)) i) *
                Φ (fun m => (f m).map Subtype.val)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ f : BohrRadiation E (n + 1), ∑ j : I,
              Complex.normSq (retainedEmissionSequence E O g Ω δ (n + 1)
                (bohrRadiationChart E (n + 1) (f, j)) i) * F :=
            Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun j _ => by
              rw [abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
              exact mul_le_mul_of_nonneg_left (hΦ _) (Complex.normSq_nonneg _)
        _ = (∑ f : BohrRadiation E (n + 1), ∑ j : I,
              Complex.normSq (retainedEmissionSequence E O g Ω δ (n + 1)
                (bohrRadiationChart E (n + 1) (f, j)) i)) * F := by
            simp_rw [← Finset.sum_mul]
        _ = F * 1 := by rw [hcol_sum, mul_comm]
    · -- Starting outside `bad`: `i` is simple!
      -- Step A: split good-path sum and good-path mass by ePath
      have hgood_split (ψ : (Fin (n + 1) → Option ℝ) → ℝ) :
          (∑ path : Fin (n + 2) → I,
            (if path 0 = i ∧ ∀ m : Fin (n + 2), path m ∉ bad then
              ∏ m : Fin (n + 1), bohrTickPopulation E O g Ω δ (path m.castSucc) (path m.succ)
            else 0) * ψ (bohrPathFreqRecord E path)) =
          ∑ k : Option (EmissionFrequency E), ∑ l : I,
            if l ∉ bad then
              Complex.normSq (finiteEmissionOperations E O g Ω δ k l i) *
                (∑ path' : Fin (n + 1) → I,
                  (if path' 0 = l ∧ ∀ m : Fin (n + 1), path' m ∉ bad then
                    ∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)
                  else 0) * ψ (Fin.cons (k.map Subtype.val) (bohrPathFreqRecord E path')))
            else 0 := by
        rw [← Fintype.sum_equiv ePath _ _ (fun _ => rfl), Fintype.sum_prod_type]
        have hrhs_cons (i₀ : I) (path' : Fin (n + 1) → I) :
            (if ePath (i₀, path') 0 = i ∧ ∀ m : Fin (n + 2), ePath (i₀, path') m ∉ bad then
              ∏ m : Fin (n + 1), bohrTickPopulation E O g Ω δ
                (ePath (i₀, path') m.castSucc) (ePath (i₀, path') m.succ) else 0) *
              ψ (bohrPathFreqRecord E (ePath (i₀, path'))) =
            if i₀ = i then
              (if ∀ m : Fin (n + 1), path' m ∉ bad then
                bohrTickPopulation E O g Ω δ i (path' 0) *
                  ∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)
              else 0) *
              ψ (Fin.cons (if path' 0 = i then none else some (E i - E (path' 0)))
                (bohrPathFreqRecord E path'))
            else 0 := by
          have h0 : ePath (i₀, path') 0 = i₀ := by simp [ePath, Fin.consEquiv]
          rw [h0]
          by_cases hi₀ : i₀ = i
          · subst hi₀
            rw [if_pos rfl]
            have hall : (∀ m : Fin (n + 2), ePath (i₀, path') m ∉ bad) ↔
                (∀ m : Fin (n + 1), path' m ∉ bad) := by
              constructor
              · intro h m; simpa [ePath, Fin.consEquiv] using h m.succ
              · intro h m; refine Fin.cases ?_ ?_ m
                · simpa [ePath, Fin.consEquiv] using hi
                · intro m'; simpa [ePath, Fin.consEquiv] using h m'
            have hprod : (∏ m : Fin (n + 1), bohrTickPopulation E O g Ω δ
                (ePath (i₀, path') m.castSucc) (ePath (i₀, path') m.succ)) =
                bohrTickPopulation E O g Ω δ i₀ (path' 0) *
                  ∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ) := by
              rw [Fin.prod_univ_succ]; rfl
            have hrec : bohrPathFreqRecord E (ePath (i₀, path')) =
                Fin.cons (if path' 0 = i₀ then none else some (E i₀ - E (path' 0)))
                  (bohrPathFreqRecord E path') := by
              funext m; refine Fin.cases ?_ ?_ m <;> simp [bohrPathFreqRecord, ePath, Fin.consEquiv]
            by_cases hp : ∀ m : Fin (n + 1), path' m ∉ bad
            · rw [if_pos ⟨rfl, hall.mpr hp⟩, if_pos hp, hprod, hrec]
            · rw [if_neg (fun h => hp (hall.mp h.2)), if_neg hp, zero_mul, zero_mul]
          · simp [hi₀]
        simp_rw [hrhs_cons]
        rw [Finset.sum_eq_single i]
        · simp only [if_true]
          have hby_l : (∑ path' : Fin (n + 1) → I,
              (if ∀ m : Fin (n + 1), path' m ∉ bad then
                bohrTickPopulation E O g Ω δ i (path' 0) *
                  ∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)
              else 0) *
              ψ (Fin.cons (if path' 0 = i then none else some (E i - E (path' 0)))
                (bohrPathFreqRecord E path'))) =
              ∑ l : I, if l ∉ bad then
                bohrTickPopulation E O g Ω δ i l *
                  (∑ path' : Fin (n + 1) → I,
                    (if path' 0 = l ∧ ∀ m : Fin (n + 1), path' m ∉ bad then
                      ∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)
                    else 0) * ψ (Fin.cons (if l = i then none else some (E i - E l))
                      (bohrPathFreqRecord E path')))
              else 0 := by
            symm
            calc ∑ l : I, (if l ∉ bad then
                    bohrTickPopulation E O g Ω δ i l *
                      (∑ path' : Fin (n + 1) → I,
                        (if path' 0 = l ∧ ∀ m : Fin (n + 1), path' m ∉ bad then
                          ∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)
                        else 0) * ψ (Fin.cons (if l = i then none else some (E i - E l))
                          (bohrPathFreqRecord E path'))) else 0)
                = ∑ l : I, ∑ path' : Fin (n + 1) → I,
                    if path' 0 = l ∧ ∀ m : Fin (n + 1), path' m ∉ bad then
                      bohrTickPopulation E O g Ω δ i l *
                        (∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)) *
                        ψ (Fin.cons (if l = i then none else some (E i - E l))
                          (bohrPathFreqRecord E path'))
                    else 0 := by
                  apply Finset.sum_congr rfl; intro l _
                  by_cases hl : l ∉ bad
                  · rw [if_pos hl, Finset.mul_sum]
                    apply Finset.sum_congr rfl; intro path' _
                    split_ifs <;> ring
                  · rw [if_neg hl]; symm
                    apply Finset.sum_eq_zero; intro path' _
                    rw [if_neg (fun h : path' 0 = l ∧ ∀ m : Fin (n + 1), path' m ∉ bad => hl (h.1 ▸ h.2 0))]
              _ = ∑ path' : Fin (n + 1) → I, ∑ l : I,
                    if path' 0 = l ∧ ∀ m : Fin (n + 1), path' m ∉ bad then
                      bohrTickPopulation E O g Ω δ i l *
                        (∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)) *
                        ψ (Fin.cons (if l = i then none else some (E i - E l))
                          (bohrPathFreqRecord E path'))
                    else 0 := Finset.sum_comm
              _ = _ := by
                  apply Finset.sum_congr rfl; intro path' _
                  rw [Finset.sum_eq_single (path' 0)]
                  · by_cases hp : ∀ m : Fin (n + 1), path' m ∉ bad <;> simp [hp]
                  · intro l _ hne; simp [Ne.symm hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
          rw [hby_l]
          have hstep (l : I) :
              (if l ∉ bad then
                bohrTickPopulation E O g Ω δ i l *
                  (∑ path' : Fin (n + 1) → I,
                    (if path' 0 = l ∧ ∀ m : Fin (n + 1), path' m ∉ bad then
                      ∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)
                    else 0) * ψ (Fin.cons (if l = i then none else some (E i - E l))
                      (bohrPathFreqRecord E path')))
              else 0) =
              ∑ k : Option (EmissionFrequency E),
                if l ∉ bad then
                  Complex.normSq (finiteEmissionOperations E O g Ω δ k l i) *
                    (∑ path' : Fin (n + 1) → I,
                      (if path' 0 = l ∧ ∀ m : Fin (n + 1), path' m ∉ bad then
                        ∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)
                      else 0) * ψ (Fin.cons (k.map Subtype.val) (bohrPathFreqRecord E path')))
                else 0 := by
            by_cases hl : l ∉ bad
            · simp only [if_pos hl]
              exact (bohr_single_tick_record_step E O hΩ hδ (hsimple i hi) l
                (fun opt => ∑ path' : Fin (n + 1) → I,
                  (if path' 0 = l ∧ ∀ m : Fin (n + 1), path' m ∉ bad then
                    ∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)
                  else 0) * ψ (Fin.cons opt (bohrPathFreqRecord E path')))).symm
            · simp [hl]
          simp_rw [hstep]
          exact Finset.sum_comm
        · intro i₀ _ hne; apply Finset.sum_eq_zero; intro path' _; simp [hne]
        · intro h; exact absurd (Finset.mem_univ i) h
      -- Step B: split quantum sum by eRad = Fin.consEquiv
      rw [← Fintype.sum_equiv eRad _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hmap_cons (k : Option (EmissionFrequency E)) (f' : BohrRadiation E n) :
          (fun m : Fin (n + 1) => (eRad (k, f') m).map Subtype.val) =
            Fin.cons (k.map Subtype.val) (fun m : Fin n => (f' m).map Subtype.val) := by
        funext m; refine Fin.cases ?_ ?_ m <;> simp [eRad, Fin.consEquiv]
      have hchart (k : Option (EmissionFrequency E)) (f' : BohrRadiation E n) (j : I) :
          bohrRadiationChart E (n + 1) (eRad (k, f'), j) = (k, bohrRadiationChart E n (f', j)) := by
        change (eRad (k, f') 0, bohrRadiationChart E n (Fin.tail (eRad (k, f')), j)) = _
        simp [eRad, Fin.consEquiv]
      simp_rw [hmap_cons, hchart]
      rw [hgood_split Φ, ← Finset.sum_sub_distrib]
      -- Define goodMass n l
      let goodMass (l : I) : ℝ :=
        ∑ path' : Fin (n + 1) → I,
          if path' 0 = l ∧ ∀ m : Fin (n + 1), path' m ∉ bad then
            ∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)
          else 0
      -- Bound each k-slice uniformly
      have hk_bound (k : Option (EmissionFrequency E)) :
          |(∑ f' : BohrRadiation E n, ∑ j : I,
              Complex.normSq (retainedEmissionSequence E O g Ω δ (n + 1)
                (k, bohrRadiationChart E n (f', j)) i) *
                Φ (Fin.cons (k.map Subtype.val) (fun m => (f' m).map Subtype.val))) -
            (∑ l : I, if l ∉ bad then
              Complex.normSq (finiteEmissionOperations E O g Ω δ k l i) *
                (∑ path' : Fin (n + 1) → I,
                  (if path' 0 = l ∧ ∀ m : Fin (n + 1), path' m ∉ bad then
                    ∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)
                  else 0) * Φ (Fin.cons (k.map Subtype.val) (bohrPathFreqRecord E path')))
            else 0)| ≤
          F * ∑ l : I, Complex.normSq (finiteEmissionOperations E O g Ω δ k l i) *
            (if l ∉ bad then 1 - goodMass l else 1) := by
        by_cases hex : ∃ l₀ : I, l₀ ∉ bad ∧ finiteEmissionOperations E O g Ω δ k l₀ i ≠ 0
        · -- Subcase 2a: unique good target l₀
          obtain ⟨l₀, hl₀_good, hl₀_ne⟩ := hex
          have hzero (l : I) (hne : l ≠ l₀) : finiteEmissionOperations E O g Ω δ k l i = 0 := by
            by_contra hne0
            have he1 := finite_emission_entry_energy E O g Ω δ k hne0
            have he2 := finite_emission_entry_energy E O g Ω δ k hl₀_ne
            exact hne (hsimple l₀ hl₀_good l (by linarith))
          have hq_eq : (∑ f' : BohrRadiation E n, ∑ j : I,
              Complex.normSq (retainedEmissionSequence E O g Ω δ (n + 1)
                (k, bohrRadiationChart E n (f', j)) i) *
                Φ (Fin.cons (k.map Subtype.val) (fun m => (f' m).map Subtype.val))) =
              Complex.normSq (finiteEmissionOperations E O g Ω δ k l₀ i) *
                (∑ f' : BohrRadiation E n, ∑ j : I,
                  Complex.normSq (retainedEmissionSequence E O g Ω δ n
                    (bohrRadiationChart E n (f', j)) l₀) *
                    Φ (Fin.cons (k.map Subtype.val) (fun m => (f' m).map Subtype.val))) := by
            simp_rw [retained_bohr_record_prefix]
            have hent (f' : BohrRadiation E n) (j : I) :
                Complex.normSq (∑ l : I, retainedEmissionSequence E O g Ω δ n
                    (bohrRadiationChart E n (f', j)) l *
                  finiteEmissionOperations E O g Ω δ k l i) =
                Complex.normSq (finiteEmissionOperations E O g Ω δ k l₀ i) *
                  Complex.normSq (retainedEmissionSequence E O g Ω δ n
                    (bohrRadiationChart E n (f', j)) l₀) := by
              rw [Finset.sum_eq_single l₀, Complex.normSq_mul, mul_comm]
              · intro l _ hne; rw [hzero l hne, mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [hent, mul_assoc, ← Finset.mul_sum]
          have hg_eq : (∑ l : I, if l ∉ bad then
                Complex.normSq (finiteEmissionOperations E O g Ω δ k l i) *
                  (∑ path' : Fin (n + 1) → I,
                    (if path' 0 = l ∧ ∀ m : Fin (n + 1), path' m ∉ bad then
                      ∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)
                    else 0) * Φ (Fin.cons (k.map Subtype.val) (bohrPathFreqRecord E path')))
              else 0) =
              Complex.normSq (finiteEmissionOperations E O g Ω δ k l₀ i) *
                (∑ path' : Fin (n + 1) → I,
                  (if path' 0 = l₀ ∧ ∀ m : Fin (n + 1), path' m ∉ bad then
                    ∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)
                  else 0) * Φ (Fin.cons (k.map Subtype.val) (bohrPathFreqRecord E path'))) := by
            rw [Finset.sum_eq_single l₀]
            · simp [hl₀_good]
            · intro l _ hne; by_cases hl : l ∉ bad <;> simp [hl, hzero l hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hrhs_eq : (∑ l : I, Complex.normSq (finiteEmissionOperations E O g Ω δ k l i) *
              (if l ∉ bad then 1 - goodMass l else 1)) =
              Complex.normSq (finiteEmissionOperations E O g Ω δ k l₀ i) * (1 - goodMass l₀) := by
            rw [Finset.sum_eq_single l₀]
            · simp [hl₀_good]
            · intro l _ hne; rw [hzero l hne, Complex.normSq_zero, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hq_eq, hg_eq, hrhs_eq, ← mul_sub, abs_mul,
            abs_of_nonneg (Complex.normSq_nonneg _)]
          have hih := ih l₀ (fun r => Φ (Fin.cons (k.map Subtype.val) r)) (fun r => hΦ _)
          calc Complex.normSq (finiteEmissionOperations E O g Ω δ k l₀ i) *
                  |(∑ f' : BohrRadiation E n, ∑ j : I,
                      Complex.normSq (retainedEmissionSequence E O g Ω δ n
                        (bohrRadiationChart E n (f', j)) l₀) *
                        Φ (Fin.cons (k.map Subtype.val) (fun m => (f' m).map Subtype.val))) -
                    (∑ path' : Fin (n + 1) → I,
                      (if path' 0 = l₀ ∧ ∀ m : Fin (n + 1), path' m ∉ bad then
                        ∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)
                      else 0) * Φ (Fin.cons (k.map Subtype.val) (bohrPathFreqRecord E path')))|
              ≤ Complex.normSq (finiteEmissionOperations E O g Ω δ k l₀ i) *
                  (F * (1 - goodMass l₀)) :=
                mul_le_mul_of_nonneg_left hih (Complex.normSq_nonneg _)
            _ = _ := by ring
        · -- Subcase 2b: k maps |i⟩ entirely into `bad`
          push_neg at hex
          have hg0 : (∑ l : I, if l ∉ bad then
                Complex.normSq (finiteEmissionOperations E O g Ω δ k l i) *
                  (∑ path' : Fin (n + 1) → I,
                    (if path' 0 = l ∧ ∀ m : Fin (n + 1), path' m ∉ bad then
                      ∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)
                    else 0) * Φ (Fin.cons (k.map Subtype.val) (bohrPathFreqRecord E path')))
              else 0) = 0 :=
            Finset.sum_eq_zero fun l _ => by
              by_cases hl : l ∉ bad
              · rw [if_pos hl, hex l hl, Complex.normSq_zero, zero_mul]
              · rw [if_neg hl]
          have hrhs_eq : (∑ l : I, Complex.normSq (finiteEmissionOperations E O g Ω δ k l i) *
              (if l ∉ bad then 1 - goodMass l else 1)) =
              ∑ l : I, Complex.normSq (finiteEmissionOperations E O g Ω δ k l i) :=
            Finset.sum_congr rfl fun l _ => by
              by_cases hl : l ∉ bad
              · rw [if_pos hl, hex l hl, Complex.normSq_zero, zero_mul]
              · rw [if_neg hl, mul_one]
          rw [hg0, sub_zero, hrhs_eq]
          let v : I → ℂ := fun l => finiteEmissionOperations E O g Ω δ k l i
          have hiso := isometry_mulVec_normSq_sum (retained_emission_sequence_isometry E O g Ω hδ n) v
          have hnorm_sum : ∑ f' : BohrRadiation E n, ∑ j : I,
              Complex.normSq (retainedEmissionSequence E O g Ω δ (n + 1)
                (k, bohrRadiationChart E n (f', j)) i) =
              ∑ l : I, Complex.normSq (finiteEmissionOperations E O g Ω δ k l i) := by
            simp_rw [retained_bohr_record_prefix]
            rw [← Fintype.sum_prod_type', Fintype.sum_equiv (bohrRadiationChart E n) _
              (fun p => Complex.normSq (∑ l : I, retainedEmissionSequence E O g Ω δ n p l * v l))
              (fun _ => rfl)]
            simpa only [Matrix.mulVec, dotProduct] using hiso
          calc |∑ f' : BohrRadiation E n, ∑ j : I,
                  Complex.normSq (retainedEmissionSequence E O g Ω δ (n + 1)
                    (k, bohrRadiationChart E n (f', j)) i) *
                    Φ (Fin.cons (k.map Subtype.val) (fun m => (f' m).map Subtype.val))|
              ≤ ∑ f' : BohrRadiation E n, ∑ j : I,
                  |Complex.normSq (retainedEmissionSequence E O g Ω δ (n + 1)
                    (k, bohrRadiationChart E n (f', j)) i) *
                    Φ (Fin.cons (k.map Subtype.val) (fun m => (f' m).map Subtype.val))| :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
            _ ≤ ∑ f' : BohrRadiation E n, ∑ j : I,
                  Complex.normSq (retainedEmissionSequence E O g Ω δ (n + 1)
                    (k, bohrRadiationChart E n (f', j)) i) * F :=
                Finset.sum_le_sum fun f' _ => Finset.sum_le_sum fun j _ => by
                  rw [abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
                  exact mul_le_mul_of_nonneg_left (hΦ _) (Complex.normSq_nonneg _)
            _ = F * ∑ l : I, Complex.normSq (finiteEmissionOperations E O g Ω δ k l i) := by
                simp_rw [← Finset.sum_mul]; rw [hnorm_sum, mul_comm]
      -- Step C: sum hk_bound over k and collapse to F * (1 - goodMass (n+1) i)
      have hmass_split : (∑ path : Fin (n + 2) → I,
          if path 0 = i ∧ ∀ m : Fin (n + 2), path m ∉ bad then
            ∏ m : Fin (n + 1), bohrTickPopulation E O g Ω δ (path m.castSucc) (path m.succ)
          else 0) =
          ∑ l : I, if l ∉ bad then bohrTickPopulation E O g Ω δ i l * goodMass l else 0 := by
        have h1 := hgood_split (fun _ => (1 : ℝ))
        simp only [mul_one] at h1
        rw [h1, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro l _
        by_cases hl : l ∉ bad
        · simp only [if_pos hl, ← Finset.sum_mul]
          have hs1 := bohr_single_tick_record_step E O (g := g) hΩ hδ (hsimple i hi) l (fun _ => (1 : ℝ))
          simp only [mul_one] at hs1
          rw [hs1]
        · simp [hl]
      calc |∑ k : Option (EmissionFrequency E),
              ((∑ f' : BohrRadiation E n, ∑ j : I,
                  Complex.normSq (retainedEmissionSequence E O g Ω δ (n + 1)
                    (k, bohrRadiationChart E n (f', j)) i) *
                    Φ (Fin.cons (k.map Subtype.val) (fun m => (f' m).map Subtype.val))) -
                (∑ l : I, if l ∉ bad then
                  Complex.normSq (finiteEmissionOperations E O g Ω δ k l i) *
                    (∑ path' : Fin (n + 1) → I,
                      (if path' 0 = l ∧ ∀ m : Fin (n + 1), path' m ∉ bad then
                        ∏ m : Fin n, bohrTickPopulation E O g Ω δ (path' m.castSucc) (path' m.succ)
                      else 0) * Φ (Fin.cons (k.map Subtype.val) (bohrPathFreqRecord E path')))
                else 0))|
          ≤ ∑ k : Option (EmissionFrequency E),
              F * ∑ l : I, Complex.normSq (finiteEmissionOperations E O g Ω δ k l i) *
                (if l ∉ bad then 1 - goodMass l else 1) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hk_bound k)
        _ = F * ∑ l : I, (∑ k : Option (EmissionFrequency E),
              Complex.normSq (finiteEmissionOperations E O g Ω δ k l i)) *
              (if l ∉ bad then 1 - goodMass l else 1) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; exact Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
        _ = F * ∑ l : I, bohrTickPopulation E O g Ω δ i l *
              (if l ∉ bad then 1 - goodMass l else 1) := by
            congr 1; apply Finset.sum_congr rfl; intro l _; congr 1
            have hs1 := bohr_single_tick_record_step E O (g := g) hΩ hδ (hsimple i hi) l (fun _ => (1 : ℝ))
            simp only [mul_one] at hs1; exact hs1
        _ = F * (1 - ∑ l : I, if l ∉ bad then bohrTickPopulation E O g Ω δ i l * goodMass l else 0) := by
            congr 1
            have hrow := bohrTickPopulation_row_sum E O g hΩ δ i
            have hsub : (∑ l : I, bohrTickPopulation E O g Ω δ i l *
                (if l ∉ bad then 1 - goodMass l else 1)) =
                (∑ l : I, bohrTickPopulation E O g Ω δ i l) -
                (∑ l : I, if l ∉ bad then bohrTickPopulation E O g Ω δ i l * goodMass l else 0) := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro l _
              by_cases hl : l ∉ bad <;> simp [hl, mul_sub]
            rw [hsub, hrow]
        _ = _ := by rw [hmass_split]

/-- Exact stopped quantum-to-classical Born emission-record comparison for an arbitrary
spectrum `E` with a (possibly degenerate) bad/clipped block `bad : Finset I`: assuming only
that every level outside `bad` is simple in `E`, the literal retained quantum expectation
differs from the good-path classical expectation avoiding `bad` by at most `F` times the
first-visit mass `bohrFirstVisitWeight E O g Ω δ bad prior N`. No global injectivity of `E`
is required, so hard-clipped sources with degenerate endpoint blocks are covered directly
(`app_g.tex:201-216`). -/
theorem bohr_quantum_vs_good_path_record_bound {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) {g Ω δ F : ℝ} (hΩ : 0 < Ω) (hδ : 0 ≤ δ) (hF : 0 ≤ F)
    (bad : Finset I) (hsimple : ∀ i ∉ bad, ∀ l, E l = E i → l = i)
    (prior : I → ℝ) (hprior_nn : ∀ i, 0 ≤ prior i) (N : ℕ)
    (Φ : (Fin N → Option ℝ) → ℝ) (hΦ : ∀ r, |Φ r| ≤ F) :
    |bohrQuantumRecordExpectation E O g Ω δ prior N Φ -
      bohrGoodPathRecordExpectation E O g Ω δ bad prior N Φ| ≤
      F * bohrFirstVisitWeight E O g Ω δ bad prior N := by
  have hQ_rearr : bohrQuantumRecordExpectation E O g Ω δ prior N Φ =
      ∑ i : I, prior i * (∑ f : BohrRadiation E N, ∑ j : I,
        Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N (f, j)) i) *
          Φ (fun m => (f m).map Subtype.val)) := by
    unfold bohrQuantumRecordExpectation
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext f; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun f _ =>
      Finset.sum_congr rfl fun j _ => by ring
  have hG_rearr (ψ : (Fin N → Option ℝ) → ℝ) :
      bohrGoodPathRecordExpectation E O g Ω δ bad prior N ψ =
      ∑ i : I, prior i * (∑ path : Fin (N + 1) → I,
        (if path 0 = i ∧ ∀ m : Fin (N + 1), path m ∉ bad then
          ∏ m : Fin N, bohrTickPopulation E O g Ω δ (path m.castSucc) (path m.succ)
        else 0) * ψ (bohrPathFreqRecord E path)) := by
    unfold bohrGoodPathRecordExpectation bohrPathLaw
    symm
    calc ∑ i : I, prior i * (∑ path : Fin (N + 1) → I,
            (if path 0 = i ∧ ∀ m : Fin (N + 1), path m ∉ bad then
              ∏ m : Fin N, bohrTickPopulation E O g Ω δ (path m.castSucc) (path m.succ)
            else 0) * ψ (bohrPathFreqRecord E path))
        = ∑ path : Fin (N + 1) → I, ∑ i : I,
            if path 0 = i ∧ ∀ m : Fin (N + 1), path m ∉ bad then
              prior i * (∏ m : Fin N, bohrTickPopulation E O g Ω δ (path m.castSucc) (path m.succ)) *
                ψ (bohrPathFreqRecord E path)
            else 0 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun path _ => Finset.sum_congr rfl fun i _ => by
            split_ifs <;> ring
      _ = _ := by
          apply Finset.sum_congr rfl; intro path _
          rw [Finset.sum_eq_single (path 0)]
          · by_cases hp : ∀ m : Fin (N + 1), path m ∉ bad <;> simp [hp]
          · intro i _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
  have hgood_sum : ∑ i : I, prior i * (∑ path : Fin (N + 1) → I,
        if path 0 = i ∧ ∀ m : Fin (N + 1), path m ∉ bad then
          ∏ m : Fin N, bohrTickPopulation E O g Ω δ (path m.castSucc) (path m.succ)
        else 0) =
      ∑ j : I, bohrBeforeFirstVisit E O g Ω δ bad prior N j := by
    have h1 := hG_rearr (fun _ => (1 : ℝ))
    simp only [mul_one] at h1
    rw [← h1]
    unfold bohrGoodPathRecordExpectation
    simp only [mul_one]
    simp_rw [← bohrPathLaw_admit_sum_eq_before_first_visit E O g Ω δ bad prior N]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro path _
    rw [Finset.sum_eq_single (path (Fin.last N))]
    · by_cases hp : ∀ m : Fin (N + 1), path m ∉ bad <;> simp [hp]
    · intro j _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcons := bohr_before_first_visit_conservation E O g hΩ δ bad prior N
  rw [hQ_rearr, hG_rearr Φ, ← Finset.sum_sub_distrib]
  calc |∑ i : I, (prior i * (∑ f : BohrRadiation E N, ∑ j : I,
            Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N (f, j)) i) *
              Φ (fun m => (f m).map Subtype.val)) -
          prior i * (∑ path : Fin (N + 1) → I,
            (if path 0 = i ∧ ∀ m : Fin (N + 1), path m ∉ bad then
              ∏ m : Fin N, bohrTickPopulation E O g Ω δ (path m.castSucc) (path m.succ)
            else 0) * Φ (bohrPathFreqRecord E path)))|
      ≤ ∑ i : I, prior i *
          (F * (1 - ∑ path : Fin (N + 1) → I,
            if path 0 = i ∧ ∀ m : Fin (N + 1), path m ∉ bad then
              ∏ m : Fin N, bohrTickPopulation E O g Ω δ (path m.castSucc) (path m.succ)
            else 0)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (hprior_nn i)]
        exact mul_le_mul_of_nonneg_left
          (bohr_quantum_vs_good_path_single_init E O hΩ hδ hF bad hsimple N i Φ hΦ) (hprior_nn i)
    _ = F * ((∑ i : I, prior i) - ∑ i : I, prior i * (∑ path : Fin (N + 1) → I,
          if path 0 = i ∧ ∀ m : Fin (N + 1), path m ∉ bad then
            ∏ m : Fin N, bohrTickPopulation E O g Ω δ (path m.castSucc) (path m.succ)
          else 0)) := by
        have hr (i : I) : prior i * (F * (1 - ∑ path : Fin (N + 1) → I,
              if path 0 = i ∧ ∀ m : Fin (N + 1), path m ∉ bad then
                ∏ m : Fin N, bohrTickPopulation E O g Ω δ (path m.castSucc) (path m.succ)
              else 0)) =
            F * (prior i - prior i * ∑ path : Fin (N + 1) → I,
              if path 0 = i ∧ ∀ m : Fin (N + 1), path m ∉ bad then
                ∏ m : Fin N, bohrTickPopulation E O g Ω δ (path m.castSucc) (path m.succ)
              else 0) := by ring
        simp_rw [hr, ← Finset.mul_sum, Finset.sum_sub_distrib]
    _ = F * bohrFirstVisitWeight E O g Ω δ bad prior N := by
        rw [hgood_sum]; congr 1; linarith

/-- Expected number of actual emissions (`path m.succ ≠ path m.castSucc`) under `bohrPathLaw`
is at most `(N : ℝ) * δ * (g ^ 2 * ‖O‖ ^ 2)`, completely independent of the tick size `δ` at
fixed horizon `T ≥ N * δ` (surviving the ordered continuous-clock limit `δ → 0`). -/
theorem bohr_expected_jumps_le {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ) {Ω δ : ℝ} (hΩ : 0 < Ω) (hδ : 0 ≤ δ)
    (prior : I → ℝ) (hprior_nn : ∀ i, 0 ≤ prior i) (hprior_sum : ∑ i, prior i = 1) (N : ℕ) :
    ∑ path : Fin (N + 1) → I,
      bohrPathLaw E O g Ω δ prior N path *
        ((Finset.univ.filter (fun m : Fin N => path m.succ ≠ path m.castSucc)).card : ℝ) ≤
      (N : ℝ) * δ * (g ^ 2 * ‖O‖ ^ 2) := by
  induction N with
  | zero =>
    simp
  | succ k ih =>
    let e : (Fin (k + 1) → I) × I ≃ (Fin (k + 2) → I) :=
      { toFun := fun ⟨p, x⟩ => Fin.snoc p x
        invFun := fun q => (Fin.init q, q (Fin.last (k + 1)))
        left_inv := fun ⟨p, x⟩ => Prod.ext (by simp) (by simp)
        right_inv := fun q => Fin.snoc_init_self q }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hsplit_law (p : Fin (k + 1) → I) (x : I) :
        bohrPathLaw E O g Ω δ prior (k + 1) (e (p, x)) =
          bohrPathLaw E O g Ω δ prior k p * bohrTickPopulation E O g Ω δ (p (Fin.last k)) x := by
      unfold bohrPathLaw
      rw [Fin.prod_univ_castSucc, mul_assoc]
      have h0 : e (p, x) 0 = p 0 := by simp [e]
      rw [h0]; congr 1; congr 1
      · apply Finset.prod_congr rfl; intro m _
        have h1 : e (p, x) m.castSucc.castSucc = p m.castSucc := by simp [e]
        have h2 : e (p, x) m.castSucc.succ = p m.succ := by
          rw [Fin.succ_castSucc]; simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc]
        rw [h1, h2]
      · have h1 : e (p, x) (Fin.last k).castSucc = p (Fin.last k) := by simp [e]
        have h2 : e (p, x) (Fin.last k).succ = x := by simp [e]
        rw [h1, h2]
    have hsplit_card (p : Fin (k + 1) → I) (x : I) :
        ((Finset.univ.filter (fun m : Fin (k + 1) => e (p, x) m.succ ≠ e (p, x) m.castSucc)).card : ℝ) =
          ((Finset.univ.filter (fun m : Fin k => p m.succ ≠ p m.castSucc)).card : ℝ) +
            if x ≠ p (Fin.last k) then 1 else 0 := by
      have hcard_eq : ∀ {n : ℕ} (P : Fin n → Prop) [DecidablePred P],
          ((Finset.univ.filter P).card : ℝ) = ∑ m : Fin n, if P m then (1 : ℝ) else 0 := by
        intro n P _; simp [Finset.sum_boole]
      rw [hcard_eq, hcard_eq, Fin.sum_univ_castSucc]
      congr 1
      · apply Finset.sum_congr rfl; intro m _
        have h1 : e (p, x) m.castSucc.castSucc = p m.castSucc := by simp [e]
        have h2 : e (p, x) m.castSucc.succ = p m.succ := by
          rw [Fin.succ_castSucc]; simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc]
        rw [h1, h2]
      · have h1 : e (p, x) (Fin.last k).castSucc = p (Fin.last k) := by simp [e]
        have h2 : e (p, x) (Fin.last k).succ = x := by simp [e]
        rw [h1, h2]
    have hjump_prob (i : I) :
        (∑ x : I, bohrTickPopulation E O g Ω δ i x * (if x ≠ i then (1 : ℝ) else 0)) ≤
          δ * (g ^ 2 * ‖O‖ ^ 2) := by
      have hsum : (∑ x : I, bohrTickPopulation E O g Ω δ i x * (if x ≠ i then (1 : ℝ) else 0)) =
          1 - Real.exp (-δ * bohrSimpleRate E O g Ω i) := by
        have hrow := bohrTickPopulation_row_sum E O g hΩ δ i
        have hdiag := bohrTickPopulation_diag_eq E O g (Ω := Ω) δ i
        have hsplit : (∑ x : I, bohrTickPopulation E O g Ω δ i x) =
            bohrTickPopulation E O g Ω δ i i +
            ∑ x : I, bohrTickPopulation E O g Ω δ i x * (if x ≠ i then (1 : ℝ) else 0) := by
          have h1 : (∑ x : I, bohrTickPopulation E O g Ω δ i x * (if x = i then (1 : ℝ) else 0)) =
              bohrTickPopulation E O g Ω δ i i := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro x _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [← h1, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro x _
          by_cases hxi : x = i <;> simp [hxi]
        linarith
      rw [hsum]
      have hexp : 1 - Real.exp (-δ * bohrSimpleRate E O g Ω i) ≤ δ * bohrSimpleRate E O g Ω i := by
        have h := Real.add_one_le_exp (-(δ * bohrSimpleRate E O g Ω i))
        rw [← neg_mul] at h; linarith
      exact hexp.trans (mul_le_mul_of_nonneg_left (bohr_rate_row_operator_bound E O g hΩ i) hδ)
    have hlaw_nn (p : Fin (k + 1) → I) : 0 ≤ bohrPathLaw E O g Ω δ prior k p :=
      mul_nonneg (hprior_nn (p 0))
        (Finset.prod_nonneg fun _ _ => bohrTickPopulation_nonneg E O g hΩ hδ _ _)
    simp_rw [hsplit_law, hsplit_card, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ p : Fin (k + 1) → I, ∑ x : I,
        bohrPathLaw E O g Ω δ prior k p * bohrTickPopulation E O g Ω δ (p (Fin.last k)) x *
          ((Finset.univ.filter (fun m : Fin k => p m.succ ≠ p m.castSucc)).card : ℝ)) =
        ∑ p : Fin (k + 1) → I, bohrPathLaw E O g Ω δ prior k p *
          ((Finset.univ.filter (fun m : Fin k => p m.succ ≠ p m.castSucc)).card : ℝ) := by
      apply Finset.sum_congr rfl; intro p _
      have hr : ∀ x : I, bohrPathLaw E O g Ω δ prior k p *
            bohrTickPopulation E O g Ω δ (p (Fin.last k)) x *
            ((Finset.univ.filter (fun m : Fin k => p m.succ ≠ p m.castSucc)).card : ℝ) =
          bohrTickPopulation E O g Ω δ (p (Fin.last k)) x *
            (bohrPathLaw E O g Ω δ prior k p *
              ((Finset.univ.filter (fun m : Fin k => p m.succ ≠ p m.castSucc)).card : ℝ)) := by
        intro x; ring
      simp_rw [hr, ← Finset.sum_mul, bohrTickPopulation_row_sum E O g hΩ δ, one_mul]
    have h2 : (∑ p : Fin (k + 1) → I, ∑ x : I,
        bohrPathLaw E O g Ω δ prior k p * bohrTickPopulation E O g Ω δ (p (Fin.last k)) x *
          (if x ≠ p (Fin.last k) then (1 : ℝ) else 0)) ≤ δ * (g ^ 2 * ‖O‖ ^ 2) := by
      calc ∑ p : Fin (k + 1) → I, ∑ x : I,
              bohrPathLaw E O g Ω δ prior k p * bohrTickPopulation E O g Ω δ (p (Fin.last k)) x *
                (if x ≠ p (Fin.last k) then (1 : ℝ) else 0)
          = ∑ p : Fin (k + 1) → I, bohrPathLaw E O g Ω δ prior k p *
              ∑ x : I, bohrTickPopulation E O g Ω δ (p (Fin.last k)) x *
                (if x ≠ p (Fin.last k) then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl; intro p _
            simp_rw [mul_assoc, ← Finset.mul_sum]
        _ ≤ ∑ p : Fin (k + 1) → I, bohrPathLaw E O g Ω δ prior k p * (δ * (g ^ 2 * ‖O‖ ^ 2)) :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hjump_prob _) (hlaw_nn p)
        _ = δ * (g ^ 2 * ‖O‖ ^ 2) := by
            rw [← Finset.sum_mul, bohrPathLaw_sum E O g hΩ δ prior k, hprior_sum, one_mul]
    rw [h1]
    calc (∑ p : Fin (k + 1) → I, bohrPathLaw E O g Ω δ prior k p *
            ((Finset.univ.filter (fun m : Fin k => p m.succ ≠ p m.castSucc)).card : ℝ)) +
          (∑ p : Fin (k + 1) → I, ∑ x : I,
            bohrPathLaw E O g Ω δ prior k p * bohrTickPopulation E O g Ω δ (p (Fin.last k)) x *
              (if x ≠ p (Fin.last k) then (1 : ℝ) else 0))
        ≤ (k : ℝ) * δ * (g ^ 2 * ‖O‖ ^ 2) + δ * (g ^ 2 * ‖O‖ ^ 2) := add_le_add ih h2
      _ = ((k + 1 : ℕ) : ℝ) * δ * (g ^ 2 * ‖O‖ ^ 2) := by push_cast; ring

/-- Instantiation of the manuscript's declared thermal and positive-mass-conditioned priors
(`app_g.tex:194,211-212`): for any nonnegative spectrum `E : Fin D → ℝ` (`D ≥ 2`), inverse
temperature `β ≥ 0`, normalized partition-function floor `(∑ i, exp (-β E i)) / D ≥ z_min > 0`,
and positive-energy subset weight `p_pos > 0`, both the thermal prior and its conditioning on
positive energy levels satisfy `0 ≤ prior i ≤ P` and `∑ i, prior i = 1` with `P = 1/(D z_min)`
and `P = 1/(D z_min p_pos)` respectively. -/
theorem bohr_thermal_and_positive_mass_prior_bound {D : ℕ} (hD : 2 ≤ D)
    (E : Fin D → ℝ) (hE_nn : ∀ i, 0 ≤ E i) {β z_min p_pos : ℝ}
    (hβ : 0 ≤ β) (hz : 0 < z_min) (hp : 0 < p_pos)
    (hZ : (∑ i : Fin D, Real.exp (-(β * E i))) / (D : ℝ) ≥ z_min)
    (hpos_mass : ∑ i ∈ Finset.univ.filter (fun i : Fin D => 0 < E i),
        Real.exp (-(β * E i)) / (∑ j : Fin D, Real.exp (-(β * E j))) ≥ p_pos) :
    let Z := ∑ i : Fin D, Real.exp (-(β * E i))
    let prior_th : Fin D → ℝ := fun i => Real.exp (-(β * E i)) / Z
    let Z_pos := ∑ i ∈ Finset.univ.filter (fun i : Fin D => 0 < E i), Real.exp (-(β * E i))
    let prior_pos : Fin D → ℝ := fun i => if 0 < E i then Real.exp (-(β * E i)) / Z_pos else 0
    (∀ i, 0 ≤ prior_th i ∧ prior_th i ≤ 1 / ((D : ℝ) * z_min)) ∧ (∑ i, prior_th i = 1) ∧
    (∀ i, 0 ≤ prior_pos i ∧ prior_pos i ≤ 1 / ((D : ℝ) * z_min * p_pos)) ∧ (∑ i, prior_pos i = 1) := by
  dsimp only
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  let Z := ∑ i : Fin D, Real.exp (-(β * E i))
  have hZ_ge : (D : ℝ) * z_min ≤ Z := by
    have := (le_div_iff₀ hDpos).mp hZ
    linarith
  have hZ_pos : 0 < Z := lt_of_lt_of_le (mul_pos hDpos hz) hZ_ge
  let S_pos := Finset.univ.filter (fun i : Fin D => 0 < E i)
  let Z_pos := ∑ i ∈ S_pos, Real.exp (-(β * E i))
  have hZpos_ge : p_pos * Z ≤ Z_pos := by
    have hdiv : ∑ i ∈ S_pos, Real.exp (-(β * E i)) / Z = Z_pos / Z := by
      rw [← Finset.sum_div]
    rw [hdiv] at hpos_mass
    exact (le_div_iff₀ hZ_pos).mp hpos_mass
  have hZpos_ge2 : (D : ℝ) * z_min * p_pos ≤ Z_pos := by
    calc (D : ℝ) * z_min * p_pos = p_pos * ((D : ℝ) * z_min) := by ring
      _ ≤ p_pos * Z := mul_le_mul_of_nonneg_left hZ_ge hp.le
      _ ≤ Z_pos := hZpos_ge
  have hZpos_pos : 0 < Z_pos := lt_of_lt_of_le (by positivity) hZpos_ge2
  have hexp_le1 (i : Fin D) : Real.exp (-(β * E i)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ (hE_nn i)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨div_nonneg (Real.exp_pos _).le hZ_pos.le, ?_⟩
    calc Real.exp (-(β * E i)) / Z
        ≤ 1 / Z := div_le_div_of_nonneg_right (hexp_le1 i) hZ_pos.le
      _ ≤ 1 / ((D : ℝ) * z_min) := one_div_le_one_div_of_le (mul_pos hDpos hz) hZ_ge
  · rw [← Finset.sum_div, div_self hZ_pos.ne']
  · intro i
    by_cases hi : 0 < E i
    · rw [if_pos hi]
      refine ⟨div_nonneg (Real.exp_pos _).le hZpos_pos.le, ?_⟩
      calc Real.exp (-(β * E i)) / Z_pos
          ≤ 1 / Z_pos := div_le_div_of_nonneg_right (hexp_le1 i) hZpos_pos.le
        _ ≤ 1 / ((D : ℝ) * z_min * p_pos) := one_div_le_one_div_of_le (by positivity) hZpos_ge2
    · rw [if_neg hi]; exact ⟨le_rfl, by positivity⟩
  · rw [← Finset.sum_filter, ← Finset.sum_div, div_self hZpos_pos.ne']

/-- Exact fixed-horizon bounded quantum Born emission-record agreement between DARK and
ORIGINAL (`app_o.tex:1382-1383`, `app_g.tex:201-216,372-374`), allowing arbitrary degenerate
original clipping blocks `bad_clip : Finset (Fin D)`: only levels outside `bad_clip` need
be simple in `E`. Carrying `bad_tot = bad_clip ∪ {0, 1}`, both quantum expectations agree
with their stopped good-path expectations up to `F * bohrFirstVisitWeight`, yielding the
explicit bound `3 * F * |bad_tot| * P * (1 + C T e^{T C})`. -/
theorem dark_orig_quantum_record_bound {D : ℕ} (_hD : 2 ≤ D)
    (E : Fin D → ℝ) (O : Matrix (Fin D) (Fin D) ℂ) (g : ℝ)
    {Ω δ P T F : ℝ} (hΩ : 0 < Ω) (hδ : 0 ≤ δ) (hP : 0 ≤ P) (hF : 0 ≤ F)
    (bad_clip : Finset (Fin D))
    (hE_pos : ∀ i : Fin D, i ∉ bad_clip → 2 ≤ i.val → 0 < E i)
    (hE_simple : ∀ i ∉ bad_clip, ∀ l, E l = E i → l = i)
    (prior : Fin D → ℝ) (hprior : ∀ i, 0 ≤ prior i ∧ prior i ≤ P)
    (hprior_sum : ∑ i, prior i = 1)
    (N : ℕ) (hT : (N : ℝ) * δ ≤ T)
    (Φ : (Fin N → Option ℝ) → ℝ) (hΦ : ∀ r, |Φ r| ≤ F) :
    let bad_tot := bad_clip ∪ univ.filter (fun i : Fin D => i.val < 2)
    let C := g ^ 2 * ‖O‖ ^ 2
    |bohrQuantumRecordExpectation (darkBohrEnergy E) (darkBohrCoupling O) g Ω δ prior N Φ -
      bohrQuantumRecordExpectation E O g Ω δ prior N Φ| ≤
      3 * F * (bad_tot.card : ℝ) * P * (1 + C * T * Real.exp (T * C)) := by
  dsimp only
  let bad_tot : Finset (Fin D) := bad_clip ∪ univ.filter (fun i : Fin D => i.val < 2)
  let Ed := darkBohrEnergy E
  let Od := darkBohrCoupling O
  have hsimple_orig : ∀ i ∉ bad_tot, ∀ l, E l = E i → l = i := fun i hi l he =>
    hE_simple i (fun hc => hi (Finset.mem_union_left _ hc)) l he
  have hsimple_dark : ∀ i ∉ bad_tot, ∀ l, Ed l = Ed i → l = i := by
    intro i hi l he
    have hi_clip : i ∉ bad_clip := fun hc => hi (Finset.mem_union_left _ hc)
    have hi2 : 2 ≤ i.val := Nat.le_of_not_lt fun hlt =>
      hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    have hEi : Ed i = E i := by simp [Ed, darkBohrEnergy, not_lt.mpr hi2]
    by_cases hl : l.val < 2
    · have hEl : Ed l = 0 := by simp [Ed, darkBohrEnergy, hl]
      linarith [hE_pos i hi_clip hi2]
    · have hEl : Ed l = E l := by simp [Ed, darkBohrEnergy, hl]
      exact hE_simple i hi_clip l (by linarith)
  have hq_orig := bohr_quantum_vs_good_path_record_bound E O (g := g) hΩ hδ hF bad_tot hsimple_orig
    prior (fun i => (hprior i).1) N Φ hΦ
  have hq_dark := bohr_quantum_vs_good_path_record_bound Ed Od (g := g) hΩ hδ hF bad_tot hsimple_dark
    prior (fun i => (hprior i).1) N Φ hΦ
  -- On paths avoiding bad_tot, P_orig ≤ P_dark and frequency records agree identically
  have hpop_dom (i j : Fin D) (hi : i ∉ bad_tot) (hj : j ∉ bad_tot) :
      bohrTickPopulation E O g Ω δ i j ≤ bohrTickPopulation Ed Od g Ω δ i j := by
    have hi2 : ¬ i.val < 2 := fun h => hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hj2 : ¬ j.val < 2 := fun h => hj (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have htr_eq : bohrSimpleTransitionRate Ed Od g Ω i j = bohrSimpleTransitionRate E O g Ω i j := by
      simp [bohrSimpleTransitionRate, Ed, Od, darkBohrEnergy, darkBohrCoupling, hi2, hj2]
    have hr_le : bohrSimpleRate Ed Od g Ω i ≤ bohrSimpleRate E O g Ω i := by
      rw [bohr_simple_rate_eq_transition_sum Ed Od hΩ, bohr_simple_rate_eq_transition_sum E O hΩ]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : k.val < 2
      · have h0 : Od k i = 0 := by simp [Od, darkBohrCoupling, hk]
        simp only [bohrSimpleTransitionRate, h0, Complex.normSq_zero, mul_zero]
        unfold emissionBath
        have hm : 0 ≤ max (E i - E k) 0 := le_max_right _ _
        exact mul_nonneg (mul_nonneg (sq_nonneg g) (div_nonneg hm (add_nonneg hΩ.le hm)))
          (Complex.normSq_nonneg _)
      · simp [bohrSimpleTransitionRate, Ed, Od, darkBohrEnergy, darkBohrCoupling, hi2, hk]
    have hrd_nn : 0 ≤ bohrSimpleRate Ed Od g Ω i :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have htr_nn : 0 ≤ bohrSimpleTransitionRate E O g Ω i j := by
      unfold bohrSimpleTransitionRate emissionBath
      have hm : 0 ≤ max (E i - E j) 0 := le_max_right _ _
      exact mul_nonneg (mul_nonneg (sq_nonneg g) (div_nonneg hm (add_nonneg hΩ.le hm)))
        (Complex.normSq_nonneg _)
    unfold bohrTickPopulation
    rw [htr_eq]
    have hF_le : emissionTickFactor δ (bohrSimpleRate E O g Ω i) ≤
        emissionTickFactor δ (bohrSimpleRate Ed Od g Ω i) := by
      by_cases h0 : 0 < bohrSimpleRate Ed Od g Ω i
      · have h1 : 0 < bohrSimpleRate E O g Ω i := lt_of_lt_of_le h0 hr_le
        have hint (r : ℝ) (hr : 0 < r) : emissionTickFactor δ r = ∫ s in (0 : ℝ)..δ, Real.exp (-(r * s)) := by
          rw [emissionTickFactor, if_pos hr]
          have hd (s : ℝ) : HasDerivAt (fun x => -(Real.exp (-(r * x)) / r)) (Real.exp (-(r * s))) s := by
            have h1 := ((hasDerivAt_id s).const_mul r).neg.exp
            have h2 := (h1.div_const r).neg
            convert h2 using 1
            simp only [Pi.neg_apply, id]; field_simp [hr.ne']
          have hc : Continuous (fun s => Real.exp (-(r * s))) := by fun_prop
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable 0 δ)]
          simp [mul_comm, sub_eq_add_neg]; ring
        rw [hint _ h1, hint _ h0]
        exact intervalIntegral.integral_mono_on hδ
          ((by fun_prop : Continuous fun s => Real.exp (-(bohrSimpleRate E O g Ω i * s))).intervalIntegrable 0 δ)
          ((by fun_prop : Continuous fun s => Real.exp (-(bohrSimpleRate Ed Od g Ω i * s))).intervalIntegrable 0 δ)
          fun s hs => Real.exp_le_exp.mpr (by nlinarith [hs.1])
      · have hrd0 : bohrSimpleRate Ed Od g Ω i = 0 := le_antisymm (not_lt.mp h0) hrd_nn
        conv_rhs => rw [hrd0, emissionTickFactor, if_neg (lt_irrefl 0)]
        exact (bohr_tick_factor_bounds hδ (hrd_nn.trans hr_le)).2
    have hexp_le : Real.exp (-δ * bohrSimpleRate E O g Ω i) ≤
        Real.exp (-δ * bohrSimpleRate Ed Od g Ω i) :=
      Real.exp_le_exp.mpr (by nlinarith)
    split_ifs
    · exact add_le_add hexp_le (mul_le_mul_of_nonneg_right hF_le htr_nn)
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hF_le htr_nn)
  have hpath_good (p : Fin (N + 1) → Fin D) (hp : ∀ m, p m ∉ bad_tot) :
      bohrPathLaw E O g Ω δ prior N p ≤ bohrPathLaw Ed Od g Ω δ prior N p ∧
      bohrPathFreqRecord Ed p = bohrPathFreqRecord E p := by
    refine ⟨?_, ?_⟩
    · exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod (fun m _ => bohrTickPopulation_nonneg E O g hΩ hδ _ _)
          (fun m _ => hpop_dom _ _ (hp m.castSucc) (hp m.succ)))
        (hprior (p 0)).1
    · funext m
      have h1 : ¬ (p m.castSucc).val < 2 := fun h =>
        hp m.castSucc (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have h2 : ¬ (p m.succ).val < 2 := fun h =>
        hp m.succ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      simp [bohrPathFreqRecord, Ed, darkBohrEnergy, h1, h2]
  have hgood_sum (E' : Fin D → ℝ) (O' : Matrix (Fin D) (Fin D) ℂ) :
      (∑ p : Fin (N + 1) → Fin D, if ∀ m, p m ∉ bad_tot then bohrPathLaw E' O' g Ω δ prior N p else 0) =
      ∑ j, bohrBeforeFirstVisit E' O' g Ω δ bad_tot prior N j := by
    simp_rw [← bohrPathLaw_admit_sum_eq_before_first_visit E' O' g Ω δ bad_tot prior N]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_eq_single (p (Fin.last N))]
    · by_cases hp : ∀ m, p m ∉ bad_tot <;> simp [hp]
    · intro j _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcons_orig := bohr_before_first_visit_conservation E O g hΩ δ bad_tot prior N
  have hcons_dark := bohr_before_first_visit_conservation Ed Od g hΩ δ bad_tot prior N
  rw [hprior_sum] at hcons_orig hcons_dark
  have hfv_dark_nn : 0 ≤ bohrFirstVisitWeight Ed Od g Ω δ bad_tot prior N := by
    have hbfv : ∀ n i, 0 ≤ bohrBeforeFirstVisit Ed Od g Ω δ bad_tot prior n i := by
      intro n
      induction n with
      | zero => intro i; simp [bohrBeforeFirstVisit]; split_ifs; exact le_rfl; exact (hprior i).1
      | succ m ihm =>
        intro i; simp only [bohrBeforeFirstVisit]; split_ifs
        · exact le_rfl
        · exact Finset.sum_nonneg fun l _ => mul_nonneg (ihm l) (bohrTickPopulation_nonneg Ed Od g hΩ hδ l i)
    unfold bohrFirstVisitWeight
    refine add_nonneg (Finset.sum_nonneg fun i _ => (hprior i).1)
      (Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
        mul_nonneg (hbfv n i) (bohrTickPopulation_nonneg Ed Od g hΩ hδ i j))
  have hgood_diff :
      |bohrGoodPathRecordExpectation Ed Od g Ω δ bad_tot prior N Φ -
        bohrGoodPathRecordExpectation E O g Ω δ bad_tot prior N Φ| ≤
      F * bohrFirstVisitWeight E O g Ω δ bad_tot prior N := by
    unfold bohrGoodPathRecordExpectation
    rw [← Finset.sum_sub_distrib]
    calc |∑ p, ((if ∀ m, p m ∉ bad_tot then bohrPathLaw Ed Od g Ω δ prior N p else 0) * Φ (bohrPathFreqRecord Ed p) -
            (if ∀ m, p m ∉ bad_tot then bohrPathLaw E O g Ω δ prior N p else 0) * Φ (bohrPathFreqRecord E p))|
        ≤ ∑ p, |(if ∀ m, p m ∉ bad_tot then bohrPathLaw Ed Od g Ω δ prior N p else 0) * Φ (bohrPathFreqRecord Ed p) -
            (if ∀ m, p m ∉ bad_tot then bohrPathLaw E O g Ω δ prior N p else 0) * Φ (bohrPathFreqRecord E p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p, ((if ∀ m, p m ∉ bad_tot then bohrPathLaw Ed Od g Ω δ prior N p else 0) -
            (if ∀ m, p m ∉ bad_tot then bohrPathLaw E O g Ω δ prior N p else 0)) * F := by
          refine Finset.sum_le_sum fun p _ => ?_
          by_cases hp : ∀ m, p m ∉ bad_tot
          · obtain ⟨hle, hrec⟩ := hpath_good p hp
            rw [if_pos hp, if_pos hp, hrec, ← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
            exact mul_le_mul_of_nonneg_left (hΦ _) (sub_nonneg.mpr hle)
          · simp [hp]
      _ = ((∑ p, if ∀ m, p m ∉ bad_tot then bohrPathLaw Ed Od g Ω δ prior N p else 0) -
            (∑ p, if ∀ m, p m ∉ bad_tot then bohrPathLaw E O g Ω δ prior N p else 0)) * F := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      _ = (bohrFirstVisitWeight E O g Ω δ bad_tot prior N -
            bohrFirstVisitWeight Ed Od g Ω δ bad_tot prior N) * F := by
          rw [hgood_sum Ed Od, hgood_sum E O]; congr 1; linarith
      _ ≤ bohrFirstVisitWeight E O g Ω δ bad_tot prior N * F :=
          mul_le_mul_of_nonneg_right (by linarith) hF
      _ = F * bohrFirstVisitWeight E O g Ω δ bad_tot prior N := mul_comm _ _
  -- Combine the three triangle steps and apply bohr_first_visit_bound with ‖Od‖ ≤ ‖O‖
  have hfv_orig := bohr_first_visit_bound E O g hΩ.le hδ (by positivity) hP bad_tot prior hprior
    (bohr_rate_column_operator_bound E O g hΩ) N hT
  have hfv_dark_raw := bohr_first_visit_bound Ed Od g hΩ.le hδ (by positivity) hP bad_tot prior hprior
    (bohr_rate_column_operator_bound Ed Od g hΩ) N hT
  have hOd_le : ‖Od‖ ≤ ‖O‖ := darkBohrCoupling_norm_le O
  have hCd_le : g ^ 2 * ‖Od‖ ^ 2 ≤ g ^ 2 * ‖O‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hOd_le 2) (sq_nonneg g)
  have hT_nn : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg N) hδ).trans hT
  have hfv_dark : bohrFirstVisitWeight Ed Od g Ω δ bad_tot prior N ≤
      (bad_tot.card : ℝ) * P * (1 + g ^ 2 * ‖O‖ ^ 2 * T * Real.exp (T * (g ^ 2 * ‖O‖ ^ 2))) := by
    have h1 := mul_le_mul_of_nonneg_right hCd_le hT_nn
    have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hCd_le hT_nn)
    have h3 := mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg (by positivity) hT_nn)
    exact hfv_dark_raw.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have htri :
      |bohrQuantumRecordExpectation Ed Od g Ω δ prior N Φ -
        bohrQuantumRecordExpectation E O g Ω δ prior N Φ| ≤
      |bohrQuantumRecordExpectation Ed Od g Ω δ prior N Φ -
        bohrGoodPathRecordExpectation Ed Od g Ω δ bad_tot prior N Φ| +
      |bohrGoodPathRecordExpectation Ed Od g Ω δ bad_tot prior N Φ -
        bohrGoodPathRecordExpectation E O g Ω δ bad_tot prior N Φ| +
      |bohrQuantumRecordExpectation E O g Ω δ prior N Φ -
        bohrGoodPathRecordExpectation E O g Ω δ bad_tot prior N Φ| := by
    have h1 := abs_sub_le
      (bohrQuantumRecordExpectation Ed Od g Ω δ prior N Φ)
      (bohrGoodPathRecordExpectation Ed Od g Ω δ bad_tot prior N Φ)
      (bohrQuantumRecordExpectation E O g Ω δ prior N Φ)
    have h2 := abs_sub_le
      (bohrGoodPathRecordExpectation Ed Od g Ω δ bad_tot prior N Φ)
      (bohrGoodPathRecordExpectation E O g Ω δ bad_tot prior N Φ)
      (bohrQuantumRecordExpectation E O g Ω δ prior N Φ)
    rw [abs_sub_comm (bohrGoodPathRecordExpectation E O g Ω δ bad_tot prior N Φ)] at h2
    linarith
  calc |bohrQuantumRecordExpectation Ed Od g Ω δ prior N Φ -
        bohrQuantumRecordExpectation E O g Ω δ prior N Φ|
      ≤ F * bohrFirstVisitWeight Ed Od g Ω δ bad_tot prior N +
        F * bohrFirstVisitWeight E O g Ω δ bad_tot prior N +
        F * bohrFirstVisitWeight E O g Ω δ bad_tot prior N :=
        htri.trans (add_le_add (add_le_add hq_dark hgood_diff) hq_orig)
    _ ≤ F * ((bad_tot.card : ℝ) * P * (1 + g ^ 2 * ‖O‖ ^ 2 * T * Real.exp (T * (g ^ 2 * ‖O‖ ^ 2)))) +
        F * ((bad_tot.card : ℝ) * P * (1 + g ^ 2 * ‖O‖ ^ 2 * T * Real.exp (T * (g ^ 2 * ‖O‖ ^ 2)))) +
        F * ((bad_tot.card : ℝ) * P * (1 + g ^ 2 * ‖O‖ ^ 2 * T * Real.exp (T * (g ^ 2 * ‖O‖ ^ 2)))) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hfv_dark hF)
          (mul_le_mul_of_nonneg_left hfv_orig hF)) (mul_le_mul_of_nonneg_left hfv_orig hF)
    _ = 3 * F * (bad_tot.card : ℝ) * P * (1 + g ^ 2 * ‖O‖ ^ 2 * T * Real.exp (T * (g ^ 2 * ‖O‖ ^ 2))) := by
        ring

/-- Exact `N`-tick path-law `L¹` bound between PLUS and DARK (`app_g.tex:376-377`). -/
theorem plus_dark_path_law_l1_bound {D : ℕ} (hD : 2 ≤ D)
    (E : Fin D → ℝ) (B : Matrix (Fin D) (Fin D) ℂ)
    {q Φ g Ω ξ δ : ℝ} (hΦ : 0 < Φ) (hΩ : 0 < Ω) (hξ : ξ ∈ Set.Icc 1 2) (hδ : 0 ≤ δ)
    (prior : Fin D → ℝ) (hprior_nn : ∀ i, 0 ≤ prior i) (hprior_sum : ∑ i, prior i = 1) (N : ℕ) :
    let Od := selectedBohrCoupling q (darkBohrCoupling B)
    let Op := selectedBohrCoupling q (plusBohrCoupling B)
    let Cplus := g ^ 2 * ‖Op‖ ^ 2
    let err := g ^ 2 * ‖Od‖ ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D +
        g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2
    ∑ path : Fin (N + 1) → Fin D,
      |bohrPathLaw (plusBohrEnergy E Φ ξ) Op g Ω δ prior N path -
        bohrPathLaw (darkBohrEnergy E) Od g Ω δ prior N path| ≤
      (N : ℝ) * (2 * δ + δ ^ 2 * Cplus / 2) * err := by
  dsimp only
  let Ep := plusBohrEnergy E Φ ξ
  let Ed := darkBohrEnergy E
  let Od := selectedBohrCoupling q (darkBohrCoupling B)
  let Op := selectedBohrCoupling q (plusBohrCoupling B)
  let Cplus := g ^ 2 * ‖Op‖ ^ 2
  let err := g ^ 2 * ‖Od‖ ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D +
      g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2
  have hstep_row (i : Fin D) :
      ∑ j : Fin D, |bohrTickPopulation Ep Op g Ω δ i j - bohrTickPopulation Ed Od g Ω δ i j| ≤
        (2 * δ + δ ^ 2 * Cplus / 2) * err := by
    let p_i : Fin D → ℝ := Pi.single i 1
    have hp_nn (k : Fin D) : 0 ≤ p_i k := by
      dsimp [p_i]; by_cases h : k = i <;> simp [Pi.single_apply, h]
    have hp_sum : ∑ k, p_i k = 1 := by simp [p_i]
    have h1 := plus_dark_tick_population_l1_bound hD E B (q := q) (g := g) hΦ hΩ hξ hδ
      p_i hp_nn hp_sum 1
    have hlaw1 (E' : Fin D → ℝ) (O' : Matrix (Fin D) (Fin D) ℂ) (j : Fin D) :
        bohrTickLaw E' O' g Ω δ p_i 1 j = bohrTickPopulation E' O' g Ω δ i j := by
      simp [bohrTickLaw, p_i, Pi.single_apply]
    simpa [hlaw1, Ep, Ed, Op, Od, Cplus, err] using h1
  induction N with
  | zero =>
    simp [bohrPathLaw]
  | succ k ih =>
    let e : (Fin (k + 1) → Fin D) × Fin D ≃ (Fin (k + 2) → Fin D) :=
      { toFun := fun ⟨p, x⟩ => Fin.snoc p x
        invFun := fun q => (Fin.init q, q (Fin.last (k + 1)))
        left_inv := fun ⟨p, x⟩ => Prod.ext (by simp) (by simp)
        right_inv := fun q => Fin.snoc_init_self q }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hsplit (E' : Fin D → ℝ) (O' : Matrix (Fin D) (Fin D) ℂ) (p : Fin (k + 1) → Fin D) (x : Fin D) :
        bohrPathLaw E' O' g Ω δ prior (k + 1) (e (p, x)) =
          bohrPathLaw E' O' g Ω δ prior k p * bohrTickPopulation E' O' g Ω δ (p (Fin.last k)) x := by
      unfold bohrPathLaw
      rw [Fin.prod_univ_castSucc, mul_assoc]
      have h0 : e (p, x) 0 = p 0 := by simp [e]
      rw [h0]; congr 1; congr 1
      · apply Finset.prod_congr rfl; intro m _
        have h1 : e (p, x) m.castSucc.castSucc = p m.castSucc := by simp [e]
        have h2 : e (p, x) m.castSucc.succ = p m.succ := by
          rw [Fin.succ_castSucc]; simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc]
        rw [h1, h2]
      · have h1 : e (p, x) (Fin.last k).castSucc = p (Fin.last k) := by simp [e]
        have h2 : e (p, x) (Fin.last k).succ = x := by simp [e]
        rw [h1, h2]
    have hlaw_nn (p : Fin (k + 1) → Fin D) : 0 ≤ bohrPathLaw Ed Od g Ω δ prior k p :=
      mul_nonneg (hprior_nn (p 0))
        (Finset.prod_nonneg fun _ _ => bohrTickPopulation_nonneg Ed Od g hΩ hδ _ _)
    have hpt (p : Fin (k + 1) → Fin D) (x : Fin D) :
        |bohrPathLaw Ep Op g Ω δ prior (k + 1) (e (p, x)) -
          bohrPathLaw Ed Od g Ω δ prior (k + 1) (e (p, x))| ≤
        |bohrPathLaw Ep Op g Ω δ prior k p - bohrPathLaw Ed Od g Ω δ prior k p| *
          bohrTickPopulation Ep Op g Ω δ (p (Fin.last k)) x +
        bohrPathLaw Ed Od g Ω δ prior k p *
          |bohrTickPopulation Ep Op g Ω δ (p (Fin.last k)) x -
            bohrTickPopulation Ed Od g Ω δ (p (Fin.last k)) x| := by
      rw [hsplit Ep Op, hsplit Ed Od]
      have hd : bohrPathLaw Ep Op g Ω δ prior k p * bohrTickPopulation Ep Op g Ω δ (p (Fin.last k)) x -
          bohrPathLaw Ed Od g Ω δ prior k p * bohrTickPopulation Ed Od g Ω δ (p (Fin.last k)) x =
          (bohrPathLaw Ep Op g Ω δ prior k p - bohrPathLaw Ed Od g Ω δ prior k p) *
            bohrTickPopulation Ep Op g Ω δ (p (Fin.last k)) x +
          bohrPathLaw Ed Od g Ω δ prior k p *
            (bohrTickPopulation Ep Op g Ω δ (p (Fin.last k)) x -
              bohrTickPopulation Ed Od g Ω δ (p (Fin.last k)) x) := by ring
      rw [hd]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (bohrTickPopulation_nonneg Ep Op g hΩ hδ _ _)]
      · rw [abs_mul, abs_of_nonneg (hlaw_nn p)]
    calc ∑ p, ∑ x, |bohrPathLaw Ep Op g Ω δ prior (k + 1) (e (p, x)) -
            bohrPathLaw Ed Od g Ω δ prior (k + 1) (e (p, x))|
        ≤ ∑ p, ∑ x, (|bohrPathLaw Ep Op g Ω δ prior k p - bohrPathLaw Ed Od g Ω δ prior k p| *
              bohrTickPopulation Ep Op g Ω δ (p (Fin.last k)) x +
            bohrPathLaw Ed Od g Ω δ prior k p *
              |bohrTickPopulation Ep Op g Ω δ (p (Fin.last k)) x -
                bohrTickPopulation Ed Od g Ω δ (p (Fin.last k)) x|) :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun x _ => hpt p x
      _ = (∑ p, |bohrPathLaw Ep Op g Ω δ prior k p - bohrPathLaw Ed Od g Ω δ prior k p|) +
          (∑ p, bohrPathLaw Ed Od g Ω δ prior k p *
            ∑ x, |bohrTickPopulation Ep Op g Ω δ (p (Fin.last k)) x -
              bohrTickPopulation Ed Od g Ω δ (p (Fin.last k)) x|) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            bohrTickPopulation_row_sum Ep Op g hΩ δ, mul_one]
      _ ≤ (k : ℝ) * (2 * δ + δ ^ 2 * Cplus / 2) * err +
          (∑ p, bohrPathLaw Ed Od g Ω δ prior k p * ((2 * δ + δ ^ 2 * Cplus / 2) * err)) :=
          add_le_add ih (Finset.sum_le_sum fun p _ =>
            mul_le_mul_of_nonneg_left (hstep_row (p (Fin.last k))) (hlaw_nn p))
      _ = (k : ℝ) * (2 * δ + δ ^ 2 * Cplus / 2) * err + (2 * δ + δ ^ 2 * Cplus / 2) * err := by
          rw [← Finset.sum_mul, bohrPathLaw_sum Ed Od g hΩ δ prior k, hprior_sum, one_mul]
      _ = ((k + 1 : ℕ) : ℝ) * (2 * δ + δ ^ 2 * Cplus / 2) * err := by push_cast; ring

/-- Exact finite-`D` bounded Lipschitz quantum Born emission-record agreement between PLUS
and ORIGINAL (`app_o.tex:1382-1383`, `app_g.tex:201-216,372-377`), allowing arbitrary
degenerate original clipping blocks `bad_clip : Finset (Fin D)` and controlling PLUS
frequency mark shifts by the expected number of actual emissions `≤ T * Corig` (completely
uniform in the tick size `δ → 0` at fixed horizon `T`). -/
theorem plus_orig_quantum_record_bound {D : ℕ} (hD : 2 ≤ D)
    (E : Fin D → ℝ) (B : Matrix (Fin D) (Fin D) ℂ)
    {q Φ_scale g Ω ξ δ P T F L_test : ℝ} (hΦs : 0 < Φ_scale) (hΩ : 0 < Ω)
    (hξ : ξ ∈ Set.Icc 1 2) (hδ : 0 ≤ δ) (hP : 0 ≤ P) (hF : 0 ≤ F) (hL : 0 ≤ L_test)
    (bad_clip : Finset (Fin D))
    (_hE_pos : ∀ i : Fin D, i ∉ bad_clip → 2 ≤ i.val → 0 < E i)
    (hE_simple : ∀ i ∉ bad_clip, ∀ l, E l = E i → l = i)
    (hEp_inj : Function.Injective (plusBohrEnergy E Φ_scale ξ))
    (prior : Fin D → ℝ) (hprior : ∀ i, 0 ≤ prior i ∧ prior i ≤ P)
    (hprior_sum : ∑ i, prior i = 1)
    (N : ℕ) (hT : (N : ℝ) * δ ≤ T)
    (Φ : (Fin N → Option ℝ) → ℝ) (hΦ : ∀ r, |Φ r| ≤ F) (hΦ_lip : IsBohrRecordLipschitz L_test Φ) :
    let bad_tot := bad_clip ∪ univ.filter (fun i : Fin D => i.val < 2)
    let Oorig := selectedBohrCoupling q B
    let Od := selectedBohrCoupling q (darkBohrCoupling B)
    let Op := selectedBohrCoupling q (plusBohrCoupling B)
    let Corig := g ^ 2 * ‖Oorig‖ ^ 2
    let Cplus := g ^ 2 * ‖Op‖ ^ 2
    let err := g ^ 2 * ‖Od‖ ^ 2 * (1 / (2 * Φ_scale * Ω)) * plusBohrEpsilon D +
        g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2
    |bohrQuantumRecordExpectation (plusBohrEnergy E Φ_scale ξ) Op g Ω δ prior N Φ -
      bohrQuantumRecordExpectation E Oorig g Ω δ prior N Φ| ≤
      F * (T * (2 + δ * Cplus / 2) * err) +
      L_test * (T * Corig) * (1 / (2 * Φ_scale)) * plusBohrEpsilon D +
      3 * F * (bad_tot.card : ℝ) * P * (1 + Corig * T * Real.exp (T * Corig)) := by
  dsimp only
  let bad_tot : Finset (Fin D) := bad_clip ∪ univ.filter (fun i : Fin D => i.val < 2)
  let Oorig := selectedBohrCoupling q B
  let Od := selectedBohrCoupling q (darkBohrCoupling B)
  let Op := selectedBohrCoupling q (plusBohrCoupling B)
  let Ep := plusBohrEnergy E Φ_scale ξ
  let Ed := darkBohrEnergy E
  let Corig := g ^ 2 * ‖Oorig‖ ^ 2
  let Cplus := g ^ 2 * ‖Op‖ ^ 2
  let err := g ^ 2 * ‖Od‖ ^ 2 * (1 / (2 * Φ_scale * Ω)) * plusBohrEpsilon D +
      g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2
  have hT_nn : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg N) hδ).trans hT
  -- Step 1: PLUS quantum = PLUS path, compared against DARK path via L1 + expected-emission mark shift
  have hplus_dark_path :
      |bohrQuantumRecordExpectation Ep Op g Ω δ prior N Φ -
        bohrPathRecordExpectation Ed Od g Ω δ prior N Φ| ≤
      F * (T * (2 + δ * Cplus / 2) * err) +
      L_test * (T * Corig) * (1 / (2 * Φ_scale)) * plusBohrEpsilon D := by
    rw [bohrQuantumRecordExpectation_eq_path Ep Op hΩ hδ hEp_inj prior N Φ]
    unfold bohrPathRecordExpectation
    have hEdiff (i j : Fin D) : |(Ep i - Ep j) - (Ed i - Ed j)| ≤ (1 / (2 * Φ_scale)) * plusBohrEpsilon D := by
      have hsub : (Ep i - Ep j) - (Ed i - Ed j) =
          (1 / (4 * Φ_scale)) * plusBohrEpsilon D * ξ * (((i.val : ℝ) - (j.val : ℝ)) / (D : ℝ)) := by
        simp [Ep, Ed, plusBohrEnergy]; ring
      rw [hsub, abs_mul, abs_mul, abs_mul]
      have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      have heps_nn : 0 ≤ plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
      have h1 : |1 / (4 * Φ_scale)| = 1 / (4 * Φ_scale) := abs_of_pos (by positivity)
      have h2 : |plusBohrEpsilon D| = plusBohrEpsilon D := abs_of_nonneg heps_nn
      have h3 : |ξ| ≤ 2 := by rw [abs_of_nonneg (by linarith [hξ.1])]; exact hξ.2
      have h4 : |((i.val : ℝ) - (j.val : ℝ)) / (D : ℝ)| ≤ 1 := by
        rw [abs_div, abs_of_pos hDpos, div_le_one hDpos, abs_le]
        have hi : (i.val : ℝ) ≤ (D : ℝ) := by exact_mod_cast i.isLt.le
        have hj : (j.val : ℝ) ≤ (D : ℝ) := by exact_mod_cast j.isLt.le
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) j.val]
      rw [h1, h2]
      calc 1 / (4 * Φ_scale) * plusBohrEpsilon D * |ξ| * |((i.val : ℝ) - (j.val : ℝ)) / (D : ℝ)|
          ≤ 1 / (4 * Φ_scale) * plusBohrEpsilon D * 2 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) h4 (abs_nonneg _) (by positivity)
        _ = (1 / (2 * Φ_scale)) * plusBohrEpsilon D := by ring
    have hΦ_shift (p : Fin (N + 1) → Fin D) :
        |Φ (bohrPathFreqRecord Ep p) - Φ (bohrPathFreqRecord Ed p)| ≤
          L_test * ((1 / (2 * Φ_scale)) * plusBohrEpsilon D) *
            ((Finset.univ.filter (fun m : Fin N => p m.succ ≠ p m.castSucc)).card : ℝ) := by
      have hsame (m : Fin N) : (bohrPathFreqRecord Ep p m).isSome = (bohrPathFreqRecord Ed p m).isSome := by
        unfold bohrPathFreqRecord; split_ifs <;> rfl
      have hlip := hΦ_lip (bohrPathFreqRecord Ep p) (bohrPathFreqRecord Ed p) hsame
      have hdist (m : Fin N) : bohrOptFreqDist (bohrPathFreqRecord Ep p m) (bohrPathFreqRecord Ed p m) ≤
          if p m.succ ≠ p m.castSucc then (1 / (2 * Φ_scale)) * plusBohrEpsilon D else 0 := by
        unfold bohrPathFreqRecord
        by_cases hm : p m.succ = p m.castSucc
        · simp [hm, bohrOptFreqDist]
        · rw [if_neg hm, if_neg hm, if_pos hm]
          exact hEdiff (p m.castSucc) (p m.succ)
      calc |Φ (bohrPathFreqRecord Ep p) - Φ (bohrPathFreqRecord Ed p)|
          ≤ L_test * ∑ m : Fin N, bohrOptFreqDist (bohrPathFreqRecord Ep p m) (bohrPathFreqRecord Ed p m) := hlip
        _ ≤ L_test * ∑ m : Fin N,
              (if p m.succ ≠ p m.castSucc then (1 / (2 * Φ_scale)) * plusBohrEpsilon D else 0) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hdist m) hL
        _ = L_test * ((1 / (2 * Φ_scale)) * plusBohrEpsilon D) *
              ((Finset.univ.filter (fun m : Fin N => p m.succ ≠ p m.castSucc)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    have hlaw_nn (p : Fin (N + 1) → Fin D) : 0 ≤ bohrPathLaw Ed Od g Ω δ prior N p :=
      mul_nonneg (hprior (p 0)).1
        (Finset.prod_nonneg fun _ _ => bohrTickPopulation_nonneg Ed Od g hΩ hδ _ _)
    have hOd_le : ‖Od‖ ≤ ‖Oorig‖ := by
      dsimp [Od, Oorig]; rw [selectedBohrCoupling_dark]; exact darkBohrCoupling_norm_le _
    have hjumps : ∑ p : Fin (N + 1) → Fin D,
        bohrPathLaw Ed Od g Ω δ prior N p *
          ((Finset.univ.filter (fun m : Fin N => p m.succ ≠ p m.castSucc)).card : ℝ) ≤
        T * Corig := by
      have h1 := bohr_expected_jumps_le Ed Od g hΩ hδ prior (fun i => (hprior i).1) hprior_sum N
      have hCd_le : g ^ 2 * ‖Od‖ ^ 2 ≤ Corig :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hOd_le 2) (sq_nonneg g)
      calc _ ≤ (N : ℝ) * δ * (g ^ 2 * ‖Od‖ ^ 2) := h1
        _ ≤ T * Corig := mul_le_mul hT hCd_le (by positivity) hT_nn
    have hpath_l1 : (N : ℝ) * (2 * δ + δ ^ 2 * Cplus / 2) * err ≤ T * (2 + δ * Cplus / 2) * err := by
      have heq : (N : ℝ) * (2 * δ + δ ^ 2 * Cplus / 2) = ((N : ℝ) * δ) * (2 + δ * Cplus / 2) := by ring
      rw [heq]
      have herr_nn : 0 ≤ err := by dsimp [err, plusBohrEpsilon]; positivity
      have hfac_nn : 0 ≤ 2 + δ * Cplus / 2 := by dsimp [Cplus]; positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT hfac_nn) herr_nn
    rw [← Finset.sum_sub_distrib]
    calc |∑ p, (bohrPathLaw Ep Op g Ω δ prior N p * Φ (bohrPathFreqRecord Ep p) -
            bohrPathLaw Ed Od g Ω δ prior N p * Φ (bohrPathFreqRecord Ed p))|
        ≤ ∑ p, |bohrPathLaw Ep Op g Ω δ prior N p * Φ (bohrPathFreqRecord Ep p) -
            bohrPathLaw Ed Od g Ω δ prior N p * Φ (bohrPathFreqRecord Ed p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p, (|bohrPathLaw Ep Op g Ω δ prior N p - bohrPathLaw Ed Od g Ω δ prior N p| * F +
            bohrPathLaw Ed Od g Ω δ prior N p *
              (L_test * ((1 / (2 * Φ_scale)) * plusBohrEpsilon D) *
                ((Finset.univ.filter (fun m : Fin N => p m.succ ≠ p m.castSucc)).card : ℝ))) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hdecomp : bohrPathLaw Ep Op g Ω δ prior N p * Φ (bohrPathFreqRecord Ep p) -
              bohrPathLaw Ed Od g Ω δ prior N p * Φ (bohrPathFreqRecord Ed p) =
              (bohrPathLaw Ep Op g Ω δ prior N p - bohrPathLaw Ed Od g Ω δ prior N p) *
                Φ (bohrPathFreqRecord Ep p) +
              bohrPathLaw Ed Od g Ω δ prior N p *
                (Φ (bohrPathFreqRecord Ep p) - Φ (bohrPathFreqRecord Ed p)) := by ring
          rw [hdecomp]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΦ _) (abs_nonneg _)
          · rw [abs_mul, abs_of_nonneg (hlaw_nn p)]
            exact mul_le_mul_of_nonneg_left (hΦ_shift p) (hlaw_nn p)
      _ = (∑ p, |bohrPathLaw Ep Op g Ω δ prior N p - bohrPathLaw Ed Od g Ω δ prior N p|) * F +
          L_test * ((1 / (2 * Φ_scale)) * plusBohrEpsilon D) *
            (∑ p, bohrPathLaw Ed Od g Ω δ prior N p *
              ((Finset.univ.filter (fun m : Fin N => p m.succ ≠ p m.castSucc)).card : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (T * (2 + δ * Cplus / 2) * err) * F +
          L_test * ((1 / (2 * Φ_scale)) * plusBohrEpsilon D) * (T * Corig) := by
          have heps_nn : 0 ≤ plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
          exact add_le_add
            (mul_le_mul_of_nonneg_right
              ((plus_dark_path_law_l1_bound hD E B (q := q) (g := g)
                hΦs hΩ hξ hδ prior (fun i => (hprior i).1) hprior_sum N).trans hpath_l1) hF)
            (mul_le_mul_of_nonneg_left hjumps (by positivity))
      _ = _ := by ring
  -- Step 2: DARK path vs ORIG quantum via good paths avoiding bad_tot (no injectivity on bad_clip!)
  have hdark_path_vs_good :
      |bohrPathRecordExpectation Ed Od g Ω δ prior N Φ -
        bohrGoodPathRecordExpectation Ed Od g Ω δ bad_tot prior N Φ| ≤
      F * bohrFirstVisitWeight Ed Od g Ω δ bad_tot prior N := by
    unfold bohrPathRecordExpectation bohrGoodPathRecordExpectation
    rw [← Finset.sum_sub_distrib]
    have hlaw_nn (p : Fin (N + 1) → Fin D) : 0 ≤ bohrPathLaw Ed Od g Ω δ prior N p :=
      mul_nonneg (hprior (p 0)).1
        (Finset.prod_nonneg fun _ _ => bohrTickPopulation_nonneg Ed Od g hΩ hδ _ _)
    have hgood_sum : (∑ p : Fin (N + 1) → Fin D,
        if ∀ m, p m ∉ bad_tot then bohrPathLaw Ed Od g Ω δ prior N p else 0) =
        ∑ j, bohrBeforeFirstVisit Ed Od g Ω δ bad_tot prior N j := by
      simp_rw [← bohrPathLaw_admit_sum_eq_before_first_visit Ed Od g Ω δ bad_tot prior N]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_eq_single (p (Fin.last N))]
      · by_cases hp : ∀ m, p m ∉ bad_tot <;> simp [hp]
      · intro j _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcons := bohr_before_first_visit_conservation Ed Od g hΩ δ bad_tot prior N
    have htot := bohrPathLaw_sum Ed Od g hΩ δ prior N
    rw [hprior_sum] at hcons htot
    calc |∑ p, (bohrPathLaw Ed Od g Ω δ prior N p * Φ (bohrPathFreqRecord Ed p) -
            (if ∀ m, p m ∉ bad_tot then bohrPathLaw Ed Od g Ω δ prior N p else 0) * Φ (bohrPathFreqRecord Ed p))|
        ≤ ∑ p, |(bohrPathLaw Ed Od g Ω δ prior N p -
              if ∀ m, p m ∉ bad_tot then bohrPathLaw Ed Od g Ω δ prior N p else 0) *
            Φ (bohrPathFreqRecord Ed p)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => by rw [← sub_mul])
      _ ≤ ∑ p, (bohrPathLaw Ed Od g Ω δ prior N p -
            if ∀ m, p m ∉ bad_tot then bohrPathLaw Ed Od g Ω δ prior N p else 0) * F := by
          refine Finset.sum_le_sum fun p _ => ?_
          by_cases hp : ∀ m, p m ∉ bad_tot
          · simp [hp]
          · simp only [if_neg hp, sub_zero, abs_mul, abs_of_nonneg (hlaw_nn p)]
            exact mul_le_mul_of_nonneg_left (hΦ _) (hlaw_nn p)
      _ = ((∑ p, bohrPathLaw Ed Od g Ω δ prior N p) -
            ∑ p, if ∀ m, p m ∉ bad_tot then bohrPathLaw Ed Od g Ω δ prior N p else 0) * F := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      _ = F * bohrFirstVisitWeight Ed Od g Ω δ bad_tot prior N := by
          rw [htot, hgood_sum]
          have hrem : 1 - ∑ j, bohrBeforeFirstVisit Ed Od g Ω δ bad_tot prior N j =
              bohrFirstVisitWeight Ed Od g Ω δ bad_tot prior N := by linarith
          rw [hrem, mul_comm]
  -- Good-path DARK vs ORIG + ORIG quantum vs good-path ORIG
  have hsimple_orig : ∀ i ∉ bad_tot, ∀ l, E l = E i → l = i := fun i hi l he =>
    hE_simple i (fun hc => hi (Finset.mem_union_left _ hc)) l he
  have hq_orig := bohr_quantum_vs_good_path_record_bound E Oorig (g := g) hΩ hδ hF bad_tot hsimple_orig
    prior (fun i => (hprior i).1) N Φ hΦ
  have hOd_eq : Od = darkBohrCoupling Oorig := by
    dsimp [Od, Oorig]; exact selectedBohrCoupling_dark q B
  have hpop_dom (i j : Fin D) (hi : i ∉ bad_tot) (hj : j ∉ bad_tot) :
      bohrTickPopulation E Oorig g Ω δ i j ≤ bohrTickPopulation Ed Od g Ω δ i j := by
    rw [hOd_eq]
    have hi2 : ¬ i.val < 2 := fun h => hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hj2 : ¬ j.val < 2 := fun h => hj (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have htr_eq : bohrSimpleTransitionRate Ed (darkBohrCoupling Oorig) g Ω i j =
        bohrSimpleTransitionRate E Oorig g Ω i j := by
      simp [bohrSimpleTransitionRate, Ed, darkBohrEnergy, darkBohrCoupling, hi2, hj2]
    have hr_le : bohrSimpleRate Ed (darkBohrCoupling Oorig) g Ω i ≤ bohrSimpleRate E Oorig g Ω i := by
      rw [bohr_simple_rate_eq_transition_sum Ed _ hΩ, bohr_simple_rate_eq_transition_sum E Oorig hΩ]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : k.val < 2
      · have h0 : darkBohrCoupling Oorig k i = 0 := by simp [darkBohrCoupling, hk]
        simp only [bohrSimpleTransitionRate, h0, Complex.normSq_zero, mul_zero]
        unfold emissionBath
        have hm : 0 ≤ max (E i - E k) 0 := le_max_right _ _
        exact mul_nonneg (mul_nonneg (sq_nonneg g) (div_nonneg hm (add_nonneg hΩ.le hm)))
          (Complex.normSq_nonneg _)
      · simp [bohrSimpleTransitionRate, Ed, darkBohrEnergy, darkBohrCoupling, hi2, hk]
    have hrd_nn : 0 ≤ bohrSimpleRate Ed (darkBohrCoupling Oorig) g Ω i :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have htr_nn : 0 ≤ bohrSimpleTransitionRate E Oorig g Ω i j := by
      unfold bohrSimpleTransitionRate emissionBath
      have hm : 0 ≤ max (E i - E j) 0 := le_max_right _ _
      exact mul_nonneg (mul_nonneg (sq_nonneg g) (div_nonneg hm (add_nonneg hΩ.le hm)))
        (Complex.normSq_nonneg _)
    unfold bohrTickPopulation
    rw [htr_eq]
    have hF_le : emissionTickFactor δ (bohrSimpleRate E Oorig g Ω i) ≤
        emissionTickFactor δ (bohrSimpleRate Ed (darkBohrCoupling Oorig) g Ω i) := by
      by_cases h0 : 0 < bohrSimpleRate Ed (darkBohrCoupling Oorig) g Ω i
      · have h1 : 0 < bohrSimpleRate E Oorig g Ω i := lt_of_lt_of_le h0 hr_le
        have hint (r : ℝ) (hr : 0 < r) : emissionTickFactor δ r = ∫ s in (0 : ℝ)..δ, Real.exp (-(r * s)) := by
          rw [emissionTickFactor, if_pos hr]
          have hd (s : ℝ) : HasDerivAt (fun x => -(Real.exp (-(r * x)) / r)) (Real.exp (-(r * s))) s := by
            have h1 := ((hasDerivAt_id s).const_mul r).neg.exp
            have h2 := (h1.div_const r).neg
            convert h2 using 1
            simp only [Pi.neg_apply, id]; field_simp [hr.ne']
          have hc : Continuous (fun s => Real.exp (-(r * s))) := by fun_prop
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable 0 δ)]
          simp [mul_comm, sub_eq_add_neg]; ring
        rw [hint _ h1, hint _ h0]
        exact intervalIntegral.integral_mono_on hδ
          ((by fun_prop : Continuous fun s => Real.exp (-(bohrSimpleRate E Oorig g Ω i * s))).intervalIntegrable 0 δ)
          ((by fun_prop : Continuous fun s => Real.exp (-(bohrSimpleRate Ed (darkBohrCoupling Oorig) g Ω i * s))).intervalIntegrable 0 δ)
          fun s hs => Real.exp_le_exp.mpr (by nlinarith [hs.1])
      · have hrd0 : bohrSimpleRate Ed (darkBohrCoupling Oorig) g Ω i = 0 := le_antisymm (not_lt.mp h0) hrd_nn
        conv_rhs => rw [hrd0, emissionTickFactor, if_neg (lt_irrefl 0)]
        exact (bohr_tick_factor_bounds hδ (hrd_nn.trans hr_le)).2
    have hexp_le : Real.exp (-δ * bohrSimpleRate E Oorig g Ω i) ≤
        Real.exp (-δ * bohrSimpleRate Ed (darkBohrCoupling Oorig) g Ω i) :=
      Real.exp_le_exp.mpr (by nlinarith)
    split_ifs
    · exact add_le_add hexp_le (mul_le_mul_of_nonneg_right hF_le htr_nn)
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hF_le htr_nn)
  have hgood_diff :
      |bohrGoodPathRecordExpectation Ed Od g Ω δ bad_tot prior N Φ -
        bohrGoodPathRecordExpectation E Oorig g Ω δ bad_tot prior N Φ| ≤
      F * bohrFirstVisitWeight E Oorig g Ω δ bad_tot prior N := by
    have hgood_sum (E' : Fin D → ℝ) (O' : Matrix (Fin D) (Fin D) ℂ) :
        (∑ p : Fin (N + 1) → Fin D, if ∀ m, p m ∉ bad_tot then bohrPathLaw E' O' g Ω δ prior N p else 0) =
        ∑ j, bohrBeforeFirstVisit E' O' g Ω δ bad_tot prior N j := by
      simp_rw [← bohrPathLaw_admit_sum_eq_before_first_visit E' O' g Ω δ bad_tot prior N]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_eq_single (p (Fin.last N))]
      · by_cases hp : ∀ m, p m ∉ bad_tot <;> simp [hp]
      · intro j _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcons_orig := bohr_before_first_visit_conservation E Oorig g hΩ δ bad_tot prior N
    have hcons_dark := bohr_before_first_visit_conservation Ed Od g hΩ δ bad_tot prior N
    rw [hprior_sum] at hcons_orig hcons_dark
    have hfv_dark_nn : 0 ≤ bohrFirstVisitWeight Ed Od g Ω δ bad_tot prior N := by
      have hbfv : ∀ n i, 0 ≤ bohrBeforeFirstVisit Ed Od g Ω δ bad_tot prior n i := by
        intro n
        induction n with
        | zero => intro i; simp [bohrBeforeFirstVisit]; split_ifs; exact le_rfl; exact (hprior i).1
        | succ m ihm =>
          intro i; simp only [bohrBeforeFirstVisit]; split_ifs
          · exact le_rfl
          · exact Finset.sum_nonneg fun l _ => mul_nonneg (ihm l) (bohrTickPopulation_nonneg Ed Od g hΩ hδ l i)
      unfold bohrFirstVisitWeight
      refine add_nonneg (Finset.sum_nonneg fun i _ => (hprior i).1)
        (Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
          mul_nonneg (hbfv n i) (bohrTickPopulation_nonneg Ed Od g hΩ hδ i j))
    unfold bohrGoodPathRecordExpectation
    rw [← Finset.sum_sub_distrib]
    calc |∑ p, ((if ∀ m, p m ∉ bad_tot then bohrPathLaw Ed Od g Ω δ prior N p else 0) * Φ (bohrPathFreqRecord Ed p) -
            (if ∀ m, p m ∉ bad_tot then bohrPathLaw E Oorig g Ω δ prior N p else 0) * Φ (bohrPathFreqRecord E p))|
        ≤ ∑ p, |(if ∀ m, p m ∉ bad_tot then bohrPathLaw Ed Od g Ω δ prior N p else 0) * Φ (bohrPathFreqRecord Ed p) -
            (if ∀ m, p m ∉ bad_tot then bohrPathLaw E Oorig g Ω δ prior N p else 0) * Φ (bohrPathFreqRecord E p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p, ((if ∀ m, p m ∉ bad_tot then bohrPathLaw Ed Od g Ω δ prior N p else 0) -
            (if ∀ m, p m ∉ bad_tot then bohrPathLaw E Oorig g Ω δ prior N p else 0)) * F := by
          refine Finset.sum_le_sum fun p _ => ?_
          by_cases hp : ∀ m, p m ∉ bad_tot
          · have hle : bohrPathLaw E Oorig g Ω δ prior N p ≤ bohrPathLaw Ed Od g Ω δ prior N p :=
              mul_le_mul_of_nonneg_left
                (Finset.prod_le_prod (fun m _ => bohrTickPopulation_nonneg E Oorig g hΩ hδ _ _)
                  (fun m _ => hpop_dom _ _ (hp m.castSucc) (hp m.succ)))
                (hprior (p 0)).1
            have hrec : bohrPathFreqRecord Ed p = bohrPathFreqRecord E p := by
              funext m
              have h1 : ¬ (p m.castSucc).val < 2 := fun h =>
                hp m.castSucc (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
              have h2 : ¬ (p m.succ).val < 2 := fun h =>
                hp m.succ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
              simp [bohrPathFreqRecord, Ed, darkBohrEnergy, h1, h2]
            rw [if_pos hp, if_pos hp, hrec, ← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
            exact mul_le_mul_of_nonneg_left (hΦ _) (sub_nonneg.mpr hle)
          · simp [hp]
      _ = ((∑ p, if ∀ m, p m ∉ bad_tot then bohrPathLaw Ed Od g Ω δ prior N p else 0) -
            (∑ p, if ∀ m, p m ∉ bad_tot then bohrPathLaw E Oorig g Ω δ prior N p else 0)) * F := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      _ = (bohrFirstVisitWeight E Oorig g Ω δ bad_tot prior N -
            bohrFirstVisitWeight Ed Od g Ω δ bad_tot prior N) * F := by
          rw [hgood_sum Ed Od, hgood_sum E Oorig]; congr 1; linarith
      _ ≤ bohrFirstVisitWeight E Oorig g Ω δ bad_tot prior N * F :=
          mul_le_mul_of_nonneg_right (by linarith) hF
      _ = F * bohrFirstVisitWeight E Oorig g Ω δ bad_tot prior N := mul_comm _ _
  have hfv_orig := bohr_first_visit_bound E Oorig g hΩ.le hδ (by positivity) hP bad_tot prior hprior
    (bohr_rate_column_operator_bound E Oorig g hΩ) N hT
  have hfv_dark_raw := bohr_first_visit_bound Ed Od g hΩ.le hδ (by positivity) hP bad_tot prior hprior
    (bohr_rate_column_operator_bound Ed Od g hΩ) N hT
  have hOd_le : ‖Od‖ ≤ ‖Oorig‖ := by rw [hOd_eq]; exact darkBohrCoupling_norm_le Oorig
  have hCd_le : g ^ 2 * ‖Od‖ ^ 2 ≤ Corig :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hOd_le 2) (sq_nonneg g)
  have hfv_dark : bohrFirstVisitWeight Ed Od g Ω δ bad_tot prior N ≤
      (bad_tot.card : ℝ) * P * (1 + Corig * T * Real.exp (T * Corig)) := by
    have h1 := mul_le_mul_of_nonneg_right hCd_le hT_nn
    have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hCd_le hT_nn)
    have h3 := mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg (by dsimp [Corig]; positivity) hT_nn)
    exact hfv_dark_raw.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have htri :
      |bohrQuantumRecordExpectation Ep Op g Ω δ prior N Φ -
        bohrQuantumRecordExpectation E Oorig g Ω δ prior N Φ| ≤
      |bohrQuantumRecordExpectation Ep Op g Ω δ prior N Φ -
        bohrPathRecordExpectation Ed Od g Ω δ prior N Φ| +
      |bohrPathRecordExpectation Ed Od g Ω δ prior N Φ -
        bohrGoodPathRecordExpectation Ed Od g Ω δ bad_tot prior N Φ| +
      |bohrGoodPathRecordExpectation Ed Od g Ω δ bad_tot prior N Φ -
        bohrGoodPathRecordExpectation E Oorig g Ω δ bad_tot prior N Φ| +
      |bohrQuantumRecordExpectation E Oorig g Ω δ prior N Φ -
        bohrGoodPathRecordExpectation E Oorig g Ω δ bad_tot prior N Φ| := by
    have h1 := abs_sub_le
      (bohrQuantumRecordExpectation Ep Op g Ω δ prior N Φ)
      (bohrPathRecordExpectation Ed Od g Ω δ prior N Φ)
      (bohrQuantumRecordExpectation E Oorig g Ω δ prior N Φ)
    have h2 := abs_sub_le
      (bohrPathRecordExpectation Ed Od g Ω δ prior N Φ)
      (bohrGoodPathRecordExpectation Ed Od g Ω δ bad_tot prior N Φ)
      (bohrQuantumRecordExpectation E Oorig g Ω δ prior N Φ)
    have h3 := abs_sub_le
      (bohrGoodPathRecordExpectation Ed Od g Ω δ bad_tot prior N Φ)
      (bohrGoodPathRecordExpectation E Oorig g Ω δ bad_tot prior N Φ)
      (bohrQuantumRecordExpectation E Oorig g Ω δ prior N Φ)
    rw [abs_sub_comm (bohrGoodPathRecordExpectation E Oorig g Ω δ bad_tot prior N Φ)] at h3
    linarith
  have htail :
      F * bohrFirstVisitWeight Ed Od g Ω δ bad_tot prior N +
      F * bohrFirstVisitWeight E Oorig g Ω δ bad_tot prior N +
      F * bohrFirstVisitWeight E Oorig g Ω δ bad_tot prior N ≤
      3 * F * (bad_tot.card : ℝ) * P * (1 + Corig * T * Real.exp (T * Corig)) := by
    have h1 := mul_le_mul_of_nonneg_left hfv_dark hF
    have h2 := mul_le_mul_of_nonneg_left hfv_orig hF
    linarith
  linarith [htri, hplus_dark_path, hdark_path_vs_good, hgood_diff, hq_orig, htail]

/-- Asymptotic fixed-horizon quantum Born emission-record preservation for DARK vs ORIGINAL
allowing arbitrary degenerate original clipping blocks `bad_clip D` whose total bad-sector
weight `(|bad_clip D| + 2) * P D → 0` (covering hard-clipped sources with thermal or
positive-mass-conditioned priors, and uniform in `δ : ℕ → ℝ` at fixed horizon `T`).
Normalization `∑ i, prior D i = 1` is guarded by `2 ≤ D` so `D = 0` is non-vacuous. -/
theorem dark_orig_quantum_record_tendsto_zero
    (E : ∀ D, Fin D → ℝ) (O : ∀ D, Matrix (Fin D) (Fin D) ℂ)
    {g Ω T M F : ℝ} (hΩ : 0 < Ω) (hT_nn : 0 ≤ T) (_hM : 0 ≤ M) (hF : 0 ≤ F)
    (δ : ℕ → ℝ) (hδ : ∀ D, 0 ≤ δ D)
    (bad_clip : ∀ D, Finset (Fin D))
    (hE_pos : ∀ D, 2 ≤ D → ∀ i : Fin D, i ∉ bad_clip D → 2 ≤ i.val → 0 < E D i)
    (hE_simple : ∀ D, 2 ≤ D → ∀ i ∉ bad_clip D, ∀ l, E D l = E D i → l = i)
    (P : ℕ → ℝ) (hP_nn : ∀ D, 0 ≤ P D)
    (hbad_lim : Tendsto (fun D => (((bad_clip D).card + 2 : ℕ) : ℝ) * P D) atTop (𝓝 0))
    (prior : ∀ D, Fin D → ℝ) (hprior : ∀ D i, 0 ≤ prior D i ∧ prior D i ≤ P D)
    (hprior_sum : ∀ D, 2 ≤ D → ∑ i, prior D i = 1)
    (hO : ∀ D, ‖O D‖ ≤ M)
    (N : ℕ → ℕ) (hT : ∀ D, (N D : ℝ) * δ D ≤ T)
    (Φ : ∀ D, (Fin (N D) → Option ℝ) → ℝ) (hΦ : ∀ D r, |Φ D r| ≤ F) :
    Tendsto (fun D =>
      if 2 ≤ D then
        |bohrQuantumRecordExpectation (darkBohrEnergy (E D)) (darkBohrCoupling (O D))
            g Ω (δ D) (prior D) (N D) (Φ D) -
          bohrQuantumRecordExpectation (E D) (O D) g Ω (δ D) (prior D) (N D) (Φ D)|
      else 0) atTop (𝓝 0) := by
  let C := g ^ 2 * M ^ 2
  have hub_lim : Tendsto (fun D =>
      3 * F * ((((bad_clip D).card + 2 : ℕ) : ℝ) * P D) * (1 + C * T * Real.exp (T * C)))
      atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := 3 * F)).mul hbad_lim
    simpa [mul_assoc] using h1.mul (tendsto_const_nhds (x := 1 + C * T * Real.exp (T * C)))
  refine squeeze_zero
    (fun D => by split_ifs; exact abs_nonneg _; exact le_rfl)
    (fun D => ?_) hub_lim
  split_ifs with hD
  · have hb := dark_orig_quantum_record_bound hD (E D) (O D) g hΩ (hδ D) (hP_nn D) hF
      (bad_clip D) (hE_pos D hD) (hE_simple D hD)
      (prior D) (hprior D) (hprior_sum D hD) (N D) (hT D) (Φ D) (hΦ D)
    have hcard_le : ((bad_clip D ∪ univ.filter (fun i : Fin D => i.val < 2)).card : ℝ) ≤
        (((bad_clip D).card + 2 : ℕ) : ℝ) := by
      have h2 : (univ.filter (fun i : Fin D => i.val < 2)).card ≤ 2 := by
        let S : Finset (Fin D) := {⟨0, by omega⟩, ⟨1, by omega⟩}
        have hsub : univ.filter (fun i : Fin D => i.val < 2) ⊆ S := by
          intro i hi
          have hlt : i.val < 2 := (Finset.mem_filter.mp hi).2
          have : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0' | h1'
            · left; exact Fin.ext (Nat.lt_one_iff.mp h0')
            · right; exact Fin.ext h1'
          simpa [S] using this
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left h2 _)
    have hC_le : g ^ 2 * ‖O D‖ ^ 2 ≤ C :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hO D) 2) (sq_nonneg g)
    have h1 := mul_le_mul_of_nonneg_right hC_le hT_nn
    have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hC_le hT_nn)
    have h3 := mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg (by dsimp [C]; positivity) hT_nn)
    have hfac : 1 + g ^ 2 * ‖O D‖ ^ 2 * T * Real.exp (T * (g ^ 2 * ‖O D‖ ^ 2)) ≤
        1 + C * T * Real.exp (T * C) := by linarith
    have hP0 := hP_nn D
    calc _ ≤ 3 * F * ((bad_clip D ∪ univ.filter (fun i : Fin D => i.val < 2)).card : ℝ) *
            P D * (1 + g ^ 2 * ‖O D‖ ^ 2 * T * Real.exp (T * (g ^ 2 * ‖O D‖ ^ 2))) := hb
      _ ≤ 3 * F * (((bad_clip D).card + 2 : ℕ) : ℝ) * P D * (1 + C * T * Real.exp (T * C)) := by
          have hA : 3 * F * ((bad_clip D ∪ univ.filter (fun i : Fin D => i.val < 2)).card : ℝ) * P D ≤
              3 * F * (((bad_clip D).card + 2 : ℕ) : ℝ) * P D :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_le (by positivity)) hP0
          exact mul_le_mul hA hfac (by positivity) (by positivity)
      _ = _ := by ring
  · have hP0 := hP_nn D; have hC0 : 0 ≤ C := by dsimp [C]; positivity
    positivity

/-- Asymptotic fixed-horizon quantum Born emission-record preservation for PLUS vs ORIGINAL
allowing arbitrary degenerate original clipping blocks `bad_clip D` AND arbitrary vanishing
tick sequences `0 ≤ δ D ≤ δ_max` with `(N D : ℝ) * δ D ≤ T` (surviving the ordered
continuous-clock limit `δ D → 0` via the expected-emission-count mark bound).
Normalization `∑ i, prior D i = 1` is guarded by `2 ≤ D` so `D = 0` is non-vacuous. -/
theorem plus_orig_quantum_record_tendsto_zero
    (E : ∀ D, Fin D → ℝ) (B : ∀ D, Matrix (Fin D) (Fin D) ℂ)
    {q Φ_scale g Ω δ_max T M F L_test : ℝ}
    (hΦs : 0 < Φ_scale) (hΩ : 0 < Ω) (hδm : 0 ≤ δ_max) (hT_nn : 0 ≤ T)
    (_hM : 0 ≤ M) (hF : 0 ≤ F) (hL : 0 ≤ L_test)
    (δ : ℕ → ℝ) (hδ : ∀ D, 0 ≤ δ D ∧ δ D ≤ δ_max)
    (ξ : ℕ → ℝ) (hξ : ∀ D, ξ D ∈ Set.Icc 1 2)
    (bad_clip : ∀ D, Finset (Fin D))
    (hE_pos : ∀ D, 2 ≤ D → ∀ i : Fin D, i ∉ bad_clip D → 2 ≤ i.val → 0 < E D i)
    (hE_simple : ∀ D, 2 ≤ D → ∀ i ∉ bad_clip D, ∀ l, E D l = E D i → l = i)
    (hEp_inj : ∀ D, 2 ≤ D → Function.Injective (plusBohrEnergy (E D) Φ_scale (ξ D)))
    (P : ℕ → ℝ) (hP_nn : ∀ D, 0 ≤ P D)
    (hbad_lim : Tendsto (fun D => (((bad_clip D).card + 2 : ℕ) : ℝ) * P D) atTop (𝓝 0))
    (prior : ∀ D, Fin D → ℝ) (hprior : ∀ D i, 0 ≤ prior D i ∧ prior D i ≤ P D)
    (hprior_sum : ∀ D, 2 ≤ D → ∑ i, prior D i = 1)
    (hO : ∀ D, ‖selectedBohrCoupling q (B D)‖ ≤ M)
    (N : ℕ → ℕ) (hT : ∀ D, (N D : ℝ) * δ D ≤ T)
    (Φ : ∀ D, (Fin (N D) → Option ℝ) → ℝ) (hΦ : ∀ D r, |Φ D r| ≤ F)
    (hΦ_lip : ∀ D, IsBohrRecordLipschitz L_test (Φ D)) :
    Tendsto (fun D =>
      if 2 ≤ D then
        |bohrQuantumRecordExpectation (plusBohrEnergy (E D) Φ_scale (ξ D))
            (selectedBohrCoupling q (plusBohrCoupling (B D))) g Ω (δ D) (prior D) (N D) (Φ D) -
          bohrQuantumRecordExpectation (E D) (selectedBohrCoupling q (B D))
            g Ω (δ D) (prior D) (N D) (Φ D)|
      else 0) atTop (𝓝 0) := by
  let Mplus := M + |selectedBohrCouplingScale q|
  let Corig := g ^ 2 * M ^ 2
  let Cplus := g ^ 2 * Mplus ^ 2
  let ub (D : ℕ) : ℝ :=
    F * (T * (2 + δ_max * Cplus / 2) *
      (g ^ 2 * M ^ 2 * (1 / (2 * Φ_scale * Ω)) * plusBohrEpsilon D +
        g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2)) +
    L_test * (T * Corig) * (1 / (2 * Φ_scale)) * plusBohrEpsilon D +
    3 * F * ((((bad_clip D).card + 2 : ℕ) : ℝ) * P D) * (1 + Corig * T * Real.exp (T * Corig))
  have hub_lim : Tendsto ub atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := g ^ 2 * M ^ 2 * (1 / (2 * Φ_scale * Ω)))).mul
      plusBohrEpsilon_tendsto_zero
    have h2 := (tendsto_const_nhds (x := g ^ 2 * selectedBohrCouplingScale q ^ 2)).mul
      (plusBohrEpsilon_tendsto_zero.pow 2)
    have hA := (tendsto_const_nhds (x := F)).mul
      ((tendsto_const_nhds (x := T * (2 + δ_max * Cplus / 2))).mul (h1.add h2))
    have hB := (tendsto_const_nhds (x := L_test * (T * Corig) * (1 / (2 * Φ_scale)))).mul
      plusBohrEpsilon_tendsto_zero
    have hC := ((tendsto_const_nhds (x := 3 * F)).mul hbad_lim).mul
      (tendsto_const_nhds (x := 1 + Corig * T * Real.exp (T * Corig)))
    simpa [ub, mul_assoc] using (hA.add hB).add hC
  refine squeeze_zero
    (fun D => by split_ifs; exact abs_nonneg _; exact le_rfl)
    (fun D => ?_) hub_lim
  split_ifs with hD
  · have hb := plus_orig_quantum_record_bound hD (E D) (B D) (q := q) (g := g)
      hΦs hΩ (hξ D) (hδ D).1 (hP_nn D) hF hL (bad_clip D) (hE_pos D hD) (hE_simple D hD)
      (hEp_inj D hD) (prior D) (hprior D) (hprior_sum D hD) (N D) (hT D) (Φ D) (hΦ D) (hΦ_lip D)
    have hOd_le : ‖selectedBohrCoupling q (darkBohrCoupling (B D))‖ ≤ M := by
      rw [selectedBohrCoupling_dark]; exact (darkBohrCoupling_norm_le _).trans (hO D)
    have hOp_le : ‖selectedBohrCoupling q (plusBohrCoupling (B D))‖ ≤ Mplus := by
      have hdiff : ‖selectedBohrCoupling q (plusBohrCoupling (B D)) -
          selectedBohrCoupling q (darkBohrCoupling (B D))‖ ≤
          |selectedBohrCouplingScale q| * plusBohrEpsilon D := by
        have hsub : selectedBohrCoupling q (plusBohrCoupling (B D)) -
            selectedBohrCoupling q (darkBohrCoupling (B D)) =
            (selectedBohrCouplingScale q : ℂ) • (plusBohrCoupling (B D) - darkBohrCoupling (B D)) := by
          simp [selectedBohrCoupling, smul_sub]
        rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (plusBohrCoupling_diff_norm_le hD (B D)) (abs_nonneg _)
      have heps1 : plusBohrEpsilon D ≤ 1 := by
        unfold plusBohrEpsilon
        have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hD1)
      calc ‖selectedBohrCoupling q (plusBohrCoupling (B D))‖
          = ‖(selectedBohrCoupling q (plusBohrCoupling (B D)) -
                selectedBohrCoupling q (darkBohrCoupling (B D))) +
              selectedBohrCoupling q (darkBohrCoupling (B D))‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
        _ ≤ |selectedBohrCouplingScale q| * 1 + M :=
            add_le_add (hdiff.trans (mul_le_mul_of_nonneg_left heps1 (abs_nonneg _))) hOd_le
        _ = Mplus := by dsimp [Mplus]; ring
    have hCorig_le : g ^ 2 * ‖selectedBohrCoupling q (B D)‖ ^ 2 ≤ Corig :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hO D) 2) (sq_nonneg g)
    have hCplus_le : g ^ 2 * ‖selectedBohrCoupling q (plusBohrCoupling (B D))‖ ^ 2 ≤ Cplus :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hOp_le 2) (sq_nonneg g)
    have heps_nn : 0 ≤ plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
    have herr_le : g ^ 2 * ‖selectedBohrCoupling q (darkBohrCoupling (B D))‖ ^ 2 *
          (1 / (2 * Φ_scale * Ω)) * plusBohrEpsilon D +
        g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2 ≤
        g ^ 2 * M ^ 2 * (1 / (2 * Φ_scale * Ω)) * plusBohrEpsilon D +
        g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2 := by
      have hsq : ‖selectedBohrCoupling q (darkBohrCoupling (B D))‖ ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hOd_le 2
      have h1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg g)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / (2 * Φ_scale * Ω))
      have h3 := mul_le_mul_of_nonneg_right h2 heps_nn
      linarith
    have hterm1 : F * (T * (2 + δ D * (g ^ 2 * ‖selectedBohrCoupling q (plusBohrCoupling (B D))‖ ^ 2) / 2) *
        (g ^ 2 * ‖selectedBohrCoupling q (darkBohrCoupling (B D))‖ ^ 2 * (1 / (2 * Φ_scale * Ω)) * plusBohrEpsilon D +
          g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2)) ≤
        F * (T * (2 + δ_max * Cplus / 2) *
        (g ^ 2 * M ^ 2 * (1 / (2 * Φ_scale * Ω)) * plusBohrEpsilon D +
          g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2)) := by
      have hmid : 2 + δ D * (g ^ 2 * ‖selectedBohrCoupling q (plusBohrCoupling (B D))‖ ^ 2) / 2 ≤
          2 + δ_max * Cplus / 2 := by
        have h1 : δ D * (g ^ 2 * ‖selectedBohrCoupling q (plusBohrCoupling (B D))‖ ^ 2) ≤ δ_max * Cplus :=
          mul_le_mul (hδ D).2 hCplus_le (by positivity) hδm
        linarith
      have h1 := mul_le_mul_of_nonneg_left hmid hT_nn
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul h1 herr_le (by positivity) (mul_nonneg hT_nn (by dsimp [Cplus]; positivity))) hF
    have hterm2 : L_test * (T * (g ^ 2 * ‖selectedBohrCoupling q (B D)‖ ^ 2)) *
          (1 / (2 * Φ_scale)) * plusBohrEpsilon D ≤
        L_test * (T * Corig) * (1 / (2 * Φ_scale)) * plusBohrEpsilon D := by
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCorig_le hT_nn) hL
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / (2 * Φ_scale))
      exact mul_le_mul_of_nonneg_right h2 heps_nn
    have hcard_le : ((bad_clip D ∪ univ.filter (fun i : Fin D => i.val < 2)).card : ℝ) ≤
        (((bad_clip D).card + 2 : ℕ) : ℝ) := by
      have h2 : (univ.filter (fun i : Fin D => i.val < 2)).card ≤ 2 := by
        let S : Finset (Fin D) := {⟨0, by omega⟩, ⟨1, by omega⟩}
        have hsub : univ.filter (fun i : Fin D => i.val < 2) ⊆ S := by
          intro i hi
          have hlt : i.val < 2 := (Finset.mem_filter.mp hi).2
          have : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0' | h1'
            · left; exact Fin.ext (Nat.lt_one_iff.mp h0')
            · right; exact Fin.ext h1'
          simpa [S] using this
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left h2 _)
    have hterm3 : 3 * F * ((bad_clip D ∪ univ.filter (fun i : Fin D => i.val < 2)).card : ℝ) * P D *
          (1 + g ^ 2 * ‖selectedBohrCoupling q (B D)‖ ^ 2 * T *
            Real.exp (T * (g ^ 2 * ‖selectedBohrCoupling q (B D)‖ ^ 2))) ≤
        3 * F * ((((bad_clip D).card + 2 : ℕ) : ℝ) * P D) * (1 + Corig * T * Real.exp (T * Corig)) := by
      have h1 := mul_le_mul_of_nonneg_right hCorig_le hT_nn
      have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hCorig_le hT_nn)
      have h3 := mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg (by dsimp [Corig]; positivity) hT_nn)
      have hfac : 1 + g ^ 2 * ‖selectedBohrCoupling q (B D)‖ ^ 2 * T *
            Real.exp (T * (g ^ 2 * ‖selectedBohrCoupling q (B D)‖ ^ 2)) ≤
          1 + Corig * T * Real.exp (T * Corig) := by linarith
      have hP0 := hP_nn D
      have hA : 3 * F * ((bad_clip D ∪ univ.filter (fun i : Fin D => i.val < 2)).card : ℝ) * P D ≤
          3 * F * ((((bad_clip D).card + 2 : ℕ) : ℝ) * P D) := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcard_le (by positivity : 0 ≤ 3 * F)) hP0
        linarith
      exact mul_le_mul hA hfac (by positivity) (by positivity)
    exact hb.trans (add_le_add (add_le_add hterm1 hterm2) hterm3)
  · have hP0 := hP_nn D
    have hC0 : 0 ≤ Corig := by dsimp [Corig]; positivity
    have hCp0 : 0 ≤ Cplus := by dsimp [Cplus]; positivity
    dsimp [ub, plusBohrEpsilon]
    positivity

/-- Lipschitz continuity of `bohrQuantumRecordExpectation` in the initial prior `prior` with
respect to `L¹` distance (`app_g.tex:194,211-212`): for any two initial distributions `prior₁, prior₂`
and bounded test `|Φ r| ≤ F`, changing the initial prior changes the literal quantum Born record
expectation by at most `F * ∑ i, |prior₁ i - prior₂ i|`. -/
theorem bohr_quantum_record_prior_l1_lip {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) {g Ω δ F : ℝ} (_hΩ : 0 < Ω) (hδ : 0 ≤ δ) (_hF : 0 ≤ F)
    (prior₁ prior₂ : I → ℝ) (N : ℕ)
    (Φ : (Fin N → Option ℝ) → ℝ) (hΦ : ∀ r, |Φ r| ≤ F) :
    |bohrQuantumRecordExpectation E O g Ω δ prior₁ N Φ -
      bohrQuantumRecordExpectation E O g Ω δ prior₂ N Φ| ≤
      F * ∑ i : I, |prior₁ i - prior₂ i| := by
  have hrearr (pr : I → ℝ) :
      bohrQuantumRecordExpectation E O g Ω δ pr N Φ =
      ∑ i : I, pr i * (∑ f : BohrRadiation E N, ∑ j : I,
        Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N (f, j)) i) *
          Φ (fun m => (f m).map Subtype.val)) := by
    unfold bohrQuantumRecordExpectation
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext f; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun f _ =>
      Finset.sum_congr rfl fun j _ => by ring
  have hcol_bound (i : I) :
      |∑ f : BohrRadiation E N, ∑ j : I,
        Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N (f, j)) i) *
          Φ (fun m => (f m).map Subtype.val)| ≤ F := by
    have hiso := retained_emission_sequence_isometry E O g Ω hδ N
    have hnorm1 : ∑ f : BohrRadiation E N, ∑ j : I,
        Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N (f, j)) i) = 1 := by
      have hvec := isometry_mulVec_normSq_sum hiso (Pi.single i (1 : ℂ))
      have hrhs : ∑ l : I, Complex.normSq ((Pi.single i (1 : ℂ) : I → ℂ) l) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hlhs : ∑ p,
          Complex.normSq ((retainedEmissionSequence E O g Ω δ N *ᵥ Pi.single i (1 : ℂ)) p) =
          ∑ f : BohrRadiation E N, ∑ j : I,
            Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N (f, j)) i) := by
        rw [← (bohrRadiationChart E N).sum_comp, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun j _ => by
          rw [Matrix.mulVec_single_one]; rfl
      linarith
    calc |∑ f : BohrRadiation E N, ∑ j : I,
            Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N (f, j)) i) *
              Φ (fun m => (f m).map Subtype.val)|
        ≤ ∑ f : BohrRadiation E N, ∑ j : I,
            |Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N (f, j)) i) *
              Φ (fun m => (f m).map Subtype.val)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ f : BohrRadiation E N, ∑ j : I,
            Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N (f, j)) i) * F := by
          refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hΦ _) (Complex.normSq_nonneg _)
      _ = (∑ f : BohrRadiation E N, ∑ j : I,
            Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N (f, j)) i)) * F := by
          simp_rw [← Finset.sum_mul]
      _ = F := by rw [hnorm1, one_mul]
  rw [hrearr prior₁, hrearr prior₂, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, abs_mul, mul_comm F]
  exact mul_le_mul_of_nonneg_left (hcol_bound i) (abs_nonneg _)

/-- Exact `L¹` stability of normalized nonnegative weights: if `0 ≤ w₁ i`, `0 ≤ w₂ i`, and both
normalizers satisfy `0 < Z_min ≤ ∑ w₁, ∑ w₂`, then
`∑ i, |w₁ i / (∑ w₁) - w₂ i / (∑ w₂)| ≤ (2 / Z_min) * ∑ i, |w₁ i - w₂ i|`. -/
theorem bohr_gibbs_conditioned_prior_l1_diff {I : Type*} [Fintype I]
    (w₁ w₂ : I → ℝ) (_hw₁ : ∀ i, 0 ≤ w₁ i) (hw₂ : ∀ i, 0 ≤ w₂ i)
    {Z_min : ℝ} (hZm : 0 < Z_min)
    (hZ₁ : Z_min ≤ ∑ i : I, w₁ i) (hZ₂ : Z_min ≤ ∑ i : I, w₂ i) :
    ∑ i : I, |w₁ i / (∑ j : I, w₁ j) - w₂ i / (∑ j : I, w₂ j)| ≤
      (2 / Z_min) * ∑ i : I, |w₁ i - w₂ i| := by
  set Z₁ := ∑ j : I, w₁ j
  set Z₂ := ∑ j : I, w₂ j
  have hZ1_pos : 0 < Z₁ := lt_of_lt_of_le hZm hZ₁
  have hZ2_pos : 0 < Z₂ := lt_of_lt_of_le hZm hZ₂
  have hpt (i : I) : |w₁ i / Z₁ - w₂ i / Z₂| ≤ |w₁ i - w₂ i| / Z₁ + (w₂ i / Z₂) * (|Z₂ - Z₁| / Z₁) := by
    have hsplit : w₁ i / Z₁ - w₂ i / Z₂ = (w₁ i - w₂ i) / Z₁ + (w₂ i / Z₂) * ((Z₂ - Z₁) / Z₁) := by
      field_simp [hZ1_pos.ne', hZ2_pos.ne']; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hZ1_pos, abs_mul, abs_of_nonneg (div_nonneg (hw₂ i) hZ2_pos.le),
      abs_div, abs_of_pos hZ1_pos]
  have hZdiff : |Z₂ - Z₁| ≤ ∑ i : I, |w₁ i - w₂ i| := by
    have h1 : Z₂ - Z₁ = ∑ i : I, (w₂ i - w₁ i) := (Finset.sum_sub_distrib _ _).symm
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_sub_comm]
  calc ∑ i : I, |w₁ i / Z₁ - w₂ i / Z₂|
      ≤ ∑ i : I, (|w₁ i - w₂ i| / Z₁ + (w₂ i / Z₂) * (|Z₂ - Z₁| / Z₁)) :=
        Finset.sum_le_sum fun i _ => hpt i
    _ = (∑ i : I, |w₁ i - w₂ i|) / Z₁ + ((∑ i : I, w₂ i) / Z₂) * (|Z₂ - Z₁| / Z₁) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div]
    _ = (∑ i : I, |w₁ i - w₂ i|) / Z₁ + |Z₂ - Z₁| / Z₁ := by
        rw [div_self hZ2_pos.ne', one_mul]
    _ ≤ (∑ i : I, |w₁ i - w₂ i|) / Z₁ + (∑ i : I, |w₁ i - w₂ i|) / Z₁ :=
        add_le_add le_rfl (div_le_div_of_nonneg_right hZdiff hZ1_pos.le)
    _ = (2 / Z₁) * ∑ i : I, |w₁ i - w₂ i| := by ring
    _ ≤ (2 / Z_min) * ∑ i : I, |w₁ i - w₂ i| := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        exact div_le_div_of_nonneg_left zero_le_two hZm hZ₁

/-- End-to-end energy-interval-conditioned Gibbs prior comparison carried directly into the
DARK-vs-ORIGINAL and PLUS-vs-ORIGINAL fixed-horizon quantum Born record laws (`app_g.tex:194,211-212`):
for ANY conditioning interval/predicate `pred : ℝ → Prop` (including intervals containing `0`),
each of ORIGINAL, DARK, and PLUS runs with its OWN `pred`-conditioned Gibbs prior (`prior_orig`,
`prior_dark`, `prior_plus`) on its own spectrum (`E`, `Ed`, `Ep`):
1. `prior_orig` is a normalized probability distribution bounded above by `1 / Z_min` (and the same
   normalization and `1 / Z_min` bound hold for `prior_dark` and `prior_plus` from `hZ_dark`, `hZ_plus`);
2. `∑ |prior_dark - prior_orig| ≤ 4 / Z_min` (using only `w_dark i, w_orig i ∈ [0, 1]` on `i < 2`);
3. `∑ |prior_plus - prior_dark| ≤ (2 / Z_min) * (D * β * (1/(2 Φ_scale)) * plusBohrEpsilon D + bdy_card)`,
   where `bdy_card` counts levels crossing the conditioning boundary between `Ed` and `Ep`;
4. Combining with `bohr_quantum_record_prior_l1_lip`, `dark_orig_quantum_record_bound`, and
   `plus_orig_quantum_record_bound` bounds both
   `|E_{Q, DARK, prior_dark}[Φ] - E_{Q, ORIG, prior_orig}[Φ]|` and
   `|E_{Q, PLUS, prior_plus}[Φ] - E_{Q, ORIG, prior_orig}[Φ]|` directly on each model's own prior. -/
theorem bohr_interval_conditioned_gibbs_prior_record_bound {D : ℕ} (hD : 2 ≤ D)
    (E : Fin D → ℝ) (B : Matrix (Fin D) (Fin D) ℂ)
    {q Φ_scale g Ω ξ β δ Z_min T F L_test : ℝ}
    (hΦs : 0 < Φ_scale) (hΩ : 0 < Ω) (hξ : ξ ∈ Set.Icc 1 2)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hZm : 0 < Z_min) (hF : 0 ≤ F) (hL : 0 ≤ L_test)
    (hE_nn : ∀ i, 0 ≤ E i)
    (bad_clip : Finset (Fin D))
    (hE_pos : ∀ i : Fin D, i ∉ bad_clip → 2 ≤ i.val → 0 < E i)
    (hE_simple : ∀ i ∉ bad_clip, ∀ l, E l = E i → l = i)
    (hEp_inj : Function.Injective (plusBohrEnergy E Φ_scale ξ))
    (pred : ℝ → Prop) [DecidablePred pred]
    (hZ_orig : Z_min ≤ ∑ i : Fin D, if pred (E i) then Real.exp (-(β * E i)) else 0)
    (hZ_dark : Z_min ≤ ∑ i : Fin D, if pred (darkBohrEnergy E i) then Real.exp (-(β * darkBohrEnergy E i)) else 0)
    (hZ_plus : Z_min ≤ ∑ i : Fin D, if pred (plusBohrEnergy E Φ_scale ξ i) then
        Real.exp (-(β * plusBohrEnergy E Φ_scale ξ i)) else 0)
    (N : ℕ) (hT : (N : ℝ) * δ ≤ T)
    (Φ : (Fin N → Option ℝ) → ℝ) (hΦ : ∀ r, |Φ r| ≤ F) (hΦ_lip : IsBohrRecordLipschitz L_test Φ) :
    let Ed := darkBohrEnergy E
    let Ep := plusBohrEnergy E Φ_scale ξ
    let Oorig := selectedBohrCoupling q B
    let Od := selectedBohrCoupling q (darkBohrCoupling B)
    let Oplus := selectedBohrCoupling q (plusBohrCoupling B)
    let w_orig (i : Fin D) := if pred (E i) then Real.exp (-(β * E i)) else 0
    let w_dark (i : Fin D) := if pred (Ed i) then Real.exp (-(β * Ed i)) else 0
    let w_plus (i : Fin D) := if pred (Ep i) then Real.exp (-(β * Ep i)) else 0
    let prior_orig (i : Fin D) := w_orig i / (∑ j, w_orig j)
    let prior_dark (i : Fin D) := w_dark i / (∑ j, w_dark j)
    let prior_plus (i : Fin D) := w_plus i / (∑ j, w_plus j)
    let bdy_card : ℕ := (univ.filter (fun i : Fin D => (pred (Ep i) ↔ ¬ pred (Ed i)))).card
    let bad_tot := bad_clip ∪ univ.filter (fun i : Fin D => i.val < 2)
    let Corig := g ^ 2 * ‖Oorig‖ ^ 2
    let Cplus := g ^ 2 * ‖Oplus‖ ^ 2
    (∀ i, 0 ≤ prior_orig i ∧ prior_orig i ≤ 1 / Z_min) ∧ (∑ i, prior_orig i = 1) ∧
    (∑ i, |prior_dark i - prior_orig i| ≤ 4 / Z_min) ∧
    (∑ i, |prior_plus i - prior_dark i| ≤
      (2 / Z_min) * ((D : ℝ) * (β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D) + (bdy_card : ℝ))) ∧
    (|bohrQuantumRecordExpectation Ed Od g Ω δ prior_dark N Φ -
      bohrQuantumRecordExpectation E Oorig g Ω δ prior_orig N Φ| ≤
      F * (4 / Z_min) +
      3 * F * (bad_tot.card : ℝ) * (1 / Z_min) * (1 + Corig * T * Real.exp (T * Corig))) ∧
    (|bohrQuantumRecordExpectation Ep Oplus g Ω δ prior_plus N Φ -
      bohrQuantumRecordExpectation E Oorig g Ω δ prior_orig N Φ| ≤
      F * (4 / Z_min +
        (2 / Z_min) * ((D : ℝ) * (β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D) + (bdy_card : ℝ))) +
      F * (T * (2 + δ * Cplus / 2) *
        (g ^ 2 * ‖Od‖ ^ 2 * (1 / (2 * Φ_scale * Ω)) * plusBohrEpsilon D +
          g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2)) +
      L_test * (T * Corig) * (1 / (2 * Φ_scale)) * plusBohrEpsilon D +
      3 * F * (bad_tot.card : ℝ) * (1 / Z_min) * (1 + Corig * T * Real.exp (T * Corig))) := by
  dsimp only
  set Ed := darkBohrEnergy E
  set Ep := plusBohrEnergy E Φ_scale ξ
  set Oorig := selectedBohrCoupling q B
  set Od := selectedBohrCoupling q (darkBohrCoupling B)
  set Oplus := selectedBohrCoupling q (plusBohrCoupling B)
  let w_orig (i : Fin D) := if pred (E i) then Real.exp (-(β * E i)) else 0
  let w_dark (i : Fin D) := if pred (Ed i) then Real.exp (-(β * Ed i)) else 0
  let w_plus (i : Fin D) := if pred (Ep i) then Real.exp (-(β * Ep i)) else 0
  let prior_orig (i : Fin D) := w_orig i / (∑ j, w_orig j)
  let prior_dark (i : Fin D) := w_dark i / (∑ j, w_dark j)
  let prior_plus (i : Fin D) := w_plus i / (∑ j, w_plus j)
  have hEd_nn (i : Fin D) : 0 ≤ Ed i := by
    dsimp [Ed, darkBohrEnergy]; split_ifs; exact le_rfl; exact hE_nn i
  have hEp_diff (i : Fin D) : 0 ≤ Ep i - Ed i ∧ Ep i - Ed i ≤ (1 / (2 * Φ_scale)) * plusBohrEpsilon D := by
    have hdiff : Ep i - Ed i = (1 / (4 * Φ_scale)) * plusBohrEpsilon D * ξ * ((i.val : ℝ) / (D : ℝ)) := by
      dsimp [Ep, Ed, plusBohrEnergy]; ring
    rw [hdiff]
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hi_le : (i.val : ℝ) / (D : ℝ) ≤ 1 := (div_le_one hDpos).mpr (by exact_mod_cast i.isLt.le)
    have hξ0 : 0 ≤ ξ := by linarith [hξ.1]
    have hξ2 : ξ ≤ 2 := hξ.2
    have heps0 : 0 ≤ plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
    refine ⟨by positivity, ?_⟩
    calc (1 / (4 * Φ_scale)) * plusBohrEpsilon D * ξ * ((i.val : ℝ) / (D : ℝ))
        ≤ (1 / (4 * Φ_scale)) * plusBohrEpsilon D * 2 * 1 := by
          have h1 : (1 / (4 * Φ_scale)) * plusBohrEpsilon D * ξ ≤ (1 / (4 * Φ_scale)) * plusBohrEpsilon D * 2 :=
            mul_le_mul_of_nonneg_left hξ2 (by positivity)
          exact mul_le_mul h1 hi_le (by positivity) (by positivity)
      _ = (1 / (2 * Φ_scale)) * plusBohrEpsilon D := by field_simp [hΦs.ne']; ring
  have hEp_nn (i : Fin D) : 0 ≤ Ep i := by linarith [hEd_nn i, (hEp_diff i).1]
  have hw_orig_nn (i : Fin D) : 0 ≤ w_orig i := by dsimp [w_orig]; split_ifs; exact (Real.exp_pos _).le; exact le_rfl
  have hw_dark_nn (i : Fin D) : 0 ≤ w_dark i := by dsimp [w_dark]; split_ifs; exact (Real.exp_pos _).le; exact le_rfl
  have hw_plus_nn (i : Fin D) : 0 ≤ w_plus i := by dsimp [w_plus]; split_ifs; exact (Real.exp_pos _).le; exact le_rfl
  have hw_le1 : ∀ x : ℝ, 0 ≤ x → Real.exp (-(β * x)) ≤ 1 := fun x hx =>
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ hx))
  have hZorig_pos : 0 < ∑ j, w_orig j := lt_of_lt_of_le hZm hZ_orig
  have hprior_orig_bnd : ∀ i, 0 ≤ prior_orig i ∧ prior_orig i ≤ 1 / Z_min := by
    intro i
    refine ⟨div_nonneg (hw_orig_nn i) hZorig_pos.le, ?_⟩
    have hw1 : w_orig i ≤ 1 := by dsimp [w_orig]; split_ifs; exact hw_le1 (E i) (hE_nn i); exact zero_le_one
    calc w_orig i / (∑ j, w_orig j)
        ≤ 1 / (∑ j, w_orig j) := div_le_div_of_nonneg_right hw1 hZorig_pos.le
      _ ≤ 1 / Z_min := one_div_le_one_div_of_le hZm hZ_orig
  have hprior_orig_sum : ∑ i, prior_orig i = 1 := by
    dsimp [prior_orig]; rw [← Finset.sum_div, div_self hZorig_pos.ne']
  have hdark_w_l1 : ∑ i : Fin D, |w_dark i - w_orig i| ≤ 2 := by
    have hpt (i : Fin D) : |w_dark i - w_orig i| ≤ if i.val < 2 then (1 : ℝ) else 0 := by
      by_cases hi : i.val < 2
      · rw [if_pos hi]
        have hwd_le1 : w_dark i ≤ 1 := by
          dsimp [w_dark]; split_ifs; exact hw_le1 (Ed i) (hEd_nn i); exact zero_le_one
        have hwo_le1 : w_orig i ≤ 1 := by
          dsimp [w_orig]; split_ifs; exact hw_le1 (E i) (hE_nn i); exact zero_le_one
        rw [abs_le]
        constructor <;> linarith [hw_dark_nn i, hw_orig_nn i]
      · rw [if_neg hi]
        have hEq : Ed i = E i := by simp [Ed, darkBohrEnergy, hi]
        simp [w_dark, w_orig, hEq]
    have hcard2 : (univ.filter (fun i : Fin D => i.val < 2)).card ≤ 2 := by
      let S : Finset (Fin D) := {⟨0, by omega⟩, ⟨1, by omega⟩}
      have hsub : univ.filter (fun i : Fin D => i.val < 2) ⊆ S := by
        intro i hi
        have hlt : i.val < 2 := (Finset.mem_filter.mp hi).2
        have : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0' | h1'
          · left; exact Fin.ext (Nat.lt_one_iff.mp h0')
          · right; exact Fin.ext h1'
        simpa [S] using this
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    calc ∑ i : Fin D, |w_dark i - w_orig i|
        ≤ ∑ i : Fin D, if i.val < 2 then (1 : ℝ) else 0 := Finset.sum_le_sum fun i _ => hpt i
      _ = ((univ.filter (fun i : Fin D => i.val < 2)).card : ℝ) := by simp
      _ ≤ 2 := by exact_mod_cast hcard2
  have hdark_prior_l1 : ∑ i : Fin D, |prior_dark i - prior_orig i| ≤ 4 / Z_min := by
    have h1 := bohr_gibbs_conditioned_prior_l1_diff w_dark w_orig hw_dark_nn hw_orig_nn hZm hZ_dark hZ_orig
    calc ∑ i : Fin D, |prior_dark i - prior_orig i|
        ≤ (2 / Z_min) * ∑ i : Fin D, |w_dark i - w_orig i| := h1
      _ ≤ (2 / Z_min) * 2 := mul_le_mul_of_nonneg_left hdark_w_l1 (by positivity)
      _ = 4 / Z_min := by ring
  have hplus_w_l1 : ∑ i : Fin D, |w_plus i - w_dark i| ≤
      (D : ℝ) * (β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D) +
      ((univ.filter (fun i : Fin D => (pred (Ep i) ↔ ¬ pred (Ed i)))).card : ℝ) := by
    have hpt (i : Fin D) : |w_plus i - w_dark i| ≤
        β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D +
        if (pred (Ep i) ↔ ¬ pred (Ed i)) then (1 : ℝ) else 0 := by
      have heps0 : 0 ≤ β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
      by_cases hp : pred (Ep i) <;> by_cases hd : pred (Ed i)
      · have hnot : ¬ (pred (Ep i) ↔ ¬ pred (Ed i)) := by tauto
        rw [if_neg hnot, add_zero]
        simp only [w_plus, w_dark, if_pos hp, if_pos hd]
        have hle : Real.exp (-(β * Ep i)) ≤ Real.exp (-(β * Ed i)) :=
          Real.exp_le_exp.mpr (by nlinarith [(hEp_diff i).1])
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        have hfac : Real.exp (-(β * Ed i)) - Real.exp (-(β * Ep i)) =
            Real.exp (-(β * Ed i)) * (1 - Real.exp (-(β * (Ep i - Ed i)))) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
        rw [hfac]
        have h1m : 1 - Real.exp (-(β * (Ep i - Ed i))) ≤ β * (Ep i - Ed i) := by
          linarith [Real.add_one_le_exp (-(β * (Ep i - Ed i)))]
        have h1m_nn : 0 ≤ 1 - Real.exp (-(β * (Ep i - Ed i))) := by
          linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ (hEp_diff i).1))]
        calc Real.exp (-(β * Ed i)) * (1 - Real.exp (-(β * (Ep i - Ed i))))
            ≤ 1 * (β * (Ep i - Ed i)) := mul_le_mul (hw_le1 (Ed i) (hEd_nn i)) h1m h1m_nn zero_le_one
          _ = β * (Ep i - Ed i) := one_mul _
          _ ≤ β * ((1 / (2 * Φ_scale)) * plusBohrEpsilon D) := mul_le_mul_of_nonneg_left (hEp_diff i).2 hβ
          _ = β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D := by ring
      · have hcross : (pred (Ep i) ↔ ¬ pred (Ed i)) := by tauto
        rw [if_pos hcross]
        simp only [w_plus, w_dark, if_pos hp, if_neg hd, sub_zero, abs_of_nonneg (Real.exp_pos _).le]
        linarith [hw_le1 (Ep i) (hEp_nn i)]
      · have hcross : (pred (Ep i) ↔ ¬ pred (Ed i)) := by tauto
        rw [if_pos hcross]
        simp only [w_plus, w_dark, if_neg hp, if_pos hd, zero_sub, abs_neg, abs_of_nonneg (Real.exp_pos _).le]
        linarith [hw_le1 (Ed i) (hEd_nn i)]
      · have hnot : ¬ (pred (Ep i) ↔ ¬ pred (Ed i)) := by tauto
        rw [if_neg hnot, add_zero]
        simp only [w_plus, w_dark, if_neg hp, if_neg hd, sub_self, abs_zero]
        exact heps0
    calc ∑ i : Fin D, |w_plus i - w_dark i|
        ≤ ∑ i : Fin D, (β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D +
            if (pred (Ep i) ↔ ¬ pred (Ed i)) then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = (D : ℝ) * (β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D) +
            ((univ.filter (fun i : Fin D => (pred (Ep i) ↔ ¬ pred (Ed i)))).card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp
  have hplus_prior_l1 : ∑ i : Fin D, |prior_plus i - prior_dark i| ≤
      (2 / Z_min) * ((D : ℝ) * (β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D) +
        ((univ.filter (fun i : Fin D => (pred (Ep i) ↔ ¬ pred (Ed i)))).card : ℝ)) :=
    (bohr_gibbs_conditioned_prior_l1_diff w_plus w_dark hw_plus_nn hw_dark_nn hZm hZ_plus hZ_dark).trans
      (mul_le_mul_of_nonneg_left hplus_w_l1 (by positivity))
  have hplus_orig_prior_l1 : ∑ i : Fin D, |prior_plus i - prior_orig i| ≤
      4 / Z_min + (2 / Z_min) * ((D : ℝ) * (β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D) +
        ((univ.filter (fun i : Fin D => (pred (Ep i) ↔ ¬ pred (Ed i)))).card : ℝ)) := by
    have htri : ∑ i : Fin D, |prior_plus i - prior_orig i| ≤
        (∑ i : Fin D, |prior_plus i - prior_dark i|) + ∑ i : Fin D, |prior_dark i - prior_orig i| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => abs_sub_le (prior_plus i) (prior_dark i) (prior_orig i)
    linarith
  have hdark_rec :
      |bohrQuantumRecordExpectation Ed Od g Ω δ prior_dark N Φ -
        bohrQuantumRecordExpectation E Oorig g Ω δ prior_orig N Φ| ≤
      F * (4 / Z_min) +
      3 * F * ((bad_clip ∪ univ.filter (fun i : Fin D => i.val < 2)).card : ℝ) *
        (1 / Z_min) * (1 + g ^ 2 * ‖Oorig‖ ^ 2 * T * Real.exp (T * (g ^ 2 * ‖Oorig‖ ^ 2))) := by
    have h1 := bohr_quantum_record_prior_l1_lip Ed Od (g := g) hΩ hδ hF prior_dark prior_orig N Φ hΦ
    have h2 : |bohrQuantumRecordExpectation Ed Od g Ω δ prior_orig N Φ -
          bohrQuantumRecordExpectation E Oorig g Ω δ prior_orig N Φ| ≤
        3 * F * ((bad_clip ∪ univ.filter (fun i : Fin D => i.val < 2)).card : ℝ) *
          (1 / Z_min) * (1 + g ^ 2 * ‖Oorig‖ ^ 2 * T * Real.exp (T * (g ^ 2 * ‖Oorig‖ ^ 2))) := by
      have hOd_eq : Od = darkBohrCoupling Oorig := selectedBohrCoupling_dark q B
      rw [hOd_eq]
      exact dark_orig_quantum_record_bound hD E Oorig g hΩ hδ (by positivity) hF
        bad_clip hE_pos hE_simple prior_orig hprior_orig_bnd hprior_orig_sum N hT Φ hΦ
    have htri := abs_sub_le
      (bohrQuantumRecordExpectation Ed Od g Ω δ prior_dark N Φ)
      (bohrQuantumRecordExpectation Ed Od g Ω δ prior_orig N Φ)
      (bohrQuantumRecordExpectation E Oorig g Ω δ prior_orig N Φ)
    have h1' : F * ∑ i, |prior_dark i - prior_orig i| ≤ F * (4 / Z_min) :=
      mul_le_mul_of_nonneg_left hdark_prior_l1 hF
    linarith
  have hplus_rec :
      |bohrQuantumRecordExpectation Ep Oplus g Ω δ prior_plus N Φ -
        bohrQuantumRecordExpectation E Oorig g Ω δ prior_orig N Φ| ≤
      F * (4 / Z_min +
        (2 / Z_min) * ((D : ℝ) * (β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D) +
          ((univ.filter (fun i : Fin D => (pred (Ep i) ↔ ¬ pred (Ed i)))).card : ℝ))) +
      F * (T * (2 + δ * (g ^ 2 * ‖Oplus‖ ^ 2) / 2) *
        (g ^ 2 * ‖Od‖ ^ 2 * (1 / (2 * Φ_scale * Ω)) * plusBohrEpsilon D +
          g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2)) +
      L_test * (T * (g ^ 2 * ‖Oorig‖ ^ 2)) * (1 / (2 * Φ_scale)) * plusBohrEpsilon D +
      3 * F * ((bad_clip ∪ univ.filter (fun i : Fin D => i.val < 2)).card : ℝ) *
        (1 / Z_min) * (1 + g ^ 2 * ‖Oorig‖ ^ 2 * T * Real.exp (T * (g ^ 2 * ‖Oorig‖ ^ 2))) := by
    have h1 := bohr_quantum_record_prior_l1_lip Ep Oplus (g := g) hΩ hδ hF prior_plus prior_orig N Φ hΦ
    have h2 := plus_orig_quantum_record_bound hD E B (q := q) (g := g)
      hΦs hΩ hξ hδ (by positivity) hF hL bad_clip hE_pos hE_simple hEp_inj
      prior_orig hprior_orig_bnd hprior_orig_sum N hT Φ hΦ hΦ_lip
    have htri := abs_sub_le
      (bohrQuantumRecordExpectation Ep Oplus g Ω δ prior_plus N Φ)
      (bohrQuantumRecordExpectation Ep Oplus g Ω δ prior_orig N Φ)
      (bohrQuantumRecordExpectation E Oorig g Ω δ prior_orig N Φ)
    have h1' := mul_le_mul_of_nonneg_left hplus_orig_prior_l1 hF
    linarith
  exact ⟨hprior_orig_bnd, hprior_orig_sum, hdark_prior_l1, hplus_prior_l1, hdark_rec, hplus_rec⟩

/-- Continuous piecewise-linear bump equal to `1` on `[c - r, c + r]` and `0` outside `(c - 2r, c + 2r)`. -/
private def intervalEndpointBump (c r x : ℝ) : ℝ :=
  max 0 (min 1 (2 - |x - c| / r))

/-- Continuous interior tent supported in `(a, b)` and equal to `1` on `[a + r, b - r]`. -/
private def intervalInteriorBump (a b r x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - a) / r) ((b - x) / r)))

set_option maxHeartbeats 800000 in
/-- Asymptotic own-prior convergence for interval-conditioned Gibbs priors (`prop:cooling` (vi),
`app_g.tex:194,211-212`): under weak empirical spectral convergence to a finite Borel measure `ν`
with positive limiting Gibbs mass `0 < m_lim = ∫_{Icc a b} exp(-β max(x, 0)) dν` and atomless
endpoints `ν {a} = 0`, `ν {b} = 0` (covering ANY admitted interval `[a, b]`, including `0 ∈ [a, b]`):
1. The boundary-crossing count between `darkBohrEnergy` and `plusBohrEnergy` is `o(D)`:
   `(bdy_card D : ℝ) / D → 0`;
2. All three unnormalized interval partition functions (`Z_orig`, `Z_dark`, `Z_plus`) eventually
   satisfy the linear floor `(m_lim / 2) * D ≤ Z`;
3. Both DARK-vs-ORIGINAL and PLUS-vs-ORIGINAL fixed-horizon quantum Born emission-record
   expectations converge to `0` as `D → ∞` on each model's OWN `[a, b]`-conditioned Gibbs prior. -/
theorem bohr_interval_conditioned_gibbs_prior_tendsto_zero
    (E : ∀ D, Fin D → ℝ) (B : ∀ D, Matrix (Fin D) (Fin D) ℂ)
    {q Φ_scale g Ω β δ_max T M F L_test a b : ℝ}
    (hΦs : 0 < Φ_scale) (hΩ : 0 < Ω) (hβ : 0 ≤ β) (hδm : 0 ≤ δ_max) (hT_nn : 0 ≤ T)
    (_hM : 0 ≤ M) (hF : 0 ≤ F) (hL : 0 ≤ L_test)
    (δ : ℕ → ℝ) (hδ : ∀ D, 0 ≤ δ D ∧ δ D ≤ δ_max)
    (ξ : ℕ → ℝ) (hξ : ∀ D, ξ D ∈ Set.Icc 1 2)
    (hE_nn : ∀ D i, 0 ≤ E D i)
    (bad_clip : ∀ D, Finset (Fin D))
    (hE_pos : ∀ D, 2 ≤ D → ∀ i : Fin D, i ∉ bad_clip D → 2 ≤ i.val → 0 < E D i)
    (hE_simple : ∀ D, 2 ≤ D → ∀ i ∉ bad_clip D, ∀ l, E D l = E D i → l = i)
    (hEp_inj : ∀ D, 2 ≤ D → Function.Injective (plusBohrEnergy (E D) Φ_scale (ξ D)))
    (hbad_lim : Tendsto (fun D => ((bad_clip D).card : ℝ) / (D : ℝ)) atTop (𝓝 0))
    (hO : ∀ D, ‖selectedBohrCoupling q (B D)‖ ≤ M)
    (N : ℕ → ℕ) (hT : ∀ D, (N D : ℝ) * δ D ≤ T)
    (Φ : ∀ D, (Fin (N D) → Option ℝ) → ℝ) (hΦ : ∀ D r, |Φ D r| ≤ F)
    (hΦ_lip : ∀ D, IsBohrRecordLipschitz L_test (Φ D))
    (ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure ν]
    (hweak : ∀ f : ℝ → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      Tendsto (fun D : ℕ => ((D : ℝ)⁻¹) * ∑ i : Fin D, f (E D i)) atTop (𝓝 (∫ x, f x ∂ν)))
    (ha_atom : ν {a} = 0) (hb_atom : ν {b} = 0)
    (hm_pos : 0 < ∫ x, (Set.Icc a b).indicator (fun t => Real.exp (-(β * max t 0))) x ∂ν) :
    let m_lim := ∫ x, (Set.Icc a b).indicator (fun t => Real.exp (-(β * max t 0))) x ∂ν
    let pred (x : ℝ) : Prop := x ∈ Set.Icc a b
    let Ed (D : ℕ) := darkBohrEnergy (E D)
    let Ep (D : ℕ) := plusBohrEnergy (E D) Φ_scale (ξ D)
    let w_orig (D : ℕ) (i : Fin D) := if pred (E D i) then Real.exp (-(β * E D i)) else 0
    let w_dark (D : ℕ) (i : Fin D) := if pred (Ed D i) then Real.exp (-(β * Ed D i)) else 0
    let w_plus (D : ℕ) (i : Fin D) := if pred (Ep D i) then Real.exp (-(β * Ep D i)) else 0
    let prior_orig (D : ℕ) (i : Fin D) := w_orig D i / (∑ j, w_orig D j)
    let prior_dark (D : ℕ) (i : Fin D) := w_dark D i / (∑ j, w_dark D j)
    let prior_plus (D : ℕ) (i : Fin D) := w_plus D i / (∑ j, w_plus D j)
    let bdy_card (D : ℕ) : ℕ := (univ.filter (fun i : Fin D => (pred (Ep D i) ↔ ¬ pred (Ed D i)))).card
    Tendsto (fun D : ℕ => (bdy_card D : ℝ) / (D : ℝ)) atTop (𝓝 0) ∧
    (∀ᶠ D : ℕ in atTop,
      (m_lim / 2) * (D : ℝ) ≤ ∑ j, w_orig D j ∧
      (m_lim / 2) * (D : ℝ) ≤ ∑ j, w_dark D j ∧
      (m_lim / 2) * (D : ℝ) ≤ ∑ j, w_plus D j) ∧
    Tendsto (fun D : ℕ =>
      if 2 ≤ D then
        |bohrQuantumRecordExpectation (Ed D) (selectedBohrCoupling q (darkBohrCoupling (B D)))
            g Ω (δ D) (prior_dark D) (N D) (Φ D) -
          bohrQuantumRecordExpectation (E D) (selectedBohrCoupling q (B D))
            g Ω (δ D) (prior_orig D) (N D) (Φ D)|
      else 0) atTop (𝓝 0) ∧
    Tendsto (fun D : ℕ =>
      if 2 ≤ D then
        |bohrQuantumRecordExpectation (Ep D) (selectedBohrCoupling q (plusBohrCoupling (B D)))
            g Ω (δ D) (prior_plus D) (N D) (Φ D) -
          bohrQuantumRecordExpectation (E D) (selectedBohrCoupling q (B D))
            g Ω (δ D) (prior_orig D) (N D) (Φ D)|
      else 0) atTop (𝓝 0) := by
  intro m_lim pred Ed Ep w_orig w_dark w_plus prior_orig prior_dark prior_plus bdy_card
  have hEp_diff : ∀ D : ℕ, 2 ≤ D → ∀ i : Fin D,
      0 ≤ Ep D i - Ed D i ∧ Ep D i - Ed D i ≤ (1 / (2 * Φ_scale)) * plusBohrEpsilon D := by
    intro D hD i
    have hdiff : Ep D i - Ed D i =
        (1 / (4 * Φ_scale)) * plusBohrEpsilon D * ξ D * ((i.val : ℝ) / (D : ℝ)) := by
      dsimp [Ep, Ed, plusBohrEnergy]; ring
    rw [hdiff]
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hi_le : (i.val : ℝ) / (D : ℝ) ≤ 1 := (div_le_one hDpos).mpr (by exact_mod_cast i.isLt.le)
    have hξ0 : 0 ≤ ξ D := by linarith [(hξ D).1]
    have hξ2 : ξ D ≤ 2 := (hξ D).2
    have heps0 : 0 ≤ plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
    refine ⟨by positivity, ?_⟩
    calc (1 / (4 * Φ_scale)) * plusBohrEpsilon D * ξ D * ((i.val : ℝ) / (D : ℝ))
        ≤ (1 / (4 * Φ_scale)) * plusBohrEpsilon D * 2 * 1 := by
          have h1 : (1 / (4 * Φ_scale)) * plusBohrEpsilon D * ξ D ≤
              (1 / (4 * Φ_scale)) * plusBohrEpsilon D * 2 :=
            mul_le_mul_of_nonneg_left hξ2 (by positivity)
          exact mul_le_mul h1 hi_le (by positivity) (by positivity)
      _ = (1 / (2 * Φ_scale)) * plusBohrEpsilon D := by field_simp [hΦs.ne']; ring
  -- Step 1: Atomlessness at c gives ∫ intervalEndpointBump c (1/(n+1)) dν → 0
  have hbump_lim : ∀ c : ℝ, ν {c} = 0 →
      Tendsto (fun k : ℕ => ∫ x, intervalEndpointBump c (1 / ((k : ℝ) + 1)) x ∂ν) atTop (𝓝 0) := by
    intro c hc_atom
    have hzero : ∫ x, (0 : ℝ) ∂ν = 0 := MeasureTheory.integral_zero ℝ ℝ
    rw [← hzero]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
      (MeasureTheory.integrable_const 1) ?_ ?_
    · intro k
      refine Continuous.aestronglyMeasurable ?_
      unfold intervalEndpointBump
      exact continuous_const.max (continuous_const.min (continuous_const.sub
        (((continuous_id.sub continuous_const).abs).div_const _)))
    · intro k
      refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)
    · have hne_ae : ∀ᵐ x ∂ν, x ≠ c := by
        rw [MeasureTheory.ae_iff]
        simpa using hc_atom
      filter_upwards [hne_ae] with x hxc
      have hd_pos : 0 < |x - c| := abs_pos.mpr (sub_ne_zero.mpr hxc)
      have hdiv : Tendsto (fun k : ℕ => |x - c| / (1 / ((k : ℝ) + 1))) atTop atTop := by
        have h1 : Tendsto (fun k : ℕ => |x - c| * ((k : ℝ) + 1)) atTop atTop :=
          Filter.Tendsto.const_mul_atTop hd_pos
            (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
        refine h1.congr fun k => ?_
        rw [one_div, div_inv_eq_mul]
      have hev : ∀ᶠ k : ℕ in atTop, (2 : ℝ) ≤ |x - c| / (1 / ((k : ℝ) + 1)) :=
        hdiv.eventually_ge_atTop 2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with k hk
      unfold intervalEndpointBump
      have hle0 : 2 - |x - c| / (1 / ((k : ℝ) + 1)) ≤ 0 := by linarith
      have hmin : min (1 : ℝ) (2 - |x - c| / (1 / ((k : ℝ) + 1))) =
          2 - |x - c| / (1 / ((k : ℝ) + 1)) := min_eq_right (by linarith)
      rw [hmin, max_eq_left hle0]
  -- Step 2: o(D) boundary crossings: (bdy_card D : ℝ) / D → 0
  have hbdy_lim : Tendsto (fun D : ℕ => (bdy_card D : ℝ) / (D : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ha_ev := (Metric.tendsto_atTop.mp (hbump_lim a ha_atom)) (ε / 4) (by linarith)
    have hb_ev := (Metric.tendsto_atTop.mp (hbump_lim b hb_atom)) (ε / 4) (by linarith)
    rcases ha_ev with ⟨ka, hka⟩
    rcases hb_ev with ⟨kb, hkb⟩
    let k0 : ℕ := max ka kb
    let r : ℝ := 1 / ((k0 : ℝ) + 1)
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hIa : ∫ x, intervalEndpointBump a r x ∂ν < ε / 4 := by
      have h := hka k0 (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.integral_nonneg fun _ => le_max_left _ _)] at h
      exact h
    have hIb : ∫ x, intervalEndpointBump b r x ∂ν < ε / 4 := by
      have h := hkb k0 (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.integral_nonneg fun _ => le_max_left _ _)] at h
      exact h
    let χ : ℝ → ℝ := fun x => intervalEndpointBump a r x + intervalEndpointBump b r x
    have hχ_cont : Continuous χ := by
      unfold χ intervalEndpointBump
      exact (continuous_const.max (continuous_const.min (continuous_const.sub
        (((continuous_id.sub continuous_const).abs).div_const r)))).add
        (continuous_const.max (continuous_const.min (continuous_const.sub
        (((continuous_id.sub continuous_const).abs).div_const r))))
    have hχ_bnd : ∃ C : ℝ, ∀ x, |χ x| ≤ C := by
      refine ⟨2, fun x => ?_⟩
      have h1 : 0 ≤ intervalEndpointBump a r x := le_max_left _ _
      have h2 : intervalEndpointBump a r x ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have h3 : 0 ≤ intervalEndpointBump b r x := le_max_left _ _
      have h4 : intervalEndpointBump b r x ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [abs_of_nonneg (by dsimp [χ]; linarith)]
      dsimp [χ]; linarith
    have hχ_int_lt : ∫ x, χ x ∂ν < ε / 2 := by
      have hia : MeasureTheory.Integrable (intervalEndpointBump a r) ν :=
        (MeasureTheory.integrable_const (1 : ℝ)).mono'
          (Continuous.aestronglyMeasurable <| by
            unfold intervalEndpointBump
            exact continuous_const.max (continuous_const.min (continuous_const.sub
              (((continuous_id.sub continuous_const).abs).div_const r))))
          (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
            exact max_le zero_le_one (min_le_left _ _))
      have hib : MeasureTheory.Integrable (intervalEndpointBump b r) ν :=
        (MeasureTheory.integrable_const (1 : ℝ)).mono'
          (Continuous.aestronglyMeasurable <| by
            unfold intervalEndpointBump
            exact continuous_const.max (continuous_const.min (continuous_const.sub
              (((continuous_id.sub continuous_const).abs).div_const r))))
          (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
            exact max_le zero_le_one (min_le_left _ _))
      rw [show (∫ x, χ x ∂ν) = (∫ x, intervalEndpointBump a r x ∂ν) +
          ∫ x, intervalEndpointBump b r x ∂ν from MeasureTheory.integral_add hia hib]
      linarith
    have hweak_χ := (Metric.tendsto_atTop.mp (hweak χ hχ_cont hχ_bnd)) (ε / 4) (by linarith)
    rcases hweak_χ with ⟨D1, hD1⟩
    have heps_ev := (Metric.tendsto_atTop.mp
      ((tendsto_const_nhds (x := 1 / (2 * Φ_scale))).mul plusBohrEpsilon_tendsto_zero)) r hr_pos
    rcases heps_ev with ⟨D2, hD2⟩
    have h2D_ev := (Metric.tendsto_atTop.mp
      ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)))
      (ε / 4) (by linarith)
    rcases h2D_ev with ⟨D3, hD3⟩
    refine ⟨max (max D1 D2) (max D3 2), fun D hD => ?_⟩
    have hD_ge1 : D1 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
    have hD_ge2 : D2 ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
    have hD_ge3 : D3 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD
    have hD_ge2n : 2 ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hstep_lt : (1 / (2 * Φ_scale)) * plusBohrEpsilon D < r := by
      have h := hD2 D hD_ge2
      have hnn : 0 ≤ (1 / (2 * Φ_scale)) * plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
      rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg hnn] at h
      exact h
    -- For every i ≥ 2 that crosses [a, b], E D i = Ed D i is within r of a or b, so χ(E D i) ≥ 1!
    have hpt_cross : ∀ i : Fin D,
        (if (pred (Ep D i) ↔ ¬ pred (Ed D i)) then (1 : ℝ) else 0) ≤
          (if i.val < 2 then (1 : ℝ) else 0) + χ (E D i) := by
      intro i
      have hχ_nn : 0 ≤ χ (E D i) := add_nonneg (le_max_left _ _) (le_max_left _ _)
      by_cases hi2 : i.val < 2
      · rw [if_pos hi2]; split_ifs <;> linarith
      · rw [if_neg hi2, zero_add]
        have hEd_eq : Ed D i = E D i := by simp [Ed, darkBohrEnergy, hi2]
        by_cases hcross : (pred (Ep D i) ↔ ¬ pred (Ed D i))
        · rw [if_pos hcross]
          have ⟨hd0, hd1⟩ := hEp_diff D hD_ge2n i
          have hdiff_lt : Ep D i - E D i < r := by rw [← hEd_eq]; linarith
          have hnear : |E D i - a| ≤ r ∨ |E D i - b| ≤ r := by
            rw [hEd_eq] at hcross
            by_cases h1 : pred (E D i)
            · have h2 : ¬ pred (Ep D i) := by tauto
              simp only [pred, Set.mem_Icc, not_and_or, not_le] at h1 h2
              rcases h2 with hlt_a | hgt_b
              · linarith
              · right; rw [abs_le]; constructor <;> linarith
            · have h2 : pred (Ep D i) := by tauto
              simp only [pred, Set.mem_Icc, not_and_or, not_le] at h1 h2
              rcases h1 with hlt_a | hgt_b
              · left; rw [abs_le]; constructor <;> linarith
              · linarith
          rcases hnear with ha_near | hb_near
          · have h1 : intervalEndpointBump a r (E D i) = 1 := by
              unfold intervalEndpointBump
              have hdiv_le : |E D i - a| / r ≤ 1 := (div_le_one hr_pos).mpr ha_near
              have hmin : min (1 : ℝ) (2 - |E D i - a| / r) = 1 := min_eq_left (by linarith)
              rw [hmin, max_eq_right zero_le_one]
            dsimp [χ]
            have h2 : 0 ≤ intervalEndpointBump b r (E D i) := le_max_left _ _
            linarith
          · have h1 : intervalEndpointBump b r (E D i) = 1 := by
              unfold intervalEndpointBump
              have hdiv_le : |E D i - b| / r ≤ 1 := (div_le_one hr_pos).mpr hb_near
              have hmin : min (1 : ℝ) (2 - |E D i - b| / r) = 1 := min_eq_left (by linarith)
              rw [hmin, max_eq_right zero_le_one]
            dsimp [χ]
            have h2 : 0 ≤ intervalEndpointBump a r (E D i) := le_max_left _ _
            linarith
        · rw [if_neg hcross]; exact hχ_nn
    have hcard_le : (bdy_card D : ℝ) ≤ 2 + ∑ i : Fin D, χ (E D i) := by
      have hcard2 : ((univ.filter (fun i : Fin D => i.val < 2)).card : ℝ) ≤ 2 := by
        let S2 : Finset (Fin D) := {⟨0, by omega⟩, ⟨1, by omega⟩}
        have hsub : univ.filter (fun i : Fin D => i.val < 2) ⊆ S2 := by
          intro i hi
          have hlt : i.val < 2 := (Finset.mem_filter.mp hi).2
          have : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0' | h1'
            · left; exact Fin.ext (Nat.lt_one_iff.mp h0')
            · right; exact Fin.ext h1'
          simpa [S2] using this
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two
      have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt_cross i
      rw [Finset.sum_add_distrib] at hsum_le
      have hbdy_eq : (bdy_card D : ℝ) =
          ∑ i : Fin D, if (pred (Ep D i) ↔ ¬ pred (Ed D i)) then (1 : ℝ) else 0 := by
        dsimp [bdy_card]; simp
      have h2_eq : (∑ i : Fin D, if i.val < 2 then (1 : ℝ) else 0) =
          ((univ.filter (fun i : Fin D => i.val < 2)).card : ℝ) := by simp
      linarith
    have hdiv_le : (bdy_card D : ℝ) / (D : ℝ) ≤
        2 * (D : ℝ)⁻¹ + (D : ℝ)⁻¹ * ∑ i : Fin D, χ (E D i) := by
      rw [div_eq_inv_mul]
      calc (D : ℝ)⁻¹ * (bdy_card D : ℝ)
          ≤ (D : ℝ)⁻¹ * (2 + ∑ i : Fin D, χ (E D i)) :=
            mul_le_mul_of_nonneg_left hcard_le (by positivity)
        _ = 2 * (D : ℝ)⁻¹ + (D : ℝ)⁻¹ * ∑ i : Fin D, χ (E D i) := by ring
    have hweak_bnd := hD1 D hD_ge1
    rw [Real.dist_eq, abs_lt] at hweak_bnd
    have h2_bnd := hD3 D hD_ge3
    simp only [Function.comp_apply, Real.dist_eq, mul_zero, sub_zero] at h2_bnd
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * (D : ℝ)⁻¹)] at h2_bnd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    linarith
  -- Step 3: Eventual linear partition floor `(m_lim / 2) * D ≤ Z_orig, Z_dark, Z_plus`
  have hab_lt : a < b := by
    by_contra hnot
    push_neg at hnot
    have hsub : Set.Icc a b ⊆ ({a} : Set ℝ) := by
      intro x hx
      have : x = a := le_antisymm (hx.2.trans hnot) hx.1
      simpa using this
    have hnull : ν (Set.Icc a b) = 0 := MeasureTheory.measure_mono_null hsub ha_atom
    have hae : (Set.Icc a b).indicator (fun t => Real.exp (-(β * max t 0))) =ᵐ[ν] 0 := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
      have hsub2 : {x | (Set.Icc a b).indicator (fun t => Real.exp (-(β * max t 0))) x ≠ 0} ⊆ Set.Icc a b := by
        intro x hx
        by_contra hnotx
        exact hx (Set.indicator_of_notMem hnotx _)
      exact MeasureTheory.measure_mono_null hsub2 hnull
    have hm0 : m_lim = 0 := by
      dsimp [m_lim]
      rw [MeasureTheory.integral_congr_ae hae]
      simp
    linarith
  have hinterior_lim :
      Tendsto (fun k : ℕ =>
        ∫ x, intervalInteriorBump a b (1 / ((k : ℝ) + 1)) x * Real.exp (-(β * max x 0)) ∂ν)
        atTop (𝓝 m_lim) := by
    have hae_ioo : (Set.Ioo a b).indicator (fun t => Real.exp (-(β * max t 0))) =ᵐ[ν]
        (Set.Icc a b).indicator (fun t => Real.exp (-(β * max t 0))) := by
      have hne_ae : ∀ᵐ x ∂ν, x ≠ a ∧ x ≠ b := by
        have h1 : ∀ᵐ x ∂ν, x ≠ a := by rw [MeasureTheory.ae_iff]; simpa using ha_atom
        have h2 : ∀ᵐ x ∂ν, x ≠ b := by rw [MeasureTheory.ae_iff]; simpa using hb_atom
        exact h1.and h2
      filter_upwards [hne_ae] with x ⟨hxa, hxb⟩
      by_cases hx : x ∈ Set.Icc a b
      · have hioo : x ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hx.1 hxa.symm, lt_of_le_of_ne hx.2 hxb⟩
        simp [hx, hioo]
      · have hioo : x ∉ Set.Ioo a b := fun h => hx (Set.Ioo_subset_Icc_self h)
        simp [hx, hioo]
    have hm_ioo : m_lim = ∫ x, (Set.Ioo a b).indicator (fun t => Real.exp (-(β * max t 0))) x ∂ν := by
      dsimp [m_lim]; exact (MeasureTheory.integral_congr_ae hae_ioo).symm
    rw [hm_ioo]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
      (MeasureTheory.integrable_const 1) ?_ ?_
    · intro k
      refine Continuous.aestronglyMeasurable ?_
      unfold intervalInteriorBump
      exact (continuous_const.max (continuous_const.min
        (((continuous_id.sub continuous_const).div_const _).min
          ((continuous_const.sub continuous_id).div_const _)))).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const)).neg)
    · intro k
      refine Filter.Eventually.of_forall fun x => ?_
      have h1 : 0 ≤ intervalInteriorBump a b (1 / ((k : ℝ) + 1)) x := le_max_left _ _
      have h2 : intervalInteriorBump a b (1 / ((k : ℝ) + 1)) x ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have h3 : 0 ≤ Real.exp (-(β * max x 0)) := (Real.exp_pos _).le
      have h4 : Real.exp (-(β * max x 0)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ (le_max_right _ _)))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h3)]
      nlinarith
    · refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ Set.Ioo a b
      · rw [Set.indicator_of_mem hx]
        have hpos : 0 < min (x - a) (b - x) := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
        have hdiv : Tendsto (fun k : ℕ => min (x - a) (b - x) * ((k : ℝ) + 1)) atTop atTop :=
          Filter.Tendsto.const_mul_atTop hpos
            (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
        have hev : ∀ᶠ k : ℕ in atTop, (1 : ℝ) ≤ min (x - a) (b - x) * ((k : ℝ) + 1) :=
          hdiv.eventually_ge_atTop 1
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with k hk
        have hxa : 1 ≤ (x - a) / (1 / ((k : ℝ) + 1)) := by
          rw [one_div, div_inv_eq_mul]; exact hk.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
        have hbx : 1 ≤ (b - x) / (1 / ((k : ℝ) + 1)) := by
          rw [one_div, div_inv_eq_mul]; exact hk.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
        have h1 : intervalInteriorBump a b (1 / ((k : ℝ) + 1)) x = 1 := by
          unfold intervalInteriorBump
          rw [min_eq_left (le_min hxa hbx), max_eq_right zero_le_one]
        rw [h1, one_mul]
      · rw [Set.indicator_of_notMem hx]
        have h0 : ∀ k : ℕ, intervalInteriorBump a b (1 / ((k : ℝ) + 1)) x = 0 := by
          intro k
          unfold intervalInteriorBump
          have hle0 : min ((x - a) / (1 / ((k : ℝ) + 1))) ((b - x) / (1 / ((k : ℝ) + 1))) ≤ 0 := by
            simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
            rcases hx with hxa | hbx
            · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
            · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
          rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
        simp_rw [h0, zero_mul]
        exact tendsto_const_nhds
  have hZ_floor : ∀ᶠ D : ℕ in atTop,
      (m_lim / 2) * (D : ℝ) ≤ ∑ j, w_orig D j ∧
      (m_lim / 2) * (D : ℝ) ≤ ∑ j, w_dark D j ∧
      (m_lim / 2) * (D : ℝ) ≤ ∑ j, w_plus D j := by
    have hk_ev := (Metric.tendsto_atTop.mp hinterior_lim) (m_lim / 4) (by linarith)
    rcases hk_ev with ⟨k0, hk0⟩
    let r : ℝ := 1 / ((k0 : ℝ) + 1)
    let φ : ℝ → ℝ := fun x => intervalInteriorBump a b r x * Real.exp (-(β * max x 0))
    have hφ_int : (3 / 4 : ℝ) * m_lim < ∫ x, φ x ∂ν := by
      have h := hk0 k0 le_rfl
      rw [Real.dist_eq, abs_lt] at h
      linarith
    have hφ_cont : Continuous φ := by
      unfold φ intervalInteriorBump
      exact (continuous_const.max (continuous_const.min
        (((continuous_id.sub continuous_const).div_const r).min
          ((continuous_const.sub continuous_id).div_const r)))).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const)).neg)
    have hφ_bnd : ∃ C : ℝ, ∀ x, |φ x| ≤ C := by
      refine ⟨1, fun x => ?_⟩
      have h1 : 0 ≤ intervalInteriorBump a b r x := le_max_left _ _
      have h2 : intervalInteriorBump a b r x ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have h3 : 0 ≤ Real.exp (-(β * max x 0)) := (Real.exp_pos _).le
      have h4 : Real.exp (-(β * max x 0)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ (le_max_right _ _)))
      rw [abs_of_nonneg (mul_nonneg h1 h3)]
      nlinarith
    have hφ_le_w : ∀ D (i : Fin D), φ (E D i) ≤ w_orig D i := by
      intro D i
      have hmax : max (E D i) 0 = E D i := max_eq_left (hE_nn D i)
      by_cases hmem : pred (E D i)
      · dsimp [w_orig, φ]; rw [if_pos hmem, hmax]
        have h2 : intervalInteriorBump a b r (E D i) ≤ 1 := max_le zero_le_one (min_le_left _ _)
        nlinarith [(Real.exp_pos (-(β * E D i))).le]
      · dsimp [w_orig, φ]; rw [if_neg hmem]
        have h0 : intervalInteriorBump a b r (E D i) = 0 := by
          unfold intervalInteriorBump
          have hr_pos : 0 < r := by dsimp [r]; positivity
          simp only [pred, Set.mem_Icc, not_and_or, not_le] at hmem
          have hle0 : min ((E D i - a) / r) ((b - E D i) / r) ≤ 0 := by
            rcases hmem with h1 | h2
            · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hr_pos.le)
            · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hr_pos.le)
          rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
        rw [h0, zero_mul]
    have hweak_φ := (hweak φ hφ_cont hφ_bnd).eventually (lt_mem_nhds hφ_int)
    have h2D_lim : Tendsto (fun D : ℕ => (2 : ℝ) * (D : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have heps_lim : Tendsto (fun D : ℕ => β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := β * (1 / (2 * Φ_scale)))).mul plusBohrEpsilon_tendsto_zero
    have h2D_ev := h2D_lim.eventually (gt_mem_nhds (show 0 < m_lim / 12 by linarith))
    have heps_ev := heps_lim.eventually (gt_mem_nhds (show 0 < m_lim / 12 by linarith))
    have hbdy_ev := hbdy_lim.eventually (gt_mem_nhds (show 0 < m_lim / 12 by linarith))
    filter_upwards [Filter.eventually_ge_atTop 2, hweak_φ, h2D_ev, heps_ev, hbdy_ev] with
      D hD hφD h2D hepsD hbdyD
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hZorig : (3 / 4 : ℝ) * m_lim * (D : ℝ) ≤ ∑ j, w_orig D j := by
      have h1 : (3 / 4 : ℝ) * m_lim ≤ (D : ℝ)⁻¹ * ∑ j, w_orig D j :=
        hφD.le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hφ_le_w D j) (by positivity))
      have h2 := mul_le_mul_of_nonneg_right h1 hDpos.le
      rw [mul_assoc, inv_mul_eq_div, div_mul_cancel₀ _ hDpos.ne'] at h2
      linarith
    -- |Z_dark - Z_orig| ≤ 2
    have hZdark_diff : |∑ j, w_dark D j - ∑ j, w_orig D j| ≤ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ i : Fin D, |w_dark D i - w_orig D i| ≤ if i.val < 2 then (1 : ℝ) else 0 := by
        intro i
        by_cases hi : i.val < 2
        · rw [if_pos hi]
          have hEd_nn : 0 ≤ Ed D i := by simp [Ed, darkBohrEnergy, hi]
          have h1 : 0 ≤ w_dark D i ∧ w_dark D i ≤ 1 := by
            dsimp [w_dark]; split_ifs
            · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ hEd_nn))⟩
            · exact ⟨le_rfl, zero_le_one⟩
          have h2 : 0 ≤ w_orig D i ∧ w_orig D i ≤ 1 := by
            dsimp [w_orig]; split_ifs
            · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ (hE_nn D i)))⟩
            · exact ⟨le_rfl, zero_le_one⟩
          rw [abs_le]; constructor <;> linarith
        · rw [if_neg hi]
          have hEq : Ed D i = E D i := by simp [Ed, darkBohrEnergy, hi]
          simp [w_dark, w_orig, hEq]
      have hcard2 : ((univ.filter (fun i : Fin D => i.val < 2)).card : ℝ) ≤ 2 := by
        let S2 : Finset (Fin D) := {⟨0, by omega⟩, ⟨1, by omega⟩}
        have hsub : univ.filter (fun i : Fin D => i.val < 2) ⊆ S2 := by
          intro i hi
          have hlt : i.val < 2 := (Finset.mem_filter.mp hi).2
          have : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0' | h1'
            · left; exact Fin.ext (Nat.lt_one_iff.mp h0')
            · right; exact Fin.ext h1'
          simpa [S2] using this
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two
      calc ∑ i : Fin D, |w_dark D i - w_orig D i|
          ≤ ∑ i : Fin D, if i.val < 2 then (1 : ℝ) else 0 := Finset.sum_le_sum fun i _ => hpt i
        _ = ((univ.filter (fun i : Fin D => i.val < 2)).card : ℝ) := by simp
        _ ≤ 2 := hcard2
    -- |Z_plus - Z_dark| ≤ D * (β * (1 / (2 Φ_scale)) * plusBohrEpsilon D) + bdy_card D
    have hZplus_diff : |∑ j, w_plus D j - ∑ j, w_dark D j| ≤
        (D : ℝ) * (β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D) + (bdy_card D : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ i : Fin D, |w_plus D i - w_dark D i| ≤
          β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D +
            if (pred (Ep D i) ↔ ¬ pred (Ed D i)) then (1 : ℝ) else 0 := by
        intro i
        have hEd_nn : 0 ≤ Ed D i := by dsimp [Ed, darkBohrEnergy]; split_ifs; exact le_rfl; exact hE_nn D i
        have hEp_nn : 0 ≤ Ep D i := by linarith [(hEp_diff D hD i).1]
        have heps0 : 0 ≤ β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
        by_cases hp : pred (Ep D i) <;> by_cases hd : pred (Ed D i)
        · have hnot : ¬ (pred (Ep D i) ↔ ¬ pred (Ed D i)) := by tauto
          rw [if_neg hnot, add_zero]
          simp only [w_plus, w_dark, if_pos hp, if_pos hd]
          have hle : Real.exp (-(β * Ep D i)) ≤ Real.exp (-(β * Ed D i)) :=
            Real.exp_le_exp.mpr (by nlinarith [(hEp_diff D hD i).1])
          rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          have hfac : Real.exp (-(β * Ed D i)) - Real.exp (-(β * Ep D i)) =
              Real.exp (-(β * Ed D i)) * (1 - Real.exp (-(β * (Ep D i - Ed D i)))) := by
            rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
          rw [hfac]
          have h1m : 1 - Real.exp (-(β * (Ep D i - Ed D i))) ≤ β * (Ep D i - Ed D i) := by
            linarith [Real.add_one_le_exp (-(β * (Ep D i - Ed D i)))]
          have h1m_nn : 0 ≤ 1 - Real.exp (-(β * (Ep D i - Ed D i))) := by
            linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ (hEp_diff D hD i).1))]
          have hwd1 : Real.exp (-(β * Ed D i)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ hEd_nn))
          calc Real.exp (-(β * Ed D i)) * (1 - Real.exp (-(β * (Ep D i - Ed D i))))
              ≤ 1 * (β * (Ep D i - Ed D i)) := mul_le_mul hwd1 h1m h1m_nn zero_le_one
            _ = β * (Ep D i - Ed D i) := one_mul _
            _ ≤ β * ((1 / (2 * Φ_scale)) * plusBohrEpsilon D) :=
                mul_le_mul_of_nonneg_left (hEp_diff D hD i).2 hβ
            _ = β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D := by ring
        · have hcross : (pred (Ep D i) ↔ ¬ pred (Ed D i)) := by tauto
          rw [if_pos hcross]; simp only [w_plus, w_dark, if_pos hp, if_neg hd, sub_zero,
            abs_of_nonneg (Real.exp_pos _).le]
          linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ hEp_nn))]
        · have hcross : (pred (Ep D i) ↔ ¬ pred (Ed D i)) := by tauto
          rw [if_pos hcross]; simp only [w_plus, w_dark, if_neg hp, if_pos hd, zero_sub, abs_neg,
            abs_of_nonneg (Real.exp_pos _).le]
          linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ hEd_nn))]
        · have hnot : ¬ (pred (Ep D i) ↔ ¬ pred (Ed D i)) := by tauto
          rw [if_neg hnot, add_zero]; simp only [w_plus, w_dark, if_neg hp, if_neg hd, sub_self, abs_zero]
          exact heps0
      calc ∑ i : Fin D, |w_plus D i - w_dark D i|
          ≤ ∑ i : Fin D, (β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D +
              if (pred (Ep D i) ↔ ¬ pred (Ed D i)) then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun i _ => hpt i
        _ = (D : ℝ) * (β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D) + (bdy_card D : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]; dsimp [bdy_card]; simp
    have h2_lt : (2 : ℝ) < (m_lim / 12) * (D : ℝ) := by
      have := mul_lt_mul_of_pos_right h2D hDpos
      rwa [mul_assoc, inv_mul_cancel₀ hDpos.ne', mul_one] at this
    have heps_lt : (D : ℝ) * (β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D) < (m_lim / 12) * (D : ℝ) := by
      have := mul_lt_mul_of_pos_left hepsD hDpos
      linarith
    have hbdy_lt : (bdy_card D : ℝ) < (m_lim / 12) * (D : ℝ) := by
      have := mul_lt_mul_of_pos_right hbdyD hDpos
      rwa [div_mul_cancel₀ _ hDpos.ne'] at this
    have hZdark_lb : ∑ j, w_orig D j - 2 ≤ ∑ j, w_dark D j := by linarith [(abs_le.mp hZdark_diff).1]
    have hZplus_lb : ∑ j, w_dark D j - ((D : ℝ) * (β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D) + (bdy_card D : ℝ)) ≤
        ∑ j, w_plus D j := by linarith [(abs_le.mp hZplus_diff).1]
    refine ⟨by linarith, by linarith, by linarith⟩
  -- Step 4: Compose with `bohr_interval_conditioned_gibbs_prior_record_bound` for DARK & PLUS limits!
  let Corig := g ^ 2 * M ^ 2
  let Mplus := M + |selectedBohrCouplingScale q|
  let Cplus := g ^ 2 * Mplus ^ 2
  let invD (D : ℕ) : ℝ := (D : ℝ)⁻¹
  have hinvD_lim : Tendsto invD atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hbad_tot_lim : Tendsto (fun D : ℕ =>
      (((bad_clip D).card + 2 : ℕ) : ℝ) * (2 / m_lim * invD D)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun D : ℕ => ((bad_clip D).card : ℝ) / (D : ℝ) + 2 * invD D) atTop (𝓝 0) := by
      simpa using hbad_lim.add ((tendsto_const_nhds (x := (2 : ℝ))).mul hinvD_lim)
    have h2 := (tendsto_const_nhds (x := 2 / m_lim)).mul h1
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with D hD
    have hDne : (D : ℝ) ≠ 0 := by positivity
    dsimp [invD]; push_cast; field_simp [hDne, hm_pos.ne']
  have hdark_lim : Tendsto (fun D : ℕ =>
      if 2 ≤ D then
        |bohrQuantumRecordExpectation (Ed D) (selectedBohrCoupling q (darkBohrCoupling (B D)))
            g Ω (δ D) (prior_dark D) (N D) (Φ D) -
          bohrQuantumRecordExpectation (E D) (selectedBohrCoupling q (B D))
            g Ω (δ D) (prior_orig D) (N D) (Φ D)|
      else 0) atTop (𝓝 0) := by
    let ub (D : ℕ) : ℝ :=
      F * (8 / m_lim * invD D) +
      3 * F * ((((bad_clip D).card + 2 : ℕ) : ℝ) * (2 / m_lim * invD D)) *
        (1 + Corig * T * Real.exp (T * Corig))
    have hub_lim : Tendsto ub atTop (𝓝 0) := by
      have hA := (tendsto_const_nhds (x := F)).mul
        ((tendsto_const_nhds (x := 8 / m_lim)).mul hinvD_lim)
      have hB := ((tendsto_const_nhds (x := 3 * F)).mul hbad_tot_lim).mul
        (tendsto_const_nhds (x := 1 + Corig * T * Real.exp (T * Corig)))
      simpa [ub] using hA.add hB
    refine squeeze_zero' (Filter.Eventually.of_forall fun D => by split_ifs; exact abs_nonneg _; exact le_rfl)
      ?_ hub_lim
    filter_upwards [Filter.eventually_ge_atTop 2, hZ_floor] with D hD ⟨hZo, hZd, hZp⟩
    rw [if_pos hD]
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hZm : 0 < (m_lim / 2) * (D : ℝ) := by positivity
    have hb := bohr_interval_conditioned_gibbs_prior_record_bound hD (E D) (B D) (q := q) (g := g)
      hΦs hΩ (hξ D) hβ (hδ D).1 hZm hF hL (hE_nn D) (bad_clip D) (hE_pos D hD) (hE_simple D hD)
      (hEp_inj D hD) pred hZo hZd hZp (N D) (hT D) (Φ D) (hΦ D) (hΦ_lip D)
    have h4Z : 4 / ((m_lim / 2) * (D : ℝ)) = 8 / m_lim * invD D := by
      dsimp [invD]; field_simp [hm_pos.ne', hDpos.ne']; ring
    have h1Z : 1 / ((m_lim / 2) * (D : ℝ)) = 2 / m_lim * invD D := by
      dsimp [invD]; field_simp [hm_pos.ne', hDpos.ne']
    have hcard_le : ((bad_clip D ∪ univ.filter (fun i : Fin D => i.val < 2)).card : ℝ) ≤
        (((bad_clip D).card + 2 : ℕ) : ℝ) := by
      have h2 : (univ.filter (fun i : Fin D => i.val < 2)).card ≤ 2 := by
        let S2 : Finset (Fin D) := {⟨0, by omega⟩, ⟨1, by omega⟩}
        have hsub : univ.filter (fun i : Fin D => i.val < 2) ⊆ S2 := by
          intro i hi
          have hlt : i.val < 2 := (Finset.mem_filter.mp hi).2
          have : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0' | h1'
            · left; exact Fin.ext (Nat.lt_one_iff.mp h0')
            · right; exact Fin.ext h1'
          simpa [S2] using this
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left h2 _)
    have hCorig_le : g ^ 2 * ‖selectedBohrCoupling q (B D)‖ ^ 2 ≤ Corig :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hO D) 2) (sq_nonneg g)
    have hfac_le : 1 + g ^ 2 * ‖selectedBohrCoupling q (B D)‖ ^ 2 * T *
          Real.exp (T * (g ^ 2 * ‖selectedBohrCoupling q (B D)‖ ^ 2)) ≤
        1 + Corig * T * Real.exp (T * Corig) := by
      have h1 := mul_le_mul_of_nonneg_right hCorig_le hT_nn
      have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hCorig_le hT_nn)
      have h3 := mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg (by dsimp [Corig]; positivity) hT_nn)
      linarith
    have hstep := hb.2.2.2.2.1
    rw [h4Z, h1Z] at hstep
    refine hstep.trans (add_le_add le_rfl ?_)
    have hA : 3 * F * ((bad_clip D ∪ univ.filter (fun i : Fin D => i.val < 2)).card : ℝ) *
          (2 / m_lim * invD D) ≤
        3 * F * ((((bad_clip D).card + 2 : ℕ) : ℝ) * (2 / m_lim * invD D)) := by
      have hnn : 0 ≤ 2 / m_lim * invD D := by dsimp [invD]; positivity
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcard_le (by positivity : 0 ≤ 3 * F)) hnn
      linarith
    exact mul_le_mul hA hfac_le (by positivity) (by positivity)
  have hplus_lim : Tendsto (fun D : ℕ =>
      if 2 ≤ D then
        |bohrQuantumRecordExpectation (Ep D) (selectedBohrCoupling q (plusBohrCoupling (B D)))
            g Ω (δ D) (prior_plus D) (N D) (Φ D) -
          bohrQuantumRecordExpectation (E D) (selectedBohrCoupling q (B D))
            g Ω (δ D) (prior_orig D) (N D) (Φ D)|
      else 0) atTop (𝓝 0) := by
    let ub (D : ℕ) : ℝ :=
      F * (8 / m_lim * invD D +
        (4 / m_lim) * (β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D + (bdy_card D : ℝ) / (D : ℝ))) +
      F * (T * (2 + δ_max * Cplus / 2) *
        (g ^ 2 * M ^ 2 * (1 / (2 * Φ_scale * Ω)) * plusBohrEpsilon D +
          g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2)) +
      L_test * (T * Corig) * (1 / (2 * Φ_scale)) * plusBohrEpsilon D +
      3 * F * ((((bad_clip D).card + 2 : ℕ) : ℝ) * (2 / m_lim * invD D)) *
        (1 + Corig * T * Real.exp (T * Corig))
    have hub_lim : Tendsto ub atTop (𝓝 0) := by
      have hP1 := (tendsto_const_nhds (x := 8 / m_lim)).mul hinvD_lim
      have hP2 := (tendsto_const_nhds (x := 4 / m_lim)).mul
        (((tendsto_const_nhds (x := β * (1 / (2 * Φ_scale)))).mul plusBohrEpsilon_tendsto_zero).add hbdy_lim)
      have hA := (tendsto_const_nhds (x := F)).mul (hP1.add hP2)
      have hB := (tendsto_const_nhds (x := F)).mul
        ((tendsto_const_nhds (x := T * (2 + δ_max * Cplus / 2))).mul
          (((tendsto_const_nhds (x := g ^ 2 * M ^ 2 * (1 / (2 * Φ_scale * Ω)))).mul plusBohrEpsilon_tendsto_zero).add
           ((tendsto_const_nhds (x := g ^ 2 * selectedBohrCouplingScale q ^ 2)).mul
             (plusBohrEpsilon_tendsto_zero.pow 2))))
      have hC := (tendsto_const_nhds (x := L_test * (T * Corig) * (1 / (2 * Φ_scale)))).mul
        plusBohrEpsilon_tendsto_zero
      have hD' := ((tendsto_const_nhds (x := 3 * F)).mul hbad_tot_lim).mul
        (tendsto_const_nhds (x := 1 + Corig * T * Real.exp (T * Corig)))
      simpa [ub] using ((hA.add hB).add hC).add hD'
    refine squeeze_zero' (Filter.Eventually.of_forall fun D => by split_ifs; exact abs_nonneg _; exact le_rfl)
      ?_ hub_lim
    filter_upwards [Filter.eventually_ge_atTop 2, hZ_floor] with D hD ⟨hZo, hZd, hZp⟩
    rw [if_pos hD]
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hZm : 0 < (m_lim / 2) * (D : ℝ) := by positivity
    have hb := bohr_interval_conditioned_gibbs_prior_record_bound hD (E D) (B D) (q := q) (g := g)
      hΦs hΩ (hξ D) hβ (hδ D).1 hZm hF hL (hE_nn D) (bad_clip D) (hE_pos D hD) (hE_simple D hD)
      (hEp_inj D hD) pred hZo hZd hZp (N D) (hT D) (Φ D) (hΦ D) (hΦ_lip D)
    have hstep := hb.2.2.2.2.2
    have h4Z : 4 / ((m_lim / 2) * (D : ℝ)) = 8 / m_lim * invD D := by
      dsimp [invD]; field_simp [hm_pos.ne', hDpos.ne']; ring
    have h1Z : 1 / ((m_lim / 2) * (D : ℝ)) = 2 / m_lim * invD D := by
      dsimp [invD]; field_simp [hm_pos.ne', hDpos.ne']
    have h2Z : (2 / ((m_lim / 2) * (D : ℝ))) *
          ((D : ℝ) * (β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D) + (bdy_card D : ℝ)) =
        (4 / m_lim) * (β * (1 / (2 * Φ_scale)) * plusBohrEpsilon D + (bdy_card D : ℝ) / (D : ℝ)) := by
      field_simp [hm_pos.ne', hDpos.ne']; ring
    have hOd_le : ‖selectedBohrCoupling q (darkBohrCoupling (B D))‖ ≤ M := by
      rw [selectedBohrCoupling_dark]; exact (darkBohrCoupling_norm_le _).trans (hO D)
    have hOp_le : ‖selectedBohrCoupling q (plusBohrCoupling (B D))‖ ≤ Mplus := by
      have hdiff : ‖selectedBohrCoupling q (plusBohrCoupling (B D)) -
          selectedBohrCoupling q (darkBohrCoupling (B D))‖ ≤
          |selectedBohrCouplingScale q| * plusBohrEpsilon D := by
        have hsub : selectedBohrCoupling q (plusBohrCoupling (B D)) -
            selectedBohrCoupling q (darkBohrCoupling (B D)) =
            (selectedBohrCouplingScale q : ℂ) • (plusBohrCoupling (B D) - darkBohrCoupling (B D)) := by
          simp [selectedBohrCoupling, smul_sub]
        rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (plusBohrCoupling_diff_norm_le hD (B D)) (abs_nonneg _)
      have heps1 : plusBohrEpsilon D ≤ 1 := by
        unfold plusBohrEpsilon
        have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hD1)
      calc ‖selectedBohrCoupling q (plusBohrCoupling (B D))‖
          = ‖(selectedBohrCoupling q (plusBohrCoupling (B D)) -
                selectedBohrCoupling q (darkBohrCoupling (B D))) +
              selectedBohrCoupling q (darkBohrCoupling (B D))‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
        _ ≤ |selectedBohrCouplingScale q| * 1 + M :=
            add_le_add (hdiff.trans (mul_le_mul_of_nonneg_left heps1 (abs_nonneg _))) hOd_le
        _ = Mplus := by dsimp [Mplus]; ring
    have hCorig_le : g ^ 2 * ‖selectedBohrCoupling q (B D)‖ ^ 2 ≤ Corig :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hO D) 2) (sq_nonneg g)
    have hCplus_le : g ^ 2 * ‖selectedBohrCoupling q (plusBohrCoupling (B D))‖ ^ 2 ≤ Cplus :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hOp_le 2) (sq_nonneg g)
    have heps_nn : 0 ≤ plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
    have htermB : F * (T * (2 + δ D * (g ^ 2 * ‖selectedBohrCoupling q (plusBohrCoupling (B D))‖ ^ 2) / 2) *
          (g ^ 2 * ‖selectedBohrCoupling q (darkBohrCoupling (B D))‖ ^ 2 *
            (1 / (2 * Φ_scale * Ω)) * plusBohrEpsilon D +
            g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2)) ≤
        F * (T * (2 + δ_max * Cplus / 2) *
          (g ^ 2 * M ^ 2 * (1 / (2 * Φ_scale * Ω)) * plusBohrEpsilon D +
            g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2)) := by
      have hmid : 2 + δ D * (g ^ 2 * ‖selectedBohrCoupling q (plusBohrCoupling (B D))‖ ^ 2) / 2 ≤
          2 + δ_max * Cplus / 2 := by
        have h1 : δ D * (g ^ 2 * ‖selectedBohrCoupling q (plusBohrCoupling (B D))‖ ^ 2) ≤ δ_max * Cplus :=
          mul_le_mul (hδ D).2 hCplus_le (by positivity) hδm
        linarith
      have herr : g ^ 2 * ‖selectedBohrCoupling q (darkBohrCoupling (B D))‖ ^ 2 *
            (1 / (2 * Φ_scale * Ω)) * plusBohrEpsilon D +
          g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2 ≤
          g ^ 2 * M ^ 2 * (1 / (2 * Φ_scale * Ω)) * plusBohrEpsilon D +
          g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2 := by
        have hsq : ‖selectedBohrCoupling q (darkBohrCoupling (B D))‖ ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hOd_le 2
        have h1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg g)
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / (2 * Φ_scale * Ω))
        have h3 := mul_le_mul_of_nonneg_right h2 heps_nn
        linarith
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hmid hT_nn) herr (by positivity)
          (mul_nonneg hT_nn (by dsimp [Cplus]; positivity))) hF
    have htermC : L_test * (T * (g ^ 2 * ‖selectedBohrCoupling q (B D)‖ ^ 2)) *
          (1 / (2 * Φ_scale)) * plusBohrEpsilon D ≤
        L_test * (T * Corig) * (1 / (2 * Φ_scale)) * plusBohrEpsilon D := by
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCorig_le hT_nn) hL
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / (2 * Φ_scale))
      exact mul_le_mul_of_nonneg_right h2 heps_nn
    have hcard_le : ((bad_clip D ∪ univ.filter (fun i : Fin D => i.val < 2)).card : ℝ) ≤
        (((bad_clip D).card + 2 : ℕ) : ℝ) := by
      have h2 : (univ.filter (fun i : Fin D => i.val < 2)).card ≤ 2 := by
        let S2 : Finset (Fin D) := {⟨0, by omega⟩, ⟨1, by omega⟩}
        have hsub : univ.filter (fun i : Fin D => i.val < 2) ⊆ S2 := by
          intro i hi
          have hlt : i.val < 2 := (Finset.mem_filter.mp hi).2
          have : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0' | h1'
            · left; exact Fin.ext (Nat.lt_one_iff.mp h0')
            · right; exact Fin.ext h1'
          simpa [S2] using this
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left h2 _)
    have hfac_le : 1 + g ^ 2 * ‖selectedBohrCoupling q (B D)‖ ^ 2 * T *
          Real.exp (T * (g ^ 2 * ‖selectedBohrCoupling q (B D)‖ ^ 2)) ≤
        1 + Corig * T * Real.exp (T * Corig) := by
      have h1 := mul_le_mul_of_nonneg_right hCorig_le hT_nn
      have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hCorig_le hT_nn)
      have h3 := mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg (by dsimp [Corig]; positivity) hT_nn)
      linarith
    have htermD : 3 * F * ((bad_clip D ∪ univ.filter (fun i : Fin D => i.val < 2)).card : ℝ) *
          (2 / m_lim * invD D) *
          (1 + g ^ 2 * ‖selectedBohrCoupling q (B D)‖ ^ 2 * T *
            Real.exp (T * (g ^ 2 * ‖selectedBohrCoupling q (B D)‖ ^ 2))) ≤
        3 * F * ((((bad_clip D).card + 2 : ℕ) : ℝ) * (2 / m_lim * invD D)) *
          (1 + Corig * T * Real.exp (T * Corig)) := by
      have hnn : 0 ≤ 2 / m_lim * invD D := by dsimp [invD]; positivity
      have hA : 3 * F * ((bad_clip D ∪ univ.filter (fun i : Fin D => i.val < 2)).card : ℝ) *
            (2 / m_lim * invD D) ≤
          3 * F * ((((bad_clip D).card + 2 : ℕ) : ℝ) * (2 / m_lim * invD D)) := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcard_le (by positivity : 0 ≤ 3 * F)) hnn
        linarith
      exact mul_le_mul hA hfac_le (by positivity) (by positivity)
    rw [h4Z, h2Z, h1Z] at hstep
    exact hstep.trans (add_le_add (add_le_add (add_le_add le_rfl htermB) htermC) htermD)
  exact ⟨hbdy_lim, hZ_floor, hdark_lim, hplus_lim⟩

end QuantumEmissionRecordPreservation

section LiteralTraceWordCenteredCovariances

/-- Complex trace of a binary operator word `w` evaluated on diagonal energies `E`
and coupling matrix `O`. -/
def bohrTraceWord {D : ℕ} (E : Fin D → ℝ) (O : Matrix (Fin D) (Fin D) ℂ) (w : List Bool) : ℂ :=
  (bohrEvalWord (diagonal fun i => (E i : ℂ)) O w).trace

/-- Real part of the trace of a binary operator word `w` evaluated on diagonal energies `E`
and coupling matrix `O`. -/
def bohrTraceWordRe {D : ℕ} (E : Fin D → ℝ) (O : Matrix (Fin D) (Fin D) ℂ) (w : List Bool) : ℝ :=
  (bohrTraceWord E O w).re

/-- Exact-mean complex Hermitian centered covariance `Cov(X, Y) = E[(X - E[X]) * conj(Y - E[Y])]`. -/
def exactCenteredCovC {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℂ) : ℂ :=
  ∫ ω, (X ω - ∫ ω', X ω' ∂μ) * star (Y ω - ∫ ω', Y ω' ∂μ) ∂μ

private theorem integral_mul_le_sqrt_sq_mul_sqrt_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, |f ω * g ω| ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  have hfg : Integrable (fun ω => |f ω * g ω|) μ := (hf.integrable_mul hg).abs
  have hf2 : Integrable (fun ω => f ω ^ 2) μ := hf.integrable_sq
  have hg2 : Integrable (fun ω => g ω ^ 2) μ := hg.integrable_sq
  set A := ∫ ω, f ω ^ 2 ∂μ
  set B := ∫ ω, g ω ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hquad (t : ℝ) (ht : 0 < t) : ∫ ω, |f ω * g ω| ∂μ ≤ (t / 2) * A + (1 / (2 * t)) * B := by
    have hpt (ω : Ω) : |f ω * g ω| ≤ (t / 2) * f ω ^ 2 + (1 / (2 * t)) * g ω ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt t * |f ω| - (1 / Real.sqrt t) * |g ω|) ^ 2 := sq_nonneg _
      have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      have hmul : Real.sqrt t * (1 / Real.sqrt t) = 1 := by field_simp
      have hexp : (Real.sqrt t * |f ω| - (1 / Real.sqrt t) * |g ω|) ^ 2 =
          t * f ω ^ 2 - 2 * |f ω * g ω| + (1 / t) * g ω ^ 2 := by
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt ht.le, sq_abs, sq_abs,
          div_pow, one_pow, Real.sq_sqrt ht.le, abs_mul]
        have hmid : 2 * (Real.sqrt t * |f ω|) * (1 / Real.sqrt t * |g ω|) =
            2 * (Real.sqrt t * (1 / Real.sqrt t)) * (|f ω| * |g ω|) := by ring
        rw [hmid, hmul, mul_one]
      have h1 : 0 ≤ t * f ω ^ 2 - 2 * |f ω * g ω| + (1 / t) * g ω ^ 2 := by linarith
      have h2 : (1 / (2 * t)) * g ω ^ 2 = ((1 / t) * g ω ^ 2) / 2 := by field_simp [ht.ne']
      linarith
    calc ∫ ω, |f ω * g ω| ∂μ
        ≤ ∫ ω, ((t / 2) * f ω ^ 2 + (1 / (2 * t)) * g ω ^ 2) ∂μ :=
          integral_mono hfg ((hf2.const_mul _).add (hg2.const_mul _)) hpt
      _ = (t / 2) * A + (1 / (2 * t)) * B := by
          rw [integral_add (hf2.const_mul _) (hg2.const_mul _),
            integral_const_mul, integral_const_mul]
  by_cases hA0 : A = 0
  · rw [hA0, Real.sqrt_zero, zero_mul]
    by_contra hlt
    push_neg at hlt
    have hpos : 0 < ∫ ω, |f ω * g ω| ∂μ := hlt
    let t := (B + 1) / (∫ ω, |f ω * g ω| ∂μ)
    have ht : 0 < t := div_pos (by linarith) hpos
    have hq := hquad t ht
    rw [hA0, mul_zero, zero_add] at hq
    have hlt2 : (1 / (2 * t)) * B < ∫ ω, |f ω * g ω| ∂μ := by
      have heq : (1 / (2 * t)) * B = (B / (2 * (B + 1))) * ∫ ω, |f ω * g ω| ∂μ := by
        dsimp [t]; field_simp [hpos.ne', (show B + 1 ≠ 0 by linarith)]
      rw [heq]
      have hfrac : B / (2 * (B + 1)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith
    linarith
  · by_cases hB0 : B = 0
    · rw [hB0, Real.sqrt_zero, mul_zero]
      by_contra hlt
      push_neg at hlt
      have hpos : 0 < ∫ ω, |f ω * g ω| ∂μ := hlt
      let t := (∫ ω, |f ω * g ω| ∂μ) / (A + 1)
      have ht : 0 < t := div_pos hpos (by linarith)
      have hq := hquad t ht
      rw [hB0, mul_zero, add_zero] at hq
      have hlt2 : (t / 2) * A < ∫ ω, |f ω * g ω| ∂μ := by
        have heq : (t / 2) * A = (A / (2 * (A + 1))) * ∫ ω, |f ω * g ω| ∂μ := by
          dsimp [t]; field_simp [(show A + 1 ≠ 0 by linarith)]
        rw [heq]
        have hfrac : A / (2 * (A + 1)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        nlinarith
      linarith
    · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      let t := Real.sqrt B / Real.sqrt A
      have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hBp) (Real.sqrt_pos.mpr hAp)
      have hq := hquad t ht
      have hsimp : (t / 2) * A + (1 / (2 * t)) * B = Real.sqrt A * Real.sqrt B := by
        dsimp [t]
        have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
        have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB
        have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hAp).ne'
        have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBp).ne'
        field_simp
        nlinarith [hsqA, hsqB]
      linarith

private theorem centered_norm_sq_le_uncentered_C {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {r : Ω → ℂ} (hr : MemLp r 2 μ) :
    ∫ ω, ‖r ω - ∫ ω', r ω' ∂μ‖ ^ 2 ∂μ ≤ ∫ ω, ‖r ω‖ ^ 2 ∂μ := by
  have hr1 : Integrable r μ := hr.integrable one_le_two
  have hr2 : Integrable (fun ω => ‖r ω‖ ^ 2) μ := hr.norm.integrable_sq
  set m : ℂ := ∫ ω', r ω' ∂μ
  have hexp (ω : Ω) : ‖r ω - m‖ ^ 2 = ‖r ω‖ ^ 2 - 2 * (r ω * star m).re + ‖m‖ ^ 2 := by
    have h1 : ‖r ω - m‖ ^ 2 = Complex.normSq (r ω - m) := (Complex.normSq_eq_norm_sq _).symm
    have h2 : ‖r ω‖ ^ 2 = Complex.normSq (r ω) := (Complex.normSq_eq_norm_sq _).symm
    have h3 : ‖m‖ ^ 2 = Complex.normSq m := (Complex.normSq_eq_norm_sq _).symm
    rw [h1, h2, h3]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      RCLike.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hcross_int : Integrable (fun ω => 2 * (r ω * star m).re) μ := by
    have hrm : Integrable (fun ω => r ω * star m) μ := hr1.mul_const (star m)
    exact (Complex.reCLM.integrable_comp hrm).const_mul 2
  have hcross_val : ∫ ω, 2 * (r ω * star m).re ∂μ = 2 * ‖m‖ ^ 2 := by
    rw [integral_const_mul]
    have hre : ∫ ω, (r ω * star m).re ∂μ = (∫ ω, r ω * star m ∂μ).re :=
      Complex.reCLM.integral_comp_comm (hr1.mul_const (star m))
    rw [hre, integral_mul_const]
    change 2 * (m * star m).re = 2 * ‖m‖ ^ 2
    rw [RCLike.star_def, Complex.mul_conj']
    norm_cast
  have hint_eq : ∫ ω, ‖r ω - m‖ ^ 2 ∂μ = (∫ ω, ‖r ω‖ ^ 2 ∂μ) - ‖m‖ ^ 2 := by
    simp_rw [hexp]
    have hsub_int : Integrable (fun ω => ‖r ω‖ ^ 2 - 2 * (r ω * star m).re) μ := hr2.sub hcross_int
    rw [integral_add hsub_int (integrable_const _),
      integral_sub hr2 hcross_int, hcross_val, integral_const,
      probReal_univ, one_smul]
    ring
  linarith [sq_nonneg ‖m‖]

/-- Complex exact-mean centered covariance bias invariance and quantitative stability:
deterministic additive shifts `c₁, c₂ : ℂ` cancel identically, and random residuals `r₁, r₂`
perturb `exactCenteredCovC` by at most `√V (√E‖r₂‖² + √E‖r₁‖²) + √E‖r₁‖² √E‖r₂‖²`. -/
theorem exactCenteredCovC_tendsto_zero
    {Ω : ℕ → Type*} [∀ D, MeasurableSpace (Ω D)]
    (μ : ∀ D, Measure (Ω D)) [∀ D, IsProbabilityMeasure (μ D)]
    (X Y r₁ r₂ : ∀ D, Ω D → ℂ) (c₁ c₂ : ℕ → ℂ)
    (hX : ∀ D, MemLp (X D) 2 (μ D)) (hY : ∀ D, MemLp (Y D) 2 (μ D))
    (hr₁ : ∀ D, MemLp (r₁ D) 2 (μ D)) (hr₂ : ∀ D, MemLp (r₂ D) 2 (μ D))
    {V : ℝ} (_hV : 0 ≤ V)
    (hVX : ∀ D, ∫ ω, ‖X D ω - ∫ ω', X D ω' ∂μ D‖ ^ 2 ∂μ D ≤ V)
    (hVY : ∀ D, ∫ ω, ‖Y D ω - ∫ ω', Y D ω' ∂μ D‖ ^ 2 ∂μ D ≤ V)
    (hr₁_lim : Tendsto (fun D => ∫ ω, ‖r₁ D ω‖ ^ 2 ∂μ D) atTop (𝓝 0))
    (hr₂_lim : Tendsto (fun D => ∫ ω, ‖r₂ D ω‖ ^ 2 ∂μ D) atTop (𝓝 0)) :
    Tendsto (fun D =>
      exactCenteredCovC (μ D) (fun ω => X D ω + c₁ D + r₁ D ω) (fun ω => Y D ω + c₂ D + r₂ D ω) -
      exactCenteredCovC (μ D) (X D) (Y D)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hub_lim : Tendsto (fun D =>
      Real.sqrt V * Real.sqrt (∫ ω, ‖r₂ D ω‖ ^ 2 ∂μ D) +
      Real.sqrt (∫ ω, ‖r₁ D ω‖ ^ 2 ∂μ D) * Real.sqrt V +
      Real.sqrt (∫ ω, ‖r₁ D ω‖ ^ 2 ∂μ D) * Real.sqrt (∫ ω, ‖r₂ D ω‖ ^ 2 ∂μ D)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun D => Real.sqrt (∫ ω, ‖r₁ D ω‖ ^ 2 ∂μ D)) atTop (𝓝 0) := by
      simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hr₁_lim
    have h2 : Tendsto (fun D => Real.sqrt (∫ ω, ‖r₂ D ω‖ ^ 2 ∂μ D)) atTop (𝓝 0) := by
      simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hr₂_lim
    have hA := (tendsto_const_nhds (x := Real.sqrt V)).mul h2
    have hB := h1.mul (tendsto_const_nhds (x := Real.sqrt V))
    have hC := h1.mul h2
    simpa using (hA.add hB).add hC
  refine squeeze_zero (fun D => norm_nonneg _) (fun D => ?_) hub_lim
  let μD := μ D
  let x₀ (ω : Ω D) : ℂ := X D ω - ∫ ω', X D ω' ∂μD
  let y₀ (ω : Ω D) : ℂ := Y D ω - ∫ ω', Y D ω' ∂μD
  let u₁ (ω : Ω D) : ℂ := r₁ D ω - ∫ ω', r₁ D ω' ∂μD
  let u₂ (ω : Ω D) : ℂ := r₂ D ω - ∫ ω', r₂ D ω' ∂μD
  have hx₀_lp : MemLp x₀ 2 μD := (hX D).sub (memLp_const _)
  have hy₀_lp : MemLp y₀ 2 μD := (hY D).sub (memLp_const _)
  have hu₁_lp : MemLp u₁ 2 μD := (hr₁ D).sub (memLp_const _)
  have hu₂_lp : MemLp u₂ 2 μD := (hr₂ D).sub (memLp_const _)
  have hshift₁ (ω : Ω D) :
      (X D ω + c₁ D + r₁ D ω) - ∫ ω', (X D ω' + c₁ D + r₁ D ω') ∂μD = x₀ ω + u₁ ω := by
    have hX1 : Integrable (X D) μD := (hX D).integrable one_le_two
    have hr1 : Integrable (r₁ D) μD := (hr₁ D).integrable one_le_two
    have hXc1 : Integrable (fun ω' => X D ω' + c₁ D) μD := hX1.add (integrable_const _)
    rw [integral_add hXc1 hr1, integral_add hX1 (integrable_const _),
      integral_const, probReal_univ, one_smul]
    dsimp [x₀, u₁]; ring
  have hshift₂ (ω : Ω D) :
      (Y D ω + c₂ D + r₂ D ω) - ∫ ω', (Y D ω' + c₂ D + r₂ D ω') ∂μD = y₀ ω + u₂ ω := by
    have hY1 : Integrable (Y D) μD := (hY D).integrable one_le_two
    have hr2 : Integrable (r₂ D) μD := (hr₂ D).integrable one_le_two
    have hYc2 : Integrable (fun ω' => Y D ω' + c₂ D) μD := hY1.add (integrable_const _)
    rw [integral_add hYc2 hr2, integral_add hY1 (integrable_const _),
      integral_const, probReal_univ, one_smul]
    dsimp [y₀, u₂]; ring
  have hdiff_eq :
      exactCenteredCovC μD (fun ω => X D ω + c₁ D + r₁ D ω) (fun ω => Y D ω + c₂ D + r₂ D ω) -
        exactCenteredCovC μD (X D) (Y D) =
      ∫ ω, (x₀ ω * star (u₂ ω) + u₁ ω * star (y₀ ω) + u₁ ω * star (u₂ ω)) ∂μD := by
    unfold exactCenteredCovC
    simp_rw [hshift₁, hshift₂]
    have h1 : Integrable (fun ω => (x₀ ω + u₁ ω) * star (y₀ ω + u₂ ω)) μD :=
      (hx₀_lp.add hu₁_lp).integrable_mul (hy₀_lp.add hu₂_lp).star
    have h2 : Integrable (fun ω => x₀ ω * star (y₀ ω)) μD := hx₀_lp.integrable_mul hy₀_lp.star
    rw [← integral_sub h1 h2]
    congr 1; funext ω; simp only [star_add]; ring
  have hcs (a b : Ω D → ℂ) (ha : MemLp a 2 μD) (hb : MemLp b 2 μD) :
      ‖∫ ω, a ω * star (b ω) ∂μD‖ ≤
        Real.sqrt (∫ ω, ‖a ω‖ ^ 2 ∂μD) * Real.sqrt (∫ ω, ‖b ω‖ ^ 2 ∂μD) := by
    calc ‖∫ ω, a ω * star (b ω) ∂μD‖
        ≤ ∫ ω, ‖a ω * star (b ω)‖ ∂μD := norm_integral_le_integral_norm _
      _ = ∫ ω, |‖a ω‖ * ‖b ω‖| ∂μD := by
          congr 1; funext ω; rw [norm_mul, norm_star, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      _ ≤ Real.sqrt (∫ ω, ‖a ω‖ ^ 2 ∂μD) * Real.sqrt (∫ ω, ‖b ω‖ ^ 2 ∂μD) :=
          integral_mul_le_sqrt_sq_mul_sqrt_sq μD ha.norm hb.norm
  rw [hdiff_eq]
  have hi1 : Integrable (fun ω => x₀ ω * star (u₂ ω)) μD := hx₀_lp.integrable_mul hu₂_lp.star
  have hi2 : Integrable (fun ω => u₁ ω * star (y₀ ω)) μD := hu₁_lp.integrable_mul hy₀_lp.star
  have hi3 : Integrable (fun ω => u₁ ω * star (u₂ ω)) μD := hu₁_lp.integrable_mul hu₂_lp.star
  have hi12 : Integrable (fun ω => x₀ ω * star (u₂ ω) + u₁ ω * star (y₀ ω)) μD := hi1.add hi2
  rw [integral_add hi12 hi3, integral_add hi1 hi2]
  have ht1 : ‖∫ ω, x₀ ω * star (u₂ ω) ∂μD‖ ≤ Real.sqrt V * Real.sqrt (∫ ω, ‖r₂ D ω‖ ^ 2 ∂μD) :=
    (hcs x₀ u₂ hx₀_lp hu₂_lp).trans (mul_le_mul (Real.sqrt_le_sqrt (hVX D))
      (Real.sqrt_le_sqrt (centered_norm_sq_le_uncentered_C μD (hr₂ D)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have ht2 : ‖∫ ω, u₁ ω * star (y₀ ω) ∂μD‖ ≤ Real.sqrt (∫ ω, ‖r₁ D ω‖ ^ 2 ∂μD) * Real.sqrt V :=
    (hcs u₁ y₀ hu₁_lp hy₀_lp).trans (mul_le_mul
      (Real.sqrt_le_sqrt (centered_norm_sq_le_uncentered_C μD (hr₁ D)))
      (Real.sqrt_le_sqrt (hVY D)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have ht3 : ‖∫ ω, u₁ ω * star (u₂ ω) ∂μD‖ ≤
      Real.sqrt (∫ ω, ‖r₁ D ω‖ ^ 2 ∂μD) * Real.sqrt (∫ ω, ‖r₂ D ω‖ ^ 2 ∂μD) :=
    (hcs u₁ u₂ hu₁_lp hu₂_lp).trans (mul_le_mul
      (Real.sqrt_le_sqrt (centered_norm_sq_le_uncentered_C μD (hr₁ D)))
      (Real.sqrt_le_sqrt (centered_norm_sq_le_uncentered_C μD (hr₂ D)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  calc ‖(∫ ω, x₀ ω * star (u₂ ω) ∂μD) + (∫ ω, u₁ ω * star (y₀ ω) ∂μD) + (∫ ω, u₁ ω * star (u₂ ω) ∂μD)‖
      ≤ ‖(∫ ω, x₀ ω * star (u₂ ω) ∂μD) + (∫ ω, u₁ ω * star (y₀ ω) ∂μD)‖ + ‖∫ ω, u₁ ω * star (u₂ ω) ∂μD‖ :=
        norm_add_le _ _
    _ ≤ ‖∫ ω, x₀ ω * star (u₂ ω) ∂μD‖ + ‖∫ ω, u₁ ω * star (y₀ ω) ∂μD‖ + ‖∫ ω, u₁ ω * star (u₂ ω) ∂μD‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add ht1 ht2) ht3

/-- Capped-denominator `L²` ratio stability (for normalized Hartle–Hawking readouts with
positive floor `z_min > 0`): if `‖Z ω‖ ≥ z_min` and `‖Z' ω‖ ≥ z_min`, then
`E[‖X'/Z' - X/Z‖²] ≤ (2/z_min²) E[‖X' - X‖²] + (2/z_min⁴) √(E[‖X‖⁴]) √(E[‖Z' - Z‖⁴])`. -/
theorem capped_ratio_l2_diff_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (X X' Z Z' : Ω → ℂ) {z_min : ℝ} (hz : 0 < z_min)
    (hZ : ∀ ω, z_min ≤ ‖Z ω‖) (hZ' : ∀ ω, z_min ≤ ‖Z' ω‖)
    (hX4 : MemLp (fun ω => ‖X ω‖ ^ 2) 2 μ)
    (hdX : MemLp (fun ω => ‖X' ω - X ω‖) 2 μ)
    (hdZ4 : MemLp (fun ω => ‖Z' ω - Z ω‖ ^ 2) 2 μ)
    (hratio : Integrable (fun ω => ‖X' ω / Z' ω - X ω / Z ω‖ ^ 2) μ) :
    ∫ ω, ‖X' ω / Z' ω - X ω / Z ω‖ ^ 2 ∂μ ≤
      (2 / z_min ^ 2) * (∫ ω, ‖X' ω - X ω‖ ^ 2 ∂μ) +
      (2 / z_min ^ 4) * Real.sqrt (∫ ω, ‖X ω‖ ^ 4 ∂μ) * Real.sqrt (∫ ω, ‖Z' ω - Z ω‖ ^ 4 ∂μ) := by
  have hpt (ω : Ω) : ‖X' ω / Z' ω - X ω / Z ω‖ ^ 2 ≤
      (2 / z_min ^ 2) * ‖X' ω - X ω‖ ^ 2 +
      (2 / z_min ^ 4) * |‖X ω‖ ^ 2 * ‖Z' ω - Z ω‖ ^ 2| := by
    have hZ0 : Z ω ≠ 0 := fun h => by have := hZ ω; rw [h, norm_zero] at this; linarith
    have hZ'0 : Z' ω ≠ 0 := fun h => by have := hZ' ω; rw [h, norm_zero] at this; linarith
    have hident : X' ω / Z' ω - X ω / Z ω =
        (X' ω - X ω) / Z' ω + X ω * (Z ω - Z' ω) / (Z ω * Z' ω) := by
      field_simp [hZ0, hZ'0]; ring
    have h1 : ‖(X' ω - X ω) / Z' ω‖ ≤ ‖X' ω - X ω‖ / z_min := by
      rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hz (hZ' ω)
    have h2 : ‖X ω * (Z ω - Z' ω) / (Z ω * Z' ω)‖ ≤ ‖X ω‖ * ‖Z' ω - Z ω‖ / z_min ^ 2 := by
      rw [norm_div, norm_mul, norm_mul, norm_sub_rev]
      have hprod : z_min ^ 2 ≤ ‖Z ω‖ * ‖Z' ω‖ := by
        rw [sq]; exact mul_le_mul (hZ ω) (hZ' ω) hz.le (le_trans hz.le (hZ ω))
      exact div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_pos_of_pos hz) hprod
    have hsum : ‖X' ω / Z' ω - X ω / Z ω‖ ≤
        ‖X' ω - X ω‖ / z_min + ‖X ω‖ * ‖Z' ω - Z ω‖ / z_min ^ 2 := by
      rw [hident]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hsq : ‖X' ω / Z' ω - X ω / Z ω‖ ^ 2 ≤
        (‖X' ω - X ω‖ / z_min + ‖X ω‖ * ‖Z' ω - Z ω‖ / z_min ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hsum 2
    have h2ab (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have habs : |‖X ω‖ ^ 2 * ‖Z' ω - Z ω‖ ^ 2| = ‖X ω‖ ^ 2 * ‖Z' ω - Z ω‖ ^ 2 :=
      abs_of_nonneg (by positivity)
    rw [habs]
    have halg : 2 * (‖X' ω - X ω‖ / z_min) ^ 2 + 2 * (‖X ω‖ * ‖Z' ω - Z ω‖ / z_min ^ 2) ^ 2 =
        (2 / z_min ^ 2) * ‖X' ω - X ω‖ ^ 2 + (2 / z_min ^ 4) * (‖X ω‖ ^ 2 * ‖Z' ω - Z ω‖ ^ 2) := by
      field_simp [hz.ne']
    linarith [hsq, h2ab (‖X' ω - X ω‖ / z_min) (‖X ω‖ * ‖Z' ω - Z ω‖ / z_min ^ 2)]
  have hprod_int : Integrable (fun ω => |‖X ω‖ ^ 2 * ‖Z' ω - Z ω‖ ^ 2|) μ :=
    (hX4.integrable_mul hdZ4).abs
  have hcs := integral_mul_le_sqrt_sq_mul_sqrt_sq μ hX4 hdZ4
  have hpow4 : ∀ f : Ω → ℂ, (fun ω => (‖f ω‖ ^ 2) ^ 2) = fun ω => ‖f ω‖ ^ 4 := by
    intro f; funext ω; ring
  rw [hpow4 X, hpow4 (fun ω => Z' ω - Z ω)] at hcs
  calc ∫ ω, ‖X' ω / Z' ω - X ω / Z ω‖ ^ 2 ∂μ
      ≤ ∫ ω, ((2 / z_min ^ 2) * ‖X' ω - X ω‖ ^ 2 +
          (2 / z_min ^ 4) * |‖X ω‖ ^ 2 * ‖Z' ω - Z ω‖ ^ 2|) ∂μ :=
        integral_mono hratio
          ((hdX.integrable_sq.const_mul _).add (hprod_int.const_mul _)) hpt
    _ = (2 / z_min ^ 2) * (∫ ω, ‖X' ω - X ω‖ ^ 2 ∂μ) +
        (2 / z_min ^ 4) * (∫ ω, |‖X ω‖ ^ 2 * ‖Z' ω - Z ω‖ ^ 2| ∂μ) := by
        rw [integral_add (hdX.integrable_sq.const_mul _) (hprod_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (2 / z_min ^ 2) * (∫ ω, ‖X' ω - X ω‖ ^ 2 ∂μ) +
        (2 / z_min ^ 4) * (Real.sqrt (∫ ω, ‖X ω‖ ^ 4 ∂μ) * Real.sqrt (∫ ω, ‖Z' ω - Z ω‖ ^ 4 ∂μ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 / z_min ^ 4))
    _ = _ := by ring

/-- Direct complex exact-mean centered covariance preservation on literal DARK trace words
(`app_o.tex:1382-1383`, `app_g.tex:365-369`), proved via Cauchy–Schwarz / Hölder from
operator-norm `L^p` moment bounds and `L⁴` concentration around deterministic references
`(Href_D, Oref_D)` (requiring NO pointwise uniform operator-norm bound or pointwise
concentration). -/
theorem dark_trace_word_centered_cov_tendsto_zero
    {Ω_sp : ℕ → Type*} [∀ D, MeasurableSpace (Ω_sp D)]
    (μ : ∀ D, Measure (Ω_sp D)) [∀ D, IsProbabilityMeasure (μ D)]
    (E : ∀ D, Ω_sp D → Fin D → ℝ) (B : ∀ D, Ω_sp D → Matrix (Fin D) (Fin D) ℂ)
    (Href Oref : ∀ D, Matrix (Fin D) (Fin D) ℂ)
    (w₁ w₂ : List Bool) (q : ℝ)
    {M_mom V : ℝ} (_hMm : 0 ≤ M_mom) (hV : 0 ≤ V)
    (hX_int : ∀ D, MemLp (fun ω => bohrTraceWord (E D ω) (selectedBohrCoupling q (B D ω)) w₁) 2 (μ D))
    (hY_int : ∀ D, MemLp (fun ω => bohrTraceWord (E D ω) (selectedBohrCoupling q (B D ω)) w₂) 2 (μ D))
    (hXd_int : ∀ D, MemLp (fun ω => bohrTraceWord (darkBohrEnergy (E D ω))
        (selectedBohrCoupling q (darkBohrCoupling (B D ω))) w₁) 2 (μ D))
    (hYd_int : ∀ D, MemLp (fun ω => bohrTraceWord (darkBohrEnergy (E D ω))
        (selectedBohrCoupling q (darkBohrCoupling (B D ω))) w₂) 2 (μ D))
    (hVX : ∀ D, ∫ ω, ‖bohrTraceWord (E D ω) (selectedBohrCoupling q (B D ω)) w₁ -
        ∫ ω', bohrTraceWord (E D ω') (selectedBohrCoupling q (B D ω')) w₁ ∂μ D‖ ^ 2 ∂μ D ≤ V)
    (hVY : ∀ D, ∫ ω, ‖bohrTraceWord (E D ω) (selectedBohrCoupling q (B D ω)) w₂ -
        ∫ ω', bohrTraceWord (E D ω') (selectedBohrCoupling q (B D ω')) w₂ ∂μ D‖ ^ 2 ∂μ D ≤ V)
    (hM_lp : ∀ w ∈ ({w₁, w₂} : Finset (List Bool)), ∀ D,
        MemLp (fun ω => (max 1 (max ‖diagonal (fun i => (E D ω i : ℂ))‖
          (max ‖selectedBohrCoupling q (B D ω)‖ (max ‖Href D‖ ‖Oref D‖)))) ^ (2 * (w.length - 1))) 2 (μ D))
    (hM_bd : ∀ w ∈ ({w₁, w₂} : Finset (List Bool)), ∀ D,
        ∫ ω, ((max 1 (max ‖diagonal (fun i => (E D ω i : ℂ))‖
          (max ‖selectedBohrCoupling q (B D ω)‖ (max ‖Href D‖ ‖Oref D‖)))) ^ (2 * (w.length - 1))) ^ 2 ∂μ D ≤ M_mom)
    (hδ_lp : ∀ D, MemLp (fun ω => (max ‖diagonal (fun i => (E D ω i : ℂ)) - Href D‖
        ‖selectedBohrCoupling q (B D ω) - Oref D‖) ^ 2) 2 (μ D))
    (hδ_lim : Tendsto (fun D => ∫ ω, (max ‖diagonal (fun i => (E D ω i : ℂ)) - Href D‖
        ‖selectedBohrCoupling q (B D ω) - Oref D‖) ^ 4 ∂μ D) atTop (𝓝 0)) :
    Tendsto (fun D =>
      exactCenteredCovC (μ D)
        (fun ω => bohrTraceWord (darkBohrEnergy (E D ω))
          (selectedBohrCoupling q (darkBohrCoupling (B D ω))) w₁)
        (fun ω => bohrTraceWord (darkBohrEnergy (E D ω))
          (selectedBohrCoupling q (darkBohrCoupling (B D ω))) w₂) -
      exactCenteredCovC (μ D)
        (fun ω => bohrTraceWord (E D ω) (selectedBohrCoupling q (B D ω)) w₁)
        (fun ω => bohrTraceWord (E D ω) (selectedBohrCoupling q (B D ω)) w₂)) atTop (𝓝 0) := by
  let X (D : ℕ) (ω : Ω_sp D) : ℂ := bohrTraceWord (E D ω) (selectedBohrCoupling q (B D ω)) w₁
  let Y (D : ℕ) (ω : Ω_sp D) : ℂ := bohrTraceWord (E D ω) (selectedBohrCoupling q (B D ω)) w₂
  let Xd (D : ℕ) (ω : Ω_sp D) : ℂ := bohrTraceWord (darkBohrEnergy (E D ω))
      (selectedBohrCoupling q (darkBohrCoupling (B D ω))) w₁
  let Yd (D : ℕ) (ω : Ω_sp D) : ℂ := bohrTraceWord (darkBohrEnergy (E D ω))
      (selectedBohrCoupling q (darkBohrCoupling (B D ω))) w₂
  let c₁ (D : ℕ) : ℂ :=
    (bohrEvalWord (darkCompProj D * Href D * darkCompProj D)
      (darkCompProj D * Oref D * darkCompProj D) w₁).trace -
     (bohrEvalWord (Href D) (Oref D) w₁).trace
  let c₂ (D : ℕ) : ℂ :=
    (bohrEvalWord (darkCompProj D * Href D * darkCompProj D)
      (darkCompProj D * Oref D * darkCompProj D) w₂).trace -
     (bohrEvalWord (Href D) (Oref D) w₂).trace
  let r₁ (D : ℕ) (ω : Ω_sp D) : ℂ := Xd D ω - X D ω - c₁ D
  let r₂ (D : ℕ) (ω : Ω_sp D) : ℂ := Yd D ω - Y D ω - c₂ D
  have hXd_eq (D : ℕ) : Xd D = fun ω => X D ω + c₁ D + r₁ D ω := by funext ω; dsimp [r₁]; ring
  have hYd_eq (D : ℕ) : Yd D = fun ω => Y D ω + c₂ D + r₂ D ω := by funext ω; dsimp [r₂]; ring
  let M_op (D : ℕ) (ω : Ω_sp D) : ℝ :=
    max 1 (max ‖diagonal (fun i => (E D ω i : ℂ))‖
      (max ‖selectedBohrCoupling q (B D ω)‖ (max ‖Href D‖ ‖Oref D‖)))
  let δ_op (D : ℕ) (ω : Ω_sp D) : ℝ :=
    max ‖diagonal (fun i => (E D ω i : ℂ)) - Href D‖
      ‖selectedBohrCoupling q (B D ω) - Oref D‖
  have hfluct (w : List Bool) (D : ℕ) (ω : Ω_sp D) :
      ‖bohrTraceWord (darkBohrEnergy (E D ω)) (selectedBohrCoupling q (darkBohrCoupling (B D ω))) w -
        bohrTraceWord (E D ω) (selectedBohrCoupling q (B D ω)) w -
        ((bohrEvalWord (darkCompProj D * Href D * darkCompProj D)
          (darkCompProj D * Oref D * darkCompProj D) w).trace -
         (bohrEvalWord (Href D) (Oref D) w).trace)‖ ≤
      4 * (w.length : ℝ) ^ 2 * M_op D ω ^ (w.length - 1) * δ_op D ω := by
    have hH_eq := darkBohrEnergy_diag_eq_mul (E D ω)
    have hO_eq : selectedBohrCoupling q (darkBohrCoupling (B D ω)) =
        darkCompProj D * selectedBohrCoupling q (B D ω) * darkCompProj D := by
      rw [selectedBohrCoupling_dark, darkBohrCoupling_eq_mul]
    have hM1 : 1 ≤ M_op D ω := le_max_left _ _
    have hδ0 : 0 ≤ δ_op D ω := le_trans (norm_nonneg _) (le_max_left _ _)
    have hH : ‖diagonal (fun i => (E D ω i : ℂ))‖ ≤ M_op D ω :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hO : ‖selectedBohrCoupling q (B D ω)‖ ≤ M_op D ω :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hHr : ‖Href D‖ ≤ M_op D ω :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hOr : ‖Oref D‖ ≤ M_op D ω :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hb := dark_trace_word_fluctuation_bound
      (diagonal fun i => (E D ω i : ℂ)) (selectedBohrCoupling q (B D ω))
      (Href D) (Oref D) hM1 hδ0 hH hO hHr hOr (le_max_left _ _) (le_max_right _ _) w
    have heq : bohrTraceWord (darkBohrEnergy (E D ω)) (selectedBohrCoupling q (darkBohrCoupling (B D ω))) w -
        bohrTraceWord (E D ω) (selectedBohrCoupling q (B D ω)) w -
        ((bohrEvalWord (darkCompProj D * Href D * darkCompProj D)
          (darkCompProj D * Oref D * darkCompProj D) w).trace -
         (bohrEvalWord (Href D) (Oref D) w).trace) =
        (bohrEvalWord (darkCompProj D * diagonal (fun i => (E D ω i : ℂ)) * darkCompProj D)
            (darkCompProj D * selectedBohrCoupling q (B D ω) * darkCompProj D) w -
          bohrEvalWord (diagonal fun i => (E D ω i : ℂ)) (selectedBohrCoupling q (B D ω)) w).trace -
        (bohrEvalWord (darkCompProj D * Href D * darkCompProj D)
            (darkCompProj D * Oref D * darkCompProj D) w -
          bohrEvalWord (Href D) (Oref D) w).trace := by
      unfold bohrTraceWord; rw [hH_eq, hO_eq]; simp [Matrix.trace_sub]
    rw [heq]; exact hb
  have hr₁_lp (D : ℕ) : MemLp (r₁ D) 2 (μ D) := ((hXd_int D).sub (hX_int D)).sub (memLp_const (c₁ D))
  have hr₂_lp (D : ℕ) : MemLp (r₂ D) 2 (μ D) := ((hYd_int D).sub (hY_int D)).sub (memLp_const (c₂ D))
  have hr_lim (w : List Bool) (hw : w ∈ ({w₁, w₂} : Finset (List Bool))) (r : ∀ D, Ω_sp D → ℂ)
      (hr_int : ∀ D, MemLp (r D) 2 (μ D))
      (hbd : ∀ D ω, ‖r D ω‖ ≤ 4 * (w.length : ℝ) ^ 2 * M_op D ω ^ (w.length - 1) * δ_op D ω) :
      Tendsto (fun D => ∫ ω, ‖r D ω‖ ^ 2 ∂μ D) atTop (𝓝 0) := by
    let K := (4 * (w.length : ℝ) ^ 2) ^ 2 * Real.sqrt M_mom
    have hub : Tendsto (fun D => K * Real.sqrt (∫ ω, δ_op D ω ^ 4 ∂μ D)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun D => Real.sqrt (∫ ω, δ_op D ω ^ 4 ∂μ D)) atTop (𝓝 0) := by
        simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hδ_lim
      simpa using (tendsto_const_nhds (x := K)).mul hsq
    refine squeeze_zero (fun D => integral_nonneg fun _ => sq_nonneg _) (fun D => ?_) hub
    have hcs := integral_mul_le_sqrt_sq_mul_sqrt_sq (μ D) (hM_lp w hw D) (hδ_lp D)
    have hpow4 : (fun ω => (δ_op D ω ^ 2) ^ 2) = fun ω => δ_op D ω ^ 4 := by funext ω; ring
    rw [hpow4] at hcs
    have hprod_int : Integrable (fun ω => |M_op D ω ^ (2 * (w.length - 1)) * δ_op D ω ^ 2|) (μ D) :=
      ((hM_lp w hw D).integrable_mul (hδ_lp D)).abs
    have hpt (ω : Ω_sp D) : ‖r D ω‖ ^ 2 ≤
        (4 * (w.length : ℝ) ^ 2) ^ 2 * |M_op D ω ^ (2 * (w.length - 1)) * δ_op D ω ^ 2| := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hbd D ω) 2
      have h2 : |M_op D ω ^ (2 * (w.length - 1)) * δ_op D ω ^ 2| =
          (M_op D ω ^ (w.length - 1)) ^ 2 * δ_op D ω ^ 2 := by
        rw [abs_of_nonneg (by dsimp [M_op]; positivity), pow_mul']
      rw [h2]; linarith [show (4 * (w.length : ℝ) ^ 2 * M_op D ω ^ (w.length - 1) * δ_op D ω) ^ 2 =
        (4 * (w.length : ℝ) ^ 2) ^ 2 * ((M_op D ω ^ (w.length - 1)) ^ 2 * δ_op D ω ^ 2) by ring]
    calc ∫ ω, ‖r D ω‖ ^ 2 ∂μ D
        ≤ ∫ ω, ((4 * (w.length : ℝ) ^ 2) ^ 2 * |M_op D ω ^ (2 * (w.length - 1)) * δ_op D ω ^ 2|) ∂μ D :=
          integral_mono (hr_int D).norm.integrable_sq (hprod_int.const_mul _) hpt
      _ = (4 * (w.length : ℝ) ^ 2) ^ 2 * ∫ ω, |M_op D ω ^ (2 * (w.length - 1)) * δ_op D ω ^ 2| ∂μ D :=
          integral_const_mul _ _
      _ ≤ (4 * (w.length : ℝ) ^ 2) ^ 2 *
            (Real.sqrt (∫ ω, (M_op D ω ^ (2 * (w.length - 1))) ^ 2 ∂μ D) *
             Real.sqrt (∫ ω, δ_op D ω ^ 4 ∂μ D)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ (4 * (w.length : ℝ) ^ 2) ^ 2 * (Real.sqrt M_mom * Real.sqrt (∫ ω, δ_op D ω ^ 4 ∂μ D)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hM_bd w hw D)) (Real.sqrt_nonneg _))
            (sq_nonneg _)
      _ = K * Real.sqrt (∫ ω, δ_op D ω ^ 4 ∂μ D) := by dsimp [K]; ring
  change Tendsto (fun D => exactCenteredCovC (μ D) (Xd D) (Yd D) -
      exactCenteredCovC (μ D) (X D) (Y D)) atTop (𝓝 0)
  simp_rw [hXd_eq, hYd_eq]
  exact exactCenteredCovC_tendsto_zero μ X Y r₁ r₂ c₁ c₂
    hX_int hY_int hr₁_lp hr₂_lp hV hVX hVY
    (hr_lim w₁ (by simp) r₁ hr₁_lp (hfluct w₁))
    (hr_lim w₂ (by simp) r₂ hr₂_lp (hfluct w₂))

/-- Direct complex exact-mean centered covariance preservation on literal PLUS trace words
against the ORIGINAL source (`app_o.tex:1382-1383`, `app_g.tex:365-369,375-376`), proved via
Cauchy–Schwarz / Hölder from operator-norm `L^p` moment bounds and `L⁴` concentration around
deterministic references `(Href_D, Oref_D)` (NO pointwise uniform operator-norm bound). -/
theorem plus_trace_word_centered_cov_tendsto_zero
    {Ω_sp : ℕ → Type*} [∀ D, MeasurableSpace (Ω_sp D)]
    (μ : ∀ D, Measure (Ω_sp D)) [∀ D, IsProbabilityMeasure (μ D)]
    (E : ∀ D, Ω_sp D → Fin D → ℝ) (B : ∀ D, Ω_sp D → Matrix (Fin D) (Fin D) ℂ)
    (ξ : ∀ D, Ω_sp D → ℝ) (hξ : ∀ D ω, ξ D ω ∈ Set.Icc 1 2)
    (Href Oref : ∀ D, Matrix (Fin D) (Fin D) ℂ)
    (w₁ w₂ : List Bool) {q Φ_scale M_mom V : ℝ} (hΦs : 0 < Φ_scale) (_hMm : 0 ≤ M_mom) (hV : 0 ≤ V)
    (hX_int : ∀ D, MemLp (fun ω => bohrTraceWord (E D ω) (selectedBohrCoupling q (B D ω)) w₁) 2 (μ D))
    (hY_int : ∀ D, MemLp (fun ω => bohrTraceWord (E D ω) (selectedBohrCoupling q (B D ω)) w₂) 2 (μ D))
    (hXp_int : ∀ D, MemLp (fun ω => bohrTraceWord (plusBohrEnergy (E D ω) Φ_scale (ξ D ω))
        (selectedBohrCoupling q (plusBohrCoupling (B D ω))) w₁) 2 (μ D))
    (hYp_int : ∀ D, MemLp (fun ω => bohrTraceWord (plusBohrEnergy (E D ω) Φ_scale (ξ D ω))
        (selectedBohrCoupling q (plusBohrCoupling (B D ω))) w₂) 2 (μ D))
    (hVX : ∀ D, ∫ ω, ‖bohrTraceWord (E D ω) (selectedBohrCoupling q (B D ω)) w₁ -
        ∫ ω', bohrTraceWord (E D ω') (selectedBohrCoupling q (B D ω')) w₁ ∂μ D‖ ^ 2 ∂μ D ≤ V)
    (hVY : ∀ D, ∫ ω, ‖bohrTraceWord (E D ω) (selectedBohrCoupling q (B D ω)) w₂ -
        ∫ ω', bohrTraceWord (E D ω') (selectedBohrCoupling q (B D ω')) w₂ ∂μ D‖ ^ 2 ∂μ D ≤ V)
    (hM_lp : ∀ w ∈ ({w₁, w₂} : Finset (List Bool)), ∀ D,
        MemLp (fun ω => (max 1 (max ‖diagonal (fun i => (E D ω i : ℂ))‖
          (max ‖selectedBohrCoupling q (B D ω)‖ (max ‖Href D‖ ‖Oref D‖))) +
          max (1 / (2 * Φ_scale)) |selectedBohrCouplingScale q|) ^ (2 * (w.length - 1))) 2 (μ D))
    (hM_bd : ∀ w ∈ ({w₁, w₂} : Finset (List Bool)), ∀ D,
        ∫ ω, ((max 1 (max ‖diagonal (fun i => (E D ω i : ℂ))‖
          (max ‖selectedBohrCoupling q (B D ω)‖ (max ‖Href D‖ ‖Oref D‖))) +
          max (1 / (2 * Φ_scale)) |selectedBohrCouplingScale q|) ^ (2 * (w.length - 1))) ^ 2 ∂μ D ≤ M_mom)
    (hδ_lp : ∀ D, MemLp (fun ω => (max ‖diagonal (fun i => (E D ω i : ℂ)) - Href D‖
        ‖selectedBohrCoupling q (B D ω) - Oref D‖) ^ 2) 2 (μ D))
    (hδ_lim : Tendsto (fun D => ∫ ω, (max ‖diagonal (fun i => (E D ω i : ℂ)) - Href D‖
        ‖selectedBohrCoupling q (B D ω) - Oref D‖) ^ 4 ∂μ D) atTop (𝓝 0)) :
    Tendsto (fun D =>
      exactCenteredCovC (μ D)
        (fun ω => bohrTraceWord (plusBohrEnergy (E D ω) Φ_scale (ξ D ω))
          (selectedBohrCoupling q (plusBohrCoupling (B D ω))) w₁)
        (fun ω => bohrTraceWord (plusBohrEnergy (E D ω) Φ_scale (ξ D ω))
          (selectedBohrCoupling q (plusBohrCoupling (B D ω))) w₂) -
      exactCenteredCovC (μ D)
        (fun ω => bohrTraceWord (E D ω) (selectedBohrCoupling q (B D ω)) w₁)
        (fun ω => bohrTraceWord (E D ω) (selectedBohrCoupling q (B D ω)) w₂)) atTop (𝓝 0) := by
  let X (D : ℕ) (ω : Ω_sp D) : ℂ := bohrTraceWord (E D ω) (selectedBohrCoupling q (B D ω)) w₁
  let Y (D : ℕ) (ω : Ω_sp D) : ℂ := bohrTraceWord (E D ω) (selectedBohrCoupling q (B D ω)) w₂
  let Xp (D : ℕ) (ω : Ω_sp D) : ℂ := bohrTraceWord (plusBohrEnergy (E D ω) Φ_scale (ξ D ω))
      (selectedBohrCoupling q (plusBohrCoupling (B D ω))) w₁
  let Yp (D : ℕ) (ω : Ω_sp D) : ℂ := bohrTraceWord (plusBohrEnergy (E D ω) Φ_scale (ξ D ω))
      (selectedBohrCoupling q (plusBohrCoupling (B D ω))) w₂
  let c₁ (D : ℕ) : ℂ :=
    (bohrEvalWord (darkCompProj D * Href D * darkCompProj D)
      (darkCompProj D * Oref D * darkCompProj D) w₁).trace -
     (bohrEvalWord (Href D) (Oref D) w₁).trace
  let c₂ (D : ℕ) : ℂ :=
    (bohrEvalWord (darkCompProj D * Href D * darkCompProj D)
      (darkCompProj D * Oref D * darkCompProj D) w₂).trace -
     (bohrEvalWord (Href D) (Oref D) w₂).trace
  let r₁ (D : ℕ) (ω : Ω_sp D) : ℂ := Xp D ω - X D ω - c₁ D
  let r₂ (D : ℕ) (ω : Ω_sp D) : ℂ := Yp D ω - Y D ω - c₂ D
  have hXp_eq (D : ℕ) : Xp D = fun ω => X D ω + c₁ D + r₁ D ω := by funext ω; dsimp [r₁]; ring
  have hYp_eq (D : ℕ) : Yp D = fun ω => Y D ω + c₂ D + r₂ D ω := by funext ω; dsimp [r₂]; ring
  let δ_scale : ℝ := max (1 / (2 * Φ_scale)) |selectedBohrCouplingScale q|
  have hδs_nn : 0 ≤ δ_scale := le_trans (abs_nonneg _) (le_max_right _ _)
  let M_op (D : ℕ) (ω : Ω_sp D) : ℝ :=
    max 1 (max ‖diagonal (fun i => (E D ω i : ℂ))‖
      (max ‖selectedBohrCoupling q (B D ω)‖ (max ‖Href D‖ ‖Oref D‖)))
  let Mp_op (D : ℕ) (ω : Ω_sp D) : ℝ := M_op D ω + δ_scale
  let δ_op (D : ℕ) (ω : Ω_sp D) : ℝ :=
    max ‖diagonal (fun i => (E D ω i : ℂ)) - Href D‖
      ‖selectedBohrCoupling q (B D ω) - Oref D‖
  have hfluct (w : List Bool) (D : ℕ) (hD : 2 ≤ D) (ω : Ω_sp D) :
      ‖bohrTraceWord (plusBohrEnergy (E D ω) Φ_scale (ξ D ω))
          (selectedBohrCoupling q (plusBohrCoupling (B D ω))) w -
        bohrTraceWord (E D ω) (selectedBohrCoupling q (B D ω)) w -
        ((bohrEvalWord (darkCompProj D * Href D * darkCompProj D)
          (darkCompProj D * Oref D * darkCompProj D) w).trace -
         (bohrEvalWord (Href D) (Oref D) w).trace)‖ ≤
      ((D : ℝ) * (w.length : ℝ) * (δ_scale * plusBohrEpsilon D) +
        4 * (w.length : ℝ) ^ 2 * δ_op D ω) * Mp_op D ω ^ (w.length - 1) := by
    let Hp := diagonal (fun i => (plusBohrEnergy (E D ω) Φ_scale (ξ D ω) i : ℂ))
    let Hd := diagonal (fun i => (darkBohrEnergy (E D ω) i : ℂ))
    let Op := selectedBohrCoupling q (plusBohrCoupling (B D ω))
    let Od := selectedBohrCoupling q (darkBohrCoupling (B D ω))
    have hHd_eq : Hd = darkCompProj D * diagonal (fun i => (E D ω i : ℂ)) * darkCompProj D :=
      darkBohrEnergy_diag_eq_mul (E D ω)
    have hOd_eq : Od = darkCompProj D * selectedBohrCoupling q (B D ω) * darkCompProj D := by
      dsimp [Od]; rw [selectedBohrCoupling_dark, darkBohrCoupling_eq_mul]
    have hM1 : 1 ≤ M_op D ω := le_max_left _ _
    have hMp1 : 1 ≤ Mp_op D ω := by dsimp [Mp_op]; linarith
    have hMMp : M_op D ω ≤ Mp_op D ω := by dsimp [Mp_op]; linarith
    have hδ0 : 0 ≤ δ_op D ω := le_trans (norm_nonneg _) (le_max_left _ _)
    have hH : ‖diagonal (fun i => (E D ω i : ℂ))‖ ≤ M_op D ω :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hO : ‖selectedBohrCoupling q (B D ω)‖ ≤ M_op D ω :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hHr : ‖Href D‖ ≤ M_op D ω :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hOr : ‖Oref D‖ ≤ M_op D ω :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hHd_norm : ‖Hd‖ ≤ M_op D ω := by
      rw [hHd_eq]
      have := darkBohrCoupling_norm_le (diagonal fun i => (E D ω i : ℂ))
      rw [darkBohrCoupling_eq_mul] at this
      exact this.trans hH
    have hOd_norm : ‖Od‖ ≤ M_op D ω := by
      dsimp [Od]; rw [selectedBohrCoupling_dark]
      exact (darkBohrCoupling_norm_le _).trans hO
    have heps_nn : 0 ≤ plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
    have heps1 : plusBohrEpsilon D ≤ 1 := by
      unfold plusBohrEpsilon
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hD1)
    have hdH : ‖Hp - Hd‖ ≤ δ_scale * plusBohrEpsilon D :=
      (plusBohrEnergy_diag_diff_norm_le (by omega) (E D ω) hΦs (hξ D ω)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) heps_nn)
    have hdO : ‖Op - Od‖ ≤ δ_scale * plusBohrEpsilon D := by
      have hsub : Op - Od = (selectedBohrCouplingScale q : ℂ) •
          (plusBohrCoupling (B D ω) - darkBohrCoupling (B D ω)) := by
        dsimp [Op, Od]; simp [selectedBohrCoupling, smul_sub]
      rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (plusBohrCoupling_diff_norm_le hD (B D ω)) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) heps_nn)
    have hHp_norm : ‖Hp‖ ≤ Mp_op D ω := by
      calc ‖Hp‖ = ‖(Hp - Hd) + Hd‖ := by abel_nf
        _ ≤ ‖Hp - Hd‖ + ‖Hd‖ := norm_add_le _ _
        _ ≤ δ_scale * 1 + M_op D ω :=
            add_le_add (hdH.trans (mul_le_mul_of_nonneg_left heps1 hδs_nn)) hHd_norm
        _ = Mp_op D ω := by dsimp [Mp_op]; ring
    have hOp_norm : ‖Op‖ ≤ Mp_op D ω := by
      calc ‖Op‖ = ‖(Op - Od) + Od‖ := by abel_nf
        _ ≤ ‖Op - Od‖ + ‖Od‖ := norm_add_le _ _
        _ ≤ δ_scale * 1 + M_op D ω :=
            add_le_add (hdO.trans (mul_le_mul_of_nonneg_left heps1 hδs_nn)) hOd_norm
        _ = Mp_op D ω := by dsimp [Mp_op]; ring
    have hb1 := plus_trace_word_diff_bound hD (E D ω) (B D ω) (q := q) hΦs (hξ D ω) hMp1
      (hHd_norm.trans hMMp) hHp_norm (hOd_norm.trans hMMp) hOp_norm w
    have hb2 := dark_trace_word_fluctuation_bound
      (diagonal fun i => (E D ω i : ℂ)) (selectedBohrCoupling q (B D ω))
      (Href D) (Oref D) hM1 hδ0 hH hO hHr hOr (le_max_left _ _) (le_max_right _ _) w
    have hpow_le : M_op D ω ^ (w.length - 1) ≤ Mp_op D ω ^ (w.length - 1) :=
      pow_le_pow_left₀ (by linarith) hMMp _
    have hsplit :
        bohrTraceWord (plusBohrEnergy (E D ω) Φ_scale (ξ D ω))
            (selectedBohrCoupling q (plusBohrCoupling (B D ω))) w -
          bohrTraceWord (E D ω) (selectedBohrCoupling q (B D ω)) w -
          ((bohrEvalWord (darkCompProj D * Href D * darkCompProj D)
            (darkCompProj D * Oref D * darkCompProj D) w).trace -
           (bohrEvalWord (Href D) (Oref D) w).trace) =
        ((bohrEvalWord Hp Op w - bohrEvalWord Hd Od w).trace) +
        ((bohrEvalWord (darkCompProj D * diagonal (fun i => (E D ω i : ℂ)) * darkCompProj D)
            (darkCompProj D * selectedBohrCoupling q (B D ω) * darkCompProj D) w -
          bohrEvalWord (diagonal fun i => (E D ω i : ℂ)) (selectedBohrCoupling q (B D ω)) w).trace -
         (bohrEvalWord (darkCompProj D * Href D * darkCompProj D)
            (darkCompProj D * Oref D * darkCompProj D) w -
          bohrEvalWord (Href D) (Oref D) w).trace) := by
      unfold bohrTraceWord; dsimp [Hp, Op]
      rw [← hHd_eq, ← hOd_eq]; simp [Matrix.trace_sub]; ring
    rw [hsplit]
    calc ‖_‖ ≤ ‖(bohrEvalWord Hp Op w - bohrEvalWord Hd Od w).trace‖ +
            ‖(bohrEvalWord (darkCompProj D * diagonal (fun i => (E D ω i : ℂ)) * darkCompProj D)
                (darkCompProj D * selectedBohrCoupling q (B D ω) * darkCompProj D) w -
              bohrEvalWord (diagonal fun i => (E D ω i : ℂ)) (selectedBohrCoupling q (B D ω)) w).trace -
             (bohrEvalWord (darkCompProj D * Href D * darkCompProj D)
                (darkCompProj D * Oref D * darkCompProj D) w -
              bohrEvalWord (Href D) (Oref D) w).trace‖ := norm_add_le _ _
      _ ≤ (D : ℝ) * (w.length : ℝ) * Mp_op D ω ^ (w.length - 1) * (δ_scale * plusBohrEpsilon D) +
            4 * (w.length : ℝ) ^ 2 * M_op D ω ^ (w.length - 1) * δ_op D ω := add_le_add hb1 hb2
      _ ≤ (D : ℝ) * (w.length : ℝ) * Mp_op D ω ^ (w.length - 1) * (δ_scale * plusBohrEpsilon D) +
            4 * (w.length : ℝ) ^ 2 * Mp_op D ω ^ (w.length - 1) * δ_op D ω :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 4 * (w.length : ℝ) ^ 2)) hδ0)
      _ = _ := by ring
  have hr₁_lp (D : ℕ) : MemLp (r₁ D) 2 (μ D) := ((hXp_int D).sub (hX_int D)).sub (memLp_const (c₁ D))
  have hr₂_lp (D : ℕ) : MemLp (r₂ D) 2 (μ D) := ((hYp_int D).sub (hY_int D)).sub (memLp_const (c₂ D))
  have hr_lim (w : List Bool) (hw : w ∈ ({w₁, w₂} : Finset (List Bool))) (r : ∀ D, Ω_sp D → ℂ)
      (hr_int : ∀ D, MemLp (r D) 2 (μ D))
      (hbd : ∀ D, 2 ≤ D → ∀ ω, ‖r D ω‖ ≤
        ((D : ℝ) * (w.length : ℝ) * (δ_scale * plusBohrEpsilon D) +
          4 * (w.length : ℝ) ^ 2 * δ_op D ω) * Mp_op D ω ^ (w.length - 1)) :
      Tendsto (fun D => ∫ ω, ‖r D ω‖ ^ 2 ∂μ D) atTop (𝓝 0) := by
    let K₁ := (w.length : ℝ) * δ_scale
    let K₂ := 4 * (w.length : ℝ) ^ 2
    have hD_eps : Tendsto (fun D : ℕ => (D : ℝ) * plusBohrEpsilon D) atTop (𝓝 0) := by
      have hinv : Tendsto (fun D : ℕ => ((D : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      refine hinv.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with D hD
      have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      unfold plusBohrEpsilon; field_simp
    have hsq_lim : Tendsto (fun D => Real.sqrt (∫ ω, δ_op D ω ^ 4 ∂μ D)) atTop (𝓝 0) := by
      simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hδ_lim
    have hub : Tendsto (fun D : ℕ =>
        2 * (K₁ * ((D : ℝ) * plusBohrEpsilon D)) ^ 2 * Real.sqrt M_mom +
        2 * K₂ ^ 2 * Real.sqrt M_mom * Real.sqrt (∫ ω, δ_op D ω ^ 4 ∂μ D)) atTop (𝓝 0) := by
      have hA := ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (((tendsto_const_nhds (x := K₁)).mul hD_eps).pow 2)).mul (tendsto_const_nhds (x := Real.sqrt M_mom))
      have hB := (tendsto_const_nhds (x := 2 * K₂ ^ 2 * Real.sqrt M_mom)).mul hsq_lim
      simpa using hA.add hB
    refine squeeze_zero' (Eventually.of_forall fun D => integral_nonneg fun _ => sq_nonneg _)
      ?_ hub
    filter_upwards [Filter.eventually_ge_atTop 2] with D hD
    have hMp_lp := hM_lp w hw D
    have hcs1 := integral_mul_le_sqrt_sq_mul_sqrt_sq (μ D) hMp_lp (memLp_const (1 : ℝ))
    have hcs2 := integral_mul_le_sqrt_sq_mul_sqrt_sq (μ D) hMp_lp (hδ_lp D)
    have hpow4 : (fun ω => (δ_op D ω ^ 2) ^ 2) = fun ω => δ_op D ω ^ 4 := by funext ω; ring
    rw [hpow4] at hcs2
    have hcs1' : ∫ ω, Mp_op D ω ^ (2 * (w.length - 1)) ∂μ D ≤ Real.sqrt M_mom := by
      change ∫ ω, |Mp_op D ω ^ (2 * (w.length - 1)) * 1| ∂μ D ≤ _ at hcs1
      have habs : ∀ ω, |Mp_op D ω ^ (2 * (w.length - 1)) * 1| = Mp_op D ω ^ (2 * (w.length - 1)) := by
        intro ω; rw [mul_one, abs_of_nonneg]; dsimp [Mp_op, M_op]; positivity
      simp_rw [habs] at hcs1
      have h1 : Real.sqrt (∫ _ω : Ω_sp D, (1 : ℝ) ^ 2 ∂μ D) = 1 := by simp
      rw [h1, mul_one] at hcs1
      exact hcs1.trans (Real.sqrt_le_sqrt (hM_bd w hw D))
    have hMp_int1 : Integrable (fun ω => Mp_op D ω ^ (2 * (w.length - 1))) (μ D) :=
      hMp_lp.integrable one_le_two
    have hprod_int : Integrable (fun ω => |Mp_op D ω ^ (2 * (w.length - 1)) * δ_op D ω ^ 2|) (μ D) :=
      (hMp_lp.integrable_mul (hδ_lp D)).abs
    have hpt (ω : Ω_sp D) : ‖r D ω‖ ^ 2 ≤
        2 * (K₁ * ((D : ℝ) * plusBohrEpsilon D)) ^ 2 * Mp_op D ω ^ (2 * (w.length - 1)) +
        2 * K₂ ^ 2 * |Mp_op D ω ^ (2 * (w.length - 1)) * δ_op D ω ^ 2| := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hbd D hD ω) 2
      have h2ab (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
      have hpow : (Mp_op D ω ^ (w.length - 1)) ^ 2 = Mp_op D ω ^ (2 * (w.length - 1)) := by
        rw [pow_mul']
      have habs : |Mp_op D ω ^ (2 * (w.length - 1)) * δ_op D ω ^ 2| =
          Mp_op D ω ^ (2 * (w.length - 1)) * δ_op D ω ^ 2 :=
        abs_of_nonneg (by dsimp [Mp_op, M_op]; positivity)
      rw [habs]
      have hMp2_nn : 0 ≤ Mp_op D ω ^ (2 * (w.length - 1)) := by dsimp [Mp_op, M_op]; positivity
      have hrew : (D : ℝ) * (w.length : ℝ) * (δ_scale * plusBohrEpsilon D) =
          K₁ * ((D : ℝ) * plusBohrEpsilon D) := by dsimp [K₁]; ring
      rw [hrew, mul_pow, hpow] at h1
      have h3 := mul_le_mul_of_nonneg_right (h2ab (K₁ * ((D : ℝ) * plusBohrEpsilon D)) (K₂ * δ_op D ω)) hMp2_nn
      dsimp [K₂] at h3 ⊢
      linarith [h1, h3]
    calc ∫ ω, ‖r D ω‖ ^ 2 ∂μ D
        ≤ ∫ ω, (2 * (K₁ * ((D : ℝ) * plusBohrEpsilon D)) ^ 2 * Mp_op D ω ^ (2 * (w.length - 1)) +
            2 * K₂ ^ 2 * |Mp_op D ω ^ (2 * (w.length - 1)) * δ_op D ω ^ 2|) ∂μ D :=
          integral_mono (hr_int D).norm.integrable_sq
            ((hMp_int1.const_mul _).add (hprod_int.const_mul _)) hpt
      _ = 2 * (K₁ * ((D : ℝ) * plusBohrEpsilon D)) ^ 2 * (∫ ω, Mp_op D ω ^ (2 * (w.length - 1)) ∂μ D) +
          2 * K₂ ^ 2 * (∫ ω, |Mp_op D ω ^ (2 * (w.length - 1)) * δ_op D ω ^ 2| ∂μ D) := by
          rw [integral_add (hMp_int1.const_mul _) (hprod_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * (K₁ * ((D : ℝ) * plusBohrEpsilon D)) ^ 2 * Real.sqrt M_mom +
          2 * K₂ ^ 2 * (Real.sqrt M_mom * Real.sqrt (∫ ω, δ_op D ω ^ 4 ∂μ D)) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left hcs1' (by positivity))
            (mul_le_mul_of_nonneg_left
              (hcs2.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hM_bd w hw D))
                (Real.sqrt_nonneg _))) (by positivity))
      _ = _ := by ring
  change Tendsto (fun D => exactCenteredCovC (μ D) (Xp D) (Yp D) -
      exactCenteredCovC (μ D) (X D) (Y D)) atTop (𝓝 0)
  simp_rw [hXp_eq, hYp_eq]
  exact exactCenteredCovC_tendsto_zero μ X Y r₁ r₂ c₁ c₂
    hX_int hY_int hr₁_lp hr₂_lp hV hVX hVY
    (hr_lim w₁ (by simp) r₁ hr₁_lp (hfluct w₁))
    (hr_lim w₂ (by simp) r₂ hr₂_lp (hfluct w₂))

end LiteralTraceWordCenteredCovariances

#print axioms selectedBohrCoupling_dark
#print axioms bohrTickDensity_diag_eq_tickLaw
#print axioms plus_orig_tick_population_l1_bound
#print axioms plus_orig_tick_population_tendsto_zero
#print axioms dark_orig_semigroup_bound
#print axioms plus_orig_semigroup_bound
#print axioms plus_orig_semigroup_tendsto_zero
#print axioms bohrQuantumRecordExpectation_eq_path
#print axioms bohrQuantumRecordExpectation_dark_eq_path
#print axioms bohr_quantum_vs_good_path_record_bound
#print axioms bohr_expected_jumps_le
#print axioms bohr_thermal_and_positive_mass_prior_bound
#print axioms dark_orig_quantum_record_bound
#print axioms plus_dark_path_law_l1_bound
#print axioms plus_orig_quantum_record_bound
#print axioms dark_orig_quantum_record_tendsto_zero
#print axioms plus_orig_quantum_record_tendsto_zero
#print axioms bohr_quantum_record_prior_l1_lip
#print axioms bohr_gibbs_conditioned_prior_l1_diff
#print axioms bohr_interval_conditioned_gibbs_prior_record_bound
#print axioms bohr_interval_conditioned_gibbs_prior_tendsto_zero
#print axioms exactCenteredCovC_tendsto_zero
#print axioms capped_ratio_l2_diff_bound
#print axioms dark_trace_word_centered_cov_tendsto_zero
#print axioms plus_trace_word_centered_cov_tendsto_zero

end SixBirdsBH.Replica.Gravitational
