import SixBirdsBH.Replica.Gravitational.BohrClippingComparison
import SixBirdsBH.Replica.Gravitational.BohrDarkPlusPreservation
import SixBirdsBH.Replica.Gravitational.BohrDarkPlusReturn
import SixBirdsBH.Replica.Gravitational.BohrNativeCouplingMoment
import SixBirdsBH.Replica.Gravitational.BohrRateMoments
import SixBirdsBH.Replica.Scrambling.HaarRowMoments
import SixBirdsBH.Replica.Gravitational.HawkingDropKernel
import SixBirdsBH.Replica.CanonicalHalfKernelLimit
import SixBirdsBH.Replica.PhysicalGaussianMoments
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bohr Cooling Kernel Limits, Growing-Source Clipping, and Fourth-Moment Return

Public Lean mechanization of core obligations for `prop:cooling` (i) and (iii):

1. **Part (i) — Growing-source clipping comparison & discrete-to-continuous clock limit:**
   - `bohr_quantum_vs_classical_record_bound`: exact finite-`D` comparison between the retained
     quantum Born emission record (`bohrQuantumRecordExpectation`) and the classical Markov path
     record (`bohrPathRecordExpectation`), bounded by `2 F * min 1 (bohrFirstVisitWeight ...)`.
   - `bohr_growing_source_clipping_record_tendsto_zero`: growing-dimension ensemble comparison using
     the logarithmic operator-norm truncation `M_cut(D) = ((1 - α) / (2 T g²)) log D`, proving that
     any sublinear bad-block rank `k_bad ≤ C_q D^α` (`0 ≤ α < 1`, including `α = 1/12`) plus a
     uniform coupling second moment `E[‖O_D‖²] ≤ M₂` and thermal / positive-mass prior ceiling
     `prior_D i ≤ 1 / (D z_min)` drive the ensemble-averaged quantum-vs-classical record discrepancy
     to `0` uniformly over all ticks `N_D δ_D ≤ T`.
   - `bohr_discrete_tick_to_continuous_semigroup_bound` and
     `bohr_discrete_tick_to_continuous_semigroup_tendsto_zero`: Order Limit 1 (`δ → 0⁺` at fixed
     `D, q`), proving exact `O(δ)` row-`ℓ¹` convergence of `bohrTickPopulation^N` to the continuous-
     clock Markov semigroup `exp ((N δ) • bohrGeneratorMatrix)`.

2. **Part (i) — Ordered finite-source-to-Mehler (`D → ∞`, fixed `q`) & Mehler-to-Gamma (`λ → 0⁺`)
   kernel and semigroup limits:**
   - `bohr_raw_q_density_angle_pullback`: exact angle-coordinate pullback identity
     `bohrRawQDensity lam (a cos (lam v)) * (a lam sin (lam v)) = canonicalQEdgeProbabilityDensity lam v`.
   - `bohr_mehler_scaled_kernel_exact_qgamma`: exact cancellation of all `λ`, `(1 - q)`, and
     `(q; q)_∞` factors converting `a_λ² K_Mehler(a cos(λu), a cos(λv)) ρ_q(v)` into
     `canonicalQEdgeDensity lam v * canonicalQGammaModSq lam 2 (u+v) * canonicalQGammaModSq lam 2 (u-v)
      / ((1 + q)(1 + q + q²))`.
   - `bohr_mehler_drop_rate_uniform_tendsto_gamma`, `bohr_mehler_drop_rate_L1_row_tendsto_gamma`,
     and `bohr_mehler_to_gamma_semigroup_convergence_and_frequency_return`: Order Limit 3
     (`λ → 0⁺`), proving uniform convergence on compact triangles `0 ≤ v ≤ u ≤ U`, uniform `L¹`
     row-kernel convergence, operator-norm convergence of the downward jump generators on `C[0, U]`,
     unit-contraction population-semigroup convergence on `C[0, U]` via Banach-algebra Duhamel on
     `[0, T]`, and composition with `emission_frequency_pushforward` for the finite-energy
     emitted-frequency law.
   - `bohr_finite_source_to_mehler_generator_and_semigroup_tendsto`: Order Limit 2 (`D → ∞` at
     fixed `q = e^{-λ}`), proving from weak empirical spectral convergence `μ_D → ν_q` and
     continuity of `bohrMehlerKernel` that the discrete Mehler-baseline generator converges
     uniformly on `[-a, a]` to the continuum Mehler generator `L_q` on `C([-a, a], ℝ)`, and
     lifting uniform row-`ℓ¹` transition-rate agreement
     (`sup_i ∑_j |r_D i j - (1 / D) K_q(z_D i, z_D j)| → 0`) to uniform finite-horizon
     population-semigroup convergence on continuous tests `f ∈ C([-a, a], ℝ)` over `[0, T]`
     (full marked-record convergence requires its own return).

3. **Part (iii) — Source-wide fourth coupling moment & finite-`D` small-tick conditional limit:**
   - `bohr_centered_gaussian_fourth`, `bohr_gaussian_diagonal_max_fourth_moment`,
     `bohr_gaussian_pair_field_fourth_moment`, `bohr_native_pair_coupling_fourth_moment`:
     dimension-uniform `L⁴` moment bound (`MemLp 4`) for the literal assembled pair-transfer and
     winding-repaired coupling matrix `bohrNativePairCoupling` under the same source hypotheses
     as `bohr_native_pair_coupling_moment`, without independence assumptions.
   - `bohr_native_pair_tagged_conditional_limit`: discharges `bohr_tagged_rate_moments` and
     `bohr_measurable_ensemble_conditional_limit` on `selectedBohrCoupling (canonicalHeatQ lam)
     (bohrNativePairCoupling ...)`.

4. **Part (iii) — Simple-spectrum tagged rates, generalized block transfer, & `1/D + o(D⁻¹)` return:**
   - `bohr_simple_one_and_two_tag_rates`: exact operator-to-sum identities from
     `bohr_tag_map_gap_formula` for injective spectra and diagonal densities.
   - `bohr_haar_two_emission_general_three_term_split` &
     `bohr_conditioned_block_partition_two_tag_split`: unequal-normalization Haar block 3-term
     decomposition isolating the scalar-pair baseline, leading `1/D` pinched connected trace
     `C₄(Q, P)`, and explicit `O(1 / (D n_V))` inverse-Gram remainder, plus a deterministic
     energy-block partition split (carrying no conditioned source measure) with intra-block bath
     bound `≤ ΔE_block / Ω`.
   - `bohr_tagged_conditional_rate_o_inv_D_return`: exact finite-`D` quotient remainder identity and
     `o(D⁻¹)` conditional-rate expansion `Q_0 / A_0 + C_χ / (D A_0) + o(D⁻¹)`.

## Remaining Open Outside This Public Lean Module
Instantiating the random-matrix source draw to supply: (a) the high-probability `k_bad ≤ C_q D^{1/12}`
clipping rank event, (b) weak empirical convergence `μ_D → ν_q` and the uniform row-`ℓ¹`
generator-rate agreement hypothesis `sup_i ∑_j |r_D i j - (1 / D) K_q(z_D i, z_D j)| → 0` with
`bohrFixedQMehlerKernel` (entrywise mean agreement alone does not imply draw-wise row-`ℓ¹`
agreement), together with lifting population-semigroup convergence on continuous tests to convergence
of the full marked emission record, (c) reference data, winding kernels, and joint Gaussian fields
realizing `bohrNativePairCoupling`, and (d) the conditioned Haar identification (the deterministic
block split carries no conditioned source measure), the pinched 4-point connected cumulant `c_4^Q`,
and the source-specific `o(D⁻¹)` scalar-pair / first-tag error bounds on the actual random-matrix
draw remain in the written analysis.
-/

noncomputable section
open Filter Matrix Finset MeasureTheory ProbabilityTheory Set Topology
open SixBirdsBH.Replica SixBirdsBH.Replica.Scrambling SixBirdsQGGR
open scoped BigOperators Matrix ENNReal NNReal Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

/-! ### Section 1: Growing-Source Clipping Comparison & Discrete-to-Continuous Clock Limit -/

section GrowingSourceClippingAndClock

private theorem bohr_path_law_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ) {Ω δ : ℝ} (hΩ : 0 < Ω) (hδ : 0 ≤ δ)
    (prior : I → ℝ) (hprior : ∀ i, 0 ≤ prior i) (N : ℕ) (path : Fin (N + 1) → I) :
    0 ≤ bohrPathLaw E O g Ω δ prior N path := by
  unfold bohrPathLaw
  refine mul_nonneg (hprior _) (Finset.prod_nonneg fun m _ => ?_)
  unfold bohrTickPopulation
  have hr : 0 ≤ bohrSimpleRate E O g Ω (path m.castSucc) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hfac : 0 ≤ emissionTickFactor δ (bohrSimpleRate E O g Ω (path m.castSucc)) :=
    (div_nonneg hδ (by positivity)).trans (bohr_tick_factor_bounds hδ hr).1
  have htr : 0 ≤ bohrSimpleTransitionRate E O g Ω (path m.castSucc) (path m.succ) := by
    unfold bohrSimpleTransitionRate emissionBath
    exact mul_nonneg (mul_nonneg (sq_nonneg _)
      (div_nonneg (le_max_right _ _) (add_nonneg hΩ.le (le_max_right _ _))))
      (Complex.normSq_nonneg _)
  split_ifs <;> positivity

private theorem bohr_path_law_sum {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) (δ : ℝ)
    (prior : I → ℝ) (N : ℕ) :
    ∑ path : Fin (N + 1) → I, bohrPathLaw E O g Ω δ prior N path = ∑ i : I, prior i := by
  induction N with
  | zero =>
    let e : (Fin 1 → I) ≃ I := Equiv.funUnique (Fin 1) I
    rw [← Equiv.sum_comp e.symm]
    apply Finset.sum_congr rfl
    intro i _
    simp [bohrPathLaw, e]
  | succ N ih =>
    let e : (Fin (N + 2) → I) ≃ (Fin (N + 1) → I) × I :=
      { toFun := fun p => (fun m => p m.castSucc, p (Fin.last (N + 1)))
        invFun := fun q => Fin.snoc q.1 q.2
        left_inv := fun p => by
          ext m
          refine Fin.lastCases ?_ (fun k => ?_) m
          · simp
          · simp [Fin.snoc_castSucc]
        right_inv := fun ⟨p, x⟩ => by
          ext m
          · simp [Fin.snoc_castSucc]
          · simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hterm (p : Fin (N + 1) → I) (x : I) :
        bohrPathLaw E O g Ω δ prior (N + 1) (e.symm (p, x)) =
          bohrPathLaw E O g Ω δ prior N p *
            bohrTickPopulation E O g Ω δ (p (Fin.last N)) x := by
      unfold bohrPathLaw
      rw [Fin.prod_univ_castSucc]
      have h0 : (e.symm (p, x)) 0 = p 0 := by simp [e]
      have hlast : (e.symm (p, x)) (Fin.last N).castSucc = p (Fin.last N) := by simp [e]
      have hsucc_last : (e.symm (p, x)) (Fin.last N).succ = x := by simp [e]
      have hmid : ∀ m : Fin N,
          bohrTickPopulation E O g Ω δ ((e.symm (p, x)) m.castSucc.castSucc)
            ((e.symm (p, x)) m.castSucc.succ) =
          bohrTickPopulation E O g Ω δ (p m.castSucc) (p m.succ) := fun m => by
        have h1 : (e.symm (p, x)) m.castSucc.castSucc = p m.castSucc := by simp [e]
        have h2 : (e.symm (p, x)) m.castSucc.succ = p m.succ := by
          have hidx : m.castSucc.succ = m.succ.castSucc := Fin.ext rfl
          change Fin.snoc (α := fun _ => I) p x m.castSucc.succ = p m.succ
          rw [hidx, Fin.snoc_castSucc]
        rw [h1, h2]
      rw [h0, hlast, hsucc_last]
      simp_rw [hmid]
      ring
    simp_rw [hterm, ← Finset.mul_sum, bohrTickPopulation_row_sum E O g hΩ δ, mul_one]
    exact ih

private theorem bohr_good_path_sum_eq_before_first_visit {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) (bad : Finset I) (prior : I → ℝ) :
    ∀ (N : ℕ) (j : I),
      (∑ path : Fin (N + 1) → I,
        if path (Fin.last N) = j ∧ ∀ m : Fin (N + 1), path m ∉ bad then
          bohrPathLaw E O g Ω δ prior N path
        else 0) =
      bohrBeforeFirstVisit E O g Ω δ bad prior N j
  | 0, j => by
    let e : (Fin 1 → I) ≃ I := Equiv.funUnique (Fin 1) I
    rw [← Equiv.sum_comp e.symm]
    rw [Finset.sum_eq_single j]
    · by_cases hj : j ∈ bad
      · simp [bohrBeforeFirstVisit, hj, e]
      · simp [bohrBeforeFirstVisit, bohrPathLaw, hj, e]
    · intro i _ hij
      have hne : e.symm i (Fin.last 0) ≠ j := by simpa [e] using hij
      rw [if_neg (fun h => hne h.1)]
    · simp
  | N + 1, j => by
    let e : (Fin (N + 2) → I) ≃ (Fin (N + 1) → I) × I :=
      { toFun := fun p => (fun m => p m.castSucc, p (Fin.last (N + 1)))
        invFun := fun q => Fin.snoc q.1 q.2
        left_inv := fun p => by
          ext m
          refine Fin.lastCases ?_ (fun k => ?_) m
          · simp
          · simp [Fin.snoc_castSucc]
        right_inv := fun ⟨p, x⟩ => by
          ext m
          · simp [Fin.snoc_castSucc]
          · simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    by_cases hj : j ∈ bad
    · rw [bohrBeforeFirstVisit, if_pos hj]
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun x _ => ?_
      split_ifs with h
      · exfalso
        have hx : x = j := by simpa [e] using h.1
        have hnb := h.2 (Fin.last (N + 1))
        simp [e, hx, hj] at hnb
      · rfl
    · rw [bohrBeforeFirstVisit, if_neg hj]
      have hinner (p : Fin (N + 1) → I) :
          (∑ x : I,
            if (e.symm (p, x)) (Fin.last (N + 1)) = j ∧
                ∀ m : Fin (N + 2), (e.symm (p, x)) m ∉ bad then
              bohrPathLaw E O g Ω δ prior (N + 1) (e.symm (p, x))
            else 0) =
          (if ∀ m : Fin (N + 1), p m ∉ bad then
            bohrPathLaw E O g Ω δ prior N p *
              bohrTickPopulation E O g Ω δ (p (Fin.last N)) j
          else 0) := by
        rw [Finset.sum_eq_single j]
        · have hcond : ((e.symm (p, j)) (Fin.last (N + 1)) = j ∧
              ∀ m : Fin (N + 2), (e.symm (p, j)) m ∉ bad) ↔
              ∀ m : Fin (N + 1), p m ∉ bad := by
            constructor
            · intro h m
              have hm := h.2 m.castSucc
              simpa [e, Fin.snoc_castSucc] using hm
            · intro h
              refine ⟨by simp [e], fun m => Fin.lastCases ?_ (fun k => ?_) m⟩
              · simpa [e] using hj
              · simpa [e, Fin.snoc_castSucc] using h k
          rw [if_congr hcond rfl rfl]
          split_ifs with h
          · unfold bohrPathLaw
            rw [Fin.prod_univ_castSucc]
            have h0 : (e.symm (p, j)) 0 = p 0 := by simp [e]
            have hlast : (e.symm (p, j)) (Fin.last N).castSucc = p (Fin.last N) := by simp [e]
            have hsucc_last : (e.symm (p, j)) (Fin.last N).succ = j := by simp [e]
            have hmid : ∀ m : Fin N,
                bohrTickPopulation E O g Ω δ ((e.symm (p, j)) m.castSucc.castSucc)
                  ((e.symm (p, j)) m.castSucc.succ) =
                bohrTickPopulation E O g Ω δ (p m.castSucc) (p m.succ) := fun m => by
              have h1 : (e.symm (p, j)) m.castSucc.castSucc = p m.castSucc := by simp [e]
              have h2 : (e.symm (p, j)) m.castSucc.succ = p m.succ := by
                have hidx : m.castSucc.succ = m.succ.castSucc := Fin.ext rfl
                change Fin.snoc (α := fun _ => I) p j m.castSucc.succ = p m.succ
                rw [hidx, Fin.snoc_castSucc]
              rw [h1, h2]
            rw [h0, hlast, hsucc_last]
            simp_rw [hmid]
            ring
          · rfl
        · intro x _ hxj
          have : ¬ ((e.symm (p, x)) (Fin.last (N + 1)) = j) := by simpa [e] using hxj
          simp [this]
        · simp
      simp_rw [hinner]
      have hgroup : (∑ p : Fin (N + 1) → I,
          if ∀ m : Fin (N + 1), p m ∉ bad then
            bohrPathLaw E O g Ω δ prior N p *
              bohrTickPopulation E O g Ω δ (p (Fin.last N)) j
          else 0) =
        ∑ i : I, (∑ p : Fin (N + 1) → I,
          if p (Fin.last N) = i ∧ ∀ m : Fin (N + 1), p m ∉ bad then
            bohrPathLaw E O g Ω δ prior N p
          else 0) * bohrTickPopulation E O g Ω δ i j := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single (p (Fin.last N))]
        · by_cases hp : ∀ m : Fin (N + 1), p m ∉ bad <;> simp [hp]
        · intro i _ hne; simp [Ne.symm hne]
        · simp
      rw [hgroup]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [bohr_good_path_sum_eq_before_first_visit E O g Ω δ bad prior N i]

/-- Exact finite-`D` comparison between the actual retained quantum Born emission record
(`bohrQuantumRecordExpectation`) and the classical Markov path record (`bohrPathRecordExpectation`)
for any bounded history test `|Φ r| ≤ F`. Combines `bohr_quantum_vs_good_path_record_bound` with
the exact bad-path mass `bohrFirstVisitWeight`, and also caps by `2 F` for normalized priors. -/
theorem bohr_quantum_vs_classical_record_bound {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) {g Ω δ F : ℝ} (hΩ : 0 < Ω) (hδ : 0 ≤ δ) (hF : 0 ≤ F)
    (bad : Finset I) (hsimple : ∀ i ∉ bad, ∀ l, E l = E i → l = i)
    (prior : I → ℝ) (hprior_nn : ∀ i, 0 ≤ prior i) (hprior_sum : ∑ i, prior i = 1)
    (N : ℕ) (Φ : (Fin N → Option ℝ) → ℝ) (hΦ : ∀ r, |Φ r| ≤ F) :
    |bohrQuantumRecordExpectation E O g Ω δ prior N Φ -
      bohrPathRecordExpectation E O g Ω δ prior N Φ| ≤
      2 * F * min 1 (bohrFirstVisitWeight E O g Ω δ bad prior N) := by
  have hQ_vs_G := bohr_quantum_vs_good_path_record_bound E O (g := g) hΩ hδ hF bad hsimple prior hprior_nn N Φ hΦ
  have hgood_sum :
      (∑ path : Fin (N + 1) → I,
        if ∀ m : Fin (N + 1), path m ∉ bad then bohrPathLaw E O g Ω δ prior N path else 0) =
      ∑ j : I, bohrBeforeFirstVisit E O g Ω δ bad prior N j := by
    simp_rw [← bohr_good_path_sum_eq_before_first_visit E O g Ω δ bad prior N]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single (p (Fin.last N))]
    · by_cases hp : ∀ m : Fin (N + 1), p m ∉ bad <;> simp [hp]
    · intro j _ hne; simp [Ne.symm hne]
    · simp
  have hbad_sum :
      (∑ path : Fin (N + 1) → I,
        if ∀ m : Fin (N + 1), path m ∉ bad then 0 else bohrPathLaw E O g Ω δ prior N path) =
      bohrFirstVisitWeight E O g Ω δ bad prior N := by
    have hsplit : (∑ path : Fin (N + 1) → I, bohrPathLaw E O g Ω δ prior N path) =
        (∑ path : Fin (N + 1) → I,
          if ∀ m : Fin (N + 1), path m ∉ bad then bohrPathLaw E O g Ω δ prior N path else 0) +
        (∑ path : Fin (N + 1) → I,
          if ∀ m : Fin (N + 1), path m ∉ bad then 0 else bohrPathLaw E O g Ω δ prior N path) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : ∀ m : Fin (N + 1), p m ∉ bad <;> simp [hp]
    have hcons := bohr_before_first_visit_conservation E O g hΩ δ bad prior N
    rw [bohr_path_law_sum E O g hΩ δ prior N, hgood_sum] at hsplit
    linarith
  have hP_vs_G :
      |bohrPathRecordExpectation E O g Ω δ prior N Φ -
        bohrGoodPathRecordExpectation E O g Ω δ bad prior N Φ| ≤
      F * bohrFirstVisitWeight E O g Ω δ bad prior N := by
    have hdiff : bohrPathRecordExpectation E O g Ω δ prior N Φ -
        bohrGoodPathRecordExpectation E O g Ω δ bad prior N Φ =
        ∑ path : Fin (N + 1) → I,
          (if ∀ m : Fin (N + 1), path m ∉ bad then 0 else bohrPathLaw E O g Ω δ prior N path) *
            Φ (bohrPathFreqRecord E path) := by
      unfold bohrPathRecordExpectation bohrGoodPathRecordExpectation
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : ∀ m : Fin (N + 1), p m ∉ bad <;> simp [hp]
    rw [hdiff]
    calc |∑ path : Fin (N + 1) → I,
            (if ∀ m : Fin (N + 1), path m ∉ bad then 0 else bohrPathLaw E O g Ω δ prior N path) *
              Φ (bohrPathFreqRecord E path)|
        ≤ ∑ path : Fin (N + 1) → I,
            |(if ∀ m : Fin (N + 1), path m ∉ bad then 0 else bohrPathLaw E O g Ω δ prior N path) *
              Φ (bohrPathFreqRecord E path)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ path : Fin (N + 1) → I,
            (if ∀ m : Fin (N + 1), path m ∉ bad then 0 else bohrPathLaw E O g Ω δ prior N path) * F := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul]
          have hnn : 0 ≤ (if ∀ m : Fin (N + 1), p m ∉ bad then 0 else bohrPathLaw E O g Ω δ prior N p) := by
            split_ifs
            · exact le_rfl
            · exact bohr_path_law_nonneg E O g hΩ hδ prior hprior_nn N p
          rw [abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (hΦ _) hnn
      _ = F * bohrFirstVisitWeight E O g Ω δ bad prior N := by
          rw [← Finset.sum_mul, hbad_sum, mul_comm]
  have hbound_visit :
      |bohrQuantumRecordExpectation E O g Ω δ prior N Φ -
        bohrPathRecordExpectation E O g Ω δ prior N Φ| ≤
      2 * F * bohrFirstVisitWeight E O g Ω δ bad prior N := by
    have htri := abs_sub_le (bohrQuantumRecordExpectation E O g Ω δ prior N Φ)
      (bohrGoodPathRecordExpectation E O g Ω δ bad prior N Φ)
      (bohrPathRecordExpectation E O g Ω δ prior N Φ)
    rw [abs_sub_comm (bohrGoodPathRecordExpectation E O g Ω δ bad prior N Φ)] at htri
    linarith
  have hQ_le : |bohrQuantumRecordExpectation E O g Ω δ prior N Φ| ≤ F := by
    have hq_prob_sum : ∀ i : I,
        (∑ f : BohrRadiation E N, ∑ j : I,
          Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N (f, j)) i)) = 1 := by
      intro i
      have hiso := retained_emission_sequence_isometry E O g Ω hδ N
      have hcol : ((retainedEmissionSequence E O g Ω δ N)ᴴ * retainedEmissionSequence E O g Ω δ N) i i = 1 := by
        rw [hiso, Matrix.one_apply_eq]
      rw [Matrix.mul_apply] at hcol
      have hre := congrArg Complex.re hcol
      simp only [Matrix.conjTranspose_apply, Complex.one_re] at hre
      have hsum_all : (∑ x : BohrRadiation E N × I,
          Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N x) i)) = 1 := by
        rw [← hre, ← Equiv.sum_comp (bohrRadiationChart E N)]
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.normSq_apply]
        ring
      simpa [Fintype.sum_prod_type] using hsum_all
    unfold bohrQuantumRecordExpectation
    calc |∑ f : BohrRadiation E N, ∑ j : I,
            (∑ i : I, prior i *
              Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N (f, j)) i)) *
            Φ (fun m => (f m).map Subtype.val)|
        ≤ ∑ f : BohrRadiation E N, ∑ j : I,
            |(∑ i : I, prior i *
              Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N (f, j)) i)) *
            Φ (fun m => (f m).map Subtype.val)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ f : BohrRadiation E N, ∑ j : I,
            (∑ i : I, prior i *
              Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N (f, j)) i)) * F := by
          refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun j _ => ?_
          have hnn : 0 ≤ ∑ i : I, prior i *
              Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N (f, j)) i) :=
            Finset.sum_nonneg fun i _ => mul_nonneg (hprior_nn i) (Complex.normSq_nonneg _)
          rw [abs_mul, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (hΦ _) hnn
      _ = F * ∑ i : I, prior i *
            (∑ f : BohrRadiation E N, ∑ j : I,
              Complex.normSq (retainedEmissionSequence E O g Ω δ N (bohrRadiationChart E N (f, j)) i)) := by
          simp_rw [← Finset.sum_mul]
          rw [mul_comm F]
          congr 1
          conv_lhs =>
            arg 2; ext f; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [← Finset.mul_sum]
      _ = F := by simp_rw [hq_prob_sum, mul_one]; rw [hprior_sum, mul_one]
  have hP_le : |bohrPathRecordExpectation E O g Ω δ prior N Φ| ≤ F := by
    unfold bohrPathRecordExpectation
    calc |∑ path : Fin (N + 1) → I, bohrPathLaw E O g Ω δ prior N path * Φ (bohrPathFreqRecord E path)|
        ≤ ∑ path : Fin (N + 1) → I, |bohrPathLaw E O g Ω δ prior N path * Φ (bohrPathFreqRecord E path)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ path : Fin (N + 1) → I, bohrPathLaw E O g Ω δ prior N path * F := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hnn := bohr_path_law_nonneg E O g hΩ hδ prior hprior_nn N p
          rw [abs_mul, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (hΦ _) hnn
      _ = F := by rw [← Finset.sum_mul, bohr_path_law_sum E O g hΩ δ prior N, hprior_sum, one_mul]
  have hbound_one :
      |bohrQuantumRecordExpectation E O g Ω δ prior N Φ -
        bohrPathRecordExpectation E O g Ω δ prior N Φ| ≤ 2 * F := by
    have htri := abs_sub (bohrQuantumRecordExpectation E O g Ω δ prior N Φ)
      (bohrPathRecordExpectation E O g Ω δ prior N Φ)
    linarith
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2 * F), mul_one]
  exact le_min hbound_one hbound_visit

private theorem tendsto_log_mul_rpow_neg_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun D : ℕ => Real.log (D : ℝ) * ((D : ℝ) ^ (-β))) atTop (𝓝 0) := by
  have hlo : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ β) :=
    isLittleO_log_rpow_atTop hβ
  have ht : Tendsto (fun x : ℝ => Real.log x / x ^ β) atTop (𝓝 0) := hlo.tendsto_div_nhds_zero
  have ht' : Tendsto (fun D : ℕ => Real.log (D : ℝ) / ((D : ℝ) ^ β)) atTop (𝓝 0) :=
    ht.comp tendsto_natCast_atTop_atTop
  refine ht'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with D hD
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  rw [Real.rpow_neg hDpos.le, div_eq_mul_inv]

/-- Growing-source clipping comparison (`prop:cooling` (i), `app_g.tex:208-216`):
under any sublinear clipping-rank bound `k_bad ≤ C_q D^α` (`0 ≤ α < 1`, instantiating `α = 1/12`)
holding off a vanishing event of probability `p_clip(D) → 0`, a uniform coupling second moment
`E[‖O_D‖²] ≤ M₂`, and initial thermal / positive-mass-conditioned prior ceilings
`prior_D i ≤ 1 / (D z_min)`, the ensemble-averaged discrepancy between the retained quantum Born
emission record and the classical Markov path record tends to `0` as `D → ∞`, uniformly over all
tick schedules `N_D δ_D ≤ T` and all bounded record tests `|Φ_D r| ≤ F`.

The proof splits each source draw on the logarithmic operator-norm cutoff
`‖O_D‖² ≤ ((1 - α) / (2 T g²)) log D`, trading the exponential `exp (T C_D)` growth in
`bohr_quantum_first_visit_bound` against the polynomial decay `D^{-(1 - α)}` while killing the
Markov norm tail at rate `O(1 / log D)`. -/
theorem bohr_growing_source_clipping_record_tendsto_zero
    {W : ℕ → Type*} [∀ D, MeasurableSpace (W D)]
    (μ : ∀ D, Measure (W D)) [∀ D, IsProbabilityMeasure (μ D)]
    (E : ∀ D, W D → Fin D → ℝ)
    (O : ∀ D, W D → Matrix (Fin D) (Fin D) ℂ)
    (bad : ∀ D, W D → Finset (Fin D))
    (prior : ∀ D, W D → Fin D → ℝ)
    (goodClip : ∀ D, Set (W D))
    (p_clip : ℕ → ℝ)
    {g Ω T z_min C_q α M₂ F : ℝ}
    (hg : 0 < g) (hΩ : 0 < Ω) (hT : 0 < T) (hz : 0 < z_min)
    (hCq : 0 ≤ C_q) (hα₁ : α < 1) (hM₂ : 0 ≤ M₂) (hF : 0 ≤ F)
    (hclip_meas : ∀ D, MeasurableSet (goodClip D))
    (hclip_prob : ∀ D, (μ D) (goodClip D)ᶜ ≤ ENNReal.ofReal (p_clip D))
    (hclip_tendsto : Tendsto p_clip atTop (𝓝 0))
    (hsimple : ∀ D (w : W D), w ∈ goodClip D →
      ∀ i ∉ bad D w, ∀ l, E D w l = E D w i → l = i)
    (hcard : ∀ D (w : W D), w ∈ goodClip D →
      ((bad D w).card : ℝ) ≤ C_q * (D : ℝ) ^ α)
    (hprior_nn : ∀ D (w : W D) i, 0 ≤ prior D w i)
    (hprior_sum : ∀ D, 0 < D → ∀ (w : W D), ∑ i, prior D w i = 1)
    (hprior_ub : ∀ D (w : W D), w ∈ goodClip D →
      ∀ i, prior D w i ≤ 1 / ((D : ℝ) * z_min))
    (hO_meas : ∀ D, Measurable fun w => ‖O D w‖)
    (hO_mom : ∀ D, (∫⁻ w, ENNReal.ofReal (‖O D w‖ ^ 2) ∂(μ D)) ≤ ENNReal.ofReal M₂)
    (δ : ℕ → ℝ) (N : ℕ → ℕ)
    (hδ : ∀ D, 0 ≤ δ D) (hNδ : ∀ D, (N D : ℝ) * δ D ≤ T)
    (Φ : ∀ D, (Fin (N D) → Option ℝ) → ℝ)
    (hΦ : ∀ D r, |Φ D r| ≤ F) :
    Tendsto (fun D => ENNReal.toReal
      (∫⁻ w, ENNReal.ofReal
        |bohrQuantumRecordExpectation (E D w) (O D w) g Ω (δ D) (prior D w) (N D) (Φ D) -
         bohrPathRecordExpectation (E D w) (O D w) g Ω (δ D) (prior D w) (N D) (Φ D)| ∂(μ D)))
      atTop (𝓝 0) := by
  let β : ℝ := (1 - α) / 2
  have hβ : 0 < β := by dsimp [β]; linarith
  let M_cut (D : ℕ) : ℝ := β / (T * g ^ 2) * Real.log (D : ℝ)
  let bound (D : ℕ) : ℝ :=
    2 * F * (max (p_clip D) 0 + M₂ / M_cut D +
      (C_q / z_min) * ((D : ℝ) ^ (-(1 - α)) + β * Real.log (D : ℝ) * (D : ℝ) ^ (-β)))
  have hbound_tendsto : Tendsto bound atTop (𝓝 0) := by
    have hp : Tendsto (fun D => max (p_clip D) 0) atTop (𝓝 0) := by
      simpa [max_self] using hclip_tendsto.max (tendsto_const_nhds (x := (0 : ℝ)))
    have hlog_inv : Tendsto (fun D : ℕ => (Real.log (D : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have htail : Tendsto (fun D : ℕ => M₂ / M_cut D) atTop (𝓝 0) := by
      have h : Tendsto (fun D : ℕ => (M₂ * (T * g ^ 2) / β) * (Real.log (D : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa using hlog_inv.const_mul (M₂ * (T * g ^ 2) / β)
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with D hD
      have hlog_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
      dsimp [M_cut]
      field_simp [hβ.ne', hT.ne', hg.ne', hlog_pos.ne']
    have hpow1 : Tendsto (fun D : ℕ => (D : ℝ) ^ (-(1 - α))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).comp tendsto_natCast_atTop_atTop
    have hpow2 : Tendsto (fun D : ℕ => β * (Real.log (D : ℝ) * (D : ℝ) ^ (-β))) atTop (𝓝 0) := by
      simpa using (tendsto_log_mul_rpow_neg_atTop hβ).const_mul β
    have hgood : Tendsto (fun D : ℕ =>
        (C_q / z_min) * ((D : ℝ) ^ (-(1 - α)) + β * Real.log (D : ℝ) * (D : ℝ) ^ (-β)))
        atTop (𝓝 0) := by
      have h := (hpow1.add hpow2).const_mul (C_q / z_min)
      simpa only [add_zero, mul_zero, mul_assoc] using h
    have hsum := ((hp.add htail).add hgood).const_mul (2 * F)
    simpa only [add_zero, mul_zero] using hsum
  refine squeeze_zero_norm' ?_ hbound_tendsto
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with D hD
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hD_pos_nat : 0 < D := by omega
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos_nat
  have hlog_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  have hMcut_pos : 0 < M_cut D := by dsimp [M_cut]; positivity
  let goodNorm : Set (W D) := {w | ‖O D w‖ ^ 2 ≤ M_cut D}
  have hgoodNorm_meas : MeasurableSet goodNorm :=
    measurableSet_le ((hO_meas D).pow_const 2) measurable_const
  let good : Set (W D) := goodClip D ∩ goodNorm
  have hgood_meas : MeasurableSet good := (hclip_meas D).inter hgoodNorm_meas
  let disc (w : W D) : ℝ :=
    |bohrQuantumRecordExpectation (E D w) (O D w) g Ω (δ D) (prior D w) (N D) (Φ D) -
     bohrPathRecordExpectation (E D w) (O D w) g Ω (δ D) (prior D w) (N D) (Φ D)|
  have hdisc_le_2F (w : W D) : disc w ≤ 2 * F := by
    have hQ_le : |bohrQuantumRecordExpectation (E D w) (O D w) g Ω (δ D) (prior D w) (N D) (Φ D)| ≤ F := by
      have hq_prob_sum : ∀ i : Fin D,
          (∑ f : BohrRadiation (E D w) (N D), ∑ j : Fin D,
            Complex.normSq (retainedEmissionSequence (E D w) (O D w) g Ω (δ D) (N D)
              (bohrRadiationChart (E D w) (N D) (f, j)) i)) = 1 := by
        intro i
        have hiso := retained_emission_sequence_isometry (E D w) (O D w) g Ω (hδ D) (N D)
        have hcol : ((retainedEmissionSequence (E D w) (O D w) g Ω (δ D) (N D))ᴴ *
            retainedEmissionSequence (E D w) (O D w) g Ω (δ D) (N D)) i i = 1 := by
          rw [hiso, Matrix.one_apply_eq]
        rw [Matrix.mul_apply] at hcol
        have hre := congrArg Complex.re hcol
        simp only [Matrix.conjTranspose_apply, Complex.one_re] at hre
        have hsum_all : (∑ x : BohrRadiation (E D w) (N D) × Fin D,
            Complex.normSq (retainedEmissionSequence (E D w) (O D w) g Ω (δ D) (N D)
              (bohrRadiationChart (E D w) (N D) x) i)) = 1 := by
          rw [← hre, ← Equiv.sum_comp (bohrRadiationChart (E D w) (N D)), Complex.re_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            Complex.normSq_apply]
          ring
        simpa [Fintype.sum_prod_type] using hsum_all
      unfold bohrQuantumRecordExpectation
      calc |∑ f, ∑ j, (∑ i, prior D w i * Complex.normSq _) * Φ D _|
          ≤ ∑ f, ∑ j, |(∑ i, prior D w i * Complex.normSq _) * Φ D _| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ f, ∑ j, (∑ i, prior D w i * Complex.normSq _) * F := by
            refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun j _ => ?_
            have hnn : 0 ≤ ∑ i, prior D w i * Complex.normSq
                (retainedEmissionSequence (E D w) (O D w) g Ω (δ D) (N D)
                  (bohrRadiationChart (E D w) (N D) (f, j)) i) :=
              Finset.sum_nonneg fun i _ => mul_nonneg (hprior_nn D w i) (Complex.normSq_nonneg _)
            rw [abs_mul, abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_left (hΦ D _) hnn
        _ = F * ∑ i, prior D w i * (∑ f, ∑ j, Complex.normSq
              (retainedEmissionSequence (E D w) (O D w) g Ω (δ D) (N D)
                (bohrRadiationChart (E D w) (N D) (f, j)) i)) := by
            simp_rw [← Finset.sum_mul]; rw [mul_comm F]; congr 1
            conv_lhs => arg 2; ext f; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [← Finset.mul_sum]
        _ = F := by simp_rw [hq_prob_sum, mul_one]; rw [hprior_sum D hD_pos_nat w, mul_one]
    have hP_le : |bohrPathRecordExpectation (E D w) (O D w) g Ω (δ D) (prior D w) (N D) (Φ D)| ≤ F := by
      unfold bohrPathRecordExpectation
      calc |∑ p, bohrPathLaw _ _ _ _ _ _ _ p * Φ D _|
          ≤ ∑ p, |bohrPathLaw _ _ _ _ _ _ _ p * Φ D _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p, bohrPathLaw _ _ _ _ _ _ _ p * F := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hnn := bohr_path_law_nonneg (E D w) (O D w) g hΩ (hδ D) (prior D w) (hprior_nn D w) (N D) p
            rw [abs_mul, abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_left (hΦ D _) hnn
        _ = F := by rw [← Finset.sum_mul, bohr_path_law_sum (E D w) (O D w) g hΩ (δ D) (prior D w) (N D),
              hprior_sum D hD_pos_nat w, one_mul]
    linarith [abs_sub (bohrQuantumRecordExpectation (E D w) (O D w) g Ω (δ D) (prior D w) (N D) (Φ D))
      (bohrPathRecordExpectation (E D w) (O D w) g Ω (δ D) (prior D w) (N D) (Φ D))]
  let G_D : ℝ := (C_q / z_min) * ((D : ℝ) ^ (-(1 - α)) + β * Real.log (D : ℝ) * (D : ℝ) ^ (-β))
  have hGD_nn : 0 ≤ G_D := by dsimp [G_D]; positivity
  have hdisc_good (w : W D) (hw : w ∈ good) : disc w ≤ 2 * F * G_D := by
    obtain ⟨hwC, hwN⟩ := hw
    have hrec := bohr_quantum_vs_classical_record_bound (E D w) (O D w) (g := g) hΩ (hδ D) hF
      (bad D w) (hsimple D w hwC) (prior D w) (hprior_nn D w) (hprior_sum D hD_pos_nat w) (N D) (Φ D) (hΦ D)
    have hvis := bohr_first_visit_bound (E D w) (O D w) g hΩ.le (hδ D)
      (by positivity : 0 ≤ g ^ 2 * ‖O D w‖ ^ 2) (by positivity : 0 ≤ 1 / ((D : ℝ) * z_min))
      (bad D w) (prior D w) (fun i => ⟨hprior_nn D w i, hprior_ub D w hwC i⟩)
      (bohr_rate_column_operator_bound (E D w) (O D w) g hΩ) (N D) (hNδ D)
    have hC_le : g ^ 2 * ‖O D w‖ ^ 2 ≤ g ^ 2 * M_cut D :=
      mul_le_mul_of_nonneg_left hwN (sq_nonneg g)
    have hTC_eq : T * (g ^ 2 * M_cut D) = β * Real.log (D : ℝ) := by
      dsimp [M_cut]
      field_simp [hT.ne', hg.ne']
    have hexp_eq : Real.exp (T * (g ^ 2 * M_cut D)) = (D : ℝ) ^ β := by
      rw [hTC_eq, Real.rpow_def_of_pos hDpos, mul_comm]
    have hcard_le := hcard D w hwC
    have hfac_le : 1 + (g ^ 2 * ‖O D w‖ ^ 2) * T * Real.exp (T * (g ^ 2 * ‖O D w‖ ^ 2)) ≤
        1 + β * Real.log (D : ℝ) * (D : ℝ) ^ β := by
      have h1 : (g ^ 2 * ‖O D w‖ ^ 2) * T ≤ β * Real.log (D : ℝ) := by
        rw [← hTC_eq]; nlinarith
      have h2 : Real.exp (T * (g ^ 2 * ‖O D w‖ ^ 2)) ≤ (D : ℝ) ^ β := by
        rw [← hexp_eq]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hC_le hT.le)
      linarith [mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)]
    have hvis_le : bohrFirstVisitWeight (E D w) (O D w) g Ω (δ D) (bad D w) (prior D w) (N D) ≤ G_D := by
      calc bohrFirstVisitWeight (E D w) (O D w) g Ω (δ D) (bad D w) (prior D w) (N D)
          ≤ ((bad D w).card : ℝ) * (1 / ((D : ℝ) * z_min)) *
              (1 + (g ^ 2 * ‖O D w‖ ^ 2) * T * Real.exp (T * (g ^ 2 * ‖O D w‖ ^ 2))) := hvis
        _ ≤ (C_q * (D : ℝ) ^ α) * (1 / ((D : ℝ) * z_min)) *
              (1 + β * Real.log (D : ℝ) * (D : ℝ) ^ β) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
            · exact hfac_le
            · positivity
            · positivity
        _ = G_D := by
            dsimp [G_D]
            have hpow_a : (D : ℝ) ^ α / (D : ℝ) = (D : ℝ) ^ (-(1 - α)) := by
              rw [show -(1 - α) = α - 1 by ring, Real.rpow_sub hDpos, Real.rpow_one]
            have hpow_b : (D : ℝ) ^ (-(1 - α)) * (D : ℝ) ^ β = (D : ℝ) ^ (-β) := by
              rw [← Real.rpow_add hDpos]
              congr 1
              dsimp [β]; ring
            calc (C_q * (D : ℝ) ^ α) * (1 / ((D : ℝ) * z_min)) *
                    (1 + β * Real.log (D : ℝ) * (D : ℝ) ^ β)
                = (C_q / z_min) * ((D : ℝ) ^ α / (D : ℝ)) *
                    (1 + β * Real.log (D : ℝ) * (D : ℝ) ^ β) := by
                  field_simp [hDpos.ne', hz.ne']
              _ = (C_q / z_min) * (D : ℝ) ^ (-(1 - α)) *
                    (1 + β * Real.log (D : ℝ) * (D : ℝ) ^ β) := by rw [hpow_a]
              _ = (C_q / z_min) * ((D : ℝ) ^ (-(1 - α)) +
                    β * Real.log (D : ℝ) * ((D : ℝ) ^ (-(1 - α)) * (D : ℝ) ^ β)) := by ring
              _ = (C_q / z_min) * ((D : ℝ) ^ (-(1 - α)) + β * Real.log (D : ℝ) * (D : ℝ) ^ (-β)) := by
                    rw [hpow_b]
    exact hrec.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hvis_le) (by positivity))
  -- Markov tail for goodNormᶜ = {‖O D w‖² > M_cut D}
  have hmarkov : (μ D) goodNormᶜ ≤ ENNReal.ofReal (M₂ / M_cut D) := by
    have hsub : goodNormᶜ ⊆ {w | ENNReal.ofReal (M_cut D) ≤ ENNReal.ofReal (‖O D w‖ ^ 2)} := by
      intro w hw
      simp only [goodNorm, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hw
      exact ENNReal.ofReal_le_ofReal hw.le
    have hmeas_sq : AEMeasurable (fun w => ENNReal.ofReal (‖O D w‖ ^ 2)) (μ D) :=
      (ENNReal.measurable_ofReal.comp ((hO_meas D).pow_const 2)).aemeasurable
    have hm := mul_meas_ge_le_lintegral₀ hmeas_sq (ENNReal.ofReal (M_cut D))
    have hne0 : ENNReal.ofReal (M_cut D) ≠ 0 := (ENNReal.ofReal_pos.mpr hMcut_pos).ne'
    have hneTop : ENNReal.ofReal (M_cut D) ≠ ∞ := ENNReal.ofReal_ne_top
    calc (μ D) goodNormᶜ
        ≤ (μ D) {w | ENNReal.ofReal (M_cut D) ≤ ENNReal.ofReal (‖O D w‖ ^ 2)} := measure_mono hsub
      _ ≤ (∫⁻ w, ENNReal.ofReal (‖O D w‖ ^ 2) ∂(μ D)) / ENNReal.ofReal (M_cut D) :=
          (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hneTop)).mpr (by rw [mul_comm]; exact hm)
      _ ≤ ENNReal.ofReal M₂ / ENNReal.ofReal (M_cut D) := ENNReal.div_le_div_right (hO_mom D) _
      _ = ENNReal.ofReal (M₂ / M_cut D) := (ENNReal.ofReal_div_of_pos hMcut_pos).symm
  -- Split lintegral by indicator of good and goodᶜ
  have hpoint (w : W D) :
      ENNReal.ofReal (disc w) ≤
        good.indicator (fun _ => ENNReal.ofReal (2 * F * G_D)) w +
        goodᶜ.indicator (fun _ => ENNReal.ofReal (2 * F)) w := by
    by_cases hw : w ∈ good
    · simp only [Set.indicator_of_mem hw, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hw), add_zero]
      exact ENNReal.ofReal_le_ofReal (hdisc_good w hw)
    · simp only [Set.indicator_of_notMem hw, Set.indicator_of_mem (Set.mem_compl hw), zero_add]
      exact ENNReal.ofReal_le_ofReal (hdisc_le_2F w)
  have hlint :
      (∫⁻ w, ENNReal.ofReal (disc w) ∂(μ D)) ≤ ENNReal.ofReal (bound D) := by
    calc (∫⁻ w, ENNReal.ofReal (disc w) ∂(μ D))
        ≤ ∫⁻ w, (good.indicator (fun _ => ENNReal.ofReal (2 * F * G_D)) w +
            goodᶜ.indicator (fun _ => ENNReal.ofReal (2 * F)) w) ∂(μ D) := lintegral_mono hpoint
      _ = (∫⁻ w, good.indicator (fun _ => ENNReal.ofReal (2 * F * G_D)) w ∂(μ D)) +
          (∫⁻ w, goodᶜ.indicator (fun _ => ENNReal.ofReal (2 * F)) w ∂(μ D)) :=
          lintegral_add_left (measurable_const.indicator hgood_meas) _
      _ = ENNReal.ofReal (2 * F * G_D) * (μ D) good +
          ENNReal.ofReal (2 * F) * (μ D) goodᶜ := by
          rw [lintegral_indicator hgood_meas, lintegral_indicator hgood_meas.compl,
            setLIntegral_const, setLIntegral_const]
      _ ≤ ENNReal.ofReal (2 * F * G_D) * 1 +
          ENNReal.ofReal (2 * F) * ((μ D) (goodClip D)ᶜ + (μ D) goodNormᶜ) := by
          apply add_le_add
          · exact mul_le_mul_right prob_le_one _
          · apply mul_le_mul_right
            have hunion : goodᶜ = (goodClip D)ᶜ ∪ goodNormᶜ := Set.compl_inter _ _
            rw [hunion]
            exact measure_union_le _ _
      _ ≤ ENNReal.ofReal (2 * F * G_D) +
          ENNReal.ofReal (2 * F) * (ENNReal.ofReal (max (p_clip D) 0) + ENNReal.ofReal (M₂ / M_cut D)) := by
          rw [mul_one]
          refine add_le_add le_rfl (mul_le_mul_right (add_le_add ?_ hmarkov) _)
          exact (hclip_prob D).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      _ = ENNReal.ofReal (bound D) := by
          rw [← ENNReal.ofReal_add (le_max_right _ _) (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          dsimp [bound, G_D]
          ring
  have hbound_nn : 0 ≤ bound D := by
    dsimp [bound]
    have h1 : 0 ≤ max (p_clip D) 0 := le_max_right _ _
    have h2 : 0 ≤ M₂ / M_cut D := div_nonneg hM₂ hMcut_pos.le
    positivity
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq (ENNReal.toReal_ofReal hbound_nn)

private theorem matrix_row_sum_mul_le {I : Type*} [Fintype I]
    (A B : Matrix I I ℝ) {a b : ℝ}
    (hA : ∀ i, ∑ j, |A i j| ≤ a) (hB : ∀ i, ∑ j, |B i j| ≤ b) (i : I) :
    ∑ k, |(A * B) i k| ≤ a * b := by
  calc ∑ k, |(A * B) i k|
      = ∑ k, |∑ j, A i j * B j k| := by simp [Matrix.mul_apply]
    _ ≤ ∑ k, ∑ j, |A i j * B j k| := Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |A i j| * ∑ k, |B j k| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [abs_mul, ← Finset.mul_sum]
    _ ≤ ∑ j, |A i j| * b := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hB j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * b := by rw [← Finset.sum_mul]
    _ ≤ a * b := mul_le_mul_of_nonneg_right (hA i) (le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hB i))

private theorem matrix_row_sum_pow_le {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) {a : ℝ} (hA : ∀ i, ∑ j, |A i j| ≤ a) (n : ℕ) (i : I) :
    ∑ j, |(A ^ n) i j| ≤ a ^ n := by
  induction n generalizing i with
  | zero =>
    simp only [pow_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · simp
  | succ n ih =>
    rw [pow_succ']
    exact (matrix_row_sum_mul_le A (A ^ n) hA ih i).trans_eq (pow_succ' a n).symm

private theorem real_exp_sub_one_add_bound {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - (1 - x) ∧ Real.exp (-x) - (1 - x) ≤ x ^ 2 / 2 := by
  constructor
  · linarith [Real.add_one_le_exp (-x)]
  · -- By FTC twice: e^{-x} - 1 + x = ∫_0^x (1 - e^{-t}) dt ≤ ∫_0^x t dt = x² / 2.
    have hderiv : ∀ t ∈ Set.uIcc 0 x,
        HasDerivAt (fun s => Real.exp (-s) - (1 - s)) (1 - Real.exp (-t)) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using ((hasDerivAt_id t).neg).exp
      have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      convert h1.sub h2 using 1; ring
    have hint : IntervalIntegrable (fun t => 1 - Real.exp (-t)) volume 0 x :=
      (by fun_prop : Continuous fun t => 1 - Real.exp (-t)).intervalIntegrable 0 x
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have h0 : Real.exp (-(0 : ℝ)) - (1 - 0) = 0 := by simp
    rw [h0, sub_zero] at hftc
    rw [← hftc]
    have hle : (∫ t in (0 : ℝ)..x, (1 - Real.exp (-t))) ≤ ∫ t in (0 : ℝ)..x, t := by
      apply intervalIntegral.integral_mono_on hx hint (continuous_id.intervalIntegrable 0 x)
      intro t _
      change 1 - Real.exp (-t) ≤ t
      linarith [Real.add_one_le_exp (-t)]
    have hid : (∫ t in (0 : ℝ)..x, t) = x ^ 2 / 2 := by
      simp [integral_id]
    linarith

set_option maxHeartbeats 800000 in
/-- Order Limit 1 (`δ → 0⁺` at fixed `D, q`, `app_g.tex:219`): exact quantitative row-`ℓ¹`
comparison between `N` discrete quantum ticks `bohrTickPopulation^N` and the continuous-clock
Markov semigroup `exp ((N δ) • bohrGeneratorMatrix)`. -/
theorem bohr_discrete_tick_to_continuous_semigroup_bound {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ) {Ω δ C T : ℝ}
    (hΩ : 0 < Ω) (hδ : 0 ≤ δ) (hC₀ : 0 ≤ C)
    (hrow : ∀ i, (∑ j, bohrSimpleTransitionRate E O g Ω i j) ≤ C)
    (N : ℕ) (hT : (N : ℝ) * δ ≤ T) (i : I) :
    let P : Matrix I I ℝ := fun a b => bohrTickPopulation E O g Ω δ a b
    let L : Matrix I I ℝ := bohrGeneratorMatrix E O g Ω
    ∑ j : I, |(P ^ N) i j - (NormedSpace.exp (((N : ℝ) * δ) • L)) i j| ≤
      T * δ * C ^ 2 * (1 + 2 * Real.exp (2 * δ * C)) := by
  dsimp only
  letI : NormedAlgebra ℚ (Matrix I I ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let P : Matrix I I ℝ := fun a b => bohrTickPopulation E O g Ω δ a b
  let L : Matrix I I ℝ := bohrGeneratorMatrix E O g Ω
  have htr_nn (a b : I) : 0 ≤ bohrSimpleTransitionRate E O g Ω a b := by
    unfold bohrSimpleTransitionRate emissionBath
    exact mul_nonneg (mul_nonneg (sq_nonneg _)
      (div_nonneg (le_max_right _ _) (add_nonneg hΩ.le (le_max_right _ _))))
      (Complex.normSq_nonneg _)
  have hdiag_zero (a : I) : bohrSimpleTransitionRate E O g Ω a a = 0 := by
    simp [bohrSimpleTransitionRate, emissionBath]
  have hoff_L (a b : I) (hab : a ≠ b) : 0 ≤ L a b := by
    simp only [L, bohrGeneratorMatrix, if_neg hab]
    exact htr_nn a b
  have hrow_L (a : I) : ∑ b, L a b = 0 := by
    dsimp [L, bohrGeneratorMatrix]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    simp only [if_true]
    have hoff : ∑ b ∈ univ.erase a, (if a = b then -(∑ k, if k = a then 0 else bohrSimpleTransitionRate E O g Ω a k)
        else bohrSimpleTransitionRate E O g Ω a b) =
        ∑ k, if k = a then 0 else bohrSimpleTransitionRate E O g Ω a k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp only [if_true, zero_add]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hne : b ≠ a := (Finset.mem_erase.mp hb).1
      simp [hne, Ne.symm hne]
    rw [hoff]; ring
  have hL_row_abs (a : I) : ∑ b, |L a b| ≤ 2 * C := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hdiag_eq : |L a a| = ∑ k, if k = a then 0 else bohrSimpleTransitionRate E O g Ω a k := by
      simp only [L, bohrGeneratorMatrix, if_true, abs_neg]
      exact abs_of_nonneg (Finset.sum_nonneg fun k _ => by split_ifs <;> [exact le_rfl; exact htr_nn a k])
    have hoff_eq : ∑ b ∈ univ.erase a, |L a b| =
        ∑ k, if k = a then 0 else bohrSimpleTransitionRate E O g Ω a k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp only [if_true, zero_add]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hne : b ≠ a := (Finset.mem_erase.mp hb).1
      simp only [L, bohrGeneratorMatrix, if_neg (Ne.symm hne), if_neg hne]
      exact abs_of_nonneg (htr_nn a b)
    rw [hdiag_eq, hoff_eq]
    have hle : (∑ k, if k = a then 0 else bohrSimpleTransitionRate E O g Ω a k) ≤
        ∑ k, bohrSimpleTransitionRate E O g Ω a k :=
      Finset.sum_le_sum fun k _ => by split_ifs <;> [exact htr_nn a k; exact le_rfl]
    linarith [hrow a]
  -- Step A: One-step difference `P - (1 + δ • L)` has row-ℓ¹ norm ≤ (δ C)²
  have hP_sub_lin (a : I) : ∑ b, |P a b - (1 + δ • L) a b| ≤ (δ * C) ^ 2 := by
    let r := bohrSimpleRate E O g Ω a
    have hr_eq : r = ∑ b, bohrSimpleTransitionRate E O g Ω a b :=
      bohr_simple_rate_eq_transition_sum E O hΩ a
    have hr_nn : 0 ≤ r := hr_eq ▸ Finset.sum_nonneg fun b _ => htr_nn a b
    have hr_le : r ≤ C := hr_eq ▸ hrow a
    have hL_diag : L a a = -r := by
      simp only [L, bohrGeneratorMatrix, if_true, hr_eq]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = a
      · subst hk; simp [hdiag_zero]
      · simp [hk]
    have hexp_b := real_exp_sub_one_add_bound (mul_nonneg hδ hr_nn)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hdiag_term : |P a a - (1 + δ • L) a a| = Real.exp (-(δ * r)) - (1 - δ * r) := by
      have hPa : P a a = Real.exp (-(δ * r)) := by
        simp [P, bohrTickPopulation, hdiag_zero, r, neg_mul]
      have hLa : (1 + δ • L) a a = 1 - δ * r := by
        simp [hL_diag, sub_eq_add_neg]
      rw [hPa, hLa, abs_of_nonneg hexp_b.1]
    have hoff_term : ∑ b ∈ univ.erase a, |P a b - (1 + δ • L) a b| =
        (δ - emissionTickFactor δ r) * r := by
      have hfac_le : emissionTickFactor δ r ≤ δ := (bohr_tick_factor_bounds hδ hr_nn).2
      have hsub_nn : 0 ≤ δ - emissionTickFactor δ r := sub_nonneg.mpr hfac_le
      have h1 : ∀ b ∈ univ.erase a, |P a b - (1 + δ • L) a b| =
          (δ - emissionTickFactor δ r) * bohrSimpleTransitionRate E O g Ω a b := fun b hb => by
        have hba : b ≠ a := (Finset.mem_erase.mp hb).1
        have hPb : P a b = emissionTickFactor δ r * bohrSimpleTransitionRate E O g Ω a b := by
          simp [P, bohrTickPopulation, hba, r]
        have hLb : (1 + δ • L) a b = δ * bohrSimpleTransitionRate E O g Ω a b := by
          simp [L, bohrGeneratorMatrix, Ne.symm hba]
        rw [hPb, hLb, show emissionTickFactor δ r * bohrSimpleTransitionRate E O g Ω a b -
            δ * bohrSimpleTransitionRate E O g Ω a b =
            -((δ - emissionTickFactor δ r) * bohrSimpleTransitionRate E O g Ω a b) by ring,
          abs_neg, abs_of_nonneg (mul_nonneg hsub_nn (htr_nn a b))]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      congr 1
      rw [hr_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag_zero, zero_add]
    have hprod_eq : (δ - emissionTickFactor δ r) * r = Real.exp (-(δ * r)) - (1 - δ * r) := by
      rcases hr_nn.eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · rw [emissionTickFactor, if_pos hpos, sub_mul, div_mul_cancel₀ _ hpos.ne', neg_mul]; ring
    rw [hdiag_term, hoff_term, hprod_eq]
    calc Real.exp (-(δ * r)) - (1 - δ * r) + (Real.exp (-(δ * r)) - (1 - δ * r))
        ≤ (δ * r) ^ 2 / 2 + (δ * r) ^ 2 / 2 := add_le_add hexp_b.2 hexp_b.2
      _ = (δ * r) ^ 2 := by ring
      _ ≤ (δ * C) ^ 2 := pow_le_pow_left₀ (mul_nonneg hδ hr_nn)
          (mul_le_mul_of_nonneg_left hr_le hδ) 2
  -- Step B: One-step difference `exp (δ • L) - (1 + δ • L)` has row-ℓ¹ norm ≤ 2 (δ C)² exp (2 δ C)
  have hexp_sub_lin (a : I) :
      ∑ b, |(NormedSpace.exp (δ • L)) a b - (1 + δ • L) a b| ≤
        2 * (δ * C) ^ 2 * Real.exp (2 * δ * C) := by
    let M : Matrix I I ℝ := δ • L
    have hM_row (u : I) : ∑ v, |M u v| ≤ 2 * δ * C := by
      have : ∀ v, |M u v| = δ * |L u v| := fun v => by
        simp [M, abs_mul, abs_of_nonneg hδ]
      simp_rw [this, ← Finset.mul_sum]
      calc δ * ∑ v, |L u v| ≤ δ * (2 * C) := mul_le_mul_of_nonneg_left (hL_row_abs u) hδ
        _ = 2 * δ * C := by ring
    have hsum_mat : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • M ^ k) := by
      simpa only [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℝ) M
    have htail_eq : NormedSpace.exp M - (1 + M) =
        ∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹ • M ^ (k + 2)) := by
      rw [NormedSpace.exp_eq_tsum ℝ]
      have h1 := hsum_mat.sum_add_tsum_nat_add 2
      have hinit : (∑ k ∈ Finset.range 2, (k.factorial : ℝ)⁻¹ • M ^ k) = 1 + M := by
        simp [Finset.sum_range_succ]
      rw [hinit] at h1
      exact sub_eq_of_eq_add' h1.symm
    have htail_summable : Summable (fun k : ℕ => (((k + 2).factorial : ℝ)⁻¹ • M ^ (k + 2))) :=
      (summable_nat_add_iff 2).mpr hsum_mat
    have hentry (b : I) : (NormedSpace.exp M - (1 + M)) a b =
        ∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹ * (M ^ (k + 2)) a b) := by
      rw [htail_eq]
      let evLin : Matrix I I ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun A => A a b
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let ev : Matrix I I ℝ →L[ℝ] ℝ :=
        { toLinearMap := evLin
          cont := LinearMap.continuous_of_finiteDimensional evLin }
      simpa [ev, evLin] using ev.map_tsum htail_summable
    have hmaj (k : ℕ) : (∑ b : I, |(((k + 2).factorial : ℝ)⁻¹ * (M ^ (k + 2)) a b)|) ≤
        ((k + 2).factorial : ℝ)⁻¹ * (2 * δ * C) ^ (k + 2) := by
      have h1 : ∀ b : I, |(((k + 2).factorial : ℝ)⁻¹ * (M ^ (k + 2)) a b)| =
          ((k + 2).factorial : ℝ)⁻¹ * |(M ^ (k + 2)) a b| := fun b => by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      simp_rw [h1, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (matrix_row_sum_pow_le M hM_row (k + 2) a) (by positivity)
    have hmaj_sum : Summable (fun k : ℕ => ((k + 2).factorial : ℝ)⁻¹ * (2 * δ * C) ^ (k + 2)) := by
      have h := (Real.summable_pow_div_factorial (2 * δ * C)).comp_injective
        (fun i j (h : i + 2 = j + 2) => by omega)
      refine h.congr fun k => ?_
      simp [div_eq_mul_inv, mul_comm]
    have habs_entry (b : I) : |(NormedSpace.exp M - (1 + M)) a b| ≤
        ∑' k : ℕ, |(((k + 2).factorial : ℝ)⁻¹ * (M ^ (k + 2)) a b)| := by
      rw [hentry b]
      have hs : Summable (fun k : ℕ => |(((k + 2).factorial : ℝ)⁻¹ * (M ^ (k + 2)) a b)|) :=
        hmaj_sum.of_nonneg_of_le (fun _ => abs_nonneg _) fun k =>
          (Finset.single_le_sum (fun j _ => abs_nonneg _) (Finset.mem_univ b)).trans (hmaj k)
      have hs' : Summable (fun k : ℕ => ‖(((k + 2).factorial : ℝ)⁻¹ * (M ^ (k + 2)) a b)‖) := by
        simpa only [Real.norm_eq_abs] using hs
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs'
    have hsum_swap :
        (∑ b : I, ∑' k : ℕ, |(((k + 2).factorial : ℝ)⁻¹ * (M ^ (k + 2)) a b)|) =
        ∑' k : ℕ, ∑ b : I, |(((k + 2).factorial : ℝ)⁻¹ * (M ^ (k + 2)) a b)| := by
      symm
      exact Summable.tsum_finsetSum fun b _ =>
        hmaj_sum.of_nonneg_of_le (fun _ => abs_nonneg _) fun k =>
          (Finset.single_le_sum (fun j _ => abs_nonneg _) (Finset.mem_univ b)).trans (hmaj k)
    have htsum_bound :
        (∑' k : ℕ, ((k + 2).factorial : ℝ)⁻¹ * (2 * δ * C) ^ (k + 2)) ≤
        (1 / 2 : ℝ) * (2 * δ * C) ^ 2 * Real.exp (2 * δ * C) := by
      have hfac (k : ℕ) : (2 : ℝ) * (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
        have hnat : 2 * k.factorial ≤ (k + 2).factorial := by
          rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (by nlinarith)
        exact_mod_cast hnat
      have hterm_le (k : ℕ) :
          ((k + 2).factorial : ℝ)⁻¹ * (2 * δ * C) ^ (k + 2) ≤
          ((1 / 2 : ℝ) * (2 * δ * C) ^ 2) * ((2 * δ * C) ^ k / (k.factorial : ℝ)) := by
        have hpos : (0 : ℝ) < 2 * (k.factorial : ℝ) := by positivity
        have hinv : ((k + 2).factorial : ℝ)⁻¹ ≤ (2 * (k.factorial : ℝ))⁻¹ :=
          inv_anti₀ hpos (hfac k)
        calc ((k + 2).factorial : ℝ)⁻¹ * (2 * δ * C) ^ (k + 2)
            ≤ (2 * (k.factorial : ℝ))⁻¹ * (2 * δ * C) ^ (k + 2) :=
              mul_le_mul_of_nonneg_right hinv (by positivity)
          _ = ((1 / 2 : ℝ) * (2 * δ * C) ^ 2) * ((2 * δ * C) ^ k / (k.factorial : ℝ)) := by
              rw [pow_add]; field_simp [(Nat.factorial_pos k).ne']
      have hexp_s : HasSum (fun k : ℕ => ((1 / 2 : ℝ) * (2 * δ * C) ^ 2) *
          ((2 * δ * C) ^ k / (k.factorial : ℝ)))
          (((1 / 2 : ℝ) * (2 * δ * C) ^ 2) * Real.exp (2 * δ * C)) := by
        have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (2 * δ * C)
        rw [← Real.exp_eq_exp_ℝ] at h
        exact h.mul_left _
      exact (hmaj_sum.tsum_le_tsum hterm_le hexp_s.summable).trans_eq hexp_s.tsum_eq
    have hinner_sum : Summable (fun k : ℕ => ∑ b : I, |(((k + 2).factorial : ℝ)⁻¹ * (M ^ (k + 2)) a b)|) :=
      hmaj_sum.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hmaj
    calc ∑ b : I, |(NormedSpace.exp M) a b - (1 + M) a b|
        = ∑ b : I, |(NormedSpace.exp M - (1 + M)) a b| := by rfl
      _ ≤ ∑ b : I, ∑' k : ℕ, |(((k + 2).factorial : ℝ)⁻¹ * (M ^ (k + 2)) a b)| :=
          Finset.sum_le_sum fun b _ => habs_entry b
      _ = ∑' k : ℕ, ∑ b : I, |(((k + 2).factorial : ℝ)⁻¹ * (M ^ (k + 2)) a b)| := hsum_swap
      _ ≤ ∑' k : ℕ, ((k + 2).factorial : ℝ)⁻¹ * (2 * δ * C) ^ (k + 2) :=
          hinner_sum.tsum_le_tsum hmaj hmaj_sum
      _ ≤ (1 / 2 : ℝ) * (2 * δ * C) ^ 2 * Real.exp (2 * δ * C) := htsum_bound
      _ = 2 * (δ * C) ^ 2 * Real.exp (2 * δ * C) := by ring
  -- Step C: Combine one-step error and telescope contractions `P^N - E^N`
  let E1 : Matrix I I ℝ := NormedSpace.exp (δ • L)
  have hstep_err (a : I) :
      ∑ b, |P a b - E1 a b| ≤ (δ * C) ^ 2 * (1 + 2 * Real.exp (2 * δ * C)) := by
    calc ∑ b, |P a b - E1 a b|
        ≤ ∑ b, (|P a b - (1 + δ • L) a b| + |E1 a b - (1 + δ • L) a b|) :=
          Finset.sum_le_sum fun b _ => by
            rw [abs_sub_comm (E1 a b)]; exact abs_sub_le _ _ _
      _ = (∑ b, |P a b - (1 + δ • L) a b|) + (∑ b, |E1 a b - (1 + δ • L) a b|) :=
          Finset.sum_add_distrib
      _ ≤ (δ * C) ^ 2 + 2 * (δ * C) ^ 2 * Real.exp (2 * δ * C) :=
          add_le_add (hP_sub_lin a) (hexp_sub_lin a)
      _ = (δ * C) ^ 2 * (1 + 2 * Real.exp (2 * δ * C)) := by ring
  have hP_stoch (a : I) : ∑ b, |P a b| ≤ 1 := by
    have hnn (b : I) : 0 ≤ P a b := by
      dsimp [P, bohrTickPopulation]
      have hr : 0 ≤ bohrSimpleRate E O g Ω a :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
      have hf := (div_nonneg hδ (by positivity)).trans (bohr_tick_factor_bounds hδ hr).1
      have htr_ab := htr_nn a b
      split_ifs <;> positivity
    simp_rw [fun b => abs_of_nonneg (hnn b)]
    exact (bohrTickPopulation_row_sum E O g hΩ δ a).le
  have hE1_stoch (a : I) : ∑ b, |E1 a b| ≤ 1 := by
    obtain ⟨hnn, hsum⟩ := markov_semigroup_stochastic L hoff_L hrow_L hδ
    dsimp only [E1]
    simp_rw [fun b => abs_of_nonneg (hnn a b)]
    exact (hsum a).le
  have hEN_eq : ∀ n : ℕ, E1 ^ n = NormedSpace.exp (((n : ℝ) * δ) • L) := by
    intro n
    induction n with
    | zero => rw [pow_zero, Nat.cast_zero, zero_mul, zero_smul, NormedSpace.exp_zero]
    | succ n ih =>
      rw [pow_succ, ih, ← NormedSpace.exp_add_of_commute]
      · congr 1
        rw [Nat.cast_succ, add_mul, one_mul, add_smul]
      · exact (Commute.refl L).smul_left _ |>.smul_right _
  have htel : ∀ n : ℕ, ∀ a : I,
      ∑ b, |(P ^ n) a b - (E1 ^ n) a b| ≤
        (n : ℝ) * ((δ * C) ^ 2 * (1 + 2 * Real.exp (2 * δ * C))) := by
    intro n
    induction n with
    | zero => intro a; simp
    | succ n ih =>
      intro a
      have hsplit : P ^ (n + 1) - E1 ^ (n + 1) =
          (P - E1) * (P ^ n) + E1 * (P ^ n - E1 ^ n) := by
        rw [pow_succ', pow_succ']; noncomm_ring
      have h1 : ∀ b, |(P ^ (n + 1)) a b - (E1 ^ (n + 1)) a b| ≤
          |((P - E1) * P ^ n) a b| + |(E1 * (P ^ n - E1 ^ n)) a b| := fun b => by
        have := congrFun (congrFun hsplit a) b
        simp only [Matrix.sub_apply, Matrix.add_apply] at this
        rw [this]
        exact abs_add_le _ _
      calc ∑ b, |(P ^ (n + 1)) a b - (E1 ^ (n + 1)) a b|
          ≤ (∑ b, |((P - E1) * P ^ n) a b|) + (∑ b, |(E1 * (P ^ n - E1 ^ n)) a b|) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun b _ => h1 b
        _ ≤ ((δ * C) ^ 2 * (1 + 2 * Real.exp (2 * δ * C))) * 1 +
            1 * ((n : ℝ) * ((δ * C) ^ 2 * (1 + 2 * Real.exp (2 * δ * C)))) := by
            apply add_le_add
            · exact matrix_row_sum_mul_le (P - E1) (P ^ n) hstep_err
                (fun u => (matrix_row_sum_pow_le P hP_stoch n u).trans_eq (one_pow n)) a
            · exact matrix_row_sum_mul_le E1 (P ^ n - E1 ^ n) hE1_stoch ih a
        _ = ((n + 1 : ℕ) : ℝ) * ((δ * C) ^ 2 * (1 + 2 * Real.exp (2 * δ * C))) := by
            push_cast; ring
  rw [← hEN_eq N]
  refine (htel N i).trans ?_
  calc (N : ℝ) * ((δ * C) ^ 2 * (1 + 2 * Real.exp (2 * δ * C)))
      = ((N : ℝ) * δ) * (δ * C ^ 2 * (1 + 2 * Real.exp (2 * δ * C))) := by ring
    _ ≤ T * (δ * C ^ 2 * (1 + 2 * Real.exp (2 * δ * C))) :=
        mul_le_mul_of_nonneg_right hT (by positivity)
    _ = T * δ * C ^ 2 * (1 + 2 * Real.exp (2 * δ * C)) := by ring

/-- Order Limit 1 corollary (`δ → 0⁺` at fixed `D, q`): for any fixed finite source `(E, O)`
and vanishing tick sequence `δ k → 0⁺` with `N k * δ k ≤ T`, the `N k`-tick population evolution
converges uniformly to the continuous-clock Markov semigroup `exp ((N k * δ k) • L)` on every
initial distribution and bounded test `f`. -/
theorem bohr_discrete_tick_to_continuous_semigroup_tendsto_zero
    {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ) {Ω T : ℝ}
    (hΩ : 0 < Ω)
    (prior : I → ℝ) (hprior_nn : ∀ i, 0 ≤ prior i) (hprior_sum : ∑ i, prior i = 1)
    (f : I → ℝ) {F : ℝ} (hF : 0 ≤ F) (hf : ∀ j, |f j| ≤ F)
    (δ : ℕ → ℝ) (N : ℕ → ℕ)
    (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_tendsto : Tendsto δ atTop (𝓝 0))
    (hNδ : ∀ k, (N k : ℝ) * δ k ≤ T) :
    let P (k : ℕ) : Matrix I I ℝ := fun a b => bohrTickPopulation E O g Ω (δ k) a b
    let L : Matrix I I ℝ := bohrGeneratorMatrix E O g Ω
    Tendsto (fun k =>
      |∑ i : I, prior i *
        (((P k ^ N k) *ᵥ f) i -
         (NormedSpace.exp (((N k : ℝ) * δ k) • L) *ᵥ f) i)|)
      atTop (𝓝 0) := by
  dsimp only
  let C : ℝ := g ^ 2 * ‖O‖ ^ 2
  have hC₀ : 0 ≤ C := by dsimp [C]; positivity
  have hrow (i : I) : (∑ j, bohrSimpleTransitionRate E O g Ω i j) ≤ C := by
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
        ≤ ∑ j, g ^ 2 * Complex.normSq (O j i) := Finset.sum_le_sum fun j _ => by
          unfold bohrSimpleTransitionRate
          simpa only [mul_one] using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hb (E i - E j)) (sq_nonneg g)) (Complex.normSq_nonneg _)
      _ = g ^ 2 * ∑ j, Complex.normSq (O j i) := by rw [← Finset.mul_sum]
      _ ≤ g ^ 2 * ‖O‖ ^ 2 := mul_le_mul_of_nonneg_left hcol (sq_nonneg g)
  let bound (k : ℕ) : ℝ := F * (T * δ k * C ^ 2 * (1 + 2 * Real.exp (2 * δ k * C)))
  have hbound : Tendsto bound atTop (𝓝 0) := by
    have hexp : Tendsto (fun k => 1 + 2 * Real.exp (2 * δ k * C)) atTop (𝓝 (1 + 2 * 1)) := by
      have h1 : Tendsto (fun k => 2 * δ k * C) atTop (𝓝 0) := by
        simpa using (hδ_tendsto.const_mul 2).mul_const C
      have h2 := (Real.continuous_exp.tendsto 0).comp h1
      rw [Real.exp_zero] at h2
      exact tendsto_const_nhds.add (h2.const_mul 2)
    have hmul := (((hδ_tendsto.const_mul T).mul_const (C ^ 2)).mul hexp).const_mul F
    simpa [bound] using hmul
  refine squeeze_zero (fun _ => abs_nonneg _) (fun k => ?_) hbound
  let P : Matrix I I ℝ := fun a b => bohrTickPopulation E O g Ω (δ k) a b
  let E_k := NormedSpace.exp (((N k : ℝ) * δ k) • bohrGeneratorMatrix E O g Ω)
  change |∑ i, prior i * (((P ^ N k) *ᵥ f) i - (E_k *ᵥ f) i)| ≤ bound k
  calc |∑ i, prior i * ((P ^ N k *ᵥ f) i - (E_k *ᵥ f) i)|
      ≤ ∑ i, |prior i * ((P ^ N k *ᵥ f) i - (E_k *ᵥ f) i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, prior i * (F * (T * δ k * C ^ 2 * (1 + 2 * Real.exp (2 * δ k * C)))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hprior_nn i)]
        refine mul_le_mul_of_nonneg_left ?_ (hprior_nn i)
        have hdiff : (P ^ N k *ᵥ f) i - (E_k *ᵥ f) i =
            ∑ j, ((P ^ N k) i j - E_k i j) * f j := by
          simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
        rw [hdiff]
        calc |∑ j, ((P ^ N k) i j - E_k i j) * f j|
            ≤ ∑ j, |((P ^ N k) i j - E_k i j) * f j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j, |(P ^ N k) i j - E_k i j| * F := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf j) (abs_nonneg _)
          _ = F * ∑ j, |(P ^ N k) i j - E_k i j| := by rw [← Finset.sum_mul, mul_comm]
          _ ≤ F * (T * δ k * C ^ 2 * (1 + 2 * Real.exp (2 * δ k * C))) := by
              have hb := bohr_discrete_tick_to_continuous_semigroup_bound E O g hΩ (hδ_nn k) hC₀ hrow (N k) (hNδ k) i
              dsimp only at hb
              exact mul_le_mul_of_nonneg_left hb hF
    _ = bound k := by rw [← Finset.sum_mul, hprior_sum, one_mul]

end GrowingSourceClippingAndClock

/-! ### Section 2: Ordered Finite-Source-to-Mehler & Mehler-to-Gamma Kernel and Semigroup Limits -/

section MehlerAndGammaKernelLimits

/-- Exact angle-coordinate pullback of the raw `q`-Hermite equilibrium density (`BohrRawQEdge.lean`)
to the canonical edge probability density (`CanonicalHalfKernelLimit.lean`):
for `lam > 0` and `0 ≤ lam * v ≤ π`, `bohrRawQDensity lam (a cos(lam v)) * (a lam sin(lam v))`
equals `canonicalQEdgeProbabilityDensity lam v` identically. -/
theorem bohr_raw_q_density_angle_pullback (lam v : ℝ) (hlam : 0 < lam)
    (hv₀ : 0 ≤ lam * v) (hv₁ : lam * v ≤ Real.pi) :
    bohrRawQDensity lam (bohrRawRadius lam * Real.cos (lam * v)) *
        (bohrRawRadius lam * lam * Real.sin (lam * v)) =
      canonicalQEdgeProbabilityDensity lam v := by
  let q := canonicalHeatQ lam
  let a := bohrRawRadius lam
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have ha_pos : 0 < a := div_pos (by norm_num) (Real.sqrt_pos.mpr h1q)
  have ha_sq : a ^ 2 = 4 / (1 - q) := by
    dsimp [a, bohrRawRadius]
    rw [div_pow, Real.sq_sqrt h1q.le]
    norm_num
  have hsin_nn : 0 ≤ Real.sin (lam * v) := Real.sin_nonneg_of_nonneg_of_le_pi hv₀ hv₁
  have hsqrt : Real.sqrt (a ^ 2 - (a * Real.cos (lam * v)) ^ 2) = a * Real.sin (lam * v) := by
    have h1 : a ^ 2 - (a * Real.cos (lam * v)) ^ 2 = (a * Real.sin (lam * v)) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (lam * v)]
    rw [h1, Real.sqrt_sq (mul_nonneg ha_pos.le hsin_nn)]
  have hfac (n : ℕ) :
      ((1 + q ^ (n + 1)) ^ 2 - (1 - q) * q ^ (n + 1) * (a * Real.cos (lam * v)) ^ 2) =
        canonicalQFactorModSq lam 1 (2 * v) n := by
    have hqn : Real.exp (-lam * ((n : ℝ) + 1)) = q ^ (n + 1) := by
      dsimp [q, canonicalHeatQ]
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have hcos2 : Real.cos (lam * (2 * v)) = 2 * Real.cos (lam * v) ^ 2 - 1 := by
      rw [show lam * (2 * v) = 2 * (lam * v) by ring, Real.cos_two_mul]
    have hsq_term : (1 - q) * (a * Real.cos (lam * v)) ^ 2 = 4 * Real.cos (lam * v) ^ 2 := by
      rw [mul_pow, ha_sq]; field_simp [h1q.ne']
    unfold canonicalQFactorModSq
    dsimp only
    rw [hqn]
    calc (1 + q ^ (n + 1)) ^ 2 - (1 - q) * q ^ (n + 1) * (a * Real.cos (lam * v)) ^ 2
        = (1 + q ^ (n + 1)) ^ 2 - q ^ (n + 1) * ((1 - q) * (a * Real.cos (lam * v)) ^ 2) := by ring
      _ = (1 + q ^ (n + 1)) ^ 2 - q ^ (n + 1) * (4 * Real.cos (lam * v) ^ 2) := by rw [hsq_term]
      _ = 1 - 2 * q ^ (n + 1) * (2 * Real.cos (lam * v) ^ 2 - 1) + (q ^ (n + 1)) ^ 2 := by ring
      _ = 1 - 2 * q ^ (n + 1) * Real.cos (lam * (2 * v)) +
            (q ^ (n + 1)) ^ 2 * (Real.cos (lam * (2 * v)) ^ 2 + Real.sin (lam * (2 * v)) ^ 2) := by
            rw [Real.cos_sq_add_sin_sq, mul_one, hcos2]
      _ = (1 - q ^ (n + 1) * Real.cos (lam * (2 * v))) ^ 2 +
            (q ^ (n + 1) * Real.sin (lam * (2 * v))) ^ 2 := by ring
  have htail (n : ℕ) :
      canonicalQFactorModSq lam 0 (2 * v) (n + 1) = canonicalQFactorModSq lam 1 (2 * v) n := by
    simp [canonicalQFactorModSq, Nat.cast_succ]
  have hmul : Multipliable (fun n : ℕ => canonicalQFactorModSq lam 0 (2 * v) (n + 1)) := by
    simpa only [htail] using canonical_q_factor_mod_multipliable lam 1 (2 * v) hlam one_pos
  have h0 : canonicalQFactorModSq lam 0 (2 * v) 0 = (2 * Real.sin (lam * v)) ^ 2 := by
    simp only [canonicalQFactorModSq, Nat.cast_zero, add_zero, mul_zero, Real.exp_zero, one_mul]
    rw [show lam * (2 * v) = 2 * (lam * v) by ring]
    calc (1 - Real.cos (2 * (lam * v))) ^ 2 + Real.sin (2 * (lam * v)) ^ 2
        = 1 + (Real.sin (2 * (lam * v)) ^ 2 + Real.cos (2 * (lam * v)) ^ 2) -
            2 * Real.cos (2 * (lam * v)) := by ring
      _ = (2 * Real.sin (lam * v)) ^ 2 := by
          rw [Real.sin_sq_add_cos_sq, Real.cos_two_mul]
          linarith [Real.sin_sq_add_cos_sq (lam * v)]
  unfold bohrRawQDensity bohrRawQProfile canonicalQEdgeProbabilityDensity
  rw [tprod_eq_zero_mul' hmul, h0]
  simp_rw [htail]
  change ((1 - q) * canonicalHeatPochhammer lam *
      ∏' n : ℕ, ((1 + q ^ (n + 1)) ^ 2 - (1 - q) * q ^ (n + 1) * (a * Real.cos (lam * v)) ^ 2)) *
      Real.sqrt (a ^ 2 - (a * Real.cos (lam * v)) ^ 2) / (2 * Real.pi) *
      (a * lam * Real.sin (lam * v)) = _
  rw [hsqrt]
  simp_rw [hfac]
  have ha2_eq : (1 - q) * a * a = 4 := by
    rw [mul_assoc, ← pow_two, ha_sq]; field_simp [h1q.ne']
  calc (1 - q) * canonicalHeatPochhammer lam *
          (∏' n : ℕ, canonicalQFactorModSq lam 1 (2 * v) n) * (a * Real.sin (lam * v)) /
          (2 * Real.pi) * (a * lam * Real.sin (lam * v))
      = ((1 - q) * a * a) * Real.sin (lam * v) ^ 2 * (lam * canonicalHeatPochhammer lam / (2 * Real.pi)) *
          ∏' n : ℕ, canonicalQFactorModSq lam 1 (2 * v) n := by ring
    _ = 4 * Real.sin (lam * v) ^ 2 * (lam * canonicalHeatPochhammer lam / (2 * Real.pi)) *
          ∏' n : ℕ, canonicalQFactorModSq lam 1 (2 * v) n := by rw [ha2_eq]
    _ = lam * canonicalHeatPochhammer lam / (2 * Real.pi) *
          ((2 * Real.sin (lam * v)) ^ 2 * ∏' n : ℕ, canonicalQFactorModSq lam 1 (2 * v) n) := by ring

private theorem canonical_q_factor_mod_sq_factor (lam a t : ℝ) (hlam : 0 < lam) (ha : 0 < a) (n : ℕ) :
    canonicalQFactorModSq lam a t n =
      (1 - Real.exp (-lam * ((n : ℝ) + a))) ^ 2 *
        (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + a) / 2)) ^ 2) := by
  let z := lam * ((n : ℝ) + a) / 2
  let r := Real.exp (-lam * ((n : ℝ) + a))
  let v := lam * t / 2
  have hz : 0 < z := by dsimp [z]; positivity
  have hS : Real.sinh z ≠ 0 := (Real.sinh_pos_iff.mpr hz).ne'
  have hr : r = Real.exp (-z) ^ 2 := by
    dsimp [r, z]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hq : 1 - r = 2 * Real.exp (-z) * Real.sinh z := by
    rw [hr, Real.sinh_eq, Real.exp_neg]
    have hexp : Real.exp z ≠ 0 := Real.exp_ne_zero z
    field_simp [hexp]
  have hcos : Real.cos (lam * t) = 1 - 2 * Real.sin v ^ 2 := by
    have h := Real.cos_two_mul v
    rw [show 2 * v = lam * t by dsimp [v]; ring] at h
    linarith [Real.sin_sq_add_cos_sq v]
  have hsq : (1 - r * Real.cos (lam * t)) ^ 2 + (r * Real.sin (lam * t)) ^ 2 =
      (1 - r) ^ 2 + 4 * r * Real.sin v ^ 2 := by
    calc (1 - r * Real.cos (lam * t)) ^ 2 + (r * Real.sin (lam * t)) ^ 2
        = 1 + r ^ 2 * (Real.sin (lam * t) ^ 2 + Real.cos (lam * t) ^ 2) - 2 * r * Real.cos (lam * t) := by ring
      _ = (1 - r) ^ 2 + 4 * r * Real.sin v ^ 2 := by rw [Real.sin_sq_add_cos_sq, hcos]; ring
  change (1 - r * Real.cos (lam * t)) ^ 2 + (r * Real.sin (lam * t)) ^ 2 =
    (1 - r) ^ 2 * (1 + (Real.sin v / Real.sinh z) ^ 2)
  rw [hsq, hq, hr]
  field_simp [hS]
  ring

private theorem canonical_q_gamma_mod_sq_one_exp (lam t : ℝ) (hlam : 0 < lam) :
    canonicalQGammaModSq lam 1 t =
      Real.exp (-(∑' n : ℕ, Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + 1) / 2)) ^ 2))) := by
  let q := canonicalHeatQ lam
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hlog_sum : Summable (fun n : ℕ =>
      Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + 1) / 2)) ^ 2)) := by
    have hbase : Summable (fun n : ℕ => (|t| / ((n : ℝ) + 1)) ^ 2) := by
      have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by decide)
      have h2 := h1.comp_injective (fun i j (h : i + 1 = j + 1) => by omega)
      exact (h2.mul_left (|t| ^ 2)).congr fun n => by
        simp only [Nat.cast_add, Nat.cast_one, Function.comp_def]; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
    refine hbase.of_nonneg_of_le (fun n => Real.log_nonneg (by linarith [sq_nonneg (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + 1) / 2))])) fun n => ?_
    let z := lam * ((n : ℝ) + 1) / 2
    have hz : 0 < z := by dsimp [z]; positivity
    have hzs : z ≤ Real.sinh z := Real.self_le_sinh_iff.mpr hz.le
    have hs : 0 < Real.sinh z := hz.trans_le hzs
    have hr : |Real.sin (lam * t / 2) / Real.sinh z| ≤ |t| / ((n : ℝ) + 1) := by
      rw [abs_div, abs_of_pos hs]
      calc |Real.sin (lam * t / 2)| / Real.sinh z
          ≤ |lam * t / 2| / z :=
            (div_le_div_of_nonneg_right Real.abs_sin_le_abs hs.le).trans
              (div_le_div_of_nonneg_left (abs_nonneg _) hz hzs)
        _ = |t| / ((n : ℝ) + 1) := by
            rw [abs_div, abs_mul, abs_of_pos hlam, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            dsimp [z]; field_simp [hlam.ne', show (n : ℝ) + 1 ≠ 0 by positivity]
    have hsq : (Real.sin (lam * t / 2) / Real.sinh z) ^ 2 ≤ (|t| / ((n : ℝ) + 1)) ^ 2 := by
      rw [← sq_abs (Real.sin (lam * t / 2) / Real.sinh z)]
      exact pow_le_pow_left₀ (abs_nonneg _) hr 2
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (Real.sin (lam * t / 2) / Real.sinh z) ^ 2)]
  have hlog_q : Summable (fun n : ℕ => Real.log (1 - q ^ (n + 1))) := by
    have hs : Summable (fun n : ℕ => -(q ^ (n + 1))) := by
      simpa [pow_succ] using ((summable_geometric_of_lt_one hq₀.le hq₁).mul_right q).neg
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs
  have hp_q (n : ℕ) : 0 < 1 - q ^ (n + 1) := sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (by omega))
  have hpoch_exp : canonicalHeatPochhammer lam = Real.exp (∑' n : ℕ, Real.log (1 - q ^ (n + 1))) := by
    unfold canonicalHeatPochhammer
    exact (Real.rexp_tsum_eq_tprod hp_q hlog_q).symm
  have hfac_log (n : ℕ) :
      Real.log (canonicalQFactorModSq lam 1 t n) =
        2 * Real.log (1 - q ^ (n + 1)) +
        Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + 1) / 2)) ^ 2) := by
    rw [canonical_q_factor_mod_sq_factor lam 1 t hlam one_pos n]
    have hqn : Real.exp (-lam * ((n : ℝ) + 1)) = q ^ (n + 1) := by
      dsimp [q, canonicalHeatQ]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hqn, Real.log_mul (sq_pos_of_pos (hp_q n)).ne' (by positivity), Real.log_pow]
    push_cast; ring
  have hfac_pos (n : ℕ) : 0 < canonicalQFactorModSq lam 1 t n := by
    rw [canonical_q_factor_mod_sq_factor lam 1 t hlam one_pos n]
    have hqn : Real.exp (-lam * ((n : ℝ) + 1)) = q ^ (n + 1) := by
      dsimp [q, canonicalHeatQ]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hqn]; have := hp_q n; positivity
  have hfac_log_sum : Summable (fun n : ℕ => Real.log (canonicalQFactorModSq lam 1 t n)) :=
    ((hlog_q.mul_left 2).add hlog_sum).congr fun n => (hfac_log n).symm
  have hprod_eq : (∏' n : ℕ, canonicalQFactorModSq lam 1 t n) =
      Real.exp (2 * (∑' n : ℕ, Real.log (1 - q ^ (n + 1))) +
        ∑' n : ℕ, Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + 1) / 2)) ^ 2)) := by
    rw [← Real.rexp_tsum_eq_tprod hfac_pos hfac_log_sum]
    congr 1
    simp_rw [hfac_log]
    rw [(hlog_q.mul_left 2).tsum_add hlog_sum, tsum_mul_left]
  rw [canonical_q_gamma_mod_sq_product lam 1 t hlam one_pos]
  simp only [sub_self, mul_zero, Real.rpow_zero, one_mul]
  rw [hpoch_exp, hprod_eq, ← Real.exp_nat_mul, ← Real.exp_sub]
  congr 1; push_cast; ring

private theorem canonical_q_gamma_mod_sq_two_exp (lam t : ℝ) (hlam : 0 < lam) :
    canonicalQGammaModSq lam 2 t =
      Real.exp (-(∑' n : ℕ, Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + 2) / 2)) ^ 2))) := by
  let q := canonicalHeatQ lam
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hlog_sum : Summable (fun n : ℕ =>
      Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + 2) / 2)) ^ 2)) := by
    have hbase : Summable (fun n : ℕ => (|t| / ((n : ℝ) + 2)) ^ 2) := by
      have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by decide)
      have h2 := h1.comp_injective (fun i j (h : i + 2 = j + 2) => by omega)
      exact (h2.mul_left (|t| ^ 2)).congr fun n => by
        simp only [Nat.cast_add, Nat.cast_ofNat, Function.comp_def]; field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]
    refine hbase.of_nonneg_of_le (fun n => Real.log_nonneg (by linarith [sq_nonneg (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + 2) / 2))])) fun n => ?_
    let z := lam * ((n : ℝ) + 2) / 2
    have hz : 0 < z := by dsimp [z]; positivity
    have hzs : z ≤ Real.sinh z := Real.self_le_sinh_iff.mpr hz.le
    have hs : 0 < Real.sinh z := hz.trans_le hzs
    have hr : |Real.sin (lam * t / 2) / Real.sinh z| ≤ |t| / ((n : ℝ) + 2) := by
      rw [abs_div, abs_of_pos hs]
      calc |Real.sin (lam * t / 2)| / Real.sinh z
          ≤ |lam * t / 2| / z :=
            (div_le_div_of_nonneg_right Real.abs_sin_le_abs hs.le).trans
              (div_le_div_of_nonneg_left (abs_nonneg _) hz hzs)
        _ = |t| / ((n : ℝ) + 2) := by
            rw [abs_div, abs_mul, abs_of_pos hlam, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            dsimp [z]; field_simp [hlam.ne', show (n : ℝ) + 2 ≠ 0 by positivity]
    have hsq : (Real.sin (lam * t / 2) / Real.sinh z) ^ 2 ≤ (|t| / ((n : ℝ) + 2)) ^ 2 := by
      rw [← sq_abs (Real.sin (lam * t / 2) / Real.sinh z)]
      exact pow_le_pow_left₀ (abs_nonneg _) hr 2
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (Real.sin (lam * t / 2) / Real.sinh z) ^ 2)]
  have hlog_q1 : Summable (fun n : ℕ => Real.log (1 - q ^ (n + 1))) := by
    have hs : Summable (fun n : ℕ => -(q ^ (n + 1))) := by
      simpa [pow_succ] using ((summable_geometric_of_lt_one hq₀.le hq₁).mul_right q).neg
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs
  have hlog_q2 : Summable (fun n : ℕ => Real.log (1 - q ^ (n + 2))) :=
    (summable_nat_add_iff 1).mpr hlog_q1
  have hp_q1 (n : ℕ) : 0 < 1 - q ^ (n + 1) := sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (by omega))
  have hp_q2 (n : ℕ) : 0 < 1 - q ^ (n + 2) := sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (by omega))
  have hpoch_exp : canonicalHeatPochhammer lam =
      (1 - q) * Real.exp (∑' n : ℕ, Real.log (1 - q ^ (n + 2))) := by
    unfold canonicalHeatPochhammer
    rw [← Real.rexp_tsum_eq_tprod hp_q1 hlog_q1, hlog_q1.tsum_eq_zero_add, Real.exp_add,
      pow_one, Real.exp_log h1q]
  have hfac_log (n : ℕ) :
      Real.log (canonicalQFactorModSq lam 2 t n) =
        2 * Real.log (1 - q ^ (n + 2)) +
        Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + 2) / 2)) ^ 2) := by
    rw [canonical_q_factor_mod_sq_factor lam 2 t hlam (by norm_num) n]
    have hqn : Real.exp (-lam * ((n : ℝ) + 2)) = q ^ (n + 2) := by
      dsimp [q, canonicalHeatQ]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hqn, Real.log_mul (sq_pos_of_pos (hp_q2 n)).ne' (by positivity), Real.log_pow]
    push_cast; ring
  have hfac_pos (n : ℕ) : 0 < canonicalQFactorModSq lam 2 t n := by
    rw [canonical_q_factor_mod_sq_factor lam 2 t hlam (by norm_num) n]
    have hqn : Real.exp (-lam * ((n : ℝ) + 2)) = q ^ (n + 2) := by
      dsimp [q, canonicalHeatQ]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hqn]; have := hp_q2 n; positivity
  have hfac_log_sum : Summable (fun n : ℕ => Real.log (canonicalQFactorModSq lam 2 t n)) :=
    ((hlog_q2.mul_left 2).add hlog_sum).congr fun n => (hfac_log n).symm
  have hprod_eq : (∏' n : ℕ, canonicalQFactorModSq lam 2 t n) =
      Real.exp (2 * (∑' n : ℕ, Real.log (1 - q ^ (n + 2))) +
        ∑' n : ℕ, Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + 2) / 2)) ^ 2)) := by
    rw [← Real.rexp_tsum_eq_tprod hfac_pos hfac_log_sum]
    congr 1
    simp_rw [hfac_log]
    rw [(hlog_q2.mul_left 2).tsum_add hlog_sum, tsum_mul_left]
  rw [canonical_q_gamma_mod_sq_product lam 2 t hlam (by norm_num)]
  have hrpow2 : (1 - q) ^ (2 * (1 - (2 : ℝ))) = ((1 - q) ^ 2)⁻¹ := by
    rw [show (2 : ℝ) * (1 - 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1q.le,
      Real.rpow_natCast]
  change (1 - q) ^ (2 * (1 - (2 : ℝ))) * canonicalHeatPochhammer lam ^ 2 /
      (∏' n : ℕ, canonicalQFactorModSq lam 2 t n) = _
  rw [hrpow2, hpoch_exp, hprod_eq, mul_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 h1q.ne'),
    ← Real.exp_nat_mul, ← Real.exp_sub]
  congr 1; push_cast; ring

/-- Exact one-step recurrence `Γ_q(2 + it)² = Γ_q(1 + it)² * (1 + (sin(λt/2) / sinh(λ/2))²)`
and universal ceiling `0 < Γ_q(2 + it)² ≤ 1` for all `λ > 0` and `t ∈ ℝ`. -/
theorem canonical_q_gamma_mod_sq_two_eq (lam t : ℝ) (hlam : 0 < lam) :
    canonicalQGammaModSq lam 2 t =
      canonicalQGammaModSq lam 1 t * (1 + (Real.sin (lam * t / 2) / Real.sinh (lam / 2)) ^ 2) ∧
    0 < canonicalQGammaModSq lam 2 t ∧
    canonicalQGammaModSq lam 2 t ≤ 1 := by
  have h1 := canonical_q_gamma_mod_sq_one_exp lam t hlam
  have h2 := canonical_q_gamma_mod_sq_two_exp lam t hlam
  have hlog_sum1 : Summable (fun n : ℕ =>
      Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + 1) / 2)) ^ 2)) := by
    have hbase : Summable (fun n : ℕ => (|t| / ((n : ℝ) + 1)) ^ 2) := by
      have ha : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by decide)
      have hb := ha.comp_injective (fun i j (h : i + 1 = j + 1) => by omega)
      exact (hb.mul_left (|t| ^ 2)).congr fun n => by
        simp only [Nat.cast_add, Nat.cast_one, Function.comp_def]; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
    refine hbase.of_nonneg_of_le (fun n => Real.log_nonneg (by linarith [sq_nonneg (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + 1) / 2))])) fun n => ?_
    let z := lam * ((n : ℝ) + 1) / 2
    have hz : 0 < z := by dsimp [z]; positivity
    have hzs : z ≤ Real.sinh z := Real.self_le_sinh_iff.mpr hz.le
    have hs : 0 < Real.sinh z := hz.trans_le hzs
    have hr : |Real.sin (lam * t / 2) / Real.sinh z| ≤ |t| / ((n : ℝ) + 1) := by
      rw [abs_div, abs_of_pos hs]
      calc |Real.sin (lam * t / 2)| / Real.sinh z
          ≤ |lam * t / 2| / z :=
            (div_le_div_of_nonneg_right Real.abs_sin_le_abs hs.le).trans
              (div_le_div_of_nonneg_left (abs_nonneg _) hz hzs)
        _ = |t| / ((n : ℝ) + 1) := by
            rw [abs_div, abs_mul, abs_of_pos hlam, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            dsimp [z]; field_simp [hlam.ne', show (n : ℝ) + 1 ≠ 0 by positivity]
    have hsq : (Real.sin (lam * t / 2) / Real.sinh z) ^ 2 ≤ (|t| / ((n : ℝ) + 1)) ^ 2 := by
      rw [← sq_abs (Real.sin (lam * t / 2) / Real.sinh z)]
      exact pow_le_pow_left₀ (abs_nonneg _) hr 2
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (Real.sin (lam * t / 2) / Real.sinh z) ^ 2)]
  have hshift : (∑' n : ℕ, Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + 1) / 2)) ^ 2)) =
      Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam / 2)) ^ 2) +
      ∑' n : ℕ, Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + 2) / 2)) ^ 2) := by
    rw [hlog_sum1.tsum_eq_zero_add]
    congr 1
    · simp
    · refine tsum_congr fun n => ?_
      rw [Nat.cast_succ, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num]
  refine ⟨?_, ?_, ?_⟩
  · have hpos : 0 < 1 + (Real.sin (lam * t / 2) / Real.sinh (lam / 2)) ^ 2 := by positivity
    rw [h1, h2, hshift, neg_add, Real.exp_add]
    simp_rw [Real.exp_neg]
    rw [Real.exp_log hpos]
    field_simp [hpos.ne']
  · rw [h2]; exact Real.exp_pos _
  · rw [h2, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (tsum_nonneg fun n => Real.log_nonneg (by linarith [sq_nonneg (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + 2) / 2))]))

/-- Physical scaled Mehler kernel density in spectral angle coordinates `(u, v)` at regulator `λ`:
`a_λ² * K_Mehler(a cos(λu), a cos(λv)) * ρ_{q,edge}(v)`. -/
def bohrMehlerScaledKernel (lam u v : ℝ) : ℝ :=
  selectedBohrCouplingScale (canonicalHeatQ lam) ^ 2 *
    bohrMehlerKernel lam (bohrRawRadius lam * Real.cos (lam * u))
      (bohrRawRadius lam * Real.cos (lam * v)) *
    canonicalQEdgeProbabilityDensity lam v

/-- Full downward Mehler jump-rate density from `u` to `v` at regulator `λ > 0`. -/
def bohrMehlerDropRate (g Φ Ω lam u v : ℝ) : ℝ :=
  if 0 < v ∧ v < u then
    g ^ 2 * bohrMehlerScaledKernel lam u v *
      emissionBath Ω (canonicalQEdgeEnergy lam Φ u - canonicalQEdgeEnergy lam Φ v)
  else 0

/-- Exact algebraic cancellation of `λ`, `(1 - q)`, and `(q; q)_∞` in `bohrMehlerScaledKernel`:
identifies the physical scaled Mehler kernel identically with the `q`-Gamma product
`canonicalQEdgeDensity lam v * canonicalQGammaModSq lam 2 (u+v) * canonicalQGammaModSq lam 2 (u-v)
 / ((1 + q)(1 + q + q²))`. -/
theorem bohr_mehler_scaled_kernel_exact_qgamma (lam u v : ℝ) (hlam : 0 < lam) :
    let q := canonicalHeatQ lam
    bohrMehlerScaledKernel lam u v =
      (1 / ((1 + q) * (1 + q + q ^ 2))) *
        canonicalQEdgeDensity lam v *
        canonicalQGammaModSq lam 2 (u + v) *
        canonicalQGammaModSq lam 2 (u - v) := by
  dsimp only
  let q := canonicalHeatQ lam
  let a := bohrRawRadius lam
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have ha_pos : 0 < a := div_pos (by norm_num) (Real.sqrt_pos.mpr h1q)
  have hpoch_pos : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hlam).1
  have hscale_sq : selectedBohrCouplingScale q ^ 2 = (lam * (1 - q) ^ 3)⁻¹ := by
    unfold selectedBohrCouplingScale
    have hlog : -Real.log q = lam := by simp [q, canonicalHeatQ]
    rw [hlog, inv_pow, Real.sq_sqrt (by positivity)]
  have hnum_eq :
      (∏' j : ℕ, (1 - (q ^ 2) ^ 2 * q ^ j)) =
        canonicalHeatPochhammer lam / ((1 - q) * (1 - q ^ 2) * (1 - q ^ 3)) := by
    have hmulti : ∀ k : ℕ, Multipliable (fun n : ℕ => 1 - q ^ (n + (k + 1))) := fun k => by
      have hp_pos (n : ℕ) : 0 < 1 - q ^ (n + (k + 1)) :=
        sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (by omega))
      have hsum_log : Summable (fun n : ℕ => Real.log (1 - q ^ (n + (k + 1)))) := by
        have hs : Summable (fun n : ℕ => -(q ^ (n + (k + 1)))) := by
          have := ((summable_geometric_of_lt_one hq₀.le hq₁).mul_right (q ^ (k + 1))).neg
          exact this.congr fun n => by rw [← pow_add]
        simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs
      exact (Real.hasProd_of_hasSum_log hp_pos hsum_log.hasSum).multipliable
    have h1 : canonicalHeatPochhammer lam = (1 - q) * ∏' n : ℕ, (1 - q ^ (n + 2)) := by
      unfold canonicalHeatPochhammer
      simpa only [zero_add, pow_one, add_assoc] using tprod_eq_zero_mul' (f := fun n : ℕ => 1 - q ^ (n + 1)) (hmulti 1)
    have h2 : (∏' n : ℕ, (1 - q ^ (n + 2))) = (1 - q ^ 2) * ∏' n : ℕ, (1 - q ^ (n + 3)) :=
      tprod_eq_zero_mul' (f := fun n : ℕ => 1 - q ^ (n + 2)) (hmulti 2)
    have h3 : (∏' n : ℕ, (1 - q ^ (n + 3))) = (1 - q ^ 3) * ∏' n : ℕ, (1 - q ^ (n + 4)) :=
      tprod_eq_zero_mul' (f := fun n : ℕ => 1 - q ^ (n + 3)) (hmulti 3)
    have hrew : (∏' j : ℕ, (1 - (q ^ 2) ^ 2 * q ^ j)) = ∏' n : ℕ, (1 - q ^ (n + 4)) := by
      refine tprod_congr fun j => ?_
      rw [← pow_mul, ← pow_add, add_comm 4 j]
    rw [hrew, h1, h2, h3]
    have h1q2 : 0 < 1 - q ^ 2 := sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (by decide))
    have h1q3 : 0 < 1 - q ^ 3 := sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (by decide))
    field_simp [h1q.ne', h1q2.ne', h1q3.ne']
  have hden_fac (j : ℕ) :
      bohrMehlerDenomFactor (q ^ 2 * q ^ j) (Real.cos (lam * u)) (Real.cos (lam * v)) =
        canonicalQFactorModSq lam 2 (u + v) j * canonicalQFactorModSq lam 2 (u - v) j := by
    have hr : q ^ 2 * q ^ j = Real.exp (-lam * ((j : ℝ) + 2)) := by
      dsimp [q, canonicalHeatQ]
      rw [← pow_add, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have hsum : Real.cos (lam * (u + v)) + Real.cos (lam * (u - v)) =
        2 * Real.cos (lam * u) * Real.cos (lam * v) := by
      rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]; ring
    have hprod : Real.cos (lam * (u + v)) * Real.cos (lam * (u - v)) =
        Real.cos (lam * u) ^ 2 + Real.cos (lam * v) ^ 2 - 1 := by
      rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]
      nlinarith [Real.cos_sq_add_sin_sq (lam * u), Real.cos_sq_add_sin_sq (lam * v)]
    unfold bohrMehlerDenomFactor canonicalQFactorModSq
    dsimp only
    rw [← hr]
    set r := q ^ 2 * q ^ j
    have htrig1 : (1 - r * Real.cos (lam * (u + v))) ^ 2 + (r * Real.sin (lam * (u + v))) ^ 2 =
        1 - 2 * r * Real.cos (lam * (u + v)) + r ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq (lam * (u + v))]
    have htrig2 : (1 - r * Real.cos (lam * (u - v))) ^ 2 + (r * Real.sin (lam * (u - v))) ^ 2 =
        1 - 2 * r * Real.cos (lam * (u - v)) + r ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq (lam * (u - v))]
    rw [htrig1, htrig2]
    calc (1 - r ^ 2) ^ 2 - 4 * r * (1 + r ^ 2) * Real.cos (lam * u) * Real.cos (lam * v) +
            4 * r ^ 2 * (Real.cos (lam * u) ^ 2 + Real.cos (lam * v) ^ 2)
        = (1 + r ^ 2) ^ 2 - 2 * r * (1 + r ^ 2) * (2 * Real.cos (lam * u) * Real.cos (lam * v)) +
            4 * r ^ 2 * (Real.cos (lam * u) ^ 2 + Real.cos (lam * v) ^ 2 - 1) := by ring
      _ = (1 + r ^ 2) ^ 2 - 2 * r * (1 + r ^ 2) *
            (Real.cos (lam * (u + v)) + Real.cos (lam * (u - v))) +
            4 * r ^ 2 * (Real.cos (lam * (u + v)) * Real.cos (lam * (u - v))) := by
            rw [hsum, hprod]
      _ = (1 - 2 * r * Real.cos (lam * (u + v)) + r ^ 2) *
            (1 - 2 * r * Real.cos (lam * (u - v)) + r ^ 2) := by ring
  have hden_eq :
      (∏' j : ℕ, bohrMehlerDenomFactor (q ^ 2 * q ^ j)
          (a * Real.cos (lam * u) / a) (a * Real.cos (lam * v) / a)) =
        (∏' j : ℕ, canonicalQFactorModSq lam 2 (u + v) j) *
        (∏' j : ℕ, canonicalQFactorModSq lam 2 (u - v) j) := by
    simp_rw [mul_div_cancel_left₀ _ ha_pos.ne', hden_fac]
    exact (canonical_q_factor_mod_multipliable lam 2 (u + v) hlam (by norm_num)).tprod_mul
      (canonical_q_factor_mod_multipliable lam 2 (u - v) hlam (by norm_num))
  have hp_add : 0 < ∏' j : ℕ, canonicalQFactorModSq lam 2 (u + v) j :=
    canonical_q_factor_mod_product_pos lam 2 (u + v) hlam (by norm_num)
  have hp_sub : 0 < ∏' j : ℕ, canonicalQFactorModSq lam 2 (u - v) j :=
    canonical_q_factor_mod_product_pos lam 2 (u - v) hlam (by norm_num)
  have hrpow2 : (1 - q) ^ (2 * (1 - (2 : ℝ))) = ((1 - q) ^ 2)⁻¹ := by
    rw [show (2 : ℝ) * (1 - 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1q.le,
      Real.rpow_natCast]
  unfold bohrMehlerScaledKernel bohrMehlerKernel
  dsimp only
  rw [hscale_sq, hnum_eq, hden_eq,
    canonical_q_edge_density_calibration lam v hlam, canonicalHeatEdgeFactor,
    canonical_q_gamma_mod_sq_product lam 2 (u + v) hlam (by norm_num),
    canonical_q_gamma_mod_sq_product lam 2 (u - v) hlam (by norm_num)]
  change (lam * (1 - q) ^ 3)⁻¹ *
      (canonicalHeatPochhammer lam / ((1 - q) * (1 - q ^ 2) * (1 - q ^ 3)) /
        ((∏' j, canonicalQFactorModSq lam 2 (u + v) j) *
          (∏' j, canonicalQFactorModSq lam 2 (u - v) j))) *
      (lam * canonicalHeatPochhammer lam ^ 3 * (1 - q) ^ 2 * canonicalQEdgeDensity lam v) =
    1 / ((1 + q) * (1 + q + q ^ 2)) * canonicalQEdgeDensity lam v *
      ((1 - q) ^ (2 * (1 - (2 : ℝ))) * canonicalHeatPochhammer lam ^ 2 /
        ∏' j, canonicalQFactorModSq lam 2 (u + v) j) *
      ((1 - q) ^ (2 * (1 - (2 : ℝ))) * canonicalHeatPochhammer lam ^ 2 /
        ∏' j, canonicalQFactorModSq lam 2 (u - v) j)
  rw [hrpow2]
  have h1q2 : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
  have h1q3 : 1 - q ^ 3 = (1 - q) * (1 + q + q ^ 2) := by ring
  rw [h1q2, h1q3]
  have hfac1 : 0 < 1 + q := by positivity
  have hfac2 : 0 < 1 + q + q ^ 2 := by positivity
  field_simp [hlam.ne', h1q.ne', hfac1.ne', hfac2.ne', hpoch_pos.ne', hp_add.ne', hp_sub.ne']

private theorem abs_sin_sub_self_le {x : ℝ} : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → |Real.sin y - y| ≤ y ^ 3 / 6 := by
    intro y hy
    have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ 1 - Real.cos t ∧ 1 - Real.cos t ≤ t ^ 2 / 2 := by
      intro t ht
      refine ⟨by linarith [Real.cos_le_one t], ?_⟩
      have hd : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun r => 1 - Real.cos r) (Real.sin s) s := fun s _ => by
        have := (Real.hasDerivAt_cos s).const_sub 1
        simpa using this
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Real.continuous_sin.intervalIntegrable 0 t)
      have h0 : (1 : ℝ) - Real.cos 0 = 0 := by simp
      rw [h0, sub_zero] at hftc
      rw [← hftc]
      have hle : (∫ s in (0 : ℝ)..t, Real.sin s) ≤ ∫ s in (0 : ℝ)..t, s := by
        apply intervalIntegral.integral_mono_on ht (Real.continuous_sin.intervalIntegrable 0 t)
          (continuous_id.intervalIntegrable 0 t)
        intro s hs
        exact Real.sin_le hs.1
      simpa [integral_id] using hle
    have hd2 : ∀ s ∈ Set.uIcc 0 y, HasDerivAt (fun r => r - Real.sin r) (1 - Real.cos s) s := fun s _ =>
      (hasDerivAt_id s).sub (Real.hasDerivAt_sin s)
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
      ((by fun_prop : Continuous fun s => 1 - Real.cos s).intervalIntegrable 0 y)
    have h02 : (0 : ℝ) - Real.sin 0 = 0 := by simp
    rw [h02, sub_zero] at hftc2
    have hnn2 : 0 ≤ y - Real.sin y := by
      rw [← hftc2]
      exact intervalIntegral.integral_nonneg hy fun s hs => (h1 s hs.1).1
    have hle2 : y - Real.sin y ≤ y ^ 3 / 6 := by
      rw [← hftc2]
      have hmono : (∫ s in (0 : ℝ)..y, (1 - Real.cos s)) ≤ ∫ s in (0 : ℝ)..y, s ^ 2 / 2 := by
        apply intervalIntegral.integral_mono_on hy
          ((by fun_prop : Continuous fun s : ℝ => 1 - Real.cos s).intervalIntegrable 0 y)
          ((by fun_prop : Continuous fun s : ℝ => s ^ 2 / 2).intervalIntegrable 0 y)
        intro s hs
        exact (h1 s hs.1).2
      have hid2 : (∫ s in (0 : ℝ)..y, s ^ 2 / 2) = y ^ 3 / 6 := by
        rw [intervalIntegral.integral_div, integral_pow]
        ring
      linarith
    rw [abs_sub_comm, abs_of_nonneg hnn2]
    exact hle2
  rcases le_total 0 x with hx | hx
  · simpa [abs_of_nonneg hx] using hnonneg x hx
  · have h := hnonneg (-x) (neg_nonneg.mpr hx)
    rw [Real.sin_neg, show -Real.sin x - -x = -(Real.sin x - x) by ring, abs_neg] at h
    simpa [abs_of_nonpos hx] using h

private theorem abs_one_sub_cos_sub_half_sq_le {x : ℝ} :
    |1 - Real.cos x - x ^ 2 / 2| ≤ x ^ 4 / 24 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → |1 - Real.cos y - y ^ 2 / 2| ≤ y ^ 4 / 24 := by
    intro y hy
    have hd : ∀ s ∈ Set.uIcc 0 y,
        HasDerivAt (fun r => r ^ 2 / 2 - (1 - Real.cos r)) (s - Real.sin s) s := fun s _ => by
      have h1 : HasDerivAt (fun r : ℝ => r ^ 2 / 2) s s := by
        have := ((hasDerivAt_pow 2 s).div_const 2)
        convert this using 1; ring
      have h2 : HasDerivAt (fun r : ℝ => 1 - Real.cos r) (Real.sin s) s := by
        simpa using (Real.hasDerivAt_cos s).const_sub 1
      exact h1.sub h2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s => s - Real.sin s).intervalIntegrable 0 y)
    have h0 : (0 : ℝ) ^ 2 / 2 - (1 - Real.cos 0) = 0 := by simp
    rw [h0, sub_zero] at hftc
    have hnn : 0 ≤ y ^ 2 / 2 - (1 - Real.cos y) := by
      rw [← hftc]
      exact intervalIntegral.integral_nonneg hy fun s hs => sub_nonneg.mpr (Real.sin_le hs.1)
    have hle : y ^ 2 / 2 - (1 - Real.cos y) ≤ y ^ 4 / 24 := by
      rw [← hftc]
      have hmono : (∫ s in (0 : ℝ)..y, (s - Real.sin s)) ≤ ∫ s in (0 : ℝ)..y, s ^ 3 / 6 := by
        apply intervalIntegral.integral_mono_on hy
          ((by fun_prop : Continuous fun s : ℝ => s - Real.sin s).intervalIntegrable 0 y)
          ((by fun_prop : Continuous fun s : ℝ => s ^ 3 / 6).intervalIntegrable 0 y)
        intro s hs
        have hsin := abs_sin_sub_self_le (x := s)
        rw [abs_of_nonneg hs.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.sin_le hs.1))] at hsin
        exact hsin
      have hid : (∫ s in (0 : ℝ)..y, s ^ 3 / 6) = y ^ 4 / 24 := by
        rw [intervalIntegral.integral_div, integral_pow]
        ring
      linarith
    rw [abs_sub_comm, abs_of_nonneg hnn]
    exact hle
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have h := hnonneg (-x) (neg_nonneg.mpr hx)
    simpa [Real.cos_neg, show (-x) ^ 4 = x ^ 4 by ring] using h

private theorem emissionBath_lipschitz {Ω : ℝ} (hΩ : 0 < Ω) (x y : ℝ) :
    |emissionBath Ω x - emissionBath Ω y| ≤ |x - y| / Ω := by
  let a := max x 0
  let b := max y 0
  have ha : 0 ≤ a := le_max_right _ _
  have hb : 0 ≤ b := le_max_right _ _
  have h1 : 0 < Ω + a := by linarith
  have h2 : 0 < Ω + b := by linarith
  have hdiff : emissionBath Ω x - emissionBath Ω y = Ω * (a - b) / ((Ω + a) * (Ω + b)) := by
    unfold emissionBath
    change a / (Ω + a) - b / (Ω + b) = _
    field_simp [h1.ne', h2.ne']
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos hΩ, abs_of_pos (mul_pos h1 h2)]
  have hab : |a - b| ≤ |x - y| := by
    dsimp [a, b]
    rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy,
        abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx,
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_left hy]
  have hden : Ω ^ 2 ≤ (Ω + a) * (Ω + b) := by nlinarith
  calc Ω * |a - b| / ((Ω + a) * (Ω + b))
      ≤ Ω * |x - y| / (Ω ^ 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hab hΩ.le) (sq_pos_of_pos hΩ) hden
    _ = |x - y| / Ω := by field_simp [hΩ.ne']

private theorem uniform_q_gamma_mode_sum_tendsto (a R : ℝ) (ha : 0 < a) (hR : 0 ≤ R) :
    ∀ ε > 0, ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (-R) R,
      |(∑' n : ℕ, Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + a) / 2)) ^ 2)) -
       (∑' n : ℕ, Real.log (1 + (t / ((n : ℝ) + a)) ^ 2))| ≤ ε := by
  let maj (n : ℕ) : ℝ := (R / ((n : ℝ) + a)) ^ 2
  have hmaj_sum : Summable maj := by
    let c := min 1 a
    have hc : 0 < c := lt_min one_pos ha
    have hs : Summable (fun n : ℕ => (R / c) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2)) := by
      have hbase : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by decide)
      have h := hbase.comp_injective (fun i j (h : i + 1 = j + 1) => by omega)
      simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using h.mul_left ((R / c) ^ 2)
    refine hs.of_nonneg_of_le (fun _ => sq_nonneg _) fun n => ?_
    have hden : c * ((n : ℝ) + 1) ≤ (n : ℝ) + a := by
      rw [mul_add, mul_one]
      exact add_le_add (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) a) (Nat.cast_nonneg n)) (min_le_right _ _)
    have hle : R / ((n : ℝ) + a) ≤ R / (c * ((n : ℝ) + 1)) :=
      div_le_div_of_nonneg_left hR (by positivity) hden
    calc (R / ((n : ℝ) + a)) ^ 2 ≤ (R / (c * ((n : ℝ) + 1))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hle 2
      _ = (R / c) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
          field_simp [hc.ne', show (n : ℝ) + 1 ≠ 0 by positivity]
  have hbound_q (lam t : ℝ) (hlam : 0 < lam) (ht : t ∈ Icc (-R) R) (n : ℕ) :
      0 ≤ Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + a) / 2)) ^ 2) ∧
      Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + a) / 2)) ^ 2) ≤ maj n := by
    let z := lam * ((n : ℝ) + a) / 2
    have hz : 0 < z := by dsimp [z]; positivity
    have hzs : z ≤ Real.sinh z := Real.self_le_sinh_iff.mpr hz.le
    have hs : 0 < Real.sinh z := hz.trans_le hzs
    have ht_abs : |t| ≤ R := abs_le.mpr ht
    have hr : |Real.sin (lam * t / 2) / Real.sinh z| ≤ R / ((n : ℝ) + a) := by
      rw [abs_div, abs_of_pos hs]
      calc |Real.sin (lam * t / 2)| / Real.sinh z
          ≤ |lam * t / 2| / Real.sinh z := div_le_div_of_nonneg_right Real.abs_sin_le_abs hs.le
        _ ≤ |lam * t / 2| / z := div_le_div_of_nonneg_left (abs_nonneg _) hz hzs
        _ = |t| / ((n : ℝ) + a) := by
            rw [abs_div, abs_mul, abs_of_pos hlam, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            dsimp [z]; field_simp [hlam.ne', show (n : ℝ) + a ≠ 0 by positivity]
        _ ≤ R / ((n : ℝ) + a) := div_le_div_of_nonneg_right ht_abs (by positivity)
    refine ⟨Real.log_nonneg (by linarith [sq_nonneg (Real.sin (lam * t / 2) / Real.sinh z)]), ?_⟩
    have hsq : (Real.sin (lam * t / 2) / Real.sinh z) ^ 2 ≤ maj n := by
      rw [← sq_abs (Real.sin (lam * t / 2) / Real.sinh z)]
      exact pow_le_pow_left₀ (abs_nonneg _) hr 2
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (Real.sin (lam * t / 2) / Real.sinh z) ^ 2)]
  have hbound_0 (t : ℝ) (ht : t ∈ Icc (-R) R) (n : ℕ) :
      0 ≤ Real.log (1 + (t / ((n : ℝ) + a)) ^ 2) ∧
      Real.log (1 + (t / ((n : ℝ) + a)) ^ 2) ≤ maj n := by
    have ht_abs : |t| ≤ R := abs_le.mpr ht
    refine ⟨Real.log_nonneg (by linarith [sq_nonneg (t / ((n : ℝ) + a))]), ?_⟩
    have hsq : (t / ((n : ℝ) + a)) ^ 2 ≤ maj n := by
      rw [← sq_abs (t / ((n : ℝ) + a)), abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) + a)]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ht_abs (by positivity)) 2
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (t / ((n : ℝ) + a)) ^ 2)]
  intro ε hε
  -- Choose truncation N so 2 * ∑_{n ≥ N} maj n ≤ ε / 2
  have htail_lim : Tendsto (fun N : ℕ => ∑' n : ℕ, maj (n + N)) atTop (𝓝 0) := by
    have h := hmaj_sum.hasSum.tendsto_sum_nat
    have hsub := (tendsto_const_nhds (x := ∑' b, maj b)).sub h
    rw [sub_self] at hsub
    refine hsub.congr fun N => ?_
    linarith [hmaj_sum.sum_add_tsum_nat_add N]
  obtain ⟨N, hN⟩ := (htail_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).exists
  -- For each n < N, uniform convergence of the n-th log mode on [-R, R]
  have hterm_unif (n : ℕ) : ∀ η > 0, ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (-R) R,
      |Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + a) / 2)) ^ 2) -
       Real.log (1 + (t / ((n : ℝ) + a)) ^ 2)| ≤ η := by
    intro η hη
    let c_n : ℝ := (n : ℝ) + a
    have hcn : 0 < c_n := by dsimp [c_n]; positivity
    have hsh_lim : Tendsto (fun lam : ℝ => (lam / 2) / Real.sinh (lam * c_n / 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (c_n⁻¹)) := by
      have hderiv : HasDerivAt (fun x : ℝ => Real.sinh (x * (c_n / 2))) (c_n / 2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (c_n / 2)).sinh
      have hs : Tendsto (fun x : ℝ => x⁻¹ * Real.sinh (x * (c_n / 2))) (𝓝[>] 0) (𝓝 (c_n / 2)) := by
        simpa only [zero_add, zero_mul, Real.sinh_zero, sub_zero, smul_eq_mul] using
          hderiv.tendsto_slope_zero_right
      have hdiv := (tendsto_const_nhds (x := (1 / 2 : ℝ))).div hs (by positivity)
      rw [show (1 / 2 : ℝ) / (c_n / 2) = c_n⁻¹ by field_simp [hcn.ne']] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      have hlam_pos : 0 < lam := hlam
      have hsh0 : Real.sinh (lam * c_n / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
      change (1 / 2 : ℝ) / (lam⁻¹ * Real.sinh (lam * (c_n / 2))) = (lam / 2) / Real.sinh (lam * c_n / 2)
      rw [show lam * (c_n / 2) = lam * c_n / 2 by ring]
      field_simp [hlam_pos.ne', hsh0]
    let M_n : ℝ := 2 * (R / c_n) + 1
    have hMn : 0 < M_n := by dsimp [M_n]; positivity
    have h1 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), |(lam / 2) / Real.sinh (lam * c_n / 2) - c_n⁻¹| ≤
        η / (2 * M_n * (R + 1)) := by
      have := hsh_lim (Metric.ball_mem_nhds _ (by positivity : 0 < η / (2 * M_n * (R + 1))))
      filter_upwards [this] with lam hlam
      exact le_of_lt (by simpa [Real.dist_eq] using hlam)
    have h2 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam ^ 2 * R ^ 3 / (24 * c_n) ≤ η / (2 * M_n) := by
      have ht0 : Tendsto (fun lam : ℝ => lam ^ 2 * R ^ 3 / (24 * c_n)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h : Continuous (fun lam : ℝ => lam ^ 2 * R ^ 3 / (24 * c_n)) := by fun_prop
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
      filter_upwards [ht0 (gt_mem_nhds (by positivity : 0 < η / (2 * M_n)))] with lam hlam
      exact le_of_lt hlam
    filter_upwards [self_mem_nhdsWithin, h1, h2] with lam hlam hlam1 hlam2 t ht
    have hlam_pos : 0 < lam := hlam
    have ht_abs : |t| ≤ R := abs_le.mpr ht
    have hz : 0 < lam * c_n / 2 := by positivity
    have hzs : lam * c_n / 2 ≤ Real.sinh (lam * c_n / 2) := Real.self_le_sinh_iff.mpr hz.le
    have hsh_pos : 0 < Real.sinh (lam * c_n / 2) := hz.trans_le hzs
    let u := Real.sin (lam * t / 2) / Real.sinh (lam * c_n / 2)
    let v := t / c_n
    have hu_le : |u| ≤ R / c_n := by
      dsimp [u]
      rw [abs_div, abs_of_pos hsh_pos]
      calc |Real.sin (lam * t / 2)| / Real.sinh (lam * c_n / 2)
          ≤ |lam * t / 2| / (lam * c_n / 2) :=
            (div_le_div_of_nonneg_right Real.abs_sin_le_abs hsh_pos.le).trans
              (div_le_div_of_nonneg_left (abs_nonneg _) hz hzs)
        _ = |t| / c_n := by
            rw [abs_div, abs_mul, abs_of_pos hlam_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            field_simp [hlam_pos.ne', hcn.ne']
        _ ≤ R / c_n := div_le_div_of_nonneg_right ht_abs hcn.le
    have hv_le : |v| ≤ R / c_n := by
      dsimp [v]; rw [abs_div, abs_of_pos hcn]; exact div_le_div_of_nonneg_right ht_abs hcn.le
    have huv : |u - v| ≤ η / M_n := by
      have hsplit : u - v = (Real.sin (lam * t / 2) - lam * t / 2) / Real.sinh (lam * c_n / 2) +
          t * ((lam / 2) / Real.sinh (lam * c_n / 2) - c_n⁻¹) := by
        dsimp [u, v]; field_simp [hsh_pos.ne', hcn.ne']; ring
      rw [hsplit]
      have ha1 : |(Real.sin (lam * t / 2) - lam * t / 2) / Real.sinh (lam * c_n / 2)| ≤
          η / (2 * M_n) := by
        rw [abs_div, abs_of_pos hsh_pos]
        calc |Real.sin (lam * t / 2) - lam * t / 2| / Real.sinh (lam * c_n / 2)
            ≤ (|lam * t / 2| ^ 3 / 6) / (lam * c_n / 2) :=
              (div_le_div_of_nonneg_right abs_sin_sub_self_le hsh_pos.le).trans
                (div_le_div_of_nonneg_left (by positivity) hz hzs)
          _ = lam ^ 2 * |t| ^ 3 / (24 * c_n) := by
              rw [abs_div, abs_mul, abs_of_pos hlam_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              field_simp [hlam_pos.ne', hcn.ne']; ring
          _ ≤ lam ^ 2 * R ^ 3 / (24 * c_n) := by
              gcongr
          _ ≤ η / (2 * M_n) := hlam2
      have ha2 : |t * ((lam / 2) / Real.sinh (lam * c_n / 2) - c_n⁻¹)| ≤ η / (2 * M_n) := by
        rw [abs_mul]
        calc |t| * |(lam / 2) / Real.sinh (lam * c_n / 2) - c_n⁻¹|
            ≤ (R + 1) * (η / (2 * M_n * (R + 1))) :=
              mul_le_mul (by linarith) hlam1 (abs_nonneg _) (by positivity)
          _ = η / (2 * M_n) := by field_simp [show R + 1 ≠ 0 by positivity, hMn.ne']
      calc |((Real.sin (lam * t / 2) - lam * t / 2) / Real.sinh (lam * c_n / 2)) +
              t * ((lam / 2) / Real.sinh (lam * c_n / 2) - c_n⁻¹)|
          ≤ |(Real.sin (lam * t / 2) - lam * t / 2) / Real.sinh (lam * c_n / 2)| +
            |t * ((lam / 2) / Real.sinh (lam * c_n / 2) - c_n⁻¹)| := abs_add_le _ _
        _ ≤ η / (2 * M_n) + η / (2 * M_n) := add_le_add ha1 ha2
        _ = η / M_n := by ring
    -- `log(1 + x)` is 1-Lipschitz on `[0, ∞)`
    have hlog_lip : |Real.log (1 + u ^ 2) - Real.log (1 + v ^ 2)| ≤ |u ^ 2 - v ^ 2| := by
      have hge1 : ∀ x y : ℝ, 0 ≤ x → x ≤ y → Real.log (1 + y) - Real.log (1 + x) ≤ y - x := fun x y hx hxy => by
        rw [← Real.log_div (by linarith) (by linarith)]
        have h1 : Real.log ((1 + y) / (1 + x)) ≤ (1 + y) / (1 + x) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
        have h2 : (1 + y) / (1 + x) - 1 = (y - x) / (1 + x) := by field_simp [show 1 + x ≠ 0 by linarith]; ring
        rw [h2] at h1
        exact h1.trans (div_le_self (by linarith) (by linarith))
      rcases le_total (u ^ 2) (v ^ 2) with hle | hle
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))),
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hge1 _ _ (sq_nonneg _) hle
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))),
          abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hge1 _ _ (sq_nonneg _) hle
    have hsq_diff : |u ^ 2 - v ^ 2| ≤ η := by
      rw [show u ^ 2 - v ^ 2 = (u + v) * (u - v) by ring, abs_mul]
      have hsum_le : |u + v| ≤ M_n := by
        calc |u + v| ≤ |u| + |v| := abs_add_le _ _
          _ ≤ R / c_n + R / c_n := add_le_add hu_le hv_le
          _ ≤ M_n := by dsimp [M_n]; linarith
      calc |u + v| * |u - v| ≤ M_n * (η / M_n) := mul_le_mul hsum_le huv (abs_nonneg _) hMn.le
        _ = η := mul_div_cancel₀ η hMn.ne'
    exact hlog_lip.trans hsq_diff
  have hfin : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ n ∈ Finset.range N, ∀ t ∈ Icc (-R) R,
      |Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + a) / 2)) ^ 2) -
       Real.log (1 + (t / ((n : ℝ) + a)) ^ 2)| ≤ ε / (2 * ((N : ℝ) + 1)) := by
    rw [eventually_all_finset]
    intro n _
    exact hterm_unif n (ε / (2 * ((N : ℝ) + 1))) (by positivity)
  filter_upwards [self_mem_nhdsWithin, hfin] with lam hlam hlam_fin t ht
  have hlam_pos : 0 < lam := hlam
  have hs_q : Summable (fun n : ℕ =>
      Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + a) / 2)) ^ 2)) :=
    hmaj_sum.of_nonneg_of_le (fun n => (hbound_q lam t hlam_pos ht n).1) (fun n => (hbound_q lam t hlam_pos ht n).2)
  have hs_0 : Summable (fun n : ℕ => Real.log (1 + (t / ((n : ℝ) + a)) ^ 2)) :=
    hmaj_sum.of_nonneg_of_le (fun n => (hbound_0 t ht n).1) (fun n => (hbound_0 t ht n).2)
  rw [← hs_q.sum_add_tsum_nat_add N, ← hs_0.sum_add_tsum_nat_add N]
  have hsplit : (∑ n ∈ Finset.range N, Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + a) / 2)) ^ 2)) +
      (∑' n : ℕ, Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * (((n + N : ℕ) : ℝ) + a) / 2)) ^ 2)) -
      ((∑ n ∈ Finset.range N, Real.log (1 + (t / ((n : ℝ) + a)) ^ 2)) +
        ∑' n : ℕ, Real.log (1 + (t / (((n + N : ℕ) : ℝ) + a)) ^ 2)) =
      (∑ n ∈ Finset.range N,
        (Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + a) / 2)) ^ 2) -
         Real.log (1 + (t / ((n : ℝ) + a)) ^ 2))) +
      ((∑' n : ℕ, Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * (((n + N : ℕ) : ℝ) + a) / 2)) ^ 2)) -
       (∑' n : ℕ, Real.log (1 + (t / (((n + N : ℕ) : ℝ) + a)) ^ 2))) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsplit]
  have hhead_le : |∑ n ∈ Finset.range N,
      (Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + a) / 2)) ^ 2) -
       Real.log (1 + (t / ((n : ℝ) + a)) ^ 2))| ≤ ε / 2 := by
    calc |∑ n ∈ Finset.range N, _|
        ≤ ∑ n ∈ Finset.range N, |Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + a) / 2)) ^ 2) -
           Real.log (1 + (t / ((n : ℝ) + a)) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.range N, (ε / (2 * ((N : ℝ) + 1))) :=
          Finset.sum_le_sum fun n hn => hlam_fin n hn t ht
      _ = (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) := by simp
      _ ≤ ((N : ℝ) + 1) * (ε / (2 * ((N : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]
  have htail_maj : Summable (fun n : ℕ => maj (n + N)) := (summable_nat_add_iff N).mpr hmaj_sum
  have htq_le : (∑' n : ℕ, Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * (((n + N : ℕ) : ℝ) + a) / 2)) ^ 2)) ≤
      ∑' n : ℕ, maj (n + N) :=
    ((summable_nat_add_iff N).mpr hs_q).tsum_le_tsum (fun n => (hbound_q lam t hlam_pos ht (n + N)).2) htail_maj
  have ht0_le : (∑' n : ℕ, Real.log (1 + (t / (((n + N : ℕ) : ℝ) + a)) ^ 2)) ≤
      ∑' n : ℕ, maj (n + N) :=
    ((summable_nat_add_iff N).mpr hs_0).tsum_le_tsum (fun n => (hbound_0 t ht (n + N)).2) htail_maj
  have htq_nn : 0 ≤ ∑' n : ℕ, Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * (((n + N : ℕ) : ℝ) + a) / 2)) ^ 2) :=
    tsum_nonneg fun n => (hbound_q lam t hlam_pos ht (n + N)).1
  have ht0_nn : 0 ≤ ∑' n : ℕ, Real.log (1 + (t / (((n + N : ℕ) : ℝ) + a)) ^ 2) :=
    tsum_nonneg fun n => (hbound_0 t ht (n + N)).1
  have htail_le : |(∑' n : ℕ, Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * (((n + N : ℕ) : ℝ) + a) / 2)) ^ 2)) -
      (∑' n : ℕ, Real.log (1 + (t / (((n + N : ℕ) : ℝ) + a)) ^ 2))| ≤ ε / 2 := by
    rw [abs_le]
    constructor <;> linarith
  exact (abs_add_le _ _).trans (by linarith)

private theorem canonical_q_gamma_mod_sq_two_uniform (R : ℝ) (hR : 0 ≤ R) :
    ∀ ε > 0, ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (-R) R,
      |canonicalQGammaModSq lam 2 t - Complex.normSq (Complex.Gamma (2 + (t : ℂ) * Complex.I))| ≤ ε := by
  have hgamma2 (t : ℝ) :
      Complex.normSq (Complex.Gamma (2 + (t : ℂ) * Complex.I)) =
        Real.exp (-(∑' n : ℕ, Real.log (1 + (t / ((n : ℝ) + 2)) ^ 2))) := by
    have ht0 : Tendsto (fun lam => canonicalQGammaModSq lam 2 t) (𝓝[>] (0 : ℝ))
        (𝓝 (Complex.normSq (Complex.Gamma (2 + (t : ℂ) * Complex.I)))) := by
      have h1 := canonical_q_gamma_mod_sq_tendsto 1 t one_pos le_rfl
      have hsin : Tendsto (fun lam : ℝ => Real.sin (lam * t / 2) / Real.sinh (lam / 2))
          (𝓝[>] (0 : ℝ)) (𝓝 t) := by
        have hs := canonical_sin_slope_tendsto (t / 2)
        have hh : Tendsto (fun x : ℝ => x⁻¹ * Real.sinh (x * (1 / 2))) (𝓝[>] 0) (𝓝 (1 / 2)) := by
          have hd : HasDerivAt (fun x : ℝ => Real.sinh (x * (1 / 2))) (1 / 2) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (1 / 2 : ℝ)).sinh
          simpa only [zero_add, zero_mul, Real.sinh_zero, sub_zero, smul_eq_mul] using
            hd.tendsto_slope_zero_right
        have hd := hs.div hh (by norm_num)
        rw [show t / 2 / (1 / 2) = t by ring] at hd
        refine hd.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with lam hlam
        have hlam0 : lam ≠ 0 := (show 0 < lam from hlam).ne'
        change (lam⁻¹ * Real.sin (lam * (t / 2))) / (lam⁻¹ * Real.sinh (lam * (1 / 2))) = _
        rw [show lam * (t / 2) = lam * t / 2 by ring, show lam * (1 / 2) = lam / 2 by ring,
          mul_div_mul_left _ _ (inv_ne_zero hlam0)]
      have hprod := h1.mul ((tendsto_const_nhds (x := (1 : ℝ))).add (hsin.pow 2))
      have hlim_eq : ‖Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * (1 + t ^ 2) =
          Complex.normSq (Complex.Gamma (2 + (t : ℂ) * Complex.I)) := by
        have hw : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
          intro h0; have := congrArg Complex.re h0; simp at this
        rw [show (2 : ℂ) + (t : ℂ) * Complex.I = (1 + (t : ℂ) * Complex.I) + 1 by ring,
          Complex.Gamma_add_one _ hw, Complex.normSq_mul, Complex.sq_norm, mul_comm]
        congr 1
        simp [Complex.normSq_apply]; ring
      simp only [Complex.ofReal_one] at hprod
      rw [hlim_eq] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      exact (canonical_q_gamma_mod_sq_two_eq lam t hlam).1.symm
    have ht1 : Tendsto (fun lam => canonicalQGammaModSq lam 2 t) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.exp (-(∑' n : ℕ, Real.log (1 + (t / ((n : ℝ) + 2)) ^ 2))))) := by
      have hsum := uniform_q_gamma_mode_sum_tendsto 2 |t| (by norm_num) (abs_nonneg t)
      have hpt : Tendsto (fun lam =>
          ∑' n : ℕ, Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + 2) / 2)) ^ 2))
          (𝓝[>] (0 : ℝ)) (𝓝 (∑' n : ℕ, Real.log (1 + (t / ((n : ℝ) + 2)) ^ 2))) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [hsum (ε / 2) (half_pos hε)] with lam hlam
        rw [Real.dist_eq]
        exact (hlam t ⟨neg_abs_le t, le_abs_self t⟩).trans_lt (half_lt_self hε)
      have hexp := Real.continuous_exp.continuousAt.tendsto.comp hpt.neg
      refine hexp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      exact (canonical_q_gamma_mod_sq_two_exp lam t hlam).symm
    exact tendsto_nhds_unique ht0 ht1
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,
    uniform_q_gamma_mode_sum_tendsto 2 R (by norm_num) hR ε hε] with lam hlam hsum t ht
  rw [canonical_q_gamma_mod_sq_two_exp lam t hlam, hgamma2 t]
  -- `exp (-·)` is 1-Lipschitz on `[0, ∞)`
  let A := ∑' n : ℕ, Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + 2) / 2)) ^ 2)
  let B := ∑' n : ℕ, Real.log (1 + (t / ((n : ℝ) + 2)) ^ 2)
  have hA_nn : 0 ≤ A := tsum_nonneg fun n => Real.log_nonneg (by linarith [sq_nonneg (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + 2) / 2))])
  have hB_nn : 0 ≤ B := tsum_nonneg fun n => Real.log_nonneg (by linarith [sq_nonneg (t / ((n : ℝ) + 2))])
  have hexp_lip : |Real.exp (-A) - Real.exp (-B)| ≤ |A - B| := by
    have hstep : ∀ x y : ℝ, 0 ≤ x → x ≤ y → Real.exp (-x) - Real.exp (-y) ≤ y - x := fun x y hx hxy => by
      have h1 : Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      rw [h1]
      have hle1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
      have hle2 : 1 - Real.exp (-(y - x)) ≤ y - x := by linarith [Real.add_one_le_exp (-(y - x))]
      have hnn2 : 0 ≤ 1 - Real.exp (-(y - x)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      exact (mul_le_of_le_one_left hnn2 hle1).trans hle2
    rcases le_total A B with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hle))),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hstep A B hA_nn hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hle))),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hstep B A hB_nn hle
  exact hexp_lip.trans (hsum t ht)

private theorem canonical_q_edge_density_uniform (U : ℝ) (hU : 0 ≤ U) :
    ∀ ε > 0, ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ v ∈ Icc 0 U,
      |canonicalQEdgeDensity lam v - canonicalEdgeDensity v| ≤ ε := by
  let S_maj : ℝ := ∑' n : ℕ, (2 * U / ((n : ℝ) + 1)) ^ 2
  have hS_sum : Summable (fun n : ℕ => (2 * U / ((n : ℝ) + 1)) ^ 2) := by
    have hbase : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    have h := hbase.comp_injective (fun i j (h : i + 1 = j + 1) => by omega)
    exact (h.mul_left ((2 * U) ^ 2)).congr fun n => by
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  have hS_nn : 0 ≤ S_maj := tsum_nonneg fun _ => sq_nonneg _
  have hinv_gamma (v : ℝ) (hv : v ∈ Icc 0 U) :
      canonicalEdgeDensity v = ((2 * v) ^ 2 / (2 * Real.pi)) *
        Real.exp (∑' n : ℕ, Real.log (1 + (2 * v / ((n : ℝ) + 1)) ^ 2)) := by
    rcases hv.1.eq_or_lt with rfl | hvpos
    · simp [canonicalEdgeDensity]
    · have h1 := canonical_q_edge_density_tendsto v hvpos
      have h2 : Tendsto (fun lam => canonicalQEdgeDensity lam v) (𝓝[>] (0 : ℝ))
          (𝓝 (((2 * v) ^ 2 / (2 * Real.pi)) *
            Real.exp (∑' n : ℕ, Real.log (1 + (2 * v / ((n : ℝ) + 1)) ^ 2)))) := by
        have hden : Tendsto (fun lam : ℝ => lam⁻¹ * (1 - canonicalHeatQ lam)) (𝓝[>] 0) (𝓝 1) := by
          have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
            simpa using (((hasDerivAt_id (0 : ℝ)).neg).exp.const_sub 1)
          simpa only [zero_add, neg_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul,
            canonicalHeatQ] using hd.tendsto_slope_zero_right
        have hnum : Tendsto (fun lam => (2 * Real.sin (lam * v) / (1 - canonicalHeatQ lam)) ^ 2 / (2 * Real.pi))
            (𝓝[>] (0 : ℝ)) (𝓝 ((2 * v) ^ 2 / (2 * Real.pi))) := by
          have h := (((canonical_sin_slope_tendsto v).const_mul 2).div hden one_ne_zero)
          rw [div_one] at h
          have hsq := (h.pow 2).div_const (2 * Real.pi)
          refine hsq.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with lam hlam
          have hlam0 : lam ≠ 0 := (show 0 < lam from hlam).ne'
          change (2 * (lam⁻¹ * Real.sin (lam * v)) / (lam⁻¹ * (1 - canonicalHeatQ lam))) ^ 2 / (2 * Real.pi) = _
          rw [mul_left_comm, mul_div_mul_left _ _ (inv_ne_zero hlam0)]
        have hsum_lim : Tendsto (fun lam =>
            ∑' n : ℕ, Real.log (1 + (Real.sin (lam * (2 * v) / 2) / Real.sinh (lam * ((n : ℝ) + 1) / 2)) ^ 2))
            (𝓝[>] (0 : ℝ)) (𝓝 (∑' n : ℕ, Real.log (1 + (2 * v / ((n : ℝ) + 1)) ^ 2))) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          filter_upwards [uniform_q_gamma_mode_sum_tendsto 1 (2 * U) one_pos (by positivity)
            (ε / 2) (half_pos hε)] with lam hlam
          rw [Real.dist_eq]
          exact (hlam (2 * v) ⟨by linarith [hv.1], by linarith [hv.2]⟩).trans_lt (half_lt_self hε)
        have hprod := hnum.mul (Real.continuous_exp.continuousAt.tendsto.comp hsum_lim)
        refine hprod.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with lam hlam
        change (2 * Real.sin (lam * v) / (1 - canonicalHeatQ lam)) ^ 2 / (2 * Real.pi) *
            Real.exp (∑' n : ℕ, Real.log (1 + (Real.sin (lam * (2 * v) / 2) / Real.sinh (lam * ((n : ℝ) + 1) / 2)) ^ 2)) = _
        unfold canonicalQEdgeDensity
        rw [canonical_q_gamma_mod_sq_one_exp lam (2 * v) hlam, Real.exp_neg]
        field_simp [Real.pi_ne_zero, (Real.exp_pos _).ne']
      exact tendsto_nhds_unique h1 h2
  intro ε hε
  let E_max : ℝ := Real.exp S_maj
  let A_max : ℝ := (4 * U + 1) ^ 2 / (2 * Real.pi) + 1
  have hEmax : 0 < E_max := Real.exp_pos _
  have hAmax : 0 < A_max := by dsimp [A_max]; positivity
  -- Uniform convergence of `f_lam(v) = (2 sin(lam v)/(1 - q))² / (2π)` to `(2v)² / (2π)` on `[0, U]`
  have hf_unif : ∀ η > 0, ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ v ∈ Icc 0 U,
      |(2 * Real.sin (lam * v) / (1 - canonicalHeatQ lam)) ^ 2 / (2 * Real.pi) -
       (2 * v) ^ 2 / (2 * Real.pi)| ≤ η ∧
      |(2 * Real.sin (lam * v) / (1 - canonicalHeatQ lam)) ^ 2 / (2 * Real.pi)| ≤ A_max := by
    intro η hη
    have hq_lim : Tendsto (fun lam : ℝ => lam / (1 - canonicalHeatQ lam)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).neg).exp.const_sub 1)
      have hs : Tendsto (fun x : ℝ => x⁻¹ * (1 - canonicalHeatQ x)) (𝓝[>] 0) (𝓝 1) := by
        simpa only [zero_add, neg_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul,
          canonicalHeatQ] using hd.tendsto_slope_zero_right
      have h := hs.inv₀ one_ne_zero
      rw [inv_one] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      have hlam0 : lam ≠ 0 := (show 0 < lam from hlam).ne'
      have h1q : 0 < 1 - canonicalHeatQ lam := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))
      field_simp [hlam0, h1q.ne']
    have hsmall : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
        lam ≤ 1 ∧
        |lam / (1 - canonicalHeatQ lam) - 1| ≤
          min 1 (η * (2 * Real.pi) / (2 * (6 * U + 1) * (2 * U + 1))) ∧
        lam ^ 2 * U ^ 3 ≤ (3 / 4 : ℝ) * (η * (2 * Real.pi) / (6 * U + 1)) := by
      have h_le1 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam ≤ 1 :=
        Filter.Eventually.mono (nhdsWithin_le_nhds (gt_mem_nhds one_pos)) fun _ h => le_of_lt h
      have h_q : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
          |lam / (1 - canonicalHeatQ lam) - 1| ≤
            min 1 (η * (2 * Real.pi) / (2 * (6 * U + 1) * (2 * U + 1))) := by
        have hpos : 0 < min 1 (η * (2 * Real.pi) / (2 * (6 * U + 1) * (2 * U + 1))) := by positivity
        filter_upwards [hq_lim (Metric.ball_mem_nhds 1 hpos)] with lam hl
        exact le_of_lt (by simpa [Real.dist_eq] using hl)
      have h_l2 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam ^ 2 * U ^ 3 ≤ (3 / 4 : ℝ) * (η * (2 * Real.pi) / (6 * U + 1)) := by
        have hc : Continuous (fun lam : ℝ => lam ^ 2 * U ^ 3) := by fun_prop
        have ht0 : Tendsto (fun lam : ℝ => lam ^ 2 * U ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        filter_upwards [ht0 (gt_mem_nhds (by positivity : 0 < (3 / 4 : ℝ) * (η * (2 * Real.pi) / (6 * U + 1))))] with lam hl
        exact le_of_lt hl
      exact h_le1.and (h_q.and h_l2)
    filter_upwards [self_mem_nhdsWithin, hsmall] with lam hlam ⟨_, hq_err, hl2⟩ v hv
    have hlam_pos : 0 < lam := hlam
    have h1q : 0 < 1 - canonicalHeatQ lam := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam_pos))
    have hratio_le2 : lam / (1 - canonicalHeatQ lam) ≤ 2 := by
      linarith [(abs_le.mp (hq_err.trans (min_le_left _ _))).2]
    let x := 2 * Real.sin (lam * v) / (1 - canonicalHeatQ lam)
    let y := 2 * v
    have hx_le : |x| ≤ 4 * U := by
      dsimp [x]
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos h1q]
      calc 2 * |Real.sin (lam * v)| / (1 - canonicalHeatQ lam)
          ≤ 2 * |lam * v| / (1 - canonicalHeatQ lam) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)) h1q.le
        _ = 2 * v * (lam / (1 - canonicalHeatQ lam)) := by
            rw [abs_mul, abs_of_pos hlam_pos, abs_of_nonneg hv.1]; ring
        _ ≤ 2 * U * 2 := mul_le_mul (by linarith [hv.2]) hratio_le2 (by positivity) (by positivity)
        _ = 4 * U := by ring
    have hxy_sum : |x + y| ≤ 6 * U + 1 := by
      calc |x + y| ≤ |x| + |y| := abs_add_le _ _
        _ ≤ 4 * U + 2 * U := add_le_add hx_le (by dsimp [y]; rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hv.2])
        _ ≤ 6 * U + 1 := by linarith
    have hxy_diff : |x - y| ≤ η * (2 * Real.pi) / (6 * U + 1) := by
      have hsplit : x - y = 2 * ((Real.sin (lam * v) - lam * v) / lam) * (lam / (1 - canonicalHeatQ lam)) +
          2 * v * (lam / (1 - canonicalHeatQ lam) - 1) := by
        dsimp [x, y]; field_simp [hlam_pos.ne', h1q.ne']; ring
      rw [hsplit]
      have hterm1 : |2 * ((Real.sin (lam * v) - lam * v) / lam) * (lam / (1 - canonicalHeatQ lam))| ≤
          (2 / 3 : ℝ) * (lam ^ 2 * U ^ 3) := by
        rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos hlam_pos, abs_of_pos (div_pos hlam_pos h1q)]
        have hsin := abs_sin_sub_self_le (x := lam * v)
        rw [abs_mul, abs_of_pos hlam_pos, abs_of_nonneg hv.1] at hsin
        calc 2 * (|Real.sin (lam * v) - lam * v| / lam) * (lam / (1 - canonicalHeatQ lam))
            ≤ 2 * (((lam * v) ^ 3 / 6) / lam) * 2 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsin hlam_pos.le) (by norm_num))
                hratio_le2 (by positivity) (by have hv0 := hv.1; positivity)
          _ = (2 / 3 : ℝ) * (lam ^ 2 * v ^ 3) := by field_simp [hlam_pos.ne']; ring
          _ ≤ (2 / 3 : ℝ) * (lam ^ 2 * U ^ 3) := by
              have hv3 : v ^ 3 ≤ U ^ 3 := pow_le_pow_left₀ hv.1 hv.2 3
              gcongr
      have hterm2 : |2 * v * (lam / (1 - canonicalHeatQ lam) - 1)| ≤
          η * (2 * Real.pi) / (2 * (6 * U + 1)) := by
        rw [abs_mul, abs_of_nonneg (by linarith [hv.1] : 0 ≤ 2 * v)]
        calc 2 * v * |lam / (1 - canonicalHeatQ lam) - 1|
            ≤ (2 * U + 1) * (η * (2 * Real.pi) / (2 * (6 * U + 1) * (2 * U + 1))) :=
              mul_le_mul (by linarith [hv.2]) (hq_err.trans (min_le_right _ _)) (abs_nonneg _) (by positivity)
          _ = η * (2 * Real.pi) / (2 * (6 * U + 1)) := by
              field_simp [show 2 * U + 1 ≠ 0 by positivity, show 6 * U + 1 ≠ 0 by positivity]
      calc |2 * ((Real.sin (lam * v) - lam * v) / lam) * (lam / (1 - canonicalHeatQ lam)) +
              2 * v * (lam / (1 - canonicalHeatQ lam) - 1)|
          ≤ |2 * ((Real.sin (lam * v) - lam * v) / lam) * (lam / (1 - canonicalHeatQ lam))| +
            |2 * v * (lam / (1 - canonicalHeatQ lam) - 1)| := abs_add_le _ _
        _ ≤ (2 / 3 : ℝ) * (lam ^ 2 * U ^ 3) + η * (2 * Real.pi) / (2 * (6 * U + 1)) :=
            add_le_add hterm1 hterm2
        _ ≤ (1 / 2 : ℝ) * (η * (2 * Real.pi) / (6 * U + 1)) + η * (2 * Real.pi) / (2 * (6 * U + 1)) := by
            linarith [hl2]
        _ = η * (2 * Real.pi) / (6 * U + 1) := by field_simp [show 6 * U + 1 ≠ 0 by positivity]; ring
    refine ⟨?_, ?_⟩
    · rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi),
        show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul]
      calc |x + y| * |x - y| / (2 * Real.pi)
          ≤ (6 * U + 1) * (η * (2 * Real.pi) / (6 * U + 1)) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right (mul_le_mul hxy_sum hxy_diff (abs_nonneg _) (by positivity)) (by positivity)
        _ = η := by field_simp [Real.pi_ne_zero, show 6 * U + 1 ≠ 0 by positivity]
    · rw [abs_of_nonneg (by positivity)]
      calc x ^ 2 / (2 * Real.pi) = |x| ^ 2 / (2 * Real.pi) := by rw [sq_abs]
        _ ≤ (4 * U + 1) ^ 2 / (2 * Real.pi) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2) (by positivity)
        _ ≤ A_max := by dsimp [A_max]; linarith
  -- Fix small-error budget for `f` and `exp(sum)`
  filter_upwards [self_mem_nhdsWithin,
    hf_unif (ε / (2 * E_max)) (by positivity),
    uniform_q_gamma_mode_sum_tendsto 1 (2 * U) one_pos (by positivity)
      (ε / (2 * A_max * E_max)) (by positivity)] with lam hlam hf_b hsum_b v hv
  have hlam_pos : 0 < lam := hlam
  rw [hinv_gamma v hv]
  unfold canonicalQEdgeDensity
  have hgam_eq : (canonicalQGammaModSq lam 1 (2 * v))⁻¹ =
      Real.exp (∑' n : ℕ, Real.log (1 + (Real.sin (lam * (2 * v) / 2) / Real.sinh (lam * ((n : ℝ) + 1) / 2)) ^ 2)) := by
    rw [canonical_q_gamma_mod_sq_one_exp lam (2 * v) hlam_pos, ← Real.exp_neg, neg_neg]
  rw [div_mul_eq_div_div, div_eq_mul_inv _ (canonicalQGammaModSq lam 1 (2 * v)), hgam_eq]
  let A := ∑' n : ℕ, Real.log (1 + (Real.sin (lam * (2 * v) / 2) / Real.sinh (lam * ((n : ℝ) + 1) / 2)) ^ 2)
  let B := ∑' n : ℕ, Real.log (1 + (2 * v / ((n : ℝ) + 1)) ^ 2)
  have hA_le : A ≤ S_maj := by
    have hterm (n : ℕ) :
        Real.log (1 + (Real.sin (lam * (2 * v) / 2) / Real.sinh (lam * ((n : ℝ) + 1) / 2)) ^ 2) ≤
        (2 * U / ((n : ℝ) + 1)) ^ 2 := by
      let z := lam * ((n : ℝ) + 1) / 2
      have hz : 0 < z := by dsimp [z]; positivity
      have hzs : z ≤ Real.sinh z := Real.self_le_sinh_iff.mpr hz.le
      have hs : 0 < Real.sinh z := hz.trans_le hzs
      have hr : |Real.sin (lam * (2 * v) / 2) / Real.sinh z| ≤ 2 * U / ((n : ℝ) + 1) := by
        rw [abs_div, abs_of_pos hs]
        calc |Real.sin (lam * (2 * v) / 2)| / Real.sinh z
            ≤ |lam * (2 * v) / 2| / z :=
              (div_le_div_of_nonneg_right Real.abs_sin_le_abs hs.le).trans
                (div_le_div_of_nonneg_left (abs_nonneg _) hz hzs)
          _ = 2 * v / ((n : ℝ) + 1) := by
              rw [abs_div, abs_mul, abs_of_pos hlam_pos, abs_of_nonneg (by linarith [hv.1] : 0 ≤ 2 * v),
                abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              dsimp [z]; field_simp [hlam_pos.ne', show (n : ℝ) + 1 ≠ 0 by positivity]
          _ ≤ 2 * U / ((n : ℝ) + 1) := div_le_div_of_nonneg_right (by linarith [hv.2]) (by positivity)
      have hsq : (Real.sin (lam * (2 * v) / 2) / Real.sinh z) ^ 2 ≤ (2 * U / ((n : ℝ) + 1)) ^ 2 := by
        rw [← sq_abs (Real.sin (lam * (2 * v) / 2) / Real.sinh z)]
        exact pow_le_pow_left₀ (abs_nonneg _) hr 2
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (Real.sin (lam * (2 * v) / 2) / Real.sinh z) ^ 2)]
    exact (hS_sum.of_nonneg_of_le (fun n => Real.log_nonneg (by linarith [sq_nonneg (Real.sin (lam * (2 * v) / 2) / Real.sinh (lam * ((n : ℝ) + 1) / 2))])) hterm).tsum_le_tsum hterm hS_sum
  have hB_le : B ≤ S_maj := by
    have hterm (n : ℕ) : Real.log (1 + (2 * v / ((n : ℝ) + 1)) ^ 2) ≤ (2 * U / ((n : ℝ) + 1)) ^ 2 := by
      have hv0 := hv.1
      have hsq : (2 * v / ((n : ℝ) + 1)) ^ 2 ≤ (2 * U / ((n : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith [hv.2]) (by positivity)) 2
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (2 * v / ((n : ℝ) + 1)) ^ 2)]
    exact (hS_sum.of_nonneg_of_le (fun n => Real.log_nonneg (by linarith [sq_nonneg (2 * v / ((n : ℝ) + 1))])) hterm).tsum_le_tsum hterm hS_sum
  have hexp_diff : |Real.exp A - Real.exp B| ≤ E_max * |A - B| := by
    have hstep : ∀ x y : ℝ, x ≤ y → y ≤ S_maj → Real.exp y - Real.exp x ≤ E_max * (y - x) := fun x y hxy hy => by
      have h1 : Real.exp y - Real.exp x = Real.exp y * (1 - Real.exp (-(y - x))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      rw [h1]
      have hle1 : Real.exp y ≤ E_max := Real.exp_le_exp.mpr hy
      have hle2 : 1 - Real.exp (-(y - x)) ≤ y - x := by linarith [Real.add_one_le_exp (-(y - x))]
      have hnn2 : 0 ≤ 1 - Real.exp (-(y - x)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      exact mul_le_mul hle1 hle2 hnn2 hEmax.le
    rcases le_total A B with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hstep A B hle hB_le
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hstep B A hle hA_le
  have hAB : |A - B| ≤ ε / (2 * A_max * E_max) :=
    hsum_b (2 * v) ⟨by linarith [hv.1], by linarith [hv.2]⟩
  obtain ⟨hf_err, hf_bound⟩ := hf_b v hv
  let f₁ := (2 * Real.sin (lam * v) / (1 - canonicalHeatQ lam)) ^ 2 / (2 * Real.pi)
  let f₀ := (2 * v) ^ 2 / (2 * Real.pi)
  have hsplit : f₁ * Real.exp A - f₀ * Real.exp B =
      f₁ * (Real.exp A - Real.exp B) + (f₁ - f₀) * Real.exp B := by ring
  change |f₁ * Real.exp A - f₀ * Real.exp B| ≤ ε
  rw [hsplit]
  have ht1 : |f₁ * (Real.exp A - Real.exp B)| ≤ ε / 2 := by
    rw [abs_mul]
    calc |f₁| * |Real.exp A - Real.exp B|
        ≤ A_max * (E_max * (ε / (2 * A_max * E_max))) :=
          mul_le_mul hf_bound (hexp_diff.trans (mul_le_mul_of_nonneg_left hAB hEmax.le)) (abs_nonneg _) hAmax.le
      _ = ε / 2 := by field_simp [hAmax.ne', hEmax.ne']
  have ht2 : |(f₁ - f₀) * Real.exp B| ≤ ε / 2 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |f₁ - f₀| * Real.exp B ≤ (ε / (2 * E_max)) * E_max :=
          mul_le_mul hf_err (Real.exp_le_exp.mpr hB_le) (Real.exp_pos _).le (by positivity)
      _ = ε / 2 := by field_simp [hEmax.ne']
  exact (abs_add_le _ _).trans (by linarith)

set_option maxHeartbeats 800000 in
/-- Order Limit 3a (`λ → 0⁺`, `app_g.tex:221-226`): uniform convergence on compact triangles
`{(u, v) : 0 ≤ v ≤ u ≤ U}` of the exact physical Mehler downward jump-rate density
`bohrMehlerDropRate g Φ Ω lam u v` to the continuum Gamma drop density `sourceDropRate g Φ Ω u (u - v)`. -/
theorem bohr_mehler_drop_rate_uniform_tendsto_gamma
    {g Φ Ω U : ℝ} (hΦ : 0 < Φ) (hΩ : 0 < Ω) (hU : 0 ≤ U) :
    ∀ ε > 0, ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc 0 U, ∀ v ∈ Icc 0 u,
      |bohrMehlerDropRate g Φ Ω lam u v - sourceDropRate g Φ Ω u (u - v)| ≤ ε := by
  -- Smooth interior formula that matches both sides everywhere on `0 ≤ v ≤ u ≤ U`
  let K_lam (lam u v : ℝ) : ℝ :=
    g ^ 2 * ((1 / ((1 + canonicalHeatQ lam) * (1 + canonicalHeatQ lam + canonicalHeatQ lam ^ 2))) *
      canonicalQEdgeDensity lam v *
      canonicalQGammaModSq lam 2 (u + v) *
      canonicalQGammaModSq lam 2 (u - v)) *
      emissionBath Ω (canonicalQEdgeEnergy lam Φ u - canonicalQEdgeEnergy lam Φ v)
  let K_0 (u v : ℝ) : ℝ :=
    g ^ 2 * sourceGammaWeight u v *
      emissionBath Ω (spectralEnergy Φ u - spectralEnergy Φ v)
  have hmatch_lam (lam u v : ℝ) (hlam : 0 < lam) (hu : u ∈ Icc 0 U) (hv : v ∈ Icc 0 u) :
      bohrMehlerDropRate g Φ Ω lam u v = K_lam lam u v := by
    unfold bohrMehlerDropRate
    by_cases h : 0 < v ∧ v < u
    · rw [if_pos h, bohr_mehler_scaled_kernel_exact_qgamma lam u v hlam]
    · rw [if_neg h]
      rcases hv.1.eq_or_lt with rfl | hvpos
      · simp [K_lam, canonicalQEdgeDensity]
      · have hvu : v = u := le_antisymm hv.2 (not_lt.mp (fun hlt => h ⟨hvpos, hlt⟩))
        subst hvu
        simp [K_lam, emissionBath]
  have hmatch_0 (u v : ℝ) (hu : u ∈ Icc 0 U) (hv : v ∈ Icc 0 u) :
      sourceDropRate g Φ Ω u (u - v) = K_0 u v := by
    unfold sourceDropRate
    rw [sub_sub_cancel]
    by_cases h : 0 < u - v ∧ u - v < u
    · rw [if_pos h]
    · rw [if_neg h]
      rcases hv.1.eq_or_lt with rfl | hvpos
      · simp [K_0, sourceGammaWeight]
      · have hvu : v = u := le_antisymm hv.2 (by
          by_contra hlt; push_neg at hlt; exact h ⟨sub_pos.mpr hlt, sub_lt_self u hvpos⟩)
        subst hvu
        simp [K_0, emissionBath]
  -- Bounds on limiting factors over `0 ≤ v ≤ u ≤ U`
  let D_max : ℝ := canonicalEdgeDensity U + 1
  have hDmax : 0 < D_max := by
    dsimp [D_max, canonicalEdgeDensity]
    have : 0 ≤ U * Real.sinh (2 * Real.pi * U) / Real.pi ^ 2 := by
      have hs : 0 ≤ Real.sinh (2 * Real.pi * U) := Real.sinh_nonneg_iff.mpr (by positivity)
      positivity
    linarith
  have hD0_le (v : ℝ) (hv : v ∈ Icc 0 U) : |canonicalEdgeDensity v| ≤ D_max := by
    have hnn : 0 ≤ canonicalEdgeDensity v := by
      unfold canonicalEdgeDensity
      have hv0 := hv.1
      have hs : 0 ≤ Real.sinh (2 * Real.pi * v) := Real.sinh_nonneg_iff.mpr (by positivity)
      positivity
    rw [abs_of_nonneg hnn]
    unfold canonicalEdgeDensity
    have hv0 := hv.1
    have hsh : Real.sinh (2 * Real.pi * v) ≤ Real.sinh (2 * Real.pi * U) :=
      Real.sinh_le_sinh.mpr (by nlinarith [Real.pi_pos, hv.2])
    have hmul : v * Real.sinh (2 * Real.pi * v) ≤ U * Real.sinh (2 * Real.pi * U) :=
      mul_le_mul hv.2 hsh (Real.sinh_nonneg_iff.mpr (by positivity)) hU
    have hdiv : v * Real.sinh (2 * Real.pi * v) / Real.pi ^ 2 ≤
        U * Real.sinh (2 * Real.pi * U) / Real.pi ^ 2 :=
      div_le_div_of_nonneg_right hmul (sq_nonneg _)
    dsimp [D_max, canonicalEdgeDensity]; linarith
  have hG0_le (t : ℝ) : Complex.normSq (Complex.Gamma (2 + (t : ℂ) * Complex.I)) ≤ 1 := by
    have hlim := canonical_q_gamma_mod_sq_two_uniform |t| (abs_nonneg t)
    by_contra hgt; push_neg at hgt
    set δ := Complex.normSq (Complex.Gamma (2 + (t : ℂ) * Complex.I)) - 1
    have hδ : 0 < δ := sub_pos.mpr hgt
    have hboth : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < lam ∧ ∀ s ∈ Icc (-|t|) |t|,
        |canonicalQGammaModSq lam 2 s - Complex.normSq (Complex.Gamma (2 + (s : ℂ) * Complex.I))| ≤ δ / 2 := by
      filter_upwards [self_mem_nhdsWithin, hlim (δ / 2) (half_pos hδ)] with lam hlam hclose
      exact ⟨hlam, hclose⟩
    obtain ⟨lam, hlam, hclose⟩ := hboth.exists
    have hle1 := (canonical_q_gamma_mod_sq_two_eq lam t hlam).2.2
    have hc := (abs_le.mp (hclose t ⟨neg_abs_le t, le_abs_self t⟩)).1
    linarith
  have hbath_le (x : ℝ) : |emissionBath Ω x| ≤ 1 := by
    have hnn : 0 ≤ emissionBath Ω x := by
      unfold emissionBath; exact div_nonneg (le_max_right _ _) (add_nonneg hΩ.le (le_max_right _ _))
    rw [abs_of_nonneg hnn]
    unfold emissionBath
    exact (div_le_one (add_pos_of_pos_of_nonneg hΩ (le_max_right _ _))).mpr (by linarith)
  intro ε hε
  let M_scale : ℝ := (g ^ 2 + 1) * (D_max + 1)
  have hMs : 0 < M_scale := by dsimp [M_scale]; positivity
  let η : ℝ := ε / (6 * M_scale)
  have hη : 0 < η := by dsimp [η]; positivity
  have hc_lim : Tendsto (fun lam : ℝ =>
      1 / ((1 + canonicalHeatQ lam) * (1 + canonicalHeatQ lam + canonicalHeatQ lam ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 6)) := by
    have hq : Tendsto canonicalHeatQ (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      unfold canonicalHeatQ
      have h : Continuous (fun lam : ℝ => Real.exp (-lam)) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun lam => (1 + canonicalHeatQ lam) * (1 + canonicalHeatQ lam + canonicalHeatQ lam ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 6) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hq
      have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).add hq).add (hq.pow 2)
      convert h1.mul h2 using 1; norm_num
    exact (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)
  have h_c : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      |1 / ((1 + canonicalHeatQ lam) * (1 + canonicalHeatQ lam + canonicalHeatQ lam ^ 2)) - 1 / 6| ≤ η := by
    filter_upwards [hc_lim (Metric.ball_mem_nhds _ hη)] with lam hl
    exact le_of_lt (by simpa [Real.dist_eq] using hl)
  have h_E : ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam ^ 2 * U ^ 4 / (24 * Φ * Ω) ≤ η := by
    have hc : Continuous (fun lam : ℝ => lam ^ 2 * U ^ 4 / (24 * Φ * Ω)) := by fun_prop
    have ht0 : Tendsto (fun lam : ℝ => lam ^ 2 * U ^ 4 / (24 * Φ * Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [ht0 (gt_mem_nhds hη)] with lam hl; exact le_of_lt hl
  filter_upwards [self_mem_nhdsWithin, h_c, h_E,
    canonical_q_edge_density_uniform U hU (min 1 η) (by positivity),
    canonical_q_gamma_mod_sq_two_uniform (2 * U) (by positivity) η hη]
    with lam hlam hcb hEb hDb hGb u hu v hv
  have hlam_pos : 0 < lam := hlam
  rw [hmatch_lam lam u v hlam_pos hu hv, hmatch_0 u v hu hv]
  have hvU : v ∈ Icc 0 U := ⟨hv.1, hv.2.trans hu.2⟩
  have huv_add : u + v ∈ Icc (-(2 * U)) (2 * U) := ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hvU.2]⟩
  have huv_sub : u - v ∈ Icc (-(2 * U)) (2 * U) := ⟨by linarith [hu.1, hvU.2], by linarith [hu.2, hv.1]⟩
  let c₁ := 1 / ((1 + canonicalHeatQ lam) * (1 + canonicalHeatQ lam + canonicalHeatQ lam ^ 2))
  let c₀ : ℝ := 1 / 6
  let d₁ := canonicalQEdgeDensity lam v
  let d₀ := canonicalEdgeDensity v
  let g₁a := canonicalQGammaModSq lam 2 (u + v)
  let g₀a := Complex.normSq (Complex.Gamma (2 + ((u + v : ℝ) : ℂ) * Complex.I))
  let g₁b := canonicalQGammaModSq lam 2 (u - v)
  let g₀b := Complex.normSq (Complex.Gamma (2 + ((u - v : ℝ) : ℂ) * Complex.I))
  let b₁ := emissionBath Ω (canonicalQEdgeEnergy lam Φ u - canonicalQEdgeEnergy lam Φ v)
  let b₀ := emissionBath Ω (spectralEnergy Φ u - spectralEnergy Φ v)
  have hd₁_le : |d₁| ≤ D_max + 1 := by
    have h1 := (hDb v hvU).trans (min_le_left _ _)
    have h2 := hD0_le v hvU
    linarith [abs_sub_abs_le_abs_sub d₁ d₀]
  have hg₁a_le : |g₁a| ≤ 1 := by
    have h := canonical_q_gamma_mod_sq_two_eq lam (u + v) hlam_pos
    rw [abs_of_pos h.2.1]; exact h.2.2
  have hg₁b_le : |g₁b| ≤ 1 := by
    have h := canonical_q_gamma_mod_sq_two_eq lam (u - v) hlam_pos
    rw [abs_of_pos h.2.1]; exact h.2.2
  have hg₀a_le : |g₀a| ≤ 1 := by rw [abs_of_nonneg (Complex.normSq_nonneg _)]; exact hG0_le (u + v)
  have hg₀b_le : |g₀b| ≤ 1 := by rw [abs_of_nonneg (Complex.normSq_nonneg _)]; exact hG0_le (u - v)
  have hb_err : |b₁ - b₀| ≤ η := by
    have hE_u : |canonicalQEdgeEnergy lam Φ u - spectralEnergy Φ u| ≤ lam ^ 2 * U ^ 4 / (48 * Φ) := by
      unfold canonicalQEdgeEnergy spectralEnergy
      have hrew : (1 - Real.cos (lam * u)) / (2 * Φ * lam ^ 2) - u ^ 2 / (4 * Φ) =
          (1 - Real.cos (lam * u) - (lam * u) ^ 2 / 2) / (2 * Φ * lam ^ 2) := by
        field_simp [hΦ.ne', hlam_pos.ne']; ring
      rw [hrew, abs_div, abs_of_pos (by positivity : 0 < 2 * Φ * lam ^ 2)]
      calc |1 - Real.cos (lam * u) - (lam * u) ^ 2 / 2| / (2 * Φ * lam ^ 2)
          ≤ ((lam * u) ^ 4 / 24) / (2 * Φ * lam ^ 2) :=
            div_le_div_of_nonneg_right abs_one_sub_cos_sub_half_sq_le (by positivity)
        _ = lam ^ 2 * u ^ 4 / (48 * Φ) := by field_simp [hΦ.ne', hlam_pos.ne']; ring
        _ ≤ lam ^ 2 * U ^ 4 / (48 * Φ) := by
            have hu4 : u ^ 4 ≤ U ^ 4 := pow_le_pow_left₀ hu.1 hu.2 4
            gcongr
    have hE_v : |canonicalQEdgeEnergy lam Φ v - spectralEnergy Φ v| ≤ lam ^ 2 * U ^ 4 / (48 * Φ) := by
      unfold canonicalQEdgeEnergy spectralEnergy
      have hrew : (1 - Real.cos (lam * v)) / (2 * Φ * lam ^ 2) - v ^ 2 / (4 * Φ) =
          (1 - Real.cos (lam * v) - (lam * v) ^ 2 / 2) / (2 * Φ * lam ^ 2) := by
        field_simp [hΦ.ne', hlam_pos.ne']; ring
      rw [hrew, abs_div, abs_of_pos (by positivity : 0 < 2 * Φ * lam ^ 2)]
      calc |1 - Real.cos (lam * v) - (lam * v) ^ 2 / 2| / (2 * Φ * lam ^ 2)
          ≤ ((lam * v) ^ 4 / 24) / (2 * Φ * lam ^ 2) :=
            div_le_div_of_nonneg_right abs_one_sub_cos_sub_half_sq_le (by positivity)
        _ = lam ^ 2 * v ^ 4 / (48 * Φ) := by field_simp [hΦ.ne', hlam_pos.ne']; ring
        _ ≤ lam ^ 2 * U ^ 4 / (48 * Φ) := by
            have hv4 : v ^ 4 ≤ U ^ 4 := pow_le_pow_left₀ hvU.1 hvU.2 4
            gcongr
    refine (emissionBath_lipschitz hΩ _ _).trans ?_
    have hdiff : |(canonicalQEdgeEnergy lam Φ u - canonicalQEdgeEnergy lam Φ v) -
        (spectralEnergy Φ u - spectralEnergy Φ v)| ≤ lam ^ 2 * U ^ 4 / (24 * Φ) := by
      have hrew : (canonicalQEdgeEnergy lam Φ u - canonicalQEdgeEnergy lam Φ v) -
          (spectralEnergy Φ u - spectralEnergy Φ v) =
          (canonicalQEdgeEnergy lam Φ u - spectralEnergy Φ u) -
          (canonicalQEdgeEnergy lam Φ v - spectralEnergy Φ v) := by ring
      rw [hrew]
      have hsub := abs_sub (canonicalQEdgeEnergy lam Φ u - spectralEnergy Φ u)
        (canonicalQEdgeEnergy lam Φ v - spectralEnergy Φ v)
      have hhalf : lam ^ 2 * U ^ 4 / (48 * Φ) + lam ^ 2 * U ^ 4 / (48 * Φ) = lam ^ 2 * U ^ 4 / (24 * Φ) := by ring
      linarith
    calc |(canonicalQEdgeEnergy lam Φ u - canonicalQEdgeEnergy lam Φ v) -
            (spectralEnergy Φ u - spectralEnergy Φ v)| / Ω
        ≤ (lam ^ 2 * U ^ 4 / (24 * Φ)) / Ω := div_le_div_of_nonneg_right hdiff hΩ.le
      _ = lam ^ 2 * U ^ 4 / (24 * Φ * Ω) := by rw [div_div]
      _ ≤ η := hEb
  have hK0_eq : K_0 u v = g ^ 2 * (c₀ * d₀ * g₀a * g₀b) * b₀ := by
    dsimp [K_0, sourceGammaWeight, c₀, d₀, canonicalEdgeDensity, g₀a, g₀b]
    rw [Complex.normSq_mul]; ring
  rw [hK0_eq]
  change |g ^ 2 * (c₁ * d₁ * g₁a * g₁b) * b₁ - g ^ 2 * (c₀ * d₀ * g₀a * g₀b) * b₀| ≤ ε
  have htel : g ^ 2 * (c₁ * d₁ * g₁a * g₁b) * b₁ - g ^ 2 * (c₀ * d₀ * g₀a * g₀b) * b₀ =
      g ^ 2 * (
        (c₁ - c₀) * d₁ * g₁a * g₁b * b₁ +
        c₀ * (d₁ - d₀) * g₁a * g₁b * b₁ +
        c₀ * d₀ * (g₁a - g₀a) * g₁b * b₁ +
        c₀ * d₀ * g₀a * (g₁b - g₀b) * b₁ +
        c₀ * d₀ * g₀a * g₀b * (b₁ - b₀)) := by ring
  rw [htel, abs_mul, abs_of_nonneg (sq_nonneg g)]
  have h5_le (x₁ x₂ x₃ x₄ x₅ A₁ A₂ : ℝ) (h1 : |x₁| ≤ A₁) (h2 : |x₂| ≤ A₂)
      (h3 : |x₃| ≤ 1) (h4 : |x₄| ≤ 1) (h5 : |x₅| ≤ 1) (hA₁ : 0 ≤ A₁) :
      |x₁ * x₂ * x₃ * x₄ * x₅| ≤ A₁ * A₂ := by
    simp only [abs_mul]
    have p1 : |x₁| * |x₂| ≤ A₁ * A₂ := mul_le_mul h1 h2 (abs_nonneg _) hA₁
    have p2 : |x₁| * |x₂| * |x₃| ≤ A₁ * A₂ :=
      (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h3).trans p1
    have p3 : |x₁| * |x₂| * |x₃| * |x₄| ≤ A₁ * A₂ :=
      (mul_le_of_le_one_right (by positivity) h4).trans p2
    exact (mul_le_of_le_one_right (by positivity) h5).trans p3
  have hc0_le : |c₀| ≤ 1 := by dsimp [c₀]; norm_num
  have hd0_le' : |d₀| ≤ D_max + 1 := (hD0_le v hvU).trans (by linarith)
  have hb1_le : |b₁| ≤ 1 := hbath_le _
  have h_t1 : |(c₁ - c₀) * d₁ * g₁a * g₁b * b₁| ≤ (D_max + 1) * η := by
    have h := h5_le (c₁ - c₀) d₁ g₁a g₁b b₁ η (D_max + 1) hcb hd₁_le hg₁a_le hg₁b_le hb1_le hη.le
    linarith
  have h_t2 : |c₀ * (d₁ - d₀) * g₁a * g₁b * b₁| ≤ (D_max + 1) * η := by
    have h := h5_le (d₁ - d₀) c₀ g₁a g₁b b₁ η 1 ((hDb v hvU).trans (min_le_right _ _)) hc0_le hg₁a_le hg₁b_le hb1_le hη.le
    rw [show c₀ * (d₁ - d₀) * g₁a * g₁b * b₁ = (d₁ - d₀) * c₀ * g₁a * g₁b * b₁ by ring]
    nlinarith [hDmax, hη]
  have h_t3 : |c₀ * d₀ * (g₁a - g₀a) * g₁b * b₁| ≤ (D_max + 1) * η := by
    have h := h5_le (g₁a - g₀a) d₀ c₀ g₁b b₁ η (D_max + 1) (hGb (u + v) huv_add) hd0_le' hc0_le hg₁b_le hb1_le hη.le
    rw [show c₀ * d₀ * (g₁a - g₀a) * g₁b * b₁ = (g₁a - g₀a) * d₀ * c₀ * g₁b * b₁ by ring]
    linarith
  have h_t4 : |c₀ * d₀ * g₀a * (g₁b - g₀b) * b₁| ≤ (D_max + 1) * η := by
    have h := h5_le (g₁b - g₀b) d₀ c₀ g₀a b₁ η (D_max + 1) (hGb (u - v) huv_sub) hd0_le' hc0_le hg₀a_le hb1_le hη.le
    rw [show c₀ * d₀ * g₀a * (g₁b - g₀b) * b₁ = (g₁b - g₀b) * d₀ * c₀ * g₀a * b₁ by ring]
    linarith
  have h_t5 : |c₀ * d₀ * g₀a * g₀b * (b₁ - b₀)| ≤ (D_max + 1) * η := by
    have h := h5_le (b₁ - b₀) d₀ c₀ g₀a g₀b η (D_max + 1) hb_err hd0_le' hc0_le hg₀a_le hg₀b_le hη.le
    rw [show c₀ * d₀ * g₀a * g₀b * (b₁ - b₀) = (b₁ - b₀) * d₀ * c₀ * g₀a * g₀b by ring]
    linarith
  have hsum5 : |(c₁ - c₀) * d₁ * g₁a * g₁b * b₁ +
      c₀ * (d₁ - d₀) * g₁a * g₁b * b₁ +
      c₀ * d₀ * (g₁a - g₀a) * g₁b * b₁ +
      c₀ * d₀ * g₀a * (g₁b - g₀b) * b₁ +
      c₀ * d₀ * g₀a * g₀b * (b₁ - b₀)| ≤ 5 * ((D_max + 1) * η) := by
    have ha1 := abs_add_le ((c₁ - c₀) * d₁ * g₁a * g₁b * b₁ + c₀ * (d₁ - d₀) * g₁a * g₁b * b₁ +
      c₀ * d₀ * (g₁a - g₀a) * g₁b * b₁ + c₀ * d₀ * g₀a * (g₁b - g₀b) * b₁)
      (c₀ * d₀ * g₀a * g₀b * (b₁ - b₀))
    have ha2 := abs_add_le ((c₁ - c₀) * d₁ * g₁a * g₁b * b₁ + c₀ * (d₁ - d₀) * g₁a * g₁b * b₁ +
      c₀ * d₀ * (g₁a - g₀a) * g₁b * b₁) (c₀ * d₀ * g₀a * (g₁b - g₀b) * b₁)
    have ha3 := abs_add_le ((c₁ - c₀) * d₁ * g₁a * g₁b * b₁ + c₀ * (d₁ - d₀) * g₁a * g₁b * b₁)
      (c₀ * d₀ * (g₁a - g₀a) * g₁b * b₁)
    have ha4 := abs_add_le ((c₁ - c₀) * d₁ * g₁a * g₁b * b₁) (c₀ * (d₁ - d₀) * g₁a * g₁b * b₁)
    linarith
  calc g ^ 2 * |_| ≤ (g ^ 2 + 1) * (5 * ((D_max + 1) * η)) :=
        mul_le_mul (by linarith) hsum5 (abs_nonneg _) (by positivity)
    _ = 5 * (M_scale * η) := by dsimp [M_scale]; ring
    _ ≤ 6 * (M_scale * η) := by nlinarith [hMs, hη]
    _ = ε := by dsimp [η]; field_simp [hMs.ne']

/-- Order Limit 3a corollary: uniform `L¹` row-kernel convergence on `[0, U]` as `λ → 0⁺`. -/
theorem bohr_mehler_drop_rate_L1_row_tendsto_gamma
    {g Φ Ω U : ℝ} (hΦ : 0 < Φ) (hΩ : 0 < Ω) (hU : 0 ≤ U) :
    ∀ ε > 0, ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc 0 U,
      (∫ v in Ioo 0 u, |bohrMehlerDropRate g Φ Ω lam u v - sourceDropRate g Φ Ω u (u - v)|) ≤ ε := by
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,
    bohr_mehler_drop_rate_uniform_tendsto_gamma (g := g) hΦ hΩ hU (ε / (U + 1)) (by positivity)]
    with lam _ hunif u hu
  have hle : ∀ v ∈ Ioo 0 u,
      |bohrMehlerDropRate g Φ Ω lam u v - sourceDropRate g Φ Ω u (u - v)| ≤ ε / (U + 1) :=
    fun v hv => hunif u hu v ⟨hv.1.le, hv.2.le⟩
  have h1 : (∫ v in Ioo 0 u, |bohrMehlerDropRate g Φ Ω lam u v - sourceDropRate g Φ Ω u (u - v)|) ≤
      ∫ _v in Ioo 0 u, (ε / (U + 1)) := by
    by_cases hint : IntegrableOn
        (fun v => |bohrMehlerDropRate g Φ Ω lam u v - sourceDropRate g Φ Ω u (u - v)|) (Ioo 0 u) volume
    · exact setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioo hle
    · rw [integral_undef hint]
      exact setIntegral_nonneg measurableSet_Ioo fun _ _ => by positivity
  refine h1.trans ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hu.1), sub_zero]
  calc u * (ε / (U + 1)) ≤ (U + 1) * (ε / (U + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith [hu.2]) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- General Banach-algebra Duhamel semigroup perturbation bound for any two bounded generators
`L₁, L₂` in a complete normed `ℝ`-algebra. -/
theorem bohr_banach_algebra_duhamel_bound {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (L₁ L₂ : A) {t C₁ C₂ : ℝ} (ht : 0 ≤ t) (hC₂ : 0 ≤ C₂)
    (h1 : ∀ s ∈ Icc 0 t, ‖NormedSpace.exp (s • L₁)‖ ≤ C₁)
    (h2 : ∀ s ∈ Icc 0 t, ‖NormedSpace.exp (s • L₂)‖ ≤ C₂) :
    ‖NormedSpace.exp (t • L₁) - NormedSpace.exp (t • L₂)‖ ≤ t * C₂ * C₁ * ‖L₁ - L₂‖ := by
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let φ : ℝ → A := fun s => NormedSpace.exp ((t - s) • L₂) * NormedSpace.exp (s • L₁)
  have hφ_deriv (s : ℝ) :
      HasDerivAt φ (NormedSpace.exp ((t - s) • L₂) * (L₁ - L₂) * NormedSpace.exp (s • L₁)) s := by
    have hd1 : HasDerivAt (fun x : ℝ => NormedSpace.exp (x • L₁)) (L₁ * NormedSpace.exp (s • L₁)) s := by
      have hcomm : NormedSpace.exp (s • L₁) * L₁ = L₁ * NormedSpace.exp (s • L₁) :=
        (Commute.exp_right (Commute.smul_right (Commute.refl L₁) s)).symm
      convert hasDerivAt_exp_smul_const L₁ s using 1
      exact hcomm.symm
    have hd2 : HasDerivAt (fun x : ℝ => NormedSpace.exp ((t - x) • L₂))
        (-(NormedSpace.exp ((t - s) • L₂) * L₂)) s := by
      have hlin : HasDerivAt (fun x : ℝ => t - x) (-1) s := by
        simpa using (hasDerivAt_const s t).sub (hasDerivAt_id s)
      have hexp := HasDerivAt.scomp s (hasDerivAt_exp_smul_const L₂ (t - s)) hlin
      convert hexp using 1
      simp [neg_smul]
    have hprod := hd2.mul hd1
    convert hprod using 1
    noncomm_ring
  have hcont : Continuous (fun s : ℝ =>
      NormedSpace.exp ((t - s) • L₂) * (L₁ - L₂) * NormedSpace.exp (s • L₁)) :=
    ((NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)).mul
      continuous_const).mul
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
  have hftc : ∫ s in (0 : ℝ)..t,
      NormedSpace.exp ((t - s) • L₂) * (L₁ - L₂) * NormedSpace.exp (s • L₁) =
      NormedSpace.exp (t • L₁) - NormedSpace.exp (t • L₂) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hφ_deriv s)
      (hcont.intervalIntegrable 0 t)]
    simp [φ]
  rw [← hftc]
  have hbd : ∀ s ∈ Ioc 0 t,
      ‖NormedSpace.exp ((t - s) • L₂) * (L₁ - L₂) * NormedSpace.exp (s • L₁)‖ ≤
        C₂ * C₁ * ‖L₁ - L₂‖ := fun s hs => by
    have hs1 : s ∈ Icc 0 t := ⟨hs.1.le, hs.2⟩
    have hs2 : t - s ∈ Icc 0 t := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
    calc ‖NormedSpace.exp ((t - s) • L₂) * (L₁ - L₂) * NormedSpace.exp (s • L₁)‖
        ≤ ‖NormedSpace.exp ((t - s) • L₂)‖ * ‖L₁ - L₂‖ * ‖NormedSpace.exp (s • L₁)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ C₂ * ‖L₁ - L₂‖ * C₁ :=
          mul_le_mul (mul_le_mul_of_nonneg_right (h2 (t - s) hs2) (norm_nonneg _))
            (h1 s hs1) (norm_nonneg _) (mul_nonneg hC₂ (norm_nonneg _))
      _ = C₂ * C₁ * ‖L₁ - L₂‖ := by ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (C := C₂ * C₁ * ‖L₁ - L₂‖)
    (fun s hs => hbd s (by rwa [Set.uIoc_of_le ht] at hs))
  rw [sub_zero, abs_of_nonneg ht] at hint_le
  exact hint_le.trans_eq (by ring)

local instance clmIsTopologicalRing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsTopologicalRing (E →L[ℝ] E) :=
  NonUnitalSeminormedRing.toIsTopologicalRing

/-- Bounded downward jump generator `L_K : C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ)` associated to any
continuous nonnegative kernel `K : ℝ × ℝ → ℝ` on `[0, U]²`, together with its operator-norm
bound and exact unit-contraction semigroup bound `‖exp (t • L_K)‖ ≤ 1` for all `t ≥ 0`
(proved via the positive-shift trick `L_K = (L_K + M • 1) - M • 1`). -/
theorem bohr_downward_generator_contraction
    {U : ℝ} (hU : 0 ≤ U) (K : ℝ × ℝ → ℝ)
    (hK_cont : ContinuousOn K (Icc 0 U ×ˢ Icc 0 U))
    (hK_nn : ∀ u ∈ Icc 0 U, ∀ v ∈ Icc 0 u, 0 ≤ K (u, v)) :
    ∃ L : C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ),
      (∀ (f : C(Icc 0 U, ℝ)) (u : Icc 0 U),
        (L f) u = ∫ v in (0 : ℝ)..(u : ℝ),
          K ((u : ℝ), v) * (f ⟨max 0 (min U v), ⟨le_max_left _ _, max_le hU (min_le_left _ _)⟩⟩ - f u)) ∧
      (∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • L)‖ ≤ 1) := by
  let clamp (v : ℝ) : Icc 0 U := ⟨max 0 (min U v), ⟨le_max_left _ _, max_le hU (min_le_left _ _)⟩⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  -- K is bounded on the compact square `[0, U]²`
  have hcomp : IsCompact (Icc 0 U ×ˢ Icc 0 U) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K_max, hK_max_nn, hK_max⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Icc 0 U ×ˢ Icc 0 U, |K p| ≤ M := by
    by_cases hne : (Icc 0 U ×ˢ Icc 0 U).Nonempty
    · obtain ⟨p, _, hp⟩ := hcomp.exists_isMaxOn hne hK_cont.abs
      exact ⟨|K p|, abs_nonneg _, fun q hq => hp hq⟩
    · exact ⟨0, le_rfl, fun q hq => False.elim (hne ⟨q, hq⟩)⟩
  have hK_unif : UniformContinuousOn K (Icc 0 U ×ˢ Icc 0 U) :=
    hcomp.uniformContinuousOn_of_continuous hK_cont
  -- Continuity of `u ↦ (L_raw f) u` on `Icc 0 U`
  have hfun_cont (f : C(Icc 0 U, ℝ)) :
      Continuous fun u : Icc 0 U =>
        ∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v) * (f (clamp v) - f u) := by
    rw [Metric.continuous_iff]
    intro u ε hε
    let Mf : ℝ := ‖f‖ + 1
    have hMf : 0 < Mf := by dsimp [Mf]; positivity
    have hF_le (u' : Icc 0 U) (v : ℝ) (hv : v ∈ Icc 0 U) :
        |K ((u' : ℝ), v) * (f (clamp v) - f u')| ≤ K_max * (2 * Mf) := by
      rw [abs_mul]
      have h1 : |K ((u' : ℝ), v)| ≤ K_max := hK_max _ ⟨u'.2, hv⟩
      have h2 : |f (clamp v) - f u'| ≤ 2 * Mf := by
        have ha : |f (clamp v)| ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f _
        have hb : |f u'| ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f _
        dsimp [Mf]; linarith [abs_sub (f (clamp v)) (f u')]
      exact mul_le_mul h1 h2 (abs_nonneg _) hK_max_nn
    -- Uniform continuity of K and continuity of f at u
    obtain ⟨δ₁, hδ₁, hK_δ⟩ := Metric.uniformContinuousOn_iff.mp hK_unif
      (ε / (6 * (U + 1) * Mf)) (by positivity)
    obtain ⟨δ₂, hδ₂, hf_δ⟩ := Metric.continuous_iff.mp f.continuous u
      (ε / (3 * (U + 1) * (K_max + 1))) (by positivity)
    let δ : ℝ := min δ₁ (min δ₂ (ε / (3 * (K_max * (2 * Mf) + 1))))
    refine ⟨δ, by positivity, fun u' hu' => ?_⟩
    have hdu : |(u' : ℝ) - (u : ℝ)| < δ := by simpa [Real.dist_eq, Subtype.dist_eq] using hu'
    have hdu₁ : |(u' : ℝ) - (u : ℝ)| < δ₁ := hdu.trans_le (min_le_left _ _)
    have hdu₂ : dist u' u < δ₂ := hu'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hdu₃ : |(u' : ℝ) - (u : ℝ)| < ε / (3 * (K_max * (2 * Mf) + 1)) :=
      hdu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hint1 : IntervalIntegrable (fun v => K ((u' : ℝ), v) * (f (clamp v) - f u')) volume 0 (u' : ℝ) := by
      apply ContinuousOn.intervalIntegrable
      have hsub : Set.uIcc 0 (u' : ℝ) ⊆ Icc 0 U := by
        rw [Set.uIcc_of_le u'.2.1]; exact fun v hv => ⟨hv.1, hv.2.trans u'.2.2⟩
      refine (hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun v hv => ⟨u'.2, hsub hv⟩)).mul ?_
      exact ((f.continuous.comp hclamp_cont).sub continuous_const).continuousOn
    have hint1u : IntervalIntegrable (fun v => K ((u' : ℝ), v) * (f (clamp v) - f u')) volume 0 (u : ℝ) := by
      apply ContinuousOn.intervalIntegrable
      have hsub : Set.uIcc 0 (u : ℝ) ⊆ Icc 0 U := by
        rw [Set.uIcc_of_le u.2.1]; exact fun v hv => ⟨hv.1, hv.2.trans u.2.2⟩
      refine (hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun v hv => ⟨u'.2, hsub hv⟩)).mul ?_
      exact ((f.continuous.comp hclamp_cont).sub continuous_const).continuousOn
    have hint1_tail : IntervalIntegrable (fun v => K ((u' : ℝ), v) * (f (clamp v) - f u')) volume (u : ℝ) (u' : ℝ) := by
      apply ContinuousOn.intervalIntegrable
      have hsub : Set.uIcc (u : ℝ) (u' : ℝ) ⊆ Icc 0 U :=
        Set.uIcc_subset_Icc u.2 u'.2
      refine (hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun v hv => ⟨u'.2, hsub hv⟩)).mul ?_
      exact ((f.continuous.comp hclamp_cont).sub continuous_const).continuousOn
    have hint0 : IntervalIntegrable (fun v => K ((u : ℝ), v) * (f (clamp v) - f u)) volume 0 (u : ℝ) := by
      apply ContinuousOn.intervalIntegrable
      have hsub : Set.uIcc 0 (u : ℝ) ⊆ Icc 0 U := by
        rw [Set.uIcc_of_le u.2.1]; exact fun v hv => ⟨hv.1, hv.2.trans u.2.2⟩
      refine (hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun v hv => ⟨u.2, hsub hv⟩)).mul ?_
      exact ((f.continuous.comp hclamp_cont).sub continuous_const).continuousOn
    rw [Real.dist_eq]
    have hsplit : (∫ v in (0 : ℝ)..(u' : ℝ), K ((u' : ℝ), v) * (f (clamp v) - f u')) -
        (∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v) * (f (clamp v) - f u)) =
        (∫ v in (u : ℝ)..(u' : ℝ), K ((u' : ℝ), v) * (f (clamp v) - f u')) +
        (∫ v in (0 : ℝ)..(u : ℝ),
          (K ((u' : ℝ), v) * (f (clamp v) - f u') - K ((u : ℝ), v) * (f (clamp v) - f u))) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1u hint1_tail,
        intervalIntegral.integral_sub hint1u hint0]; ring
    rw [hsplit]
    have ht1 : |∫ v in (u : ℝ)..(u' : ℝ), K ((u' : ℝ), v) * (f (clamp v) - f u')| < ε / 3 := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := K_max * (2 * Mf))
        (f := fun v => K ((u' : ℝ), v) * (f (clamp v) - f u'))
        (fun v hv => by
          have hvU : v ∈ Icc 0 U := Set.uIoc_subset_uIcc hv |> Set.uIcc_subset_Icc u.2 u'.2
          rw [Real.norm_eq_abs]; exact hF_le u' v hvU)
      rw [Real.norm_eq_abs] at hbd
      calc |∫ v in (u : ℝ)..(u' : ℝ), K ((u' : ℝ), v) * (f (clamp v) - f u')|
          ≤ K_max * (2 * Mf) * |(u' : ℝ) - (u : ℝ)| := hbd
        _ ≤ (K_max * (2 * Mf) + 1) * |(u' : ℝ) - (u : ℝ)| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (K_max * (2 * Mf) + 1) * (ε / (3 * (K_max * (2 * Mf) + 1))) :=
            mul_lt_mul_of_pos_left hdu₃ (by positivity)
        _ = ε / 3 := by field_simp [show K_max * (2 * Mf) + 1 ≠ 0 by positivity]
    have ht2 : |∫ v in (0 : ℝ)..(u : ℝ),
        (K ((u' : ℝ), v) * (f (clamp v) - f u') - K ((u : ℝ), v) * (f (clamp v) - f u))| < 2 * ε / 3 := by
      have hpt : ∀ v ∈ Set.uIoc 0 (u : ℝ),
          ‖K ((u' : ℝ), v) * (f (clamp v) - f u') - K ((u : ℝ), v) * (f (clamp v) - f u)‖ ≤
            2 * ε / (3 * (U + 1)) := fun v hv => by
        rw [Set.uIoc_of_le u.2.1] at hv
        have hvU : v ∈ Icc 0 U := ⟨hv.1.le, hv.2.trans u.2.2⟩
        rw [Real.norm_eq_abs]
        have hrew : K ((u' : ℝ), v) * (f (clamp v) - f u') - K ((u : ℝ), v) * (f (clamp v) - f u) =
            (K ((u' : ℝ), v) - K ((u : ℝ), v)) * (f (clamp v) - f u') +
            K ((u : ℝ), v) * (f u - f u') := by ring
        rw [hrew]
        have ha1 : |(K ((u' : ℝ), v) - K ((u : ℝ), v)) * (f (clamp v) - f u')| ≤ ε / (3 * (U + 1)) := by
          rw [abs_mul]
          have hd_pair : dist ((u' : ℝ), v) ((u : ℝ), v) < δ₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]; exact hdu₁
          have hKd : |K ((u' : ℝ), v) - K ((u : ℝ), v)| < ε / (6 * (U + 1) * Mf) := by
            simpa [Real.dist_eq] using hK_δ ((u' : ℝ), v) ⟨u'.2, hvU⟩ ((u : ℝ), v) ⟨u.2, hvU⟩ hd_pair
          have hf2 : |f (clamp v) - f u'| ≤ 2 * Mf := by
            have ha := ContinuousMap.norm_coe_le_norm f (clamp v)
            have hb := ContinuousMap.norm_coe_le_norm f u'
            rw [Real.norm_eq_abs] at ha hb
            dsimp [Mf]; linarith [abs_sub (f (clamp v)) (f u')]
          calc |K ((u' : ℝ), v) - K ((u : ℝ), v)| * |f (clamp v) - f u'|
              ≤ (ε / (6 * (U + 1) * Mf)) * (2 * Mf) :=
                mul_le_mul hKd.le hf2 (abs_nonneg _) (by positivity)
            _ = ε / (3 * (U + 1)) := by field_simp [show U + 1 ≠ 0 by positivity, hMf.ne']; ring
        have ha2 : |K ((u : ℝ), v) * (f u - f u')| ≤ ε / (3 * (U + 1)) := by
          rw [abs_mul]
          have hf_diff : |f u - f u'| < ε / (3 * (U + 1) * (K_max + 1)) := by
            rw [abs_sub_comm]; simpa [Real.dist_eq] using hf_δ u' hdu₂
          calc |K ((u : ℝ), v)| * |f u - f u'|
              ≤ (K_max + 1) * (ε / (3 * (U + 1) * (K_max + 1))) :=
                mul_le_mul ((hK_max _ ⟨u.2, hvU⟩).trans (by linarith)) hf_diff.le (abs_nonneg _) (by positivity)
            _ = ε / (3 * (U + 1)) := by
                field_simp [show U + 1 ≠ 0 by positivity, show K_max + 1 ≠ 0 by positivity]
        calc |(K ((u' : ℝ), v) - K ((u : ℝ), v)) * (f (clamp v) - f u') + K ((u : ℝ), v) * (f u - f u')|
            ≤ |(K ((u' : ℝ), v) - K ((u : ℝ), v)) * (f (clamp v) - f u')| +
              |K ((u : ℝ), v) * (f u - f u')| := abs_add_le _ _
          _ ≤ ε / (3 * (U + 1)) + ε / (3 * (U + 1)) := add_le_add ha1 ha2
          _ = 2 * ε / (3 * (U + 1)) := by ring
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg u.2.1] at hbd
      calc |∫ v in (0 : ℝ)..(u : ℝ), _|
          ≤ (2 * ε / (3 * (U + 1))) * (u : ℝ) := hbd
        _ < (2 * ε / (3 * (U + 1))) * (U + 1) :=
            mul_lt_mul_of_pos_left (by linarith [u.2.2]) (by positivity)
        _ = 2 * ε / 3 := by field_simp [show U + 1 ≠ 0 by positivity]
    exact (abs_add_le _ _).trans_lt (by linarith)
  -- Construct L as a ContinuousLinearMap on C(Icc 0 U, ℝ)
  let L_lin : C(Icc 0 U, ℝ) →ₗ[ℝ] C(Icc 0 U, ℝ) :=
    { toFun := fun f => ⟨fun u => ∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v) * (f (clamp v) - f u), hfun_cont f⟩
      map_add' := fun f g => by
        ext u
        change (∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v) * ((f (clamp v) + g (clamp v)) - (f u + g u))) =
          (∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v) * (f (clamp v) - f u)) +
          (∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v) * (g (clamp v) - g u))
        have hsub : Set.uIcc 0 (u : ℝ) ⊆ Icc 0 U := by
          rw [Set.uIcc_of_le u.2.1]; exact fun v hv => ⟨hv.1, hv.2.trans u.2.2⟩
        have hif : IntervalIntegrable (fun v => K ((u : ℝ), v) * (f (clamp v) - f u)) volume 0 (u : ℝ) :=
          ((hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun v hv => ⟨u.2, hsub hv⟩)).mul
            ((f.continuous.comp hclamp_cont).sub continuous_const).continuousOn).intervalIntegrable
        have hig : IntervalIntegrable (fun v => K ((u : ℝ), v) * (g (clamp v) - g u)) volume 0 (u : ℝ) :=
          ((hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun v hv => ⟨u.2, hsub hv⟩)).mul
            ((g.continuous.comp hclamp_cont).sub continuous_const).continuousOn).intervalIntegrable
        rw [← intervalIntegral.integral_add hif hig]
        exact intervalIntegral.integral_congr fun v _ => by ring
      map_smul' := fun c f => by
        ext u
        change (∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v) * (c * f (clamp v) - c * f u)) =
          c * ∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v) * (f (clamp v) - f u)
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun v _ => by ring }
  let M : ℝ := K_max * U
  have hM_nn : 0 ≤ M := mul_nonneg hK_max_nn hU
  have hL_bound (f : C(Icc 0 U, ℝ)) : ‖L_lin f‖ ≤ (2 * M) * ‖f‖ := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro u
    change |∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v) * (f (clamp v) - f u)| ≤ (2 * M) * ‖f‖
    have hpt : ∀ v ∈ Set.uIoc 0 (u : ℝ),
        ‖K ((u : ℝ), v) * (f (clamp v) - f u)‖ ≤ K_max * (2 * ‖f‖) := fun v hv => by
      rw [Set.uIoc_of_le u.2.1] at hv
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |K ((u : ℝ), v)| ≤ K_max := hK_max _ ⟨u.2, ⟨hv.1.le, hv.2.trans u.2.2⟩⟩
      have h2 : |f (clamp v) - f u| ≤ 2 * ‖f‖ := by
        have ha := ContinuousMap.norm_coe_le_norm f (clamp v)
        have hb := ContinuousMap.norm_coe_le_norm f u
        rw [Real.norm_eq_abs] at ha hb
        linarith [abs_sub (f (clamp v)) (f u)]
      exact mul_le_mul h1 h2 (abs_nonneg _) hK_max_nn
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg u.2.1] at hbd
    calc |∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v) * (f (clamp v) - f u)|
        ≤ K_max * (2 * ‖f‖) * (u : ℝ) := hbd
      _ ≤ K_max * (2 * ‖f‖) * U := mul_le_mul_of_nonneg_left u.2.2 (by positivity)
      _ = (2 * M) * ‖f‖ := by dsimp [M]; ring
  let L : C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ) := L_lin.mkContinuous (2 * M) hL_bound
  refine ⟨L, fun _ _ => rfl, ?_⟩
  -- Positive-shift contraction: `P = L + M • 1` satisfies `‖P‖ ≤ M`, so `‖exp (t • L)‖ ≤ 1`!
  let P : C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ) := L + M • ContinuousLinearMap.id ℝ _
  have hP_norm : ‖P‖ ≤ M := by
    apply ContinuousLinearMap.opNorm_le_bound _ hM_nn
    intro f
    rw [ContinuousMap.norm_le _ (mul_nonneg hM_nn (norm_nonneg f))]
    intro u
    have hsub : Set.uIcc 0 (u : ℝ) ⊆ Icc 0 U := by
      rw [Set.uIcc_of_le u.2.1]; exact fun v hv => ⟨hv.1, hv.2.trans u.2.2⟩
    have hK_int : IntervalIntegrable (fun v => K ((u : ℝ), v)) volume 0 (u : ℝ) :=
      (hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun v hv => ⟨u.2, hsub hv⟩)).intervalIntegrable
    have hKf_int : IntervalIntegrable (fun v => K ((u : ℝ), v) * f (clamp v)) volume 0 (u : ℝ) :=
      ((hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun v hv => ⟨u.2, hsub hv⟩)).mul (f.continuous.comp hclamp_cont).continuousOn).intervalIntegrable
    have hKu_int : IntervalIntegrable (fun v => K ((u : ℝ), v) * f u) volume 0 (u : ℝ) :=
      hK_int.mul_const (f u)
    have hP_eval : (P f) u = (∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v) * f (clamp v)) +
        (M - ∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v)) * f u := by
      change (∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v) * (f (clamp v) - f u)) + M * f u = _
      have hrew : (∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v) * (f (clamp v) - f u)) =
          (∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v) * f (clamp v)) -
          (∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v)) * f u := by
        rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub hKf_int hKu_int]
        exact intervalIntegral.integral_congr fun v _ => by ring
      rw [hrew]; ring
    have hI_le : (∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v)) ≤ M := by
      have h1 : (∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v)) ≤ ∫ _v in (0 : ℝ)..(u : ℝ), K_max :=
        intervalIntegral.integral_mono_on u.2.1 hK_int (continuous_const.intervalIntegrable 0 (u : ℝ))
          fun v hv => (le_abs_self _).trans (hK_max _ ⟨u.2, ⟨hv.1, hv.2.trans u.2.2⟩⟩)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_right u.2.2 hK_max_nn).trans_eq (mul_comm U K_max))
    have h1_le : |∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v) * f (clamp v)| ≤
        (∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v)) * ‖f‖ := by
      have h2 := intervalIntegral.norm_integral_le_integral_norm
        (μ := volume) (f := fun v => K ((u : ℝ), v) * f (clamp v)) u.2.1
      rw [Real.norm_eq_abs] at h2
      refine h2.trans ?_
      rw [← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_mono_on u.2.1 hKf_int.norm (hK_int.mul_const ‖f‖)
      intro v hv
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn (u : ℝ) u.2 v hv)]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f (clamp v))
        (hK_nn (u : ℝ) u.2 v hv)
    have h2_le : |(M - ∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v)) * f u| ≤
        (M - ∫ v in (0 : ℝ)..(u : ℝ), K ((u : ℝ), v)) * ‖f‖ := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hI_le)]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f u)
        (sub_nonneg.mpr hI_le)
    change |(P f) u| ≤ M * ‖f‖
    rw [hP_eval]
    exact (abs_add_le _ _).trans (by linarith)
  intro t ht
  letI : NormedAlgebra ℚ (C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ)) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hL_eq : t • L = t • P + (-(t * M)) • (1 : C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ)) := by
    ext f u
    simp only [P, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.one_apply, ContinuousMap.coe_add,
      ContinuousMap.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hcomm : Commute (t • P) ((-(t * M)) • (1 : C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ))) := by
    unfold Commute SemiconjBy
    ext f u
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, map_smul, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hL_eq, NormedSpace.exp_add_of_commute (𝔸 := C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ)) hcomm]
  have hexp_scalar : NormedSpace.exp ((-(t * M)) • (1 : C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ))) =
      Real.exp (-(t * M)) • (1 : C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ)) := by
    let alg : ℝ →ₐ[ℝ] (C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ)) := Algebra.ofId ℝ _
    have hcont : Continuous alg := by
      have : (alg : ℝ → C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ)) = fun r => r • 1 := by
        ext r f u; simp [alg, Algebra.algebraMap_eq_smul_one]
      rw [this]; fun_prop
    have hm := NormedSpace.map_exp alg hcont (-(t * M))
    rw [← Real.exp_eq_exp_ℝ] at hm
    have h1 : alg (-(t * M)) = (-(t * M)) • (1 : C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ)) :=
      Algebra.algebraMap_eq_smul_one (-(t * M))
    have h2 : alg (Real.exp (-(t * M))) = Real.exp (-(t * M)) • (1 : C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ)) :=
      Algebra.algebraMap_eq_smul_one (Real.exp (-(t * M)))
    rw [h1, h2] at hm
    exact hm.symm
  have hsmul_mul : NormedSpace.exp (t • P) * (Real.exp (-(t * M)) • (1 : C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ))) =
      Real.exp (-(t * M)) • NormedSpace.exp (t • P) := by
    ext f u
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, map_smul, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hsmul_norm (c : ℝ) (T : C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ)) : ‖c • T‖ ≤ |c| * ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
    change ‖c • T f‖ ≤ |c| * ‖T‖ * ‖f‖
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (T.le_opNorm f) (abs_nonneg c)
  rw [hexp_scalar, hsmul_mul]
  have hexp_norm : ‖NormedSpace.exp (t • P)‖ ≤ Real.exp ‖t • P‖ := by
    rw [congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ))) (t • P),
      Real.exp_eq_exp_ℝ, congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := ℝ)) ‖t • P‖]
    have hsum1 := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (t • P)
    have hsum2 : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ‖t • P‖ ^ n) :=
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) ‖t • P‖).congr fun n => by
        rw [Real.norm_of_nonneg (by rw [smul_eq_mul]; positivity)]
    refine (norm_tsum_le_tsum_norm hsum1).trans (Summable.tsum_le_tsum (fun n => ?_) hsum1 hsum2)
    refine (hsmul_norm ((n.factorial : ℝ)⁻¹) ((t • P) ^ n)).trans ?_
    rw [abs_of_nonneg (by positivity), smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases n with _ | n
    · rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by simp
    · exact norm_pow_le' (t • P) (Nat.succ_pos n)
  calc ‖Real.exp (-(t * M)) • NormedSpace.exp (t • P)‖
      ≤ Real.exp (-(t * M)) * ‖NormedSpace.exp (t • P)‖ := by
        simpa [abs_of_pos (Real.exp_pos _)] using
          hsmul_norm (Real.exp (-(t * M))) (NormedSpace.exp (t • P))
    _ ≤ Real.exp (-(t * M)) * Real.exp ‖t • P‖ :=
        mul_le_mul_of_nonneg_left hexp_norm (Real.exp_pos _).le
    _ ≤ Real.exp (-(t * M)) * Real.exp (t * M) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        exact (hsmul_norm t P).trans (by
          rw [abs_of_nonneg ht]; exact mul_le_mul_of_nonneg_left hP_norm ht)
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Order Limit 3b (`λ → 0⁺`, `app_g.tex:221-228`): on any compact spectral interval `[0, U]`
and finite horizon `[0, T]`, the physical Mehler downward jump generator `L_lam` converges in
operator norm on `C[0, U]` to the continuum Gamma generator `L_0`, its contraction semigroup
`exp (t • L_lam)` converges uniformly on `t ∈ [0, T]` to `exp (t • L_0)` by Duhamel's formula,
and at every `u ∈ (0, U]` the limiting drop kernel pushes forward to the exact finite-energy
emitted-frequency law `emittedFrequencyRate g Φ Ω u ω` (`emission_frequency_pushforward`). -/
theorem bohr_mehler_to_gamma_semigroup_convergence_and_frequency_return
    {g Φ Ω U T : ℝ} (hΦ : 0 < Φ) (hΩ : 0 < Ω) (hU : 0 ≤ U) (hT : 0 ≤ T) :
    ∃ (L_0 : C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ))
      (L_lam : ℝ → C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ)),
      (∀ (f : C(Icc 0 U, ℝ)) (u : Icc 0 U),
        (L_0 f) u = ∫ v in (0 : ℝ)..(u : ℝ),
          (g ^ 2 * sourceGammaWeight (u : ℝ) v *
            emissionBath Ω (spectralEnergy Φ (u : ℝ) - spectralEnergy Φ v)) *
          (f ⟨max 0 (min U v), ⟨le_max_left _ _, max_le hU (min_le_left _ _)⟩⟩ - f u)) ∧
      (∀ lam > 0, ∀ (f : C(Icc 0 U, ℝ)) (u : Icc 0 U),
        (L_lam lam f) u = ∫ v in (0 : ℝ)..(u : ℝ),
          (g ^ 2 * bohrMehlerScaledKernel lam (u : ℝ) v *
            emissionBath Ω (canonicalQEdgeEnergy lam Φ (u : ℝ) - canonicalQEdgeEnergy lam Φ v)) *
          (f ⟨max 0 (min U v), ⟨le_max_left _ _, max_le hU (min_le_left _ _)⟩⟩ - f u)) ∧
      Tendsto (fun lam => ‖L_lam lam - L_0‖) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (∀ ε > 0, ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T,
        ‖NormedSpace.exp (t • L_lam lam) - NormedSpace.exp (t • L_0)‖ ≤ ε) ∧
      (∀ u ∈ Ioc 0 U, ∀ test : ℝ → ℝ,
        (∫ ω in Ioo 0 (spectralEnergy Φ u), test ω * emittedFrequencyRate g Φ Ω u ω) =
          ∫ x in Ioo 0 u, test (recoilFrequency Φ u x) * sourceDropRate g Φ Ω u x) := by
  let K_0 (p : ℝ × ℝ) : ℝ :=
    g ^ 2 * sourceGammaWeight p.1 p.2 *
      emissionBath Ω (spectralEnergy Φ p.1 - spectralEnergy Φ p.2)
  have hK0_cont : ContinuousOn K_0 (Icc 0 U ×ˢ Icc 0 U) := by
    have hG_cont : Continuous (fun z : ℝ => Complex.normSq (Complex.Gamma (2 + (z : ℂ) * Complex.I))) := by
      have hdiff (z : ℝ) : ContinuousAt (fun x : ℝ => Complex.Gamma (2 + (x : ℂ) * Complex.I)) z := by
        have harg : (2 : ℂ) + (z : ℂ) * Complex.I ∉ {w : ℂ | ∃ n : ℕ, w = -(n : ℂ)} := by
          rintro ⟨n, hn⟩
          have hre := congrArg Complex.re hn
          simp at hre
          linarith [Nat.cast_nonneg (α := ℝ) n]
        have hG_at : ContinuousAt Complex.Gamma ((2 : ℂ) + (z : ℂ) * Complex.I) :=
          (Complex.differentiableAt_Gamma _ (fun n hn => harg ⟨n, hn⟩)).continuousAt
        have hlin : ContinuousAt (fun x : ℝ => (2 : ℂ) + (x : ℂ) * Complex.I) z := by fun_prop
        exact hG_at.comp_of_eq hlin rfl
      exact Complex.continuous_normSq.comp (continuous_iff_continuousAt.mpr hdiff)
    have hK0_all : Continuous K_0 := by
      unfold K_0 sourceGammaWeight emissionBath spectralEnergy
      have h1 : Continuous (fun p : ℝ × ℝ => Complex.normSq (Complex.Gamma (2 + ((p.1 + p.2 : ℝ) : ℂ) * Complex.I) *
          Complex.Gamma (2 + ((p.1 - p.2 : ℝ) : ℂ) * Complex.I))) := by
        simp_rw [Complex.normSq_mul]
        exact (hG_cont.comp (continuous_fst.add continuous_snd)).mul
          (hG_cont.comp (continuous_fst.sub continuous_snd))
      have hbath_c : Continuous (fun w : ℝ => max w 0 / (Ω + max w 0)) :=
        (continuous_id.max continuous_const).div
          (continuous_const.add (continuous_id.max continuous_const))
          (fun w => (add_pos_of_pos_of_nonneg hΩ (le_max_right w 0)).ne')
      exact ((continuous_const.mul
        (((continuous_snd.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_snd))).div_const _).mul h1
          |>.div_const 6)).mul
        (hbath_c.comp (((continuous_fst.pow 2).div_const _).sub ((continuous_snd.pow 2).div_const _))))
    exact hK0_all.continuousOn
  have hK0_nn : ∀ u ∈ Icc 0 U, ∀ v ∈ Icc 0 u, 0 ≤ K_0 (u, v) := fun u hu v hv => by
    unfold K_0 sourceGammaWeight emissionBath
    have hs : 0 ≤ Real.sinh (2 * Real.pi * v) := Real.sinh_nonneg_iff.mpr (by positivity [hv.1])
    have hv0 := hv.1
    have hns := Complex.normSq_nonneg (Complex.Gamma (2 + ((u + v : ℝ) : ℂ) * Complex.I) *
      Complex.Gamma (2 + ((u - v : ℝ) : ℂ) * Complex.I))
    have hb : 0 ≤ max (spectralEnergy Φ u - spectralEnergy Φ v) 0 /
        (Ω + max (spectralEnergy Φ u - spectralEnergy Φ v) 0) :=
      div_nonneg (le_max_right _ _) (add_nonneg hΩ.le (le_max_right _ _))
    positivity
  obtain ⟨L_0, hL0_eq, hL0_contr⟩ := bohr_downward_generator_contraction hU K_0 hK0_cont hK0_nn
  -- For each lam > 0, build `L_lam lam` from the continuous nonnegative kernel `K_lam lam`
  let K_lam (lam : ℝ) (p : ℝ × ℝ) : ℝ :=
    g ^ 2 * bohrMehlerScaledKernel lam p.1 p.2 *
      emissionBath Ω (canonicalQEdgeEnergy lam Φ p.1 - canonicalQEdgeEnergy lam Φ p.2)
  have hKlam_cont (lam : ℝ) (hlam : 0 < lam) : ContinuousOn (K_lam lam) (Icc 0 U ×ˢ Icc 0 U) := by
    have ha_pos : 0 < bohrRawRadius lam :=
      div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))))
    have h0_unit : |(0 : ℝ) / bohrRawRadius lam| ≤ 1 := by simp
    have hrat_cont := bohr_mehler_ratio_continuousOn hlam h0_unit h0_unit
    have hkern_eq (x y : ℝ) (hx : |x / bohrRawRadius lam| ≤ 1) (hy : |y / bohrRawRadius lam| ≤ 1) :
        bohrMehlerKernel lam x y = bohrMehlerKernel lam 0 0 * (bohrMehlerRatio lam x y 0 0) ^ 2 := by
      unfold bohrMehlerRatio
      have hp0 := bohr_mehler_kernel_pos hlam h0_unit h0_unit
      have hpxy := bohr_mehler_kernel_pos hlam hx hy
      rw [Real.sq_sqrt (div_nonneg hpxy.le hp0.le), mul_div_cancel₀ _ hp0.ne']
    have hK_prod_cont : Continuous (fun p : ℝ × ℝ =>
        bohrMehlerKernel lam (bohrRawRadius lam * Real.cos (lam * p.1))
          (bohrRawRadius lam * Real.cos (lam * p.2))) := by
      have hmap : Continuous (fun p : ℝ × ℝ =>
          (bohrRawRadius lam * Real.cos (lam * p.1), bohrRawRadius lam * Real.cos (lam * p.2))) := by
        fun_prop
      have hmem : ∀ p : ℝ × ℝ,
          (bohrRawRadius lam * Real.cos (lam * p.1), bohrRawRadius lam * Real.cos (lam * p.2)) ∈
          Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun p => by
        refine ⟨?_, ?_⟩ <;> constructor <;> nlinarith [Real.neg_one_le_cos (lam * p.1), Real.cos_le_one (lam * p.1),
          Real.neg_one_le_cos (lam * p.2), Real.cos_le_one (lam * p.2)]
      have hc1 : Continuous (fun p : ℝ × ℝ => bohrMehlerKernel lam 0 0 *
          (bohrMehlerRatio lam (bohrRawRadius lam * Real.cos (lam * p.1))
            (bohrRawRadius lam * Real.cos (lam * p.2)) 0 0) ^ 2) :=
        continuous_const.mul ((hrat_cont.comp_continuous hmap hmem).pow 2)
      refine hc1.congr fun p => (hkern_eq _ _ ?_ ?_).symm
      · rw [mul_div_cancel_left₀ _ ha_pos.ne']; exact Real.abs_cos_le_one _
      · rw [mul_div_cancel_left₀ _ ha_pos.ne']; exact Real.abs_cos_le_one _
    -- `canonicalQEdgeProbabilityDensity lam v` is continuous via `bohr_mehler_scaled_kernel_exact_qgamma`?
    -- Directly: `canonicalQEdgeProbabilityDensity lam v = (lam * poch / (2π)) * ∏' n, canonicalQFactorModSq lam 0 (2v) n`
    -- Even easier: `canonicalQEdgeDensity lam v = (2 sin(lam v)/(1-q))² / (2π) * exp(∑' n, log(1 + (sin(lam v)/sinh(lam(n+1)/2))²))`
    -- which is continuous on `[0, U]` by Weierstrass M-test!
    have hsum_cont (a_p : ℝ) (ha_p : 0 < a_p) :
        ContinuousOn (fun t : ℝ => ∑' n : ℕ, Real.log (1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + a_p) / 2)) ^ 2))
          (Icc (-(2 * U)) (2 * U)) := by
      let maj (n : ℕ) : ℝ := (2 * U / ((n : ℝ) + a_p)) ^ 2
      have hmaj_sum : Summable maj := by
        let c := min 1 a_p
        have hc : 0 < c := lt_min one_pos ha_p
        have hs : Summable (fun n : ℕ => (2 * U / c) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2)) := by
          have hbase : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
            Real.summable_one_div_nat_pow.mpr (by decide)
          have h := hbase.comp_injective (fun i j (h : i + 1 = j + 1) => by omega)
          simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using h.mul_left ((2 * U / c) ^ 2)
        refine hs.of_nonneg_of_le (fun _ => sq_nonneg _) fun n => ?_
        have hden : c * ((n : ℝ) + 1) ≤ (n : ℝ) + a_p := by
          rw [mul_add, mul_one]
          exact add_le_add (by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) a_p) (Nat.cast_nonneg n)) (min_le_right _ _)
        calc (2 * U / ((n : ℝ) + a_p)) ^ 2 ≤ (2 * U / (c * ((n : ℝ) + 1))) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by positivity) (by positivity) hden) 2
          _ = (2 * U / c) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
              field_simp [hc.ne', show (n : ℝ) + 1 ≠ 0 by positivity]
      refine continuousOn_tsum (fun n => ?_) hmaj_sum (fun n t ht => ?_)
      · have hsh : Real.sinh (lam * ((n : ℝ) + a_p) / 2) ≠ 0 :=
          (Real.sinh_pos_iff.mpr (by positivity)).ne'
        have hpos (t : ℝ) : 1 + (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + a_p) / 2)) ^ 2 ≠ 0 := by
          positivity
        exact (Continuous.log (by fun_prop) hpos).continuousOn
      · rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith [sq_nonneg (Real.sin (lam * t / 2) / Real.sinh (lam * ((n : ℝ) + a_p) / 2))]))]
        let z := lam * ((n : ℝ) + a_p) / 2
        have hz : 0 < z := by dsimp [z]; positivity
        have hzs : z ≤ Real.sinh z := Real.self_le_sinh_iff.mpr hz.le
        have hs : 0 < Real.sinh z := hz.trans_le hzs
        have hr : |Real.sin (lam * t / 2) / Real.sinh z| ≤ 2 * U / ((n : ℝ) + a_p) := by
          rw [abs_div, abs_of_pos hs]
          calc |Real.sin (lam * t / 2)| / Real.sinh z
              ≤ |lam * t / 2| / z :=
                (div_le_div_of_nonneg_right Real.abs_sin_le_abs hs.le).trans
                  (div_le_div_of_nonneg_left (abs_nonneg _) hz hzs)
            _ = |t| / ((n : ℝ) + a_p) := by
                rw [abs_div, abs_mul, abs_of_pos hlam, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                dsimp [z]; field_simp [hlam.ne', show (n : ℝ) + a_p ≠ 0 by positivity]
            _ ≤ 2 * U / ((n : ℝ) + a_p) := div_le_div_of_nonneg_right (abs_le.mpr ht) (by positivity)
        have hsq : (Real.sin (lam * t / 2) / Real.sinh z) ^ 2 ≤ maj n := by
          rw [← sq_abs (Real.sin (lam * t / 2) / Real.sinh z)]
          exact pow_le_pow_left₀ (abs_nonneg _) hr 2
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (Real.sin (lam * t / 2) / Real.sinh z) ^ 2)]
    have hscaled_cont : ContinuousOn (fun p : ℝ × ℝ => bohrMehlerScaledKernel lam p.1 p.2)
        (Icc 0 U ×ˢ Icc 0 U) := by
      have h_eq : ∀ p ∈ Icc 0 U ×ˢ Icc 0 U, bohrMehlerScaledKernel lam p.1 p.2 =
          (1 / ((1 + canonicalHeatQ lam) * (1 + canonicalHeatQ lam + canonicalHeatQ lam ^ 2))) *
          ((2 * Real.sin (lam * p.2) / (1 - canonicalHeatQ lam)) ^ 2 / (2 * Real.pi) *
            Real.exp (∑' n : ℕ, Real.log (1 + (Real.sin (lam * (2 * p.2) / 2) / Real.sinh (lam * ((n : ℝ) + 1) / 2)) ^ 2))) *
          Real.exp (-(∑' n : ℕ, Real.log (1 + (Real.sin (lam * (p.1 + p.2) / 2) / Real.sinh (lam * ((n : ℝ) + 2) / 2)) ^ 2))) *
          Real.exp (-(∑' n : ℕ, Real.log (1 + (Real.sin (lam * (p.1 - p.2) / 2) / Real.sinh (lam * ((n : ℝ) + 2) / 2)) ^ 2))) := by
        intro p _
        rw [bohr_mehler_scaled_kernel_exact_qgamma lam p.1 p.2 hlam]
        unfold canonicalQEdgeDensity
        rw [canonical_q_gamma_mod_sq_one_exp lam (2 * p.2) hlam,
          canonical_q_gamma_mod_sq_two_exp lam (p.1 + p.2) hlam,
          canonical_q_gamma_mod_sq_two_exp lam (p.1 - p.2) hlam,
          Real.exp_neg]
        field_simp [Real.pi_ne_zero, (Real.exp_pos _).ne']
      refine ContinuousOn.congr ?_ h_eq
      have h1 : ContinuousOn (fun p : ℝ × ℝ => Real.exp (∑' n : ℕ,
          Real.log (1 + (Real.sin (lam * (2 * p.2) / 2) / Real.sinh (lam * ((n : ℝ) + 1) / 2)) ^ 2)))
          (Icc 0 U ×ˢ Icc 0 U) :=
        Real.continuous_exp.comp_continuousOn ((hsum_cont 1 one_pos).comp
          (continuous_const.mul continuous_snd).continuousOn
          fun p hp => ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)
      have h2 : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-(∑' n : ℕ,
          Real.log (1 + (Real.sin (lam * (p.1 + p.2) / 2) / Real.sinh (lam * ((n : ℝ) + 2) / 2)) ^ 2))))
          (Icc 0 U ×ˢ Icc 0 U) :=
        Real.continuous_exp.comp_continuousOn (((hsum_cont 2 (by norm_num)).comp
          (continuous_fst.add continuous_snd).continuousOn
          fun p hp => ⟨by change -(2 * U) ≤ p.1 + p.2; linarith [hp.1.1, hp.2.1],
            by change p.1 + p.2 ≤ 2 * U; linarith [hp.1.2, hp.2.2]⟩).neg)
      have h3 : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-(∑' n : ℕ,
          Real.log (1 + (Real.sin (lam * (p.1 - p.2) / 2) / Real.sinh (lam * ((n : ℝ) + 2) / 2)) ^ 2))))
          (Icc 0 U ×ˢ Icc 0 U) :=
        Real.continuous_exp.comp_continuousOn (((hsum_cont 2 (by norm_num)).comp
          (continuous_fst.sub continuous_snd).continuousOn
          fun p hp => ⟨by change -(2 * U) ≤ p.1 - p.2; linarith [hp.1.1, hp.2.2],
            by change p.1 - p.2 ≤ 2 * U; linarith [hp.1.2, hp.2.1]⟩).neg)
      have hsin_c : ContinuousOn (fun p : ℝ × ℝ =>
          (2 * Real.sin (lam * p.2) / (1 - canonicalHeatQ lam)) ^ 2 / (2 * Real.pi))
          (Icc 0 U ×ˢ Icc 0 U) := by fun_prop
      exact (((continuousOn_const.mul (hsin_c.mul h1)).mul h2).mul h3)
    have hbath_c : Continuous (fun p : ℝ × ℝ =>
        emissionBath Ω (canonicalQEdgeEnergy lam Φ p.1 - canonicalQEdgeEnergy lam Φ p.2)) := by
      unfold emissionBath canonicalQEdgeEnergy
      have hc : Continuous (fun w : ℝ => max w 0 / (Ω + max w 0)) :=
        (continuous_id.max continuous_const).div
          (continuous_const.add (continuous_id.max continuous_const))
          (fun w => (add_pos_of_pos_of_nonneg hΩ (le_max_right w 0)).ne')
      exact hc.comp (by fun_prop)
    exact (continuousOn_const.mul hscaled_cont).mul hbath_c.continuousOn
  have hKlam_nn (lam : ℝ) (hlam : 0 < lam) : ∀ u ∈ Icc 0 U, ∀ v ∈ Icc 0 u, 0 ≤ K_lam lam (u, v) := by
    intro u _ v _
    dsimp [K_lam]
    rw [bohr_mehler_scaled_kernel_exact_qgamma lam u v hlam]
    have hq₀ : 0 < canonicalHeatQ lam := Real.exp_pos _
    have hq₁ : canonicalHeatQ lam < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
    have hden_nn : 0 ≤ canonicalQEdgeDensity lam v := by
      unfold canonicalQEdgeDensity canonicalQGammaModSq; positivity
    have hg1 := (canonical_q_gamma_mod_sq_two_eq lam (u + v) hlam).2.1
    have hg2 := (canonical_q_gamma_mod_sq_two_eq lam (u - v) hlam).2.1
    have hb : 0 ≤ emissionBath Ω (canonicalQEdgeEnergy lam Φ u - canonicalQEdgeEnergy lam Φ v) := by
      unfold emissionBath; exact div_nonneg (le_max_right _ _) (add_nonneg hΩ.le (le_max_right _ _))
    positivity
  let L_lam (lam : ℝ) : C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ) :=
    if hlam : 0 < lam then (bohr_downward_generator_contraction hU (K_lam lam)
      (hKlam_cont lam hlam) (hKlam_nn lam hlam)).choose else 0
  have hLlam_eq (lam : ℝ) (hlam : 0 < lam) :
      ∀ (f : C(Icc 0 U, ℝ)) (u : Icc 0 U),
        (L_lam lam f) u = ∫ v in (0 : ℝ)..(u : ℝ),
          K_lam lam ((u : ℝ), v) *
          (f ⟨max 0 (min U v), ⟨le_max_left _ _, max_le hU (min_le_left _ _)⟩⟩ - f u) := by
    dsimp [L_lam]; rw [dif_pos hlam]
    exact (bohr_downward_generator_contraction hU (K_lam lam) (hKlam_cont lam hlam) (hKlam_nn lam hlam)).choose_spec.1
  have hLlam_contr (lam : ℝ) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) :
      ‖NormedSpace.exp (t • L_lam lam)‖ ≤ 1 := by
    dsimp [L_lam]; rw [dif_pos hlam]
    exact (bohr_downward_generator_contraction hU (K_lam lam) (hKlam_cont lam hlam) (hKlam_nn lam hlam)).choose_spec.2 t ht
  have hL_tendsto : Tendsto (fun lam => ‖L_lam lam - L_0‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin,
      bohr_mehler_drop_rate_uniform_tendsto_gamma (g := g) hΦ hΩ hU (ε / (4 * (U + 1))) (by positivity)]
      with lam hlam hunif
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg (L_lam lam - L_0))]
    have hop : ‖L_lam lam - L_0‖ ≤ ε / 2 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro f
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro u
      change |(L_lam lam f) u - (L_0 f) u| ≤ (ε / 2) * ‖f‖
      rw [hLlam_eq lam hlam f u, hL0_eq f u]
      have hsub : Set.uIcc 0 (u : ℝ) ⊆ Icc 0 U := by
        rw [Set.uIcc_of_le u.2.1]; exact fun v hv => ⟨hv.1, hv.2.trans u.2.2⟩
      let clamp (v : ℝ) : Icc 0 U := ⟨max 0 (min U v), ⟨le_max_left _ _, max_le hU (min_le_left _ _)⟩⟩
      have hclamp_cont : Continuous clamp :=
        Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
      have hi1 : IntervalIntegrable (fun v => K_lam lam ((u : ℝ), v) * (f (clamp v) - f u)) volume 0 (u : ℝ) :=
        (((hKlam_cont lam hlam).comp (continuous_const.prodMk continuous_id).continuousOn
          (fun v hv => ⟨u.2, hsub hv⟩)).mul
          ((f.continuous.comp hclamp_cont).sub continuous_const).continuousOn).intervalIntegrable
      have hi0 : IntervalIntegrable (fun v => K_0 ((u : ℝ), v) * (f (clamp v) - f u)) volume 0 (u : ℝ) :=
        ((hK0_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun v hv => ⟨u.2, hsub hv⟩)).mul
          ((f.continuous.comp hclamp_cont).sub continuous_const).continuousOn).intervalIntegrable
      rw [← intervalIntegral.integral_sub hi1 hi0]
      have hpt : ∀ v ∈ Set.uIoc 0 (u : ℝ),
          ‖K_lam lam ((u : ℝ), v) * (f (clamp v) - f u) - K_0 ((u : ℝ), v) * (f (clamp v) - f u)‖ ≤
            (ε / (2 * (U + 1))) * ‖f‖ := fun v hv => by
        rw [Set.uIoc_of_le u.2.1] at hv
        rw [← sub_mul, Real.norm_eq_abs, abs_mul]
        have hK_diff : |K_lam lam ((u : ℝ), v) - K_0 ((u : ℝ), v)| ≤ ε / (4 * (U + 1)) := by
          have h1 : bohrMehlerDropRate g Φ Ω lam (u : ℝ) v = K_lam lam ((u : ℝ), v) := by
            unfold bohrMehlerDropRate
            by_cases hlt : v < (u : ℝ)
            · rw [if_pos ⟨hv.1, hlt⟩]
            · have heq : v = (u : ℝ) := le_antisymm hv.2 (not_lt.mp hlt)
              subst heq; rw [if_neg (by intro h; exact lt_irrefl _ h.2)]
              simp [K_lam, emissionBath]
          have h2 : sourceDropRate g Φ Ω (u : ℝ) ((u : ℝ) - v) = K_0 ((u : ℝ), v) := by
            unfold sourceDropRate; rw [sub_sub_cancel]
            by_cases hlt : v < (u : ℝ)
            · rw [if_pos ⟨sub_pos.mpr hlt, sub_lt_self _ hv.1⟩]
            · have heq : v = (u : ℝ) := le_antisymm hv.2 (not_lt.mp hlt)
              subst heq; rw [if_neg (by intro h; linarith [h.1])]
              simp [K_0, emissionBath]
          rw [← h1, ← h2]
          exact hunif (u : ℝ) u.2 v ⟨hv.1.le, hv.2⟩
        have hf2 : |f (clamp v) - f u| ≤ 2 * ‖f‖ := by
          have ha := ContinuousMap.norm_coe_le_norm f (clamp v)
          have hb := ContinuousMap.norm_coe_le_norm f u
          rw [Real.norm_eq_abs] at ha hb
          linarith [abs_sub (f (clamp v)) (f u)]
        calc |K_lam lam ((u : ℝ), v) - K_0 ((u : ℝ), v)| * |f (clamp v) - f u|
            ≤ (ε / (4 * (U + 1))) * (2 * ‖f‖) := mul_le_mul hK_diff hf2 (abs_nonneg _) (by positivity)
          _ = (ε / (2 * (U + 1))) * ‖f‖ := by field_simp [show U + 1 ≠ 0 by positivity]; ring
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg u.2.1] at hbd
      calc |∫ v in (0 : ℝ)..(u : ℝ), _|
          ≤ (ε / (2 * (U + 1))) * ‖f‖ * (u : ℝ) := hbd
        _ ≤ (ε / (2 * (U + 1))) * ‖f‖ * (U + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [u.2.2]) (by positivity)
        _ = (ε / 2) * ‖f‖ := by field_simp [show U + 1 ≠ 0 by positivity]
    exact hop.trans_lt (half_lt_self hε)
  refine ⟨L_0, L_lam, hL0_eq, hLlam_eq, hL_tendsto, ?_, ?_⟩
  · intro ε hε
    filter_upwards [self_mem_nhdsWithin,
      hL_tendsto (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / (T + 1)))] with lam hlam hnorm t ht
    have hln : ‖L_lam lam - L_0‖ ≤ ε / (T + 1) := by
      have hlt : dist ‖L_lam lam - L_0‖ 0 < ε / (T + 1) := Metric.mem_ball.mp hnorm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg (L_lam lam - L_0))] at hlt
      exact hlt.le
    have hduh := bohr_banach_algebra_duhamel_bound (L_lam lam) L_0 ht.1 zero_le_one
      (fun s hs => hLlam_contr lam hlam s hs.1) (fun s hs => hL0_contr s hs.1)
    calc ‖NormedSpace.exp (t • L_lam lam) - NormedSpace.exp (t • L_0)‖
        ≤ t * 1 * 1 * ‖L_lam lam - L_0‖ := hduh
      _ ≤ (T + 1) * (ε / (T + 1)) := by
          rw [mul_one, mul_one]
          exact mul_le_mul (by linarith [ht.2]) hln (norm_nonneg (L_lam lam - L_0)) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  · intro u hu test
    exact emission_frequency_pushforward hΦ hu.1 g Ω test

private theorem hasDerivAt_linear_bound_exp_smul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (ev : A →ₗ[ℝ] ℝ) {C : ℝ} (hev : ∀ x : A, |ev x| ≤ C * ‖x‖)
    (L : A) (s : ℝ) :
    HasDerivAt (fun x : ℝ => ev (NormedSpace.exp (x • L))) (ev (L * NormedSpace.exp (s • L))) s := by
  let evC : A →L[ℝ] ℝ := ev.mkContinuous C fun x => by simpa [Real.norm_eq_abs] using hev x
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hcomm : NormedSpace.exp (s • L) * L = L * NormedSpace.exp (s • L) :=
    (Commute.exp_right (Commute.smul_right (Commute.refl L) s)).symm
  have hexp : HasDerivAt (fun x : ℝ => NormedSpace.exp (x • L)) (L * NormedSpace.exp (s • L)) s := by
    convert hasDerivAt_exp_smul_const L s using 1
    exact hcomm.symm
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope := hasDerivAt_iff_tendsto_slope.mp hexp
  have hcomp := (evC.continuous.tendsto (L * NormedSpace.exp (s • L))).comp hslope
  refine hcomp.congr fun x => ?_
  change ev ((x - s)⁻¹ • (NormedSpace.exp (x • L) - NormedSpace.exp (s • L))) =
    (x - s)⁻¹ • (ev (NormedSpace.exp (x • L)) - ev (NormedSpace.exp (s • L)))
  rw [map_smul, map_sub]

/-- Fixed-`q` native Mehler rate kernel on `[-a, a]²` (`a = bohrRawRadius lam`), proved
continuous on the compact spectral square via `bohr_mehler_ratio_continuousOn`. -/
def bohrFixedQMehlerKernel (g Φ Ω lam x y : ℝ) : ℝ :=
  let q := canonicalHeatQ lam
  let a := bohrRawRadius lam
  let E (z : ℝ) := (1 - z / a) / (2 * Φ * lam ^ 2)
  g ^ 2 * selectedBohrCouplingScale q ^ 2 * bohrMehlerKernel lam x y * emissionBath Ω (E x - E y)

set_option maxHeartbeats 1200000 in
/-- Order Limit 2 (`D → ∞` at fixed `q = e^{-λ}`, `app_g.tex:220`):
given weak convergence of the finite empirical spectral measure `(1 / D) ∑_j δ_{z_D j}` to a
probability measure `ν` on `[-a, a]` (instantiating the `q`-Hermite equilibrium law
`bohrRawQDensity lam`), proves:
1. Uniform convergence on `[-a, a]` of the discrete Mehler-baseline generator
   `(1 / D) ∑_j K_q(x, z_D j) (f (z_D j) - f x)` to the continuum Mehler generator
   `(L_q f) x = ∫ y, K_q(x, y) (f y - f x) ∂ν` for every `f ∈ C([-a, a], ℝ)` (proved from
   compactness of `[-a, a]` and continuity of `bohrMehlerKernel`, with no assumed generator limit);
2. Uniform finite-horizon population-semigroup convergence on `[0, T]` evaluated on continuous tests
   `f ∈ C([-a, a], ℝ)` for any sequence of finite-`D` continuous-clock Markov generators `L_D` whose
   transition rates satisfy the uniform row-`ℓ¹` agreement hypothesis
   `sup_i ∑_j |r_D i j - (1 / D) K_q(z_D i, z_D j)| → 0` (either draw-wise or for an annealed /
   averaged finite-`D` generator satisfying row-`ℓ¹` agreement; entrywise mean agreement alone does
   not imply draw-wise row-`ℓ¹` agreement), proved via finite-vs-continuum Duhamel integration and
   compactness of `[0, T]`. Note: this returns population semigroups on continuous tests;
   convergence of the full marked emission record requires its own return. -/
theorem bohr_finite_source_to_mehler_generator_and_semigroup_tendsto
    {g Φ Ω lam T : ℝ} (hΩ : 0 < Ω) (hlam : 0 < lam) (hT : 0 ≤ T)
    (ν : Measure (Icc (-bohrRawRadius lam) (bohrRawRadius lam))) [IsProbabilityMeasure ν]
    (z : ∀ D : ℕ, Fin D → Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hweak : ∀ φ : C(Icc (-bohrRawRadius lam) (bohrRawRadius lam), ℝ),
      Tendsto (fun D : ℕ => ((D : ℝ)⁻¹) * ∑ j : Fin D, φ (z D j))
        atTop (𝓝 (∫ y, φ y ∂ν))) :
    let I_a := Icc (-bohrRawRadius lam) (bohrRawRadius lam)
    let K_q (x y : I_a) : ℝ := bohrFixedQMehlerKernel g Φ Ω lam x.1 y.1
    ∃ L_q : C(I_a, ℝ) →L[ℝ] C(I_a, ℝ),
      (∀ (f : C(I_a, ℝ)) (x : I_a), (L_q f) x = ∫ y, K_q x y * (f y - f x) ∂ν) ∧
      (∀ (f : C(I_a, ℝ)), ∀ ε > 0, ∀ᶠ D : ℕ in atTop, ∀ x : I_a,
        |((D : ℝ)⁻¹) * ∑ j : Fin D, K_q x (z D j) * (f (z D j) - f x) - (L_q f) x| ≤ ε) ∧
      (∀ (r : ∀ D : ℕ, Fin D → Fin D → ℝ),
        (∀ D i j, 0 ≤ r D i j) →
        (∀ ε > 0, ∀ᶠ D : ℕ in atTop, ∀ i : Fin D,
          (∑ j : Fin D, |r D i j - ((D : ℝ)⁻¹) * K_q (z D i) (z D j)|) ≤ ε) →
        ∀ (f : C(I_a, ℝ)), ∀ ε > 0, ∀ᶠ D : ℕ in atTop, ∀ t ∈ Icc 0 T, ∀ i : Fin D,
          let L_D : Matrix (Fin D) (Fin D) ℝ := fun a b =>
            if a = b then -(∑ k : Fin D, if k = a then 0 else r D a k) else r D a b
          |(NormedSpace.exp (t • L_D) *ᵥ (fun j => f (z D j))) i -
            (NormedSpace.exp (t • L_q) f) (z D i)| ≤ ε) := by
  let a := bohrRawRadius lam
  let I_a := Icc (-a) a
  have ha_pos : 0 < a :=
    div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))))
  let K_q (x y : I_a) : ℝ := bohrFixedQMehlerKernel g Φ Ω lam x.1 y.1
  have hunit (x : I_a) : |x.1 / a| ≤ 1 := by
    rw [abs_div, abs_of_pos ha_pos, div_le_one ha_pos]
    exact abs_le.mpr x.2
  have h0_unit : |(0 : ℝ) / a| ≤ 1 := by simp
  have hKq_cont : Continuous (fun p : I_a × I_a => K_q p.1 p.2) := by
    have hrat := bohr_mehler_ratio_continuousOn hlam h0_unit h0_unit
    have hkern : Continuous (fun p : I_a × I_a => bohrMehlerKernel lam p.1.1 p.2.1) := by
      have hc : Continuous (fun p : I_a × I_a =>
          bohrMehlerKernel lam 0 0 * (bohrMehlerRatio lam p.1.1 p.2.1 0 0) ^ 2) :=
        continuous_const.mul ((hrat.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
          (fun p => ⟨p.1.2, p.2.2⟩)).pow 2)
      refine hc.congr fun p => ?_
      unfold bohrMehlerRatio
      have hp0 := bohr_mehler_kernel_pos hlam h0_unit h0_unit
      have hpxy := bohr_mehler_kernel_pos hlam (hunit p.1) (hunit p.2)
      rw [Real.sq_sqrt (div_nonneg hpxy.le hp0.le), mul_div_cancel₀ _ hp0.ne']
    have hbath : Continuous (fun w : ℝ => emissionBath Ω w) := by
      unfold emissionBath
      exact (continuous_id.max continuous_const).div
        (continuous_const.add (continuous_id.max continuous_const))
        (fun w => (add_pos_of_pos_of_nonneg hΩ (le_max_right w 0)).ne')
    unfold K_q bohrFixedQMehlerKernel
    dsimp only
    exact ((continuous_const.mul hkern).mul (hbath.comp (by fun_prop)))
  have hKq_nn (x y : I_a) : 0 ≤ K_q x y := by
    unfold K_q bohrFixedQMehlerKernel
    dsimp only
    have hk := (bohr_mehler_kernel_pos hlam (hunit x) (hunit y)).le
    have hb (w : ℝ) : 0 ≤ emissionBath Ω w := by
      unfold emissionBath
      exact div_nonneg (le_max_right _ _) (add_nonneg hΩ.le (le_max_right _ _))
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hk) (hb _)
  haveI : CompactSpace I_a := isCompact_iff_compactSpace.mp isCompact_Icc
  haveI : Nonempty I_a := ⟨⟨0, ⟨by linarith, ha_pos.le⟩⟩⟩
  obtain ⟨K_max, hK_max_nn, hK_max⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : I_a, |K_q x y| ≤ M := by
    obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hKq_cont.abs.continuousOn
    exact ⟨|K_q p.1 p.2|, abs_nonneg _, fun x y => hp (Set.mem_univ (x, y))⟩
  -- Build bounded linear operator L_q on C(I_a, ℝ)
  have hLq_cont (f : C(I_a, ℝ)) : Continuous (fun x : I_a => ∫ y, K_q x y * (f y - f x) ∂ν) := by
    have hF_cont : Continuous (fun p : I_a × I_a => K_q p.1 p.2 * (f p.2 - f p.1)) :=
      hKq_cont.mul ((f.continuous.comp continuous_snd).sub (f.continuous.comp continuous_fst))
    have hF_unif := CompactSpace.uniformContinuous_of_continuous hF_cont
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨δ, hδ, hF_δ⟩ := Metric.uniformContinuous_iff.mp hF_unif (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun x' hx' => ?_⟩
    have hi1 : Integrable (fun y : I_a => K_q x' y * (f y - f x')) ν :=
      (hF_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi0 : Integrable (fun y : I_a => K_q x y * (f y - f x)) ν :=
      (hF_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [Real.dist_eq, ← integral_sub hi1 hi0]
    have hpt (y : I_a) : ‖K_q x' y * (f y - f x') - K_q x y * (f y - f x)‖ ≤ ε / 2 := by
      have hd : dist (x', y) (x, y) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hx'
      exact le_of_lt (by simpa [Real.norm_eq_abs, Real.dist_eq] using hF_δ hd)
    have hbd := norm_integral_le_of_norm_le_const (μ := ν) (C := ε / 2) (ae_of_all ν hpt)
    rw [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] at hbd
    exact hbd.trans_lt (half_lt_self hε)
  let Lq_lin : C(I_a, ℝ) →ₗ[ℝ] C(I_a, ℝ) :=
    { toFun := fun f => ⟨fun x => ∫ y, K_q x y * (f y - f x) ∂ν, hLq_cont f⟩
      map_add' := fun f g => by
        ext x
        have hF_c (h : C(I_a, ℝ)) : Integrable (fun y : I_a => K_q x y * (h y - h x)) ν :=
          ((hKq_cont.comp (continuous_const.prodMk continuous_id)).mul
            (h.continuous.sub continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        change (∫ y, K_q x y * ((f y + g y) - (f x + g x)) ∂ν) =
          (∫ y, K_q x y * (f y - f x) ∂ν) + (∫ y, K_q x y * (g y - g x) ∂ν)
        rw [← integral_add (hF_c f) (hF_c g)]
        exact integral_congr_ae (ae_of_all _ fun y => by ring)
      map_smul' := fun c f => by
        ext x
        change (∫ y, K_q x y * (c * f y - c * f x) ∂ν) = c * ∫ y, K_q x y * (f y - f x) ∂ν
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y => by ring) }
  have hLq_bound (f : C(I_a, ℝ)) : ‖Lq_lin f‖ ≤ (2 * K_max) * ‖f‖ := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    change |∫ y, K_q x y * (f y - f x) ∂ν| ≤ (2 * K_max) * ‖f‖
    have hpt (y : I_a) : ‖K_q x y * (f y - f x)‖ ≤ (2 * K_max) * ‖f‖ := by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := hK_max x y
      have h2 : |f y - f x| ≤ 2 * ‖f‖ := by
        have ha := ContinuousMap.norm_coe_le_norm f y
        have hb := ContinuousMap.norm_coe_le_norm f x
        rw [Real.norm_eq_abs] at ha hb
        linarith [abs_sub (f y) (f x)]
      exact (mul_le_mul h1 h2 (abs_nonneg _) hK_max_nn).trans_eq (by ring)
    have hbd := norm_integral_le_of_norm_le_const (μ := ν) (C := (2 * K_max) * ‖f‖) (ae_of_all ν hpt)
    simpa [Real.norm_eq_abs, Measure.real, measure_univ] using hbd
  let L_q : C(I_a, ℝ) →L[ℝ] C(I_a, ℝ) := Lq_lin.mkContinuous (2 * K_max) hLq_bound
  -- Part 1: Uniform convergence of discrete Mehler-baseline generator via finite ε-net on compact `I_a`
  have hgen_unif (f : C(I_a, ℝ)) : ∀ ε > 0, ∀ᶠ D : ℕ in atTop, ∀ x : I_a,
      |((D : ℝ)⁻¹) * ∑ j : Fin D, K_q x (z D j) * (f (z D j) - f x) - (L_q f) x| ≤ ε := by
    intro ε hε
    let F (p : I_a × I_a) : ℝ := K_q p.1 p.2 * (f p.2 - f p.1)
    have hF_cont : Continuous F :=
      hKq_cont.mul ((f.continuous.comp continuous_snd).sub (f.continuous.comp continuous_fst))
    have hF_unif := CompactSpace.uniformContinuous_of_continuous hF_cont
    obtain ⟨δ, hδ, hF_δ⟩ := Metric.uniformContinuous_iff.mp hF_unif (ε / 3) (by positivity)
    obtain ⟨net, hnet⟩ := isCompact_univ.elim_finite_subcover
      (fun c : I_a => Metric.ball c δ) (fun _ => Metric.isOpen_ball)
      (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ⟩)
    have hnet_weak : ∀ᶠ D : ℕ in atTop, ∀ c ∈ net,
        |((D : ℝ)⁻¹) * ∑ j : Fin D, F (c, z D j) - ∫ y, F (c, y) ∂ν| ≤ ε / 3 := by
      rw [eventually_all_finset]
      intro c _
      let φ : C(I_a, ℝ) := ⟨fun y => F (c, y), hF_cont.comp (continuous_const.prodMk continuous_id)⟩
      filter_upwards [hweak φ (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3))] with D hD
      exact le_of_lt (by simpa [Real.dist_eq, φ] using hD)
    filter_upwards [eventually_gt_atTop (0 : ℕ), hnet_weak] with D hD hnet_b x
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    obtain ⟨c, hc_mem, hxc⟩ := Set.mem_iUnion₂.mp (hnet (Set.mem_univ x))
    have hxc_dist : dist x c < δ := Metric.mem_ball.mp hxc
    have hF_close (y : I_a) : |F (x, y) - F (c, y)| ≤ ε / 3 := by
      have hd : dist (x, y) (c, y) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hxc_dist
      exact le_of_lt (by simpa [Real.dist_eq] using hF_δ hd)
    have hdisc_diff : |((D : ℝ)⁻¹) * ∑ j : Fin D, F (x, z D j) -
        ((D : ℝ)⁻¹) * ∑ j : Fin D, F (c, z D j)| ≤ ε / 3 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hDpos)]
      calc (D : ℝ)⁻¹ * |∑ j : Fin D, (F (x, z D j) - F (c, z D j))|
          ≤ (D : ℝ)⁻¹ * ∑ j : Fin D, |F (x, z D j) - F (c, z D j)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hDpos.le)
        _ ≤ (D : ℝ)⁻¹ * ∑ _j : Fin D, (ε / 3) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hF_close (z D j)) (inv_nonneg.mpr hDpos.le)
        _ = ε / 3 := by simp [inv_mul_cancel_left₀ hDpos.ne']
    have hint_diff : |∫ y, F (x, y) ∂ν - ∫ y, F (c, y) ∂ν| ≤ ε / 3 := by
      have hi1 : Integrable (fun y : I_a => F (x, y)) ν :=
        (hF_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun y : I_a => F (c, y)) ν :=
        (hF_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub hi1 hi2]
      have hbd := norm_integral_le_of_norm_le_const (μ := ν)
        (f := fun y : I_a => F (x, y) - F (c, y)) (C := ε / 3)
        (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hF_close y)
      simpa [Real.norm_eq_abs, Measure.real, measure_univ] using hbd
    have hmid := hnet_b c hc_mem
    change |((D : ℝ)⁻¹) * ∑ j : Fin D, F (x, z D j) - ∫ y, F (x, y) ∂ν| ≤ ε
    have htri1 := abs_sub_le (((D : ℝ)⁻¹) * ∑ j : Fin D, F (x, z D j))
      (((D : ℝ)⁻¹) * ∑ j : Fin D, F (c, z D j)) (∫ y, F (x, y) ∂ν)
    have htri2 := abs_sub_le (((D : ℝ)⁻¹) * ∑ j : Fin D, F (c, z D j))
      (∫ y, F (c, y) ∂ν) (∫ y, F (x, y) ∂ν)
    rw [abs_sub_comm (∫ y, F (c, y) ∂ν)] at htri2
    linarith
  refine ⟨L_q, fun _ _ => rfl, hgen_unif, ?_⟩
  -- Part 2: Finite-vs-continuum Duhamel semigroup convergence on `[0, T]`
  intro r hr_nn hr_close f ε hε
  letI : NormedAlgebra ℚ (C(I_a, ℝ) →L[ℝ] C(I_a, ℝ)) := NormedAlgebra.restrictScalars ℚ ℝ _
  -- Continuous orbit `s ↦ g s = exp (s • L_q) f` on compact `Icc 0 T`
  let g_orb (s : ℝ) : C(I_a, ℝ) := (NormedSpace.exp (s • L_q)) f
  have hg_cont : Continuous g_orb := by
    have hexp : Continuous (fun s : ℝ => NormedSpace.exp (s • L_q)) :=
      (NormedSpace.exp_continuous (𝔸 := C(I_a, ℝ) →L[ℝ] C(I_a, ℝ))).comp
        (continuous_id.smul continuous_const)
    exact hexp.clm_apply continuous_const
  obtain ⟨M_g, hMg_nn, hMg⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc 0 T, ‖g_orb s‖ ≤ M := by
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, hT⟩⟩ hg_cont.norm.continuousOn
    exact ⟨‖g_orb s₀‖, norm_nonneg _, fun s hs => hs₀ hs⟩
  -- Finite ε-net of times in `[0, T]` so `g_orb s` is uniformly approximated by finitely many `g_orb s_k`
  have hLip_scale : 0 < 2 * (K_max + 1) + 2 * K_max + 1 := by positivity
  let η : ℝ := ε / (6 * (T + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hg_unif : UniformContinuousOn g_orb (Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  obtain ⟨δ_t, hδ_t, hg_δ⟩ := Metric.uniformContinuousOn_iff.mp hg_unif
    (η / (2 * (K_max + 1) + 2 * K_max + 1)) (by positivity)
  haveI : CompactSpace (Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨tnet', htnet'⟩ := (isCompact_univ (X := Icc 0 T)).elim_finite_subcover
    (fun s : Icc 0 T => Metric.ball s δ_t) (fun _ => Metric.isOpen_ball)
    (fun s _ => Set.mem_iUnion.mpr ⟨s, Metric.mem_ball_self hδ_t⟩)
  have htnet_gen : ∀ᶠ D : ℕ in atTop, ∀ s ∈ tnet', ∀ x : I_a,
      |((D : ℝ)⁻¹) * ∑ j : Fin D, K_q x (z D j) * (g_orb s.1 (z D j) - g_orb s.1 x) -
        (L_q (g_orb s.1)) x| ≤ η := by
    rw [eventually_all_finset]
    intro s _
    exact hgen_unif (g_orb s.1) η hη
  have hr_unif := hr_close (min 1 (η / (2 * (M_g + 1)))) (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℕ), htnet_gen, hr_unif] with D hD hnet_D hr_D t ht i
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  let L_D : Matrix (Fin D) (Fin D) ℝ := fun a b =>
    if a = b then -(∑ k : Fin D, if k = a then 0 else r D a k) else r D a b
  have hoff_D (a b : Fin D) (hab : a ≠ b) : 0 ≤ L_D a b := by
    dsimp [L_D]; rw [if_neg hab]; exact hr_nn D a b
  have hrow_D (a : Fin D) : ∑ b : Fin D, L_D a b = 0 := by
    dsimp [L_D]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_pos rfl]
    have hoff : ∑ b ∈ univ.erase a, (if a = b then -(∑ k, if k = a then 0 else r D a k) else r D a b) =
        ∑ k, if k = a then 0 else r D a k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_pos rfl, zero_add]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hne : b ≠ a := (Finset.mem_erase.mp hb).1
      rw [if_neg (Ne.symm hne), if_neg hne]
    rw [hoff]; ring
  have hr_sum_le (a : Fin D) : ∑ b : Fin D, r D a b ≤ K_max + 1 := by
    have h1 := (hr_D a).trans (min_le_left _ _)
    have h2 : ∑ b : Fin D, ((D : ℝ)⁻¹) * K_q (z D a) (z D b) ≤ K_max := by
      rw [← Finset.mul_sum]
      calc (D : ℝ)⁻¹ * ∑ b : Fin D, K_q (z D a) (z D b)
          ≤ (D : ℝ)⁻¹ * ∑ _b : Fin D, K_max :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ =>
              (le_abs_self _).trans (hK_max _ _)) (inv_nonneg.mpr hDpos.le)
        _ = K_max := by simp [inv_mul_cancel_left₀ hDpos.ne']
    have h3 : ∑ b : Fin D, r D a b - ∑ b : Fin D, ((D : ℝ)⁻¹) * K_q (z D a) (z D b) ≤ 1 := by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.sum_le_sum fun b _ => le_abs_self _).trans h1
    linarith
  -- Uniform generator defect `‖R_D (L_q (g_orb s)) - L_D *ᵥ (R_D (g_orb s))‖_∞ ≤ 3 η` for all `s ∈ [0, t]`
  have hdef (s : ℝ) (hs : s ∈ Icc 0 T) (a : Fin D) :
      |(L_D *ᵥ (fun j => g_orb s (z D j))) a - (L_q (g_orb s)) (z D a)| ≤ 3 * η := by
    have hLD_eq (h : C(I_a, ℝ)) :
        (L_D *ᵥ (fun j => h (z D j))) a = ∑ j : Fin D, r D a j * (h (z D j) - h (z D a)) := by
      rw [Matrix.mulVec, dotProduct]
      have h1 : (∑ j : Fin D, L_D a j * h (z D j)) =
          (∑ j : Fin D, if j = a then 0 else r D a j * h (z D j)) -
          (∑ k : Fin D, if k = a then 0 else r D a k * h (z D a)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hdiag : L_D a a * h (z D a) = -(∑ k, if k = a then 0 else r D a k * h (z D a)) := by
          simp [L_D, Finset.sum_mul]
        rw [hdiag]
        have hoff : ∑ j ∈ univ.erase a, L_D a j * h (z D j) =
            ∑ j, if j = a then 0 else r D a j * h (z D j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_pos rfl, zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ a := (Finset.mem_erase.mp hj).1
          simp [L_D, hne, Ne.symm hne]
        rw [hoff]; ring
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hja : j = a
      · subst hja; simp
      · simp [hja, mul_sub]
    -- Compare `L_D` on `g_orb s` with `L_{D,Mehler}` on `g_orb s`
    have hstep1 : |(L_D *ᵥ (fun j => g_orb s (z D j))) a -
        ((D : ℝ)⁻¹) * ∑ j : Fin D, K_q (z D a) (z D j) * (g_orb s (z D j) - g_orb s (z D a))| ≤ η := by
      rw [hLD_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc |∑ j : Fin D, (r D a j * (g_orb s (z D j) - g_orb s (z D a)) -
              (D : ℝ)⁻¹ * (K_q (z D a) (z D j) * (g_orb s (z D j) - g_orb s (z D a))))|
          ≤ ∑ j : Fin D, |(r D a j - (D : ℝ)⁻¹ * K_q (z D a) (z D j)) *
              (g_orb s (z D j) - g_orb s (z D a))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => le_of_eq ?_)
            congr 1; ring
        _ ≤ ∑ j : Fin D, |r D a j - (D : ℝ)⁻¹ * K_q (z D a) (z D j)| * (2 * (M_g + 1)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have ha := (ContinuousMap.norm_coe_le_norm (g_orb s) (z D j)).trans (hMg s hs)
            have hb := (ContinuousMap.norm_coe_le_norm (g_orb s) (z D a)).trans (hMg s hs)
            rw [Real.norm_eq_abs] at ha hb
            linarith [abs_sub (g_orb s (z D j)) (g_orb s (z D a))]
        _ = (∑ j : Fin D, |r D a j - (D : ℝ)⁻¹ * K_q (z D a) (z D j)|) * (2 * (M_g + 1)) := by
            rw [← Finset.sum_mul]
        _ ≤ (η / (2 * (M_g + 1))) * (2 * (M_g + 1)) :=
            mul_le_mul_of_nonneg_right ((hr_D a).trans (min_le_right _ _)) (by positivity)
        _ = η := div_mul_cancel₀ η (by positivity)
    -- Snap `s` to a point `s₀ ∈ tnet'` within `δ_t`
    obtain ⟨s₀, hs₀_mem, hs_ball⟩ := Set.mem_iUnion₂.mp (htnet' (Set.mem_univ ⟨s, hs⟩))
    have hgs_diff : ‖g_orb s - g_orb s₀.1‖ ≤ η / (2 * (K_max + 1) + 2 * K_max + 1) := by
      have hd : dist s s₀.1 < δ_t := by simpa [Subtype.dist_eq] using Metric.mem_ball.mp hs_ball
      exact le_of_lt (by simpa [dist_eq_norm] using hg_δ s hs s₀.1 s₀.2 hd)
    have hstep2 : |((D : ℝ)⁻¹) * ∑ j : Fin D, K_q (z D a) (z D j) * (g_orb s (z D j) - g_orb s (z D a)) -
        ((D : ℝ)⁻¹) * ∑ j : Fin D, K_q (z D a) (z D j) * (g_orb s₀.1 (z D j) - g_orb s₀.1 (z D a))| +
        |(L_q (g_orb s)) (z D a) - (L_q (g_orb s₀.1)) (z D a)| ≤ η := by
      have hdisc_lip : |((D : ℝ)⁻¹) * ∑ j : Fin D, K_q (z D a) (z D j) * (g_orb s (z D j) - g_orb s (z D a)) -
          ((D : ℝ)⁻¹) * ∑ j : Fin D, K_q (z D a) (z D j) * (g_orb s₀.1 (z D j) - g_orb s₀.1 (z D a))| ≤
          (2 * K_max) * ‖g_orb s - g_orb s₀.1‖ := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hDpos)]
        calc (D : ℝ)⁻¹ * |∑ j : Fin D, _|
            ≤ (D : ℝ)⁻¹ * ∑ j : Fin D, |K_q (z D a) (z D j) * ((g_orb s - g_orb s₀.1) (z D j) - (g_orb s - g_orb s₀.1) (z D a))| := by
              refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun j _ => le_of_eq ?_)) (inv_nonneg.mpr hDpos.le)
              congr 1; simp; ring
          _ ≤ (D : ℝ)⁻¹ * ∑ _j : Fin D, (K_max * (2 * ‖g_orb s - g_orb s₀.1‖)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (inv_nonneg.mpr hDpos.le)
              rw [abs_mul]
              have h1 := hK_max (z D a) (z D j)
              have h2 : |(g_orb s - g_orb s₀.1) (z D j) - (g_orb s - g_orb s₀.1) (z D a)| ≤
                  2 * ‖g_orb s - g_orb s₀.1‖ := by
                have ha := ContinuousMap.norm_coe_le_norm (g_orb s - g_orb s₀.1) (z D j)
                have hb := ContinuousMap.norm_coe_le_norm (g_orb s - g_orb s₀.1) (z D a)
                rw [Real.norm_eq_abs] at ha hb
                linarith [abs_sub ((g_orb s - g_orb s₀.1) (z D j)) ((g_orb s - g_orb s₀.1) (z D a))]
              exact mul_le_mul h1 h2 (abs_nonneg _) hK_max_nn
          _ = (2 * K_max) * ‖g_orb s - g_orb s₀.1‖ := by
              simp [inv_mul_cancel_left₀ hDpos.ne']; ring
      have hcont_lip : |(L_q (g_orb s)) (z D a) - (L_q (g_orb s₀.1)) (z D a)| ≤
          (2 * K_max) * ‖g_orb s - g_orb s₀.1‖ := by
        have h1 : (L_q (g_orb s)) (z D a) - (L_q (g_orb s₀.1)) (z D a) =
            (L_q (g_orb s - g_orb s₀.1)) (z D a) := by
          rw [map_sub]; rfl
        rw [h1]
        exact (ContinuousMap.norm_coe_le_norm _ _).trans (hLq_bound _)
      calc _ ≤ (4 * K_max) * ‖g_orb s - g_orb s₀.1‖ := by linarith
        _ ≤ (2 * (K_max + 1) + 2 * K_max + 1) * (η / (2 * (K_max + 1) + 2 * K_max + 1)) :=
            mul_le_mul (by linarith) hgs_diff (norm_nonneg _) hLip_scale.le
        _ = η := mul_div_cancel₀ η hLip_scale.ne'
    have hstep3 := hnet_D s₀ hs₀_mem (z D a)
    have htri1 := abs_sub_le ((L_D *ᵥ (fun j => g_orb s (z D j))) a)
      (((D : ℝ)⁻¹) * ∑ j : Fin D, K_q (z D a) (z D j) * (g_orb s (z D j) - g_orb s (z D a)))
      ((L_q (g_orb s)) (z D a))
    have htri2 := abs_sub_le
      (((D : ℝ)⁻¹) * ∑ j : Fin D, K_q (z D a) (z D j) * (g_orb s (z D j) - g_orb s (z D a)))
      (((D : ℝ)⁻¹) * ∑ j : Fin D, K_q (z D a) (z D j) * (g_orb s₀.1 (z D j) - g_orb s₀.1 (z D a)))
      ((L_q (g_orb s)) (z D a))
    have htri3 := abs_sub_le
      (((D : ℝ)⁻¹) * ∑ j : Fin D, K_q (z D a) (z D j) * (g_orb s₀.1 (z D j) - g_orb s₀.1 (z D a)))
      ((L_q (g_orb s₀.1)) (z D a)) ((L_q (g_orb s)) (z D a))
    rw [abs_sub_comm ((L_q (g_orb s₀.1)) (z D a))] at htri3
    linarith
  -- Finite-vs-continuum Duhamel: `φ(s) = (exp ((t - s) • L_D) *ᵥ (R_D (g_orb s))) i`
  let φ : ℝ → ℝ := fun s => (NormedSpace.exp ((t - s) • L_D) *ᵥ (fun j => g_orb s (z D j))) i
  have hφ_deriv (s : ℝ) :
      HasDerivAt φ
        (∑ a : Fin D, NormedSpace.exp ((t - s) • L_D) i a *
          ((L_q (g_orb s)) (z D a) - (L_D *ᵥ (fun j => g_orb s (z D j))) a)) s := by
    letI : NormedAlgebra ℚ (Matrix (Fin D) (Fin D) ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
    have hE_deriv (a : Fin D) :
        HasDerivAt (fun x : ℝ => NormedSpace.exp ((t - x) • L_D) i a)
          (-((NormedSpace.exp ((t - s) • L_D) * L_D) i a)) s := by
      have hlin : HasDerivAt (fun x : ℝ => t - x) (-1) s := by
        simpa using (hasDerivAt_const s t).sub (hasDerivAt_id s)
      have hexp := HasDerivAt.scomp s (hasDerivAt_exp_smul_const L_D (t - s)) hlin
      have hexp' : HasDerivAt (fun x : ℝ => NormedSpace.exp ((t - x) • L_D))
          (-(NormedSpace.exp ((t - s) • L_D) * L_D)) s := by
        convert hexp using 1; simp [neg_smul]
      let evLin : Matrix (Fin D) (Fin D) ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun M => M i a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let ev : Matrix (Fin D) (Fin D) ℝ →L[ℝ] ℝ :=
        { toLinearMap := evLin, cont := LinearMap.continuous_of_finiteDimensional evLin }
      simpa [ev, evLin] using ev.hasFDerivAt.comp_hasDerivAt s hexp'
    have hg_deriv (a : Fin D) :
        HasDerivAt (fun x : ℝ => g_orb x (z D a)) ((L_q (g_orb s)) (z D a)) s := by
      let ev : (C(I_a, ℝ) →L[ℝ] C(I_a, ℝ)) →ₗ[ℝ] ℝ :=
        { toFun := fun T => (T f) (z D a)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hev (T : C(I_a, ℝ) →L[ℝ] C(I_a, ℝ)) : |ev T| ≤ ‖f‖ * ‖T‖ := by
        have h1 : |(T f) (z D a)| ≤ ‖T f‖ := by
          simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (T f) (z D a)
        exact h1.trans ((T.le_opNorm f).trans_eq (mul_comm _ _))
      exact hasDerivAt_linear_bound_exp_smul ev hev L_q s
    have hsum : HasDerivAt (fun x => ∑ a : Fin D, NormedSpace.exp ((t - x) • L_D) i a * g_orb x (z D a))
        (∑ a : Fin D, ((-(NormedSpace.exp ((t - s) • L_D) * L_D) i a) * g_orb s (z D a) +
          NormedSpace.exp ((t - s) • L_D) i a * (L_q (g_orb s)) (z D a))) s :=
      HasDerivAt.fun_sum fun a _ => (hE_deriv a).mul (hg_deriv a)
    convert hsum using 1
    have hmat_assoc : ∑ a : Fin D, (NormedSpace.exp ((t - s) • L_D) * L_D) i a * g_orb s (z D a) =
        ∑ a : Fin D, NormedSpace.exp ((t - s) • L_D) i a * (L_D *ᵥ (fun j => g_orb s (z D j))) a := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    simp only [neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
    linarith [hmat_assoc]
  have hderiv_cont : Continuous (fun s : ℝ =>
      ∑ a : Fin D, NormedSpace.exp ((t - s) • L_D) i a *
        ((L_q (g_orb s)) (z D a) - (L_D *ᵥ (fun j => g_orb s (z D j))) a)) := by
    letI : NormedAlgebra ℚ (Matrix (Fin D) (Fin D) ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
    refine continuous_finset_sum _ fun a _ => ?_
    have hc1 : Continuous (fun s : ℝ => NormedSpace.exp ((t - s) • L_D) i a) := by
      let evLin : Matrix (Fin D) (Fin D) ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun M => M i a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact (LinearMap.continuous_of_finiteDimensional evLin).comp
        (NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const))
    have hc2 : Continuous (fun s : ℝ => (L_q (g_orb s)) (z D a)) :=
      (ContinuousMap.evalCLM ℝ (z D a)).continuous.comp (L_q.continuous.comp hg_cont)
    have hc3 : Continuous (fun s : ℝ => (L_D *ᵥ (fun j => g_orb s (z D j))) a) := by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finset_sum _ fun j _ =>
        continuous_const.mul ((ContinuousMap.evalCLM ℝ (z D j)).continuous.comp hg_cont)
    exact hc1.mul (hc2.sub hc3)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hφ_deriv s)
    (hderiv_cont.intervalIntegrable 0 t)
  have hφ0 : φ 0 = (NormedSpace.exp (t • L_D) *ᵥ (fun j => f (z D j))) i := by
    simp [φ, g_orb, NormedSpace.exp_zero]; rfl
  have hφt : φ t = (NormedSpace.exp (t • L_q) f) (z D i) := by
    simp [φ, g_orb, NormedSpace.exp_zero]
  rw [hφt, hφ0] at hftc
  change |(NormedSpace.exp (t • L_D) *ᵥ (fun j => f (z D j))) i - (NormedSpace.exp (t • L_q) f) (z D i)| ≤ ε
  rw [abs_sub_comm, ← hftc]
  have hpt_bd : ∀ s ∈ Set.uIoc 0 t,
      ‖∑ a : Fin D, NormedSpace.exp ((t - s) • L_D) i a *
        ((L_q (g_orb s)) (z D a) - (L_D *ᵥ (fun j => g_orb s (z D j))) a)‖ ≤ 3 * η := fun s hs => by
    rw [Set.uIoc_of_le ht.1] at hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    obtain ⟨hst_nn, hst_sum⟩ := markov_semigroup_stochastic L_D hoff_D hrow_D (sub_nonneg.mpr hs.2)
    rw [Real.norm_eq_abs]
    calc |∑ a : Fin D, NormedSpace.exp ((t - s) • L_D) i a *
            ((L_q (g_orb s)) (z D a) - (L_D *ᵥ (fun j => g_orb s (z D j))) a)|
        ≤ ∑ a : Fin D, |NormedSpace.exp ((t - s) • L_D) i a *
            ((L_q (g_orb s)) (z D a) - (L_D *ᵥ (fun j => g_orb s (z D j))) a)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin D, NormedSpace.exp ((t - s) • L_D) i a * (3 * η) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_of_nonneg (hst_nn i a), abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (hdef s hsT a) (hst_nn i a)
      _ = (∑ a : Fin D, NormedSpace.exp ((t - s) • L_D) i a) * (3 * η) := by rw [← Finset.sum_mul]
      _ = 3 * η := by rw [hst_sum i, one_mul]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bd
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hbd
  calc |∫ s in (0 : ℝ)..t, _| ≤ 3 * η * t := hbd
    _ ≤ 3 * η * (T + 1) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
    _ ≤ 6 * η * (T + 1) := by nlinarith [hη, hT]
    _ = ε := by dsimp [η]; field_simp [show T + 1 ≠ 0 by positivity]

end MehlerAndGammaKernelLimits

/-! ### Section 3: Source-Wide Fourth Coupling Moment & Small-Tick Ensemble Conditional Limit -/

section FourthCouplingMomentReturn

/-- Exact fourth moment `3 v²` for any centered Gaussian random variable. -/
theorem bohr_centered_gaussian_fourth {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (hf : Measurable f)
    (v : ℝ≥0) (hmap : μ.map f = gaussianReal 0 v) :
    (∫⁻ x, ENNReal.ofReal ((f x) ^ 4) ∂μ) = ENNReal.ofReal (3 * (v : ℝ) ^ 2) := by
  have hl : (∫⁻ x, ENNReal.ofReal ((f x) ^ 4) ∂μ) =
      ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂(μ.map f) :=
    (lintegral_map (f := fun x : ℝ => ENNReal.ofReal (x ^ 4)) (by fun_prop) hf).symm
  rw [hl, hmap]
  have hi : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) :=
    centered_gaussian_power_integrable v 4
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity)]
  have hm := centered_gaussian_even_moment v 2
  have h4 : (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
    simpa [Nat.doubleFactorial] using hm
  rw [h4]

/-- Dimension-uniform fourth moment of the rescaled diagonal Gaussian maximum,
requiring only marginal variance ceilings and no independence. -/
theorem bohr_gaussian_diagonal_max_fourth_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {D : ℕ} (hD : 0 < D)
    (f : Fin D → Ω → ℝ) (hf : ∀ i, Measurable (f i))
    (v : Fin D → ℝ≥0) (Λ : ℝ≥0) (hv : ∀ i, v i ≤ Λ)
    (hmap : ∀ i, μ.map (f i) = gaussianReal 0 (v i)) :
    (∫⁻ x, ENNReal.ofReal ((bohrGaussianDiagonalPrice f x) ^ 4) ∂μ) ≤
      ENNReal.ofReal (3 * (Λ : ℝ) ^ 2 / (D : ℝ)) := by
  have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hdom (x : Ω) : (bohrGaussianDiagonalPrice f x) ^ 4 ≤
      (∑ i : Fin D, (f i x) ^ 4) / (D : ℝ) ^ 2 := by
    let a (i : Fin D) : ℝ≥0 := ‖f i x‖₊
    letI : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty a
    change (((Finset.univ.sup a : ℝ≥0) : ℝ) / Real.sqrt (D : ℝ)) ^ 4 ≤ _
    rw [div_pow, show Real.sqrt (D : ℝ) ^ 4 = (D : ℝ) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hD'.le], hi]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have hfi : (((a i : ℝ≥0) : ℝ)) ^ 4 = (f i x) ^ 4 := by
      change ‖f i x‖ ^ 4 = (f i x) ^ 4
      rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [hfi]
    exact Finset.single_le_sum (f := fun j => (f j x) ^ 4) (fun j _ => by positivity) (Finset.mem_univ i)
  have hm (i : Fin D) : Measurable (fun x => ENNReal.ofReal ((f i x) ^ 4)) :=
    ENNReal.measurable_ofReal.comp ((hf i).pow_const 4)
  calc (∫⁻ x, ENNReal.ofReal ((bohrGaussianDiagonalPrice f x) ^ 4) ∂μ)
      ≤ ∫⁻ x, (∑ i, ENNReal.ofReal ((f i x) ^ 4)) * ENNReal.ofReal (((D : ℝ) ^ 2)⁻¹) ∂μ := by
        apply lintegral_mono
        intro x
        have h := ENNReal.ofReal_le_ofReal (hdom x)
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)] at h
        exact h
    _ = (∑ i, ENNReal.ofReal (3 * (v i : ℝ) ^ 2)) * ENNReal.ofReal (((D : ℝ) ^ 2)⁻¹) := by
        rw [lintegral_mul_const _ (Finset.measurable_sum _ fun i _ => hm i),
          lintegral_finset_sum _ (fun i _ => hm i)]
        simp_rw [bohr_centered_gaussian_fourth μ _ (hf _) (v _) (hmap _)]
    _ ≤ (∑ _i : Fin D, ENNReal.ofReal (3 * (Λ : ℝ) ^ 2)) * ENNReal.ofReal (((D : ℝ) ^ 2)⁻¹) := by
        gcongr with i
        exact_mod_cast hv i
    _ = ENNReal.ofReal (3 * (Λ : ℝ) ^ 2 / (D : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg D),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [hD'.ne']

private theorem bohr_weighted_sum_fourth_price {ι : Type*} (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (has : Summable a) (y : ι → ℝ) (hy : Summable fun i => (y i) ^ 4 / a i ^ 3) :
    (Summable fun i => |y i|) ∧
      (∑' i, |y i|) ^ 4 ≤ (∑' i, a i) ^ 3 * (∑' i, (y i) ^ 4 / a i ^ 3) := by
  let S := ∑' i, a i
  let Q := ∑' i, (y i) ^ 4 / a i ^ 3
  have hn (i : ι) : 0 ≤ (y i) ^ 4 / a i ^ 3 := div_nonneg (by positivity) (pow_pos (ha i) 3).le
  have hS : 0 ≤ S := tsum_nonneg fun i => (ha i).le
  have hQ : 0 ≤ Q := tsum_nonneg hn
  let bound := S ^ 3 * Q
  have hb : 0 ≤ bound := mul_nonneg (pow_nonneg hS 3) hQ
  have hfin (s : Finset ι) : (∑ i ∈ s, |y i|) ^ 4 ≤ bound := by
    by_cases hne : s.Nonempty
    · have hp : 0 < ∑ i ∈ s, a i := Finset.sum_pos (fun i _ => ha i) hne
      have hcs1 : (∑ i ∈ s, |y i|) ^ 2 ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, (y i) ^ 2 / a i) := by
        have h := (div_le_iff₀ hp).mp (Finset.sq_sum_div_le_sum_sq_div s (fun i => |y i|)
          (fun i _ => ha i))
        simp only [sq_abs] at h
        linarith
      have hcs2 : (∑ i ∈ s, (y i) ^ 2 / a i) ^ 2 ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, (y i) ^ 4 / a i ^ 3) := by
        have h := (div_le_iff₀ hp).mp (Finset.sq_sum_div_le_sum_sq_div s (fun i => (y i) ^ 2 / a i)
          (fun i _ => ha i))
        have hrew : (∑ i ∈ s, ((y i) ^ 2 / a i) ^ 2 / a i) = ∑ i ∈ s, (y i) ^ 4 / a i ^ 3 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          field_simp [(ha i).ne']
        rw [hrew] at h
        linarith
      have hsq : (∑ i ∈ s, |y i|) ^ 4 ≤ (∑ i ∈ s, a i) ^ 3 * (∑ i ∈ s, (y i) ^ 4 / a i ^ 3) := by
        calc (∑ i ∈ s, |y i|) ^ 4 = ((∑ i ∈ s, |y i|) ^ 2) ^ 2 := by ring
          _ ≤ ((∑ i ∈ s, a i) * (∑ i ∈ s, (y i) ^ 2 / a i)) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) hcs1 2
          _ = (∑ i ∈ s, a i) ^ 2 * (∑ i ∈ s, (y i) ^ 2 / a i) ^ 2 := by ring
          _ ≤ (∑ i ∈ s, a i) ^ 2 * ((∑ i ∈ s, a i) * (∑ i ∈ s, (y i) ^ 4 / a i ^ 3)) :=
              mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
          _ = (∑ i ∈ s, a i) ^ 3 * (∑ i ∈ s, (y i) ^ 4 / a i ^ 3) := by ring
      refine hsq.trans ?_
      exact mul_le_mul (pow_le_pow_left₀ hp.le (has.sum_le_tsum s fun i _ => (ha i).le) 3)
        (hy.sum_le_tsum s fun i _ => hn i) (Finset.sum_nonneg fun i _ => hn i) (pow_nonneg hS 3)
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hne] using hb
  let B := Real.sqrt (Real.sqrt bound)
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hB4 : B ^ 4 = bound := by
    dsimp [B]
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hb]
  have hs' (s : Finset ι) : ∑ i ∈ s, |y i| ≤ B := by
    have hnn : 0 ≤ ∑ i ∈ s, |y i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    by_contra hlt
    push_neg at hlt
    have hpow : B ^ 4 < (∑ i ∈ s, |y i|) ^ 4 := pow_lt_pow_left₀ hlt hB_nn (by decide)
    linarith [hfin s, hB4]
  have H := summable_of_sum_le (fun i => abs_nonneg (y i)) hs'
  refine ⟨H, ?_⟩
  have ht_le : ∑' i, |y i| ≤ B := H.tsum_le_of_sum_le hs'
  calc (∑' i, |y i|) ^ 4 ≤ B ^ 4 := pow_le_pow_left₀ (tsum_nonneg fun _ => abs_nonneg _) ht_le 4
    _ = bound := hB4

/-- Countable weighted `L⁴` Hölder bound for the untruncated two-index Gaussian pair field,
requiring only marginal variance ceilings and no independence. -/
theorem bohr_gaussian_pair_field_fourth_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : ℕ × ℕ → Ω → ℝ) (hY : ∀ p, Measurable (Y p))
    (v : ℕ × ℕ → ℝ≥0) (V : ℝ≥0) {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (hmap : ∀ p, μ.map (Y p) = gaussianReal 0 (v p))
    (hv : ∀ p, (v p : ℝ) ≤ (V : ℝ) * t ^ (2 * p.1 + 2 * p.2)) :
    (∀ᵐ x ∂μ, Summable fun p => |Y p x|) ∧
      (∫⁻ x, ENNReal.ofReal ((∑' p, |Y p x|) ^ 4) ∂μ) ≤
        ENNReal.ofReal (3 * (V : ℝ) ^ 2 / (1 - t) ^ 8) := by
  let a (p : ℕ × ℕ) : ℝ := t ^ (p.1 + p.2)
  have ha (p : ℕ × ℕ) : 0 < a p := pow_pos ht _
  have has : Summable a := by
    have hg := summable_geometric_of_lt_one ht.le ht₁
    exact (hg.mul_of_nonneg hg (fun _ => pow_nonneg ht.le _) (fun _ => pow_nonneg ht.le _)).congr
      fun (p : ℕ × ℕ) => (pow_add t p.1 p.2).symm
  have hS_eq : ∑' p : ℕ × ℕ, a p = (1 - t)⁻¹ ^ 2 := by
    have hg := summable_geometric_of_lt_one ht.le ht₁
    have hprod := hg.tsum_mul_tsum hg (has.congr fun (p : ℕ × ℕ) => pow_add t p.1 p.2)
    rw [tsum_geometric_of_lt_one ht.le ht₁, ← pow_two] at hprod
    exact (tsum_congr fun (p : ℕ × ℕ) => pow_add t p.1 p.2).trans hprod.symm
  have hS_nn : 0 ≤ ∑' p, a p := tsum_nonneg fun p => (ha p).le
  let f (p : ℕ × ℕ) (x : Ω) : ℝ := (Y p x) ^ 4 / a p ^ 3
  let F (x : Ω) : ℝ≥0∞ := ∑' p, ENNReal.ofReal (f p x)
  have hn (p : ℕ × ℕ) (x : Ω) : 0 ≤ f p x := div_nonneg (by positivity) (pow_pos (ha p) 3).le
  have hm (p : ℕ × ℕ) : Measurable (fun x => ENNReal.ofReal (f p x)) :=
    ENNReal.measurable_ofReal.comp (((hY p).pow_const 4).div_const _)
  have hF : AEMeasurable F μ := AEMeasurable.ennreal_tsum fun p => (hm p).aemeasurable
  have hprice (p : ℕ × ℕ) :
      (∫⁻ x, ENNReal.ofReal (f p x) ∂μ) ≤ ENNReal.ofReal (3 * (V : ℝ) ^ 2 * a p) := by
    have hrew : (fun x => ENNReal.ofReal (f p x)) =
        fun x => ENNReal.ofReal ((Y p x) ^ 4) * ENNReal.ofReal ((a p ^ 3)⁻¹) := by
      funext x
      dsimp [f]
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
    rw [hrew]
    have hmi : Measurable (fun x => ENNReal.ofReal ((Y p x) ^ 4)) :=
      ENNReal.measurable_ofReal.comp ((hY p).pow_const 4)
    rw [lintegral_mul_const _ hmi, bohr_centered_gaussian_fourth μ _ (hY p) (v p) (hmap p),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hvsq : (v p : ℝ) ^ 2 ≤ (V : ℝ) ^ 2 * a p ^ 4 := by
      have h1 := pow_le_pow_left₀ (v p).coe_nonneg (hv p) 2
      refine h1.trans_eq ?_
      dsimp [a]
      rw [mul_pow, ← pow_mul, ← pow_mul]
      congr 2; omega
    calc 3 * (v p : ℝ) ^ 2 * (a p ^ 3)⁻¹
        ≤ 3 * ((V : ℝ) ^ 2 * a p ^ 4) * (a p ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvsq (by norm_num)) (by positivity)
      _ = 3 * (V : ℝ) ^ 2 * a p := by field_simp [(ha p).ne']
  have hFprice : (∫⁻ x, F x ∂μ) ≤ ENNReal.ofReal (3 * (V : ℝ) ^ 2 * ∑' p, a p) := by
    dsimp [F]
    rw [lintegral_tsum fun p => (hm p).aemeasurable]
    refine (ENNReal.tsum_le_tsum hprice).trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => by positivity) (has.mul_left _), tsum_mul_left]
  have haesum : ∀ᵐ x ∂μ, Summable (fun p => f p x) := by
    have hfin : (∫⁻ x, F x ∂μ) ≠ ∞ := (hFprice.trans_lt ENNReal.ofReal_lt_top).ne
    filter_upwards [ae_lt_top' hF hfin] with x hx
    let b (p : ℕ × ℕ) : ℝ≥0 := ⟨f p x, hn p x⟩
    have hb (p : ℕ × ℕ) : ((b p : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (f p x) :=
      ENNReal.ofReal_coe_nnreal.symm
    have hs_b : Summable (fun p => (b p : ℝ)) :=
      ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (by simpa only [hb] using hx.ne)
    exact hs_b
  refine ⟨haesum.mono fun x hx => (bohr_weighted_sum_fourth_price a ha has (fun p => Y p x) hx).1, ?_⟩
  have hdom : (∫⁻ x, ENNReal.ofReal ((∑' p, |Y p x|) ^ 4) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal ((∑' p, a p) ^ 3) * F x ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [haesum] with x hx
    have h := (bohr_weighted_sum_fourth_price a ha has (fun p => Y p x) hx).2
    have hle := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul (pow_nonneg hS_nn 3)] at hle
    have hts : ENNReal.ofReal (∑' p, (Y p x) ^ 4 / a p ^ 3) = F x :=
      ENNReal.ofReal_tsum_of_nonneg (fun p => hn p x) hx
    rw [hts] at hle
    exact hle
  refine hdom.trans ?_
  rw [lintegral_const_mul'' _ hF]
  refine (mul_le_mul_right hFprice _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg hS_nn 3), hS_eq]
  congr 1
  field_simp [(sub_pos.mpr ht₁).ne']

private theorem bohr_real_eLpNorm_four {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) :
    (eLpNorm f 4 μ) ^ 4 = ∫⁻ x, ENNReal.ofReal ((f x) ^ 4) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_mul_natCast, show (1 / (4 : ℝ)) * (4 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
  congr 1
  funext x
  rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _),
    show |f x| ^ 4 = (f x) ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]

private theorem bohr_real_eLpNorm4_le_from_fourth {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (h : (∫⁻ x, ENNReal.ofReal ((f x) ^ 4) ∂μ) ≤ ENNReal.ofReal (b ^ 4)) :
    eLpNorm f 4 μ ≤ ENNReal.ofReal b := by
  have h1 : (eLpNorm f 4 μ) ^ (4 : ℝ) ≤ (ENNReal.ofReal b) ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ENNReal.rpow_natCast,
      bohr_real_eLpNorm_four, ← ENNReal.ofReal_pow hb]
    exact h
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 4)).1 h1

private theorem bohr_joint_norm_fourth_price {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R F G : Ω → ℝ) (hF : Measurable F) (hG : Measurable G)
    (r b c : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hR : ∀ᵐ x ∂μ, 0 ≤ R x ∧ R x ≤ r + F x + G x)
    (hF₄ : (∫⁻ x, ENNReal.ofReal ((F x) ^ 4) ∂μ) ≤ ENNReal.ofReal (b ^ 4))
    (hG₄ : (∫⁻ x, ENNReal.ofReal ((G x) ^ 4) ∂μ) ≤ ENNReal.ofReal (c ^ 4)) :
    (∫⁻ x, ENNReal.ofReal ((R x) ^ 4) ∂μ) ≤ ENNReal.ofReal ((r + b + c) ^ 4) := by
  let base : Ω → ℝ := fun _ => r
  have hbase : eLpNorm base 4 μ = ENNReal.ofReal r := by
    rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero μ), measure_univ,
      ENNReal.one_rpow, mul_one, ← ofReal_norm_eq_enorm, Real.norm_of_nonneg hr]
  have h₁ := bohr_real_eLpNorm4_le_from_fourth μ F b hb hF₄
  have h₂ := bohr_real_eLpNorm4_le_from_fourth μ G c hc hG₄
  have hsum : eLpNorm (base + F + G) 4 μ ≤ ENNReal.ofReal (r + b + c) := by
    refine (eLpNorm_add_le (aestronglyMeasurable_const.add hF.aestronglyMeasurable)
      hG.aestronglyMeasurable (by norm_num)).trans ?_
    have h := (eLpNorm_add_le aestronglyMeasurable_const hF.aestronglyMeasurable
      (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans (add_le_add (le_of_eq hbase) h₁)
    exact (add_le_add h h₂).trans_eq
      (by rw [ENNReal.ofReal_add (add_nonneg hr hb) hc, ENNReal.ofReal_add hr hb])
  have hnorm : eLpNorm R 4 μ ≤ eLpNorm (base + F + G) 4 μ := by
    apply eLpNorm_mono_ae
    filter_upwards [hR] with x hx
    change ‖R x‖ ≤ ‖r + F x + G x‖
    rw [Real.norm_of_nonneg hx.1, Real.norm_of_nonneg (hx.1.trans hx.2)]
    exact hx.2
  rw [← bohr_real_eLpNorm_four, ENNReal.ofReal_pow (by positivity)]
  exact pow_le_pow_left' (hnorm.trans hsum) 4

set_option maxHeartbeats 1500000 in
/-- Source-wide dimension-uniform fourth coupling moment (`prop:cooling` (iii)) for the literal
assembled pair-transfer and winding-repaired coupling matrix `bohrNativePairCoupling`, under the
exact same source hypotheses as `bohr_native_pair_coupling_moment` and without independence. -/
theorem bohr_native_pair_coupling_fourth_moment {lam b₀ C_star p t : ℝ}
    (h : 0 < lam) (hC : 0 ≤ C_star) (hp : 0 ≤ p) (ht : 0 < t) (ht₁ : t < 1)
    (Λ V : ℝ≥0) :
    ∃ M₄ : ℝ, 0 < M₄ ∧ ∀ {W : Type*} [MeasurableSpace W] (μ : Measure W) [IsProbabilityMeasure μ]
      {D : ℕ}, 0 < D →
      ∀ (raw : W → Fin D → ℝ) (s : Fin D → ℝ),
      (∀ i, |s i / bohrRawRadius lam| ≤ 1) →
      ∀ (C_off : Matrix (Fin D) (Fin D) ℂ), ‖C_off‖ ≤ C_star →
      ∀ (R : ℕ → (Fin D → ℝ) → Fin D → Fin D → ℝ) (P : ℕ → ℝ),
      (∀ n, 0 ≤ P n ∧ P n ≤ p * (n + 1 : ℝ) * Real.exp (-(3 * lam / 2) * (n + 1 : ℝ))) →
      (∀ n (z : Fin D → ℝ), (∀ i, |z i / bohrRawRadius lam| ≤ 1) →
        ∀ C : Matrix (Fin D) (Fin D) ℂ, ‖bohrWindingSchur (R n z) C‖ ≤ P n * ‖C‖) →
      ∀ (η : Fin D → W → ℝ) (Y : ℕ × ℕ → W → ℝ)
        (vη : Fin D → ℝ≥0) (vY : ℕ × ℕ → ℝ≥0),
      (∀ i, Measurable (η i)) → (∀ q, Measurable (Y q)) →
      (∀ i, μ.map (η i) = ProbabilityTheory.gaussianReal 0 (vη i)) →
      (∀ q, μ.map (Y q) = ProbabilityTheory.gaussianReal 0 (vY q)) →
      (∀ i, vη i ≤ Λ) →
      (∀ q, (vY q : ℝ) ≤ (V : ℝ) * t ^ (2 * q.1 + 2 * q.2)) →
      (∫⁻ x, ENNReal.ofReal
        (‖bohrNativePairCoupling μ raw lam b₀ s C_off R η Y x‖ ^ 4) ∂μ) ≤
        ENNReal.ofReal (M₄ ^ 4) := by
  obtain ⟨_, _, _, CL, _, _, _, hCL, hL, _⟩ := bohr_ward_native_envelopes h
  let P_env (n : ℕ) : ℝ := p * (n + 1 : ℝ) * Real.exp (-(3 * lam / 2) * (n + 1 : ℝ))
  have hP_env_nonneg (n : ℕ) : 0 ≤ P_env n := by dsimp [P_env]; positivity
  have hsum_env : Summable (fun n : ℕ => (n + 1 : ℝ) ^ 2 * bohrWardModeClipPrice lam n * P_env n) :=
    bohr_winding_mode_price_summable (bohrWardModeClipPrice lam) P_env
      (fun n => (hL n).1) hP_env_nonneg p CL (lam / 2) lam hCL h (by linarith)
      (fun n => (hL n).2.trans (by linarith)) (fun _ => le_rfl)
  let A_env : ℝ := ∑' n : ℕ, (n + 1 : ℝ) ^ 2 * bohrWardModeClipPrice lam n * P_env n
  have hA_env : 0 ≤ A_env :=
    tsum_nonneg fun n => mul_nonneg (mul_nonneg (sq_nonneg _) (hL n).1) (hP_env_nonneg n)
  let B_star : ℝ := Real.exp (2 * bohrMehlerLogPrice lam) * C_star
  let R_star : ℝ := Real.exp (bohrMehlerLogPrice lam)
  have hB_star : 0 ≤ B_star := mul_nonneg (Real.exp_pos _).le hC
  have hR_star : 0 ≤ R_star := (Real.exp_pos _).le
  let c3 : ℝ := Real.sqrt (Real.sqrt 3)
  have hc3_nn : 0 ≤ c3 := Real.sqrt_nonneg _
  have hc3_pow : c3 ^ 4 = 3 := by
    dsimp [c3]
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  let M₄ : ℝ := max 1 (B_star * (1 + A_env) + R_star * (c3 * Real.sqrt (Λ : ℝ)) +
    B_star * (c3 * Real.sqrt (V : ℝ) / (1 - t) ^ 2))
  refine ⟨M₄, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro W _ μ _ D hD raw s hs C_off hCoff R P hP hR η Y vη vY hη hY hmapη hmapY hΛ hV
  have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  let a := bohrRawRadius lam
  let Lfac := bohrRawWallFactor (canonicalHeatQ lam)
  let aL := a * Lfac
  have hLfac : (1 : ℝ) ≤ Lfac := bohr_raw_wall_factor_ge_one (canonicalHeatQ lam)
  let z (x : W) := bohrNativeClippedSpectrum μ raw lam b₀ x
  let base (x : W) := bohrMehlerBaseMatrix lam (z x) s C_off
  let winding (x : W) := bohrWindingIncrement (bohrNativeAnnularModes μ raw lam x)
    (bohrWardModeClipPrice lam) (fun n => R n (z x)) (base x)
  let ratio (x : W) (i : Fin D) := bohrMehlerRatio lam (z x i) (z x i) (s i) (s i)
  have hsumP : Summable (fun n : ℕ => (n + 1 : ℝ) ^ 2 * bohrWardModeClipPrice lam n * P n) :=
    hsum_env.of_nonneg_of_le
      (fun n => mul_nonneg (mul_nonneg (sq_nonneg _) (hL n).1) (hP n).1)
      (fun n => mul_le_mul_of_nonneg_left (hP n).2 (mul_nonneg (sq_nonneg _) (hL n).1))
  have hsumP_le : (∑' n : ℕ, (n + 1 : ℝ) ^ 2 * bohrWardModeClipPrice lam n * P n) ≤ A_env :=
    hsumP.tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_left (hP n).2 (mul_nonneg (sq_nonneg _) (hL n).1))
      hsum_env
  have hscale_le : bohrLatentScale D ≤ 1 := by
    rw [bohr_latent_scale_exact hD]
    exact Real.rpow_le_one_of_one_le_of_nonpos hD1 (by norm_num)
  let Z := bohrGaussianDiagonalPrice η
  let Psum (x : W) : ℝ := ∑' q, |Y q x|
  have hZ : Measurable Z := by
    change Measurable (fun x => ‖(fun i => η i x)‖ / Real.sqrt (D : ℝ))
    exact ((measurable_pi_lambda _ hη).norm).div_const _
  have hPsum_meas : Measurable Psum := by
    have hm := Measurable.nnreal_tsum (fun q => (hY q).nnnorm)
    simpa only [Psum, NNReal.coe_tsum, coe_nnnorm, Real.norm_eq_abs] using hm.coe_nnreal_real
  have hZ4 : (∫⁻ x, ENNReal.ofReal ((R_star * Z x) ^ 4) ∂μ) ≤
      ENNReal.ofReal ((R_star * (c3 * Real.sqrt (Λ : ℝ))) ^ 4) := by
    have hmZ : Measurable fun x => ENNReal.ofReal ((Z x) ^ 4) :=
      ENNReal.measurable_ofReal.comp (hZ.pow_const 4)
    have hlhs : (∫⁻ x, ENNReal.ofReal ((R_star * Z x) ^ 4) ∂μ) =
        ENNReal.ofReal (R_star ^ 4) * ∫⁻ x, ENNReal.ofReal ((Z x) ^ 4) ∂μ := by
      simp_rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hR_star 4)]
      exact lintegral_const_mul _ hmZ
    rw [hlhs]
    refine (mul_le_mul_right (bohr_gaussian_diagonal_max_fourth_moment μ hD η hη vη Λ hΛ hmapη) _).trans ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hR_star 4)]
    apply ENNReal.ofReal_le_ofReal
    have hdiv : 3 * (Λ : ℝ) ^ 2 / (D : ℝ) ≤ 3 * (Λ : ℝ) ^ 2 := div_le_self (by positivity) hD1
    rw [show (R_star * (c3 * Real.sqrt (Λ : ℝ))) ^ 4 = R_star ^ 4 * (3 * (Λ : ℝ) ^ 2) by
      rw [mul_pow, mul_pow, hc3_pow, show Real.sqrt (Λ : ℝ) ^ 4 = (Λ : ℝ) ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt Λ.coe_nonneg]]]
    exact mul_le_mul_of_nonneg_left hdiv (pow_nonneg hR_star 4)
  obtain ⟨hPae, hPprice⟩ := bohr_gaussian_pair_field_fourth_moment μ Y hY vY V ht ht₁ hmapY hV
  have hP4 : (∫⁻ x, ENNReal.ofReal (((B_star / (D : ℝ)) * Psum x) ^ 4) ∂μ) ≤
      ENNReal.ofReal (((B_star / (D : ℝ)) * (c3 * Real.sqrt (V : ℝ) / (1 - t) ^ 2)) ^ 4) := by
    have hmP : Measurable fun x => ENNReal.ofReal ((Psum x) ^ 4) :=
      ENNReal.measurable_ofReal.comp (hPsum_meas.pow_const 4)
    have hBD_nn : 0 ≤ B_star / (D : ℝ) := div_nonneg hB_star hD'.le
    have hlhs : (∫⁻ x, ENNReal.ofReal (((B_star / (D : ℝ)) * Psum x) ^ 4) ∂μ) =
        ENNReal.ofReal ((B_star / (D : ℝ)) ^ 4) * ∫⁻ x, ENNReal.ofReal ((Psum x) ^ 4) ∂μ := by
      simp_rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hBD_nn 4)]
      exact lintegral_const_mul _ hmP
    rw [hlhs]
    refine (mul_le_mul_right hPprice _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hBD_nn 4)]
    congr 1
    have hc4 : (c3 * Real.sqrt (V : ℝ) / (1 - t) ^ 2) ^ 4 = 3 * (V : ℝ) ^ 2 / (1 - t) ^ 8 := by
      rw [div_pow, mul_pow, hc3_pow,
        show Real.sqrt (V : ℝ) ^ 4 = (V : ℝ) ^ 2 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt V.coe_nonneg],
        ← pow_mul]
    rw [mul_pow, hc4]
  have hpoint : ∀ᵐ x ∂μ,
      0 ≤ ‖bohrNativePairCoupling μ raw lam b₀ s C_off R η Y x‖ ∧
      ‖bohrNativePairCoupling μ raw lam b₀ s C_off R η Y x‖ ≤
        B_star * (1 + A_env) + R_star * Z x + (B_star / (D : ℝ)) * Psum x := by
    filter_upwards [hPae] with x hsumY
    have ha_pos : 0 < a := div_pos (by norm_num)
      (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h))))
    have hz_unit : ∀ i, |z x i / a| ≤ 1 := fun i => by
      rw [abs_div, abs_of_pos ha_pos, div_le_one ha_pos]
      unfold z bohrNativeClippedSpectrum bohrScalarModeClip
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hz_aL : ∀ i, |z x i / aL| ≤ 1 := fun i => by
      have hEq : z x i / aL = (z x i / a) / Lfac := by dsimp [aL]; rw [div_mul_eq_div_div]
      rw [hEq, abs_div, abs_of_pos (zero_lt_one.trans_le hLfac)]
      exact (div_le_self (abs_nonneg _) hLfac).trans (hz_unit i)
    have hbase_le : ‖base x‖ ≤ B_star :=
      (bohr_mehler_base_schur_bound h (z x) s hz_unit hs C_off).trans
        (mul_le_mul_of_nonneg_left hCoff (Real.exp_pos _).le)
    have hwind_le : ‖winding x‖ ≤ B_star * A_env := by
      have hw := bohr_winding_matrix_norm hD (bohrNativeAnnularModes μ raw lam x)
        (bohrWardModeClipPrice lam) P (fun n => R n (z x)) (base x)
        (fun n => (hL n).1) (fun n => hR n (z x) hz_unit (base x)) hsumP
      have hscale_nn : 0 ≤ bohrLatentScale D := by unfold bohrLatentScale; positivity
      calc ‖winding x‖ ≤ bohrLatentScale D * ‖base x‖ *
              (∑' n : ℕ, (n + 1 : ℝ) ^ 2 * bohrWardModeClipPrice lam n * P n) := hw
        _ ≤ 1 * B_star * A_env :=
            mul_le_mul (mul_le_mul hscale_le hbase_le (norm_nonneg _) zero_le_one)
              hsumP_le (tsum_nonneg fun n => mul_nonneg (mul_nonneg (sq_nonneg _) (hL n).1) (hP n).1)
              (mul_nonneg zero_le_one hB_star)
        _ = B_star * A_env := by ring
    have hratio_le : ∀ i, |ratio x i| ≤ R_star := fun i =>
      bohr_mehler_diagonal_ratio_bound h (hz_unit i) (hs i)
    have hdiag_le : ‖bohrPairDiagonal (fun i => η i x) (ratio x)‖ ≤ R_star * Z x := by
      have hZnn : 0 ≤ Z x := by dsimp [Z, bohrGaussianDiagonalPrice]; positivity
      rw [bohrPairDiagonal, Matrix.l2_opNorm_diagonal,
        pi_norm_le_iff_of_nonneg (mul_nonneg hR_star hZnn)]
      intro i
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      change |η i x| * |ratio x i| / Real.sqrt (D : ℝ) ≤
        R_star * (‖(fun j => η j x)‖ / Real.sqrt (D : ℝ))
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      rw [mul_comm R_star]
      exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (fun j : Fin D => η j x) i)
        (hratio_le i) (abs_nonneg _) (norm_nonneg _)
    have hpair_le : ‖bohrPairSchurIncrement aL (z x) (base x) (fun q => Y q x)‖ ≤
        (B_star / (D : ℝ)) * Psum x := by
      have hg := bohr_pair_schur_projective_bound aL (z x) hz_aL (base x) (fun q => Y q x) hsumY
      have hPnn : 0 ≤ Psum x := tsum_nonneg fun _ => abs_nonneg _
      exact hg.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbase_le hPnn) hD'.le).trans_eq
        (by rw [mul_div_right_comm]))
    refine ⟨norm_nonneg _, ?_⟩
    change ‖base x + winding x + bohrPairDiagonal (fun i => η i x) (ratio x) +
        bohrPairSchurIncrement aL (z x) (base x) (fun q => Y q x)‖ ≤ _
    have h1 := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hbase_le hwind_le))
        hdiag_le)) hpair_le)
    linarith
  have hjoint := bohr_joint_norm_fourth_price μ
    (fun x => ‖bohrNativePairCoupling μ raw lam b₀ s C_off R η Y x‖)
    (fun x => R_star * Z x) (fun x => (B_star / (D : ℝ)) * Psum x)
    (measurable_const.mul hZ) (measurable_const.mul hPsum_meas)
    (B_star * (1 + A_env)) (R_star * (c3 * Real.sqrt (Λ : ℝ)))
    ((B_star / (D : ℝ)) * (c3 * Real.sqrt (V : ℝ) / (1 - t) ^ 2))
    (by positivity) (by positivity) (by positivity) hpoint hZ4 hP4
  refine hjoint.trans (ENNReal.ofReal_le_ofReal ?_)
  have hstep : (B_star / (D : ℝ)) * (c3 * Real.sqrt (V : ℝ) / (1 - t) ^ 2) ≤
      B_star * (c3 * Real.sqrt (V : ℝ) / (1 - t) ^ 2) :=
    mul_le_mul_of_nonneg_right (div_le_self hB_star hD1) (by positivity)
  have hle : B_star * (1 + A_env) + R_star * (c3 * Real.sqrt (Λ : ℝ)) +
      (B_star / (D : ℝ)) * (c3 * Real.sqrt (V : ℝ) / (1 - t) ^ 2) ≤ M₄ :=
    (add_le_add_right hstep _).trans (le_max_right _ _)
  exact pow_le_pow_left₀ (by positivity) hle 4

set_option maxHeartbeats 1500000 in
/-- Unconditional discharge of the fourth-moment hypothesis of `bohr_tagged_rate_moments` and
`bohr_measurable_ensemble_conditional_limit` (`prop:cooling` (iii), fixed-`D` small-tick limit
`δ → 0⁺` first) on the literal assembled source coupling `selectedBohrCoupling (canonicalHeatQ lam)
(bohrNativePairCoupling ...)`. -/
theorem bohr_native_pair_tagged_conditional_limit
    {W : Type*} [MeasurableSpace W] {D : ℕ} (hD : 0 < D)
    (μ : Measure W) [IsProbabilityMeasure μ]
    {lam b₀ C_star p t g Ω : ℝ}
    (h : 0 < lam) (hC : 0 ≤ C_star) (hp : 0 ≤ p) (ht : 0 < t) (ht₁ : t < 1)
    (hΩ : 0 < Ω) (Λ V : ℝ≥0)
    (raw : W → Fin D → ℝ) (hraw : Measurable raw)
    (E : W → Fin D → ℝ) (hE : Measurable E)
    (ρ : W → Density (Fin D))
    (hρ_meas : ∀ i j, Measurable fun w => (ρ w).matrix i j)
    (s : Fin D → ℝ) (hs : ∀ i, |s i / bohrRawRadius lam| ≤ 1)
    (C_off : Matrix (Fin D) (Fin D) ℂ) (hCoff : ‖C_off‖ ≤ C_star)
    (R : ℕ → (Fin D → ℝ) → Fin D → Fin D → ℝ) (P : ℕ → ℝ)
    (hRmeas : ∀ n i j, Measurable fun v : Fin D → ℝ => R n v i j)
    (hP : ∀ n, 0 ≤ P n ∧ P n ≤ p * (n + 1 : ℝ) * Real.exp (-(3 * lam / 2) * (n + 1 : ℝ)))
    (hR : ∀ n (z : Fin D → ℝ), (∀ i, |z i / bohrRawRadius lam| ≤ 1) →
      ∀ C : Matrix (Fin D) (Fin D) ℂ, ‖bohrWindingSchur (R n z) C‖ ≤ P n * ‖C‖)
    (η : Fin D → W → ℝ) (Y : ℕ × ℕ → W → ℝ)
    (vη : Fin D → ℝ≥0) (vY : ℕ × ℕ → ℝ≥0)
    (hη : ∀ i, Measurable (η i)) (hY : ∀ q, Measurable (Y q))
    (hmapη : ∀ i, μ.map (η i) = ProbabilityTheory.gaussianReal 0 (vη i))
    (hmapY : ∀ q, μ.map (Y q) = ProbabilityTheory.gaussianReal 0 (vY q))
    (hΛ : ∀ i, vη i ≤ Λ)
    (hV : ∀ q, (vY q : ℝ) ≤ (V : ℝ) * t ^ (2 * q.1 + 2 * q.2))
    (tag₁ tag₂ : ℝ → ℝ) (hm₁ : Measurable tag₁) (hm₂ : Measurable tag₂)
    (htag₁ : ∀ x, tag₁ x ∈ Icc (0 : ℝ) 1) (htag₂ : ∀ x, tag₂ x ∈ Icc (0 : ℝ) 1) :
    let O (w : W) : Matrix (Fin D) (Fin D) ℂ :=
      selectedBohrCoupling (canonicalHeatQ lam) (bohrNativePairCoupling μ raw lam b₀ s C_off R η Y w)
    let M (δ : ℝ) (w : W) (tag : ℝ → ℝ) := bohrTagMap
      (fun ω => finiteEmissionOperations (E w) (O w) g Ω δ (some ω)) (fun ω => tag ω.val)
    let L (w : W) (tag : ℝ → ℝ) := bohrTagMap
      (bohrEmissionOperator (E w) (O w) g Ω) (fun ω => tag ω.val)
    let A δ := ∫ w, (M δ w tag₁ (ρ w).matrix).trace.re ∂μ
    let Q δ := ∫ w, (M δ w tag₂ (M δ w tag₁ (ρ w).matrix)).trace.re ∂μ
    let A₀ := ∫ w, (L w tag₁ (ρ w).matrix).trace.re ∂μ
    let Q₀ := ∫ w, (L w tag₂ (L w tag₁ (ρ w).matrix)).trace.re ∂μ
    0 < A₀ → (∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < A δ) ∧
      Tendsto (fun δ => (Q δ / A δ) / δ) (𝓝[>] (0 : ℝ)) (𝓝 (Q₀ / A₀)) := by
  letI : MeasurableSpace (Matrix (Fin D) (Fin D) ℂ) := borel _
  letI : BorelSpace (Matrix (Fin D) (Fin D) ℂ) := ⟨rfl⟩
  dsimp only
  let B (w : W) := bohrNativePairCoupling μ raw lam b₀ s C_off R η Y w
  let scale : ℝ := selectedBohrCouplingScale (canonicalHeatQ lam)
  let O (w : W) := selectedBohrCoupling (canonicalHeatQ lam) (B w)
  have hBmeas := bohr_native_pair_coupling_measurable (b₀ := b₀) h μ raw hraw s hs C_off R hRmeas η hη Y hY
  have hcast : Continuous (fun f : Fin D → Fin D → ℂ => (Matrix.of f : Matrix (Fin D) (Fin D) ℂ)) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  have hB_mat : Measurable B :=
    hcast.measurable.comp (measurable_pi_lambda _ fun i => measurable_pi_lambda _ (hBmeas.1 i))
  have hO_mat : Measurable O := hB_mat.const_smul (scale : ℂ)
  have hX_mat : Measurable (fun w => (ρ w).matrix) :=
    hcast.measurable.comp (measurable_pi_lambda _ fun i => measurable_pi_lambda _ (hρ_meas i))
  obtain ⟨M₄, hM₄, hMom4⟩ := bohr_native_pair_coupling_fourth_moment (b₀ := b₀) h hC hp ht ht₁ Λ V
  have hB_l4 : (∫⁻ w, ENNReal.ofReal (‖B w‖ ^ 4) ∂μ) ≤ ENNReal.ofReal (M₄ ^ 4) :=
    hMom4 μ hD raw s hs C_off hCoff R P hP hR η Y vη vY hη hY hmapη hmapY hΛ hV
  have hO_memLp : MemLp O 4 μ := by
    refine ⟨hO_mat.aestronglyMeasurable, ?_⟩
    have hnorm_O (w : W) : ‖O w‖ = |scale| * ‖B w‖ := by
      dsimp [O, selectedBohrCoupling]
      rw [norm_smul, Real.norm_eq_abs]
    have hLp : eLpNorm O 4 μ = eLpNorm (fun w => ‖O w‖) 4 μ := (eLpNorm_norm O).symm
    rw [hLp]
    have hpow : (eLpNorm (fun w => ‖O w‖) 4 μ) ^ 4 ≤
        ENNReal.ofReal ((|scale| * M₄) ^ 4) := by
      rw [bohr_real_eLpNorm_four]
      have hlhs : (∫⁻ w, ENNReal.ofReal (‖O w‖ ^ 4) ∂μ) =
          ENNReal.ofReal (|scale| ^ 4) * ∫⁻ w, ENNReal.ofReal (‖B w‖ ^ 4) ∂μ := by
        simp_rw [hnorm_O, mul_pow, ENNReal.ofReal_mul (pow_nonneg (abs_nonneg scale) 4)]
        exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (hBmeas.2.pow_const 4))
      rw [hlhs]
      exact (mul_le_mul_right hB_l4 _).trans_eq
        (by rw [← ENNReal.ofReal_mul (pow_nonneg (abs_nonneg scale) 4), ← mul_pow])
    have hle := bohr_real_eLpNorm4_le_from_fourth μ (fun w => ‖O w‖) (|scale| * M₄)
      (by positivity) (by rwa [← bohr_real_eLpNorm_four])
    exact hle.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hMom1, hMom2⟩ := bohr_tagged_rate_moments μ E O ρ g hΩ hE hO_mat hO_memLp
  exact bohr_measurable_ensemble_conditional_limit μ E O (fun w => (ρ w).matrix) g Ω tag₁ tag₂
    hE hO_mat hX_mat hm₁ hm₂ htag₁ htag₂ hMom1 hMom2

end FourthCouplingMomentReturn

/-! ### Section 4: Simple-Spectrum Tagged Rates, Generalized Block Transfer, & `o(D⁻¹)` Return -/

section TaggedBlockTransferAndAsymptotics

/-- Exact operator-to-sum identities for the infinitesimal one-tag and two-tag emission maps
on any simple (injective) energy spectrum `E` and diagonal input state `diagonal p`.
Connects `bohrTagMap` directly to the double and triple sums averaged over Haar blocks. -/
theorem bohr_simple_one_and_two_tag_rates {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (hE : Function.Injective E) (O : Matrix I I ℂ) (g Ω : ℝ)
    (hΩ : 0 < Ω) (tag₁ tag₂ : ℝ → ℝ) (p : I → ℝ) :
    let ρ : Matrix I I ℂ := Matrix.diagonal fun i => (p i : ℂ)
    let L (tag : ℝ → ℝ) := bohrTagMap (bohrEmissionOperator E O g Ω) (fun ω => tag ω.val)
    ((L tag₁ ρ).trace.re =
      ∑ i : I, ∑ j : I,
        (if 0 < E i - E j then
          p i * g ^ 2 * emissionBath Ω (E i - E j) * tag₁ (E i - E j) * Complex.normSq (O j i)
        else 0)) ∧
    ((L tag₂ (L tag₁ ρ)).trace.re =
      ∑ i : I, ∑ j : I, ∑ k : I,
        (if 0 < E i - E j ∧ 0 < E j - E k then
          p i * g ^ 4 * emissionBath Ω (E i - E j) * tag₁ (E i - E j) *
            emissionBath Ω (E j - E k) * tag₂ (E j - E k) *
            Complex.normSq (O j i) * Complex.normSq (O k j)
        else 0)) := by
  dsimp only
  let ρ : Matrix I I ℂ := Matrix.diagonal fun i => (p i : ℂ)
  let L (tag : ℝ → ℝ) := bohrTagMap (bohrEmissionOperator E O g Ω) (fun ω => tag ω.val)
  have hdiag (tag : ℝ → ℝ) (q : I → ℝ) :
      L tag (Matrix.diagonal fun i => (q i : ℂ)) =
        Matrix.diagonal fun j => ((∑ i : I,
          if 0 < E i - E j then
            q i * g ^ 2 * emissionBath Ω (E i - E j) * tag (E i - E j) * Complex.normSq (O j i)
          else 0 : ℝ) : ℂ) := by
    ext a b
    dsimp only [L]
    rw [bohr_tag_map_gap_formula]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · unfold bohrTagGapEntry
        dsimp only
        by_cases hw : 0 < E i - E a
        · rw [if_pos ⟨hw, rfl⟩, if_pos hw, Matrix.diagonal_apply_eq]
          have hb_nn : 0 ≤ emissionBath Ω (E i - E a) := by
            unfold emissionBath
            exact div_nonneg (le_max_right _ _) (add_nonneg hΩ.le (le_max_right _ _))
          have hsq : ((g * Real.sqrt (emissionBath Ω (E i - E a)) : ℝ) : ℂ) *
              star ((g * Real.sqrt (emissionBath Ω (E i - E a)) : ℝ) : ℂ) =
              ((g ^ 2 * emissionBath Ω (E i - E a) : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              show (g * Real.sqrt (emissionBath Ω (E i - E a))) *
                (g * Real.sqrt (emissionBath Ω (E i - E a))) =
                g ^ 2 * (Real.sqrt (emissionBath Ω (E i - E a)) ^ 2) by ring,
              Real.sq_sqrt hb_nn]
          have hO : O a i * star (O a i) = (Complex.normSq (O a i) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj]
          calc (tag (E i - E a) : ℂ) *
                (((g * Real.sqrt (emissionBath Ω (E i - E a)) : ℝ) : ℂ) * O a i * (q i : ℂ) *
                  star (((g * Real.sqrt (emissionBath Ω (E i - E a)) : ℝ) : ℂ) * O a i))
              = (q i : ℂ) * (tag (E i - E a) : ℂ) *
                ((((g * Real.sqrt (emissionBath Ω (E i - E a)) : ℝ) : ℂ) *
                  star ((g * Real.sqrt (emissionBath Ω (E i - E a)) : ℝ) : ℂ)) *
                  (O a i * star (O a i))) := by rw [StarMul.star_mul]; ring
            _ = (q i : ℂ) * (tag (E i - E a) : ℂ) *
                (((g ^ 2 * emissionBath Ω (E i - E a) : ℝ) : ℂ) * (Complex.normSq (O a i) : ℂ)) := by
                rw [hsq, hO]
            _ = ((q i * g ^ 2 * emissionBath Ω (E i - E a) * tag (E i - E a) * Complex.normSq (O a i) : ℝ) : ℂ) := by
                push_cast; ring
        · simp [hw]
      · intro j _ hji
        unfold bohrTagGapEntry
        simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
      · simp
    · rw [Matrix.diagonal_apply_ne _ hab]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      unfold bohrTagGapEntry
      by_cases hij : i = j
      · subst hij
        have hne : E i - E b ≠ E i - E a := fun h => hab (hE (by linarith)).symm
        simp [hne]
      · simp [Matrix.diagonal_apply_ne _ hij]
  have h1 : L tag₁ ρ = Matrix.diagonal fun j => ((∑ i : I,
      if 0 < E i - E j then
        p i * g ^ 2 * emissionBath Ω (E i - E j) * tag₁ (E i - E j) * Complex.normSq (O j i)
      else 0 : ℝ) : ℂ) := hdiag tag₁ p
  constructor
  · change (L tag₁ ρ).trace.re = _
    rw [h1, Matrix.trace_diagonal, Complex.re_sum]
    simp only [Complex.ofReal_re]
    exact Finset.sum_comm
  · change (L tag₂ (L tag₁ ρ)).trace.re = _
    rw [h1, hdiag tag₂, Matrix.trace_diagonal, Complex.re_sum]
    simp only [Complex.ofReal_re]
    have hinner (k j : I) :
        (if 0 < E j - E k then
          (∑ i : I, if 0 < E i - E j then
              p i * g ^ 2 * emissionBath Ω (E i - E j) * tag₁ (E i - E j) * Complex.normSq (O j i)
            else 0) * g ^ 2 * emissionBath Ω (E j - E k) * tag₂ (E j - E k) * Complex.normSq (O k j)
        else 0) =
        ∑ i : I, if 0 < E i - E j ∧ 0 < E j - E k then
          p i * g ^ 4 * emissionBath Ω (E i - E j) * tag₁ (E i - E j) *
            emissionBath Ω (E j - E k) * tag₂ (E j - E k) *
            Complex.normSq (O j i) * Complex.normSq (O k j)
        else 0 := by
      by_cases hjk : 0 < E j - E k
      · rw [if_pos hjk, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hij : 0 < E i - E j
        · rw [if_pos hij, if_pos ⟨hij, hjk⟩]; ring
        · rw [if_neg hij, if_neg (fun h => hij h.1)]; ring
      · rw [if_neg hjk]
        symm
        exact Finset.sum_eq_zero fun i _ => if_neg (fun h => hjk h.2)
    simp_rw [hinner]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]

/-- Independent three-cell Haar two-emission expectation with shared middle unitary `v ∈ U(V)`
and independent outer unitaries `u ∈ U(U)`, `w ∈ U(W)` (computed directly from `HaarRowMoments`). -/
def bohrThreeCellHaarRate {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq U] [DecidableEq V] [DecidableEq W]
    (Q : Matrix U V ℂ) (P : Matrix V W ℂ) (i : U) (j : V) (k : W) : ℂ :=
  letI : MeasurableSpace (Matrix U U ℂ) := borel _
  letI : MeasurableSpace (Matrix V V ℂ) := borel _
  letI : MeasurableSpace (Matrix W W ℂ) := borel _
  ∫ v, ∫ u, ∫ w,
    (Complex.normSq ((u.val * Q * v.valᴴ) i j) : ℂ) *
      (Complex.normSq ((v.val * P * w.valᴴ) j k) : ℂ)
      ∂(frameHaar (I := W)) ∂(frameHaar (I := U)) ∂(frameHaar (I := V))

/-- Centered trace covariance `C₄(Q, P) = Tr((A - (Tr A / n_V) I)(B - (Tr B / n_V) I))`
for `A = Qᴴ Q` and `B = P Pᴴ` on the shared middle block `V`. -/
def bohrBlockConnectedTrace {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq V] (Q : Matrix U V ℂ) (P : Matrix V W ℂ) : ℂ :=
  ((Qᴴ * Q) * (P * Pᴴ)).trace - (Qᴴ * Q).trace * (P * Pᴴ).trace / (Fintype.card V : ℂ)

/-- Generalized unequal-normalization three-term Haar block decomposition (`prop:cooling` (iii)):
for ARBITRARY rectangular blocks `Q : Matrix U V ℂ`, `P : Matrix V W ℂ` with arbitrary normalized
block densities `κ_Q = D * Tr(Qᴴ Q) / (n_U n_V)` and `κ_P = D * Tr(P Pᴴ) / (n_V n_W)` (removing
the unit-normalization restriction), proves:
1. `bohrBlockConnectedTrace Q P = Tr((Qᴴ Q - (Tr(Qᴴ Q)/n_V) • 1) * (P Pᴴ - (Tr(P Pᴴ)/n_V) • 1))`,
2. Exact 3-term split into scalar-pair baseline + `1/n_V²` pinched connected term − explicit
   `O(1 / (n_V² (n_V + 1)))` finite inverse-Gram remainder,
3. Exact weighted sum identity over arbitrary physical weights `weight : U → V → W → ℂ`. -/
theorem bohr_haar_two_emission_general_three_term_split
    {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq U] [DecidableEq V] [DecidableEq W]
    (Q : Matrix U V ℂ) (P : Matrix V W ℂ) (i : U) (j : V) (k : W)
    (D : ℕ) (hD : 0 < D) (weight : U → V → W → ℂ) :
    let nU : ℂ := Fintype.card U
    let nV : ℂ := Fintype.card V
    let nW : ℂ := Fintype.card W
    let κQ : ℂ := (D : ℂ) * (Qᴴ * Q).trace / (nU * nV)
    let κP : ℂ := (D : ℂ) * (P * Pᴴ).trace / (nV * nW)
    let C4 : ℂ := bohrBlockConnectedTrace Q P
    C4 = ((Qᴴ * Q - ((Qᴴ * Q).trace / nV) • (1 : Matrix V V ℂ)) *
          (P * Pᴴ - ((P * Pᴴ).trace / nV) • (1 : Matrix V V ℂ))).trace ∧
    bohrThreeCellHaarRate Q P i j k =
      (κQ * κP) / (D : ℂ) ^ 2 + C4 / (nU * nW * nV ^ 2) -
        C4 / (nU * nW * nV ^ 2 * (nV + 1)) ∧
    (∑ a : U, ∑ b : V, ∑ c : W,
        weight a b c * (bohrThreeCellHaarRate Q P a b c - (κQ * κP) / (D : ℂ) ^ 2)) =
      ((∑ a : U, ∑ b : V, ∑ c : W, weight a b c) / (nU * nV * nW)) *
        (C4 / nV - C4 / (nV * (nV + 1))) := by
  letI : Nonempty U := ⟨i⟩
  letI : Nonempty V := ⟨j⟩
  letI : Nonempty W := ⟨k⟩
  have hu : (Fintype.card U : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := U)).ne'
  have hv : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := V)).ne'
  have hw : (Fintype.card W : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := W)).ne'
  have hv₁ : (Fintype.card V : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Fintype.card V)
  have hD₀ : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hblock (a : U) (b : V) (c : W) :
      bohrThreeCellHaarRate Q P a b c =
        ((Qᴴ * Q).trace * (P * Pᴴ).trace + ((Qᴴ * Q) * (P * Pᴴ)).trace) /
          ((Fintype.card U : ℂ) * (Fintype.card W : ℂ) * (Fintype.card V : ℂ) *
            (Fintype.card V + 1)) := by
    letI : MeasurableSpace (Matrix U U ℂ) := borel _
    letI : BorelSpace (Matrix U U ℂ) := ⟨rfl⟩
    letI : MeasurableSpace (Matrix V V ℂ) := borel _
    letI : BorelSpace (Matrix V V ℂ) := ⟨rfl⟩
    letI : MeasurableSpace (Matrix W W ℂ) := borel _
    letI : BorelSpace (Matrix W W ℂ) := ⟨rfl⟩
    let A := Qᴴ * Q
    let B := P * Pᴴ
    let nU : ℂ := Fintype.card U
    let nW : ℂ := Fintype.card W
    let nV : ℂ := Fintype.card V
    let f (v : Matrix.unitaryGroup V ℂ) (u : Matrix.unitaryGroup U ℂ) :=
      (Complex.normSq ((u.val * Q * v.valᴴ) a b) : ℂ)
    let g (v : Matrix.unitaryGroup V ℂ) (w : Matrix.unitaryGroup W ℂ) :=
      (Complex.normSq ((v.val * P * w.valᴴ) b c) : ℂ)
    have hleft (v : Matrix.unitaryGroup V ℂ) :
        (∫ u, f v u ∂(frameHaar (I := U))) = (v.val * A * v.valᴴ) b b / nU := by
      simp only [f, Matrix.mul_assoc]
      rw [frameHaar_row_rectangular_rate, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [A, nU, Matrix.mul_assoc]
    have hright (v : Matrix.unitaryGroup V ℂ) :
        (∫ w, g v w ∂(frameHaar (I := W))) = (v.val * B * v.valᴴ) b b / nW := by
      have h (w : Matrix.unitaryGroup W ℂ) : g v w =
          (Complex.normSq ((w.val * (v.val * P)ᴴ) c b) : ℂ) := by
        dsimp only [g]
        rw [← Complex.normSq_conj ((v.val * P * w.valᴴ) b c)]
        congr 2
        change star ((v.val * P * w.valᴴ) b c) = (w.val * (v.val * P)ᴴ) c b
        rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
      simp_rw [h]
      rw [frameHaar_row_rectangular_rate, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul]
      simp only [B, nW, Matrix.mul_assoc]
    change (∫ v, ∫ u, ∫ w, f v u * g v w ∂(frameHaar (I := W))
      ∂(frameHaar (I := U)) ∂(frameHaar (I := V))) = _ / (nU * nW * nV * (nV + 1))
    simp_rw [integral_const_mul, hright, integral_mul_const, hleft]
    have hfactor (v : Matrix.unitaryGroup V ℂ) :
        (v.val * A * v.valᴴ) b b / nU * ((v.val * B * v.valᴴ) b b / nW) =
          ((v.val * A * v.valᴴ) b b * (v.val * B * v.valᴴ) b b) / (nU * nW) := by
      rw [div_mul_div_comm]
    simp_rw [hfactor, integral_div, frameHaar_row_quadratic_product]
    rw [div_div]
    congr 1
    dsimp only [nV]
    ring
  dsimp only
  have h1 : bohrBlockConnectedTrace Q P =
      ((Qᴴ * Q - ((Qᴴ * Q).trace / (Fintype.card V : ℂ)) • (1 : Matrix V V ℂ)) *
        (P * Pᴴ - ((P * Pᴴ).trace / (Fintype.card V : ℂ)) • (1 : Matrix V V ℂ))).trace := by
    let A := Qᴴ * Q
    let B := P * Pᴴ
    let α : ℂ := A.trace / (Fintype.card V : ℂ)
    let β : ℂ := B.trace / (Fintype.card V : ℂ)
    have htr1 : (1 : Matrix V V ℂ).trace = (Fintype.card V : ℂ) := by
      simp [Matrix.trace]
    have hexp : ((A - α • (1 : Matrix V V ℂ)) * (B - β • (1 : Matrix V V ℂ))).trace =
        (A * B).trace - β * A.trace - α * B.trace + α * β * (Fintype.card V : ℂ) := by
      rw [sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul, htr1]
      ring
    rw [hexp, bohrBlockConnectedTrace]
    dsimp only [α, β, A, B]
    field_simp [hv]
    ring
  have h2 (a : U) (b : V) (c : W) :
      bohrThreeCellHaarRate Q P a b c =
        ((D : ℂ) * (Qᴴ * Q).trace / ((Fintype.card U : ℂ) * (Fintype.card V : ℂ)) *
          ((D : ℂ) * (P * Pᴴ).trace / ((Fintype.card V : ℂ) * (Fintype.card W : ℂ)))) / (D : ℂ) ^ 2 +
        bohrBlockConnectedTrace Q P /
          ((Fintype.card U : ℂ) * (Fintype.card W : ℂ) * (Fintype.card V : ℂ) ^ 2) -
        bohrBlockConnectedTrace Q P /
          ((Fintype.card U : ℂ) * (Fintype.card W : ℂ) * (Fintype.card V : ℂ) ^ 2 *
            ((Fintype.card V : ℂ) + 1)) := by
    rw [hblock a b c, bohrBlockConnectedTrace]
    field_simp [hu, hv, hw, hv₁, hD₀]
    ring
  refine ⟨h1, h2 i j k, ?_⟩
  have hdiff (a : U) (b : V) (c : W) :
      bohrThreeCellHaarRate Q P a b c -
        ((D : ℂ) * (Qᴴ * Q).trace / ((Fintype.card U : ℂ) * (Fintype.card V : ℂ)) *
          ((D : ℂ) * (P * Pᴴ).trace / ((Fintype.card V : ℂ) * (Fintype.card W : ℂ)))) / (D : ℂ) ^ 2 =
        bohrBlockConnectedTrace Q P /
          ((Fintype.card U : ℂ) * (Fintype.card W : ℂ) * (Fintype.card V : ℂ) ^ 2) -
        bohrBlockConnectedTrace Q P /
          ((Fintype.card U : ℂ) * (Fintype.card W : ℂ) * (Fintype.card V : ℂ) ^ 2 *
            ((Fintype.card V : ℂ) + 1)) := by
    rw [h2 a b c]; ring
  simp_rw [hdiff, ← Finset.sum_mul]
  field_simp [hu, hv, hw, hv₁]

/-- Deterministic ordered energy-block partition decomposition of the two-tag triple sum
(`prop:cooling` (iii), carrying no conditioned source measure): given any monotone energy-block
assignment `blockOf : I → Fin m` (`E i > E j → blockOf i ≥ blockOf j`) with intra-block energy
spread `ΔE`, splits the exact two-tag rate into strictly descending distinct-block triples
(`blockOf i > blockOf j > blockOf k`, to which block-Haar averaging applies
`bohr_haar_two_emission_general_three_term_split` once a conditioned block-Haar law is supplied)
plus an explicit intra-block remainder bounded by `ΔE / Ω` times the bounded coupling fourth-order
weight. -/
theorem bohr_conditioned_block_partition_two_tag_split
    {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (E : I → ℝ) (O : Matrix I I ℂ) (g Ω ΔE : ℝ) (hΩ : 0 < Ω) (hΔE : 0 ≤ ΔE)
    (tag₁ tag₂ : ℝ → ℝ)
    (htag₁ : ∀ x, 0 ≤ tag₁ x ∧ tag₁ x ≤ 1) (htag₂ : ∀ x, 0 ≤ tag₂ x ∧ tag₂ x ≤ 1)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (blockOf : I → Fin m)
    (hmono : ∀ i j, 0 < E i - E j → blockOf j ≤ blockOf i)
    (hspread : ∀ i j, blockOf i = blockOf j → |E i - E j| ≤ ΔE) :
    let term (i j k : I) : ℝ :=
      if 0 < E i - E j ∧ 0 < E j - E k then
        p i * g ^ 4 * emissionBath Ω (E i - E j) * tag₁ (E i - E j) *
          emissionBath Ω (E j - E k) * tag₂ (E j - E k) *
          Complex.normSq (O j i) * Complex.normSq (O k j)
      else 0
    let distinctPart : ℝ :=
      ∑ i : I, ∑ j : I, ∑ k : I,
        if blockOf k < blockOf j ∧ blockOf j < blockOf i then term i j k else 0
    let intraPart : ℝ :=
      ∑ i : I, ∑ j : I, ∑ k : I,
        if ¬ (blockOf k < blockOf j ∧ blockOf j < blockOf i) then term i j k else 0
    (∑ i : I, ∑ j : I, ∑ k : I, term i j k) = distinctPart + intraPart ∧
    0 ≤ intraPart ∧
    intraPart ≤ (ΔE / Ω) *
      ∑ i : I, ∑ j : I, ∑ k : I,
        if (0 < E i - E j ∧ 0 < E j - E k) ∧ (blockOf i = blockOf j ∨ blockOf j = blockOf k) then
          p i * g ^ 4 * Complex.normSq (O j i) * Complex.normSq (O k j)
        else 0 := by
  dsimp only
  let term (i j k : I) : ℝ :=
    if 0 < E i - E j ∧ 0 < E j - E k then
      p i * g ^ 4 * emissionBath Ω (E i - E j) * tag₁ (E i - E j) *
        emissionBath Ω (E j - E k) * tag₂ (E j - E k) *
        Complex.normSq (O j i) * Complex.normSq (O k j)
    else 0
  have hbath_nn (x : ℝ) : 0 ≤ emissionBath Ω x := by
    unfold emissionBath
    exact div_nonneg (le_max_right _ _) (add_nonneg hΩ.le (le_max_right _ _))
  have hbath_le1 (x : ℝ) : emissionBath Ω x ≤ 1 := by
    unfold emissionBath
    exact (div_le_one (add_pos_of_pos_of_nonneg hΩ (le_max_right _ _))).mpr (by linarith)
  have hbath_lin (x : ℝ) (hx : 0 ≤ x) : emissionBath Ω x ≤ x / Ω := by
    unfold emissionBath
    rw [max_eq_left hx]
    exact div_le_div_of_nonneg_left hx hΩ (by linarith)
  have hterm_nn (i j k : I) : 0 ≤ term i j k := by
    dsimp [term]
    split_ifs
    · have h1 := hp i; have h2 := hbath_nn (E i - E j); have h3 := (htag₁ (E i - E j)).1
      have h4 := hbath_nn (E j - E k); have h5 := (htag₂ (E j - E k)).1
      have h6 := Complex.normSq_nonneg (O j i); have h7 := Complex.normSq_nonneg (O k j)
      positivity
    · exact le_rfl
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    by_cases h : blockOf k < blockOf j ∧ blockOf j < blockOf i <;> simp [h]
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => by
        by_cases h : ¬ (blockOf k < blockOf j ∧ blockOf j < blockOf i)
        · rw [if_pos h]; exact hterm_nn i j k
        · rw [if_neg h]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hstrict : blockOf k < blockOf j ∧ blockOf j < blockOf i
    · rw [if_neg (not_not.mpr hstrict)]
      split_ifs
      · have hpi := hp i; have h1 := Complex.normSq_nonneg (O j i)
        have h2 := Complex.normSq_nonneg (O k j)
        positivity
      · rw [mul_zero]
    · rw [if_pos hstrict]
      by_cases hpos : 0 < E i - E j ∧ 0 < E j - E k
      · have hle1 : blockOf j ≤ blockOf i := hmono i j hpos.1
        have hle2 : blockOf k ≤ blockOf j := hmono j k hpos.2
        have heq : blockOf i = blockOf j ∨ blockOf j = blockOf k := by
          by_contra hne
          push_neg at hne
          exact hstrict ⟨lt_of_le_of_ne hle2 (Ne.symm hne.2), lt_of_le_of_ne hle1 (Ne.symm hne.1)⟩
        rw [if_pos hpos, if_pos ⟨hpos, heq⟩]
        have hprod_le : emissionBath Ω (E i - E j) * tag₁ (E i - E j) *
            emissionBath Ω (E j - E k) * tag₂ (E j - E k) ≤ ΔE / Ω := by
          have hb1_le1 : emissionBath Ω (E i - E j) * tag₁ (E i - E j) ≤ emissionBath Ω (E i - E j) :=
            mul_le_of_le_one_right (hbath_nn _) (htag₁ _).2
          have hb2_le1 : emissionBath Ω (E j - E k) * tag₂ (E j - E k) ≤ emissionBath Ω (E j - E k) :=
            mul_le_of_le_one_right (hbath_nn _) (htag₂ _).2
          have hmul_le : emissionBath Ω (E i - E j) * tag₁ (E i - E j) *
              (emissionBath Ω (E j - E k) * tag₂ (E j - E k)) ≤
              emissionBath Ω (E i - E j) * emissionBath Ω (E j - E k) :=
            mul_le_mul hb1_le1 hb2_le1
              (mul_nonneg (hbath_nn _) (htag₂ _).1) (hbath_nn _)
          have hba : emissionBath Ω (E i - E j) * emissionBath Ω (E j - E k) ≤ ΔE / Ω := by
            rcases heq with hij | hjk
            · have hsp : E i - E j ≤ ΔE := (le_abs_self _).trans (hspread i j hij)
              calc emissionBath Ω (E i - E j) * emissionBath Ω (E j - E k)
                  ≤ emissionBath Ω (E i - E j) * 1 :=
                    mul_le_mul_of_nonneg_left (hbath_le1 _) (hbath_nn _)
                _ ≤ (E i - E j) / Ω := by rw [mul_one]; exact hbath_lin _ hpos.1.le
                _ ≤ ΔE / Ω := div_le_div_of_nonneg_right hsp hΩ.le
            · have hsp : E j - E k ≤ ΔE := (le_abs_self _).trans (hspread j k hjk)
              calc emissionBath Ω (E i - E j) * emissionBath Ω (E j - E k)
                  ≤ 1 * emissionBath Ω (E j - E k) :=
                    mul_le_mul_of_nonneg_right (hbath_le1 _) (hbath_nn _)
                _ ≤ (E j - E k) / Ω := by rw [one_mul]; exact hbath_lin _ hpos.2.le
                _ ≤ ΔE / Ω := div_le_div_of_nonneg_right hsp hΩ.le
          linarith
        have hcoeff_nn : 0 ≤ p i * g ^ 4 * Complex.normSq (O j i) * Complex.normSq (O k j) := by
          have := hp i; have := Complex.normSq_nonneg (O j i); have := Complex.normSq_nonneg (O k j)
          positivity
        calc p i * g ^ 4 * emissionBath Ω (E i - E j) * tag₁ (E i - E j) *
              emissionBath Ω (E j - E k) * tag₂ (E j - E k) *
              Complex.normSq (O j i) * Complex.normSq (O k j)
            = (emissionBath Ω (E i - E j) * tag₁ (E i - E j) *
                emissionBath Ω (E j - E k) * tag₂ (E j - E k)) *
              (p i * g ^ 4 * Complex.normSq (O j i) * Complex.normSq (O k j)) := by ring
          _ ≤ (ΔE / Ω) * (p i * g ^ 4 * Complex.normSq (O j i) * Complex.normSq (O k j)) :=
              mul_le_mul_of_nonneg_right hprod_le hcoeff_nn
      · dsimp [term]
        rw [if_neg hpos, if_neg (fun h => hpos h.1), mul_zero]

/-- Exact finite-`D` quotient remainder identity and `o(D⁻¹)` asymptotic return for the
infinitesimal conditional two-emission rate (`prop:cooling` (iii), `app_g.tex:279-283`):
given the finite-`D` small-tick limits `A_D, Q_D` (`lim_{δ → 0⁺}` from
`bohr_native_pair_tagged_conditional_limit`) satisfying
`A_D = A₀ + r_A(D)` (`A₀ > 0`, `D * r_A(D) → 0`) and
`Q_D = Q₀ + C_χ / D + r_pair(D) + r_conn(D) + r_gram(D)` where the scalar-pair and connected-kernel
errors are `o(D⁻¹)` and the inverse-Gram remainder satisfies `|r_gram(D)| ≤ K / (D * n_min(D))`
with `n_min(D) → ∞`, proves:
1. `∀ᶠ D, 0 < A_D`,
2. Exact finite-`D` remainder identity,
3. `D * (Q_D / A_D - (Q₀ / A₀ + C_χ / (D * A₀))) → 0` as `D → ∞`. -/
theorem bohr_tagged_conditional_rate_o_inv_D_return
    (A Q r_pair r_conn r_gram n_min : ℕ → ℝ)
    {A₀ Q₀ C_χ K : ℝ} (hA₀ : 0 < A₀)
    (hA_err : Tendsto (fun D : ℕ => (D : ℝ) * (A D - A₀)) atTop (𝓝 0))
    (hQ_eq : ∀ D : ℕ, 0 < D →
      Q D = Q₀ + C_χ / (D : ℝ) + r_pair D + r_conn D + r_gram D)
    (hr_pair : Tendsto (fun D : ℕ => (D : ℝ) * r_pair D) atTop (𝓝 0))
    (hr_conn : Tendsto (fun D : ℕ => (D : ℝ) * r_conn D) atTop (𝓝 0))
    (hn_pos : ∀ᶠ D : ℕ in atTop, 0 < n_min D)
    (hn_top : Tendsto n_min atTop atTop)
    (hr_gram : ∀ᶠ D : ℕ in atTop, |r_gram D| ≤ K / ((D : ℝ) * n_min D)) :
    (∀ᶠ D : ℕ in atTop, 0 < A D) ∧
    (∀ D : ℕ, 0 < D → A D ≠ 0 →
      Q D / A D - (Q₀ / A₀ + C_χ / ((D : ℝ) * A₀)) =
        ((D : ℝ) * (r_pair D + r_conn D + r_gram D) -
          (Q₀ / A₀) * ((D : ℝ) * (A D - A₀)) -
          (C_χ / A₀) * (A D - A₀)) / ((D : ℝ) * A D)) ∧
    Tendsto (fun D : ℕ => (D : ℝ) * (Q D / A D - (Q₀ / A₀ + C_χ / ((D : ℝ) * A₀))))
      atTop (𝓝 0) := by
  have hA_tendsto : Tendsto A atTop (𝓝 A₀) := by
    have hdiv : Tendsto (fun D : ℕ => ((D : ℝ) * (A D - A₀)) * ((D : ℝ)⁻¹)) atTop (𝓝 (0 * 0)) :=
      hA_err.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at hdiv
    have hdiff : Tendsto (fun D : ℕ => A D - A₀) atTop (𝓝 0) := by
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with D hD
      have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
      field_simp [hD']
    simpa using hdiff.add_const A₀
  have hA_pos : ∀ᶠ D : ℕ in atTop, 0 < A D :=
    hA_tendsto.eventually (lt_mem_nhds hA₀)
  have hgram_o : Tendsto (fun D : ℕ => (D : ℝ) * r_gram D) atTop (𝓝 0) := by
    have hbd : Tendsto (fun D : ℕ => K / n_min D) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hn_top).const_mul K
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [eventually_gt_atTop (0 : ℕ), hn_pos, hr_gram] with D hD hn hg
    have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hD']
    calc (D : ℝ) * |r_gram D| ≤ (D : ℝ) * (K / ((D : ℝ) * n_min D)) :=
          mul_le_mul_of_nonneg_left hg hD'.le
      _ = K / n_min D := by field_simp [hD'.ne', hn.ne']
  have hid (D : ℕ) (hD : 0 < D) (hAD : A D ≠ 0) :
      Q D / A D - (Q₀ / A₀ + C_χ / ((D : ℝ) * A₀)) =
        ((D : ℝ) * (r_pair D + r_conn D + r_gram D) -
          (Q₀ / A₀) * ((D : ℝ) * (A D - A₀)) -
          (C_χ / A₀) * (A D - A₀)) / ((D : ℝ) * A D) := by
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [hQ_eq D hD]
    field_simp [hD', hA₀.ne', hAD]
    ring
  refine ⟨hA_pos, hid, ?_⟩
  have hnum : Tendsto (fun D : ℕ =>
      (D : ℝ) * (r_pair D + r_conn D + r_gram D) -
        (Q₀ / A₀) * ((D : ℝ) * (A D - A₀)) -
        (C_χ / A₀) * (A D - A₀)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun D : ℕ => (D : ℝ) * (r_pair D + r_conn D + r_gram D)) atTop (𝓝 0) := by
      have h := (hr_pair.add hr_conn).add hgram_o
      simp only [add_zero] at h
      exact h.congr fun D => by ring
    have h2 : Tendsto (fun D : ℕ => (Q₀ / A₀) * ((D : ℝ) * (A D - A₀))) atTop (𝓝 0) := by
      simpa using hA_err.const_mul (Q₀ / A₀)
    have h3 : Tendsto (fun D : ℕ => (C_χ / A₀) * (A D - A₀)) atTop (𝓝 0) := by
      simpa using (by simpa using hA_tendsto.sub_const A₀ : Tendsto (fun D => A D - A₀) atTop (𝓝 0)).const_mul (C_χ / A₀)
    simpa using (h1.sub h2).sub h3
  have hq : Tendsto (fun D : ℕ =>
      ((D : ℝ) * (r_pair D + r_conn D + r_gram D) -
        (Q₀ / A₀) * ((D : ℝ) * (A D - A₀)) -
        (C_χ / A₀) * (A D - A₀)) / A D) atTop (𝓝 0) := by
    simpa [zero_div] using hnum.div hA_tendsto hA₀.ne'
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), hA_pos] with D hD hAD
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [hid D hD hAD.ne']
  field_simp [hD', hAD.ne']

end TaggedBlockTransferAndAsymptotics

#print axioms bohr_quantum_vs_classical_record_bound
#print axioms bohr_growing_source_clipping_record_tendsto_zero
#print axioms bohr_discrete_tick_to_continuous_semigroup_bound
#print axioms bohr_discrete_tick_to_continuous_semigroup_tendsto_zero
#print axioms bohr_raw_q_density_angle_pullback
#print axioms canonical_q_gamma_mod_sq_two_eq
#print axioms bohr_mehler_scaled_kernel_exact_qgamma
#print axioms bohr_mehler_drop_rate_uniform_tendsto_gamma
#print axioms bohr_mehler_drop_rate_L1_row_tendsto_gamma
#print axioms bohr_banach_algebra_duhamel_bound
#print axioms bohr_downward_generator_contraction
#print axioms bohr_mehler_to_gamma_semigroup_convergence_and_frequency_return
#print axioms bohr_finite_source_to_mehler_generator_and_semigroup_tendsto
#print axioms bohr_centered_gaussian_fourth
#print axioms bohr_gaussian_diagonal_max_fourth_moment
#print axioms bohr_gaussian_pair_field_fourth_moment
#print axioms bohr_native_pair_coupling_fourth_moment
#print axioms bohr_native_pair_tagged_conditional_limit
#print axioms bohr_simple_one_and_two_tag_rates
#print axioms bohr_haar_two_emission_general_three_term_split
#print axioms bohr_conditioned_block_partition_two_tag_split
#print axioms bohr_tagged_conditional_rate_o_inv_D_return

end SixBirdsBH.Replica.Gravitational
