import SixBirdsBH.Replica.Gravitational.WallExclusion
import SixBirdsBH.Replica.Gravitational.WallSwapKernel
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# M4A Transport, Semigroup Displacement, and Quantitative Native Comparison

Connects `WallExclusion` and `WallSwapKernel` to the literal M3 physical interchange
law (`physicalSwapRates`, `physicalInterchangeMeasure`, `factoryMeanCount`, `factoryOccTol`,
`occAdmitted`), and proves both semigroup returns required by M4B and M4C:

- **Physical occupancy return:** exact generator `tagGen P = P - 1`, exact mean count
  identification `factoryMeanCount`, uniform cell floor `(1 - e^{-c_q}) D θ / (J₀ J)`,
  and superpolynomial decay of `Pr(¬ occAdmitted)` under the original slow schedule.
- **Return A (Integrated displacement):** scalar quadratic-form semigroup inequality
  `(1 / D) ∑_{i,j} S_{ij} (x_i - x_j)² ≤ (τ / D) ∑_{i,j} P_{ij} (x_i - x_j)²`, yielding
  the `C_q τ (b + Δ_D²)` bound via `WallSwapKernel.physicalSwapRates_displacement_sum`.
- **Spectral & semigroup bridge:** exact `q`-Hermite spectral expansion of `mehlerKernel`
  via `canonical_q_circle_mehler_eigen`, `canonical_q_hermite_triple_mean`, and Weierstrass
  density on `([-a, a], qLaw hl)`, giving the exact continuous semigroup `T_b T_s = T_{b+s}`,
  the `C_q b⁻⁵` spatial Lipschitz bound, and the second-order time Taylor bound.
- **Return B (Quantitative native transition comparison):** inductive spatial cell-averaging
  discretization `|D (P^m)_{ij} - D² ∫_{I_i×I_j} k_{mb} dμ_q²| ≤ (m - 1) L_b Δ_D`,
  Poissonization explicitly pricing the zero atom `D e^{-τ}`, the low-count tail `1 ≤ N < τ/2`,
  and the typical counts `N ≥ τ/2` with `E[N - τ] = 0` first-order cancellation, and the
  exact `J₀ J`-free relative error bound on joint old/new cells.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology BigOperators
open scoped Matrix
open SixBirdsBH.Replica
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.MarkedLimit
open SixBirdsBH.Replica.Gravitational.SourceLimit
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

namespace SixBirdsBH.Replica.Gravitational.WallFactory

set_option maxHeartbeats 650000

local instance {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
local instance {D : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩
local instance : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩

/-- Chosen positive quantile-width constant `C_w(λ)` witnessing `width hl hD i ≤ C_w D^{-2/3}`. -/
def quantileWidthConst {lam : ℝ} (hl : 0 < lam) : ℝ :=
  Classical.choose (quantile_width_le_pow hl)

theorem quantileWidthConst_pos {lam : ℝ} (hl : 0 < lam) : 0 < quantileWidthConst hl :=
  (Classical.choose_spec (quantile_width_le_pow hl)).1

theorem width_le_quantileWidthConst {lam : ℝ} (hl : 0 < lam) {D : ℕ} (hD : 0 < D) (i : Fin D) :
    width hl hD i ≤ quantileWidthConst hl * ((D : ℝ) ^ (-(2 / 3 : ℝ))) := by
  simpa [quantileWidthConst, neg_div] using (Classical.choose_spec (quantile_width_le_pow hl)).2 hD i

/-! ## Section 1: Physical Specialization of `WallExclusion` + `WallSwapKernel` -/

section PhysicalSpecialization

/-- Original slow-schedule transition time `θ_D` (Astra M4A §3). -/
def slowScheduleTheta (ε_total : ℝ) (D : ℕ) : ℝ :=
  max (1 / Real.log (Real.log ((D : ℝ) + Real.exp (Real.exp 2))))
      (1 / Real.log (Real.exp 1 + 1 / ε_total))

/-- Original slow-schedule Poisson clock `τ_D = 4 log(D + e)`. -/
def slowScheduleTau (D : ℕ) : ℝ :=
  4 * Real.log ((D : ℝ) + Real.exp 1)

/-- Original slow-schedule step time `b_D = θ_D / τ_D`. -/
def slowScheduleB (ε_total : ℝ) (D : ℕ) : ℝ :=
  slowScheduleTheta ε_total D / slowScheduleTau D

theorem slowScheduleTau_pos (D : ℕ) : 0 < slowScheduleTau D := by
  unfold slowScheduleTau
  have h1 : (1 : ℝ) < (D : ℝ) + Real.exp 1 := by
    have he : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hD : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    linarith
  exact mul_pos (by norm_num) (Real.log_pos h1)

theorem slowScheduleTau_ge_four (D : ℕ) : 4 ≤ slowScheduleTau D := by
  unfold slowScheduleTau
  have h1 : Real.exp 1 ≤ (D : ℝ) + Real.exp 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) D]
  have hlog : (1 : ℝ) ≤ Real.log ((D : ℝ) + Real.exp 1) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((D : ℝ) + Real.exp 1) := Real.log_le_log (Real.exp_pos 1) h1
  linarith

theorem slowScheduleTheta_pos {ε_total : ℝ} (_hε : 0 < ε_total) (D : ℕ) :
    0 < slowScheduleTheta ε_total D := by
  unfold slowScheduleTheta
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  have hD : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have h1 : Real.exp 1 < Real.exp (Real.exp 2) := by
    apply Real.exp_lt_exp.mpr
    have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
    linarith
  have h2 : (1 : ℝ) < Real.log ((D : ℝ) + Real.exp (Real.exp 2)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log ((D : ℝ) + Real.exp (Real.exp 2)) := Real.log_lt_log (Real.exp_pos 1) (by linarith)
  exact one_div_pos.mpr (Real.log_pos h2)

theorem slowScheduleTheta_le_one {ε_total : ℝ} (hε : 0 < ε_total) (D : ℕ) :
    slowScheduleTheta ε_total D ≤ 1 := by
  unfold slowScheduleTheta
  refine max_le ?_ ?_
  · have hD : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    have h2 : Real.exp 2 ≤ Real.log ((D : ℝ) + Real.exp (Real.exp 2)) := by
      calc Real.exp 2 = Real.log (Real.exp (Real.exp 2)) := (Real.log_exp (Real.exp 2)).symm
        _ ≤ Real.log ((D : ℝ) + Real.exp (Real.exp 2)) := Real.log_le_log (Real.exp_pos _) (by linarith)
    have h3 : (2 : ℝ) ≤ Real.log (Real.log ((D : ℝ) + Real.exp (Real.exp 2))) := by
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log (Real.log ((D : ℝ) + Real.exp (Real.exp 2))) := Real.log_le_log (Real.exp_pos 2) h2
    rw [div_le_one (by linarith)]
    linarith
  · have h1 : Real.exp 1 ≤ Real.exp 1 + 1 / ε_total := by
      have : 0 < 1 / ε_total := one_div_pos.mpr hε
      linarith
    have hlog : (1 : ℝ) ≤ Real.log (Real.exp 1 + 1 / ε_total) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 + 1 / ε_total) := Real.log_le_log (Real.exp_pos 1) h1
    rw [div_le_one (by linarith)]
    exact hlog

theorem slowScheduleTheta_ge_inv_loglog (ε_total : ℝ) (D : ℕ) :
    (Real.log (Real.log ((D : ℝ) + Real.exp (Real.exp 2))))⁻¹ ≤ slowScheduleTheta ε_total D := by
  unfold slowScheduleTheta
  rw [← one_div]
  exact le_max_left _ _

theorem slowScheduleB_pos {ε_total : ℝ} (hε : 0 < ε_total) (D : ℕ) :
    0 < slowScheduleB ε_total D :=
  div_pos (slowScheduleTheta_pos hε D) (slowScheduleTau_pos D)

theorem slowScheduleB_le_one {ε_total : ℝ} (hε : 0 < ε_total) (D : ℕ) :
    slowScheduleB ε_total D ≤ 1 := by
  unfold slowScheduleB
  rw [div_le_one (slowScheduleTau_pos D)]
  exact (slowScheduleTheta_le_one hε D).trans (by linarith [slowScheduleTau_ge_four D])

theorem slowSchedule_tau_mul_b (ε_total : ℝ) (D : ℕ) :
    slowScheduleTau D * slowScheduleB ε_total D = slowScheduleTheta ε_total D := by
  unfold slowScheduleB
  exact mul_div_cancel₀ _ (slowScheduleTau_pos D).ne'

/-- On normalized `physicalSwapRates`, the continuous-time one-tag generator is literally `P - 1`. -/
theorem physical_tagGen_eq_sub_one {lam b : ℝ} (hl : 0 < lam) (hb : 0 < b)
    {D : ℕ} (hD : 0 < D) :
    tagGen (physicalSwapRates lam b D) = Matrix.of (physicalSwapRates lam b D) - 1 := by
  ext i j
  simp only [tagGen, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hsum := physicalSwapRates_row_sum hl hb hD i
    have hsplit : ∑ k : Fin D, physicalSwapRates lam b D i k =
        physicalSwapRates lam b D i i +
        ∑ k ∈ Finset.univ.erase i, physicalSwapRates lam b D i k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have herase : (∑ k : Fin D, if k ≠ i then physicalSwapRates lam b D i k else 0) =
        ∑ k ∈ Finset.univ.erase i, physicalSwapRates lam b D i k := by
      rw [← Finset.sum_filter]
      congr 1; ext k; simp [Finset.mem_erase]
    linarith
  · simp [hij]

/-- Exact uniformization of `tagSemigroup (physicalSwapRates lam b D) τ` as a Poisson mixture
of powers of the stochastic matrix `P = Matrix.of (physicalSwapRates lam b D)`. -/
theorem physical_tagSemigroup_eq_poisson_pow {lam b τ : ℝ} (hl : 0 < lam) (hb : 0 < b)
    {D : ℕ} (hD : 0 < D) (i j : Fin D) :
    tagSemigroup (physicalSwapRates lam b D) τ i j =
      ∑' n : ℕ, poissonWeight τ n * ((Matrix.of (physicalSwapRates lam b D)) ^ n) i j := by
  unfold tagSemigroup
  rw [physical_tagGen_eq_sub_one hl hb hD]
  exact matrix_exp_uniformization_entry (Matrix.of (physicalSwapRates lam b D)) τ i j

/-- Exact identification of the literal M3 `factoryMeanCount` via `tagSemigroup`. -/
theorem physical_factoryMeanCount_eq_tagSemigroup {lam c : ℝ} (_hl : 0 < lam)
    (b τ : ℕ → ℝ) (d k : ℕ → ℕ) (i : ℕ)
    (hJ₀D : 2 ^ k i ∣ 2 ^ d i) (hJD : slotsAt c (2 ^ d i) (2 ^ k i) ∣ 2 ^ d i)
    (hτ : 0 ≤ τ i) (α : Fin (2 ^ k i)) (a : Fin (slotsAt c (2 ^ d i) (2 ^ k i))) :
    factoryMeanCount lam (c := c) b τ d k i (α, a) =
      ∑ p ∈ oldCellSet (2 ^ d i) (2 ^ k i) α,
        ∑ q ∈ newCellSet (2 ^ d i) (slotsAt c (2 ^ d i) (2 ^ k i)) a,
          tagSemigroup (physicalSwapRates lam (b i) (2 ^ d i)) (τ i) p q := by
  unfold factoryMeanCount physicalInterchangeMeasure
  exact interchangeMeanCount_eq_tagSemigroup (Nat.two_pow_pos (d i)) (Nat.two_pow_pos (k i))
    (slotsAt_pos (c := c) (D := 2 ^ d i) (Nat.two_pow_pos (k i))) hJ₀D hJD
    (physicalSwapRates_symm lam (b i) (2 ^ d i))
    (physicalSwapRates_nonneg lam (b i) (2 ^ d i)) hτ α a

/-- Uniform lower bound on the literal M3 `factoryMeanCount` for `0 < b i ≤ 1`, `0 < τ i`,
`τ i * b i ≤ 1`. -/
theorem physical_factoryMeanCount_ge_floor {lam c : ℝ} (hl : 0 < lam)
    (b τ : ℕ → ℝ) (d k : ℕ → ℕ) (i : ℕ)
    (hb0 : 0 < b i) (hb1 : b i ≤ 1) (hτ : 0 < τ i) (hθ1 : τ i * b i ≤ 1)
    (hJ₀D : 2 ^ k i ∣ 2 ^ d i) (hJD : slotsAt c (2 ^ d i) (2 ^ k i) ∣ 2 ^ d i)
    (α : Fin (2 ^ k i)) (a : Fin (slotsAt c (2 ^ d i) (2 ^ k i))) :
    (1 - Real.exp (-mehlerLowerConst lam)) * ((2 ^ d i : ℕ) : ℝ) * (τ i * b i) /
        (((2 ^ k i : ℕ) : ℝ) * ((slotsAt c (2 ^ d i) (2 ^ k i) : ℕ) : ℝ)) ≤
      factoryMeanCount lam (c := c) b τ d k i (α, a) := by
  unfold factoryMeanCount physicalInterchangeMeasure
  have hθ0 : 0 < τ i * b i := mul_pos hτ hb0
  exact interchangeMeanCount_ge_floor (Nat.two_pow_pos (d i)) (Nat.two_pow_pos (k i))
    (slotsAt_pos (c := c) (D := 2 ^ d i) (Nat.two_pow_pos (k i))) hJ₀D hJD
    (physicalSwapRates_symm lam (b i) (2 ^ d i))
    (physicalSwapRates_nonneg lam (b i) (2 ^ d i))
    (mehlerLowerConst_pos hl) hθ0 hθ1 hτ
    (fun p q => by
      have hdiv : τ i * b i / τ i = b i := by field_simp [hτ.ne']
      rw [hdiv]
      exact physicalSwapRates_ge_lower hl hb0 hb1 (Nat.two_pow_pos (d i)) p q)
    (α, a)

/-- Explicit non-asymptotic probability tail for the literal M3 `occAdmitted` complement under
`physicalInterchangeMeasure`, `factoryOccTol`, and `factoryMeanCount`. -/
theorem physical_occAdmitted_compl_prob_le {lam c : ℝ} (hl : 0 < lam)
    (b τ : ℕ → ℝ) (d k : ℕ → ℕ) (i : ℕ)
    (hb0 : 0 < b i) (hb1 : b i ≤ 1) (hτ : 0 < τ i) (hθ1 : τ i * b i ≤ 1)
    (hJ₀D : 2 ^ k i ∣ 2 ^ d i) (hJD : slotsAt c (2 ^ d i) (2 ^ k i) ∣ 2 ^ d i) :
    let J₀ := 2 ^ k i
    let J := slotsAt c (2 ^ d i) (2 ^ k i)
    let K : ℝ := (J₀ : ℝ) * (J : ℝ)
    let c' : ℝ := 1 - Real.exp (-mehlerLowerConst lam)
    (physicalInterchangeMeasure lam (b i) (τ i) (2 ^ d i)
      {perm | ¬ occAdmitted (Nat.two_pow_pos (k i))
          (slotsAt_pos (c := c) (D := 2 ^ d i) (Nat.two_pow_pos (k i)))
          (factoryOccTol d i) (factoryMeanCount lam (c := c) b τ d k i) perm}).toReal ≤
      2 * K * Real.exp (-(factoryOccTol d i) ^ 2 *
        (c' * ((2 ^ d i : ℕ) : ℝ) * (τ i * b i) / K) / 4) := by
  have hε0 : 0 ≤ factoryOccTol d i := factoryOccTol_nonneg d i
  have hε1 : factoryOccTol d i ≤ 1 := by
    unfold factoryOccTol
    have hD1 : (1 : ℝ) ≤ ((2 ^ d i : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.two_pow_pos (d i))
    exact Real.rpow_le_one_of_one_le_of_nonpos hD1 (by norm_num)
  let c' : ℝ := 1 - Real.exp (-mehlerLowerConst lam)
  let K : ℝ := ((2 ^ k i : ℕ) : ℝ) * ((slotsAt c (2 ^ d i) (2 ^ k i) : ℕ) : ℝ)
  let mStar : ℝ := c' * ((2 ^ d i : ℕ) : ℝ) * (τ i * b i) / K
  have hc' : 0 < c' := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mehlerLowerConst_pos hl)))
  have hK : 0 < K := mul_pos (Nat.cast_pos.mpr (Nat.two_pow_pos (k i)))
    (Nat.cast_pos.mpr (slotsAt_pos (c := c) (D := 2 ^ d i) (Nat.two_pow_pos (k i))))
  have hmStar : 0 < mStar := by
    dsimp [mStar]
    have hD : (0 : ℝ) < ((2 ^ d i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos (d i))
    have hθ : 0 < τ i * b i := mul_pos hτ hb0
    positivity
  have h := occAdmitted_compl_prob_le (Nat.two_pow_pos (d i)) (Nat.two_pow_pos (k i))
    (slotsAt_pos (c := c) (D := 2 ^ d i) (Nat.two_pow_pos (k i))) hJ₀D hJD
    (physicalSwapRates_symm lam (b i) (2 ^ d i))
    (physicalSwapRates_nonneg lam (b i) (2 ^ d i))
    hτ.le hε0 hε1 hmStar
    (fun u => physical_factoryMeanCount_ge_floor hl b τ d k i hb0 hb1 hτ hθ1 hJ₀D hJD u.1 u.2)
  simpa [physicalInterchangeMeasure, factoryMeanCount, mStar, K, c', Fintype.card_prod,
    Fintype.card_fin, neg_div] using h

/-- Superpolynomial decay of the literal M3 `occAdmitted` failure probability along any
legal dyadic sequence with `J₀ ≤ log D` and the original slow-schedule lower bound on `θ_D = τ_D b_D`. -/
theorem physical_occAdmitted_compl_superpoly {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c)
    (b τ : ℕ → ℝ) (d k : ℕ → ℕ)
    (hd : Tendsto (fun i => (2 ^ d i : ℕ)) atTop atTop)
    (hJ₀_log : ∀ᶠ i in atTop, ((2 ^ k i : ℕ) : ℝ) ≤ Real.log ((2 ^ d i : ℕ) : ℝ))
    (hb0 : ∀ᶠ i in atTop, 0 < b i)
    (hb1 : ∀ᶠ i in atTop, b i ≤ 1)
    (hτ0 : ∀ᶠ i in atTop, 0 < τ i)
    (hθ1 : ∀ᶠ i in atTop, τ i * b i ≤ 1)
    (hθ_lo : ∀ᶠ i in atTop,
      (Real.log (Real.log (((2 ^ d i : ℕ) : ℝ) + Real.exp (Real.exp 2))))⁻¹ ≤ τ i * b i) :
    ∀ m : ℕ, Tendsto (fun i =>
      (((2 ^ d i : ℕ) : ℝ) ^ m) *
        (physicalInterchangeMeasure lam (b i) (τ i) (2 ^ d i)
          {perm | ¬ occAdmitted (Nat.two_pow_pos (k i))
              (slotsAt_pos (c := c) (D := 2 ^ d i) (Nat.two_pow_pos (k i)))
              (factoryOccTol d i) (factoryMeanCount lam (c := c) b τ d k i) perm}).toReal)
      atTop (𝓝 0) := by
  intro m
  have hk : ∀ᶠ i in atTop, (1 : ℝ) ≤ (2 ^ k i : ℕ) ∧ ((2 ^ k i : ℕ) : ℝ) ≤ Real.log (2 ^ d i) := by
    filter_upwards [hJ₀_log] with i hi
    refine ⟨?_, by simpa using hi⟩
    exact_mod_cast Nat.succ_le_of_lt (Nat.two_pow_pos (k i))
  have h := occAdmitted_compl_superpoly (c := c) hc (mehlerLowerConst_pos hl)
    (r := fun i => physicalSwapRates lam (b i) (2 ^ d i))
    (fun i => physicalSwapRates_symm lam (b i) (2 ^ d i))
    (fun i => physicalSwapRates_nonneg lam (b i) (2 ^ d i))
    hd hk hτ0 hθ1 hθ_lo
    (by
      filter_upwards [hb0, hb1] with i hbi0 hbi1 p q
      exact physicalSwapRates_ge_lower hl hbi0 hbi1 (Nat.two_pow_pos (d i)) p q)
    m
  simpa [physicalInterchangeMeasure, factoryMeanCount] using h

/-- On admitted permutations (with `factoryOccTol d i ≤ 1/2`), every joint fibre has count
at least half of the uniform mean floor `m_* / 2`. -/
theorem physical_card_fibreOf_ge_half {lam c : ℝ} (hl : 0 < lam)
    (b τ : ℕ → ℝ) (d k : ℕ → ℕ) (i : ℕ)
    (hb0 : 0 < b i) (hb1 : b i ≤ 1) (hτ : 0 < τ i) (hθ1 : τ i * b i ≤ 1)
    (hJ₀D : 2 ^ k i ∣ 2 ^ d i) (hJD : slotsAt c (2 ^ d i) (2 ^ k i) ∣ 2 ^ d i)
    (hε : factoryOccTol d i ≤ 1 / 2)
    {perm : Equiv.Perm (Fin (2 ^ d i))}
    (hocc : occAdmitted (Nat.two_pow_pos (k i))
      (slotsAt_pos (c := c) (D := 2 ^ d i) (Nat.two_pow_pos (k i)))
      (factoryOccTol d i) (factoryMeanCount lam (c := c) b τ d k i) perm)
    (α : Fin (2 ^ k i)) (a : Fin (slotsAt c (2 ^ d i) (2 ^ k i))) :
    ((1 - Real.exp (-mehlerLowerConst lam)) * ((2 ^ d i : ℕ) : ℝ) * (τ i * b i) /
        (((2 ^ k i : ℕ) : ℝ) * ((slotsAt c (2 ^ d i) (2 ^ k i) : ℕ) : ℝ))) / 2 ≤
      (Fintype.card (FibreOf (jointSlot (2 ^ d i) (2 ^ k i)
        (slotsAt c (2 ^ d i) (2 ^ k i)) (Nat.two_pow_pos (k i))
        (slotsAt_pos (c := c) (D := 2 ^ d i) (Nat.two_pow_pos (k i))) perm) (α, a)) : ℝ) :=
  card_fibreOf_ge_half_of_occAdmitted hocc hε
    (fun u => physical_factoryMeanCount_ge_floor hl b τ d k i hb0 hb1 hτ hθ1 hJ₀D hJD u.1 u.2)
    (α, a)

end PhysicalSpecialization

/-! ## Section 2: Return A — Integrated Semigroup Displacement -/

section ReturnADisplacement

private theorem tagGen_transpose {D : ℕ} {r : Fin D → Fin D → ℝ}
    (hsym : ∀ i j, r i j = r j i) :
    (tagGen r).transpose = tagGen r := by
  ext i j
  simp only [Matrix.transpose_apply, tagGen, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji, hsym]

private theorem tagSemigroup_transpose {D : ℕ} {r : Fin D → Fin D → ℝ}
    (hsym : ∀ i j, r i j = r j i) (t : ℝ) :
    (tagSemigroup r t).transpose = tagSemigroup r t := by
  unfold tagSemigroup
  have hpow : ∀ n : ℕ, ((t • tagGen r) ^ n).transpose = (t • tagGen r) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Matrix.transpose_mul, ih, Matrix.transpose_smul, tagGen_transpose hsym,
        ← pow_succ', pow_succ]
  have heval (a b : Fin D) :
      (NormedSpace.exp (t • tagGen r)) a b =
        ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) * ((t • tagGen r) ^ n) a b := by
    open scoped Matrix.Norms.Operator in
    have hts : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ((t • tagGen r) ^ n))
        (NormedSpace.exp (t • tagGen r)) := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      have hs := (NormedSpace.expSeries_summable (𝕂 := ℝ) (t • tagGen r)).hasSum
      have heq : (fun n : ℕ => (NormedSpace.expSeries ℝ (Matrix (Fin D) (Fin D) ℝ) n) fun _ => (t • tagGen r)) =
          fun n => ((n.factorial : ℝ)⁻¹) • ((t • tagGen r) ^ n) := by
        funext n; exact NormedSpace.expSeries_apply_eq (t • tagGen r) n
      rw [heq] at hs
      exact hs
    let f : Matrix (Fin D) (Fin D) ℝ →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun M => M a b
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        cont := (continuous_apply b).comp (continuous_apply a) }
    exact (hts.map f f.continuous).tsum_eq.symm
  ext i j
  simp only [Matrix.transpose_apply]
  rw [heval j i, heval i j]
  refine tsum_congr fun n => ?_
  congr 1
  have := congrArg (fun M : Matrix (Fin D) (Fin D) ℝ => M i j) (hpow n)
  simpa [Matrix.transpose_apply] using this

private theorem tagSemigroup_add {D : ℕ} (r : Fin D → Fin D → ℝ) (s t : ℝ) :
    tagSemigroup r (s + t) = tagSemigroup r s * tagSemigroup r t := by
  unfold tagSemigroup
  rw [add_smul]
  have hcomm : Commute (s • tagGen r) (t • tagGen r) := by
    change (s • tagGen r) * (t • tagGen r) = (t • tagGen r) * (s • tagGen r)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm]
  exact Matrix.exp_add_of_commute _ _ hcomm

private theorem tagGen_commute_tagSemigroup {D : ℕ} (r : Fin D → Fin D → ℝ) (t : ℝ) :
    tagGen r * tagSemigroup r t = tagSemigroup r t * tagGen r := by
  unfold tagSemigroup
  open scoped Matrix.Norms.Operator in
  have hcomm : Commute (tagGen r) (t • tagGen r) := by
    change tagGen r * (t • tagGen r) = (t • tagGen r) * tagGen r
    rw [Matrix.mul_smul, Matrix.smul_mul]
  exact hcomm.exp_right

private theorem dirichlet_sum_eq_quadratic {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    (hsym : M.transpose = M) (hrow : ∀ i, ∑ j, M i j = 1) (x : Fin D → ℝ) :
    ∑ i : Fin D, ∑ j : Fin D, M i j * (x i - x j) ^ 2 =
      2 * (∑ i : Fin D, x i ^ 2 - ∑ i : Fin D, x i * (M *ᵥ x) i) := by
  have h1 : ∑ i : Fin D, ∑ j : Fin D, M i j * x i ^ 2 = ∑ i : Fin D, x i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hrow i, one_mul]
  have h2 : ∑ i : Fin D, ∑ j : Fin D, M i j * x j ^ 2 = ∑ j : Fin D, x j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcol : ∑ i : Fin D, M i j = 1 := by
      calc ∑ i : Fin D, M i j = ∑ i : Fin D, M.transpose j i := rfl
        _ = ∑ i : Fin D, M j i := by rw [hsym]
        _ = 1 := hrow j
    rw [← Finset.sum_mul, hcol, one_mul]
  have h3 : ∑ i : Fin D, ∑ j : Fin D, M i j * (x i * x j) =
      ∑ i : Fin D, x i * (M *ᵥ x) i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  calc ∑ i : Fin D, ∑ j : Fin D, M i j * (x i - x j) ^ 2
      = ∑ i : Fin D, ∑ j : Fin D, (M i j * x i ^ 2 + M i j * x j ^ 2 - 2 * (M i j * (x i * x j))) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ i : Fin D, ∑ j : Fin D, M i j * x i ^ 2) +
        (∑ i : Fin D, ∑ j : Fin D, M i j * x j ^ 2) -
        2 * (∑ i : Fin D, ∑ j : Fin D, M i j * (x i * x j)) := by
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 2 * (∑ i : Fin D, x i ^ 2 - ∑ i : Fin D, x i * (M *ᵥ x) i) := by
          rw [h1, h2, h3]; ring

private theorem dirichlet_gen_eq_quadratic {D : ℕ} {r : Fin D → Fin D → ℝ}
    (hsym : ∀ i j, r i j = r j i) (x : Fin D → ℝ) :
    ∑ i : Fin D, ∑ j : Fin D, r i j * (x i - x j) ^ 2 =
      -2 * ∑ i : Fin D, x i * (tagGen r *ᵥ x) i := by
  have hL : ∀ i, (tagGen r *ᵥ x) i = ∑ j : Fin D, r i j * (x j - x i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, tagGen, Matrix.of_apply]
    have hsplit : ∑ j : Fin D, (if i = j then -(∑ k : Fin D, if k ≠ i then r i k else 0)
        else r i j) * x j =
        -(∑ k : Fin D, if k ≠ i then r i k else 0) * x i +
        ∑ j ∈ Finset.univ.erase i, r i j * x j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      simp [hne]
    rw [hsplit]
    have hrhs : ∑ j : Fin D, r i j * (x j - x i) =
        ∑ j ∈ Finset.univ.erase i, r i j * x j -
        (∑ k : Fin D, if k ≠ i then r i k else 0) * x i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), _root_.sub_self, mul_zero, zero_add]
      have herase : (∑ k : Fin D, if k ≠ i then r i k else 0) =
          ∑ k ∈ Finset.univ.erase i, r i k := by
        rw [← Finset.sum_filter]
        congr 1; ext k; simp [Finset.mem_erase]
      rw [herase, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  simp_rw [hL]
  have hsym_sum : ∑ i : Fin D, ∑ j : Fin D, r i j * x j * (x j - x i) =
      ∑ i : Fin D, ∑ j : Fin D, r i j * x i * (x i - x j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i]
  have h1 : ∑ i : Fin D, ∑ j : Fin D, r i j * (x i - x j) ^ 2 =
      (∑ i : Fin D, ∑ j : Fin D, r i j * x i * (x i - x j)) -
      (∑ i : Fin D, ∑ j : Fin D, r i j * x j * (x i - x j)) := by
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i : Fin D, ∑ j : Fin D, r i j * x j * (x i - x j) =
      -(∑ i : Fin D, ∑ j : Fin D, r i j * x j * (x j - x i)) := by
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ i : Fin D, x i * ∑ j : Fin D, r i j * (x j - x i) =
      -(∑ i : Fin D, ∑ j : Fin D, r i j * x i * (x i - x j)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- Scalar quadratic-form semigroup Dirichlet inequality (`I - e^{τ L} ⪯ -τ L`):
for any symmetric nonnegative rates `r`, any `τ ≥ 0`, and any vector `x : Fin D → ℝ`,
`∑_{i,j} (e^{τ L})_{ij} (x_i - x_j)² ≤ τ ∑_{i,j} r_{ij} (x_i - x_j)²`.
Proved by differentiating `f(t) = ⟨x, (1 - e^{t L}) x⟩` and observing `f''(t) = -‖L e^{(t/2)L} x‖₂² ≤ 0`. -/
theorem tagSemigroup_displacement_sum_le {D : ℕ} {r : Fin D → Fin D → ℝ}
    (hsym : ∀ i j, r i j = r j i) {τ : ℝ} (hτ : 0 ≤ τ) (x : Fin D → ℝ) :
    ∑ i : Fin D, ∑ j : Fin D, tagSemigroup r τ i j * (x i - x j) ^ 2 ≤
      τ * ∑ i : Fin D, ∑ j : Fin D, r i j * (x i - x j) ^ 2 := by
  let L := tagGen r
  let f : ℝ → ℝ := fun t => ∑ i : Fin D, x i ^ 2 - ∑ i : Fin D, x i * (tagSemigroup r t *ᵥ x) i
  let fp : ℝ → ℝ := fun t => -(∑ i : Fin D, x i * ((L * tagSemigroup r t) *ᵥ x) i)
  let fpp : ℝ → ℝ := fun t => -(∑ i : Fin D, x i * ((L * (L * tagSemigroup r t)) *ᵥ x) i)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (fp t) t := by
    intro t
    have hsub : HasDerivAt (fun s => ∑ i : Fin D, x i * (tagSemigroup r s *ᵥ x) i)
        (∑ i : Fin D, x i * ((L * tagSemigroup r t) *ᵥ x) i) t := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hmv := hasDerivAt_matrix_exp_smul_mulVec L x i t
      have hmul := hmv.const_mul (x i)
      simpa [tagSemigroup, Matrix.mulVec_mulVec] using hmul
    have := (hasDerivAt_const t (∑ i : Fin D, x i ^ 2)).sub hsub
    simpa [f, fp] using this
  have hfp_deriv : ∀ t : ℝ, HasDerivAt fp (fpp t) t := by
    intro t
    have hsub : HasDerivAt (fun s => ∑ i : Fin D, x i * ((L * tagSemigroup r s) *ᵥ x) i)
        (∑ i : Fin D, x i * ((L * (L * tagSemigroup r t)) *ᵥ x) i) t := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hvec : ∀ s, ((L * tagSemigroup r s) *ᵥ x) i =
          ∑ k : Fin D, L i k * (tagSemigroup r s *ᵥ x) k := by
        intro s
        rw [← Matrix.mulVec_mulVec]
        rfl
      simp_rw [hvec]
      have hsum : HasDerivAt (fun s => ∑ k : Fin D, L i k * (tagSemigroup r s *ᵥ x) k)
          (∑ k : Fin D, L i k * ((L * tagSemigroup r t) *ᵥ x) k) t :=
        HasDerivAt.fun_sum fun k _ => by
          simpa [tagSemigroup, Matrix.mulVec_mulVec] using
            (hasDerivAt_matrix_exp_smul_mulVec L x k t).const_mul (L i k)
      have hEq : ∑ k : Fin D, L i k * ((L * tagSemigroup r t) *ᵥ x) k =
          ((L * (L * tagSemigroup r t)) *ᵥ x) i := by
        change (L *ᵥ ((L * tagSemigroup r t) *ᵥ x)) i = _
        rw [Matrix.mulVec_mulVec]
      rw [hEq] at hsum
      exact hsum.const_mul (x i)
    simpa [fp, fpp] using hsub.neg
  have hfpp_nonpos : ∀ t : ℝ, fpp t ≤ 0 := by
    intro t
    dsimp only [fpp]
    have hsplit : L * (L * tagSemigroup r t) =
        (tagSemigroup r (t / 2) * L).transpose * (tagSemigroup r (t / 2) * L) := by
      have hhalf : tagSemigroup r t = tagSemigroup r (t / 2) * tagSemigroup r (t / 2) := by
        rw [← tagSemigroup_add, add_halves]
      have htr : (tagSemigroup r (t / 2) * L).transpose = L * tagSemigroup r (t / 2) := by
        rw [Matrix.transpose_mul, tagGen_transpose hsym, tagSemigroup_transpose hsym]
      have hc : L * tagSemigroup r (t / 2) = tagSemigroup r (t / 2) * L :=
        tagGen_commute_tagSemigroup r (t / 2)
      rw [htr, hhalf]
      calc L * (L * (tagSemigroup r (t / 2) * tagSemigroup r (t / 2)))
          = L * ((L * tagSemigroup r (t / 2)) * tagSemigroup r (t / 2)) := by
              rw [Matrix.mul_assoc]
        _ = L * ((tagSemigroup r (t / 2) * L) * tagSemigroup r (t / 2)) := by rw [hc]
        _ = L * (tagSemigroup r (t / 2) * (L * tagSemigroup r (t / 2))) := by
              rw [Matrix.mul_assoc]
        _ = L * (tagSemigroup r (t / 2) * (tagSemigroup r (t / 2) * L)) := by rw [hc]
        _ = (L * tagSemigroup r (t / 2)) * (tagSemigroup r (t / 2) * L) := by
              rw [Matrix.mul_assoc]
    have hsq : ∑ i : Fin D, x i * ((L * (L * tagSemigroup r t)) *ᵥ x) i =
        ∑ k : Fin D, ((tagSemigroup r (t / 2) * L) *ᵥ x) k ^ 2 := by
      rw [hsplit]
      let A := tagSemigroup r (t / 2) * L
      have hquad : ∀ i, x i * ((A.transpose * A) *ᵥ x) i =
          ∑ k : Fin D, (x i * A k i) * (A *ᵥ x) k := by
        intro i
        rw [← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      change ∑ i : Fin D, x i * ((A.transpose * A) *ᵥ x) i = ∑ k : Fin D, (A *ᵥ x) k ^ 2
      simp_rw [hquad]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul]
      have hAx : ∑ i : Fin D, x i * A k i = (A *ᵥ x) k := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hAx, sq]
    rw [hsq]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ => sq_nonneg (((tagSemigroup r (t / 2) * L) *ᵥ x) k)]
  have hfp_anti : Antitone fp :=
    antitone_of_deriv_nonpos (fun t => (hfp_deriv t).differentiableAt)
      (fun t => by rw [(hfp_deriv t).deriv]; exact hfpp_nonpos t)
  let g : ℝ → ℝ := fun t => fp 0 * t - f t
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => ((continuous_const.mul continuous_id).sub
        (continuous_iff_continuousAt.mpr fun s => (hf_deriv s).continuousAt)).continuousAt.continuousWithinAt)
      (fun t _ => ((hasDerivAt_id' t).const_mul (fp 0) |>.sub (hf_deriv t)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have hgd : HasDerivAt g (fp 0 - fp t) t := by
      simpa [g] using ((hasDerivAt_id' t).const_mul (fp 0)).sub (hf_deriv t)
    rw [hgd.deriv]
    have h0t : (0 : ℝ) ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    linarith [hfp_anti h0t]
  have hg0 : g 0 = 0 := by
    simp only [g, f, mul_zero, zero_sub, tagSemigroup, zero_smul, NormedSpace.exp_zero,
      Matrix.one_mulVec, neg_eq_zero]
    simp_rw [← sq]
    exact _root_.sub_self _
  have hf_le : f τ ≤ τ * fp 0 := by
    have hle := hg_mono Set.self_mem_Ici hτ hτ
    dsimp only [g] at hle
    linarith [hg0]
  have hLHS : ∑ i : Fin D, ∑ j : Fin D, tagSemigroup r τ i j * (x i - x j) ^ 2 = 2 * f τ :=
    dirichlet_sum_eq_quadratic (tagSemigroup_transpose hsym τ) (tagSemigroup_row_sum r τ) x
  have hRHS : ∑ i : Fin D, ∑ j : Fin D, r i j * (x i - x j) ^ 2 = 2 * fp 0 := by
    have hfp0 : fp 0 = -(∑ i : Fin D, x i * (tagGen r *ᵥ x) i) := by
      simp [fp, L, tagSemigroup]
    rw [dirichlet_gen_eq_quadratic hsym x, hfp0]
    ring
  nlinarith

/-- Return A on the literal M3 `physicalSwapRates` and native quantile representatives
`classicalLocation hl`: integrated semigroup squared displacement is bounded by
`τ * (3 * mehlerDispConst lam * b + 6 * (quantileWidthConst hl * D^{-2/3})²)`. -/
theorem physical_semigroup_displacement_le {lam b τ : ℝ} (hl : 0 < lam)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hτ : 0 ≤ τ) {D : ℕ} (hD : 0 < D) :
    (1 / (D : ℝ)) * ∑ i : Fin D, ∑ j : Fin D,
        tagSemigroup (physicalSwapRates lam b D) τ i j *
          (classicalLocation hl i - classicalLocation hl j) ^ 2 ≤
      τ * (3 * mehlerDispConst lam * b +
        6 * (quantileWidthConst hl * ((D : ℝ) ^ (-(2 / 3 : ℝ)))) ^ 2) := by
  have h1 := tagSemigroup_displacement_sum_le
    (physicalSwapRates_symm lam b D) hτ (classicalLocation hl)
  have h2 := physicalSwapRates_displacement_sum hl hb0 hb1 hD
    (Δ := quantileWidthConst hl * ((D : ℝ) ^ (-(2 / 3 : ℝ))))
    (fun i => width_le_quantileWidthConst hl hD i)
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  calc (1 / (D : ℝ)) * ∑ i : Fin D, ∑ j : Fin D,
          tagSemigroup (physicalSwapRates lam b D) τ i j *
            (classicalLocation hl i - classicalLocation hl j) ^ 2
      ≤ (1 / (D : ℝ)) * (τ * ∑ i : Fin D, ∑ j : Fin D,
          physicalSwapRates lam b D i j *
            (classicalLocation hl i - classicalLocation hl j) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = τ * ((1 / (D : ℝ)) * ∑ i : Fin D, ∑ j : Fin D,
          physicalSwapRates lam b D i j *
            (classicalLocation hl i - classicalLocation hl j) ^ 2) := by ring
    _ ≤ τ * (3 * mehlerDispConst lam * b +
          6 * (quantileWidthConst hl * ((D : ℝ) ^ (-(2 / 3 : ℝ)))) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hτ

end ReturnADisplacement

/-! ## Section 3: Exact `q`-Hermite Spectral Expansion, Semigroup, Lipschitz & Time Taylor -/

section MehlerSpectralAndSemigroup

/-- Real normalized continuous `q`-Hermite polynomial on `[-a, a]`, defined via `mehlerLift`. -/
def realHermite (lam : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (canonicalQNormalizedHermite lam (n : ℤ) (mehlerLift lam x)).re

private theorem circleQPosition_eq_real {lam : ℝ} (hl : 0 < lam) (θ : CanonicalHalfAngle) :
    canonicalCircleQPosition θ =
      (((2 / bohrRawRadius lam) * (Pinch.coord hl θ).val : ℝ) : ℂ) := by
  have hsq : Real.sqrt (1 - canonicalHeatQ lam) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))).ne'
  have hbc : ((Pinch.coord hl θ).val : ℂ) = canonicalQBankCoordinate lam θ := Pinch.coord_cast hl θ
  have ha : bohrRawRadius lam = 2 / Real.sqrt (1 - canonicalHeatQ lam) := rfl
  have hdiv : (2 / bohrRawRadius lam : ℝ) = Real.sqrt (1 - canonicalHeatQ lam) := by
    rw [ha]; field_simp [hsq]
  rw [hdiv, Complex.ofReal_mul, hbc, canonicalQBankCoordinate]
  have hsqc : (Real.sqrt (1 - canonicalHeatQ lam) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq
  field_simp [hsqc]

private theorem canonicalCircleQHermite_eq_of_coord_eq {lam : ℝ} (hl : 0 < lam) (n : ℕ)
    {θ₁ θ₂ : CanonicalHalfAngle} (h : (Pinch.coord hl θ₁).val = (Pinch.coord hl θ₂).val) :
    canonicalCircleQHermite lam n θ₁ = canonicalCircleQHermite lam n θ₂ := by
  have hpos : canonicalCircleQPosition θ₁ = canonicalCircleQPosition θ₂ := by
    rw [circleQPosition_eq_real hl θ₁, circleQPosition_eq_real hl θ₂, h]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [canonical_q_hermite_circle_zero]
    | 1 => rw [canonical_q_hermite_circle_one lam hl, canonical_q_hermite_circle_one lam hl, hpos]
    | m + 2 =>
      have h1 := canonical_q_hermite_circle_recurrence lam hl θ₁ m
      have h2 := canonical_q_hermite_circle_recurrence lam hl θ₂ m
      have ihm1 := ih (m + 1) (by omega)
      have ihm0 := ih m (by omega)
      rw [hpos, ihm1, ihm0] at h1
      exact add_right_cancel (h1.symm.trans h2)

private theorem canonicalCircleQHermite_im_eq_zero {lam : ℝ} (hl : 0 < lam) (n : ℕ)
    (θ : CanonicalHalfAngle) :
    (canonicalCircleQHermite lam n θ).im = 0 := by
  have hpos_im : (canonicalCircleQPosition θ).im = 0 := by
    rw [circleQPosition_eq_real hl θ, Complex.ofReal_im]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [canonical_q_hermite_circle_zero]
    | 1 => rw [canonical_q_hermite_circle_one lam hl, hpos_im]
    | m + 2 =>
      have hr := canonical_q_hermite_circle_recurrence lam hl θ m
      have him := congrArg Complex.im hr
      have hqpow : ((canonicalHeatQ lam : ℂ) ^ (m + 1)).im = 0 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_im]
      simp only [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.one_im,
        hqpow, hpos_im, ih (m + 1) (by omega), ih m (by omega)] at him
      linarith

theorem canonicalQNormalizedHermite_eq_realHermite {lam : ℝ} (hl : 0 < lam) (n : ℕ)
    (θ : CanonicalHalfAngle) :
    canonicalQNormalizedHermite lam (n : ℤ) θ =
      (realHermite lam n (Pinch.coord hl θ).val : ℂ) := by
  have hcoord : (Pinch.coord hl (mehlerLift lam (Pinch.coord hl θ).val)).val =
      (Pinch.coord hl θ).val :=
    coord_mehlerLift hl (Pinch.coord hl θ).2
  have hH := canonicalCircleQHermite_eq_of_coord_eq hl n hcoord.symm
  have hN : canonicalQNormalizedHermite lam (n : ℤ) θ =
      canonicalQNormalizedHermite lam (n : ℤ) (mehlerLift lam (Pinch.coord hl θ).val) := by
    unfold canonicalQNormalizedHermite
    rw [Int.toNat_natCast, hH]
  have him : (canonicalQNormalizedHermite lam (n : ℤ) θ).im = 0 := by
    unfold canonicalQNormalizedHermite canonicalQInversePrefix
    simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, Complex.mul_im,
      Complex.inv_im, Complex.ofReal_im, neg_zero, zero_div, zero_mul, add_zero]
    rw [canonicalCircleQHermite_im_eq_zero hl n θ, mul_zero]
  rw [hN] at him ⊢
  unfold realHermite
  exact Complex.ext rfl (by simp [him])

theorem realHermite_continuous {lam : ℝ} (n : ℕ) :
    Continuous (realHermite lam n) :=
  Complex.continuous_re.comp
    ((canonical_q_normalized_hermite_continuous (T := 2 * Real.pi) lam (n : ℤ)).comp
      (continuous_mehlerLift lam))

theorem realHermite_abs_le {lam : ℝ} (hl : 0 < lam) (n : ℕ) (x : ℝ) :
    |realHermite lam n x| ≤ ((n : ℝ) + 1) * ((canonicalHeatPochhammer lam) ^ 3)⁻¹ := by
  unfold realHermite
  exact (Complex.abs_re_le_norm _).trans
    (canonical_q_normalized_hermite_norm (T := 2 * Real.pi) lam hl n (mehlerLift lam x))

theorem realHermite_zero (lam x : ℝ) : realHermite lam 0 x = 1 := by
  unfold realHermite canonicalQNormalizedHermite canonicalQInversePrefix canonicalQPochhammerPrefix
  simp [canonical_q_hermite_circle_zero]

private theorem realHermite_step {lam : ℝ} (hl : 0 < lam) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    (2 / bohrRawRadius lam) * x * realHermite lam n x =
      (1 - canonicalHeatQ lam ^ (n + 1)) * realHermite lam (n + 1) x +
        (if n = 0 then 0 else realHermite lam (n - 1) x) := by
  let θ := mehlerLift lam x
  have hθ : (Pinch.coord hl θ).val = x := coord_mehlerLift hl hx
  have hX : canonicalCircleQPosition θ = (((2 / bohrRawRadius lam) * x : ℝ) : ℂ) := by
    rw [circleQPosition_eq_real hl θ, hθ]
  have h1 : canonicalCircleQPosition θ * canonicalQNormalizedHermite lam (n : ℤ) θ =
      (1 - (canonicalHeatQ lam : ℂ) ^ ((n : ℤ) + 1)) *
        canonicalQNormalizedHermite lam ((n : ℤ) + 1) θ +
        canonicalQNormalizedHermite lam ((n : ℤ) - 1) θ := by
    -- Re-derive directly from `canonical_q_hermite_circle_recurrence` + `canonical_q_inverse_prefix_step`
    let q := (canonicalHeatQ lam : ℂ)
    let F := canonicalQInversePrefix lam
    have hF (j : ℤ) : (1 - q ^ j) * F j = F (j - 1) := canonical_q_inverse_prefix_step lam hl j
    cases n with
    | zero =>
      have hN0 : canonicalQNormalizedHermite lam 0 θ = 1 := by
        simp [canonicalQNormalizedHermite, canonicalQInversePrefix, canonicalQPochhammerPrefix,
          canonical_q_hermite_circle_zero]
      have hNm1 : canonicalQNormalizedHermite lam (-1) θ = 0 := by
        simp [canonicalQNormalizedHermite, canonicalQInversePrefix]
      have hH1 : canonicalCircleQHermite lam 1 θ = canonicalCircleQPosition θ :=
        canonical_q_hermite_circle_one lam hl θ
      have hF0 : F 0 = 1 := by simp [F, canonicalQInversePrefix, canonicalQPochhammerPrefix]
      have hF1 : (1 - q ^ (1 : ℤ)) * F 1 = 1 := by simpa [hF0] using hF 1
      simp only [Nat.cast_zero, zero_add, zero_sub, hN0, mul_one, hNm1, add_zero]
      unfold canonicalQNormalizedHermite
      simp only [Int.toNat_one, hH1, ← mul_assoc]
      change canonicalCircleQPosition θ = ((1 - q ^ (1 : ℤ)) * F 1) * canonicalCircleQPosition θ
      rw [hF1, one_mul]
    | succ m =>
      have hp1 : ((↑(m + 1) : ℤ) + 1) = (↑(m + 2) : ℤ) := by omega
      have hm1 : ((↑(m + 1) : ℤ) - 1) = (m : ℤ) := by omega
      rw [hp1, hm1]
      unfold canonicalQNormalizedHermite
      simp only [Int.toNat_natCast]
      have hrec := canonical_q_hermite_circle_recurrence lam hl θ m
      have hF2 : (1 - q ^ (↑(m + 2) : ℤ)) * F (↑(m + 2)) = F (↑(m + 1)) := by
        have h := hF (↑(m + 2))
        rw [show (↑(m + 2) : ℤ) - 1 = (↑(m + 1) : ℤ) by omega] at h
        exact h
      have hF1 : (1 - q ^ (m + 1)) * F (↑(m + 1)) = F (m : ℤ) := by
        have h := hF (↑(m + 1))
        rw [show (↑(m + 1) : ℤ) - 1 = (m : ℤ) by omega, zpow_natCast] at h
        exact h
      change canonicalCircleQPosition θ * (F (↑(m + 1)) * canonicalCircleQHermite lam (m + 1) θ) =
        (1 - q ^ (↑(m + 2) : ℤ)) * (F (↑(m + 2)) * canonicalCircleQHermite lam (m + 2) θ) +
          F (m : ℤ) * canonicalCircleQHermite lam m θ
      rw [mul_left_comm (canonicalCircleQPosition θ), hrec, mul_add,
        ← mul_assoc (F (↑(m + 1))) (1 - q ^ (m + 1)), mul_comm (F (↑(m + 1))) (1 - q ^ (m + 1)),
        hF1, ← mul_assoc, hF2]
  have hre := congrArg Complex.re h1
  rw [hX] at hre
  have hN (k : ℕ) : canonicalQNormalizedHermite lam (k : ℤ) θ = (realHermite lam k x : ℂ) := by
    rw [canonicalQNormalizedHermite_eq_realHermite hl k θ, hθ]
  rw [hN n, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by omega, hN (n + 1)] at hre
  have hqpow : (canonicalHeatQ lam : ℂ) ^ ((n + 1 : ℕ) : ℤ) =
      ((canonicalHeatQ lam ^ (n + 1) : ℝ) : ℂ) := by
    rw [zpow_natCast, Complex.ofReal_pow]
  rw [hqpow] at hre
  cases n with
  | zero =>
    have hNm1 : canonicalQNormalizedHermite lam ((0 : ℕ) - 1 : ℤ) θ = 0 := by
      simp [canonicalQNormalizedHermite, canonicalQInversePrefix]
    rw [hNm1] at hre
    simpa [← Complex.ofReal_sub, ← Complex.ofReal_mul] using hre
  | succ m =>
    have hm1 : ((↑(m + 1) : ℤ) - 1) = (m : ℤ) := by omega
    rw [hm1, hN m] at hre
    simpa [← Complex.ofReal_pow, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_add] using hre

/-- Every monomial `x^d` is a finite linear combination of `realHermite lam 0, ..., realHermite lam d`
on `[-a, a]`. -/
private theorem exists_hermite_expansion_monomial {lam : ℝ} (hl : 0 < lam) (d : ℕ) :
    ∃ c : Fin (d + 1) → ℝ, ∀ x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      x ^ d = ∑ k : Fin (d + 1), c k * realHermite lam k.val x := by
  induction d with
  | zero =>
    refine ⟨fun _ => 1, fun x _ => ?_⟩
    simp [realHermite_zero]
  | succ d ih =>
    rcases ih with ⟨c, hc⟩
    let a := bohrRawRadius lam
    let q := canonicalHeatQ lam
    have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
    let c' : Fin (d + 2) → ℝ := fun j =>
      (if h1 : 0 < j.val then
        (a / 2) * c ⟨j.val - 1, by omega⟩ * (1 - q ^ j.val)
      else 0) +
      (if h2 : j.val + 1 ≤ d then
        (a / 2) * c ⟨j.val + 1, by omega⟩
      else 0)
    refine ⟨c', fun x hx => ?_⟩
    have hx_step (k : ℕ) :
        x * realHermite lam k x =
          (a / 2) * (1 - q ^ (k + 1)) * realHermite lam (k + 1) x +
          (a / 2) * (if k = 0 then 0 else realHermite lam (k - 1) x) := by
      have hs := realHermite_step hl k hx
      have hne : a ≠ 0 := ha.ne'
      calc x * realHermite lam k x
          = (a / 2) * ((2 / a) * x * realHermite lam k x) := by field_simp [hne]
        _ = (a / 2) * ((1 - q ^ (k + 1)) * realHermite lam (k + 1) x +
              (if k = 0 then 0 else realHermite lam (k - 1) x)) := by rw [hs]
        _ = _ := by ring
    calc x ^ (d + 1) = x * x ^ d := by rw [pow_succ']
      _ = x * ∑ k : Fin (d + 1), c k * realHermite lam k.val x := by rw [hc x hx]
      _ = ∑ k : Fin (d + 1), c k * (x * realHermite lam k.val x) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = (∑ k : Fin (d + 1),
            (a / 2) * c k * (1 - q ^ (k.val + 1)) * realHermite lam (k.val + 1) x) +
          (∑ k : Fin (d + 1),
            (a / 2) * c k * (if k.val = 0 then 0 else realHermite lam (k.val - 1) x)) := by
            simp_rw [hx_step, mul_add, Finset.sum_add_distrib]
            congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring
      _ = (∑ j : Fin (d + 2),
            (if h1 : 0 < j.val then
              (a / 2) * c ⟨j.val - 1, by omega⟩ * (1 - q ^ j.val)
            else 0) * realHermite lam j.val x) +
          (∑ j : Fin (d + 2),
            (if h2 : j.val + 1 ≤ d then
              (a / 2) * c ⟨j.val + 1, by omega⟩
            else 0) * realHermite lam j.val x) := by
            congr 1
            · conv_rhs => rw [Fin.sum_univ_succ]
              simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp [Fin.val_succ]
            · rw [Fin.sum_univ_succ]
              simp only [Fin.val_zero, ↓reduceIte, mul_zero, zero_add]
              have hrhs : ∑ j : Fin (d + 2),
                  (if h2 : j.val + 1 ≤ d then
                    (a / 2) * c ⟨j.val + 1, by omega⟩
                  else 0) * realHermite lam j.val x =
                  ∑ j : Fin d, (a / 2) * c ⟨j.val + 1, by omega⟩ * realHermite lam j.val x := by
                rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
                have hlast1 : ¬ ((Fin.last (d + 1)).val + 1 ≤ d) := by simp
                have hlast2 : ¬ ((Fin.last d).val + 1 ≤ d) := by simp
                simp only [Fin.val_castSucc, hlast1, hlast2, ↓reduceDIte, zero_mul, add_zero]
                refine Finset.sum_congr rfl fun j _ => ?_
                have hlt : j.val + 1 ≤ d := j.isLt
                simp [hlt]
              rw [hrhs]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hsucc : k.succ = ⟨k.val + 1, by omega⟩ := rfl
              simp [hsucc]
      _ = ∑ j : Fin (d + 2), c' j * realHermite lam j.val x := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by dsimp [c']; ring

/-- Uniqueness of continuous functions on `[-a, a]` from vanishing `q`-Hermite moments under `qLaw`. -/
theorem continuousOn_eq_zero_of_integral_hermite_zero {lam : ℝ} (hl : 0 < lam)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (horth : ∀ n : ℕ, (∫ y, realHermite lam n y * h y ∂(qLaw hl : Measure ℝ)) = 0) :
    ∀ y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam), h y = 0 := by
  let a := bohrRawRadius lam
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  have hIcc_ae : ∀ᵐ y ∂(qLaw hl : Measure ℝ), y ∈ Set.Icc (-a) a := by
    filter_upwards [SourceLimit.supported hl] with y hy
    exact abs_le.mp hy
  have hint_cont : ∀ {g : ℝ → ℝ}, ContinuousOn g (Set.Icc (-a) a) →
      Integrable g (qLaw hl : Measure ℝ) := fun {g} hg => by
    have h1 : IntegrableOn g (Set.Icc (-a) a) (qLaw hl : Measure ℝ) :=
      hg.integrableOn_compact isCompact_Icc
    rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hIcc_ae] at h1
    exact h1
  -- Step 1: Every monomial has zero integral against `h`
  have hmon : ∀ d : ℕ, (∫ y, y ^ d * h y ∂(qLaw hl : Measure ℝ)) = 0 := by
    intro d
    rcases exists_hermite_expansion_monomial hl d with ⟨c, hc⟩
    have hae : (fun y => y ^ d * h y) =ᵐ[(qLaw hl : Measure ℝ)]
        fun y => ∑ k : Fin (d + 1), c k * (realHermite lam k.val y * h y) := by
      filter_upwards [hIcc_ae] with y hy
      rw [hc y hy, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [integral_congr_ae hae, integral_finset_sum]
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [integral_const_mul, horth k.val, mul_zero]
    · intro k _
      exact (hint_cont (((realHermite_continuous k.val).continuousOn.mul hh))).const_mul (c k)
  -- Step 2: Every polynomial has zero integral against `h`
  have hpoly : ∀ p : Polynomial ℝ, (∫ y, p.eval y * h y ∂(qLaw hl : Measure ℝ)) = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have hadd : (fun y => (p + q).eval y * h y) =
          fun y => p.eval y * h y + q.eval y * h y := by
        funext y; simp [Polynomial.eval_add, add_mul]
      rw [hadd, integral_add (hint_cont (g := fun y => p.eval y * h y) ((p.continuous.continuousOn).mul hh))
        (hint_cont (g := fun y => q.eval y * h y) ((q.continuous.continuousOn).mul hh)), hp, hq, add_zero]
    | monomial n c =>
      have hm : (fun y => (Polynomial.monomial n c).eval y * h y) =
          fun y => c * (y ^ n * h y) := by
        funext y; simp [Polynomial.eval_monomial]; ring
      rw [hm, integral_const_mul, hmon n, mul_zero]
  -- Step 3: `∫ h^2 dμ_q = 0` by Weierstrass approximation on `[-a, a]`
  have hsq_zero : (∫ y, (h y) ^ 2 ∂(qLaw hl : Measure ℝ)) = 0 := by
    have hnn : 0 ≤ ∫ y, (h y) ^ 2 ∂(qLaw hl : Measure ℝ) :=
      integral_nonneg fun y => sq_nonneg (h y)
    have hM_int : Integrable (fun y => |h y|) (qLaw hl : Measure ℝ) :=
      hint_cont hh.abs
    let M : ℝ := ∫ y, |h y| ∂(qLaw hl : Measure ℝ)
    have hM_nn : 0 ≤ M := integral_nonneg fun y => abs_nonneg (h y)
    refine le_antisymm ?_ hnn
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hδ : 0 < ε / (M + 1) := div_pos hε (by linarith)
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-a) a h hh (ε / (M + 1)) hδ
    have hEq : (∫ y, (h y) ^ 2 ∂(qLaw hl : Measure ℝ)) =
        ∫ y, (h y - p.eval y) * h y ∂(qLaw hl : Measure ℝ) := by
      have hsub : (fun y => (h y - p.eval y) * h y) =
          fun y => (h y) ^ 2 - p.eval y * h y := by funext y; ring
      rw [hsub, integral_sub (hint_cont (g := fun y => (h y) ^ 2) (hh.pow 2))
        (hint_cont (g := fun y => p.eval y * h y) (p.continuous.continuousOn.mul hh)),
        hpoly p, sub_zero]
    rw [hEq]
    have hbound : (∫ y, (h y - p.eval y) * h y ∂(qLaw hl : Measure ℝ)) ≤
        ∫ y, (ε / (M + 1)) * |h y| ∂(qLaw hl : Measure ℝ) := by
      refine integral_mono_ae
        (hint_cont ((hh.sub p.continuous.continuousOn).mul hh))
        (hM_int.const_mul _) ?_
      filter_upwards [hIcc_ae] with y hy
      calc (h y - p.eval y) * h y ≤ |(h y - p.eval y) * h y| := le_abs_self _
        _ = |p.eval y - h y| * |h y| := by rw [abs_mul, abs_sub_comm]
        _ ≤ (ε / (M + 1)) * |h y| :=
            mul_le_mul_of_nonneg_right (hp y hy).le (abs_nonneg _)
    calc (∫ y, (h y - p.eval y) * h y ∂(qLaw hl : Measure ℝ))
        ≤ (ε / (M + 1)) * M := by rw [← integral_const_mul]; exact hbound
      _ ≤ (ε / (M + 1)) * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = ε := div_mul_cancel₀ ε (by linarith)
  -- Step 4: Full support of `bohrRawQDensity` on `(-a, a)` forces `h = 0` on `(-a, a)`, then `[-a, a]`
  have hdens_nn : ∀ y, 0 ≤ bohrRawQDensity lam y := fun y => by
    by_cases hy : |y| < a
    · exact ((bohr_raw_q_density_support hl).1.mpr hy).le
    · rw [(bohr_raw_q_density_support hl).2 (le_of_not_gt hy)]
  have hcont_d : Continuous (bohrRawQDensity lam) := BohrBeyEquilibrium.density_cont hl
  have hIoo_zero : ∀ y ∈ Set.Ioo (-a) a, h y = 0 := by
    intro y hy
    by_contra hne
    have hpos_val : 0 < (h y) ^ 2 * bohrRawQDensity lam y :=
      mul_pos (sq_pos_of_ne_zero hne)
        ((bohr_raw_q_density_support hl).1.mpr (abs_lt.mpr hy))
    have hcont_prod : ContinuousOn (fun z => (h z) ^ 2 * bohrRawQDensity lam z) (Set.Ioo (-a) a) :=
      ((hh.mono Set.Ioo_subset_Icc_self).pow 2).mul hcont_d.continuousOn
    have hca : ContinuousAt (fun z => (h z) ^ 2 * bohrRawQDensity lam z) y :=
      hcont_prod.continuousAt (isOpen_Ioo.mem_nhds hy)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hca
      (((h y) ^ 2 * bohrRawQDensity lam y) / 2) (half_pos hpos_val)
    let r := min (δ / 2) (min (y - (-a)) (a - y) / 2)
    have hr : 0 < r := lt_min (half_pos hδ) (half_pos (lt_min (by linarith [hy.1]) (by linarith [hy.2])))
    have hsub : Set.Icc (y - r) (y + r) ⊆ Set.Icc (-a) a := fun z hz => by
      have hr2 : r ≤ min (y - (-a)) (a - y) / 2 := min_le_right _ _
      have hr_lo : r ≤ (y - (-a)) / 2 := hr2.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      have hr_hi : r ≤ (a - y) / 2 := hr2.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hlow : ∀ z ∈ Set.Icc (y - r) (y + r),
        ((h y) ^ 2 * bohrRawQDensity lam y) / 2 ≤ (h z) ^ 2 * bohrRawQDensity lam z := by
      intro z hz
      have hdist : dist z y < δ := by
        rw [Real.dist_eq, abs_lt]
        have hr1 : r ≤ δ / 2 := min_le_left _ _
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hb := hball hdist
      rw [Real.dist_eq, abs_lt] at hb
      linarith [hb.1]
    have hint_full : (∫ z in Set.Icc (-a) a, (h z) ^ 2 * bohrRawQDensity lam z) = 0 := by
      have h1 : (∫ z in Set.Icc (-a) a, (h z) ^ 2 ∂(qLaw hl : Measure ℝ)) =
          ∫ z, (h z) ^ 2 ∂(qLaw hl : Measure ℝ) :=
        setIntegral_eq_integral_of_ae_compl_eq_zero (by
          filter_upwards [hIcc_ae] with z hz hnot; exact absurd hz hnot)
      rw [← h1] at hsq_zero
      change (∫ z in Set.Icc (-a) a, (h z) ^ 2
        ∂(volume.withDensity (fun x => ENNReal.ofReal (bohrRawQDensity lam x)))) = 0 at hsq_zero
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
        hcont_d.measurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
        (fun z => (h z) ^ 2) measurableSet_Icc] at hsq_zero
      have heq : (∫ z in Set.Icc (-a) a, (h z) ^ 2 * bohrRawQDensity lam z) =
          ∫ z in Set.Icc (-a) a,
            (ENNReal.ofReal (bohrRawQDensity lam z)).toReal • (h z) ^ 2 := by
        refine setIntegral_congr_fun measurableSet_Icc fun z _ => ?_
        rw [ENNReal.toReal_ofReal (hdens_nn z), smul_eq_mul, mul_comm]
      rw [heq, hsq_zero]
    have hle1 : (∫ z in Set.Icc (y - r) (y + r), ((h y) ^ 2 * bohrRawQDensity lam y) / 2) ≤
        ∫ z in Set.Icc (y - r) (y + r), (h z) ^ 2 * bohrRawQDensity lam z :=
      setIntegral_mono_on (integrableOn_const (by simp))
        (((hh.mono hsub).pow 2).mul hcont_d.continuousOn |>.integrableOn_compact isCompact_Icc)
        measurableSet_Icc hlow
    have hle2 : (∫ z in Set.Icc (y - r) (y + r), (h z) ^ 2 * bohrRawQDensity lam z) ≤
        ∫ z in Set.Icc (-a) a, (h z) ^ 2 * bohrRawQDensity lam z :=
      setIntegral_mono_set
        (((hh.pow 2).mul hcont_d.continuousOn).integrableOn_compact isCompact_Icc)
        (Filter.Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (hdens_nn z))
        (Filter.Eventually.of_forall hsub)
    have hpos_int : 0 < ∫ z in Set.Icc (y - r) (y + r), ((h y) ^ 2 * bohrRawQDensity lam y) / 2 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      nlinarith [half_pos hpos_val]
    linarith
  -- Extend from `(-a, a)` to `[-a, a]` by continuity
  intro y hy
  have hcl : y ∈ closure (Set.Ioo (-a) a) := by
    rw [closure_Ioo (by linarith : (-a) ≠ a)]
    exact hy
  have hmem := mem_closure_iff_seq_limit.mp hcl
  rcases hmem with ⟨u, hu_mem, hu_tend⟩
  have h_tend : Tendsto (fun k => h (u k)) atTop (𝓝 (h y)) :=
    (hh y hy).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
      (Filter.Eventually.of_forall fun k => Set.Ioo_subset_Icc_self (hu_mem k)))
  have h_zero : Tendsto (fun k => h (u k)) atTop (𝓝 0) := by
    have : (fun k => h (u k)) = fun _ => 0 := funext fun k => hIoo_zero (u k) (hu_mem k)
    rw [this]; exact tendsto_const_nhds
  exact tendsto_nhds_unique h_tend h_zero

/-- Real-measure eigenfunction identity for `realHermite` under `mehlerKernel`. -/
theorem realHermite_mehler_eigen {lam r : ℝ} (hl : 0 < lam) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    (∫ y, realHermite lam n y * mehlerKernel lam r x y ∂(qLaw hl : Measure ℝ)) =
      r ^ n * realHermite lam n x := by
  let θ := mehlerLift lam x
  have hθ : (Pinch.coord hl θ).val = x := coord_mehlerLift hl hx
  have heig := canonical_q_circle_mehler_eigen (T := 2 * Real.pi) lam r hl hr₀ hr₁ θ n
  have hcast : ∀ φ : CanonicalHalfAngle,
      canonicalQCircleWeight lam φ * canonicalQNormalizedHermite lam (n : ℤ) φ *
        canonicalQCircleMehler lam r θ φ =
        ((Pinch.wgt lam φ * (realHermite lam n (Pinch.coord hl φ).val *
          mehlerKernel lam r x (Pinch.coord hl φ).val) : ℝ) : ℂ) := fun φ => by
    rw [← Pinch.wgt_cast hl φ, canonicalQNormalizedHermite_eq_realHermite hl n φ,
      mehlerKernel_eq_circle hl r θ φ, hθ]
    push_cast; ring
  simp_rw [hcast] at heig
  rw [canonicalQNormalizedHermite_eq_realHermite hl n θ, hθ] at heig
  let f : Cell lam → ℝ := fun y => realHermite lam n y.val * mehlerKernel lam r x y.val
  have hf_cont : Continuous f :=
    ((realHermite_continuous n).comp continuous_subtype_val).mul
      ((mehlerKernel_continuousOn_right hl hr₀ hr₁ hx).comp_continuous continuous_subtype_val
        (fun y => y.2))
  have hint_c : Integrable (fun φ : CanonicalHalfAngle =>
      ((Pinch.wgt lam φ * f (Pinch.coord hl φ) : ℝ) : ℂ)) AddCircle.haarAddCircle :=
    (Complex.continuous_ofReal.comp ((Pinch.wgt_cont hl).mul (hf_cont.comp (Pinch.coord_cont hl))))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : (∫ φ : CanonicalHalfAngle,
      Pinch.wgt lam φ * f (Pinch.coord hl φ) ∂AddCircle.haarAddCircle) =
      r ^ n * realHermite lam n x := by
    have h1 := congrArg Complex.re heig
    change Complex.reCLM (∫ φ : CanonicalHalfAngle,
      ((Pinch.wgt lam φ * f (Pinch.coord hl φ) : ℝ) : ℂ) ∂AddCircle.haarAddCircle) =
      ((r : ℂ) ^ n * (realHermite lam n x : ℂ)).re at h1
    rw [← Complex.reCLM.integral_comp_comm hint_c] at h1
    simpa [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul] using h1
  have hfold := Pinch.fold hl (f := f) hf_cont
  have hmass := SourceLimit.mass_identity hl ⟨f, hf_cont⟩
  have hae : (fun y : ℝ => (⟨f, hf_cont⟩ : SingleTest lam) (SourceLimit.point hl y)) =ᵐ[(qLaw hl : Measure ℝ)]
      fun y => realHermite lam n y * mehlerKernel lam r x y := by
    filter_upwards [SourceLimit.supported hl] with y hy
    change realHermite lam n (SourceLimit.point hl y).val *
      mehlerKernel lam r x (SourceLimit.point hl y).val = _
    rw [SourceLimit.point, Set.projIcc_of_mem _ (abs_le.mp hy)]
  rw [← integral_congr_ae hae, hmass]
  change (∫ y : Cell lam, f y ∂bohrRawQProbabilityMeasure lam) = r ^ n * realHermite lam n x
  rw [← hfold]
  exact hre

/-- Exact `q`-Hermite orthogonality on `([-a, a], qLaw hl)` from `canonical_q_hermite_triple_mean`. -/
theorem realHermite_orthog {lam : ℝ} (hl : 0 < lam) (k n : ℕ) :
    (∫ y, realHermite lam k y * realHermite lam n y ∂(qLaw hl : Measure ℝ)) =
      if k = n then (canonicalQPochhammerPrefix (canonicalHeatQ lam) k)⁻¹ else 0 := by
  have htrip := canonical_q_hermite_triple_mean (T := 2 * Real.pi) lam hl (k : ℤ) (n : ℤ) 0
  have hval : canonicalQTripleCoefficient lam (k : ℤ) (n : ℤ) 0 =
      if k = n then ((canonicalQPochhammerPrefix (canonicalHeatQ lam) k : ℝ)⁻¹ : ℂ) else 0 := by
    unfold canonicalQTripleCoefficient
    by_cases hkn : k = n
    · subst hkn
      have hpar : ((k : ℤ) + (k : ℤ) + 0) % 2 = 0 := by omega
      have h1 : ((k : ℤ) + (k : ℤ) - 0) / 2 = (k : ℤ) := by omega
      have h2 : ((k : ℤ) + 0 - (k : ℤ)) / 2 = 0 := by omega
      rw [if_pos hpar, if_pos rfl, h1, h2]
      have hF0 : canonicalQInversePrefix lam 0 = 1 := by
        simp [canonicalQInversePrefix, canonicalQPochhammerPrefix]
      have hFk : canonicalQInversePrefix lam (k : ℤ) =
          ((canonicalQPochhammerPrefix (canonicalHeatQ lam) k : ℝ)⁻¹ : ℂ) := by
        simp [canonicalQInversePrefix]
      rw [hFk, hF0, mul_one, mul_one]
    · rw [if_neg hkn]
      split_ifs with hpar
      · by_cases hlt : k < n
        · have hneg : ¬ 0 ≤ ((k : ℤ) + 0 - (n : ℤ)) / 2 := by omega
          have hF : canonicalQInversePrefix lam (((k : ℤ) + 0 - (n : ℤ)) / 2) = 0 :=
            if_neg hneg
          rw [hF, mul_zero, zero_mul]
        · have hgt : n < k := by omega
          have hneg : ¬ 0 ≤ ((n : ℤ) + 0 - (k : ℤ)) / 2 := by omega
          have hF : canonicalQInversePrefix lam (((n : ℤ) + 0 - (k : ℤ)) / 2) = 0 :=
            if_neg hneg
          rw [hF, mul_zero]
      · rfl
  rw [hval] at htrip
  unfold canonicalQHermiteTripleMean at htrip
  have h0 : ∀ φ : CanonicalHalfAngle, canonicalQNormalizedHermite lam 0 φ = 1 := fun φ => by
    simp [canonicalQNormalizedHermite, canonicalQInversePrefix, canonicalQPochhammerPrefix,
      canonical_q_hermite_circle_zero]
  have hcast : ∀ φ : CanonicalHalfAngle,
      canonicalQCircleWeight lam φ * canonicalQNormalizedHermite lam (k : ℤ) φ *
        canonicalQNormalizedHermite lam (n : ℤ) φ * canonicalQNormalizedHermite lam 0 φ =
        ((Pinch.wgt lam φ * (realHermite lam k (Pinch.coord hl φ).val *
          realHermite lam n (Pinch.coord hl φ).val) : ℝ) : ℂ) := fun φ => by
    rw [h0, mul_one, ← Pinch.wgt_cast hl φ,
      canonicalQNormalizedHermite_eq_realHermite hl k φ,
      canonicalQNormalizedHermite_eq_realHermite hl n φ]
    push_cast; ring
  simp_rw [hcast] at htrip
  let f : Cell lam → ℝ := fun y => realHermite lam k y.val * realHermite lam n y.val
  have hf_cont : Continuous f :=
    ((realHermite_continuous k).comp continuous_subtype_val).mul
      ((realHermite_continuous n).comp continuous_subtype_val)
  have hint_c : Integrable (fun φ : CanonicalHalfAngle =>
      ((Pinch.wgt lam φ * f (Pinch.coord hl φ) : ℝ) : ℂ)) AddCircle.haarAddCircle :=
    (Complex.continuous_ofReal.comp ((Pinch.wgt_cont hl).mul (hf_cont.comp (Pinch.coord_cont hl))))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : (∫ φ : CanonicalHalfAngle,
      Pinch.wgt lam φ * f (Pinch.coord hl φ) ∂AddCircle.haarAddCircle) =
      if k = n then (canonicalQPochhammerPrefix (canonicalHeatQ lam) k)⁻¹ else 0 := by
    have h1 := congrArg Complex.re htrip
    change Complex.reCLM (∫ φ : CanonicalHalfAngle,
      ((Pinch.wgt lam φ * f (Pinch.coord hl φ) : ℝ) : ℂ) ∂AddCircle.haarAddCircle) = _ at h1
    rw [← Complex.reCLM.integral_comp_comm hint_c] at h1
    simpa [Complex.reCLM_apply, apply_ite Complex.re] using h1
  have hfold := Pinch.fold hl (f := f) hf_cont
  have hmass := SourceLimit.mass_identity hl ⟨f, hf_cont⟩
  have hae : (fun y : ℝ => (⟨f, hf_cont⟩ : SingleTest lam) (SourceLimit.point hl y)) =ᵐ[(qLaw hl : Measure ℝ)]
      fun y => realHermite lam k y * realHermite lam n y := by
    filter_upwards [SourceLimit.supported hl] with y hy
    change realHermite lam k (SourceLimit.point hl y).val *
      realHermite lam n (SourceLimit.point hl y).val = _
    rw [SourceLimit.point, Set.projIcc_of_mem _ (abs_le.mp hy)]
  rw [← integral_congr_ae hae, hmass]
  change (∫ y : Cell lam, f y ∂bohrRawQProbabilityMeasure lam) = _
  rw [← hfold]
  exact hre

/-- Elementary bound `∑' n : ℕ, ((n + 1 : ℝ) ^ k) * r ^ n ≤ 2 ^ (k * (k + 1) / 2) / (1 - r) ^ (k + 1)`
for all `k : ℕ` and `0 ≤ r < 1`, plus summability. -/
theorem summable_add_one_pow_mul_geom (k : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ k * r ^ n) := by
  have hnorm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr₀] using hr₁
  have hpoly : ∀ j : ℕ, Summable (fun n : ℕ => (n : ℝ) ^ j * r ^ n) := fun j =>
    summable_pow_mul_geometric_of_norm_lt_one j hnorm
  have hbin : (fun n : ℕ => ((n : ℝ) + 1) ^ k * r ^ n) =
      fun (n : ℕ) => ∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℝ) * ((n : ℝ) ^ j * r ^ n)) := by
    funext n
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by simp only [one_pow, mul_one]; ring
  rw [hbin]
  exact summable_sum fun j _ => (hpoly j).mul_left _

theorem tsum_add_one_pow_mul_geom_le (k : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ k * r ^ n) ≤
      (2 : ℝ) ^ (k * (k + 1) / 2) / (1 - r) ^ (k + 1) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, zero_mul, Nat.zero_div, zero_add, pow_one,
      tsum_geometric_of_lt_one hr₀ hr₁, one_div, le_refl]
  | succ k ih =>
    have hsK := summable_add_one_pow_mul_geom (k + 1) hr₀ hr₁
    have hsK1 := summable_add_one_pow_mul_geom k hr₀ hr₁
    have hshift : (∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * r ^ n) =
        1 + r * (∑' n : ℕ, ((n : ℝ) + 2) ^ (k + 1) * r ^ n) := by
      rw [hsK.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one]
      congr 1
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      push_cast
      rw [pow_succ']
      ring
    have hs2 : Summable (fun n : ℕ => ((n : ℝ) + 2) ^ (k + 1) * r ^ n) := by
      have hle : ∀ n : ℕ, ((n : ℝ) + 2) ^ (k + 1) * r ^ n ≤
          (2 : ℝ) ^ (k + 1) * (((n : ℝ) + 1) ^ (k + 1) * r ^ n) := fun n => by
        have h1 : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by linarith
        have h2 := pow_le_pow_left₀ (by positivity) h1 (k + 1)
        rw [mul_pow] at h2
        calc ((n : ℝ) + 2) ^ (k + 1) * r ^ n
            ≤ (2 : ℝ) ^ (k + 1) * ((n : ℝ) + 1) ^ (k + 1) * r ^ n :=
              mul_le_mul_of_nonneg_right h2 (pow_nonneg hr₀ n)
          _ = (2 : ℝ) ^ (k + 1) * (((n : ℝ) + 1) ^ (k + 1) * r ^ n) := by ring
      exact (hsK.mul_left ((2 : ℝ) ^ (k + 1))).of_nonneg_of_le (fun _ => by positivity) hle
    have hdiff_pt (n : ℕ) :
        ((n : ℝ) + 2) ^ (k + 1) - ((n : ℝ) + 1) ^ (k + 1) ≤
          ((2 : ℝ) ^ (k + 1) - 1) * ((n : ℝ) + 1) ^ k := by
      have hsub := geom_sum₂_mul ((n : ℝ) + 2) ((n : ℝ) + 1) (k + 1)
      have h1 : ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 := by ring
      rw [h1, mul_one] at hsub
      rw [← hsub]
      calc ∑ j ∈ Finset.range (k + 1), ((n : ℝ) + 2) ^ j * ((n : ℝ) + 1) ^ (k + 1 - 1 - j)
          ≤ ∑ j ∈ Finset.range (k + 1), ((2 : ℝ) ^ j * ((n : ℝ) + 1) ^ j) *
              ((n : ℝ) + 1) ^ (k - j) := by
            refine Finset.sum_le_sum fun j _ => ?_
            simp only [Nat.add_sub_cancel]
            have hle : ((n : ℝ) + 2) ^ j ≤ (2 : ℝ) ^ j * ((n : ℝ) + 1) ^ j := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (by positivity) (by linarith) j
            exact mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ j) * ((n : ℝ) + 1) ^ k := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hjk]
        _ = ((2 : ℝ) ^ (k + 1) - 1) * ((n : ℝ) + 1) ^ k := by
            have hg := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (k + 1)
            rw [hg]; ring
    have h1rS : (1 - r) * (∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * r ^ n) =
        1 + r * (∑' n : ℕ, (((n : ℝ) + 2) ^ (k + 1) - ((n : ℝ) + 1) ^ (k + 1)) * r ^ n) := by
      have hsub_tsum : (∑' n : ℕ, (((n : ℝ) + 2) ^ (k + 1) - ((n : ℝ) + 1) ^ (k + 1)) * r ^ n) =
          (∑' n : ℕ, ((n : ℝ) + 2) ^ (k + 1) * r ^ n) -
          (∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * r ^ n) := by
        simp_rw [sub_mul]
        exact hs2.tsum_sub hsK
      rw [hsub_tsum]
      linarith [hshift]
    have hS1_ge : (1 : ℝ) ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ k * r ^ n := by
      have h0 := hsK1.le_tsum 0 (fun _ _ => by positivity)
      simpa using h0
    have hbound_diff : (∑' n : ℕ, (((n : ℝ) + 2) ^ (k + 1) - ((n : ℝ) + 1) ^ (k + 1)) * r ^ n) ≤
        ((2 : ℝ) ^ (k + 1) - 1) * (∑' n : ℕ, ((n : ℝ) + 1) ^ k * r ^ n) := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun n => ?_) ?_ (hsK1.mul_left _)
      · have := mul_le_mul_of_nonneg_right (hdiff_pt n) (pow_nonneg hr₀ n)
        linarith
      · exact (hsK1.mul_left ((2 : ℝ) ^ (k + 1) - 1)).of_nonneg_of_le
          (fun n => mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (by linarith) _))
            (pow_nonneg hr₀ n))
          (fun n => by
            have := mul_le_mul_of_nonneg_right (hdiff_pt n) (pow_nonneg hr₀ n)
            linarith)
    have hstep : (1 - r) * (∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * r ^ n) ≤
        (2 : ℝ) ^ (k + 1) * (∑' n : ℕ, ((n : ℝ) + 1) ^ k * r ^ n) := by
      have hnn : 0 ≤ ∑' n : ℕ, (((n : ℝ) + 2) ^ (k + 1) - ((n : ℝ) + 1) ^ (k + 1)) * r ^ n :=
        tsum_nonneg fun n => mul_nonneg
          (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (by linarith) _)) (pow_nonneg hr₀ n)
      have hrm : r * (∑' n : ℕ, (((n : ℝ) + 2) ^ (k + 1) - ((n : ℝ) + 1) ^ (k + 1)) * r ^ n) ≤
          1 * (((2 : ℝ) ^ (k + 1) - 1) * (∑' n : ℕ, ((n : ℝ) + 1) ^ k * r ^ n)) :=
        mul_le_mul hr₁.le hbound_diff hnn zero_le_one
      linarith
    have hexp : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
      have : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
      rw [show k + 1 + 1 = k + 2 by omega, this, Nat.add_mul_div_left _ _ (by norm_num)]
    rw [hexp, pow_add, pow_succ]
    have hgoal : (∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * r ^ n) ≤
        ((2 : ℝ) ^ (k + 1) * (∑' n : ℕ, ((n : ℝ) + 1) ^ k * r ^ n)) / (1 - r) :=
      (le_div_iff₀' h1r).mpr hstep
    calc (∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * r ^ n)
        ≤ (2 : ℝ) ^ (k + 1) * (∑' n : ℕ, ((n : ℝ) + 1) ^ k * r ^ n) / (1 - r) := hgoal
      _ ≤ (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (k * (k + 1) / 2) / (1 - r) ^ (k + 1)) / (1 - r) := by
            gcongr
      _ = (2 : ℝ) ^ (k * (k + 1) / 2) * (2 : ℝ) ^ (k + 1) / ((1 - r) ^ (k + 1) * (1 - r)) := by
            field_simp [h1r.ne']

/-- Exact `q`-Hermite spectral expansion of `mehlerKernel lam r x y` on `[-a, a]²` for `0 ≤ r < 1`. -/
theorem mehlerKernel_eq_tsum_hermite {lam r : ℝ} (hl : 0 < lam) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    {x y : ℝ} (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    mehlerKernel lam r x y =
      ∑' n : ℕ, r ^ n * canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
        realHermite lam n x * realHermite lam n y := by
  let B := canonicalHeatPochhammer lam
  have hB : 0 < B := (canonical_heat_pochhammer_range lam hl).1
  let term : ℕ → ℝ → ℝ := fun n z =>
    r ^ n * canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
      realHermite lam n x * realHermite lam n z
  let maj : ℕ → ℝ := fun n => (((n : ℝ) + 1) ^ 2 * r ^ n) * ((B ^ 6)⁻¹)
  have hmaj_sum : Summable maj :=
    (summable_add_one_pow_mul_geom 2 hr₀ hr₁).mul_right _
  have hterm_le (n : ℕ) (z : ℝ) : ‖term n z‖ ≤ maj n := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr₀ n)]
    have hP := canonical_q_pochhammer_prefix_bounds lam hl n
    rw [abs_of_nonneg (hB.le.trans hP.1)]
    have h1 := realHermite_abs_le hl n x
    have h2 := realHermite_abs_le hl n z
    calc r ^ n * canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
          |realHermite lam n x| * |realHermite lam n z|
        ≤ r ^ n * 1 * (((n : ℝ) + 1) * (B ^ 3)⁻¹) * (((n : ℝ) + 1) * (B ^ 3)⁻¹) := by
            have hP1 : canonicalQPochhammerPrefix (canonicalHeatQ lam) n ≤ 1 := hP.2
            gcongr
      _ = maj n := by dsimp only [maj]; field_simp [hB.ne']
  have hcont_rhs : Continuous (fun z => ∑' n : ℕ, term n z) :=
    continuous_tsum (fun n => continuous_const.mul (realHermite_continuous n)) hmaj_sum hterm_le
  let diff : ℝ → ℝ := fun z => mehlerKernel lam r x z - ∑' n : ℕ, term n z
  have hcont_diff : ContinuousOn diff (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
    (mehlerKernel_continuousOn_right hl hr₀ hr₁ hx).sub hcont_rhs.continuousOn
  have horth (k : ℕ) : (∫ z, realHermite lam k z * diff z ∂(qLaw hl : Measure ℝ)) = 0 := by
    have hIcc_ae : ∀ᵐ z ∂(qLaw hl : Measure ℝ), z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
      filter_upwards [SourceLimit.supported hl] with z hz; exact abs_le.mp hz
    have hint_lhs : Integrable (fun z => realHermite lam k z * mehlerKernel lam r x z)
        (qLaw hl : Measure ℝ) := by
      have h1 : IntegrableOn (fun z => realHermite lam k z * mehlerKernel lam r x z)
          (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) (qLaw hl : Measure ℝ) :=
        (((realHermite_continuous (lam := lam) k).continuousOn).mul
          (mehlerKernel_continuousOn_right hl hr₀ hr₁ hx)).integrableOn_compact isCompact_Icc
      rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hIcc_ae] at h1
    have hint_rhs : Integrable (fun z => realHermite lam k z * ∑' n : ℕ, term n z)
        (qLaw hl : Measure ℝ) := by
      have h1 : IntegrableOn (fun z => realHermite lam k z * ∑' n : ℕ, term n z)
          (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) (qLaw hl : Measure ℝ) :=
        (((realHermite_continuous (lam := lam) k).continuousOn).mul
          hcont_rhs.continuousOn).integrableOn_compact isCompact_Icc
      rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hIcc_ae] at h1
    have hsplit : (fun z => realHermite lam k z * diff z) =
        fun z => realHermite lam k z * mehlerKernel lam r x z -
          realHermite lam k z * ∑' n : ℕ, term n z := by
      funext z; dsimp [diff]; ring
    rw [hsplit, integral_sub hint_lhs hint_rhs, realHermite_mehler_eigen hl hr₀ hr₁ k hx]
    have hterm_int (n : ℕ) : Integrable (fun z => realHermite lam k z * term n z)
        (qLaw hl : Measure ℝ) := by
      have h1 : IntegrableOn (fun z => realHermite lam k z * term n z)
          (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) (qLaw hl : Measure ℝ) :=
        (((realHermite_continuous (lam := lam) k).continuousOn).mul
          (continuous_const.mul (realHermite_continuous (lam := lam) n)).continuousOn).integrableOn_compact
          isCompact_Icc
      rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hIcc_ae] at h1
    have hsum_int : Summable (fun n : ℕ =>
        ∫ z, ‖realHermite lam k z * term n z‖ ∂(qLaw hl : Measure ℝ)) := by
      refine (hmaj_sum.mul_left (((k : ℝ) + 1) * (B ^ 3)⁻¹)).of_nonneg_of_le
        (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      have hle : (∫ z, ‖realHermite lam k z * term n z‖ ∂(qLaw hl : Measure ℝ)) ≤
          ∫ _z, (((k : ℝ) + 1) * (B ^ 3)⁻¹) * maj n ∂(qLaw hl : Measure ℝ) := by
        refine integral_mono (hterm_int n).norm (integrable_const _) fun z => ?_
        rw [norm_mul]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using realHermite_abs_le hl k z)
          (hterm_le n z) (norm_nonneg _) (by positivity)
      simpa using hle
    have hswap : (∫ z, realHermite lam k z * ∑' n : ℕ, term n z ∂(qLaw hl : Measure ℝ)) =
        ∑' n : ℕ, ∫ z, realHermite lam k z * term n z ∂(qLaw hl : Measure ℝ) := by
      have hmul : (fun z => realHermite lam k z * ∑' n : ℕ, term n z) =
          fun z => ∑' n : ℕ, realHermite lam k z * term n z := by
        funext z; rw [tsum_mul_left]
      rw [hmul, integral_tsum_of_summable_integral_norm hterm_int hsum_int]
    rw [hswap]
    have heval (n : ℕ) : (∫ z, realHermite lam k z * term n z ∂(qLaw hl : Measure ℝ)) =
        if n = k then r ^ k * realHermite lam k x else 0 := by
      have hfac : (fun z => realHermite lam k z * term n z) =
          fun z => (r ^ n * canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
            realHermite lam n x) * (realHermite lam k z * realHermite lam n z) := by
        funext z; dsimp [term]; ring
      rw [hfac, integral_const_mul, realHermite_orthog hl k n]
      by_cases hnk : n = k
      · subst hnk
        simp only [↓reduceIte]
        have hPpos : (canonicalQPochhammerPrefix (canonicalHeatQ lam) n : ℝ) ≠ 0 :=
          (hB.trans_le (canonical_q_pochhammer_prefix_bounds lam hl n).1).ne'
        field_simp [hPpos]
      · have hkn : k ≠ n := Ne.symm hnk
        simp [hnk, hkn]
    simp_rw [heval, tsum_ite_eq, _root_.sub_self]
  have hzero := continuousOn_eq_zero_of_integral_hermite_zero hl hcont_diff horth y hy
  linarith [show diff y = 0 from hzero]

/-- Exact continuous semigroup identity for `mehlerKernel` on `([-a, a], qLaw hl)`:
`∫ z, k_r(x, z) * k_s(z, y) ∂(qLaw hl) = k_{r * s}(x, y)` for `0 ≤ r, s < 1`. -/
theorem mehlerKernel_semigroup {lam r s : ℝ} (hl : 0 < lam)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hs₀ : 0 ≤ s) (hs₁ : s < 1)
    {x y : ℝ} (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    (∫ z, mehlerKernel lam r x z * mehlerKernel lam s z y ∂(qLaw hl : Measure ℝ)) =
      mehlerKernel lam (r * s) x y := by
  let B := canonicalHeatPochhammer lam
  have hB : 0 < B := (canonical_heat_pochhammer_range lam hl).1
  have hIcc_ae : ∀ᵐ z ∂(qLaw hl : Measure ℝ), z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
    filter_upwards [SourceLimit.supported hl] with z hz; exact abs_le.mp hz
  let term : ℕ → ℝ → ℝ := fun n z =>
    r ^ n * canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
      realHermite lam n x * (realHermite lam n z * mehlerKernel lam s y z)
  have hae : (fun z => mehlerKernel lam r x z * mehlerKernel lam s z y) =ᵐ[(qLaw hl : Measure ℝ)]
      fun z => ∑' n : ℕ, term n z := by
    filter_upwards [hIcc_ae] with z hz
    rw [mehlerKernel_eq_tsum_hermite hl hr₀ hr₁ hx hz, mehlerKernel_symm lam s z y, ← tsum_mul_right]
    refine tsum_congr fun n => ?_; dsimp [term]; ring
  obtain ⟨K, hK⟩ := (isCompact_Icc.exists_bound_of_continuousOn
    (mehlerKernel_continuousOn_right hl hs₀ hs₁ hy))
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK y hy)
  have hterm_int (n : ℕ) : Integrable (term n) (qLaw hl : Measure ℝ) := by
    have h1 : IntegrableOn (term n)
        (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) (qLaw hl : Measure ℝ) :=
      (continuousOn_const.mul ((realHermite_continuous (lam := lam) n).continuousOn.mul
        (mehlerKernel_continuousOn_right hl hs₀ hs₁ hy))).integrableOn_compact isCompact_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hIcc_ae] at h1
  have hsum_int : Summable (fun n : ℕ => ∫ z, ‖term n z‖ ∂(qLaw hl : Measure ℝ)) := by
    refine ((summable_add_one_pow_mul_geom 2 hr₀ hr₁).mul_right (K * (B ^ 6)⁻¹)).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
    have hle : (∫ z, ‖term n z‖ ∂(qLaw hl : Measure ℝ)) ≤
        ∫ _z, ((n : ℝ) + 1) ^ 2 * r ^ n * (K * (B ^ 6)⁻¹) ∂(qLaw hl : Measure ℝ) := by
      refine integral_mono_ae (hterm_int n).norm (integrable_const _) ?_
      filter_upwards [hIcc_ae] with z hz
      dsimp only [term]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg hr₀ n)]
      have hP := canonical_q_pochhammer_prefix_bounds lam hl n
      rw [abs_of_nonneg (hB.le.trans hP.1)]
      have h1 := realHermite_abs_le hl n x
      have h2 := realHermite_abs_le hl n z
      have h3 : |mehlerKernel lam s y z| ≤ K := by simpa [Real.norm_eq_abs] using hK z hz
      calc r ^ n * canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
            |realHermite lam n x| * (|realHermite lam n z| * |mehlerKernel lam s y z|)
          ≤ r ^ n * 1 * (((n : ℝ) + 1) * (B ^ 3)⁻¹) *
              ((((n : ℝ) + 1) * (B ^ 3)⁻¹) * K) := by
              have hP1 := hP.2
              gcongr
        _ = ((n : ℝ) + 1) ^ 2 * r ^ n * (K * (B ^ 6)⁻¹) := by field_simp [hB.ne']
    simpa using hle
  rw [integral_congr_ae hae, ← integral_tsum_of_summable_integral_norm hterm_int hsum_int,
    mehlerKernel_eq_tsum_hermite hl (mul_nonneg hr₀ hs₀)
      ((mul_le_of_le_one_right hr₀ hs₁.le).trans_lt hr₁) hx hy]
  refine tsum_congr fun n => ?_
  dsimp only [term]
  rw [integral_const_mul, realHermite_mehler_eigen hl hs₀ hs₁ n hy, mul_pow]
  ring

/-- Native `q`-Mehler transition operator `(T_b f)(x) = ∫ y, k_b(x, y) f(y) ∂(qLaw hl)`. -/
def mehlerOp {lam : ℝ} (hl : 0 < lam) (b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, mehlerKernel lam (Real.exp (-b)) x y * f y ∂(qLaw hl : Measure ℝ)

/-- Semigroup property `T_b (T_s f) = T_{b + s} f` on continuous functions on `[-a, a]`. -/
theorem mehlerOp_comp {lam b s : ℝ} (hl : 0 < lam) (hb : 0 < b) (hs : 0 < s)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    {x : ℝ} (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    mehlerOp hl b (mehlerOp hl s f) x = mehlerOp hl (b + s) f x := by
  have hrb₀ : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have hrb₁ : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrs₀ : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have hrs₁ : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hIcc_ae : ∀ᵐ z ∂(qLaw hl : Measure ℝ), z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
    filter_upwards [SourceLimit.supported hl] with z hz; exact abs_le.mp hz
  have hIcc_prod : ∀ᵐ p ∂((qLaw hl : Measure ℝ).prod (qLaw hl : Measure ℝ)),
      p ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ
        Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
    exact (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ =>
        p ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ
          Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
      (measurableSet_Icc.prod measurableSet_Icc)).mpr (by
        filter_upwards [hIcc_ae] with y hy
        filter_upwards [hIcc_ae] with z hz
        exact ⟨hy, hz⟩)
  have hprod : Integrable (fun p : ℝ × ℝ =>
      mehlerKernel lam (Real.exp (-b)) x p.1 * (mehlerKernel lam (Real.exp (-s)) p.1 p.2 * f p.2))
      ((qLaw hl : Measure ℝ).prod (qLaw hl : Measure ℝ)) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ =>
        mehlerKernel lam (Real.exp (-b)) x p.1 * (mehlerKernel lam (Real.exp (-s)) p.1 p.2 * f p.2))
        (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ
          Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
      ((mehlerKernel_continuousOn_right hl hrb₀ hrb₁ hx).comp continuous_fst.continuousOn (fun p hp => hp.1)).mul
        ((mehlerKernel_continuousOn hl hrs₀ hrs₁).mul (hf.comp continuous_snd.continuousOn (fun p hp => hp.2)))
    have h1 := hc.integrableOn_compact
      (μ := ((qLaw hl : Measure ℝ).prod (qLaw hl : Measure ℝ)))
      (isCompact_Icc.prod isCompact_Icc)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hIcc_prod] at h1
  unfold mehlerOp
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hprod]
  refine integral_congr_ae ?_
  filter_upwards [hIcc_ae] with y hy
  have hpull : (fun z => mehlerKernel lam (Real.exp (-b)) x z *
      (mehlerKernel lam (Real.exp (-s)) z y * f y)) =
      fun z => (mehlerKernel lam (Real.exp (-b)) x z * mehlerKernel lam (Real.exp (-s)) z y) * f y := by
    funext z; ring
  rw [hpull, integral_mul_const, mehlerKernel_semigroup hl hrb₀ hrb₁ hrs₀ hrs₁ hx hy,
    ← Real.exp_add, show -b + -s = -(b + s) by ring]

/-! ### Pure trigonometric Lipschitz bound for `realHermite` and `mehlerKernel` -/

private theorem abs_sin_nat_mul_le (m : ℕ) (α : ℝ) :
    |Real.sin ((m : ℝ) * α)| ≤ (m : ℝ) * |Real.sin α| := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    calc |Real.sin ((m : ℝ) * α) * Real.cos α + Real.cos ((m : ℝ) * α) * Real.sin α|
        ≤ |Real.sin ((m : ℝ) * α) * Real.cos α| + |Real.cos ((m : ℝ) * α) * Real.sin α| :=
          abs_add_le _ _
      _ = |Real.sin ((m : ℝ) * α)| * |Real.cos α| + |Real.cos ((m : ℝ) * α)| * |Real.sin α| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin ((m : ℝ) * α)| * 1 + 1 * |Real.sin α| := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ ≤ (m : ℝ) * |Real.sin α| + |Real.sin α| := by linarith
      _ = ((m : ℝ) + 1) * |Real.sin α| := by ring

private theorem abs_cos_int_mul_sub_le (k : ℤ) (α β : ℝ) :
    |Real.cos ((k : ℝ) * α) - Real.cos ((k : ℝ) * β)| ≤
      (k : ℝ) ^ 2 * |Real.cos α - Real.cos β| := by
  let m : ℕ := k.natAbs
  have hmk : |(k : ℝ)| = (m : ℝ) := by
    simp [m]
  have hcos_eq (u : ℝ) : Real.cos ((k : ℝ) * u) = Real.cos ((m : ℝ) * u) := by
    by_cases hk : 0 ≤ k
    · have : (k : ℝ) = (m : ℝ) := by rw [← hmk, abs_of_nonneg (by exact_mod_cast hk)]
      rw [this]
    · have : (k : ℝ) = -(m : ℝ) := by
        have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hk
        linarith [abs_of_nonpos hk']
      rw [this, neg_mul, Real.cos_neg]
  rw [hcos_eq α, hcos_eq β, show (k : ℝ) ^ 2 = (m : ℝ) ^ 2 by rw [← sq_abs, hmk]]
  rw [Real.cos_sub_cos, Real.cos_sub_cos]
  have ha1 : ((m : ℝ) * α + (m : ℝ) * β) / 2 = (m : ℝ) * ((α + β) / 2) := by ring
  have ha2 : ((m : ℝ) * α - (m : ℝ) * β) / 2 = (m : ℝ) * ((α - β) / 2) := by ring
  rw [ha1, ha2]
  simp only [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc 2 * |Real.sin ((m : ℝ) * ((α + β) / 2))| * |Real.sin ((m : ℝ) * ((α - β) / 2))|
      ≤ 2 * ((m : ℝ) * |Real.sin ((α + β) / 2)|) * ((m : ℝ) * |Real.sin ((α - β) / 2)|) := by
        have h1 := abs_sin_nat_mul_le m ((α + β) / 2)
        have h2 := abs_sin_nat_mul_le m ((α - β) / 2)
        gcongr
    _ = (m : ℝ) ^ 2 * (2 * |Real.sin ((α + β) / 2)| * |Real.sin ((α - β) / 2)|) := by ring

private theorem realHermite_eq_cos_sum {lam : ℝ} (hl : 0 < lam) (n : ℕ) (x : ℝ) :
    realHermite lam n x =
      (canonicalQPochhammerPrefix (canonicalHeatQ lam) n)⁻¹ *
        ∑ j ∈ Finset.range (n + 1),
          canonicalQChoose (canonicalHeatQ lam) n j *
            Real.cos ((((n : ℤ) - 2 * (j : ℤ)) : ℝ) * Real.arccos (x / bohrRawRadius lam)) := by
  unfold realHermite canonicalQNormalizedHermite canonicalQInversePrefix canonicalCircleQHermite
  simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
  rw [Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.normSq_ofReal]
  simp only [neg_zero, zero_div, zero_mul, sub_zero]
  have hPpos : (canonicalQPochhammerPrefix (canonicalHeatQ lam) n : ℝ) ≠ 0 :=
    ((canonical_heat_pochhammer_range lam hl).1.trans_le
      (canonical_q_pochhammer_prefix_bounds lam hl n).1).ne'
  rw [show (canonicalQPochhammerPrefix (canonicalHeatQ lam) n : ℝ) /
      (canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
        canonicalQPochhammerPrefix (canonicalHeatQ lam) n) =
      (canonicalQPochhammerPrefix (canonicalHeatQ lam) n)⁻¹ by field_simp [hPpos],
    Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  unfold mehlerLift canonicalQEdgeAngle
  rw [mul_div_cancel₀ _ hl.ne', fourier_coe_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg : 2 * ↑Real.pi * Complex.I * ↑((n : ℤ) - 2 * ↑j) *
      ↑(Real.arccos (x / bohrRawRadius lam)) / ↑(2 * Real.pi) =
      (((((n : ℤ) - 2 * (j : ℤ)) : ℝ) * Real.arccos (x / bohrRawRadius lam) : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp [hpi]
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Spatial Lipschitz estimate for `realHermite lam n` on `[-a, a]`:
`|φ_n(x₁) - φ_n(x₂)| ≤ ((n + 1)³ / (a B³)) |x₁ - x₂|`. -/
theorem realHermite_lipschitz {lam : ℝ} (hl : 0 < lam) (n : ℕ) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hx₂ : x₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    |realHermite lam n x₁ - realHermite lam n x₂| ≤
      ((n : ℝ) + 1) ^ 3 * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ * |x₁ - x₂| := by
  let a := bohrRawRadius lam
  let B := canonicalHeatPochhammer lam
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < B := (canonical_heat_pochhammer_range lam hl).1
  have hP := canonical_q_pochhammer_prefix_bounds lam hl n
  have hPpos : 0 < canonicalQPochhammerPrefix (canonicalHeatQ lam) n := hB.trans_le hP.1
  have hcos (x : ℝ) (hx : x ∈ Set.Icc (-a) a) : Real.cos (Real.arccos (x / a)) = x / a := by
    have hmem : x / a ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, le_div_iff₀ ha, div_le_iff₀ ha]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact Real.cos_arccos hmem.1 hmem.2
  rw [realHermite_eq_cos_sum hl n x₁, realHermite_eq_cos_sum hl n x₂, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hPpos)]
  have hsum_le : |∑ j ∈ Finset.range (n + 1),
      (canonicalQChoose (canonicalHeatQ lam) n j *
        Real.cos ((((n : ℤ) - 2 * (j : ℤ)) : ℝ) * Real.arccos (x₁ / a)) -
       canonicalQChoose (canonicalHeatQ lam) n j *
        Real.cos ((((n : ℤ) - 2 * (j : ℤ)) : ℝ) * Real.arccos (x₂ / a)))| ≤
      ((n : ℝ) + 1) ^ 3 * (B ^ 2)⁻¹ * (|x₁ - x₂| / a) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range (n + 1),
          |canonicalQChoose (canonicalHeatQ lam) n j *
            Real.cos ((((n : ℤ) - 2 * (j : ℤ)) : ℝ) * Real.arccos (x₁ / a)) -
           canonicalQChoose (canonicalHeatQ lam) n j *
            Real.cos ((((n : ℤ) - 2 * (j : ℤ)) : ℝ) * Real.arccos (x₂ / a))|
        ≤ ∑ _j ∈ Finset.range (n + 1),
            (B ^ 2)⁻¹ * (((n : ℝ) + 1) ^ 2 * (|x₁ - x₂| / a)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hch := canonical_q_choose_bounds lam hl n j
          rw [← mul_sub, abs_mul, abs_of_nonneg hch.1]
          have hk_sq : (((n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
            have habs : |(((n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ)| ≤ (n : ℝ) + 1 := by
              rw [abs_le]
              have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
              push_cast; constructor <;> linarith
            have := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr habs
            simpa [sq_abs] using this
          have hcos_diff := abs_cos_int_mul_sub_le ((n : ℤ) - 2 * (j : ℤ))
            (Real.arccos (x₁ / a)) (Real.arccos (x₂ / a))
          rw [hcos x₁ hx₁, hcos x₂ hx₂, ← sub_div, abs_div, abs_of_pos ha] at hcos_diff
          have hcos_diff' : |Real.cos ((((n : ℤ) - 2 * (j : ℤ)) : ℝ) * Real.arccos (x₁ / a)) -
              Real.cos ((((n : ℤ) - 2 * (j : ℤ)) : ℝ) * Real.arccos (x₂ / a))| ≤
              (((n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) ^ 2 * (|x₁ - x₂| / a) := by
            simpa using hcos_diff
          have hcos_le : |Real.cos ((((n : ℤ) - 2 * (j : ℤ)) : ℝ) * Real.arccos (x₁ / a)) -
              Real.cos ((((n : ℤ) - 2 * (j : ℤ)) : ℝ) * Real.arccos (x₂ / a))| ≤
              ((n : ℝ) + 1) ^ 2 * (|x₁ - x₂| / a) :=
            hcos_diff'.trans (mul_le_mul_of_nonneg_right hk_sq (by positivity))
          exact mul_le_mul hch.2 hcos_le (abs_nonneg _) (by positivity)
      _ = ((n : ℝ) + 1) ^ 3 * (B ^ 2)⁻¹ * (|x₁ - x₂| / a) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  calc (canonicalQPochhammerPrefix (canonicalHeatQ lam) n)⁻¹ *
        |∑ j ∈ Finset.range (n + 1), _|
      ≤ B⁻¹ * (((n : ℝ) + 1) ^ 3 * (B ^ 2)⁻¹ * (|x₁ - x₂| / a)) :=
        mul_le_mul (inv_anti₀ hB hP.1) hsum_le (abs_nonneg _) (by positivity)
    _ = ((n : ℝ) + 1) ^ 3 * (a * B ^ 3)⁻¹ * |x₁ - x₂| := by
        field_simp [ha.ne', hB.ne']

/-- Spatial Lipschitz constant `C_lip(λ)` for `mehlerKernel` (`|k_b(x₁, y) - k_b(x₂, y)| ≤ C_lip b⁻⁵ |x₁ - x₂|`). -/
def mehlerLipConst (lam : ℝ) : ℝ :=
  1024 / (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 6 * (1 - Real.exp (-1)) ^ 5)

theorem mehlerLipConst_pos {lam : ℝ} (hl : 0 < lam) : 0 < mehlerLipConst lam := by
  unfold mehlerLipConst
  have ha := (bohr_raw_radius_lt_wall hl).1
  have hB := (canonical_heat_pochhammer_range lam hl).1
  have h1e : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  positivity

/-- Uniform spatial Lipschitz bound for `mehlerKernel lam (exp (-b))` on `[-a, a]²` for `0 < b ≤ 1`. -/
theorem mehlerKernel_lipschitz_left {lam b x₁ x₂ y : ℝ} (hl : 0 < lam)
    (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hx₁ : x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hx₂ : x₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    |mehlerKernel lam (Real.exp (-b)) x₁ y - mehlerKernel lam (Real.exp (-b)) x₂ y| ≤
      mehlerLipConst lam * (b ^ 5)⁻¹ * |x₁ - x₂| := by
  let r := Real.exp (-b)
  let a := bohrRawRadius lam
  let B := canonicalHeatPochhammer lam
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < B := (canonical_heat_pochhammer_range lam hl).1
  have hs (x : ℝ) : Summable (fun n : ℕ =>
      r ^ n * canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
        realHermite lam n x * realHermite lam n y) := by
    refine ((summable_add_one_pow_mul_geom 2 hr₀ hr₁).mul_right ((B ^ 6)⁻¹)).of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr₀ n)]
    have hP := canonical_q_pochhammer_prefix_bounds lam hl n
    rw [abs_of_nonneg (hB.le.trans hP.1)]
    have h1 := realHermite_abs_le hl n x
    have h2 := realHermite_abs_le hl n y
    calc r ^ n * canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
          |realHermite lam n x| * |realHermite lam n y|
        ≤ r ^ n * 1 * (((n : ℝ) + 1) * (B ^ 3)⁻¹) * (((n : ℝ) + 1) * (B ^ 3)⁻¹) := by
            have hP1 := hP.2; gcongr
      _ = ((n : ℝ) + 1) ^ 2 * r ^ n * (B ^ 6)⁻¹ := by field_simp [hB.ne']
  rw [mehlerKernel_eq_tsum_hermite hl hr₀ hr₁ hx₁ hy,
    mehlerKernel_eq_tsum_hermite hl hr₀ hr₁ hx₂ hy, ← (hs x₁).tsum_sub (hs x₂)]
  have hdiff_sum : Summable (fun n : ℕ =>
      ((n : ℝ) + 1) ^ 4 * r ^ n * ((a * B ^ 6)⁻¹ * |x₁ - x₂|)) :=
    (summable_add_one_pow_mul_geom 4 hr₀ hr₁).mul_right _
  have hpt (n : ℕ) :
      |r ^ n * canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
          realHermite lam n x₁ * realHermite lam n y -
       r ^ n * canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
          realHermite lam n x₂ * realHermite lam n y| ≤
      ((n : ℝ) + 1) ^ 4 * r ^ n * ((a * B ^ 6)⁻¹ * |x₁ - x₂|) := by
    have hfac : r ^ n * canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
          realHermite lam n x₁ * realHermite lam n y -
        r ^ n * canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
          realHermite lam n x₂ * realHermite lam n y =
        r ^ n * canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
          (realHermite lam n x₁ - realHermite lam n x₂) * realHermite lam n y := by ring
    rw [hfac, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr₀ n)]
    have hP := canonical_q_pochhammer_prefix_bounds lam hl n
    rw [abs_of_nonneg (hB.le.trans hP.1)]
    have h1 := realHermite_lipschitz hl n hx₁ hx₂
    have h2 := realHermite_abs_le hl n y
    calc r ^ n * canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
          |realHermite lam n x₁ - realHermite lam n x₂| * |realHermite lam n y|
        ≤ r ^ n * 1 * (((n : ℝ) + 1) ^ 3 * (a * B ^ 3)⁻¹ * |x₁ - x₂|) *
            (((n : ℝ) + 1) * (B ^ 3)⁻¹) := by
          have hP1 := hP.2; gcongr
      _ = ((n : ℝ) + 1) ^ 4 * r ^ n * ((a * B ^ 6)⁻¹ * |x₁ - x₂|) := by
          field_simp [ha.ne', hB.ne']
  have habs_le : |∑' n : ℕ, (r ^ n * canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
          realHermite lam n x₁ * realHermite lam n y -
       r ^ n * canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
          realHermite lam n x₂ * realHermite lam n y)| ≤
      ∑' n : ℕ, ((n : ℝ) + 1) ^ 4 * r ^ n * ((a * B ^ 6)⁻¹ * |x₁ - x₂|) := by
    have hfn : Summable (fun n : ℕ => ‖r ^ n * canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
          realHermite lam n x₁ * realHermite lam n y -
       r ^ n * canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
          realHermite lam n x₂ * realHermite lam n y‖) :=
      hdiff_sum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact hpt n)
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hfn).trans
      (Summable.tsum_le_tsum (fun n => by rw [Real.norm_eq_abs]; exact hpt n) hfn hdiff_sum)
  have h1r : (1 - Real.exp (-1)) * b ≤ 1 - r := by
    simpa [r] using one_sub_exp_mul_ge (c := 1) hb0.le hb1
  have h1e : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hS4 : (∑' n : ℕ, ((n : ℝ) + 1) ^ 4 * r ^ n) ≤
      1024 / ((1 - Real.exp (-1)) * b) ^ 5 := by
    have h1 := tsum_add_one_pow_mul_geom_le 4 hr₀ hr₁
    have hpow : (2 : ℝ) ^ (4 * (4 + 1) / 2) = 1024 := by norm_num
    rw [hpow] at h1
    exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) h1r 5))
  calc |∑' n : ℕ, _|
      ≤ (∑' n : ℕ, ((n : ℝ) + 1) ^ 4 * r ^ n) * ((a * B ^ 6)⁻¹ * |x₁ - x₂|) := by
          rw [← tsum_mul_right]; exact habs_le
    _ ≤ (1024 / ((1 - Real.exp (-1)) * b) ^ 5) * ((a * B ^ 6)⁻¹ * |x₁ - x₂|) :=
          mul_le_mul_of_nonneg_right hS4 (by positivity)
    _ = mehlerLipConst lam * (b ^ 5)⁻¹ * |x₁ - x₂| := by
          unfold mehlerLipConst; dsimp only [a, B]; rw [mul_pow]; field_simp [ha.ne', hB.ne', h1e.ne', hb0.ne']

theorem mehlerKernel_lipschitz_right {lam b x y₁ y₂ : ℝ} (hl : 0 < lam)
    (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy₁ : y₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy₂ : y₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    |mehlerKernel lam (Real.exp (-b)) x y₁ - mehlerKernel lam (Real.exp (-b)) x y₂| ≤
      mehlerLipConst lam * (b ^ 5)⁻¹ * |y₁ - y₂| := by
  rw [mehlerKernel_symm lam _ x y₁, mehlerKernel_symm lam _ x y₂]
  exact mehlerKernel_lipschitz_left hl hb0 hb1 hy₁ hy₂ hx

/-! ### Spectral time-derivative and second-order Taylor remainder for `mehlerKernel` -/

/-- Spectral time derivative `∂_t k_t(x, y) = ∑' n, (-n) e^{-tn} (q;q)_n φ_n(x) φ_n(y)`. -/
def mehlerKernelTimeDeriv (lam t x y : ℝ) : ℝ :=
  ∑' n : ℕ, (-(n : ℝ)) * Real.exp (-t * (n : ℝ)) *
    canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
    realHermite lam n x * realHermite lam n y

def mehlerTimeDerivConst (lam : ℝ) : ℝ :=
  64 / ((canonicalHeatPochhammer lam) ^ 6 * (1 - Real.exp (-1)) ^ 4)

def mehlerTimeConst (lam : ℝ) : ℝ :=
  512 / ((canonicalHeatPochhammer lam) ^ 6 * (1 - Real.exp (-1)) ^ 5)

theorem mehlerTimeDerivConst_pos {lam : ℝ} (hl : 0 < lam) : 0 < mehlerTimeDerivConst lam := by
  unfold mehlerTimeDerivConst
  have hB := (canonical_heat_pochhammer_range lam hl).1
  have h1e : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  positivity

theorem mehlerTimeConst_pos {lam : ℝ} (hl : 0 < lam) : 0 < mehlerTimeConst lam := by
  unfold mehlerTimeConst
  have hB := (canonical_heat_pochhammer_range lam hl).1
  have h1e : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  positivity

/-- Elementary scalar second-order Taylor bound for `e^{-u}`:
`0 ≤ e^{-u} - e^{-v} + (u - v) e^{-v} ≤ (1/2) e^{-min u v} (u - v)²`. -/
private theorem exp_neg_taylor_bounds (u v : ℝ) :
    0 ≤ Real.exp (-u) - Real.exp (-v) + (u - v) * Real.exp (-v) ∧
    Real.exp (-u) - Real.exp (-v) + (u - v) * Real.exp (-v) ≤
      (1 / 2) * Real.exp (-min u v) * (u - v) ^ 2 := by
  have hlo : 0 ≤ Real.exp (-u) - Real.exp (-v) + (u - v) * Real.exp (-v) := by
    have h1 := Real.add_one_le_exp (v - u)
    have h2 : Real.exp (v - u) * Real.exp (-v) = Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-v)).le
    linarith
  refine ⟨hlo, ?_⟩
  let m := min u v
  let h : ℝ → ℝ := fun w =>
    (1 / 2) * Real.exp (-m) * (w - v) ^ 2 - (Real.exp (-w) - Real.exp (-v) + (w - v) * Real.exp (-v))
  let hp : ℝ → ℝ := fun w => Real.exp (-m) * (w - v) + Real.exp (-w) - Real.exp (-v)
  have hh_deriv (w : ℝ) : HasDerivAt h (hp w) w := by
    have h1 : HasDerivAt (fun z => (1 / 2) * Real.exp (-m) * (z - v) ^ 2)
        (Real.exp (-m) * (w - v)) w := by
      have hs : HasDerivAt (fun z => (z - v) ^ 2) (2 * (w - v)) w := by
        simpa using ((hasDerivAt_id' w).sub_const v).pow 2
      simpa [mul_assoc, mul_left_comm] using hs.const_mul ((1 / 2) * Real.exp (-m))
    have h2 : HasDerivAt (fun z => Real.exp (-z) - Real.exp (-v) + (z - v) * Real.exp (-v))
        (-Real.exp (-w) + Real.exp (-v)) w := by
      have he : HasDerivAt (fun z => Real.exp (-z)) (-Real.exp (-w)) w := by
        simpa using (Real.hasDerivAt_exp (-w)).comp w (hasDerivAt_id' w).neg
      have hl : HasDerivAt (fun z => (z - v) * Real.exp (-v)) (Real.exp (-v)) w := by
        simpa using ((hasDerivAt_id' w).sub_const v).mul_const (Real.exp (-v))
      simpa using (he.sub_const (Real.exp (-v))).add hl
    convert h1.sub h2 using 1
    dsimp only [hp]; ring
  have hhp_deriv (w : ℝ) : HasDerivAt hp (Real.exp (-m) - Real.exp (-w)) w := by
    have h1 : HasDerivAt (fun z => Real.exp (-m) * (z - v)) (Real.exp (-m)) w := by
      simpa using ((hasDerivAt_id' w).sub_const v).const_mul (Real.exp (-m))
    have h2 : HasDerivAt (fun z => Real.exp (-z)) (-Real.exp (-w)) w := by
      simpa using (Real.hasDerivAt_exp (-w)).comp w (hasDerivAt_id' w).neg
    convert (h1.add h2).sub_const (Real.exp (-v)) using 1
  have hhp_mono : MonotoneOn hp (Set.Ici m) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici m)
      (fun w _ => (hhp_deriv w).continuousAt.continuousWithinAt)
      (fun w _ => (hhp_deriv w).differentiableAt.differentiableWithinAt)
      (fun w hw => ?_)
    rw [(hhp_deriv w).deriv]
    have hmw : m ≤ w := le_of_lt (by simpa [interior_Ici] using hw)
    have : Real.exp (-w) ≤ Real.exp (-m) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hhpv : hp v = 0 := by simp [hp]
  have hhv : h v = 0 := by simp [h]
  have hhu : 0 ≤ h u := by
    by_cases huv : v ≤ u
    · have hmono : MonotoneOn h (Set.Icc v u) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc v u)
          (fun w _ => (hh_deriv w).continuousAt.continuousWithinAt)
          (fun w _ => (hh_deriv w).differentiableAt.differentiableWithinAt)
          (fun w hw => ?_)
        rw [(hh_deriv w).deriv]
        have hw' : w ∈ Set.Ioo v u := by simpa [interior_Icc] using hw
        have hvw : v ≤ w := hw'.1.le
        have h1 := hhp_mono (min_le_right u v) ((min_le_right u v).trans hvw) hvw
        linarith
      have := hmono (Set.left_mem_Icc.mpr huv) (Set.right_mem_Icc.mpr huv) huv
      linarith
    · have hvu : u ≤ v := le_of_not_ge huv
      have hanti : AntitoneOn h (Set.Icc u v) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc u v)
          (fun w _ => (hh_deriv w).continuousAt.continuousWithinAt)
          (fun w _ => (hh_deriv w).differentiableAt.differentiableWithinAt)
          (fun w hw => ?_)
        rw [(hh_deriv w).deriv]
        have hw' : w ∈ Set.Ioo u v := by simpa [interior_Icc] using hw
        have hwv : w ≤ v := hw'.2.le
        have huw : u ≤ w := hw'.1.le
        have h1 := hhp_mono ((min_le_left u v).trans huw) (min_le_right u v) hwv
        linarith
      have := hanti (Set.left_mem_Icc.mpr hvu) (Set.right_mem_Icc.mpr hvu) hvu
      linarith
  dsimp only [h] at hhu
  linarith

theorem mehlerKernelTimeDeriv_continuousOn {lam t : ℝ} (hl : 0 < lam) (ht : 0 < t) :
    ContinuousOn (Function.uncurry (mehlerKernelTimeDeriv lam t))
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ
        Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  let r := Real.exp (-t)
  let B := canonicalHeatPochhammer lam
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hB : 0 < B := (canonical_heat_pochhammer_range lam hl).1
  have hcont : Continuous (fun p : ℝ × ℝ => mehlerKernelTimeDeriv lam t p.1 p.2) := by
    refine continuous_tsum (fun n => ?_)
      ((summable_add_one_pow_mul_geom 3 hr₀ hr₁).mul_right ((B ^ 6)⁻¹))
      (fun n p => ?_)
    · exact ((continuous_const.mul ((realHermite_continuous n).comp continuous_fst)).mul
        ((realHermite_continuous n).comp continuous_snd))
    · have hexp : Real.exp (-t * (n : ℝ)) = r ^ n := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (pow_nonneg hr₀ n)]
      have hP := canonical_q_pochhammer_prefix_bounds lam hl n
      rw [abs_of_nonneg (hB.le.trans hP.1)]
      have h1 := realHermite_abs_le hl n p.1
      have h2 := realHermite_abs_le hl n p.2
      calc (n : ℝ) * r ^ n * canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
            |realHermite lam n p.1| * |realHermite lam n p.2|
          ≤ ((n : ℝ) + 1) * r ^ n * 1 * (((n : ℝ) + 1) * (B ^ 3)⁻¹) *
              (((n : ℝ) + 1) * (B ^ 3)⁻¹) := by
            have hP0 : 0 ≤ canonicalQPochhammerPrefix (canonicalHeatQ lam) n := hB.le.trans hP.1
            have hP1 := hP.2
            have hn : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
            gcongr
        _ = ((n : ℝ) + 1) ^ 3 * r ^ n * (B ^ 6)⁻¹ := by field_simp [hB.ne']
  exact hcont.continuousOn

theorem mehlerKernelTimeDeriv_abs_le {lam t x y : ℝ} (hl : 0 < lam)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    |mehlerKernelTimeDeriv lam t x y| ≤ mehlerTimeDerivConst lam * (t ^ 4)⁻¹ := by
  let r := Real.exp (-t)
  let B := canonicalHeatPochhammer lam
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hB : 0 < B := (canonical_heat_pochhammer_range lam hl).1
  have hmaj := (summable_add_one_pow_mul_geom 3 hr₀ hr₁).mul_right ((B ^ 6)⁻¹)
  have hpt (n : ℕ) :
      |(-(n : ℝ)) * Real.exp (-t * (n : ℝ)) *
          canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
          realHermite lam n x * realHermite lam n y| ≤
      ((n : ℝ) + 1) ^ 3 * r ^ n * (B ^ 6)⁻¹ := by
    have hexp : Real.exp (-t * (n : ℝ)) = r ^ n := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (pow_nonneg hr₀ n)]
    have hP := canonical_q_pochhammer_prefix_bounds lam hl n
    have hP0 : 0 ≤ canonicalQPochhammerPrefix (canonicalHeatQ lam) n := hB.le.trans hP.1
    rw [abs_of_nonneg hP0]
    have h1 := realHermite_abs_le hl n x
    have h2 := realHermite_abs_le hl n y
    calc (n : ℝ) * r ^ n * canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
          |realHermite lam n x| * |realHermite lam n y|
        ≤ ((n : ℝ) + 1) * r ^ n * 1 * (((n : ℝ) + 1) * (B ^ 3)⁻¹) *
            (((n : ℝ) + 1) * (B ^ 3)⁻¹) := by
          have hP1 := hP.2; have hn : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
          dsimp only [B]; gcongr
      _ = ((n : ℝ) + 1) ^ 3 * r ^ n * (B ^ 6)⁻¹ := by field_simp [hB.ne']
  have habs_le : |mehlerKernelTimeDeriv lam t x y| ≤
      ∑' n : ℕ, ((n : ℝ) + 1) ^ 3 * r ^ n * (B ^ 6)⁻¹ := by
    unfold mehlerKernelTimeDeriv
    have hfn : Summable (fun n : ℕ => ‖(-(n : ℝ)) * Real.exp (-t * (n : ℝ)) *
        canonicalQPochhammerPrefix (canonicalHeatQ lam) n *
        realHermite lam n x * realHermite lam n y‖) :=
      hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact hpt n)
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hfn).trans
      (Summable.tsum_le_tsum (fun n => by rw [Real.norm_eq_abs]; exact hpt n) hfn hmaj)
  have h1r : (1 - Real.exp (-1)) * t ≤ 1 - r := by
    simpa [r] using one_sub_exp_mul_ge (c := 1) ht0.le ht1
  have h1e : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hS3 : (∑' n : ℕ, ((n : ℝ) + 1) ^ 3 * r ^ n) ≤ 64 / ((1 - Real.exp (-1)) * t) ^ 4 := by
    have h1 := tsum_add_one_pow_mul_geom_le 3 hr₀ hr₁
    have hpow : (2 : ℝ) ^ (3 * (3 + 1) / 2) = 64 := by norm_num
    rw [hpow] at h1
    exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) h1r 4))
  calc |mehlerKernelTimeDeriv lam t x y|
      ≤ (∑' n : ℕ, ((n : ℝ) + 1) ^ 3 * r ^ n) * (B ^ 6)⁻¹ := by
          rw [← tsum_mul_right]; exact habs_le
    _ ≤ (64 / ((1 - Real.exp (-1)) * t) ^ 4) * (B ^ 6)⁻¹ :=
          mul_le_mul_of_nonneg_right hS3 (by positivity)
    _ = mehlerTimeDerivConst lam * (t ^ 4)⁻¹ := by
          unfold mehlerTimeDerivConst; dsimp only [B]; rw [mul_pow]; field_simp [hB.ne', h1e.ne', ht0.ne']

/-- Second-order Taylor bound in time for `mehlerKernel`:
for `0 < m ≤ 1` and `s, t ≥ m`,
`|k_s(x, y) - k_t(x, y) - (s - t) * ∂_t k_t(x, y)| ≤ mehlerTimeConst lam * m⁻⁵ * (s - t)²`. -/
theorem mehlerKernel_time_taylor {lam m s t x y : ℝ} (hl : 0 < lam)
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hs : m ≤ s) (ht : m ≤ t)
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    |mehlerKernel lam (Real.exp (-s)) x y - mehlerKernel lam (Real.exp (-t)) x y -
        (s - t) * mehlerKernelTimeDeriv lam t x y| ≤
      mehlerTimeConst lam * (m ^ 5)⁻¹ * (s - t) ^ 2 := by
  let B := canonicalHeatPochhammer lam
  have hB : 0 < B := (canonical_heat_pochhammer_range lam hl).1
  have hs0 : 0 < s := hm0.trans_le hs
  have ht0 : 0 < t := hm0.trans_le ht
  have hrs₀ : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have hrs₁ : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrt₀ : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hrt₁ : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrm₀ : 0 ≤ Real.exp (-m) := (Real.exp_pos _).le
  have hrm₁ : Real.exp (-m) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let c : ℕ → ℝ := fun n =>
    canonicalQPochhammerPrefix (canonicalHeatQ lam) n * realHermite lam n x * realHermite lam n y
  have hc_abs (n : ℕ) : |c n| ≤ ((n : ℝ) + 1) ^ 2 * (B ^ 6)⁻¹ := by
    dsimp only [c]
    rw [abs_mul, abs_mul]
    have hP := canonical_q_pochhammer_prefix_bounds lam hl n
    rw [abs_of_nonneg (hB.le.trans hP.1)]
    have h1 := realHermite_abs_le hl n x
    have h2 := realHermite_abs_le hl n y
    calc canonicalQPochhammerPrefix (canonicalHeatQ lam) n * |realHermite lam n x| * |realHermite lam n y|
        ≤ 1 * (((n : ℝ) + 1) * (B ^ 3)⁻¹) * (((n : ℝ) + 1) * (B ^ 3)⁻¹) := by
          have hP1 := hP.2; gcongr
      _ = ((n : ℝ) + 1) ^ 2 * (B ^ 6)⁻¹ := by field_simp [hB.ne']
  have hsum_k (u : ℝ) (hu : 0 < u) : Summable (fun n : ℕ => Real.exp (-u) ^ n * c n) := by
    refine ((summable_add_one_pow_mul_geom 2 (Real.exp_pos (-u)).le
      (Real.exp_lt_one_iff.mpr (by linarith : -u < 0))).mul_right ((B ^ 6)⁻¹)).of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (Real.exp_pos _).le n)]
    calc Real.exp (-u) ^ n * |c n|
        ≤ Real.exp (-u) ^ n * (((n : ℝ) + 1) ^ 2 * (B ^ 6)⁻¹) :=
          mul_le_mul_of_nonneg_left (hc_abs n) (pow_nonneg (Real.exp_pos _).le n)
      _ = ((n : ℝ) + 1) ^ 2 * Real.exp (-u) ^ n * (B ^ 6)⁻¹ := by ring
  have hsum_d : Summable (fun n : ℕ => (s - t) * ((-(n : ℝ)) * Real.exp (-t * (n : ℝ)) * c n)) := by
    refine (((summable_add_one_pow_mul_geom 3 hrt₀ hrt₁).mul_right
      (|s - t| * (B ^ 6)⁻¹))).of_norm_bounded fun n => ?_
    have hexp : Real.exp (-t * (n : ℝ)) = Real.exp (-t) ^ n := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp, Real.norm_eq_abs]
    simp only [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), abs_of_nonneg (pow_nonneg hrt₀ n)]
    calc |s - t| * ((n : ℝ) * Real.exp (-t) ^ n * |c n|)
        ≤ |s - t| * (((n : ℝ) + 1) * Real.exp (-t) ^ n * (((n : ℝ) + 1) ^ 2 * (B ^ 6)⁻¹)) := by
          have hn : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
          gcongr; exact hc_abs n
      _ = ((n : ℝ) + 1) ^ 3 * Real.exp (-t) ^ n * (|s - t| * (B ^ 6)⁻¹) := by ring
  rw [mehlerKernel_eq_tsum_hermite hl hrs₀ hrs₁ hx hy,
    mehlerKernel_eq_tsum_hermite hl hrt₀ hrt₁ hx hy]
  have hrew : (s - t) * mehlerKernelTimeDeriv lam t x y =
      ∑' n : ℕ, (s - t) * ((-(n : ℝ)) * Real.exp (-t * (n : ℝ)) * c n) := by
    unfold mehlerKernelTimeDeriv
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_; dsimp [c]; ring
  have hrew_k (u : ℝ) : (∑' n : ℕ, Real.exp (-u) ^ n *
      canonicalQPochhammerPrefix (canonicalHeatQ lam) n * realHermite lam n x * realHermite lam n y) =
      ∑' n : ℕ, Real.exp (-u) ^ n * c n :=
    tsum_congr fun n => by dsimp [c]; ring
  rw [hrew_k s, hrew_k t, hrew, ← (hsum_k s hs0).tsum_sub (hsum_k t ht0),
    ← ((hsum_k s hs0).sub (hsum_k t ht0)).tsum_sub hsum_d]
  have hmaj : Summable (fun n : ℕ =>
      ((n : ℝ) + 1) ^ 4 * Real.exp (-m) ^ n * ((1 / 2) * (B ^ 6)⁻¹ * (s - t) ^ 2)) :=
    (summable_add_one_pow_mul_geom 4 hrm₀ hrm₁).mul_right _
  have hpt (n : ℕ) :
      |Real.exp (-s) ^ n * c n - Real.exp (-t) ^ n * c n -
        (s - t) * ((-(n : ℝ)) * Real.exp (-t * (n : ℝ)) * c n)| ≤
      ((n : ℝ) + 1) ^ 4 * Real.exp (-m) ^ n * ((1 / 2) * (B ^ 6)⁻¹ * (s - t) ^ 2) := by
    have hes : Real.exp (-s) ^ n = Real.exp (-(s * (n : ℝ))) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have het : Real.exp (-t) ^ n = Real.exp (-(t * (n : ℝ))) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have het' : Real.exp (-t * (n : ℝ)) = Real.exp (-(t * (n : ℝ))) := by congr 1; ring
    have hfac : Real.exp (-s) ^ n * c n - Real.exp (-t) ^ n * c n -
        (s - t) * ((-(n : ℝ)) * Real.exp (-t * (n : ℝ)) * c n) =
        (Real.exp (-(s * (n : ℝ))) - Real.exp (-(t * (n : ℝ))) +
          (s * (n : ℝ) - t * (n : ℝ)) * Real.exp (-(t * (n : ℝ)))) * c n := by
      rw [hes, het, het']; ring
    rw [hfac, abs_mul]
    have htay := exp_neg_taylor_bounds (s * (n : ℝ)) (t * (n : ℝ))
    rw [abs_of_nonneg htay.1]
    have hmin_ge : m * (n : ℝ) ≤ min (s * (n : ℝ)) (t * (n : ℝ)) :=
      le_min (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n))
             (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg n))
    have hexp_le : Real.exp (-min (s * (n : ℝ)) (t * (n : ℝ))) ≤ Real.exp (-m) ^ n := by
      have : Real.exp (-m) ^ n = Real.exp (-(m * (n : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [this]
      exact Real.exp_le_exp.mpr (by linarith)
    have hrem : Real.exp (-(s * (n : ℝ))) - Real.exp (-(t * (n : ℝ))) +
        (s * (n : ℝ) - t * (n : ℝ)) * Real.exp (-(t * (n : ℝ))) ≤
        (1 / 2) * Real.exp (-m) ^ n * ((n : ℝ) + 1) ^ 2 * (s - t) ^ 2 := by
      have hsq : (s * (n : ℝ) - t * (n : ℝ)) ^ 2 = (n : ℝ) ^ 2 * (s - t) ^ 2 := by ring
      have hn : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) 2
      calc _ ≤ (1 / 2) * Real.exp (-min (s * (n : ℝ)) (t * (n : ℝ))) *
              ((n : ℝ) ^ 2 * (s - t) ^ 2) := by rw [← hsq]; exact htay.2
        _ ≤ (1 / 2) * Real.exp (-m) ^ n * (((n : ℝ) + 1) ^ 2 * (s - t) ^ 2) := by gcongr
        _ = (1 / 2) * Real.exp (-m) ^ n * ((n : ℝ) + 1) ^ 2 * (s - t) ^ 2 := by ring
    calc _ ≤ ((1 / 2) * Real.exp (-m) ^ n * ((n : ℝ) + 1) ^ 2 * (s - t) ^ 2) *
              (((n : ℝ) + 1) ^ 2 * (B ^ 6)⁻¹) :=
            mul_le_mul hrem (hc_abs n) (abs_nonneg _) (by positivity)
      _ = ((n : ℝ) + 1) ^ 4 * Real.exp (-m) ^ n * ((1 / 2) * (B ^ 6)⁻¹ * (s - t) ^ 2) := by ring
  have habs_le : |∑' n : ℕ, (Real.exp (-s) ^ n * c n - Real.exp (-t) ^ n * c n -
        (s - t) * ((-(n : ℝ)) * Real.exp (-t * (n : ℝ)) * c n))| ≤
      ∑' n : ℕ, ((n : ℝ) + 1) ^ 4 * Real.exp (-m) ^ n * ((1 / 2) * (B ^ 6)⁻¹ * (s - t) ^ 2) := by
    have hfn : Summable (fun n : ℕ => ‖Real.exp (-s) ^ n * c n - Real.exp (-t) ^ n * c n -
        (s - t) * ((-(n : ℝ)) * Real.exp (-t * (n : ℝ)) * c n)‖) :=
      hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact hpt n)
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hfn).trans
      (Summable.tsum_le_tsum (fun n => by rw [Real.norm_eq_abs]; exact hpt n) hfn hmaj)
  have h1r : (1 - Real.exp (-1)) * m ≤ 1 - Real.exp (-m) := by
    simpa using one_sub_exp_mul_ge (c := 1) hm0.le hm1
  have h1e : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hS4 : (∑' n : ℕ, ((n : ℝ) + 1) ^ 4 * Real.exp (-m) ^ n) ≤
      1024 / ((1 - Real.exp (-1)) * m) ^ 5 := by
    have h1 := tsum_add_one_pow_mul_geom_le 4 hrm₀ hrm₁
    have hpow : (2 : ℝ) ^ (4 * (4 + 1) / 2) = 1024 := by norm_num
    rw [hpow] at h1
    exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) h1r 5))
  calc |∑' n : ℕ, _|
      ≤ (∑' n : ℕ, ((n : ℝ) + 1) ^ 4 * Real.exp (-m) ^ n) * ((1 / 2) * (B ^ 6)⁻¹ * (s - t) ^ 2) := by
          rw [← tsum_mul_right]; exact habs_le
    _ ≤ (1024 / ((1 - Real.exp (-1)) * m) ^ 5) * ((1 / 2) * (B ^ 6)⁻¹ * (s - t) ^ 2) :=
          mul_le_mul_of_nonneg_right hS4 (by positivity)
    _ = mehlerTimeConst lam * (m ^ 5)⁻¹ * (s - t) ^ 2 := by
          unfold mehlerTimeConst; dsimp only [B]; rw [mul_pow]; field_simp [hB.ne', h1e.ne', hm0.ne']; ring

end MehlerSpectralAndSemigroup

/-! ## Section 4: Return B — Discretization, Poissonization & Joint-Cell Comparison -/

section ReturnBNativeTransition

/-- Right-side cell average `avgRight hl hD t i y = D * ∫_{I_i} k_t(x, y) dμ_q(x)`. -/
def avgRight {lam : ℝ} (hl : 0 < lam) {D : ℕ} (hD : 0 < D) (t : ℝ) (i : Fin D) (y : ℝ) : ℝ :=
  (D : ℝ) * ∫ x in Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)),
    mehlerKernel lam (Real.exp (-t)) x y ∂(qLaw hl : Measure ℝ)

/-- Cell-pair density average `cellAvg hl hD t i j = D² ∫_{I_i×I_j} k_t(x, y) dμ_q²`. -/
def cellAvg {lam : ℝ} (hl : 0 < lam) {D : ℕ} (hD : 0 < D) (t : ℝ) (i j : Fin D) : ℝ :=
  (D : ℝ) ^ 2 *
    ∫ x in Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)),
      ∫ y in Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1)),
        mehlerKernel lam (Real.exp (-t)) x y ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)

/-- Cell-pair average of the spectral time derivative `∂_t k_t`. -/
def cellAvgDeriv {lam : ℝ} (hl : 0 < lam) {D : ℕ} (hD : 0 < D) (t : ℝ) (i j : Fin D) : ℝ :=
  (D : ℝ) ^ 2 *
    ∫ x in Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)),
      ∫ y in Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1)),
        mehlerKernelTimeDeriv lam t x y ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)

private theorem cellAvg_eq_D_mul_physicalSwapRates {lam b : ℝ} (hl : 0 < lam) (hb : 0 < b)
    {D : ℕ} (hD : 0 < D) (i j : Fin D) :
    cellAvg hl hD b i j = (D : ℝ) * physicalSwapRates lam b D i j := by
  rw [physicalSwapRates_eq_integral hl hb hD i j]
  unfold cellAvg; ring

private theorem cellAvg_symm {lam t : ℝ} (hl : 0 < lam) (ht : 0 < t)
    {D : ℕ} (hD : 0 < D) (i j : Fin D) :
    cellAvg hl hD t i j = cellAvg hl hD t j i := by
  rw [cellAvg_eq_D_mul_physicalSwapRates hl ht hD i j,
    cellAvg_eq_D_mul_physicalSwapRates hl ht hD j i,
    physicalSwapRates_symm]

private theorem avgRight_nonneg {lam t : ℝ} (hl : 0 < lam) (ht : 0 < t)
    {D : ℕ} (hD : 0 < D) (i : Fin D) {y : ℝ}
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    0 ≤ avgRight hl hD t i y := by
  have hr₀ : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hr₁ : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  unfold avgRight
  refine mul_nonneg (Nat.cast_nonneg D) (setIntegral_nonneg measurableSet_Icc fun x hx => ?_)
  have hx' : |x / bohrRawRadius lam| ≤ 1 := by
    rw [abs_div, abs_of_pos ha, div_le_one ha]
    exact (on_cell hl hD i hx).1
  have hy' : |y / bohrRawRadius lam| ≤ 1 := by
    rw [abs_div, abs_of_pos ha, div_le_one ha]
    exact abs_le.mpr hy
  exact (mehlerKernel_pos hl hr₀ hr₁ hx' hy').le

private theorem avgRight_continuousOn {lam t : ℝ} (hl : 0 < lam) (ht : 0 < t)
    {D : ℕ} (hD : 0 < D) (i : Fin D) :
    ContinuousOn (avgRight hl hD t i)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  have hr₀ : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hr₁ : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsub : Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)) ⊆
      Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun x hx =>
    ⟨(cut_mem hl hD i.val).1.trans hx.1, hx.2.trans (cut_mem hl hD (i.val + 1)).2⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (mehlerKernel_continuousOn hl hr₀ hr₁)
  unfold avgRight
  refine continuousOn_const.mul ?_
  intro y hy
  have hcont_at : ContinuousWithinAt
      (fun y => ∫ x in Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)),
        mehlerKernel lam (Real.exp (-t)) x y ∂(qLaw hl : Measure ℝ))
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) y := by
    refine continuousWithinAt_of_dominated
      (bound := fun _ => M) ?_ ?_ (integrableOn_const (by simp)) ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (((mehlerKernel_continuousOn hl hr₀ hr₁).comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => ⟨hsub hx, hz⟩)).aestronglyMeasurable measurableSet_Icc)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact hM (x, z) ⟨hsub hx, hz⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact (mehlerKernel_continuousOn_right hl hr₀ hr₁ (hsub hx)).continuousWithinAt hy
  exact hcont_at

private theorem avgRight_lipschitz {lam b : ℝ} (hl : 0 < lam) (hb0 : 0 < b) (hb1 : b ≤ 1)
    {D : ℕ} (hD : 0 < D) (i : Fin D) {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy₂ : y₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    |avgRight hl hD b i y₁ - avgRight hl hD b i y₂| ≤
      mehlerLipConst lam * (b ^ 5)⁻¹ * |y₁ - y₂| := by
  have hsub : Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)) ⊆
      Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun x hx =>
    ⟨(cut_mem hl hD i.val).1.trans hx.1, hx.2.trans (cut_mem hl hD (i.val + 1)).2⟩
  have hr₀ : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have hr₁ : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hint (y : ℝ) (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
      IntegrableOn (fun x => mehlerKernel lam (Real.exp (-b)) x y)
        (Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)))
        (qLaw hl : Measure ℝ) :=
    ((mehlerKernel_continuousOn hl hr₀ hr₁).comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => ⟨hsub hx, hy⟩)).integrableOn_compact isCompact_Icc
  unfold avgRight
  rw [← mul_sub, ← integral_sub (hint y₁ hy₁) (hint y₂ hy₂), abs_mul,
    abs_of_nonneg (Nat.cast_nonneg D)]
  have h1 : |∫ x in Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)),
        (mehlerKernel lam (Real.exp (-b)) x y₁ - mehlerKernel lam (Real.exp (-b)) x y₂)
        ∂(qLaw hl : Measure ℝ)| ≤
      ∫ _x in Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)),
        mehlerLipConst lam * (b ^ 5)⁻¹ * |y₁ - y₂| ∂(qLaw hl : Measure ℝ) := by
    refine (abs_integral_le_integral_abs).trans ?_
    exact setIntegral_mono_on ((hint y₁ hy₁).sub (hint y₂ hy₂)).abs (integrableOn_const (by simp))
      measurableSet_Icc fun x hx => mehlerKernel_lipschitz_right hl hb0 hb1 (hsub hx) hy₁ hy₂
  have hconst : (∫ _x in Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)),
      mehlerLipConst lam * (b ^ 5)⁻¹ * |y₁ - y₂| ∂(qLaw hl : Measure ℝ)) =
      (D : ℝ)⁻¹ * (mehlerLipConst lam * (b ^ 5)⁻¹ * |y₁ - y₂|) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, qLaw_cell_measure hl hD i,
      ENNReal.toReal_ofReal (by positivity)]
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  calc (D : ℝ) * |∫ x in _, _ ∂_|
      ≤ (D : ℝ) * ((D : ℝ)⁻¹ * (mehlerLipConst lam * (b ^ 5)⁻¹ * |y₁ - y₂|)) :=
        mul_le_mul_of_nonneg_left (h1.trans_eq hconst) (Nat.cast_nonneg D)
    _ = mehlerLipConst lam * (b ^ 5)⁻¹ * |y₁ - y₂| := by field_simp [hDr]

private theorem sum_setIntegral_qLaw {lam : ℝ} (hl : 0 < lam) {D : ℕ} (hD : 0 < D)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∑ l : Fin D, ∫ z in Set.Icc (WallInverse.cut hl hD l.val) (WallInverse.cut hl hD (l.val + 1)),
        f z ∂(qLaw hl : Measure ℝ)) =
      ∫ z, f z ∂(qLaw hl : Measure ℝ) := by
  haveI := qLaw_noAtoms hl
  have hdens_nn : ∀ y, 0 ≤ bohrRawQDensity lam y := fun y => by
    by_cases hy : |y| < bohrRawRadius lam
    · exact ((bohr_raw_q_density_support hl).1.mpr hy).le
    · rw [(bohr_raw_q_density_support hl).2 (le_of_not_gt hy)]
  have hcont_d : Continuous (bohrRawQDensity lam) := BohrBeyEquilibrium.density_cont hl
  have hterm (j : Fin D) :
      (∫ y in Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1)),
        f y ∂(qLaw hl : Measure ℝ)) =
        ∫ y in WallInverse.cut hl hD j.val..WallInverse.cut hl hD (j.val + 1),
          f y * bohrRawQDensity lam y := by
    have hlt := (WallInverse.adjacent hl hD j).1
    rw [intervalIntegral.integral_of_le hlt.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    change (∫ y in Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1)), f y
        ∂(volume.withDensity (fun x => ENNReal.ofReal (bohrRawQDensity lam x)))) = _
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
      hcont_d.measurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
      f measurableSet_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [ENNReal.toReal_ofReal (hdens_nn y), smul_eq_mul, mul_comm]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => ∫ y in WallInverse.cut hl hD k..WallInverse.cut hl hD (k + 1),
      f y * bohrRawQDensity lam y) D]
  have hint_step : ∀ k < D,
      IntervalIntegrable (fun y => f y * bohrRawQDensity lam y) volume
        (WallInverse.cut hl hD k) (WallInverse.cut hl hD (k + 1)) := fun k hk' => by
    have hlt := (WallInverse.adjacent hl hD ⟨k, hk'⟩).1
    have hsub : Set.Icc (WallInverse.cut hl hD k) (WallInverse.cut hl hD (k + 1)) ⊆
        Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun y hy =>
      ⟨(cut_mem hl hD k).1.trans hy.1, hy.2.trans (cut_mem hl hD (k + 1)).2⟩
    exact ((hf.mono hsub).mul hcont_d.continuousOn).intervalIntegrable_of_Icc hlt.le
  rw [intervalIntegral.sum_integral_adjacent_intervals hint_step, WallInverse.cut_zero, cut_last]
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  rw [intervalIntegral.integral_of_le (by linarith : -bohrRawRadius lam ≤ bohrRawRadius lam),
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hIcc_ae : ∀ᵐ y ∂(qLaw hl : Measure ℝ), y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
    filter_upwards [SourceLimit.supported hl] with y hy; exact abs_le.mp hy
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (μ := (qLaw hl : Measure ℝ))
    (s := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) (f := f) (by
      filter_upwards [hIcc_ae] with y hy hnot; exact absurd hy hnot)]
  change _ = ∫ y in Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam), f y
      ∂(volume.withDensity (fun x => ENNReal.ofReal (bohrRawQDensity lam x)))
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    hcont_d.measurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    f measurableSet_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  rw [ENNReal.toReal_ofReal (hdens_nn y), smul_eq_mul, mul_comm]

private theorem integral_avgRight_eq_one {lam t : ℝ} (hl : 0 < lam) (ht : 0 < t)
    {D : ℕ} (hD : 0 < D) (i : Fin D) :
    (∫ z, avgRight hl hD t i z ∂(qLaw hl : Measure ℝ)) = 1 := by
  have hr₀ : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hr₁ : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsub : Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)) ⊆
      Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun x hx =>
    ⟨(cut_mem hl hD i.val).1.trans hx.1, hx.2.trans (cut_mem hl hD (i.val + 1)).2⟩
  have hIcc_ae : ∀ᵐ z ∂(qLaw hl : Measure ℝ), z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
    filter_upwards [SourceLimit.supported hl] with z hz; exact abs_le.mp hz
  have hprod : Integrable (Function.uncurry (mehlerKernel lam (Real.exp (-t))))
      (((qLaw hl : Measure ℝ).restrict
        (Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)))).prod
        (qLaw hl : Measure ℝ)) := by
    have h1 : IntegrableOn (Function.uncurry (mehlerKernel lam (Real.exp (-t))))
        (Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)) ×ˢ
          Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
        ((qLaw hl : Measure ℝ).prod (qLaw hl : Measure ℝ)) :=
      ((mehlerKernel_continuousOn hl hr₀ hr₁).mono (Set.prod_mono hsub Set.Subset.rfl)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem hIcc_ae] at h1
    exact h1
  unfold avgRight
  rw [integral_const_mul, ← integral_integral_swap hprod]
  have hinner : (∫ x in Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)),
      ∫ z, mehlerKernel lam (Real.exp (-t)) x z ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) =
      (D : ℝ)⁻¹ := by
    have h1 : (∫ x in Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)),
        ∫ z, mehlerKernel lam (Real.exp (-t)) x z ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) =
        ∫ _x in Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)),
          (1 : ℝ) ∂(qLaw hl : Measure ℝ) :=
      setIntegral_congr_fun measurableSet_Icc fun x hx =>
        mehlerKernel_integral_eq_one hl hr₀ hr₁ (hsub hx)
    rw [h1, setIntegral_const, smul_eq_mul, mul_one, Measure.real, qLaw_cell_measure hl hD i,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hinner]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hD.ne')

private theorem setIntegral_avgRight_eq_div {lam t : ℝ} (hl : 0 < lam) (ht : 0 < t)
    {D : ℕ} (hD : 0 < D) (i l : Fin D) :
    (∫ z in Set.Icc (WallInverse.cut hl hD l.val) (WallInverse.cut hl hD (l.val + 1)),
      avgRight hl hD t i z ∂(qLaw hl : Measure ℝ)) = (D : ℝ)⁻¹ * cellAvg hl hD t i l := by
  have hprod := mehlerKernel_prod_integrableOn hl ht hD i l
  rw [IntegrableOn, ← Measure.prod_restrict] at hprod
  unfold avgRight cellAvg
  rw [integral_const_mul, ← integral_integral_swap hprod]
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  field_simp [hDr]

private theorem cellAvg_add_eq_integral_avgRight {lam t b : ℝ} (hl : 0 < lam)
    (ht : 0 < t) (hb : 0 < b) {D : ℕ} (hD : 0 < D) (i j : Fin D) :
    cellAvg hl hD (t + b) i j =
      ∫ z, avgRight hl hD t i z * avgRight hl hD b j z ∂(qLaw hl : Measure ℝ) := by
  have hrt₀ : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hrt₁ : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrb₀ : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have hrb₁ : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsub (k : Fin D) : Set.Icc (WallInverse.cut hl hD k.val) (WallInverse.cut hl hD (k.val + 1)) ⊆
      Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun x hx =>
    ⟨(cut_mem hl hD k.val).1.trans hx.1, hx.2.trans (cut_mem hl hD (k.val + 1)).2⟩
  have hIcc_ae : ∀ᵐ z ∂(qLaw hl : Measure ℝ), z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
    filter_upwards [SourceLimit.supported hl] with z hz; exact abs_le.mp hz
  -- Rewrite LHS using `mehlerKernel_semigroup` and Fubini
  have hsem (x y : ℝ) (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
      (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
      mehlerKernel lam (Real.exp (-(t + b))) x y =
        ∫ z, mehlerKernel lam (Real.exp (-t)) x z * mehlerKernel lam (Real.exp (-b)) y z
          ∂(qLaw hl : Measure ℝ) := by
    rw [show -(t + b) = -t + -b by ring, Real.exp_add,
      ← mehlerKernel_semigroup hl hrt₀ hrt₁ hrb₀ hrb₁ hx hy]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [mehlerKernel_symm lam _ z y]
  -- Pull `(D : ℝ)^2` inside and swap integrals on the triple product
  let μi := (qLaw hl : Measure ℝ).restrict
    (Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)))
  let μj := (qLaw hl : Measure ℝ).restrict
    (Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1)))
  let μ := (qLaw hl : Measure ℝ)
  have hF_int : Integrable (fun p : (ℝ × ℝ) × ℝ =>
      mehlerKernel lam (Real.exp (-t)) p.1.1 p.2 * mehlerKernel lam (Real.exp (-b)) p.1.2 p.2)
      ((μi.prod μj).prod μ) := by
    let S3 : Set ((ℝ × ℝ) × ℝ) :=
      (Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)) ×ˢ
        Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1))) ×ˢ
        Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
    have hc1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ =>
        Function.uncurry (mehlerKernel lam (Real.exp (-t))) (p.1.1, p.2)) S3 :=
      (mehlerKernel_continuousOn hl hrt₀ hrt₁).comp
        (((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn)
        (fun p hp => ⟨hsub i hp.1.1, hp.2⟩)
    have hc2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ =>
        Function.uncurry (mehlerKernel lam (Real.exp (-b))) (p.1.2, p.2)) S3 :=
      (mehlerKernel_continuousOn hl hrb₀ hrb₁).comp
        (((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn)
        (fun p hp => ⟨hsub j hp.1.2, hp.2⟩)
    have hc : ContinuousOn (fun p : (ℝ × ℝ) × ℝ =>
        mehlerKernel lam (Real.exp (-t)) p.1.1 p.2 * mehlerKernel lam (Real.exp (-b)) p.1.2 p.2) S3 :=
      hc1.mul hc2
    have h1 := hc.integrableOn_compact
      (μ := ((μ.prod μ).prod μ))
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
    rw [IntegrableOn, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_eq_self_of_ae_mem hIcc_ae] at h1
    exact h1
  have hswap := integral_integral_swap
    (f := fun (p : ℝ × ℝ) (z : ℝ) =>
      mehlerKernel lam (Real.exp (-t)) p.1 z * mehlerKernel lam (Real.exp (-b)) p.2 z) hF_int
  have hLHS_eq : cellAvg hl hD (t + b) i j =
      (D : ℝ) ^ 2 * ∫ p : ℝ × ℝ,
        (∫ z, mehlerKernel lam (Real.exp (-t)) p.1 z *
          mehlerKernel lam (Real.exp (-b)) p.2 z ∂μ) ∂(μi.prod μj) := by
    unfold cellAvg
    congr 1
    have hprod := mehlerKernel_prod_integrableOn hl (add_pos ht hb) hD i j
    rw [IntegrableOn, ← Measure.prod_restrict] at hprod
    rw [← integral_prod (f := fun p : ℝ × ℝ => mehlerKernel lam (Real.exp (-(t + b))) p.1 p.2) hprod]
    refine integral_congr_ae ?_
    have hmem : ∀ᵐ p ∂(μi.prod μj),
        p ∈ Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)) ×ˢ
          Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1)) := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    filter_upwards [hmem] with p hp
    exact hsem p.1 p.2 (hsub i hp.1) (hsub j hp.2)
  rw [hLHS_eq, hswap, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hIcc_ae] with z hz
  have hfac : (∫ p : ℝ × ℝ, mehlerKernel lam (Real.exp (-t)) p.1 z *
      mehlerKernel lam (Real.exp (-b)) p.2 z ∂(μi.prod μj)) =
      (∫ x, mehlerKernel lam (Real.exp (-t)) x z ∂μi) *
      (∫ y, mehlerKernel lam (Real.exp (-b)) y z ∂μj) :=
    integral_prod_mul (fun x => mehlerKernel lam (Real.exp (-t)) x z)
      (fun y => mehlerKernel lam (Real.exp (-b)) y z)
  rw [hfac]
  unfold avgRight
  ring

/-- Inductive spatial cell-averaging discretization bound for powers of the physical swap matrix
`P = Matrix.of (physicalSwapRates lam b D)`:
for all `m ≥ 1` and all `i, j : Fin D`,
`|D * (P ^ m) i j - cellAvg hl hD (m * b) i j| ≤ (m - 1) * mehlerLipConst lam * b⁻⁵ * Δ`. -/
theorem physical_pow_discretization_bound {lam b Δ : ℝ} (hl : 0 < lam)
    (hb0 : 0 < b) (hb1 : b ≤ 1) {D : ℕ} (hD : 0 < D)
    (hΔ : ∀ l : Fin D, width hl hD l ≤ Δ) :
    ∀ m : ℕ, 1 ≤ m → ∀ i j : Fin D,
      |(D : ℝ) * ((Matrix.of (physicalSwapRates lam b D)) ^ m) i j -
          cellAvg hl hD ((m : ℝ) * b) i j| ≤
        ((m : ℝ) - 1) * (mehlerLipConst lam * (b ^ 5)⁻¹ * Δ) := by
  let P := Matrix.of (physicalSwapRates lam b D)
  let L := mehlerLipConst lam * (b ^ 5)⁻¹
  have hL0 : 0 ≤ L := by dsimp [L]; have := mehlerLipConst_pos hl; positivity
  have hΔ0 : 0 ≤ Δ := (sub_pos.mpr (WallInverse.adjacent hl hD ⟨0, hD⟩).1).le.trans (hΔ ⟨0, hD⟩)
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro i j
      simp only [Nat.zero_add, Nat.cast_one, one_mul, _root_.sub_self, zero_mul, pow_one, Matrix.of_apply]
      rw [cellAvg_eq_D_mul_physicalSwapRates hl hb0 hD i j, _root_.sub_self, abs_zero]
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hih := ih hm1
      have ht_pos : 0 < ((m + 1 : ℕ) : ℝ) * b := mul_pos (by positivity) hb0
      intro i j
      -- Express `cellAvg ((m + 2) * b) i j` via `avgRight` and split into `∑_l ∫_{I_l}`
      have hcell_split : cellAvg hl hD (((m + 2 : ℕ) : ℝ) * b) i j =
          ∑ l : Fin D, ∫ z in Set.Icc (WallInverse.cut hl hD l.val) (WallInverse.cut hl hD (l.val + 1)),
            avgRight hl hD (((m + 1 : ℕ) : ℝ) * b) i z * avgRight hl hD b j z
              ∂(qLaw hl : Measure ℝ) := by
        rw [show ((m + 2 : ℕ) : ℝ) * b = ((m + 1 : ℕ) : ℝ) * b + b by push_cast; ring,
          cellAvg_add_eq_integral_avgRight hl ht_pos hb0 hD i j,
          ← sum_setIntegral_qLaw hl hD (f := fun z => avgRight hl hD (((m + 1 : ℕ) : ℝ) * b) i z *
              avgRight hl hD b j z)
            ((avgRight_continuousOn hl ht_pos hD i).mul (avgRight_continuousOn hl hb0 hD j))]
      -- Step 1: Replace `avgRight b j z` on `z ∈ I_l` by its cell average `cellAvg b l j`
      have hstep1 : |cellAvg hl hD (((m + 2 : ℕ) : ℝ) * b) i j -
            ∑ l : Fin D, cellAvg hl hD (((m + 1 : ℕ) : ℝ) * b) i l *
              physicalSwapRates lam b D l j| ≤ L * Δ := by
        have hsum_eq : ∑ l : Fin D, cellAvg hl hD (((m + 1 : ℕ) : ℝ) * b) i l *
              physicalSwapRates lam b D l j =
            ∑ l : Fin D, ∫ z in Set.Icc (WallInverse.cut hl hD l.val) (WallInverse.cut hl hD (l.val + 1)),
              avgRight hl hD (((m + 1 : ℕ) : ℝ) * b) i z * cellAvg hl hD b l j
                ∂(qLaw hl : Measure ℝ) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [integral_mul_const, setIntegral_avgRight_eq_div hl ht_pos hD i l,
            cellAvg_eq_D_mul_physicalSwapRates hl hb0 hD l j]
          have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
          field_simp [hDr]
        rw [hcell_split, hsum_eq, ← Finset.sum_sub_distrib]
        have hsub (l : Fin D) : Set.Icc (WallInverse.cut hl hD l.val) (WallInverse.cut hl hD (l.val + 1)) ⊆
            Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun x hx =>
          ⟨(cut_mem hl hD l.val).1.trans hx.1, hx.2.trans (cut_mem hl hD (l.val + 1)).2⟩
        have hcell_osc (l : Fin D) (z : ℝ)
            (hz : z ∈ Set.Icc (WallInverse.cut hl hD l.val) (WallInverse.cut hl hD (l.val + 1))) :
            |avgRight hl hD b j z - cellAvg hl hD b l j| ≤ L * Δ := by
          have havg_eq : cellAvg hl hD b l j =
              (D : ℝ) * ∫ w in Set.Icc (WallInverse.cut hl hD l.val) (WallInverse.cut hl hD (l.val + 1)),
                avgRight hl hD b j w ∂(qLaw hl : Measure ℝ) := by
            rw [cellAvg_symm hl hb0 hD l j, setIntegral_avgRight_eq_div hl hb0 hD j l]
            have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
            field_simp [hDr]
          have hconst : avgRight hl hD b j z =
              (D : ℝ) * ∫ _w in Set.Icc (WallInverse.cut hl hD l.val) (WallInverse.cut hl hD (l.val + 1)),
                avgRight hl hD b j z ∂(qLaw hl : Measure ℝ) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, qLaw_cell_measure hl hD l,
              ENNReal.toReal_ofReal (by positivity)]
            have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
            field_simp [hDr]
          have hint_w : IntegrableOn (avgRight hl hD b j)
              (Set.Icc (WallInverse.cut hl hD l.val) (WallInverse.cut hl hD (l.val + 1)))
              (qLaw hl : Measure ℝ) :=
            ((avgRight_continuousOn hl hb0 hD j).mono (hsub l)).integrableOn_compact isCompact_Icc
          have hint_c : IntegrableOn (fun _w => avgRight hl hD b j z)
              (Set.Icc (WallInverse.cut hl hD l.val) (WallInverse.cut hl hD (l.val + 1)))
              (qLaw hl : Measure ℝ) := integrableOn_const (by simp)
          rw [havg_eq]
          conv_lhs => rw [hconst]
          rw [← mul_sub, ← integral_sub hint_c hint_w,
            abs_mul, abs_of_nonneg (Nat.cast_nonneg D)]
          have h1 : |∫ w in Set.Icc (WallInverse.cut hl hD l.val) (WallInverse.cut hl hD (l.val + 1)),
                (avgRight hl hD b j z - avgRight hl hD b j w) ∂(qLaw hl : Measure ℝ)| ≤
              ∫ _w in Set.Icc (WallInverse.cut hl hD l.val) (WallInverse.cut hl hD (l.val + 1)),
                L * Δ ∂(qLaw hl : Measure ℝ) := by
            refine (abs_integral_le_integral_abs).trans ?_
            refine setIntegral_mono_on (hint_c.sub hint_w).abs
              (integrableOn_const (by simp)) measurableSet_Icc fun w hw => ?_
            have hzw : |z - w| ≤ Δ := by
              have h1 : |z - w| ≤ width hl hD l := by
                unfold width
                rw [abs_le]
                exact ⟨by linarith [hz.1, hw.2], by linarith [hz.2, hw.1]⟩
              exact h1.trans (hΔ l)
            exact (avgRight_lipschitz hl hb0 hb1 hD j (hsub l hz) (hsub l hw)).trans
              (mul_le_mul_of_nonneg_left hzw hL0)
          rw [setIntegral_const, smul_eq_mul, Measure.real, qLaw_cell_measure hl hD l,
            ENNReal.toReal_ofReal (by positivity)] at h1
          have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
          calc (D : ℝ) * |∫ w in _, _ ∂_|
              ≤ (D : ℝ) * ((D : ℝ)⁻¹ * (L * Δ)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg D)
            _ = L * Δ := by field_simp [hDr]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ l : Fin D, |∫ z in Set.Icc (WallInverse.cut hl hD l.val) (WallInverse.cut hl hD (l.val + 1)),
                avgRight hl hD (((m + 1 : ℕ) : ℝ) * b) i z * avgRight hl hD b j z ∂(qLaw hl : Measure ℝ) -
              ∫ z in Set.Icc (WallInverse.cut hl hD l.val) (WallInverse.cut hl hD (l.val + 1)),
                avgRight hl hD (((m + 1 : ℕ) : ℝ) * b) i z * cellAvg hl hD b l j ∂(qLaw hl : Measure ℝ)|
            ≤ ∑ l : Fin D, ∫ z in Set.Icc (WallInverse.cut hl hD l.val) (WallInverse.cut hl hD (l.val + 1)),
                avgRight hl hD (((m + 1 : ℕ) : ℝ) * b) i z * (L * Δ) ∂(qLaw hl : Measure ℝ) := by
              refine Finset.sum_le_sum fun l _ => ?_
              have hint1 : IntegrableOn (fun z => avgRight hl hD (((m + 1 : ℕ) : ℝ) * b) i z *
                  avgRight hl hD b j z)
                  (Set.Icc (WallInverse.cut hl hD l.val) (WallInverse.cut hl hD (l.val + 1)))
                  (qLaw hl : Measure ℝ) :=
                (((avgRight_continuousOn hl ht_pos hD i).mul (avgRight_continuousOn hl hb0 hD j)).mono
                  (hsub l)).integrableOn_compact isCompact_Icc
              have hint2 : IntegrableOn (fun z => avgRight hl hD (((m + 1 : ℕ) : ℝ) * b) i z *
                  cellAvg hl hD b l j)
                  (Set.Icc (WallInverse.cut hl hD l.val) (WallInverse.cut hl hD (l.val + 1)))
                  (qLaw hl : Measure ℝ) :=
                (((avgRight_continuousOn hl ht_pos hD i).mono (hsub l)).mul continuousOn_const).integrableOn_compact
                  isCompact_Icc
              have hint3 : IntegrableOn (fun z => avgRight hl hD (((m + 1 : ℕ) : ℝ) * b) i z * (L * Δ))
                  (Set.Icc (WallInverse.cut hl hD l.val) (WallInverse.cut hl hD (l.val + 1)))
                  (qLaw hl : Measure ℝ) :=
                (((avgRight_continuousOn hl ht_pos hD i).mono (hsub l)).mul continuousOn_const).integrableOn_compact
                  isCompact_Icc
              rw [← integral_sub hint1 hint2]
              refine (abs_integral_le_integral_abs).trans ?_
              refine setIntegral_mono_on (hint1.sub hint2).abs hint3 measurableSet_Icc fun z hz => ?_
              rw [← mul_sub, abs_mul, abs_of_nonneg (avgRight_nonneg hl ht_pos hD i (hsub l hz))]
              exact mul_le_mul_of_nonneg_left (hcell_osc l z hz)
                (avgRight_nonneg hl ht_pos hD i (hsub l hz))
          _ = (∫ z, avgRight hl hD (((m + 1 : ℕ) : ℝ) * b) i z ∂(qLaw hl : Measure ℝ)) * (L * Δ) := by
              simp_rw [integral_mul_const]
              rw [← Finset.sum_mul, sum_setIntegral_qLaw hl hD (avgRight_continuousOn hl ht_pos hD i)]
          _ = L * Δ := by rw [integral_avgRight_eq_one hl ht_pos hD i, one_mul]
      -- Step 2: Markov contraction on `∑_l ((D (P^{m+1})_{il} - cellAvg_{(m+1)b}(i, l)) * P_{lj})`
      have hstep2 : |(D : ℝ) * (P ^ (m + 2)) i j -
            ∑ l : Fin D, cellAvg hl hD (((m + 1 : ℕ) : ℝ) * b) i l *
              physicalSwapRates lam b D l j| ≤
          (((m + 1 : ℕ) : ℝ) - 1) * (L * Δ) := by
        have hpow_mul : (D : ℝ) * (P ^ (m + 2)) i j =
            ∑ l : Fin D, ((D : ℝ) * (P ^ (m + 1)) i l) * physicalSwapRates lam b D l j := by
          rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by simp [P, mul_assoc]
        rw [hpow_mul, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ l : Fin D, |((D : ℝ) * (P ^ (m + 1)) i l) * physicalSwapRates lam b D l j -
              cellAvg hl hD (((m + 1 : ℕ) : ℝ) * b) i l * physicalSwapRates lam b D l j|
            ≤ ∑ l : Fin D, ((((m + 1 : ℕ) : ℝ) - 1) * (L * Δ)) *
                physicalSwapRates lam b D l j := by
              refine Finset.sum_le_sum fun l _ => ?_
              rw [← sub_mul, abs_mul, abs_of_nonneg (physicalSwapRates_nonneg lam b D l j)]
              exact mul_le_mul_of_nonneg_right (hih i l) (physicalSwapRates_nonneg lam b D l j)
          _ = (((m + 1 : ℕ) : ℝ) - 1) * (L * Δ) * ∑ l : Fin D, physicalSwapRates lam b D l j := by
              rw [← Finset.mul_sum]
          _ = (((m + 1 : ℕ) : ℝ) - 1) * (L * Δ) := by
              have hcol : ∑ l : Fin D, physicalSwapRates lam b D l j = 1 := by
                simp_rw [physicalSwapRates_symm lam b D _ j]
                exact physicalSwapRates_row_sum hl hb0 hD j
              rw [hcol, mul_one]
      have htri : |(D : ℝ) * (P ^ (m + 2)) i j - cellAvg hl hD (((m + 2 : ℕ) : ℝ) * b) i j| ≤
          |(D : ℝ) * (P ^ (m + 2)) i j -
            ∑ l : Fin D, cellAvg hl hD (((m + 1 : ℕ) : ℝ) * b) i l *
              physicalSwapRates lam b D l j| +
          |cellAvg hl hD (((m + 2 : ℕ) : ℝ) * b) i j -
            ∑ l : Fin D, cellAvg hl hD (((m + 1 : ℕ) : ℝ) * b) i l *
              physicalSwapRates lam b D l j| := by
        rw [abs_sub_comm (cellAvg _ _ _ _ _)]
        exact abs_sub_le _ _ _
      have hcast : ((m + 2 : ℕ) : ℝ) - 1 = (((m + 1 : ℕ) : ℝ) - 1) + 1 := by push_cast; ring
      rw [hcast]
      linarith

/-! ### Poisson moments and lower tail `∑_{n < τ/2} poissonWeight τ n ≤ exp(-τ/8)` -/

private theorem summable_poissonWeight_mul_nat (τ : ℝ) :
    Summable (fun n : ℕ => poissonWeight τ n * (n : ℝ)) := by
  have hs : Summable (fun n : ℕ => Real.exp (-τ) * (τ * (τ ^ n / (n.factorial : ℝ)))) :=
    ((Real.summable_pow_div_factorial τ).mul_left τ).mul_left (Real.exp (-τ))
  rw [← summable_nat_add_iff 1]
  refine hs.congr fun n => ?_
  unfold poissonWeight
  rw [pow_succ', Nat.factorial_succ]
  push_cast
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn]

private theorem tsum_poissonWeight_mul_nat (τ : ℝ) :
    (∑' n : ℕ, poissonWeight τ n * (n : ℝ)) = τ := by
  rw [(summable_poissonWeight_mul_nat τ).tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  have hrew : (fun n : ℕ => poissonWeight τ (n + 1) * ((n + 1 : ℕ) : ℝ)) =
      fun n => τ * poissonWeight τ n := by
    funext n
    unfold poissonWeight
    rw [pow_succ', Nat.factorial_succ]
    push_cast
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn]
  rw [hrew, tsum_mul_left, poissonWeight_tsum, mul_one]

private theorem summable_poissonWeight_mul_sq (τ : ℝ) :
    Summable (fun n : ℕ => poissonWeight τ n * ((n : ℝ) ^ 2)) := by
  have hs1 := summable_poissonWeight_mul_nat τ
  have hs2 : Summable (fun n : ℕ => τ ^ 2 * poissonWeight τ n) :=
    (poissonWeight_summable τ).mul_left _
  have hshift : Summable (fun n : ℕ => poissonWeight τ (n + 2) * (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
    refine hs2.congr fun n => ?_
    unfold poissonWeight
    rw [pow_succ', pow_succ', Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  have hff : Summable (fun n : ℕ => poissonWeight τ n * ((n : ℝ) * ((n : ℝ) - 1))) := by
    rw [← summable_nat_add_iff 2]
    refine hshift.congr fun n => ?_
    push_cast; ring
  have hcomb := hff.add hs1
  refine hcomb.congr fun n => ?_
  ring

private theorem tsum_poissonWeight_mul_sub_sq (τ : ℝ) :
    (∑' n : ℕ, poissonWeight τ n * ((n : ℝ) - τ) ^ 2) = τ := by
  have hs0 := poissonWeight_summable τ
  have hs1 := summable_poissonWeight_mul_nat τ
  have hs2 := summable_poissonWeight_mul_sq τ
  have hff_sum : (∑' n : ℕ, poissonWeight τ n * ((n : ℝ) * ((n : ℝ) - 1))) = τ ^ 2 := by
    have hff : Summable (fun n : ℕ => poissonWeight τ n * ((n : ℝ) * ((n : ℝ) - 1))) := by
      have := hs2.sub hs1
      refine this.congr fun n => ?_; ring
    rw [hff.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    have hff1 : Summable (fun n : ℕ => poissonWeight τ (n + 1) * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1))) :=
      (summable_nat_add_iff 1).mpr hff
    rw [hff1.tsum_eq_zero_add]
    simp only [zero_add, Nat.cast_one, _root_.sub_self, mul_zero, zero_add]
    have hrew : (fun n : ℕ => poissonWeight τ (n + 2) *
        (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1))) =
        fun n => τ ^ 2 * poissonWeight τ n := by
      funext n
      unfold poissonWeight
      rw [pow_succ', pow_succ', Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    rw [hrew, tsum_mul_left, poissonWeight_tsum, mul_one]
  have hn2 : (∑' n : ℕ, poissonWeight τ n * (n : ℝ) ^ 2) = τ ^ 2 + τ := by
    have h1 : (fun n : ℕ => poissonWeight τ n * (n : ℝ) ^ 2) =
        fun n => poissonWeight τ n * ((n : ℝ) * ((n : ℝ) - 1)) + poissonWeight τ n * (n : ℝ) := by
      funext n; ring
    have hff : Summable (fun n : ℕ => poissonWeight τ n * ((n : ℝ) * ((n : ℝ) - 1))) :=
      (hs2.sub hs1).congr fun n => by ring
    rw [h1, hff.tsum_add hs1, hff_sum, tsum_poissonWeight_mul_nat]
  have hexp : (fun n : ℕ => poissonWeight τ n * ((n : ℝ) - τ) ^ 2) =
      fun n => (poissonWeight τ n * (n : ℝ) ^ 2 - 2 * τ * (poissonWeight τ n * (n : ℝ))) +
        τ ^ 2 * poissonWeight τ n := by
    funext n; ring
  rw [hexp, (hs2.sub (hs1.mul_left _)).tsum_add (hs0.mul_left _),
    hs2.tsum_sub (hs1.mul_left _), tsum_mul_left, tsum_mul_left,
    hn2, tsum_poissonWeight_mul_nat, poissonWeight_tsum]
  ring

/-- Poisson lower-tail bound: `∑' n, (if (n : ℝ) < τ / 2 then poissonWeight τ n else 0) ≤ exp(-τ / 8)`
for all `τ ≥ 0`. Proved via Chernoff at `e^s = 1/2` and `log 2 < 3/4`. -/
theorem poisson_lower_tail_le {τ : ℝ} (hτ : 0 ≤ τ) :
    (∑' n : ℕ, if (n : ℝ) < τ / 2 then poissonWeight τ n else 0) ≤ Real.exp (-τ / 8) := by
  have hlog2 : Real.log 2 ≤ 3 / 4 := by
    have h16 : (16 : ℝ) ≤ Real.exp 3 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h
      norm_num at h
      linarith
    have h2e : (2 : ℝ) ≤ Real.exp (3 / 4) := by
      have hp : (2 : ℝ) ^ 4 ≤ (Real.exp (3 / 4)) ^ 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
        exact h16
      by_contra hlt
      push_neg at hlt
      have := pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by norm_num : 4 ≠ 0)
      linarith
    rw [Real.log_le_iff_le_exp (by norm_num)]
    exact h2e
  have hmgf : (∑' n : ℕ, poissonWeight τ n * (2 : ℝ) ^ (-(n : ℤ))) = Real.exp (-τ / 2) := by
    have h1 : (fun n : ℕ => poissonWeight τ n * (2 : ℝ) ^ (-(n : ℤ))) =
        fun n => Real.exp (-τ) * ((τ / 2) ^ n / (n.factorial : ℝ)) := by
      funext n
      unfold poissonWeight
      rw [zpow_neg, zpow_natCast, div_pow]
      field_simp
    rw [h1, tsum_mul_left]
    have hexp_half : (∑' n : ℕ, (τ / 2) ^ n / (n.factorial : ℝ)) = Real.exp (τ / 2) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [hexp_half, ← Real.exp_add]
    congr 1; ring
  have hsum_rhs : Summable (fun n : ℕ =>
      Real.exp (Real.log 2 * (τ / 2)) * (poissonWeight τ n * (2 : ℝ) ^ (-(n : ℤ)))) := by
    have h1 : Summable (fun n : ℕ => poissonWeight τ n * (2 : ℝ) ^ (-(n : ℤ))) := by
      refine ((Real.summable_pow_div_factorial (τ / 2)).mul_left (Real.exp (-τ))).congr fun n => ?_
      unfold poissonWeight; rw [zpow_neg, zpow_natCast, div_pow]; field_simp
    exact h1.mul_left _
  have hpt (n : ℕ) : (if (n : ℝ) < τ / 2 then poissonWeight τ n else 0) ≤
      Real.exp (Real.log 2 * (τ / 2)) * (poissonWeight τ n * (2 : ℝ) ^ (-(n : ℤ))) := by
    have hpw : 0 ≤ poissonWeight τ n := poissonWeight_nonneg hτ n
    split_ifs with hlt
    · have h1 : (1 : ℝ) ≤ Real.exp (Real.log 2 * (τ / 2 - (n : ℝ))) :=
        Real.one_le_exp (mul_nonneg (Real.log_nonneg (by norm_num)) (by linarith))
      have h2 : Real.exp (Real.log 2 * (τ / 2 - (n : ℝ))) =
          Real.exp (Real.log 2 * (τ / 2)) * (2 : ℝ) ^ (-(n : ℤ)) := by
        rw [mul_sub, Real.exp_sub, zpow_neg, zpow_natCast, div_eq_mul_inv]
        congr 1
        rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      rw [h2] at h1
      calc poissonWeight τ n = poissonWeight τ n * 1 := (mul_one _).symm
        _ ≤ poissonWeight τ n * (Real.exp (Real.log 2 * (τ / 2)) * (2 : ℝ) ^ (-(n : ℤ))) :=
            mul_le_mul_of_nonneg_left h1 hpw
        _ = Real.exp (Real.log 2 * (τ / 2)) * (poissonWeight τ n * (2 : ℝ) ^ (-(n : ℤ))) := by ring
    · positivity
  have hsum_lhs : Summable (fun n : ℕ => if (n : ℝ) < τ / 2 then poissonWeight τ n else 0) :=
    hsum_rhs.of_nonneg_of_le (fun n => by split_ifs <;> [exact poissonWeight_nonneg hτ n; rfl]) hpt
  calc (∑' n : ℕ, if (n : ℝ) < τ / 2 then poissonWeight τ n else 0)
      ≤ ∑' n : ℕ, Real.exp (Real.log 2 * (τ / 2)) * (poissonWeight τ n * (2 : ℝ) ^ (-(n : ℤ))) :=
        Summable.tsum_le_tsum hpt hsum_lhs hsum_rhs
    _ = Real.exp (Real.log 2 * (τ / 2)) * Real.exp (-τ / 2) := by rw [tsum_mul_left, hmgf]
    _ = Real.exp (-(1 - Real.log 2) * τ / 2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-τ / 8) := Real.exp_le_exp.mpr (by nlinarith)

/-- Uniform density comparison error `δ_D(λ, b, τ, Δ, D)` (independent of `J₀, J, K`). -/
def transitionCompareError (lam b τ Δ : ℝ) (D : ℕ) : ℝ :=
  mehlerLipConst lam * τ * Δ * (b ^ 5)⁻¹ +
  32 * mehlerTimeConst lam * ((τ * b) ^ 3)⁻¹ / τ +
  (D : ℝ) * Real.exp (-τ) +
  (2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * (b ^ 3)⁻¹ * Real.exp (-τ / 8)

/-- Return B (Astra M4A §5.3 boxed estimate): uniform pointwise comparison between
the physical semigroup density `D * S_{ij}` and the continuum native cell-averaged kernel
`D² ∫_{I_i×I_j} k_{θ} dμ_q²` (`θ = τ b`), explicitly pricing the zero atom, low counts,
discretization, and second-order Poissonization variance with `E[N - τ] = 0` cancellation. -/
theorem physical_semigroup_density_compare {lam b τ Δ : ℝ} (hl : 0 < lam)
    (hb0 : 0 < b) (hτ1 : 1 ≤ τ) (hθ1 : τ * b ≤ 1) {D : ℕ} (hD : 0 < D)
    (hΔ : ∀ l : Fin D, width hl hD l ≤ Δ) (i j : Fin D) :
    |(D : ℝ) * tagSemigroup (physicalSwapRates lam b D) τ i j -
        cellAvg hl hD (τ * b) i j| ≤
      transitionCompareError lam b τ Δ D := by
  let P := Matrix.of (physicalSwapRates lam b D)
  let θ := τ * b
  have hτ0 : 0 ≤ τ := by linarith
  have hτpos : 0 < τ := by linarith
  have hb1 : b ≤ 1 := by nlinarith
  have hθ0 : 0 < θ := mul_pos hτpos hb0
  have hb_le_θ : b ≤ θ := by dsimp [θ]; nlinarith
  have hsub (k : Fin D) : Set.Icc (WallInverse.cut hl hD k.val) (WallInverse.cut hl hD (k.val + 1)) ⊆
      Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun x hx =>
    ⟨(cut_mem hl hD k.val).1.trans hx.1, hx.2.trans (cut_mem hl hD (k.val + 1)).2⟩
  -- Cell-average upper bounds from pointwise bounds
  have hcellAvg_le_upper {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
      cellAvg hl hD t i j ≤ mehlerUpperConst lam * (t ^ 3)⁻¹ := by
    have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hinner (x : ℝ) (hx : x ∈ Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1))) :
        (∫ y in Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1)),
          mehlerKernel lam (Real.exp (-t)) x y ∂(qLaw hl : Measure ℝ)) ≤
        (D : ℝ)⁻¹ * (mehlerUpperConst lam * (t ^ 3)⁻¹) := by
      have h1 := setIntegral_mono_on (mehlerKernel_inner_integrableOn hl ht0 hD (hsub i hx) j)
        (integrableOn_const (by simp)) measurableSet_Icc fun y hy =>
          mehlerKernel_le_upper hl ht0 ht1 (abs_le.mpr (hsub i hx)) (abs_le.mpr (hsub j hy))
      rw [setIntegral_const, smul_eq_mul, Measure.real, qLaw_cell_measure hl hD j,
        ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1
    have houter := setIntegral_mono_on (mehlerKernel_outer_integrableOn hl ht0 hD i j)
      (integrableOn_const (by simp)) measurableSet_Icc hinner
    rw [setIntegral_const, smul_eq_mul, Measure.real, qLaw_cell_measure hl hD i,
      ENNReal.toReal_ofReal (by positivity)] at houter
    unfold cellAvg
    calc (D : ℝ) ^ 2 * ∫ x in _, ∫ y in _, _ ∂_ ∂_
        ≤ (D : ℝ) ^ 2 * ((D : ℝ)⁻¹ * ((D : ℝ)⁻¹ * (mehlerUpperConst lam * (t ^ 3)⁻¹))) :=
          mul_le_mul_of_nonneg_left houter (by positivity)
      _ = mehlerUpperConst lam * (t ^ 3)⁻¹ := by field_simp [hDr]
  have hcellAvg_nonneg {t : ℝ} (ht0 : 0 < t) : 0 ≤ cellAvg hl hD t i j := by
    rw [cellAvg_eq_D_mul_physicalSwapRates hl ht0 hD i j]
    exact mul_nonneg (Nat.cast_nonneg D) (physicalSwapRates_nonneg lam t D i j)
  have hcellAvg_le_general {t : ℝ} (ht0 : 0 < t) (hbt : b ≤ t) :
      cellAvg hl hD t i j ≤ mehlerUpperConst lam * (b ^ 3)⁻¹ := by
    by_cases ht1 : t ≤ 1
    · exact (hcellAvg_le_upper ht0 ht1).trans (mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos hb0 3) (pow_le_pow_left₀ hb0.le hbt 3)) (mehlerUpperConst_pos hl).le)
    · -- For `t > 1`, use semigroup contraction `k_t(x, y) = ∫ z, k_b(x, z) k_{t-b}(z, y) ≤ sup k_b`!
      have htb : 0 < t - b := by linarith
      have hpt (x y : ℝ) (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
          (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
          mehlerKernel lam (Real.exp (-t)) x y ≤ mehlerUpperConst lam * (b ^ 3)⁻¹ := by
        have hsem : mehlerKernel lam (Real.exp (-t)) x y =
            ∫ z, mehlerKernel lam (Real.exp (-b)) x z *
              mehlerKernel lam (Real.exp (-(t - b))) z y ∂(qLaw hl : Measure ℝ) := by
          rw [mehlerKernel_semigroup hl (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
            (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)) hx hy, ← Real.exp_add]
          congr 2; ring
        rw [hsem]
        have hIcc_ae : ∀ᵐ z ∂(qLaw hl : Measure ℝ), z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
          filter_upwards [SourceLimit.supported hl] with z hz; exact abs_le.mp hz
        have hint1 : Integrable (fun z => mehlerKernel lam (Real.exp (-b)) x z *
            mehlerKernel lam (Real.exp (-(t - b))) z y) (qLaw hl : Measure ℝ) := by
          have hc1 := mehlerKernel_continuousOn_right hl (Real.exp_pos (-b)).le
            (Real.exp_lt_one_iff.mpr (by linarith : -b < 0)) hx
          have hc2 : ContinuousOn (fun z =>
              Function.uncurry (mehlerKernel lam (Real.exp (-(t - b)))) (z, y))
              (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
            (mehlerKernel_continuousOn hl (Real.exp_pos (-(t - b))).le
              (Real.exp_lt_one_iff.mpr (by linarith : -(t - b) < 0))).comp
              (continuous_id.prodMk continuous_const).continuousOn
              (fun z hz => ⟨hz, hy⟩)
          have h1 := (hc1.mul hc2).integrableOn_compact
            (μ := (qLaw hl : Measure ℝ)) isCompact_Icc
          rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hIcc_ae] at h1
        have hint2 : Integrable (fun z => (mehlerUpperConst lam * (b ^ 3)⁻¹) *
            mehlerKernel lam (Real.exp (-(t - b))) y z) (qLaw hl : Measure ℝ) := by
          have h1 : IntegrableOn (fun z => (mehlerUpperConst lam * (b ^ 3)⁻¹) *
              mehlerKernel lam (Real.exp (-(t - b))) y z)
              (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) (qLaw hl : Measure ℝ) :=
            (continuousOn_const.mul (mehlerKernel_continuousOn_right hl
              (Real.exp_pos (-(t - b))).le
              (Real.exp_lt_one_iff.mpr (by linarith : -(t - b) < 0)) hy)).integrableOn_compact isCompact_Icc
          rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hIcc_ae] at h1
        calc (∫ z, mehlerKernel lam (Real.exp (-b)) x z *
                mehlerKernel lam (Real.exp (-(t - b))) z y ∂(qLaw hl : Measure ℝ))
            ≤ ∫ z, (mehlerUpperConst lam * (b ^ 3)⁻¹) *
                mehlerKernel lam (Real.exp (-(t - b))) y z ∂(qLaw hl : Measure ℝ) := by
              refine integral_mono_ae hint1 hint2 ?_
              filter_upwards [hIcc_ae] with z hz
              rw [mehlerKernel_symm lam _ z y]
              have ha := (bohr_raw_radius_lt_wall hl).1
              have hnn : 0 ≤ mehlerKernel lam (Real.exp (-(t - b))) y z :=
                (mehlerKernel_pos hl (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
                  (by rw [abs_div, abs_of_pos ha, div_le_one ha]; exact abs_le.mpr hy)
                  (by rw [abs_div, abs_of_pos ha, div_le_one ha]; exact abs_le.mpr hz)).le
              exact mul_le_mul_of_nonneg_right
                (mehlerKernel_le_upper hl hb0 hb1 (abs_le.mpr hx) (abs_le.mpr hz)) hnn
          _ = mehlerUpperConst lam * (b ^ 3)⁻¹ := by
              rw [integral_const_mul, mehlerKernel_integral_eq_one hl (Real.exp_pos _).le
                (Real.exp_lt_one_iff.mpr (by linarith)) hy, mul_one]
      have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
      have hinner (x : ℝ) (hx : x ∈ Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1))) :
          (∫ y in Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1)),
            mehlerKernel lam (Real.exp (-t)) x y ∂(qLaw hl : Measure ℝ)) ≤
          (D : ℝ)⁻¹ * (mehlerUpperConst lam * (b ^ 3)⁻¹) := by
        have h1 := setIntegral_mono_on (mehlerKernel_inner_integrableOn hl ht0 hD (hsub i hx) j)
          (integrableOn_const (by simp)) measurableSet_Icc fun y hy => hpt x y (hsub i hx) (hsub j hy)
        rw [setIntegral_const, smul_eq_mul, Measure.real, qLaw_cell_measure hl hD j,
          ENNReal.toReal_ofReal (by positivity)] at h1
        exact h1
      have houter := setIntegral_mono_on (mehlerKernel_outer_integrableOn hl ht0 hD i j)
        (integrableOn_const (by simp)) measurableSet_Icc hinner
      rw [setIntegral_const, smul_eq_mul, Measure.real, qLaw_cell_measure hl hD i,
        ENNReal.toReal_ofReal (by positivity)] at houter
      unfold cellAvg
      calc (D : ℝ) ^ 2 * ∫ x in _, ∫ y in _, _ ∂_ ∂_
          ≤ (D : ℝ) ^ 2 * ((D : ℝ)⁻¹ * ((D : ℝ)⁻¹ * (mehlerUpperConst lam * (b ^ 3)⁻¹))) :=
            mul_le_mul_of_nonneg_left houter (by positivity)
        _ = mehlerUpperConst lam * (b ^ 3)⁻¹ := by field_simp [hDr]
  have hcellAvgDeriv_abs : |cellAvgDeriv hl hD θ i j| ≤ mehlerTimeDerivConst lam * (θ ^ 4)⁻¹ := by
    have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hprod_d : IntegrableOn (Function.uncurry (mehlerKernelTimeDeriv lam θ))
        (Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)) ×ˢ
          Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1)))
        ((qLaw hl : Measure ℝ).prod (qLaw hl : Measure ℝ)) :=
      ((mehlerKernelTimeDeriv_continuousOn hl hθ0).mono
        (Set.prod_mono (hsub i) (hsub j))).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have houter_d : IntegrableOn (fun x =>
        ∫ y in Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1)),
          mehlerKernelTimeDeriv lam θ x y ∂(qLaw hl : Measure ℝ))
        (Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)))
        (qLaw hl : Measure ℝ) := by
      rw [IntegrableOn, ← Measure.prod_restrict] at hprod_d
      exact hprod_d.integral_prod_left
    have hinner (x : ℝ) (hx : x ∈ Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1))) :
        |∫ y in Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1)),
          mehlerKernelTimeDeriv lam θ x y ∂(qLaw hl : Measure ℝ)| ≤
        (D : ℝ)⁻¹ * (mehlerTimeDerivConst lam * (θ ^ 4)⁻¹) := by
      have hint_y : IntegrableOn (fun y => mehlerKernelTimeDeriv lam θ x y)
          (Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1)))
          (qLaw hl : Measure ℝ) :=
        (((mehlerKernelTimeDeriv_continuousOn hl hθ0).comp
          (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => ⟨hsub i hx, hsub j hy⟩))).integrableOn_compact isCompact_Icc
      refine (abs_integral_le_integral_abs).trans ?_
      have h1 := setIntegral_mono_on hint_y.abs (integrableOn_const (by simp)) measurableSet_Icc
        fun y _ => mehlerKernelTimeDeriv_abs_le hl hθ0 hθ1
      rw [setIntegral_const, smul_eq_mul, Measure.real, qLaw_cell_measure hl hD j,
        ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1
    unfold cellAvgDeriv
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h2 : |∫ x in Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)),
        ∫ y in Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1)),
          mehlerKernelTimeDeriv lam θ x y ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)| ≤
        (D : ℝ)⁻¹ * ((D : ℝ)⁻¹ * (mehlerTimeDerivConst lam * (θ ^ 4)⁻¹)) := by
      refine (abs_integral_le_integral_abs).trans ?_
      have h3 := setIntegral_mono_on houter_d.abs (integrableOn_const (by simp)) measurableSet_Icc hinner
      rw [setIntegral_const, smul_eq_mul, Measure.real, qLaw_cell_measure hl hD i,
        ENNReal.toReal_ofReal (by positivity)] at h3
      exact h3
    calc (D : ℝ) ^ 2 * |∫ x in _, ∫ y in _, _ ∂_ ∂_|
        ≤ (D : ℝ) ^ 2 * ((D : ℝ)⁻¹ * ((D : ℝ)⁻¹ * (mehlerTimeDerivConst lam * (θ ^ 4)⁻¹))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = mehlerTimeDerivConst lam * (θ ^ 4)⁻¹ := by field_simp [hDr]
  have hcellAvg_taylor {t : ℝ} (ht_lo : θ / 2 ≤ t) :
      |cellAvg hl hD t i j - cellAvg hl hD θ i j - (t - θ) * cellAvgDeriv hl hD θ i j| ≤
        32 * mehlerTimeConst lam * (θ ^ 5)⁻¹ * (t - θ) ^ 2 := by
    have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have ht0 : 0 < t := lt_of_lt_of_le (half_pos hθ0) ht_lo
    have hm0 : 0 < θ / 2 := half_pos hθ0
    have hm1 : θ / 2 ≤ 1 := by linarith
    have hprod_d : IntegrableOn (Function.uncurry (mehlerKernelTimeDeriv lam θ))
        (Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)) ×ˢ
          Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1)))
        ((qLaw hl : Measure ℝ).prod (qLaw hl : Measure ℝ)) :=
      ((mehlerKernelTimeDeriv_continuousOn hl hθ0).mono
        (Set.prod_mono (hsub i) (hsub j))).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have houter_d : IntegrableOn (fun x =>
        ∫ y in Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1)),
          mehlerKernelTimeDeriv lam θ x y ∂(qLaw hl : Measure ℝ))
        (Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1)))
        (qLaw hl : Measure ℝ) := by
      rw [IntegrableOn, ← Measure.prod_restrict] at hprod_d
      exact hprod_d.integral_prod_left
    have hinner (x : ℝ) (hx : x ∈ Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1))) :
        |(∫ y in Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1)),
            mehlerKernel lam (Real.exp (-t)) x y ∂(qLaw hl : Measure ℝ)) -
          (∫ y in Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1)),
            mehlerKernel lam (Real.exp (-θ)) x y ∂(qLaw hl : Measure ℝ)) -
          (t - θ) * (∫ y in Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1)),
            mehlerKernelTimeDeriv lam θ x y ∂(qLaw hl : Measure ℝ))| ≤
        (D : ℝ)⁻¹ * (32 * mehlerTimeConst lam * (θ ^ 5)⁻¹ * (t - θ) ^ 2) := by
      have hint_t := mehlerKernel_inner_integrableOn hl ht0 hD (hsub i hx) j
      have hint_θ := mehlerKernel_inner_integrableOn hl hθ0 hD (hsub i hx) j
      have hint_d : IntegrableOn (fun y => mehlerKernelTimeDeriv lam θ x y)
          (Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1)))
          (qLaw hl : Measure ℝ) :=
        (((mehlerKernelTimeDeriv_continuousOn hl hθ0).comp
          (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => ⟨hsub i hx, hsub j hy⟩))).integrableOn_compact isCompact_Icc
      have hint_sub : IntegrableOn (fun y => mehlerKernel lam (Real.exp (-t)) x y -
          mehlerKernel lam (Real.exp (-θ)) x y)
          (Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1)))
          (qLaw hl : Measure ℝ) := hint_t.sub hint_θ
      have hint_dm : IntegrableOn (fun y => (t - θ) * mehlerKernelTimeDeriv lam θ x y)
          (Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1)))
          (qLaw hl : Measure ℝ) := hint_d.const_mul (t - θ)
      rw [← integral_const_mul, ← integral_sub hint_t hint_θ, ← integral_sub hint_sub hint_dm]
      refine (abs_integral_le_integral_abs).trans ?_
      have h1 := setIntegral_mono_on (hint_sub.sub hint_dm).abs
        (integrableOn_const (C := 32 * mehlerTimeConst lam * (θ ^ 5)⁻¹ * (t - θ) ^ 2) (by simp))
        measurableSet_Icc fun y hy => by
          have htay := mehlerKernel_time_taylor (s := t) (t := θ) hl hm0 hm1 ht_lo (by linarith)
            (hsub i hx) (hsub j hy)
          have hpow : ((θ / 2) ^ 5)⁻¹ = 32 * (θ ^ 5)⁻¹ := by
            rw [div_pow]; field_simp [hθ0.ne']; norm_num
          rw [hpow] at htay
          change |mehlerKernel lam (Real.exp (-t)) x y - mehlerKernel lam (Real.exp (-θ)) x y -
            (t - θ) * mehlerKernelTimeDeriv lam θ x y| ≤ _
          linarith
      rw [setIntegral_const, smul_eq_mul, Measure.real, qLaw_cell_measure hl hD j,
        ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1
    unfold cellAvg cellAvgDeriv
    let Si := Set.Icc (WallInverse.cut hl hD i.val) (WallInverse.cut hl hD (i.val + 1))
    let Sj := Set.Icc (WallInverse.cut hl hD j.val) (WallInverse.cut hl hD (j.val + 1))
    let μ : Measure ℝ := (qLaw hl : Measure ℝ)
    have hfac : (D : ℝ) ^ 2 * (∫ x in Si, ∫ y in Sj, mehlerKernel lam (Real.exp (-t)) x y ∂μ ∂μ) -
        (D : ℝ) ^ 2 * (∫ x in Si, ∫ y in Sj, mehlerKernel lam (Real.exp (-θ)) x y ∂μ ∂μ) -
        (t - θ) * ((D : ℝ) ^ 2 * (∫ x in Si, ∫ y in Sj, mehlerKernelTimeDeriv lam θ x y ∂μ ∂μ)) =
        (D : ℝ) ^ 2 * ((∫ x in Si, ∫ y in Sj, mehlerKernel lam (Real.exp (-t)) x y ∂μ ∂μ) -
          (∫ x in Si, ∫ y in Sj, mehlerKernel lam (Real.exp (-θ)) x y ∂μ ∂μ) -
          (t - θ) * (∫ x in Si, ∫ y in Sj, mehlerKernelTimeDeriv lam θ x y ∂μ ∂μ)) := by ring
    have houter_sub : IntegrableOn (fun x =>
        (∫ y in Sj, mehlerKernel lam (Real.exp (-t)) x y ∂μ) -
        (∫ y in Sj, mehlerKernel lam (Real.exp (-θ)) x y ∂μ)) Si μ :=
      (mehlerKernel_outer_integrableOn hl ht0 hD i j).sub
        (mehlerKernel_outer_integrableOn hl hθ0 hD i j)
    have houter_dm : IntegrableOn (fun x =>
        (t - θ) * ∫ y in Sj, mehlerKernelTimeDeriv lam θ x y ∂μ) Si μ :=
      houter_d.const_mul (t - θ)
    change |(D : ℝ) ^ 2 * (∫ x in Si, ∫ y in Sj, mehlerKernel lam (Real.exp (-t)) x y ∂μ ∂μ) -
        (D : ℝ) ^ 2 * (∫ x in Si, ∫ y in Sj, mehlerKernel lam (Real.exp (-θ)) x y ∂μ ∂μ) -
        (t - θ) * ((D : ℝ) ^ 2 * (∫ x in Si, ∫ y in Sj, mehlerKernelTimeDeriv lam θ x y ∂μ ∂μ))| ≤ _
    rw [hfac, abs_mul, abs_of_nonneg (sq_nonneg _), ← integral_const_mul,
      ← integral_sub (mehlerKernel_outer_integrableOn hl ht0 hD i j)
        (mehlerKernel_outer_integrableOn hl hθ0 hD i j),
      ← integral_sub houter_sub houter_dm]
    have h2 : |∫ x in Si, ((∫ y in Sj, mehlerKernel lam (Real.exp (-t)) x y ∂μ) -
          (∫ y in Sj, mehlerKernel lam (Real.exp (-θ)) x y ∂μ) -
          (t - θ) * ∫ y in Sj, mehlerKernelTimeDeriv lam θ x y ∂μ) ∂μ| ≤
        (D : ℝ)⁻¹ * ((D : ℝ)⁻¹ * (32 * mehlerTimeConst lam * (θ ^ 5)⁻¹ * (t - θ) ^ 2)) := by
      refine (abs_integral_le_integral_abs).trans ?_
      have h3 := setIntegral_mono_on (houter_sub.sub houter_dm).abs
        (integrableOn_const (C := (D : ℝ)⁻¹ * (32 * mehlerTimeConst lam * (θ ^ 5)⁻¹ * (t - θ) ^ 2)) (by simp))
        measurableSet_Icc hinner
      rw [setIntegral_const, smul_eq_mul, Measure.real, qLaw_cell_measure hl hD i,
        ENNReal.toReal_ofReal (by positivity)] at h3
      exact h3
    calc (D : ℝ) ^ 2 * |∫ x in Si, ((∫ y in Sj, mehlerKernel lam (Real.exp (-t)) x y ∂μ) -
          (∫ y in Sj, mehlerKernel lam (Real.exp (-θ)) x y ∂μ) -
          (t - θ) * ∫ y in Sj, mehlerKernelTimeDeriv lam θ x y ∂μ) ∂μ|
        ≤ (D : ℝ) ^ 2 * ((D : ℝ)⁻¹ * ((D : ℝ)⁻¹ * (32 * mehlerTimeConst lam * (θ ^ 5)⁻¹ * (t - θ) ^ 2))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 32 * mehlerTimeConst lam * (θ ^ 5)⁻¹ * (t - θ) ^ 2 := by field_simp [hDr]
  -- Now write `D * S_{ij} - cellAvg θ i j` as a single Poisson sum with `E[N - τ] = 0` subtracted!
  have hP_pow_le_one : ∀ n : ℕ, 0 ≤ (P ^ n) i j ∧ (P ^ n) i j ≤ 1 := by
    have hstoch : ∀ n : ℕ, (∀ a c, 0 ≤ (P ^ n) a c) ∧ (∀ a, ∑ c, (P ^ n) a c = 1) := by
      intro n
      induction n with
      | zero =>
        refine ⟨fun a c => ?_, fun a => ?_⟩
        · by_cases h : a = c <;> simp [h]
        · simp [Matrix.one_apply]
      | succ n ih =>
        refine ⟨fun a c => ?_, fun a => ?_⟩
        · rw [pow_succ, Matrix.mul_apply]
          exact Finset.sum_nonneg fun k _ => mul_nonneg (ih.1 a k) (physicalSwapRates_nonneg lam b D k c)
        · rw [pow_succ]
          simp_rw [Matrix.mul_apply]
          rw [Finset.sum_comm]
          have h1 : ∀ k, ∑ c : Fin D, (P ^ n) a k * P k c = (P ^ n) a k := fun k => by
            rw [← Finset.mul_sum, show ∑ c : Fin D, P k c = 1 from physicalSwapRates_row_sum hl hb0 hD k, mul_one]
          simp_rw [h1]
          exact ih.2 a
    intro n
    refine ⟨(hstoch n).1 i j, ?_⟩
    have hle := Finset.single_le_sum (fun c _ => (hstoch n).1 i c) (Finset.mem_univ j)
    linarith [(hstoch n).2 i]
  have hS_eq : (D : ℝ) * tagSemigroup (physicalSwapRates lam b D) τ i j =
      ∑' n : ℕ, poissonWeight τ n * ((D : ℝ) * (P ^ n) i j) := by
    rw [physical_tagSemigroup_eq_poisson_pow hl hb0 hD i j, ← tsum_mul_left]
    refine tsum_congr fun n => by ring
  have hsum_S : Summable (fun n : ℕ => poissonWeight τ n * ((D : ℝ) * (P ^ n) i j)) := by
    refine ((poissonWeight_summable τ).mul_right (D : ℝ)).of_nonneg_of_le
      (fun n => mul_nonneg (poissonWeight_nonneg hτ0 n)
        (mul_nonneg (Nat.cast_nonneg D) (hP_pow_le_one n).1))
      (fun n => by
        have hle := (hP_pow_le_one n).2
        have hpw := poissonWeight_nonneg hτ0 n
        calc poissonWeight τ n * ((D : ℝ) * (P ^ n) i j)
            ≤ poissonWeight τ n * ((D : ℝ) * 1) := by gcongr
          _ = poissonWeight τ n * (D : ℝ) := by ring)
  have hsum_c : Summable (fun n : ℕ => poissonWeight τ n * cellAvg hl hD θ i j) :=
    (poissonWeight_summable τ).mul_right _
  have hsum_lin : Summable (fun n : ℕ =>
      poissonWeight τ n * ((((n : ℝ) - τ) * b) * cellAvgDeriv hl hD θ i j)) := by
    have h1 : (fun n : ℕ => poissonWeight τ n * ((((n : ℝ) - τ) * b) * cellAvgDeriv hl hD θ i j)) =
        fun n => (poissonWeight τ n * (n : ℝ) - τ * poissonWeight τ n) * (b * cellAvgDeriv hl hD θ i j) := by
      funext n; ring
    rw [h1]
    exact ((summable_poissonWeight_mul_nat τ).sub ((poissonWeight_summable τ).mul_left τ)).mul_right _
  have hlin_zero : (∑' n : ℕ, poissonWeight τ n * ((((n : ℝ) - τ) * b) * cellAvgDeriv hl hD θ i j)) = 0 := by
    have h1 : (fun n : ℕ => poissonWeight τ n * ((((n : ℝ) - τ) * b) * cellAvgDeriv hl hD θ i j)) =
        fun n => (poissonWeight τ n * (n : ℝ) - τ * poissonWeight τ n) * (b * cellAvgDeriv hl hD θ i j) := by
      funext n; ring
    rw [h1, tsum_mul_right,
      (summable_poissonWeight_mul_nat τ).tsum_sub ((poissonWeight_summable τ).mul_left τ),
      tsum_mul_left, tsum_poissonWeight_mul_nat, poissonWeight_tsum]
    ring
  -- Combine into one `tsum` and bound term-by-term by a summable majorant `M n`
  let f : ℕ → ℝ := fun n =>
    poissonWeight τ n * ((D : ℝ) * (P ^ n) i j - cellAvg hl hD θ i j -
      (((n : ℝ) - τ) * b) * cellAvgDeriv hl hD θ i j)
  have hdiff_eq : (D : ℝ) * tagSemigroup (physicalSwapRates lam b D) τ i j - cellAvg hl hD θ i j =
      ∑' n : ℕ, f n := by
    have hc_eq : cellAvg hl hD θ i j = ∑' n : ℕ, poissonWeight τ n * cellAvg hl hD θ i j := by
      rw [tsum_mul_right, poissonWeight_tsum, one_mul]
    rw [hS_eq]
    conv_lhs => rw [hc_eq]
    rw [← sub_zero (_ - _), ← hlin_zero, ← hsum_S.tsum_sub hsum_c,
      ← (hsum_S.sub hsum_c).tsum_sub hsum_lin]
    refine tsum_congr fun n => by dsimp [f]; ring
  let M : ℕ → ℝ := fun n =>
    (if n = 0 then poissonWeight τ 0 * (D : ℝ) else 0) +
    poissonWeight τ n * ((n : ℝ) * (mehlerLipConst lam * (b ^ 5)⁻¹ * Δ)) +
    (if (n : ℝ) < τ / 2 then
        poissonWeight τ n * ((2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * (b ^ 3)⁻¹)
      else 0) +
    poissonWeight τ n * (32 * mehlerTimeConst lam * (θ ^ 5)⁻¹ * b ^ 2 * ((n : ℝ) - τ) ^ 2)
  have hΔ0 : 0 ≤ Δ := (sub_pos.mpr (WallInverse.adjacent hl hD ⟨0, hD⟩).1).le.trans (hΔ ⟨0, hD⟩)
  have hM_bound (n : ℕ) : |f n| ≤ M n := by
    have hpw := poissonWeight_nonneg hτ0 n
    dsimp only [f, M]
    rw [abs_mul, abs_of_nonneg hpw]
    by_cases hn0 : n = 0
    · subst hn0
      have h0_lt : (0 : ℝ) < τ / 2 := by linarith
      simp only [↓reduceIte, Nat.cast_zero, h0_lt, zero_mul, zero_sub, pow_zero]
      have hP0 : (1 : Matrix (Fin D) (Fin D) ℝ) i j ≤ 1 := by
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      have hP0_nn : 0 ≤ (1 : Matrix (Fin D) (Fin D) ℝ) i j := by
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      have h1 : |(D : ℝ) * (1 : Matrix (Fin D) (Fin D) ℝ) i j - cellAvg hl hD θ i j -
          (-τ * b) * cellAvgDeriv hl hD θ i j| ≤
          (D : ℝ) + mehlerUpperConst lam * (b ^ 3)⁻¹ + mehlerTimeDerivConst lam * (b ^ 3)⁻¹ := by
        have htri1 : |(D : ℝ) * (1 : Matrix (Fin D) (Fin D) ℝ) i j - cellAvg hl hD θ i j -
            (-τ * b) * cellAvgDeriv hl hD θ i j| ≤
            |(D : ℝ) * (1 : Matrix (Fin D) (Fin D) ℝ) i j| + |cellAvg hl hD θ i j| +
              |(-τ * b) * cellAvgDeriv hl hD θ i j| := by
          calc _ ≤ |(D : ℝ) * (1 : Matrix (Fin D) (Fin D) ℝ) i j - cellAvg hl hD θ i j| +
                  |(-τ * b) * cellAvgDeriv hl hD θ i j| := abs_sub _ _
            _ ≤ |(D : ℝ) * (1 : Matrix (Fin D) (Fin D) ℝ) i j| + |cellAvg hl hD θ i j| +
                  |(-τ * b) * cellAvgDeriv hl hD θ i j| := by linarith [abs_sub ((D : ℝ) * (1 : Matrix (Fin D) (Fin D) ℝ) i j) (cellAvg hl hD θ i j)]
        have ha1 : |(D : ℝ) * (1 : Matrix (Fin D) (Fin D) ℝ) i j| ≤ (D : ℝ) := by
          rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg D) hP0_nn)]
          exact mul_le_of_le_one_right (Nat.cast_nonneg D) hP0
        have ha2 : |cellAvg hl hD θ i j| ≤ mehlerUpperConst lam * (b ^ 3)⁻¹ := by
          rw [abs_of_nonneg (hcellAvg_nonneg hθ0)]
          exact hcellAvg_le_general hθ0 hb_le_θ
        have ha3 : |(-τ * b) * cellAvgDeriv hl hD θ i j| ≤ mehlerTimeDerivConst lam * (b ^ 3)⁻¹ := by
          rw [abs_mul, show |-τ * b| = θ by rw [neg_mul, abs_neg, abs_of_pos hθ0]]
          calc θ * |cellAvgDeriv hl hD θ i j|
              ≤ θ * (mehlerTimeDerivConst lam * (θ ^ 4)⁻¹) :=
                mul_le_mul_of_nonneg_left hcellAvgDeriv_abs hθ0.le
            _ = mehlerTimeDerivConst lam * (θ ^ 3)⁻¹ := by field_simp [hθ0.ne']
            _ ≤ mehlerTimeDerivConst lam * (b ^ 3)⁻¹ :=
                mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hb0 3) (pow_le_pow_left₀ hb0.le hb_le_θ 3))
                  (mehlerTimeDerivConst_pos hl).le
        linarith
      have hterm4_nn : 0 ≤ poissonWeight τ 0 *
          (32 * mehlerTimeConst lam * (θ ^ 5)⁻¹ * b ^ 2 * (-τ) ^ 2) := by
        have := mehlerTimeConst_pos hl; positivity
      have hup_nn : 0 ≤ mehlerUpperConst lam * (b ^ 3)⁻¹ := by
        have := mehlerUpperConst_pos hl; positivity
      calc poissonWeight τ 0 * _
          ≤ poissonWeight τ 0 * ((D : ℝ) + mehlerUpperConst lam * (b ^ 3)⁻¹ +
              mehlerTimeDerivConst lam * (b ^ 3)⁻¹) := mul_le_mul_of_nonneg_left h1 hpw
        _ ≤ poissonWeight τ 0 * (D : ℝ) +
            poissonWeight τ 0 * ((2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * (b ^ 3)⁻¹) +
            poissonWeight τ 0 * (32 * mehlerTimeConst lam * (θ ^ 5)⁻¹ * b ^ 2 * (-τ) ^ 2) := by
              nlinarith
        _ = _ := by ring
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hdisc := physical_pow_discretization_bound hl hb0 hb1 hD hΔ n hn1 i j
      have hnb_pos : 0 < (n : ℝ) * b := mul_pos (by exact_mod_cast hn1) hb0
      have hb_le_nb : b ≤ (n : ℝ) * b := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith
      have hdisc_le : |(D : ℝ) * (P ^ n) i j - cellAvg hl hD ((n : ℝ) * b) i j| ≤
          (n : ℝ) * (mehlerLipConst lam * (b ^ 5)⁻¹ * Δ) := by
        have hnn : 0 ≤ mehlerLipConst lam * (b ^ 5)⁻¹ * Δ := by
          have := mehlerLipConst_pos hl; positivity
        exact hdisc.trans (mul_le_mul_of_nonneg_right (by linarith) hnn)
      have hsplit : |(D : ℝ) * (P ^ n) i j - cellAvg hl hD θ i j -
            (((n : ℝ) - τ) * b) * cellAvgDeriv hl hD θ i j| ≤
          |(D : ℝ) * (P ^ n) i j - cellAvg hl hD ((n : ℝ) * b) i j| +
          |cellAvg hl hD ((n : ℝ) * b) i j - cellAvg hl hD θ i j -
            ((n : ℝ) * b - θ) * cellAvgDeriv hl hD θ i j| := by
        have heq : (D : ℝ) * (P ^ n) i j - cellAvg hl hD θ i j -
            (((n : ℝ) - τ) * b) * cellAvgDeriv hl hD θ i j =
            ((D : ℝ) * (P ^ n) i j - cellAvg hl hD ((n : ℝ) * b) i j) +
            (cellAvg hl hD ((n : ℝ) * b) i j - cellAvg hl hD θ i j -
              ((n : ℝ) * b - θ) * cellAvgDeriv hl hD θ i j) := by dsimp [θ]; ring
        rw [heq]; exact abs_add_le _ _
      by_cases hlow : (n : ℝ) < τ / 2
      · simp only [hn0, ↓reduceIte, hlow, zero_add]
        have hrem : |cellAvg hl hD ((n : ℝ) * b) i j - cellAvg hl hD θ i j -
              ((n : ℝ) * b - θ) * cellAvgDeriv hl hD θ i j| ≤
            (2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * (b ^ 3)⁻¹ := by
          have htri : |cellAvg hl hD ((n : ℝ) * b) i j - cellAvg hl hD θ i j -
                ((n : ℝ) * b - θ) * cellAvgDeriv hl hD θ i j| ≤
              |cellAvg hl hD ((n : ℝ) * b) i j| + |cellAvg hl hD θ i j| +
                |((n : ℝ) * b - θ) * cellAvgDeriv hl hD θ i j| := by
            calc _ ≤ |cellAvg hl hD ((n : ℝ) * b) i j - cellAvg hl hD θ i j| +
                    |((n : ℝ) * b - θ) * cellAvgDeriv hl hD θ i j| := abs_sub _ _
              _ ≤ |cellAvg hl hD ((n : ℝ) * b) i j| + |cellAvg hl hD θ i j| +
                    |((n : ℝ) * b - θ) * cellAvgDeriv hl hD θ i j| := by
                  linarith [abs_sub (cellAvg hl hD ((n : ℝ) * b) i j) (cellAvg hl hD θ i j)]
          have ha1 : |cellAvg hl hD ((n : ℝ) * b) i j| ≤ mehlerUpperConst lam * (b ^ 3)⁻¹ := by
            rw [abs_of_nonneg (hcellAvg_nonneg hnb_pos)]
            exact hcellAvg_le_general hnb_pos hb_le_nb
          have ha2 : |cellAvg hl hD θ i j| ≤ mehlerUpperConst lam * (b ^ 3)⁻¹ := by
            rw [abs_of_nonneg (hcellAvg_nonneg hθ0)]
            exact hcellAvg_le_general hθ0 hb_le_θ
          have ha3 : |((n : ℝ) * b - θ) * cellAvgDeriv hl hD θ i j| ≤
              mehlerTimeDerivConst lam * (b ^ 3)⁻¹ := by
            have habs_dt : |(n : ℝ) * b - θ| ≤ θ := by
              rw [abs_le]; dsimp [θ]; constructor <;> nlinarith
            rw [abs_mul]
            calc |(n : ℝ) * b - θ| * |cellAvgDeriv hl hD θ i j|
                ≤ θ * (mehlerTimeDerivConst lam * (θ ^ 4)⁻¹) :=
                  mul_le_mul habs_dt hcellAvgDeriv_abs (abs_nonneg _) hθ0.le
              _ = mehlerTimeDerivConst lam * (θ ^ 3)⁻¹ := by field_simp [hθ0.ne']
              _ ≤ mehlerTimeDerivConst lam * (b ^ 3)⁻¹ :=
                  mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hb0 3) (pow_le_pow_left₀ hb0.le hb_le_θ 3))
                    (mehlerTimeDerivConst_pos hl).le
          linarith
        have hterm4_nn : 0 ≤ poissonWeight τ n *
            (32 * mehlerTimeConst lam * (θ ^ 5)⁻¹ * b ^ 2 * ((n : ℝ) - τ) ^ 2) := by
          have := mehlerTimeConst_pos hl; positivity
        have hmul := mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add hdisc_le hrem)) hpw
        rw [mul_add] at hmul
        linarith only [hmul, hterm4_nn]
      · simp only [hn0, ↓reduceIte, hlow, zero_add, add_zero]
        have hge : θ / 2 ≤ (n : ℝ) * b := by
          have : τ / 2 ≤ (n : ℝ) := le_of_not_gt hlow
          dsimp [θ]; nlinarith
        have htay := hcellAvg_taylor hge
        have hsq : ((n : ℝ) * b - θ) ^ 2 = b ^ 2 * ((n : ℝ) - τ) ^ 2 := by dsimp [θ]; ring
        rw [hsq] at htay
        have hcomb : |(D : ℝ) * (P ^ n) i j - cellAvg hl hD θ i j -
              (((n : ℝ) - τ) * b) * cellAvgDeriv hl hD θ i j| ≤
            (n : ℝ) * (mehlerLipConst lam * (b ^ 5)⁻¹ * Δ) +
            32 * mehlerTimeConst lam * (θ ^ 5)⁻¹ * b ^ 2 * ((n : ℝ) - τ) ^ 2 := by
          linarith only [hsplit, hdisc_le, htay]
        have hmul := mul_le_mul_of_nonneg_left hcomb hpw
        rw [mul_add] at hmul
        linarith only [hmul]
  -- Sum the majorant `M n`
  have hsM1 : Summable (fun n : ℕ => if n = 0 then poissonWeight τ 0 * (D : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn => by rw [Finset.mem_singleton] at hn; simp [hn]
  have hsM2 : Summable (fun n : ℕ => poissonWeight τ n * ((n : ℝ) * (mehlerLipConst lam * (b ^ 5)⁻¹ * Δ))) := by
    have : (fun n : ℕ => poissonWeight τ n * ((n : ℝ) * (mehlerLipConst lam * (b ^ 5)⁻¹ * Δ))) =
        fun n => (poissonWeight τ n * (n : ℝ)) * (mehlerLipConst lam * (b ^ 5)⁻¹ * Δ) := by
      funext n; ring
    rw [this]; exact (summable_poissonWeight_mul_nat τ).mul_right _
  have hsM3 : Summable (fun n : ℕ => if (n : ℝ) < τ / 2 then
      poissonWeight τ n * ((2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * (b ^ 3)⁻¹) else 0) := by
    have hlow_sum : Summable (fun n : ℕ => if (n : ℝ) < τ / 2 then poissonWeight τ n else 0) :=
      (poissonWeight_summable τ).of_nonneg_of_le
        (fun n => by split_ifs <;> [exact poissonWeight_nonneg hτ0 n; rfl])
        (fun n => by split_ifs <;> [exact le_rfl; exact poissonWeight_nonneg hτ0 n])
    refine (hlow_sum.mul_right ((2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * (b ^ 3)⁻¹)).congr fun n => ?_
    split_ifs <;> simp
  have hsM4 : Summable (fun n : ℕ => poissonWeight τ n *
      (32 * mehlerTimeConst lam * (θ ^ 5)⁻¹ * b ^ 2 * ((n : ℝ) - τ) ^ 2)) := by
    have h1 : Summable (fun n : ℕ => poissonWeight τ n * ((n : ℝ) - τ) ^ 2) := by
      have : (fun n : ℕ => poissonWeight τ n * ((n : ℝ) - τ) ^ 2) =
          fun n => (poissonWeight τ n * (n : ℝ) ^ 2 - 2 * τ * (poissonWeight τ n * (n : ℝ))) +
            τ ^ 2 * poissonWeight τ n := by funext n; ring
      rw [this]
      exact ((summable_poissonWeight_mul_sq τ).sub
        ((summable_poissonWeight_mul_nat τ).mul_left _)).add ((poissonWeight_summable τ).mul_left _)
    refine (h1.mul_left (32 * mehlerTimeConst lam * (θ ^ 5)⁻¹ * b ^ 2)).congr fun n => by ring
  have hsM : Summable M := ((hsM1.add hsM2).add hsM3).add hsM4
  have htsum_M1 : (∑' n : ℕ, if n = 0 then poissonWeight τ 0 * (D : ℝ) else 0) =
      (D : ℝ) * Real.exp (-τ) := by
    rw [tsum_ite_eq]; simp [poissonWeight, mul_comm]
  have htsum_M2 : (∑' n : ℕ, poissonWeight τ n * ((n : ℝ) * (mehlerLipConst lam * (b ^ 5)⁻¹ * Δ))) =
      mehlerLipConst lam * τ * Δ * (b ^ 5)⁻¹ := by
    have : (fun n : ℕ => poissonWeight τ n * ((n : ℝ) * (mehlerLipConst lam * (b ^ 5)⁻¹ * Δ))) =
        fun n => (poissonWeight τ n * (n : ℝ)) * (mehlerLipConst lam * (b ^ 5)⁻¹ * Δ) := by
      funext n; ring
    rw [this, tsum_mul_right, tsum_poissonWeight_mul_nat]; ring
  have htsum_M3 : (∑' n : ℕ, if (n : ℝ) < τ / 2 then
      poissonWeight τ n * ((2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * (b ^ 3)⁻¹) else 0) ≤
      (2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * (b ^ 3)⁻¹ * Real.exp (-τ / 8) := by
    have hrew : (fun n : ℕ => if (n : ℝ) < τ / 2 then
        poissonWeight τ n * ((2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * (b ^ 3)⁻¹) else 0) =
        fun n : ℕ => (if (n : ℝ) < τ / 2 then poissonWeight τ n else 0) *
          ((2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * (b ^ 3)⁻¹) := by
      funext n; split_ifs <;> simp
    rw [hrew, tsum_mul_right, mul_comm]
    have hpos : 0 ≤ (2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * (b ^ 3)⁻¹ := by
      have := mehlerUpperConst_pos hl; have := mehlerTimeDerivConst_pos hl; positivity
    exact mul_le_mul_of_nonneg_left (poisson_lower_tail_le hτ0) hpos
  have htsum_M4 : (∑' n : ℕ, poissonWeight τ n *
      (32 * mehlerTimeConst lam * (θ ^ 5)⁻¹ * b ^ 2 * ((n : ℝ) - τ) ^ 2)) =
      32 * mehlerTimeConst lam * (θ ^ 3)⁻¹ / τ := by
    have hrew : (fun n : ℕ => poissonWeight τ n *
        (32 * mehlerTimeConst lam * (θ ^ 5)⁻¹ * b ^ 2 * ((n : ℝ) - τ) ^ 2)) =
        fun n => (32 * mehlerTimeConst lam * (θ ^ 5)⁻¹ * b ^ 2) *
          (poissonWeight τ n * ((n : ℝ) - τ) ^ 2) := by funext n; ring
    rw [hrew, tsum_mul_left, tsum_poissonWeight_mul_sub_sq]
    dsimp only [θ]
    field_simp [hτpos.ne', hb0.ne']
  rw [hdiff_eq]
  have hnorm_le : |∑' n : ℕ, f n| ≤ ∑' n : ℕ, M n := by
    have hfn : Summable (fun n : ℕ => ‖f n‖) :=
      hsM.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using hM_bound n)
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hfn).trans
      (Summable.tsum_le_tsum (fun n => by simpa [Real.norm_eq_abs] using hM_bound n) hfn hsM)
  have hM_eq : (∑' n : ℕ, M n) =
      (∑' n : ℕ, if n = 0 then poissonWeight τ 0 * (D : ℝ) else 0) +
      (∑' n : ℕ, poissonWeight τ n * ((n : ℝ) * (mehlerLipConst lam * (b ^ 5)⁻¹ * Δ))) +
      (∑' n : ℕ, if (n : ℝ) < τ / 2 then
          poissonWeight τ n * ((2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * (b ^ 3)⁻¹)
        else 0) +
      (∑' n : ℕ, poissonWeight τ n *
        (32 * mehlerTimeConst lam * (θ ^ 5)⁻¹ * b ^ 2 * ((n : ℝ) - τ) ^ 2)) := by
    dsimp only [M]
    rw [((hsM1.add hsM2).add hsM3).tsum_add hsM4, (hsM1.add hsM2).tsum_add hsM3, hsM1.tsum_add hsM2]
  unfold transitionCompareError
  linarith [hnorm_le, hM_eq, htsum_M1, htsum_M2, htsum_M3, htsum_M4]

/-- Joint-cell probability mass comparison (Astra M4A §5.3 accumulation check):
passing from fine cell densities (`transitionCompareError`, independent of `J₀, J, K`)
to a joint old/new cell `(α, a)` divides the error by `K = J₀ * J`. -/
theorem physical_factoryMeanCount_mass_compare {lam c : ℝ} (hl : 0 < lam)
    (b τ : ℕ → ℝ) (d k : ℕ → ℕ) (i : ℕ) {Δ : ℝ}
    (hb0 : 0 < b i) (hτ1 : 1 ≤ τ i) (hθ1 : τ i * b i ≤ 1)
    (hJ₀D : 2 ^ k i ∣ 2 ^ d i) (hJD : slotsAt c (2 ^ d i) (2 ^ k i) ∣ 2 ^ d i)
    (hΔ : ∀ l : Fin (2 ^ d i), width hl (Nat.two_pow_pos (d i)) l ≤ Δ)
    (α : Fin (2 ^ k i)) (a : Fin (slotsAt c (2 ^ d i) (2 ^ k i))) :
    let D := 2 ^ d i
    let J₀ := 2 ^ k i
    let J := slotsAt c D J₀
    let K : ℝ := (J₀ : ℝ) * (J : ℝ)
    |(D : ℝ)⁻¹ * factoryMeanCount lam (c := c) b τ d k i (α, a) -
        (D : ℝ)⁻¹ ^ 2 * ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
          cellAvg hl (Nat.two_pow_pos (d i)) (τ i * b i) p q| ≤
      transitionCompareError lam (b i) (τ i) Δ D / K := by
  dsimp only
  let D := 2 ^ d i
  let J₀ := 2 ^ k i
  let J := slotsAt c D J₀
  have hD : 0 < D := Nat.two_pow_pos (d i)
  have hJ₀ : 0 < J₀ := Nat.two_pow_pos (k i)
  have hJ : 0 < J := slotsAt_pos (c := c) (D := D) hJ₀
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hJ₀r : (J₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ₀.ne'
  have hJr : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  change |(D : ℝ)⁻¹ * factoryMeanCount lam (c := c) b τ d k i (α, a) -
      (D : ℝ)⁻¹ ^ 2 * ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
        cellAvg hl hD (τ i * b i) p q| ≤
    transitionCompareError lam (b i) (τ i) Δ D / ((J₀ : ℝ) * (J : ℝ))
  rw [physical_factoryMeanCount_eq_tagSemigroup hl b τ d k i hJ₀D hJD (by linarith) α a]
  have hrew : (D : ℝ)⁻¹ * ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
        tagSemigroup (physicalSwapRates lam (b i) D) (τ i) p q -
      (D : ℝ)⁻¹ ^ 2 * ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
        cellAvg hl hD (τ i * b i) p q =
      (D : ℝ)⁻¹ ^ 2 * ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
        ((D : ℝ) * tagSemigroup (physicalSwapRates lam (b i) D) (τ i) p q -
          cellAvg hl hD (τ i * b i) p q) := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp [hDr]
  rw [hrew, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hsum_le : |∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
        ((D : ℝ) * tagSemigroup (physicalSwapRates lam (b i) D) (τ i) p q -
          cellAvg hl hD (τ i * b i) p q)| ≤
      ((oldCellSet D J₀ α).card : ℝ) * ((newCellSet D J a).card : ℝ) *
        transitionCompareError lam (b i) (τ i) Δ D := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p ∈ oldCellSet D J₀ α, |∑ q ∈ newCellSet D J a, _|
        ≤ ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
            |(D : ℝ) * tagSemigroup (physicalSwapRates lam (b i) D) (τ i) p q -
              cellAvg hl hD (τ i * b i) p q| :=
          Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ oldCellSet D J₀ α, ∑ _q ∈ newCellSet D J a,
            transitionCompareError lam (b i) (τ i) Δ D :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
            physical_semigroup_density_compare hl hb0 hτ1 hθ1 hD hΔ p q
      _ = ((oldCellSet D J₀ α).card : ℝ) * ((newCellSet D J a).card : ℝ) *
            transitionCompareError lam (b i) (τ i) Δ D := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hc1 : ((oldCellSet D J₀ α).card : ℝ) = (D : ℝ) / (J₀ : ℝ) := by
    rw [card_oldCellSet hD hJ₀ hJ₀D α, Nat.cast_div hJ₀D hJ₀r]
  have hc2 : ((newCellSet D J a).card : ℝ) = (D : ℝ) / (J : ℝ) := by
    rw [card_newCellSet hD hJ hJD a, Nat.cast_div hJD hJr]
  calc (D : ℝ)⁻¹ ^ 2 * |∑ p ∈ _, ∑ q ∈ _, _|
      ≤ (D : ℝ)⁻¹ ^ 2 * (((oldCellSet D J₀ α).card : ℝ) * ((newCellSet D J a).card : ℝ) *
          transitionCompareError lam (b i) (τ i) Δ D) :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = transitionCompareError lam (b i) (τ i) Δ D / ((J₀ : ℝ) * (J : ℝ)) := by
        rw [hc1, hc2]; field_simp [hDr, hJ₀r, hJr]

/-- Exact `K`-cancellation check (Astra M4A §5.3): dividing the joint-cell mass discrepancy
by the uniform lower cell probability `c'_q θ_D / K` cancels `K = J₀ * J` identically,
leaving a relative comparison bound `δ_D / (c'_q θ_D)` free of `J₀`, `J`, and `K`. -/
theorem physical_factoryMeanCount_rel_compare {lam c : ℝ} (hl : 0 < lam)
    (b τ : ℕ → ℝ) (d k : ℕ → ℕ) (i : ℕ) {Δ : ℝ}
    (hb0 : 0 < b i) (hτ1 : 1 ≤ τ i) (hθ1 : τ i * b i ≤ 1)
    (hJ₀D : 2 ^ k i ∣ 2 ^ d i) (hJD : slotsAt c (2 ^ d i) (2 ^ k i) ∣ 2 ^ d i)
    (hΔ : ∀ l : Fin (2 ^ d i), width hl (Nat.two_pow_pos (d i)) l ≤ Δ)
    (α : Fin (2 ^ k i)) (a : Fin (slotsAt c (2 ^ d i) (2 ^ k i))) :
    let D := 2 ^ d i
    let J₀ := 2 ^ k i
    let J := slotsAt c D J₀
    let K : ℝ := (J₀ : ℝ) * (J : ℝ)
    let c' : ℝ := 1 - Real.exp (-mehlerLowerConst lam)
    |(D : ℝ)⁻¹ * factoryMeanCount lam (c := c) b τ d k i (α, a) -
        (D : ℝ)⁻¹ ^ 2 * ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
          cellAvg hl (Nat.two_pow_pos (d i)) (τ i * b i) p q| /
        (c' * (τ i * b i) / K) ≤
      transitionCompareError lam (b i) (τ i) Δ D / (c' * (τ i * b i)) := by
  dsimp only
  let D := 2 ^ d i
  let J₀ := 2 ^ k i
  let J := slotsAt c D J₀
  let K : ℝ := (J₀ : ℝ) * (J : ℝ)
  let c' : ℝ := 1 - Real.exp (-mehlerLowerConst lam)
  have hK : 0 < K := mul_pos (Nat.cast_pos.mpr (Nat.two_pow_pos (k i)))
    (Nat.cast_pos.mpr (slotsAt_pos (c := c) (D := D) (Nat.two_pow_pos (k i))))
  have hc' : 0 < c' := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mehlerLowerConst_pos hl)))
  have hθ : 0 < τ i * b i := mul_pos (by linarith) hb0
  have hmass := physical_factoryMeanCount_mass_compare hl b τ d k i hb0 hτ1 hθ1 hJ₀D hJD hΔ α a
  change |(D : ℝ)⁻¹ * factoryMeanCount lam (c := c) b τ d k i (α, a) -
      (D : ℝ)⁻¹ ^ 2 * ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
        cellAvg hl (Nat.two_pow_pos (d i)) (τ i * b i) p q| /
      (c' * (τ i * b i) / K) ≤
    transitionCompareError lam (b i) (τ i) Δ D / (c' * (τ i * b i))
  calc |(D : ℝ)⁻¹ * factoryMeanCount lam (c := c) b τ d k i (α, a) -
          (D : ℝ)⁻¹ ^ 2 * ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
            cellAvg hl (Nat.two_pow_pos (d i)) (τ i * b i) p q| /
          (c' * (τ i * b i) / K)
      ≤ (transitionCompareError lam (b i) (τ i) Δ D / K) / (c' * (τ i * b i) / K) :=
        div_le_div_of_nonneg_right hmass (by positivity)
    _ = transitionCompareError lam (b i) (τ i) Δ D / (c' * (τ i * b i)) := by
        field_simp [hK.ne', hc'.ne', hθ.ne']

/-- Convergence of the `K`-free relative comparison error `δ_D / (c'_q θ_D) → 0` under the
original slow schedule (`τ_D = 4 log(D + e)`, `θ_D ≥ 1 / log log(D + e^{e²})`, `θ_D ≤ 1`,
`b_D = θ_D / τ_D`, `Δ_D = quantileWidthConst lam * D^{-2/3}`). -/
theorem transitionCompareError_div_theta_tendsto_zero {lam : ℝ} (hl : 0 < lam)
    (b τ : ℕ → ℝ) (d : ℕ → ℕ)
    (hd : Tendsto (fun i => (2 ^ d i : ℕ)) atTop atTop)
    (hτ_eq : ∀ᶠ i in atTop, τ i = slowScheduleTau (2 ^ d i))
    (hb0 : ∀ᶠ i in atTop, 0 < b i)
    (hθ1 : ∀ᶠ i in atTop, τ i * b i ≤ 1)
    (hθ_lo : ∀ᶠ i in atTop,
      (Real.log (Real.log (((2 ^ d i : ℕ) : ℝ) + Real.exp (Real.exp 2))))⁻¹ ≤ τ i * b i) :
    Tendsto (fun i =>
      transitionCompareError lam (b i) (τ i)
        (quantileWidthConst hl * (((2 ^ d i : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)))) (2 ^ d i) /
        ((1 - Real.exp (-mehlerLowerConst lam)) * (τ i * b i)))
      atTop (𝓝 0) := by
  let c' : ℝ := 1 - Real.exp (-mehlerLowerConst lam)
  have hc' : 0 < c' := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mehlerLowerConst_pos hl)))
  have hD_top : Tendsto (fun i => ((2 ^ d i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  have hlog_top : Tendsto (fun i => Real.log (((2 ^ d i : ℕ) : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hD_top
  -- Useful asymptotic bounds for `D → ∞`:
  -- `log D / D^α → 0` for any `α > 0`, and `log (log (D + e^{e^2})) ≤ (log D)^(1/12)` eventually!
  have hlog_div_rpow (α : ℝ) (hα : 0 < α) :
      Tendsto (fun i => Real.log (((2 ^ d i : ℕ) : ℝ)) / (((2 ^ d i : ℕ) : ℝ) ^ α)) atTop (𝓝 0) := by
    have h1 := isLittleO_log_rpow_atTop hα |>.tendsto_div_nhds_zero
    exact h1.comp hD_top
  have hloglog_div_log (α : ℝ) (hα : 0 < α) :
      Tendsto (fun i => Real.log (Real.log (((2 ^ d i : ℕ) : ℝ) + Real.exp (Real.exp 2))) /
          (Real.log (((2 ^ d i : ℕ) : ℝ))) ^ α) atTop (𝓝 0) := by
    have hbase : Tendsto (fun i => Real.log (2 * Real.log (((2 ^ d i : ℕ) : ℝ))) /
        (Real.log (((2 ^ d i : ℕ) : ℝ))) ^ α) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log (2 * x) / x ^ α) atTop (𝓝 0) := by
        have heq : (fun x : ℝ => Real.log (2 * x) / x ^ α) =ᶠ[atTop]
            fun x => Real.log 2 / x ^ α + Real.log x / x ^ α := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          rw [Real.log_mul (by norm_num) hx.ne', add_div]
        refine Tendsto.congr' heq.symm ?_
        have ha : Tendsto (fun x : ℝ => Real.log 2 / x ^ α) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hα)
        have hb : Tendsto (fun x : ℝ => Real.log x / x ^ α) atTop (𝓝 0) :=
          (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
        simpa using ha.add hb
      exact h1.comp hlog_top
    refine squeeze_zero' ?_ ?_ hbase
    · filter_upwards [hD_top.eventually_ge_atTop 2] with i hi
      have h1 : Real.exp 1 < ((2 ^ d i : ℕ) : ℝ) + Real.exp (Real.exp 2) := by
        have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
        have := Real.exp_lt_exp.mpr (show (1 : ℝ) < Real.exp 2 by linarith)
        linarith
      have h2 : (1 : ℝ) < Real.log (((2 ^ d i : ℕ) : ℝ) + Real.exp (Real.exp 2)) := by
        rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) h1
      have h3 : 0 < Real.log (Real.log (((2 ^ d i : ℕ) : ℝ) + Real.exp (Real.exp 2))) :=
        Real.log_pos h2
      have h4 : 0 < Real.log (((2 ^ d i : ℕ) : ℝ)) := Real.log_pos (by linarith)
      positivity
    · filter_upwards [hD_top.eventually_ge_atTop (Real.exp (Real.exp 2))] with i hi
      have hD_pos : 0 < ((2 ^ d i : ℕ) : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hi
      have h1 : ((2 ^ d i : ℕ) : ℝ) + Real.exp (Real.exp 2) ≤ ((2 ^ d i : ℕ) : ℝ) ^ 2 := by
        have hD2 : (2 : ℝ) ≤ ((2 ^ d i : ℕ) : ℝ) := by
          have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
          have := Real.add_one_lt_exp (by linarith : Real.exp 2 ≠ 0)
          linarith
        nlinarith
      have hlog_le : Real.log (((2 ^ d i : ℕ) : ℝ) + Real.exp (Real.exp 2)) ≤
          2 * Real.log (((2 ^ d i : ℕ) : ℝ)) := by
        calc Real.log (((2 ^ d i : ℕ) : ℝ) + Real.exp (Real.exp 2))
            ≤ Real.log (((2 ^ d i : ℕ) : ℝ) ^ 2) := Real.log_le_log (by positivity) h1
          _ = 2 * Real.log (((2 ^ d i : ℕ) : ℝ)) := by rw [Real.log_pow]; ring
      have hpos : 0 < Real.log (((2 ^ d i : ℕ) : ℝ) + Real.exp (Real.exp 2)) :=
        Real.log_pos (by
          have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
          have := Real.add_one_lt_exp (by linarith : Real.exp 2 ≠ 0)
          linarith)
      have hlog_D_pos : 0 < Real.log (((2 ^ d i : ℕ) : ℝ)) :=
        Real.log_pos (by
          have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
          have := Real.add_one_lt_exp (by linarith : Real.exp 2 ≠ 0)
          linarith)
      exact div_le_div_of_nonneg_right (Real.log_le_log hpos hlog_le) (by positivity)
  -- Helper upper bound: eventually `log(D + e) ≤ 2 * log D` and `log D ≤ log(D + e)`
  -- and `L_i := log log (D + e^{e^2}) ≤ (log D)^(1/12)` and `log D ≤ D^(1/36)`.
  have hsmall_L : ∀ᶠ i in atTop,
      Real.log (Real.log (((2 ^ d i : ℕ) : ℝ) + Real.exp (Real.exp 2))) ≤
        (Real.log (((2 ^ d i : ℕ) : ℝ))) ^ (1 / 12 : ℝ) := by
    filter_upwards [(hloglog_div_log (1 / 12) (by norm_num)).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hD_top.eventually_ge_atTop 2] with i hlt hD2
    have hlogpos : 0 < Real.log (((2 ^ d i : ℕ) : ℝ)) := Real.log_pos (by linarith)
    exact (div_lt_one (Real.rpow_pos_of_pos hlogpos _)).mp hlt |>.le
  have hsmall_log : ∀ᶠ i in atTop,
      Real.log (((2 ^ d i : ℕ) : ℝ)) ≤ (((2 ^ d i : ℕ) : ℝ)) ^ (1 / 36 : ℝ) := by
    filter_upwards [(hlog_div_rpow (1 / 36) (by norm_num)).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hD_top.eventually_ge_atTop 1] with i hlt hD1
    have hDpos : 0 < ((2 ^ d i : ℕ) : ℝ) := by linarith
    exact (div_lt_one (Real.rpow_pos_of_pos hDpos _)).mp hlt |>.le
  -- Bound the entire ratio by `C_total * (log D)^(-1/2)` eventually!
  let C_tot : ℝ :=
    (mehlerLipConst lam * quantileWidthConst hl * 8 ^ 6 +
     32 * mehlerTimeConst lam / 4 +
     1 +
     (2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * 8 ^ 3) / c'
  have hbound : Tendsto (fun i => C_tot * (Real.log (((2 ^ d i : ℕ) : ℝ))) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => (Real.log (((2 ^ d i : ℕ) : ℝ))) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog_top
    have h2 : Tendsto (fun i => (Real.log (((2 ^ d i : ℕ) : ℝ))) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      h1.inv_tendsto_atTop.congr fun i => (Real.rpow_neg (Real.log_nonneg (by
        exact_mod_cast Nat.succ_le_of_lt (Nat.two_pow_pos (d i)))) (1 / 2 : ℝ)).symm
    simpa using h2.const_mul C_tot
  refine squeeze_zero' ?_ ?_ hbound
  · filter_upwards [hb0, hτ_eq] with i hbi hτi
    have hτp : 0 < τ i := by rw [hτi]; exact slowScheduleTau_pos _
    have hθp : 0 < τ i * b i := mul_pos hτp hbi
    unfold transitionCompareError
    have := mehlerLipConst_pos hl; have := mehlerTimeConst_pos hl
    have := mehlerUpperConst_pos hl; have := mehlerTimeDerivConst_pos hl
    have := quantileWidthConst_pos hl
    positivity
  · filter_upwards [hτ_eq, hb0, hθ1, hθ_lo, hsmall_L, hsmall_log,
      hD_top.eventually_ge_atTop (Real.exp 2)] with i hτi hbi hθ1i hθloi hLi hlogi hDe2
    set D : ℝ := ((2 ^ d i : ℕ) : ℝ)
    set L : ℝ := Real.log (Real.log (D + Real.exp (Real.exp 2)))
    set θ : ℝ := τ i * b i
    have hD_pos : 0 < D := lt_of_lt_of_le (Real.exp_pos 2) hDe2
    have hD_ge_e : Real.exp 1 ≤ D := (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2)).trans hDe2
    have hlogD_ge2 : 2 ≤ Real.log D := by
      rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hDe2
    have hlogD_pos : 0 < Real.log D := by linarith
    have hlogD_ge1 : 1 ≤ Real.log D := by linarith
    have hL_pos : 0 < L := by
      have h1 : Real.exp 1 < D + Real.exp (Real.exp 2) := by
        have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
        have := Real.exp_lt_exp.mpr (show (1 : ℝ) < Real.exp 2 by linarith)
        linarith
      exact Real.log_pos (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) h1)
    have hL_ge1 : 1 ≤ L := by
      have h1 : Real.exp (Real.exp 1) ≤ D + Real.exp (Real.exp 2) := by
        have h2 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
        linarith [Real.exp_le_exp.mpr h2]
      have h2 : Real.exp 1 ≤ Real.log (D + Real.exp (Real.exp 2)) := by
        rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) h1
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h2
    have hτ_lo : 4 * Real.log D ≤ τ i := by
      rw [hτi]; unfold slowScheduleTau
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hD_pos (by linarith [Real.exp_pos 1])) (by norm_num)
    have hτ_hi : τ i ≤ 8 * Real.log D := by
      rw [hτi]; unfold slowScheduleTau
      have h1 : D + Real.exp 1 ≤ D ^ 2 := by
        have h2 : (2 : ℝ) ≤ D := by
          have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0); linarith
        nlinarith
      have h2 : Real.log (D + Real.exp 1) ≤ 2 * Real.log D := by
        calc Real.log (D + Real.exp 1) ≤ Real.log (D ^ 2) := Real.log_le_log (by positivity) h1
          _ = 2 * Real.log D := by rw [Real.log_pow]; ring
      linarith
    have hτ_pos : 0 < τ i := by linarith
    have hθ_pos : 0 < θ := mul_pos hτ_pos hbi
    have hinvθ : θ⁻¹ ≤ L := by
      have := inv_anti₀ (inv_pos.mpr hL_pos) hθloi
      simpa using this
    have hb_eq : b i = θ / τ i := by
      dsimp [θ]; field_simp [hτ_pos.ne']
    have hinvb : (b i)⁻¹ ≤ 8 * Real.log D * L := by
      rw [hb_eq, inv_div]
      calc τ i / θ = τ i * θ⁻¹ := div_eq_mul_inv _ _
        _ ≤ (8 * Real.log D) * L := mul_le_mul hτ_hi hinvθ (inv_nonneg.mpr hθ_pos.le) (by positivity)
    -- Bound `(log D)^6 * L^6 ≤ D^(13/72)` and `log D ≤ D^(1/36)`
    have hL_le_log : L ≤ (Real.log D) ^ (1 / 12 : ℝ) := hLi
    have hlog_le_D : Real.log D ≤ D ^ (1 / 36 : ℝ) := hlogi
    have hL_le_D : L ≤ D ^ (1 / 36 : ℝ) := by
      have h1 : (Real.log D) ^ (1 / 12 : ℝ) ≤ (Real.log D) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlogD_ge1 (by norm_num)
      rw [Real.rpow_one] at h1
      exact hL_le_log.trans (h1.trans hlog_le_D)
    have hlogD_rpow_half : (Real.log D) ^ (-(1 / 2 : ℝ)) = ((Real.log D) ^ (1 / 2 : ℝ))⁻¹ :=
      Real.rpow_neg hlogD_pos.le (1 / 2 : ℝ)
    -- Term 1: `mehlerLipConst * τ * Δ * b⁻⁵ / θ ≤ mehlerLipConst * quantileWidthConst * 8^6 * (log D)^(-1/2)`
    have hT1 : mehlerLipConst lam * τ i * (quantileWidthConst hl * D ^ (-(2 / 3 : ℝ))) *
        ((b i) ^ 5)⁻¹ / θ ≤
        mehlerLipConst lam * quantileWidthConst hl * 8 ^ 6 * (Real.log D) ^ (-(1 / 2 : ℝ)) := by
      have hpow5 : ((b i) ^ 5)⁻¹ ≤ (8 * Real.log D * L) ^ 5 := by
        rw [← inv_pow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr hbi.le) hinvb 5
      have hprod : τ i * ((b i) ^ 5)⁻¹ * θ⁻¹ ≤ 8 ^ 6 * (Real.log D) ^ 6 * L ^ 6 := by
        calc τ i * ((b i) ^ 5)⁻¹ * θ⁻¹
            ≤ (8 * Real.log D) * (8 * Real.log D * L) ^ 5 * L := by
              have h1 := mul_le_mul hτ_hi hpow5 (by positivity) (by positivity)
              exact mul_le_mul h1 hinvθ (by positivity) (by positivity)
          _ = 8 ^ 6 * (Real.log D) ^ 6 * L ^ 6 := by ring
      have hD_pow : (Real.log D) ^ 6 * L ^ 6 * D ^ (-(2 / 3 : ℝ)) ≤ (Real.log D) ^ (-(1 / 2 : ℝ)) := by
        have h1 : (Real.log D) ^ 6 * L ^ 6 ≤ D ^ (12 / 36 : ℝ) := by
          have ha : (Real.log D) ^ 6 ≤ (D ^ (1 / 36 : ℝ)) ^ 6 := pow_le_pow_left₀ hlogD_pos.le hlog_le_D 6
          have hb : L ^ 6 ≤ (D ^ (1 / 36 : ℝ)) ^ 6 := pow_le_pow_left₀ hL_pos.le hL_le_D 6
          have hc : (D ^ (1 / 36 : ℝ)) ^ 6 * (D ^ (1 / 36 : ℝ)) ^ 6 = D ^ (12 / 36 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le, ← Real.rpow_add hD_pos]
            congr 1; norm_num
          calc (Real.log D) ^ 6 * L ^ 6
              ≤ (D ^ (1 / 36 : ℝ)) ^ 6 * (D ^ (1 / 36 : ℝ)) ^ 6 := mul_le_mul ha hb (by positivity) (by positivity)
            _ = D ^ (12 / 36 : ℝ) := hc
        have h2 : D ^ (12 / 36 : ℝ) * D ^ (-(2 / 3 : ℝ)) = D ^ (-(1 / 3 : ℝ)) := by
          rw [← Real.rpow_add hD_pos]; congr 1; norm_num
        have h3 : D ^ (-(1 / 3 : ℝ)) ≤ (Real.log D) ^ (-(1 / 2 : ℝ)) := by
          have h4 : (Real.log D) ^ (1 / 2 : ℝ) ≤ D ^ (1 / 3 : ℝ) := by
            calc (Real.log D) ^ (1 / 2 : ℝ) ≤ (D ^ (1 / 36 : ℝ)) ^ (1 / 2 : ℝ) :=
                  Real.rpow_le_rpow hlogD_pos.le hlog_le_D (by norm_num)
              _ = D ^ (1 / 72 : ℝ) := by rw [← Real.rpow_mul hD_pos.le]; congr 1; norm_num
              _ ≤ D ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]) (by norm_num)
          rw [Real.rpow_neg hD_pos.le, Real.rpow_neg hlogD_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hlogD_pos _) h4
        calc (Real.log D) ^ 6 * L ^ 6 * D ^ (-(2 / 3 : ℝ))
            ≤ D ^ (12 / 36 : ℝ) * D ^ (-(2 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hD_pos.le _)
          _ = D ^ (-(1 / 3 : ℝ)) := h2
          _ ≤ (Real.log D) ^ (-(1 / 2 : ℝ)) := h3
      have hC_nn : 0 ≤ mehlerLipConst lam * quantileWidthConst hl := by
        have := mehlerLipConst_pos hl; have := quantileWidthConst_pos hl; positivity
      calc mehlerLipConst lam * τ i * (quantileWidthConst hl * D ^ (-(2 / 3 : ℝ))) *
              ((b i) ^ 5)⁻¹ / θ
          = (mehlerLipConst lam * quantileWidthConst hl) *
              (τ i * ((b i) ^ 5)⁻¹ * θ⁻¹) * D ^ (-(2 / 3 : ℝ)) := by ring
        _ ≤ (mehlerLipConst lam * quantileWidthConst hl) *
              (8 ^ 6 * (Real.log D) ^ 6 * L ^ 6) * D ^ (-(2 / 3 : ℝ)) := by
              have := mul_le_mul_of_nonneg_left hprod hC_nn
              exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hD_pos.le _)
        _ = (mehlerLipConst lam * quantileWidthConst hl * 8 ^ 6) *
              ((Real.log D) ^ 6 * L ^ 6 * D ^ (-(2 / 3 : ℝ))) := by ring
        _ ≤ (mehlerLipConst lam * quantileWidthConst hl * 8 ^ 6) * (Real.log D) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hD_pow (by positivity)
    -- Term 2: `(32 * mehlerTimeConst * θ⁻³ / τ) / θ ≤ (32 * mehlerTimeConst / 4) * (log D)^(-1/2)`
    have hT2 : (32 * mehlerTimeConst lam * (θ ^ 3)⁻¹ / τ i) / θ ≤
        (32 * mehlerTimeConst lam / 4) * (Real.log D) ^ (-(1 / 2 : ℝ)) := by
      have hpow4 : (θ ^ 3)⁻¹ / θ = θ⁻¹ ^ 4 := by field_simp [hθ_pos.ne']
      have hL4 : L ^ 4 ≤ (Real.log D) ^ (1 / 2 : ℝ) := by
        calc L ^ 4 ≤ ((Real.log D) ^ (1 / 12 : ℝ)) ^ 4 := pow_le_pow_left₀ hL_pos.le hL_le_log 4
          _ = (Real.log D) ^ (1 / 3 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hlogD_pos.le]; congr 1; norm_num
          _ ≤ (Real.log D) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogD_ge1 (by norm_num)
      have hmain : θ⁻¹ ^ 4 / τ i ≤ (1 / 4) * (Real.log D) ^ (-(1 / 2 : ℝ)) := by
        have h1 : θ⁻¹ ^ 4 ≤ (Real.log D) ^ (1 / 2 : ℝ) :=
          (pow_le_pow_left₀ (inv_nonneg.mpr hθ_pos.le) hinvθ 4).trans hL4
        calc θ⁻¹ ^ 4 / τ i
            ≤ (Real.log D) ^ (1 / 2 : ℝ) / (4 * Real.log D) :=
              div_le_div₀ (by positivity) h1 (by positivity) hτ_lo
          _ = (1 / 4) * ((Real.log D) ^ (1 / 2 : ℝ) * (Real.log D) ^ (-(1 : ℝ))) := by
              rw [Real.rpow_neg_one]; ring
          _ = (1 / 4) * (Real.log D) ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_add hlogD_pos]; congr 2; norm_num
      have hC_nn : 0 ≤ 32 * mehlerTimeConst lam := by have := mehlerTimeConst_pos hl; positivity
      calc (32 * mehlerTimeConst lam * (θ ^ 3)⁻¹ / τ i) / θ
          = (32 * mehlerTimeConst lam) * ((θ ^ 3)⁻¹ / θ / τ i) := by ring
        _ = (32 * mehlerTimeConst lam) * (θ⁻¹ ^ 4 / τ i) := by rw [hpow4]
        _ ≤ (32 * mehlerTimeConst lam) * ((1 / 4) * (Real.log D) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hmain hC_nn
        _ = (32 * mehlerTimeConst lam / 4) * (Real.log D) ^ (-(1 / 2 : ℝ)) := by ring
    -- Term 3: `(D * exp(-τ)) / θ ≤ 1 * (log D)^(-1/2)`
    have hT3 : D * Real.exp (-τ i) / θ ≤ 1 * (Real.log D) ^ (-(1 / 2 : ℝ)) := by
      have hexp : Real.exp (-τ i) ≤ D ^ (-(4 : ℝ)) := by
        rw [hτi]; unfold slowScheduleTau
        have h1 : Real.exp (-(4 * Real.log (D + Real.exp 1))) = (D + Real.exp 1) ^ (-(4 : ℝ)) := by
          rw [Real.rpow_def_of_pos (by positivity : 0 < D + Real.exp 1)]; congr 1; ring
        rw [h1, Real.rpow_neg (by positivity), Real.rpow_neg hD_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hD_pos _)
          (Real.rpow_le_rpow hD_pos.le (by linarith [Real.exp_pos 1]) (by norm_num))
      have hD_prod : D * D ^ (-(4 : ℝ)) * L ≤ D ^ (-(1 : ℝ)) := by
        have h1 : D * D ^ (-(4 : ℝ)) = D ^ (-(3 : ℝ)) := by
          calc D * D ^ (-(4 : ℝ)) = D ^ (1 : ℝ) * D ^ (-(4 : ℝ)) := by rw [Real.rpow_one]
            _ = D ^ (-(3 : ℝ)) := by rw [← Real.rpow_add hD_pos]; congr 1; norm_num
        rw [h1]
        calc D ^ (-(3 : ℝ)) * L
            ≤ D ^ (-(3 : ℝ)) * D ^ (1 / 36 : ℝ) := mul_le_mul_of_nonneg_left hL_le_D (by positivity)
          _ = D ^ (-(107 / 36 : ℝ)) := by rw [← Real.rpow_add hD_pos]; congr 1; norm_num
          _ ≤ D ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le
              (by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]) (by norm_num)
      have hD_inv : D ^ (-(1 : ℝ)) ≤ (Real.log D) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hD_pos.le, Real.rpow_one, Real.rpow_neg hlogD_pos.le]
        refine inv_anti₀ (Real.rpow_pos_of_pos hlogD_pos _) ?_
        calc (Real.log D) ^ (1 / 2 : ℝ) ≤ (Real.log D) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hlogD_ge1 (by norm_num)
          _ = Real.log D := Real.rpow_one _
          _ ≤ D := le_trans (Real.log_le_sub_one_of_pos hD_pos) (by linarith)
      calc D * Real.exp (-τ i) / θ
          = D * Real.exp (-τ i) * θ⁻¹ := div_eq_mul_inv _ _
        _ ≤ D * D ^ (-(4 : ℝ)) * L := by
            have h1 := mul_le_mul_of_nonneg_left hexp hD_pos.le
            exact mul_le_mul h1 hinvθ (by positivity) (by positivity)
        _ ≤ D ^ (-(1 : ℝ)) := hD_prod
        _ ≤ (Real.log D) ^ (-(1 / 2 : ℝ)) := hD_inv
        _ = 1 * (Real.log D) ^ (-(1 / 2 : ℝ)) := (one_mul _).symm
    -- Term 4: `(2 C_up + C_deriv) * b⁻³ * exp(-τ/8) / θ ≤ (2 C_up + C_deriv) * 8^3 * (log D)^(-1/2)`
    have hT4 : (2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * ((b i) ^ 3)⁻¹ *
        Real.exp (-τ i / 8) / θ ≤
        (2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * 8 ^ 3 * (Real.log D) ^ (-(1 / 2 : ℝ)) := by
      have hexp : Real.exp (-τ i / 8) ≤ D ^ (-(1 / 2 : ℝ)) := by
        rw [hτi]; unfold slowScheduleTau
        have h1 : Real.exp (-(4 * Real.log (D + Real.exp 1)) / 8) =
            (D + Real.exp 1) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_def_of_pos (by positivity : 0 < D + Real.exp 1)]; congr 1; ring
        rw [h1, Real.rpow_neg (by positivity), Real.rpow_neg hD_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hD_pos _)
          (Real.rpow_le_rpow hD_pos.le (by linarith [Real.exp_pos 1]) (by norm_num))
      have hpow3 : ((b i) ^ 3)⁻¹ ≤ (8 * Real.log D * L) ^ 3 := by
        rw [← inv_pow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr hbi.le) hinvb 3
      have hprod : ((b i) ^ 3)⁻¹ * θ⁻¹ ≤ 8 ^ 3 * (Real.log D) ^ 3 * L ^ 4 := by
        calc ((b i) ^ 3)⁻¹ * θ⁻¹
            ≤ (8 * Real.log D * L) ^ 3 * L :=
              mul_le_mul hpow3 hinvθ (inv_nonneg.mpr hθ_pos.le) (by positivity)
          _ = 8 ^ 3 * (Real.log D) ^ 3 * L ^ 4 := by ring
      have hD_pow : (Real.log D) ^ 3 * L ^ 4 * D ^ (-(1 / 2 : ℝ)) ≤ (Real.log D) ^ (-(1 / 2 : ℝ)) := by
        have h1 : (Real.log D) ^ 3 * L ^ 4 ≤ D ^ (7 / 36 : ℝ) := by
          have ha : (Real.log D) ^ 3 ≤ (D ^ (1 / 36 : ℝ)) ^ 3 := pow_le_pow_left₀ hlogD_pos.le hlog_le_D 3
          have hb : L ^ 4 ≤ (D ^ (1 / 36 : ℝ)) ^ 4 := pow_le_pow_left₀ hL_pos.le hL_le_D 4
          have hc : (D ^ (1 / 36 : ℝ)) ^ 3 * (D ^ (1 / 36 : ℝ)) ^ 4 = D ^ (7 / 36 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le,
              ← Real.rpow_mul hD_pos.le, ← Real.rpow_add hD_pos]
            congr 1; norm_num
          calc (Real.log D) ^ 3 * L ^ 4
              ≤ (D ^ (1 / 36 : ℝ)) ^ 3 * (D ^ (1 / 36 : ℝ)) ^ 4 := mul_le_mul ha hb (by positivity) (by positivity)
            _ = D ^ (7 / 36 : ℝ) := hc
        have h2 : D ^ (7 / 36 : ℝ) * D ^ (-(1 / 2 : ℝ)) = D ^ (-(11 / 36 : ℝ)) := by
          rw [← Real.rpow_add hD_pos]; congr 1; norm_num
        have h3 : D ^ (-(11 / 36 : ℝ)) ≤ (Real.log D) ^ (-(1 / 2 : ℝ)) := by
          have h4 : (Real.log D) ^ (1 / 2 : ℝ) ≤ D ^ (11 / 36 : ℝ) := by
            calc (Real.log D) ^ (1 / 2 : ℝ) ≤ (D ^ (1 / 36 : ℝ)) ^ (1 / 2 : ℝ) :=
                  Real.rpow_le_rpow hlogD_pos.le hlog_le_D (by norm_num)
              _ = D ^ (1 / 72 : ℝ) := by rw [← Real.rpow_mul hD_pos.le]; congr 1; norm_num
              _ ≤ D ^ (11 / 36 : ℝ) := Real.rpow_le_rpow_of_exponent_le
                  (by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]) (by norm_num)
          rw [Real.rpow_neg hD_pos.le, Real.rpow_neg hlogD_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hlogD_pos _) h4
        calc (Real.log D) ^ 3 * L ^ 4 * D ^ (-(1 / 2 : ℝ))
            ≤ D ^ (7 / 36 : ℝ) * D ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hD_pos.le _)
          _ = D ^ (-(11 / 36 : ℝ)) := h2
          _ ≤ (Real.log D) ^ (-(1 / 2 : ℝ)) := h3
      have hC_nn : 0 ≤ 2 * mehlerUpperConst lam + mehlerTimeDerivConst lam := by
        have := mehlerUpperConst_pos hl; have := mehlerTimeDerivConst_pos hl; positivity
      calc (2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * ((b i) ^ 3)⁻¹ *
              Real.exp (-τ i / 8) / θ
          = (2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) *
              (((b i) ^ 3)⁻¹ * θ⁻¹) * Real.exp (-τ i / 8) := by ring
        _ ≤ (2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) *
              (8 ^ 3 * (Real.log D) ^ 3 * L ^ 4) * D ^ (-(1 / 2 : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hprod hC_nn
            exact mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
        _ = (2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * 8 ^ 3 *
              ((Real.log D) ^ 3 * L ^ 4 * D ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ (2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * 8 ^ 3 *
              (Real.log D) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hD_pow (by positivity)
    -- Combine all four terms and divide by `c'`
    unfold transitionCompareError
    have hsplit : (mehlerLipConst lam * τ i * (quantileWidthConst hl * D ^ (-(2 / 3 : ℝ))) *
          ((b i) ^ 5)⁻¹ +
        32 * mehlerTimeConst lam * (θ ^ 3)⁻¹ / τ i +
        D * Real.exp (-τ i) +
        (2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * ((b i) ^ 3)⁻¹ *
          Real.exp (-τ i / 8)) / (c' * θ) =
        (mehlerLipConst lam * τ i * (quantileWidthConst hl * D ^ (-(2 / 3 : ℝ))) *
          ((b i) ^ 5)⁻¹ / θ +
         (32 * mehlerTimeConst lam * (θ ^ 3)⁻¹ / τ i) / θ +
         D * Real.exp (-τ i) / θ +
         (2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * ((b i) ^ 3)⁻¹ *
          Real.exp (-τ i / 8) / θ) / c' := by
      field_simp [hc'.ne', hθ_pos.ne']
    rw [hsplit]
    have hnum_le :
        mehlerLipConst lam * τ i * (quantileWidthConst hl * D ^ (-(2 / 3 : ℝ))) * ((b i) ^ 5)⁻¹ / θ +
          (32 * mehlerTimeConst lam * (θ ^ 3)⁻¹ / τ i) / θ +
          D * Real.exp (-τ i) / θ +
          (2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * ((b i) ^ 3)⁻¹ *
            Real.exp (-τ i / 8) / θ ≤
        mehlerLipConst lam * quantileWidthConst hl * 8 ^ 6 * (Real.log D) ^ (-(1 / 2 : ℝ)) +
          (32 * mehlerTimeConst lam / 4) * (Real.log D) ^ (-(1 / 2 : ℝ)) +
          1 * (Real.log D) ^ (-(1 / 2 : ℝ)) +
          (2 * mehlerUpperConst lam + mehlerTimeDerivConst lam) * 8 ^ 3 *
            (Real.log D) ^ (-(1 / 2 : ℝ)) := by
      linarith only [hT1, hT2, hT3, hT4]
    have hsum := div_le_div_of_nonneg_right hnum_le hc'.le
    calc _ ≤ _ := hsum
      _ = C_tot * (Real.log D) ^ (-(1 / 2 : ℝ)) := by dsimp [C_tot]; ring

end ReturnBNativeTransition

end SixBirdsBH.Replica.Gravitational.WallFactory
