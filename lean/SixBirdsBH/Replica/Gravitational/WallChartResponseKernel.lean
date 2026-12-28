import SixBirdsBH.Replica.Gravitational.WallChartAdmissionProb
import SixBirdsBH.Replica.Gravitational.WallChartWhitening
import SixBirdsBH.Replica.Gravitational.WallChartNativeChart

/-!
# M4B.3 Response Kernel Infrastructure: Exact Pair Cancellation, Poisson-Mehler Derivative Lift, Uniform `H^s` Smoothing, and Physical Four-Cycle Derivatives

Supplies the four structural response ingredients consumed by `WallChartResponse.lean`:
1. **Section 1 (Exact Finite-Model Pair Cancellation & Frozen-Diagonal Preservation):**
   proves `C_{2,finite}(u,v) = 1` on `Joint.Core` with exact block masses (`chartBlocks_masses`)
   and frozen diagonal blocks (`u = v`, zero auxiliary Gaussian), together with exact count-dependent
   NC model pair cancellation `C_{2,model,π,[ξ]}(u, v) = 1` and repeated-middle pair cactus identity
   `π_u π_v π_w C_2(u,v) C_2(v,w) = π_u π_v π_w`.
2. **Section 2 (Poisson-Mehler Spectral Multiplier Derivative Lift & Separate `E_slow`/`E_fast` Budgets):**
   proves the closed-form Poisson-Mehler identity `∑' m, Poi_τ(m) e^{-m b n} = exp(τ (e^{-b n} - 1))`,
   the typical-count (`m ≥ τ/2`) smooth derivative bound
   `(1 + n)^r |∑' m, Poi_τ(m) e^{-m b n} - e^{-θ n}| ≤ C_r θ^{-r} / τ + 3 (1 + n)^r e^{-τ/8}`,
   its `k`-fold product lift, and convergence of strictly separated `slowErrorBudget` (zero `h, K, D/n_*`
   factors on `ε_total` and `τ^{-1}`, using `expandedSelectedEpsilonTotal_eventually_eq`) and
   `fastErrorBudget`.
3. **Section 3 (Uniform-in-`h` `q`-Hermite Multiplication Operator `H^s` Bound, Mehler `H^{-37} → H^s`
   Smoothing, Coarsening Excess `H^s` Bound, Rank-1 Schur Contraction, and Even-Cactus Parity):**
   proves `‖M_{e_k}‖_{H^s → H^s} ≤ 2 B_q (1 + k)^{s+2}` uniformly in `h`, lifts `L^1` / `H^{-37}`
   old-cell discrepancies through `P_θ` to `H^s → H^s` with cost `C_s θ^{-R}` (zero `h, K, D/n_*`
   factors), bounds the eq. (14a) coarsening excess via `coarsening_pythagorean_excess`, proves
   `|∑_{u,v} π_u π_v M_{uv}| ≤ ‖schurMulCLM M‖`, and proves that every even `RootedCactus 6`
   separates positions `0` and `3` into distinct Kreweras blocks.
4. **Section 4 (Physical Four-Cycle Observables, Exact Edge Decomposition, Exact `ξ = 0` Derivative,
   and Neumann `H^s` Inverse Perturbation):**
   defines `cellFourCycleObs` and `rawFourCycleObs`, proves the exact 16-term degree-`≤ 12` edge
   decomposition of `chartBlocks`, proves the exact Fréchet derivative at `ξ = 0` on
   `goodAdmitted ∧ chartEventE` (and `0` off it), and proves `neumann_hs_inverse` upgrading
   `NativeChartBounds.hhs_inv` (`≤ 2 I_s`) to `‖DF_D(0)^{-1}‖_{H^s → H^s} ≤ 4 I_s`.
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

/-! ### Section 1: Exact Finite-Model Pair Cancellation and Frozen-Diagonal Preservation -/

section ExactPairCancellation

/-- Finite chart normalizer `N_uv = (1 + projCurve_uv)^{-1/2}` on any block matrix `(Q, Z)`. -/
def finiteNormalizer {C : Type*} [DecidableEq C]
    (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (D : ℝ) (Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) : ℝ :=
  (Real.sqrt (1 + projCurve E D Q Z u v))⁻¹

/-- Finite normalized pair covariance `C_{2,finite}(u, v) = N_uv^2 * (1 + projCurve_uv)`. -/
def finiteC2Pair {C : Type*} [DecidableEq C]
    (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (D : ℝ) (Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) : ℝ :=
  (finiteNormalizer E D Q Z u v) ^ 2 * (1 + projCurve E D Q Z u v)

/-- **Exact Finite-Chart Pair Cancellation & Frozen-Diagonal Preservation (M4B.3 §5 Step B):**
for every `Joint.Core Q D M` and every block tangent `Z`:
1. `projCurve u v = measGamma u v - ‖measA u v‖^2 ≥ 0`;
2. `finiteC2Pair u v = 1` identically on all `(u, v)`;
3. every block mass of `chartBlocks E D Q Z` equals `prescribedMass E D u v` verbatim;
4. every diagonal block `u = v` is identically frozen (`projTang = 0`, `projCurve = 0`,
   `chartBlocks u u = Q u u`, zero auxiliary Gaussian). -/
theorem finite_chart_exact_pair_cancellation {C : Type*} [Fintype C] [DecidableEq C]
    (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    {D M : ℝ} {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Joint.Core Q D M)
    (Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) :
    (∀ u v : C,
      projCurve E D Q Z u v = measGamma E D Z Z u v - ‖measA E D Q Z u v‖ ^ 2 ∧
      0 ≤ projCurve E D Q Z u v ∧
      finiteC2Pair E D Q Z u v = 1) ∧
    (∀ (u : C) (_ : E u) (v : C),
      Joint.mass (Joint.rows (chartBlocks E D Q Z) u v) = prescribedMass E D u v) ∧
    (∀ u : C,
      projCurve E D Q Z u u = 0 ∧
      Joint.rows (projTang E D Q Z) u u = 0 ∧
      Joint.rows (chartBlocks E D Q Z) u u = Joint.rows Q u u) := by
  refine ⟨fun u v => ?_, fun u eu v => ?_, fun u => ?_⟩
  · have hnn : 0 ≤ projCurve E D Q Z u v := projCurve_nonneg E D Q Z u v
    have hpos : 0 < 1 + projCurve E D Q Z u v := by linarith
    refine ⟨projCurve_eq_measGamma_sub_normSq E hQ Z u v, hnn, ?_⟩
    unfold finiteC2Pair finiteNormalizer
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · simpa [prescribedMass] using chartBlocks_masses E hQ Z u eu v
  · have hpc0 : projCurve E D Q Z u u = 0 := by simp [projCurve]
    have hpt0 : Joint.rows (projTang E D Q Z) u u = 0 := by
      ext i j; simp [Joint.rows, projTang]
    refine ⟨hpc0, hpt0, ?_⟩
    ext i j
    simp only [Joint.rows, Matrix.submatrix_apply, chartBlocks, schurMul, Matrix.of_apply,
      Matrix.add_apply, hpc0, add_zero, Real.sqrt_one, inv_one, Complex.ofReal_one, one_mul]
    have hptij : projTang E D Q Z ⟨u, i⟩ ⟨u, j⟩ = 0 := by simp [projTang]
    rw [hptij, add_zero]

/-- Exact nonnegative projected quadratic in the count-dependent conditional NC model `(nCell, m)`. -/
def modelProjCurve {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) {h : ℕ} (ξ : HeadIdx4 h → ℂ)
    (u v : Fin J₀ × Fin J) : ℝ :=
  max 0 ((modelGammaMat hl (D := D) hJ nCell m ξ u v).re - ‖modelAMat hl (D := D) hJ nCell m ξ u v‖ ^ 2)

/-- Exact count-dependent conditional NC model normalizer `(1 + modelProjCurve)^{-1/2}`. -/
def modelNormalizer {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) {h : ℕ} (ξ : HeadIdx4 h → ℂ)
    (u v : Fin J₀ × Fin J) : ℝ :=
  (Real.sqrt (1 + modelProjCurve hl (D := D) hJ nCell m ξ u v))⁻¹

/-- Exact count-dependent conditional NC model pair covariance `C_{2,model,π,[ξ]}(u, v)`. -/
def modelC2Pair {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) {h : ℕ} (ξ : HeadIdx4 h → ℂ)
    (u v : Fin J₀ × Fin J) : ℝ :=
  (modelNormalizer hl (D := D) hJ nCell m ξ u v) ^ 2 *
    (1 + modelProjCurve hl (D := D) hJ nCell m ξ u v)

/-- **Exact Conditional NC Model Pair Cancellation (`C_{2,model,π,[ξ]}(u, v) = 1`, eq. (10)):**
holds identically for every profile `ξ` and every table `nCell`, together with the exact
repeated-middle pair cactus identity `π_u π_v π_w C_2(u, v) C_2(v, w) = π_u π_v π_w` (summing to `1`
for any probability table `π`). -/
theorem model_exact_pair_cancellation {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) {h : ℕ} (ξ : HeadIdx4 h → ℂ) :
    (∀ u v : Fin J₀ × Fin J, modelC2Pair hl (D := D) hJ nCell m ξ u v = 1) ∧
    (∀ (wt : Fin J₀ × Fin J → ℝ) (u v w : Fin J₀ × Fin J),
      wt u * wt v * wt w * modelC2Pair hl (D := D) hJ nCell m ξ u v *
        modelC2Pair hl (D := D) hJ nCell m ξ v w = wt u * wt v * wt w) ∧
    (∀ wt : Fin J₀ × Fin J → ℝ, (∑ u, wt u) = 1 →
      ∑ u, ∑ v, ∑ w, wt u * wt v * wt w * modelC2Pair hl (D := D) hJ nCell m ξ u v *
        modelC2Pair hl (D := D) hJ nCell m ξ v w = 1) := by
  have h1 : ∀ u v : Fin J₀ × Fin J, modelC2Pair hl (D := D) hJ nCell m ξ u v = 1 := fun u v => by
    have hnn : 0 ≤ modelProjCurve hl (D := D) hJ nCell m ξ u v := le_max_left _ _
    have hpos : 0 < 1 + modelProjCurve hl (D := D) hJ nCell m ξ u v := by linarith
    unfold modelC2Pair modelNormalizer
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  refine ⟨h1, fun wt u v w => by rw [h1 u v, h1 v w, mul_one, mul_one], fun wt hsum => ?_⟩
  simp_rw [h1, mul_one]
  calc ∑ u, ∑ v, ∑ w, wt u * wt v * wt w
      = ∑ u, ∑ v, wt u * wt v :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum, hsum, mul_one]
    _ = ∑ u, wt u :=
        Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum, hsum, mul_one]
    _ = 1 := hsum

end ExactPairCancellation

/-! ### Section 2: Poisson-Mehler Spectral Multiplier Derivative Lift and Separate `E_slow`/`E_fast` Budgets -/

section PoissonMehlerLift

private theorem resp_summable_poissonWeight_mul_nat (τ : ℝ) :
    Summable (fun m : ℕ => poissonWeight τ m * (m : ℝ)) := by
  have hs : Summable (fun m : ℕ => Real.exp (-τ) * (τ * (τ ^ m / (m.factorial : ℝ)))) :=
    ((Real.summable_pow_div_factorial τ).mul_left τ).mul_left (Real.exp (-τ))
  rw [← summable_nat_add_iff 1]
  refine hs.congr fun m => ?_
  unfold poissonWeight
  rw [pow_succ', Nat.factorial_succ]
  push_cast
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm]

private theorem resp_tsum_poissonWeight_mul_nat (τ : ℝ) :
    (∑' m : ℕ, poissonWeight τ m * (m : ℝ)) = τ := by
  rw [(resp_summable_poissonWeight_mul_nat τ).tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  have hrew : (fun m : ℕ => poissonWeight τ (m + 1) * ((m + 1 : ℕ) : ℝ)) =
      fun m => τ * poissonWeight τ m := by
    funext m
    unfold poissonWeight
    rw [pow_succ', Nat.factorial_succ]
    push_cast
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm]
  rw [hrew, tsum_mul_left, poissonWeight_tsum, mul_one]

private theorem resp_summable_poissonWeight_mul_sq (τ : ℝ) :
    Summable (fun m : ℕ => poissonWeight τ m * ((m : ℝ) ^ 2)) := by
  have hs1 := resp_summable_poissonWeight_mul_nat τ
  have hs2 : Summable (fun m : ℕ => τ ^ 2 * poissonWeight τ m) :=
    (poissonWeight_summable τ).mul_left _
  have hshift : Summable (fun m : ℕ => poissonWeight τ (m + 2) * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) := by
    refine hs2.congr fun m => ?_
    unfold poissonWeight
    rw [pow_succ', pow_succ', Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h1, h2]; ring
  have hff : Summable (fun m : ℕ => poissonWeight τ m * ((m : ℝ) * ((m : ℝ) - 1))) := by
    rw [← summable_nat_add_iff 2]
    refine hshift.congr fun m => ?_; push_cast; ring
  exact (hff.add hs1).congr fun m => by ring

private theorem resp_tsum_poissonWeight_mul_sub_sq (τ : ℝ) :
    (∑' m : ℕ, poissonWeight τ m * ((m : ℝ) - τ) ^ 2) = τ := by
  have hs0 := poissonWeight_summable τ
  have hs1 := resp_summable_poissonWeight_mul_nat τ
  have hs2 := resp_summable_poissonWeight_mul_sq τ
  have hff_sum : (∑' m : ℕ, poissonWeight τ m * ((m : ℝ) * ((m : ℝ) - 1))) = τ ^ 2 := by
    have hff : Summable (fun m : ℕ => poissonWeight τ m * ((m : ℝ) * ((m : ℝ) - 1))) :=
      (hs2.sub hs1).congr fun m => by ring
    rw [hff.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    have hff1 : Summable (fun m : ℕ => poissonWeight τ (m + 1) * (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1))) :=
      (summable_nat_add_iff 1).mpr hff
    rw [hff1.tsum_eq_zero_add]
    simp only [zero_add, Nat.cast_one, _root_.sub_self, mul_zero, zero_add]
    have hrew : (fun m : ℕ => poissonWeight τ (m + 2) *
        (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1))) =
        fun m => τ ^ 2 * poissonWeight τ m := by
      funext m
      unfold poissonWeight
      rw [pow_succ', pow_succ', Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h1, h2]; ring
    rw [hrew, tsum_mul_left, poissonWeight_tsum, mul_one]
  have hsq_sum : (∑' m : ℕ, poissonWeight τ m * ((m : ℝ) ^ 2)) = τ ^ 2 + τ := by
    have hff : Summable (fun m : ℕ => poissonWeight τ m * ((m : ℝ) * ((m : ℝ) - 1))) :=
      (hs2.sub hs1).congr fun m => by ring
    have hadd := hff.tsum_add hs1
    have hcongr : (fun m : ℕ => poissonWeight τ m * ((m : ℝ) * ((m : ℝ) - 1)) + poissonWeight τ m * (m : ℝ)) =
        fun m => poissonWeight τ m * ((m : ℝ) ^ 2) := by funext m; ring
    rw [hcongr] at hadd
    rw [hadd, hff_sum, resp_tsum_poissonWeight_mul_nat]
  have hrew : (fun m : ℕ => poissonWeight τ m * ((m : ℝ) - τ) ^ 2) =
      fun m => (poissonWeight τ m * ((m : ℝ) ^ 2) - (2 * τ) * (poissonWeight τ m * (m : ℝ))) +
        τ ^ 2 * poissonWeight τ m := by funext m; ring
  rw [hrew]
  have hsub := hs2.sub (hs1.mul_left (2 * τ))
  rw [hsub.tsum_add (hs0.mul_left (τ ^ 2)), hs2.tsum_sub (hs1.mul_left (2 * τ)),
    tsum_mul_left, tsum_mul_left, hsq_sum, resp_tsum_poissonWeight_mul_nat, poissonWeight_tsum]
  ring

/-- Poisson-mixed spectral multiplier `∑' m, Poi_τ(m) * exp(-m * b * n)` for the `n`-th
`q`-Hermite eigenmode. -/
def poissonMehlerEigen (τ b : ℝ) (n : ℕ) : ℝ :=
  ∑' m : ℕ, poissonWeight τ m * Real.exp (-(m : ℝ) * b * (n : ℝ))

/-- Exact closed-form Poisson-Mehler spectral multiplier identity:
`∑' m, Poi_τ(m) * exp(-m * b * n) = exp(τ * (exp(-b * n) - 1))`. -/
theorem poisson_mehler_eigen_identity (τ b : ℝ) (n : ℕ) :
    poissonMehlerEigen τ b n = Real.exp (τ * (Real.exp (-b * (n : ℝ)) - 1)) := by
  unfold poissonMehlerEigen poissonWeight
  have hrew : (fun m : ℕ => Real.exp (-τ) * (τ ^ m / (m.factorial : ℝ)) * Real.exp (-(m : ℝ) * b * (n : ℝ))) =
      fun m => Real.exp (-τ) * ((τ * Real.exp (-b * (n : ℝ))) ^ m / (m.factorial : ℝ)) := by
    funext m
    rw [mul_pow, ← Real.exp_nat_mul]
    have hexp : (m : ℝ) * (-b * (n : ℝ)) = -(m : ℝ) * b * (n : ℝ) := by ring
    rw [hexp]; ring
  have hexp_tsum : (∑' m : ℕ, (τ * Real.exp (-b * (n : ℝ))) ^ m / (m.factorial : ℝ)) =
      Real.exp (τ * Real.exp (-b * (n : ℝ))) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hrew, tsum_mul_left, hexp_tsum, ← Real.exp_add]
  congr 1; ring

/-- Elementary 2nd-order exponential remainder bound for ALL `x ∈ ℝ`:
`|exp(-x) - 1 + x| ≤ (1/2) * x^2 * max 1 (exp (-x))`. -/
private theorem abs_exp_neg_sub_one_add_le (x : ℝ) :
    |Real.exp (-x) - 1 + x| ≤ (1 / 2 : ℝ) * x ^ 2 * max 1 (Real.exp (-x)) := by
  have hnonneg : 0 ≤ Real.exp (-x) - 1 + x := by linarith [Real.add_one_le_exp (-x)]
  rw [abs_of_nonneg hnonneg]
  by_cases hx : 0 ≤ x
  · -- `x ≥ 0`: `exp(-x) - 1 + x ≤ x^2 / 2`, and `max 1 (exp(-x)) = 1`
    have hmax : max 1 (Real.exp (-x)) = 1 :=
      max_eq_left (Real.exp_le_one_iff.mpr (by linarith))
    rw [hmax, mul_one]
    let g (t : ℝ) : ℝ := t ^ 2 / 2 - (Real.exp (-t) - 1 + t)
    have hdg : ∀ t : ℝ, HasDerivAt g (t + Real.exp (-t) - 1) t := fun t => by
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
        simpa using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have h3 : HasDerivAt (fun u : ℝ => Real.exp (-u) - 1 + u) (-Real.exp (-t) + 1) t :=
        (h2.sub_const 1).add (hasDerivAt_id t)
      have hsub := h1.sub h3
      convert hsub using 1
      ring
    have hmono : Monotone g := monotone_of_deriv_nonneg (fun t => (hdg t).differentiableAt) fun t => by
      rw [(hdg t).deriv]; linarith [Real.add_one_le_exp (-t)]
    have hg0 : g 0 = 0 := by simp [g]
    have hgx : 0 ≤ g x := hg0 ▸ hmono hx
    dsimp only [g] at hgx; linarith
  · -- `x < 0`: set `y = -x > 0`; `exp(y) - 1 - y ≤ (y^2 / 2) * exp(y)`
    push_neg at hx
    let y := -x
    have hy : 0 < y := by dsimp only [y]; linarith
    have hmax : max 1 (Real.exp y) = Real.exp y := max_eq_right (Real.one_le_exp hy.le)
    have hxy : -x = y := rfl
    have hsq : x ^ 2 = y ^ 2 := by dsimp only [y]; ring
    rw [hxy, hsq, hmax]
    have hrew_lhs : Real.exp y - 1 + x = Real.exp y - 1 - y := by dsimp only [y]; ring
    rw [hrew_lhs]
    let f (t : ℝ) : ℝ := (1 / 2 : ℝ) * t ^ 2 * Real.exp t - (Real.exp t - 1 - t)
    let f1 (t : ℝ) : ℝ := ((1 / 2 : ℝ) * t ^ 2 + t - 1) * Real.exp t + 1
    have hdf : ∀ t : ℝ, HasDerivAt f (f1 t) t := fun t => by
      have h1 : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * u ^ 2 * Real.exp u)
          (t * Real.exp t + (1 / 2 : ℝ) * t ^ 2 * Real.exp t) t := by
        have hp : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * u ^ 2) t t := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))
        exact hp.mul (Real.hasDerivAt_exp t)
      have h2 : HasDerivAt (fun u : ℝ => Real.exp u - 1 - u) (Real.exp t - 1) t :=
        ((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)
      convert h1.sub h2 using 1; dsimp only [f1]; ring
    have hdf1 : ∀ t : ℝ, HasDerivAt f1 (((1 / 2 : ℝ) * t ^ 2 + 2 * t) * Real.exp t) t := fun t => by
      have hp : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * u ^ 2 + u - 1) (t + 1) t := by
        have ha : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * u ^ 2) t t := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))
        exact (ha.add (hasDerivAt_id t)).sub_const 1
      convert (hp.mul (Real.hasDerivAt_exp t)).add_const 1 using 1; ring
    have hf1_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f1 t := fun t ht => by
      have hm1 : MonotoneOn f1 (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => (hdf1 u).continuousAt.continuousWithinAt)
          (fun u _ => (hdf1 u).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [interior_Ici] at hu
            rw [(hdf1 u).deriv]
            have hu0 : 0 ≤ u := le_of_lt hu
            positivity)
      have h0 : f1 0 = 0 := by simp [f1]
      exact h0 ▸ hm1 (Set.left_mem_Ici) ht ht
    have hm : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hdf u).continuousAt.continuousWithinAt)
        (fun u _ => (hdf u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Ici] at hu
          rw [(hdf u).deriv]
          exact hf1_nn u (le_of_lt hu))
    have hf0 : f 0 = 0 := by simp [f]
    have hfy : 0 ≤ f y := hf0 ▸ hm Set.left_mem_Ici hy.le hy.le
    dsimp only [f] at hfy; linarith

/-- Elementary power-times-exponential ceiling: `x^k * exp(-α * x) ≤ k! * α^{-k}` for `x ≥ 0, α > 0`. -/
theorem pow_mul_exp_neg_le {x α : ℝ} (hx : 0 ≤ x) (hα : 0 < α) (k : ℕ) :
    x ^ k * Real.exp (-α * x) ≤ (k.factorial : ℝ) * α⁻¹ ^ k := by
  have h1 : (α * x) ^ k / (k.factorial : ℝ) ≤ Real.exp (α * x) :=
    Real.pow_div_factorial_le_exp (α * x) (mul_nonneg hα.le hx) k
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hexp : 0 < Real.exp (α * x) := Real.exp_pos _
  have h2 : α ^ k * x ^ k ≤ (k.factorial : ℝ) * Real.exp (α * x) := by
    rw [mul_pow] at h1
    exact ((div_le_iff₀ hfac).mp h1).trans_eq (mul_comm _ _)
  have h3 : x ^ k * Real.exp (-α * x) * α ^ k ≤ (k.factorial : ℝ) := by
    calc x ^ k * Real.exp (-α * x) * α ^ k
        = (α ^ k * x ^ k) * Real.exp (-α * x) := by ring
      _ ≤ ((k.factorial : ℝ) * Real.exp (α * x)) * Real.exp (-α * x) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = (k.factorial : ℝ) * (Real.exp (α * x) * Real.exp (-(α * x))) := by
          rw [show -α * x = -(α * x) by ring]; ring
      _ = (k.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  calc x ^ k * Real.exp (-α * x)
      = (x ^ k * Real.exp (-α * x) * α ^ k) * α⁻¹ ^ k := by
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hα.ne', one_pow, mul_one]
    _ ≤ (k.factorial : ℝ) * α⁻¹ ^ k := mul_le_mul_of_nonneg_right h3 (by positivity)

/-- **Poisson-Mehler Spectral Multiplier Bound on the Typical-Count Region `m ≥ τ/2` (M4B.3 §5 Step D):**
for every `τ ≥ 1`, `b > 0` with `θ = τ * b`, and every mode `n : ℕ`:
`|poissonMehlerEigen τ b n - exp(-θ * n)| ≤ (1/2) * n^2 * exp(-(θ/2) * n) * (θ^2 / τ) + 3 * exp(-τ / 8)`. -/
theorem poisson_mehler_eigen_sub_le {τ b : ℝ} (hτ : 1 ≤ τ) (hb : 0 < b) (n : ℕ) :
    let θ := τ * b
    |poissonMehlerEigen τ b n - Real.exp (-θ * (n : ℝ))| ≤
      (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * Real.exp (-(θ / 2) * (n : ℝ))) * (θ ^ 2 / τ) +
        3 * Real.exp (-τ / 8) := by
  intro θ
  have hτ0 : 0 ≤ τ := by linarith
  have hτpos : 0 < τ := by linarith
  have hθpos : 0 < θ := mul_pos hτpos hb
  -- Rewrite the difference as a single Poisson sum using `∑' m, Poi_τ(m) = 1` and `∑' m, Poi_τ(m) * (m b - θ) = 0`!
  let δ (m : ℕ) : ℝ :=
    Real.exp (-(m : ℝ) * b * (n : ℝ)) - Real.exp (-θ * (n : ℝ)) +
      (n : ℝ) * ((m : ℝ) * b - θ) * Real.exp (-θ * (n : ℝ))
  have hs_e : Summable (fun m : ℕ => poissonWeight τ m * Real.exp (-(m : ℝ) * b * (n : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (poissonWeight_nonneg hτ0 m) (Real.exp_pos _).le)
      (fun m => mul_le_of_le_one_right (poissonWeight_nonneg hτ0 m) (Real.exp_le_one_iff.mpr (by
        have : 0 ≤ (m : ℝ) * b * (n : ℝ) := by positivity
        linarith))) (poissonWeight_summable τ)
  have hs_c : Summable (fun m : ℕ => poissonWeight τ m * Real.exp (-θ * (n : ℝ))) :=
    (poissonWeight_summable τ).mul_right _
  have hs_lin : Summable (fun m : ℕ => poissonWeight τ m * ((n : ℝ) * ((m : ℝ) * b - θ) * Real.exp (-θ * (n : ℝ)))) := by
    have h1 := (resp_summable_poissonWeight_mul_nat τ).mul_right (b * (n : ℝ) * Real.exp (-θ * (n : ℝ)))
    have h2 := (poissonWeight_summable τ).mul_right (θ * (n : ℝ) * Real.exp (-θ * (n : ℝ)))
    exact (h1.sub h2).congr fun m => by ring
  have htsum_lin : (∑' m : ℕ, poissonWeight τ m * ((n : ℝ) * ((m : ℝ) * b - θ) * Real.exp (-θ * (n : ℝ)))) = 0 := by
    have hrew : (fun m : ℕ => poissonWeight τ m * ((n : ℝ) * ((m : ℝ) * b - θ) * Real.exp (-θ * (n : ℝ)))) =
        fun m => (poissonWeight τ m * (m : ℝ)) * (b * (n : ℝ) * Real.exp (-θ * (n : ℝ))) -
          poissonWeight τ m * (θ * (n : ℝ) * Real.exp (-θ * (n : ℝ))) := by funext m; ring
    rw [hrew,
      ((resp_summable_poissonWeight_mul_nat τ).mul_right _).tsum_sub ((poissonWeight_summable τ).mul_right _),
      tsum_mul_right, tsum_mul_right, resp_tsum_poissonWeight_mul_nat, poissonWeight_tsum]
    dsimp only [θ]; ring
  have hdiff_eq : poissonMehlerEigen τ b n - Real.exp (-θ * (n : ℝ)) =
      ∑' m : ℕ, poissonWeight τ m * δ m := by
    have hrew : (fun m : ℕ => poissonWeight τ m * δ m) =
        fun m => (poissonWeight τ m * Real.exp (-(m : ℝ) * b * (n : ℝ)) -
            poissonWeight τ m * Real.exp (-θ * (n : ℝ))) +
          poissonWeight τ m * ((n : ℝ) * ((m : ℝ) * b - θ) * Real.exp (-θ * (n : ℝ))) := by
      funext m; dsimp only [δ]; ring
    rw [hrew, (hs_e.sub hs_c).tsum_add hs_lin, hs_e.tsum_sub hs_c, tsum_mul_right,
      poissonWeight_tsum, one_mul, htsum_lin, add_zero]
    rfl
  -- Pointwise majorant splitting `m < τ/2` vs `m ≥ τ/2`!
  let M (m : ℕ) : ℝ :=
    (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * Real.exp (-(θ / 2) * (n : ℝ))) * b ^ 2 * (poissonWeight τ m * ((m : ℝ) - τ) ^ 2) +
      (if (m : ℝ) < τ / 2 then 3 * poissonWeight τ m else 0)
  have hbound : ∀ m : ℕ, |poissonWeight τ m * δ m| ≤ M m := fun m => by
    rw [abs_mul, abs_of_nonneg (poissonWeight_nonneg hτ0 m)]
    by_cases hm : (m : ℝ) < τ / 2
    · -- Low-count region `m < τ/2`: `|δ m| ≤ 3`
      have hδ3 : |δ m| ≤ 3 := by
        have he1 : |Real.exp (-(m : ℝ) * b * (n : ℝ))| ≤ 1 := by
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (by
            have : 0 ≤ (m : ℝ) * b * (n : ℝ) := by positivity
            linarith [show -(m : ℝ) * b * (n : ℝ) = -((m : ℝ) * b * (n : ℝ)) by ring])
        have he2 : |Real.exp (-θ * (n : ℝ))| ≤ 1 := by
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (by
            have : 0 ≤ θ * (n : ℝ) := by positivity
            linarith [show -θ * (n : ℝ) = -(θ * (n : ℝ)) by ring])
        have hmb_le : |(m : ℝ) * b - θ| ≤ θ := by
          rw [abs_le]
          have h1 : (m : ℝ) * b ≤ θ := by
            dsimp only [θ]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
          have h2 : 0 ≤ (m : ℝ) * b := by positivity
          constructor <;> linarith
        have hnθ_le : (n : ℝ) * θ * Real.exp (-θ * (n : ℝ)) ≤ 1 := by
          have h := pow_mul_exp_neg_le (x := (n : ℝ)) (α := θ) (Nat.cast_nonneg n) hθpos 1
          simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at h
          calc (n : ℝ) * θ * Real.exp (-θ * (n : ℝ))
              = ((n : ℝ) * Real.exp (-θ * (n : ℝ))) * θ := by ring
            _ ≤ θ⁻¹ * θ := mul_le_mul_of_nonneg_right h hθpos.le
            _ = 1 := inv_mul_cancel₀ hθpos.ne'
        have hlin : |(n : ℝ) * ((m : ℝ) * b - θ) * Real.exp (-θ * (n : ℝ))| ≤ 1 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos (Real.exp_pos _)]
          calc (n : ℝ) * |(m : ℝ) * b - θ| * Real.exp (-θ * (n : ℝ))
              ≤ (n : ℝ) * θ * Real.exp (-θ * (n : ℝ)) := by gcongr
            _ ≤ 1 := hnθ_le
        dsimp only [δ]
        calc |Real.exp (-(m : ℝ) * b * (n : ℝ)) - Real.exp (-θ * (n : ℝ)) +
              (n : ℝ) * ((m : ℝ) * b - θ) * Real.exp (-θ * (n : ℝ))|
            ≤ |Real.exp (-(m : ℝ) * b * (n : ℝ)) - Real.exp (-θ * (n : ℝ))| +
                |(n : ℝ) * ((m : ℝ) * b - θ) * Real.exp (-θ * (n : ℝ))| := abs_add_le _ _
          _ ≤ (|Real.exp (-(m : ℝ) * b * (n : ℝ))| + |Real.exp (-θ * (n : ℝ))|) + 1 :=
                add_le_add (abs_sub _ _) hlin
          _ ≤ 1 + 1 + 1 := by linarith
          _ = 3 := by norm_num
      dsimp only [M]
      rw [if_pos hm]
      have hterm1_nn : 0 ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * Real.exp (-(θ / 2) * (n : ℝ))) * b ^ 2 *
          (poissonWeight τ m * ((m : ℝ) - τ) ^ 2) :=
        mul_nonneg (by positivity) (mul_nonneg (poissonWeight_nonneg hτ0 m) (sq_nonneg _))
      nlinarith [poissonWeight_nonneg hτ0 m]
    · -- Typical-count region `m ≥ τ/2`: 2nd-order Taylor remainder with `exp(-(θ/2) * n)`!
      push_neg at hm
      have hmb_ge : θ / 2 ≤ (m : ℝ) * b := by dsimp only [θ]; nlinarith
      let x : ℝ := ((m : ℝ) * b - θ) * (n : ℝ)
      have hδ_eq : δ m = Real.exp (-θ * (n : ℝ)) * (Real.exp (-x) - 1 + x) := by
        dsimp only [δ, x]
        have h1 : Real.exp (-θ * (n : ℝ)) * (Real.exp (-(((m : ℝ) * b - θ) * (n : ℝ))) - 1 + ((m : ℝ) * b - θ) * (n : ℝ)) =
            Real.exp (-θ * (n : ℝ)) * Real.exp (-(((m : ℝ) * b - θ) * (n : ℝ))) - Real.exp (-θ * (n : ℝ)) +
              Real.exp (-θ * (n : ℝ)) * (((m : ℝ) * b - θ) * (n : ℝ)) := by ring
        rw [h1, ← Real.exp_add]
        have he : -θ * (n : ℝ) + -(((m : ℝ) * b - θ) * (n : ℝ)) = -(m : ℝ) * b * (n : ℝ) := by ring
        rw [he]; ring
      have hmax_le : Real.exp (-θ * (n : ℝ)) * max 1 (Real.exp (-x)) ≤ Real.exp (-(θ / 2) * (n : ℝ)) := by
        rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← Real.exp_add]
        have he : -θ * (n : ℝ) + -x = -(m : ℝ) * b * (n : ℝ) := by dsimp only [x]; ring
        rw [he]
        refine max_le (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
          (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
      have hδ_le : |δ m| ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * Real.exp (-(θ / 2) * (n : ℝ))) * b ^ 2 * ((m : ℝ) - τ) ^ 2 := by
        rw [hδ_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-θ * (n : ℝ)) * |Real.exp (-x) - 1 + x|
            ≤ Real.exp (-θ * (n : ℝ)) * ((1 / 2 : ℝ) * x ^ 2 * max 1 (Real.exp (-x))) :=
              mul_le_mul_of_nonneg_left (abs_exp_neg_sub_one_add_le x) (Real.exp_pos _).le
          _ = (1 / 2 : ℝ) * x ^ 2 * (Real.exp (-θ * (n : ℝ)) * max 1 (Real.exp (-x))) := by ring
          _ ≤ (1 / 2 : ℝ) * x ^ 2 * Real.exp (-(θ / 2) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hmax_le (by positivity)
          _ = (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * Real.exp (-(θ / 2) * (n : ℝ))) * b ^ 2 * ((m : ℝ) - τ) ^ 2 := by
              dsimp only [x, θ]; ring
      dsimp only [M]
      rw [if_neg (not_lt.mpr hm), add_zero]
      calc poissonWeight τ m * |δ m|
          ≤ poissonWeight τ m * ((1 / 2 : ℝ) * ((n : ℝ) ^ 2 * Real.exp (-(θ / 2) * (n : ℝ))) * b ^ 2 * ((m : ℝ) - τ) ^ 2) :=
            mul_le_mul_of_nonneg_left hδ_le (poissonWeight_nonneg hτ0 m)
        _ = (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * Real.exp (-(θ / 2) * (n : ℝ))) * b ^ 2 * (poissonWeight τ m * ((m : ℝ) - τ) ^ 2) := by ring
  -- Sum the majorant `M`:
  have hs_M1 : Summable (fun m : ℕ =>
      (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * Real.exp (-(θ / 2) * (n : ℝ))) * b ^ 2 * (poissonWeight τ m * ((m : ℝ) - τ) ^ 2)) := by
    have h1 : Summable (fun m : ℕ => poissonWeight τ m * ((m : ℝ) - τ) ^ 2) := by
      have := ((resp_summable_poissonWeight_mul_sq τ).sub ((resp_summable_poissonWeight_mul_nat τ).mul_left (2 * τ))).add
        ((poissonWeight_summable τ).mul_left (τ ^ 2))
      exact this.congr fun m => by ring
    exact h1.mul_left _
  have hs_M2 : Summable (fun m : ℕ => if (m : ℝ) < τ / 2 then 3 * poissonWeight τ m else 0) :=
    ((poissonWeight_summable τ).mul_left 3).of_nonneg_of_le
      (fun m => by split_ifs; exact mul_nonneg (by norm_num) (poissonWeight_nonneg hτ0 m); exact le_rfl)
      (fun m => by split_ifs; exact le_rfl; exact mul_nonneg (by norm_num) (poissonWeight_nonneg hτ0 m))
  have hs_M : Summable M := hs_M1.add hs_M2
  have hs_abs : Summable (fun m : ℕ => ‖poissonWeight τ m * δ m‖) :=
    hs_M.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => by simpa [Real.norm_eq_abs] using hbound m)
  rw [hdiff_eq]
  have htri : |∑' m : ℕ, poissonWeight τ m * δ m| ≤ ∑' m : ℕ, M m := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hs_abs).trans
      (Summable.tsum_le_tsum (fun m => by simpa [Real.norm_eq_abs] using hbound m) hs_abs hs_M)
  refine htri.trans ?_
  dsimp only [M]
  rw [hs_M1.tsum_add hs_M2, tsum_mul_left, resp_tsum_poissonWeight_mul_sub_sq]
  have htail : (∑' m : ℕ, if (m : ℝ) < τ / 2 then 3 * poissonWeight τ m else 0) ≤ 3 * Real.exp (-τ / 8) := by
    have hrew : (fun m : ℕ => if (m : ℝ) < τ / 2 then 3 * poissonWeight τ m else 0) =
        fun m : ℕ => 3 * (if (m : ℝ) < τ / 2 then poissonWeight τ m else 0) := by
      funext m; split_ifs <;> ring
    rw [hrew, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (poisson_lower_tail_le hτ0) (by norm_num)
  have hvar : (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * Real.exp (-(θ / 2) * (n : ℝ))) * b ^ 2 * τ =
      (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * Real.exp (-(θ / 2) * (n : ℝ))) * (θ ^ 2 / τ) := by
    dsimp only [θ]; field_simp [hτpos.ne']
  linarith

/-- **Smooth-Derivative Poisson-Mehler Spectral Multiplier Bound (M4B.3 §5 Step D):**
for EVERY smoothness order `r : ℕ`, there is an explicit constant `C_r` such that for ALL `τ ≥ 1`,
`b > 0` (`θ = τ * b ≤ 1`) and ALL modes `n : ℕ`:
`((n : ℝ) + 1)^r * |poissonMehlerEigen τ b n - exp(-θ * n)| ≤ C_r * (θ^{-r} / τ) + 3 * ((n : ℝ) + 1)^r * exp(-τ / 8)`. -/
theorem poisson_mehler_eigen_deriv_bound (r : ℕ) {τ b : ℝ} (hτ : 1 ≤ τ) (hb : 0 < b) (hθ1 : τ * b ≤ 1) (n : ℕ) :
    let θ := τ * b
    ((n : ℝ) + 1) ^ r * |poissonMehlerEigen τ b n - Real.exp (-θ * (n : ℝ))| ≤
      (2 ^ (2 * r + 1) * (((r + 2).factorial : ℝ) + 2)) * (θ⁻¹ ^ r / τ) +
        3 * ((n : ℝ) + 1) ^ r * Real.exp (-τ / 8) := by
  intro θ
  have hθpos : 0 < θ := mul_pos (by linarith) hb
  have hbase := poisson_mehler_eigen_sub_le hτ hb n
  have hmul := mul_le_mul_of_nonneg_left hbase (pow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) r)
  refine hmul.trans ?_
  rw [mul_add]
  refine add_le_add ?_ (by ring_nf; rfl)
  -- Bound `((n + 1)^r * n^2) * exp(-(θ/2) * n) * (θ^2 / τ)`!
  have hn1_le : ((n : ℝ) + 1) ^ r ≤ 2 ^ r * ((n : ℝ) ^ r + 1) := by
    rcases le_or_gt (n : ℝ) 1 with hn1 | hn1
    · calc ((n : ℝ) + 1) ^ r ≤ (1 + 1 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) (by linarith) r
        _ = 2 ^ r * 1 := by ring
        _ ≤ 2 ^ r * ((n : ℝ) ^ r + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) r]) (by positivity)
    · calc ((n : ℝ) + 1) ^ r ≤ (2 * (n : ℝ)) ^ r := pow_le_pow_left₀ (by positivity) (by linarith) r
        _ = 2 ^ r * (n : ℝ) ^ r := mul_pow _ _ _
        _ ≤ 2 ^ r * ((n : ℝ) ^ r + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have htermA : (n : ℝ) ^ (r + 2) * Real.exp (-(θ / 2) * (n : ℝ)) ≤
      ((r + 2).factorial : ℝ) * (θ / 2)⁻¹ ^ (r + 2) :=
    pow_mul_exp_neg_le (Nat.cast_nonneg n) (half_pos hθpos) (r + 2)
  have htermB : (n : ℝ) ^ 2 * Real.exp (-(θ / 2) * (n : ℝ)) ≤ 2 * (θ / 2)⁻¹ ^ 2 := by
    simpa [Nat.factorial] using pow_mul_exp_neg_le (Nat.cast_nonneg n) (half_pos hθpos) 2
  have hθinv_ge1 : 1 ≤ θ⁻¹ := one_le_inv₀ hθpos |>.mpr hθ1
  have h2inv_le : (θ / 2)⁻¹ ^ 2 ≤ (θ / 2)⁻¹ ^ (r + 2) := by
    have hge1 : 1 ≤ (θ / 2)⁻¹ := by
      rw [inv_div]
      exact (one_le_div hθpos).mpr (by linarith)
    exact pow_le_pow_right₀ hge1 (by omega)
  have hpow_comb : ((n : ℝ) + 1) ^ r * ((n : ℝ) ^ 2 * Real.exp (-(θ / 2) * (n : ℝ))) ≤
      2 ^ r * (((r + 2).factorial : ℝ) + 2) * (θ / 2)⁻¹ ^ (r + 2) := by
    have h1 : ((n : ℝ) ^ r + 1) * ((n : ℝ) ^ 2 * Real.exp (-(θ / 2) * (n : ℝ))) =
        (n : ℝ) ^ (r + 2) * Real.exp (-(θ / 2) * (n : ℝ)) + (n : ℝ) ^ 2 * Real.exp (-(θ / 2) * (n : ℝ)) := by
      rw [pow_add]; ring
    calc ((n : ℝ) + 1) ^ r * ((n : ℝ) ^ 2 * Real.exp (-(θ / 2) * (n : ℝ)))
        ≤ (2 ^ r * ((n : ℝ) ^ r + 1)) * ((n : ℝ) ^ 2 * Real.exp (-(θ / 2) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hn1_le (by positivity)
      _ = 2 ^ r * ((n : ℝ) ^ (r + 2) * Real.exp (-(θ / 2) * (n : ℝ)) +
            (n : ℝ) ^ 2 * Real.exp (-(θ / 2) * (n : ℝ))) := by rw [mul_assoc, h1]
      _ ≤ 2 ^ r * (((r + 2).factorial : ℝ) * (θ / 2)⁻¹ ^ (r + 2) + 2 * (θ / 2)⁻¹ ^ (r + 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add htermA
            (htermB.trans (mul_le_mul_of_nonneg_left h2inv_le (by norm_num)))) (by positivity)
      _ = 2 ^ r * (((r + 2).factorial : ℝ) + 2) * (θ / 2)⁻¹ ^ (r + 2) := by ring
  have hcancel : (θ / 2)⁻¹ ^ (r + 2) * θ ^ 2 = 2 ^ (r + 2) * θ⁻¹ ^ r := by
    rw [inv_div, div_pow, pow_add, inv_pow]
    field_simp [hθpos.ne']
    rw [← pow_add, add_comm]
  calc ((n : ℝ) + 1) ^ r * ((1 / 2 : ℝ) * ((n : ℝ) ^ 2 * Real.exp (-(θ / 2) * (n : ℝ))) * (θ ^ 2 / τ))
      = (1 / 2 : ℝ) * (((n : ℝ) + 1) ^ r * ((n : ℝ) ^ 2 * Real.exp (-(θ / 2) * (n : ℝ)))) * (θ ^ 2 / τ) := by ring
    _ ≤ (1 / 2 : ℝ) * (2 ^ r * (((r + 2).factorial : ℝ) + 2) * (θ / 2)⁻¹ ^ (r + 2)) * (θ ^ 2 / τ) := by gcongr
    _ = (1 / 2 : ℝ) * 2 ^ r * (((r + 2).factorial : ℝ) + 2) * ((θ / 2)⁻¹ ^ (r + 2) * θ ^ 2) / τ := by ring
    _ = (1 / 2 : ℝ) * 2 ^ r * (((r + 2).factorial : ℝ) + 2) * (2 ^ (r + 2) * θ⁻¹ ^ r) / τ := by rw [hcancel]
    _ = (2 ^ (2 * r + 1) * (((r + 2).factorial : ℝ) + 2)) * (θ⁻¹ ^ r / τ) := by
        have h2p : (1 / 2 : ℝ) * 2 ^ r * 2 ^ (r + 2) = 2 ^ (2 * r + 1) := by
          have : (2 : ℝ) ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
          rw [this, ← mul_assoc, show (1 / 2 : ℝ) * 2 ^ r * 2 = 2 ^ r by ring, ← pow_add]
          congr 1; omega
        linear_combination ((((r + 2).factorial : ℝ) + 2) * θ⁻¹ ^ r / τ) * h2p

/-- Exact `k`-fold product telescope for `poissonMehlerEigen` vs `exp(-θ * n)`:
since both `0 ≤ poissonMehlerEigen τ b n ≤ 1` and `0 ≤ exp(-θ * n) ≤ 1`, the `k`-fold product
difference is bounded by the sum of single-coordinate differences. -/
theorem poisson_mehler_k_product_diff_le {τ b : ℝ} (hτ : 1 ≤ τ) (hb : 0 < b) (hθ1 : τ * b ≤ 1)
    {k : ℕ} (ns : Fin k → ℕ) (r : ℕ) :
    let θ := τ * b
    (∏ j : Fin k, ((ns j : ℝ) + 1) ^ r) *
      |∏ j : Fin k, poissonMehlerEigen τ b (ns j) - ∏ j : Fin k, Real.exp (-θ * (ns j : ℝ))| ≤
      ∑ j : Fin k,
        (∏ l ∈ Finset.univ.erase j, ((ns l : ℝ) + 1) ^ r) *
          ((2 ^ (2 * r + 1) * (((r + 2).factorial : ℝ) + 2)) * (θ⁻¹ ^ r / τ) +
            3 * ((ns j : ℝ) + 1) ^ r * Real.exp (-τ / 8)) := by
  intro θ
  have hτ0 : 0 ≤ τ := by linarith
  have hθ0 : 0 ≤ θ := mul_nonneg hτ0 hb.le
  have hpe_bd : ∀ n : ℕ, |poissonMehlerEigen τ b n| ≤ 1 := fun n => by
    rw [poisson_mehler_eigen_identity, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hτ0 ?_)
    linarith [Real.exp_le_one_iff.mpr (show -b * (n : ℝ) ≤ 0 by nlinarith [Nat.cast_nonneg (α := ℝ) n])]
  have hex_bd : ∀ n : ℕ, |Real.exp (-θ * (n : ℝ))| ≤ 1 := fun n => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  -- Telescoping bound `|∏ a_j - ∏ b_j| ≤ ∑ |a_j - b_j|` for `|a_j|, |b_j| ≤ 1`!
  have htele : ∀ (S : Finset (Fin k)) (a b' : Fin k → ℝ),
      (∀ j ∈ S, |a j| ≤ 1) → (∀ j ∈ S, |b' j| ≤ 1) →
      |∏ j ∈ S, a j - ∏ j ∈ S, b' j| ≤ ∑ j ∈ S, |a j - b' j| := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _ _ _ _; simp
    | @insert x s hx ih =>
      intro a b' ha hb'
      rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
      have hsplit : a x * ∏ j ∈ s, a j - b' x * ∏ j ∈ s, b' j =
          (a x - b' x) * ∏ j ∈ s, a j + b' x * (∏ j ∈ s, a j - ∏ j ∈ s, b' j) := by ring
      rw [hsplit]
      have hpa : |∏ j ∈ s, a j| ≤ 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one (fun j _ => abs_nonneg _) (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      calc |(a x - b' x) * ∏ j ∈ s, a j + b' x * (∏ j ∈ s, a j - ∏ j ∈ s, b' j)|
          ≤ |(a x - b' x) * ∏ j ∈ s, a j| + |b' x * (∏ j ∈ s, a j - ∏ j ∈ s, b' j)| := abs_add_le _ _
        _ = |a x - b' x| * |∏ j ∈ s, a j| + |b' x| * |∏ j ∈ s, a j - ∏ j ∈ s, b' j| := by
            rw [abs_mul, abs_mul]
        _ ≤ |a x - b' x| * 1 + 1 * ∑ j ∈ s, |a j - b' j| :=
            add_le_add (mul_le_mul_of_nonneg_left hpa (abs_nonneg _))
              (mul_le_mul (hb' x (Finset.mem_insert_self _ _))
                (ih a b' (fun j hj => ha j (Finset.mem_insert_of_mem hj))
                  (fun j hj => hb' j (Finset.mem_insert_of_mem hj)))
                (abs_nonneg _) zero_le_one)
        _ = |a x - b' x| + ∑ j ∈ s, |a j - b' j| := by ring
  have h1 := htele Finset.univ (fun j => poissonMehlerEigen τ b (ns j))
    (fun j => Real.exp (-θ * (ns j : ℝ))) (fun j _ => hpe_bd (ns j)) (fun j _ => hex_bd (ns j))
  calc (∏ j : Fin k, ((ns j : ℝ) + 1) ^ r) *
        |∏ j : Fin k, poissonMehlerEigen τ b (ns j) - ∏ j : Fin k, Real.exp (-θ * (ns j : ℝ))|
      ≤ (∏ j : Fin k, ((ns j : ℝ) + 1) ^ r) *
          ∑ j : Fin k, |poissonMehlerEigen τ b (ns j) - Real.exp (-θ * (ns j : ℝ))| :=
        mul_le_mul_of_nonneg_left h1 (Finset.prod_nonneg fun _ _ => by positivity)
    _ = ∑ j : Fin k, (∏ l ∈ Finset.univ.erase j, ((ns l : ℝ) + 1) ^ r) *
          (((ns j : ℝ) + 1) ^ r * |poissonMehlerEigen τ b (ns j) - Real.exp (-θ * (ns j : ℝ))|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ (fun l => ((ns l : ℝ) + 1) ^ r) (Finset.mem_univ j)]
        ring
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (poisson_mehler_eigen_deriv_bound r hτ hb hθ1 (ns j))
          (Finset.prod_nonneg fun _ _ => by positivity)

/-- **Strictly Separated Slow Error Budget `E_slow` (M4B.3 §5 Step D, Kill Criterion #6):**
`E_slow(i) = C_s * θ_i^{-R} * (expandedSelectedEpsilonTotal_i + τ_i^{-1})`.
Contains ZERO positive power of `h`, `K`, `J₀`, `J`, or `D/n_*`. -/
def slowErrorBudget {lam : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam)
    (C_s : ℝ) (R : ℕ) (i : ℕ) : ℝ :=
  C_s * (expandedSelectedTheta hl L i)⁻¹ ^ R *
    (expandedSelectedEpsilonTotal hl L i + (selectedTau L i)⁻¹)

/-- **Vanishing of `slowErrorBudget`:** for ANY fixed `C_s ≥ 0` and ANY fixed exponent `R : ℕ`,
`slowErrorBudget hl L C_s R i → 0`, with exact Q6 schedule compatibility
(`expandedSelectedEpsilonTotal_eventually_eq`, `expandedSelectedTheta_eventually_eq`). -/
theorem slowErrorBudget_tendsto_zero {lam : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam)
    {C_s : ℝ} (hCs : 0 ≤ C_s) (R : ℕ) :
    Tendsto (slowErrorBudget hl L C_s R) atTop (𝓝 0) := by
  have hD_top : Tendsto (fun i => (2 ^ L.N i : ℕ)) atTop atTop := by
    simpa [Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hD_top
  have hθ_pos_fn : ∀ i, 0 < selectedTheta hl L i := fun i =>
    slowScheduleTheta_pos (selectedEpsilonTotal_pos hl L i) _
  -- Part 1: `selectedTheta^{-R} * selectedEpsilonTotal → 0`
  have h1 : Tendsto (fun i => (selectedTheta hl L i)⁻¹ ^ R * selectedEpsilonTotal hl L i) atTop (𝓝 0) :=
    selectedEpsilonTotal_flat hl L R
  -- Part 2: `selectedTheta^{-R} * selectedTau^{-1} → 0`
  have h2 : Tendsto (fun i => (selectedTheta hl L i)⁻¹ ^ R * (selectedTau L i)⁻¹) atTop (𝓝 0) := by
    have hlog_top : Tendsto (fun i => Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp (hDr_top.atTop_add tendsto_const_nhds)
    have hll_div : Tendsto (fun i =>
        (Real.log (Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp (Real.exp 2)))) ^ R /
          (4 * Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp 1))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun x : ℝ => (Real.log x) ^ R / x) atTop (𝓝 0) := by
        rcases R with _ | r'
        · simpa [pow_zero, one_div] using tendsto_inv_atTop_zero
        · have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / ((r' + 1 : ℕ) + 1 : ℝ) by positivity)).tendsto_div_nhds_zero
          have hp : Tendsto (fun x : ℝ => (Real.log x / x ^ ((1 : ℝ) / ((r' + 1 : ℕ) + 1 : ℝ))) ^ (r' + 1)) atTop (𝓝 0) := by
            simpa [zero_pow (Nat.succ_ne_zero r')] using h.pow (r' + 1)
          refine squeeze_zero' ?_ ?_ hp
          · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
            exact div_nonneg (pow_nonneg (Real.log_nonneg hx) _) (by linarith)
          · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
            have hx0 : 0 < x := by linarith
            rw [div_pow, ← Real.rpow_mul_natCast hx0.le]
            refine div_le_div_of_nonneg_left (pow_nonneg (Real.log_nonneg hx) _) (Real.rpow_pos_of_pos hx0 _) ?_
            calc x ^ ((1 : ℝ) / ((r' + 1 : ℕ) + 1 : ℝ) * (r' + 1 : ℕ))
                ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by
                  have hpos : (0 : ℝ) < ((r' + 1 : ℕ) : ℝ) + 1 := by positivity
                  rw [div_mul_eq_mul_div, one_mul, div_le_one hpos]; linarith)
              _ = x := Real.rpow_one x
      have hcomp := (hsub.comp (Real.tendsto_log_atTop.comp
        (hDr_top.atTop_add (tendsto_const_nhds (x := Real.exp (Real.exp 2)))))).div_const 2
      rw [zero_div] at hcomp
      refine squeeze_zero' ?_ ?_ hcomp
      · filter_upwards [hDr_top.eventually (eventually_ge_atTop (1 : ℝ))] with i hi
        have h1' : 1 < ((2 ^ L.N i : ℕ) : ℝ) + Real.exp 1 := by linarith [Real.exp_pos 1]
        have h2' : Real.exp 1 < ((2 ^ L.N i : ℕ) : ℝ) + Real.exp (Real.exp 2) := by
          have := Real.exp_lt_exp.mpr (show (1 : ℝ) < Real.exp 2 by linarith [Real.add_one_le_exp (2 : ℝ)])
          linarith
        have hll0 : 0 ≤ Real.log (Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp (Real.exp 2))) :=
          Real.log_nonneg (by rw [← Real.log_exp 1]; exact (Real.log_lt_log (Real.exp_pos 1) h2').le)
        have hlp : 0 < Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp 1) := Real.log_pos h1'
        positivity
      · filter_upwards [hDr_top.eventually (eventually_ge_atTop (Real.exp (Real.exp 2)))] with i hi
        have hD0 : 0 < ((2 ^ L.N i : ℕ) : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hi
        have hle_sq : ((2 ^ L.N i : ℕ) : ℝ) + Real.exp (Real.exp 2) ≤ (((2 ^ L.N i : ℕ) : ℝ) + Real.exp 1) ^ 2 := by
          have hD2 : 2 ≤ ((2 ^ L.N i : ℕ) : ℝ) := by
            have := Real.add_one_le_exp (2 : ℝ)
            have := Real.add_one_le_exp (Real.exp 2)
            linarith
          nlinarith [Real.exp_pos 1]
        have hlog_le : Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp (Real.exp 2)) ≤
            2 * Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp 1) := by
          calc Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp (Real.exp 2))
              ≤ Real.log ((((2 ^ L.N i : ℕ) : ℝ) + Real.exp 1) ^ 2) := Real.log_le_log (by positivity) hle_sq
            _ = 2 * Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp 1) := by rw [Real.log_pow]; ring
        have hlog_pos : 0 < Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp (Real.exp 2)) :=
          Real.log_pos (by linarith [Real.add_one_le_exp (Real.exp 2), Real.exp_pos 2])
        have hnum_nn : 0 ≤ (Real.log (Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp (Real.exp 2)))) ^ R :=
          pow_nonneg (Real.log_nonneg (by
            have h1' : Real.exp 1 ≤ ((2 ^ L.N i : ℕ) : ℝ) + Real.exp (Real.exp 2) := by
              have := Real.exp_le_exp.mpr (show (1 : ℝ) ≤ Real.exp 2 by linarith [Real.add_one_le_exp (2 : ℝ)])
              linarith
            rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h1')) R
        dsimp only [Function.comp_apply]
        rw [div_div]
        refine div_le_div_of_nonneg_left hnum_nn (by positivity) (by linarith)
    refine squeeze_zero' (Eventually.of_forall fun i => by
        have := hθ_pos_fn i
        have : 0 < selectedTau L i := slowScheduleTau_pos _
        positivity) ?_ hll_div
    filter_upwards [hDr_top.eventually (eventually_ge_atTop (Real.exp (Real.exp 2)))] with i hi
    have hdim_eq : Quenched.dim (L.N i) = 2 ^ L.N i := by
      simpa [Quenched.dimension] using (rfl : Quenched.dim (L.N i) = Quenched.dim (L.N i))
    have hθ_lo : (Real.log (Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp (Real.exp 2))))⁻¹ ≤ selectedTheta hl L i := by
      unfold selectedTheta slowScheduleTheta
      rw [hdim_eq, one_div]; exact le_max_left _ _
    have hll_pos : 0 < Real.log (Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp (Real.exp 2))) := by
      have h1' : Real.exp 1 < ((2 ^ L.N i : ℕ) : ℝ) + Real.exp (Real.exp 2) := by
        have := Real.exp_lt_exp.mpr (show (1 : ℝ) < Real.exp 2 by linarith [Real.add_one_le_exp (2 : ℝ)])
        linarith
      exact Real.log_pos (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) h1')
    have hθinv : (selectedTheta hl L i)⁻¹ ≤ Real.log (Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp (Real.exp 2))) := by
      have := inv_anti₀ (inv_pos.mpr hll_pos) hθ_lo
      simpa using this
    have hτeq : selectedTau L i = 4 * Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp 1) := by
      unfold selectedTau slowScheduleTau Quenched.dim; simp
    rw [hτeq, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (hθ_pos_fn i).le) hθinv R)
      (by
        have hDnn : (0 : ℝ) ≤ ((2 ^ L.N i : ℕ) : ℝ) := Nat.cast_nonneg _
        have := Real.log_pos (show 1 < ((2 ^ L.N i : ℕ) : ℝ) + Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)])
        positivity)
  have hsum := ((h1.add h2).const_mul C_s)
  rw [add_zero, mul_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [expandedSelectedEpsilonTotal_eventually_eq hl L, expandedSelectedTheta_eventually_eq hl L] with i he hθ
  unfold slowErrorBudget
  rw [he, hθ]; ring

/-- **Strictly Separated Fast Error Budget `E_fast` (M4B.3 §5 Step D, Kill Criterion #6):**
`C_s * (h + 1)^P_h * (K * (D / n_*))^P_K * (n_0^{-1} + n_*^{-1} + e_D + D^{-1/8} + p_D^{1/4})`. -/
def fastErrorBudget (C_s : ℝ) (P_h P_K : ℕ) (h : ℕ) (D J₀ J : ℕ) (n_star e_D p_D : ℝ) : ℝ :=
  C_s * ((h : ℝ) + 1) ^ P_h * (((J₀ : ℝ) * (J : ℝ)) * ((D : ℝ) / n_star)) ^ P_K *
    (((D / J₀ : ℕ) : ℝ)⁻¹ + n_star⁻¹ + e_D + (D : ℝ) ^ (-(1 / 8 : ℝ)) + p_D ^ (1 / 4 : ℝ))

/-- **Vanishing of `fastErrorBudget`** for ANY sublogarithmic head schedule `h_i / log D_i → 0`,
ANY fixed exponents `P_h, P_K`, and ANY superpolynomially small bad-branch probability `p_D`. -/
theorem fastErrorBudget_tendsto_zero {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c)
    (L : ComplexLaboratory lam) (hSeq : ℕ → ℕ)
    (hsub : Tendsto (fun i => (hSeq i : ℝ) / Real.log (((2 ^ L.N i : ℕ) : ℝ))) atTop (𝓝 0))
    {C_s : ℝ} (hCs : 0 ≤ C_s) (P_h P_K : ℕ)
    {p_D : ℕ → ℝ} (hp_nn : ∀ i, 0 ≤ p_D i)
    (hp_sup : ∀ r : ℕ, Tendsto (fun i => (((2 ^ L.N i : ℕ) : ℝ) ^ r) * p_D i) atTop (𝓝 0)) :
    let D : ℕ → ℕ := fun i => 2 ^ L.N i
    let J₀ := effJ0 hl c L
    let J := effJ hl c L
    let c₀ := 1 - Real.exp (-mehlerLowerConst lam)
    let n_star := fun i => (c₀ / 4) * ((D i : ℝ) * effTheta hl c L i) / ((J₀ i : ℝ) * (J i : ℝ))
    let e_D := fun i => (2 * selectedMbar lam + 3) * ((J₀ i : ℝ) * (J i : ℝ)) * ((D i : ℝ) ^ (-(1 / 4 : ℝ)))
    Tendsto (fun i => fastErrorBudget C_s P_h P_K (hSeq i) (D i) (J₀ i) (J i) (n_star i) (e_D i) (p_D i))
      atTop (𝓝 0) := by
  intro D J₀ J c₀ n_star e_D
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  have hc₀ : 0 < c₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mehlerLowerConst_pos hl)))
  have hMbar_pos : 0 < selectedMbar lam := lt_of_lt_of_le zero_lt_one (selectedMbar_ge_one lam)
  -- For any `α > 0`, show `((hSeq i + 1)^P_h * (K * D / n_*)^P_K) * D^{-α} → 0`!
  -- First, bound `K_i = J₀ i * J i ≤ D_i^{1 / (64 * (P_K + 1))}` eventually (same log-log argument)!
  -- Even simpler: pick `ε := 1 / (64 * (P_K + 1))` and prove `K ≤ D^ε`, `θ^{-1} ≤ D^ε`, `(h + 1)^{P_h} ≤ D^{1/32}`!
  let δ : ℝ := 1 / (64 * ((P_K : ℝ) + 1))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hK_small : ∀ᶠ i in atTop, ((J₀ i : ℝ) * (J i : ℝ)) ≤ (D i : ℝ) ^ δ := by
    have hll_top : Tendsto (fun i => Real.log (Real.log (D i : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hDr_top)
    have hll_div : Tendsto (fun i => Real.log (Real.log (D i : ℝ)) / Real.log (D i : ℝ)) atTop (𝓝 0) := by
      have haux : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr'
          (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _; rw [Real.rpow_one])
      exact haux.comp (Real.tendsto_log_atTop.comp hDr_top)
    have hk_log : ∀ᶠ i in atTop,
        (1 : ℝ) ≤ (2 ^ selectedStage hl L i : ℕ) ∧ (2 ^ selectedStage hl L i : ℕ) ≤ Real.log (2 ^ L.N i) := by
      filter_upwards [prefixReady_eventually hl hc L] with i hp
      exact ⟨by exact_mod_cast Nat.succ_le_of_lt (Nat.two_pow_pos _), by simpa [Quenched.dimension] using hp.2.1.choose_spec.1⟩
    filter_upwards [eff_eq_selected_eventually hl hc L, hk_log,
      hDr_top.eventually (eventually_ge_atTop (Real.exp (Real.exp 2))),
      hll_top.eventually (eventually_ge_atTop (max 1 (48 * c / δ))),
      hll_div.eventually (Iio_mem_nhds (show (0 : ℝ) < δ / 8 by positivity)),
      (Real.tendsto_log_atTop.comp hDr_top).eventually (eventually_ge_atTop (8 * (c + 1) / δ))]
      with i heff hki hDbig hll_ge hll_small hlog_big
    have hD_gt1 : 1 < (D i : ℝ) := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (Real.exp 2), Real.exp_pos 2]) hDbig
    have hD_pos : 0 < (D i : ℝ) := lt_trans zero_lt_one hD_gt1
    have hlogD_pos : 0 < Real.log (D i : ℝ) := Real.log_pos hD_gt1
    have hy_ge1 : 1 ≤ Real.log (Real.log (D i : ℝ)) := (le_max_left _ _).trans hll_ge
    have hy_pos : 0 < Real.log (Real.log (D i : ℝ)) := lt_of_lt_of_le zero_lt_one hy_ge1
    have hy_gec : 48 * c / δ ≤ Real.log (Real.log (D i : ℝ)) := (le_max_right _ _).trans hll_ge
    have hJ0_pos : (0 : ℝ) < (J₀ i : ℝ) := Nat.cast_pos.mpr (effJ0_pos hl c L i)
    have hJ_pos : (0 : ℝ) < (J i : ℝ) := Nat.cast_pos.mpr (effJ_pos hl c L i)
    rw [Real.rpow_def_of_pos hD_pos]
    refine (Real.exp_log (mul_pos hJ0_pos hJ_pos)).symm.trans_le (Real.exp_le_exp.mpr ?_)
    have hD_cast : (2 : ℝ) ^ L.N i = (D i : ℝ) := by dsimp only [D]; push_cast; rfl
    have hJ_eq : (J i : ℝ) = (J₀ i : ℝ) * (2 : ℝ) ^ ⌈c * (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) / Real.log 2⌉₊ := by
      dsimp only [J, J₀]
      rw [heff.2.2.1, heff.2.1]; unfold slotsAt; push_cast; rw [hD_cast]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hJ_eq, Real.log_mul hJ0_pos.ne' (by positivity), Real.log_mul hJ0_pos.ne' (by positivity), Real.log_pow]
    have hlogJ0 : Real.log (J₀ i : ℝ) ≤ Real.log (Real.log (D i : ℝ)) :=
      Real.log_le_log hJ0_pos (by dsimp only [J₀]; rw [heff.2.1]; simpa [hD_cast] using hki.2)
    have hceil1 : (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) ≤
        12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ)) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hceil2 : (⌈c * (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) / Real.log 2⌉₊ : ℝ) * Real.log 2 ≤
        c * (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) + 1 := by
      have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ c * (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) / Real.log 2)).le hlog2_pos.le
      rw [add_mul, div_mul_cancel₀ _ hlog2_pos.ne', one_mul] at h; linarith
    have hc_term : c * (12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))) ≤ (δ / 4) * Real.log (D i : ℝ) := by
      rw [← mul_div_assoc, div_le_iff₀ hy_pos]
      have h1 : 48 * c ≤ δ * Real.log (Real.log (D i : ℝ)) :=
        ((div_le_iff₀ hδ_pos).mp hy_gec).trans_eq (mul_comm _ _)
      nlinarith [mul_le_mul_of_nonneg_right h1 hlogD_pos.le]
    have hll_term : Real.log (Real.log (D i : ℝ)) ≤ (δ / 8) * Real.log (D i : ℝ) :=
      ((div_lt_iff₀ hlogD_pos).mp hll_small).le
    have hconst_term : c + 1 ≤ (δ / 8) * Real.log (D i : ℝ) := by
      dsimp only [Function.comp_apply] at hlog_big
      have h1 : 8 * (c + 1) ≤ δ * Real.log (D i : ℝ) :=
        ((div_le_iff₀ hδ_pos).mp hlog_big).trans_eq (mul_comm _ _)
      linarith
    have hc_ceil : c * (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) ≤ (δ / 4) * Real.log (D i : ℝ) + c := by
      nlinarith [mul_le_mul_of_nonneg_left hceil1 hc.le]
    linarith
  have hθinv_small : ∀ᶠ i in atTop, (effTheta hl c L i)⁻¹ ≤ (D i : ℝ) ^ δ := by
    have haux : Tendsto (fun x : ℝ => Real.log (x + Real.exp (Real.exp 2)) / x ^ δ) atTop (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_atTop hδ_pos).tendsto_div_nhds_zero.comp
        (tendsto_id.atTop_add (tendsto_const_nhds (x := Real.exp (Real.exp 2))))
      have h2 : Tendsto (fun x : ℝ => ((x + Real.exp (Real.exp 2)) / x) ^ δ) atTop (𝓝 1) := by
        have ha : Tendsto (fun x : ℝ => (x + Real.exp (Real.exp 2)) / x) atTop (𝓝 1) := by
          have hb : Tendsto (fun x : ℝ => 1 + Real.exp (Real.exp 2) / x) atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
          rw [add_zero] at hb
          exact hb.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne'])
        simpa using (Real.continuousAt_rpow_const (1 : ℝ) δ (Or.inl one_ne_zero)).tendsto.comp ha
      have hm := h1.mul h2; rw [zero_mul] at hm
      refine hm.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        dsimp only [Function.comp_apply, id_eq]
        have hp : 0 < x + Real.exp (Real.exp 2) := by positivity
        rw [Real.div_rpow hp.le hx.le]
        field_simp [(Real.rpow_pos_of_pos hp _).ne', (Real.rpow_pos_of_pos hx _).ne'])
    filter_upwards [eff_eq_selected_eventually hl hc L,
      (haux.comp hDr_top).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      hDr_top.eventually (eventually_ge_atTop (Real.exp (Real.exp 2)))] with i heff hlt hDbig
    have hD0 : 0 < (D i : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hDbig
    have hlog_lt : Real.log ((D i : ℝ) + Real.exp (Real.exp 2)) < (D i : ℝ) ^ δ :=
      (div_lt_one (Real.rpow_pos_of_pos hD0 δ)).mp hlt
    have hll_le : Real.log (Real.log ((D i : ℝ) + Real.exp (Real.exp 2))) ≤ (D i : ℝ) ^ δ :=
      (Real.log_le_self (Real.log_nonneg (by linarith [Real.add_one_le_exp (Real.exp 2), Real.exp_pos 2]))).trans hlog_lt.le
    have hθ_lo : (Real.log (Real.log ((D i : ℝ) + Real.exp (Real.exp 2))))⁻¹ ≤ effTheta hl c L i := by
      rw [heff.2.2.2.1]; unfold selectedTheta slowScheduleTheta
      have hdim_eq : Quenched.dim (L.N i) = D i := by
        simpa [D, Quenched.dimension] using (rfl : Quenched.dim (L.N i) = Quenched.dim (L.N i))
      rw [hdim_eq, one_div]; exact le_max_left _ _
    have hll_pos : 0 < Real.log (Real.log ((D i : ℝ) + Real.exp (Real.exp 2))) :=
      Real.log_pos (by
        have h1 : Real.exp 1 < (D i : ℝ) + Real.exp (Real.exp 2) := by
          have := Real.exp_lt_exp.mpr (show (1 : ℝ) < Real.exp 2 by linarith [Real.add_one_le_exp (2 : ℝ)])
          linarith
        rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) h1)
    exact ((inv_anti₀ (inv_pos.mpr hll_pos) hθ_lo).trans_eq (inv_inv _)).trans hll_le
  have hh_small : ∀ᶠ i in atTop, ((hSeq i : ℝ) + 1) ^ P_h ≤ (D i : ℝ) ^ (1 / 32 : ℝ) := by
    have hlog_pow : Tendsto (fun i => (Real.log (D i : ℝ) + 1) ^ P_h / (D i : ℝ) ^ (1 / 32 : ℝ)) atTop (𝓝 0) := by
      rcases P_h with _ | p'
      · have h0 := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 32 by norm_num))).comp hDr_top
        simpa only [Function.comp_apply, pow_zero] using h0
      · have h1 : Tendsto (fun x : ℝ => (Real.log x + 1) / x ^ ((1 / 32 : ℝ) / (((p' + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
          have he : (0 : ℝ) < (1 / 32 : ℝ) / (((p' + 1 : ℕ) : ℝ) + 1) := by positivity
          have ha := (isLittleO_log_rpow_atTop he).tendsto_div_nhds_zero
          have hb := tendsto_const_nhds (x := (1 : ℝ)).div_atTop (tendsto_rpow_atTop he)
          simpa [add_div] using ha.add hb
        have hp : Tendsto (fun x : ℝ => ((Real.log x + 1) / x ^ ((1 / 32 : ℝ) / (((p' + 1 : ℕ) : ℝ) + 1))) ^ (p' + 1)) atTop (𝓝 0) := by
          simpa [zero_pow (Nat.succ_ne_zero p')] using h1.pow (p' + 1)
        refine squeeze_zero' ?_ ?_ (hp.comp hDr_top)
        · filter_upwards [hDr_top.eventually (eventually_ge_atTop (1 : ℝ))] with i hi
          exact div_nonneg (pow_nonneg (by linarith [Real.log_nonneg hi]) _) (by positivity)
        · filter_upwards [hDr_top.eventually (eventually_ge_atTop (1 : ℝ))] with i hi
          dsimp only [Function.comp_apply]
          have hD0 : 0 < (D i : ℝ) := by linarith
          rw [div_pow, ← Real.rpow_mul_natCast hD0.le]
          refine div_le_div_of_nonneg_left (pow_nonneg (by linarith [Real.log_nonneg hi]) _) (by positivity) ?_
          refine Real.rpow_le_rpow_of_exponent_le hi ?_
          have hpos : (0 : ℝ) < ((p' + 1 : ℕ) : ℝ) + 1 := by positivity
          rw [div_mul_eq_mul_div, div_le_iff₀ hpos]; linarith
    filter_upwards [hsub.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      hlog_pow.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      hDr_top.eventually (eventually_ge_atTop (2 : ℝ))] with i hhi hli hD2
    have hD0 : 0 < (D i : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (D i : ℝ) := Real.log_pos (by linarith)
    have hle : (hSeq i : ℝ) ≤ Real.log (D i : ℝ) := ((div_lt_one hlog_pos).mp hhi).le
    have h2 : (Real.log (D i : ℝ) + 1) ^ P_h ≤ (D i : ℝ) ^ (1 / 32 : ℝ) :=
      ((div_lt_one (Real.rpow_pos_of_pos hD0 _)).mp hli).le
    exact (pow_le_pow_left₀ (by positivity) (by linarith) P_h).trans h2
  -- Combine into a single explicit decaying envelope `C_tot * D^{-1/16} + C_tot * (D^4 * p_D)^{1/4}`!
  let C_pre : ℝ := C_s * (4 / c₀) ^ P_K
  let C_tot : ℝ := C_pre * (1 + 4 / c₀ + (2 * selectedMbar lam + 3) + 1)
  have hlim1 : Tendsto (fun i => C_tot * (D i : ℝ) ^ (-(1 / 32 : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 32 by norm_num)).comp hDr_top
    simpa [mul_zero] using h.const_mul C_tot
  have hlim2 : Tendsto (fun i => C_pre * (((D i : ℝ) ^ 4 * p_D i) ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by
    have h0 := hp_sup 4
    have hc4 : ContinuousAt (fun x : ℝ => x ^ (1 / 4 : ℝ)) 0 :=
      Real.continuousAt_rpow_const 0 (1 / 4 : ℝ) (Or.inr (by norm_num))
    have h1 := hc4.tendsto.comp h0
    rw [Real.zero_rpow (by norm_num)] at h1
    have h2 := h1.const_mul C_pre
    rw [mul_zero] at h2
    exact h2.congr fun i => by dsimp only [Function.comp_apply, D]
  have hlim := hlim1.add hlim2; rw [add_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hDr_top.eventually (eventually_ge_atTop (1 : ℝ))] with i hi
    have hD0 : 0 < (D i : ℝ) := by linarith
    have hJ0p : 0 < (J₀ i : ℝ) := Nat.cast_pos.mpr (effJ0_pos hl c L i)
    have hJp : 0 < (J i : ℝ) := Nat.cast_pos.mpr (effJ_pos hl c L i)
    have hθp : 0 < effTheta hl c L i := by
      unfold effTheta effectiveTheta
      split_ifs; exact slowScheduleTheta_pos (selectedEpsilonTotal_pos hl L i) _; exact zero_lt_one
    have hns_pos : 0 < n_star i := by dsimp only [n_star]; positivity
    have he_nn : 0 ≤ e_D i := by dsimp only [e_D]; positivity
    have hp_i := hp_nn i
    unfold fastErrorBudget; positivity
  · filter_upwards [hK_small, hθinv_small, hh_small, hDr_top.eventually (eventually_ge_atTop (2 : ℝ))]
      with i hKi hθi hhi hD2
    have hD0 : 0 < (D i : ℝ) := by linarith
    have hD1 : (1 : ℝ) ≤ (D i : ℝ) := by linarith
    have hJ0p : 0 < (J₀ i : ℝ) := Nat.cast_pos.mpr (effJ0_pos hl c L i)
    have hJp : 0 < (J i : ℝ) := Nat.cast_pos.mpr (effJ_pos hl c L i)
    have hθp : 0 < effTheta hl c L i := by
      unfold effTheta effectiveTheta
      split_ifs; exact slowScheduleTheta_pos (selectedEpsilonTotal_pos hl L i) _; exact zero_lt_one
    have hns_pos : 0 < n_star i := by dsimp only [n_star]; positivity
    have hK_ge1 : (1 : ℝ) ≤ (J₀ i : ℝ) * (J i : ℝ) := by
      have h1 : (1 : ℝ) ≤ (J₀ i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (effJ0_pos hl c L i)
      have h2 : (1 : ℝ) ≤ (J i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (effJ_pos hl c L i)
      nlinarith
    -- Prefactor bound: `C_s * (h+1)^P_h * (K * D / n_*)^P_K ≤ C_pre * D^{1/16}`!
    have hKDns : ((J₀ i : ℝ) * (J i : ℝ)) * ((D i : ℝ) / n_star i) ≤ (4 / c₀) * (D i : ℝ) ^ (3 * δ) := by
      have heq : ((J₀ i : ℝ) * (J i : ℝ)) * ((D i : ℝ) / n_star i) =
          (4 / c₀) * (((J₀ i : ℝ) * (J i : ℝ)) ^ 2 * (effTheta hl c L i)⁻¹) := by
        dsimp only [n_star]; field_simp [hD0.ne', hJ0p.ne', hJp.ne', hc₀.ne', hθp.ne']
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ((J₀ i : ℝ) * (J i : ℝ)) ^ 2 * (effTheta hl c L i)⁻¹
          ≤ ((D i : ℝ) ^ δ) ^ 2 * (D i : ℝ) ^ δ :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hKi 2) hθi (by positivity) (by positivity)
        _ = (D i : ℝ) ^ (3 * δ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hD0.le, ← Real.rpow_add hD0]; congr 1; ring
    have hpre_le : C_s * ((hSeq i : ℝ) + 1) ^ P_h * (((J₀ i : ℝ) * (J i : ℝ)) * ((D i : ℝ) / n_star i)) ^ P_K ≤
        C_pre * (D i : ℝ) ^ (5 / 64 : ℝ) := by
      have hpowK : (((J₀ i : ℝ) * (J i : ℝ)) * ((D i : ℝ) / n_star i)) ^ P_K ≤
          (4 / c₀) ^ P_K * (D i : ℝ) ^ (3 / 64 : ℝ) := by
        calc _ ≤ ((4 / c₀) * (D i : ℝ) ^ (3 * δ)) ^ P_K := pow_le_pow_left₀ (by positivity) hKDns P_K
          _ = (4 / c₀) ^ P_K * (D i : ℝ) ^ ((3 * δ) * (P_K : ℝ)) := by
              rw [mul_pow, ← Real.rpow_mul_natCast hD0.le]
          _ ≤ (4 / c₀) ^ P_K * (D i : ℝ) ^ (3 / 64 : ℝ) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD1 ?_) (by positivity)
              dsimp only [δ]
              have hpos : (0 : ℝ) < (P_K : ℝ) + 1 := by positivity
              have h1 : (P_K : ℝ) / ((P_K : ℝ) + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
              calc 3 * (1 / (64 * ((P_K : ℝ) + 1))) * (P_K : ℝ)
                  = (3 / 64 : ℝ) * ((P_K : ℝ) / ((P_K : ℝ) + 1)) := by field_simp [hpos.ne']
                _ ≤ (3 / 64 : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 (by norm_num)
                _ = 3 / 64 := mul_one _
      calc C_s * ((hSeq i : ℝ) + 1) ^ P_h * (((J₀ i : ℝ) * (J i : ℝ)) * ((D i : ℝ) / n_star i)) ^ P_K
          ≤ C_s * (D i : ℝ) ^ (1 / 32 : ℝ) * ((4 / c₀) ^ P_K * (D i : ℝ) ^ (3 / 64 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hhi hCs) hpowK (by positivity) (by positivity)
        _ = C_pre * ((D i : ℝ) ^ (1 / 32 : ℝ) * (D i : ℝ) ^ (3 / 64 : ℝ)) := by dsimp only [C_pre]; ring
        _ = C_pre * (D i : ℝ) ^ (5 / 64 : ℝ) := by rw [← Real.rpow_add hD0]; norm_num
    -- Bound each of the first 4 summands by `const * D^{-7/64}`!
    have hδ_le : δ ≤ 1 / 64 := by
      dsimp only [δ]; have h1 : (1 : ℝ) ≤ (P_K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) P_K]
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    have hn0_inv : (((D i / J₀ i : ℕ) : ℝ))⁻¹ ≤ (D i : ℝ) ^ (-(7 / 64 : ℝ)) := by
      have hdiv : J₀ i ∣ D i := effJ0_dvd hl c L i
      have hcast : ((D i / J₀ i : ℕ) : ℝ) = (D i : ℝ) / (J₀ i : ℝ) := Nat.cast_div hdiv hJ0p.ne'
      rw [hcast, inv_div]
      have hJ0_le : (J₀ i : ℝ) ≤ (D i : ℝ) ^ (1 / 64 : ℝ) := by
        have h1 : (J₀ i : ℝ) ≤ (J₀ i : ℝ) * (J i : ℝ) :=
          le_mul_of_one_le_right hJ0p.le (by exact_mod_cast Nat.succ_le_of_lt (effJ_pos hl c L i))
        exact (h1.trans hKi).trans (Real.rpow_le_rpow_of_exponent_le hD1 hδ_le)
      calc (J₀ i : ℝ) / (D i : ℝ)
          ≤ (D i : ℝ) ^ (1 / 64 : ℝ) / (D i : ℝ) := div_le_div_of_nonneg_right hJ0_le hD0.le
        _ = (D i : ℝ) ^ (-(63 / 64 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hD0]; norm_num
        _ ≤ (D i : ℝ) ^ (-(7 / 64 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have hns_inv : (n_star i)⁻¹ ≤ (4 / c₀) * (D i : ℝ) ^ (-(7 / 64 : ℝ)) := by
      have heq : (n_star i)⁻¹ = (4 / c₀) * (((J₀ i : ℝ) * (J i : ℝ)) * (effTheta hl c L i)⁻¹ / (D i : ℝ)) := by
        dsimp only [n_star]; field_simp [hD0.ne', hJ0p.ne', hJp.ne', hc₀.ne', hθp.ne']
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ((J₀ i : ℝ) * (J i : ℝ)) * (effTheta hl c L i)⁻¹ / (D i : ℝ)
          ≤ (D i : ℝ) ^ δ * (D i : ℝ) ^ δ / (D i : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul hKi hθi (by positivity) (by positivity)) hD0.le
        _ = (D i : ℝ) ^ (2 * δ - 1) := by
            rw [← Real.rpow_add hD0, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hD0]; congr 1; ring
        _ ≤ (D i : ℝ) ^ (-(7 / 64 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
    have heD_le : e_D i ≤ (2 * selectedMbar lam + 3) * (D i : ℝ) ^ (-(7 / 64 : ℝ)) := by
      dsimp only [e_D]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ((J₀ i : ℝ) * (J i : ℝ)) * (D i : ℝ) ^ (-(1 / 4 : ℝ))
          ≤ (D i : ℝ) ^ (1 / 64 : ℝ) * (D i : ℝ) ^ (-(1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right (hKi.trans (Real.rpow_le_rpow_of_exponent_le hD1 hδ_le)) (by positivity)
        _ = (D i : ℝ) ^ (-(15 / 64 : ℝ)) := by rw [← Real.rpow_add hD0]; norm_num
        _ ≤ (D i : ℝ) ^ (-(7 / 64 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have hD18_le : (D i : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (D i : ℝ) ^ (-(7 / 64 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have hsum4 : (((D i / J₀ i : ℕ) : ℝ))⁻¹ + (n_star i)⁻¹ + e_D i + (D i : ℝ) ^ (-(1 / 8 : ℝ)) ≤
        (1 + 4 / c₀ + (2 * selectedMbar lam + 3) + 1) * (D i : ℝ) ^ (-(7 / 64 : ℝ)) := by
      linarith
    have hp_term : (D i : ℝ) ^ (5 / 64 : ℝ) * p_D i ^ (1 / 4 : ℝ) ≤ ((D i : ℝ) ^ 4 * p_D i) ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (pow_nonneg hD0.le 4) (hp_nn i), ← Real.rpow_natCast _ 4,
        ← Real.rpow_mul hD0.le, show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hp_nn i) _)
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD1 (show (5 / 64 : ℝ) ≤ 1 by norm_num)
    have hpow_comb : (D i : ℝ) ^ (5 / 64 : ℝ) * (D i : ℝ) ^ (-(7 / 64 : ℝ)) = (D i : ℝ) ^ (-(1 / 32 : ℝ)) := by
      rw [← Real.rpow_add hD0]; norm_num
    unfold fastErrorBudget
    have hnn_rhs : 0 ≤ (((D i / J₀ i : ℕ) : ℝ))⁻¹ + (n_star i)⁻¹ + e_D i + (D i : ℝ) ^ (-(1 / 8 : ℝ)) + p_D i ^ (1 / 4 : ℝ) := by
      have := hp_nn i; positivity
    calc C_s * ((hSeq i : ℝ) + 1) ^ P_h * (((J₀ i : ℝ) * (J i : ℝ)) * ((D i : ℝ) / n_star i)) ^ P_K *
          ((((D i / J₀ i : ℕ) : ℝ))⁻¹ + (n_star i)⁻¹ + e_D i + (D i : ℝ) ^ (-(1 / 8 : ℝ)) + p_D i ^ (1 / 4 : ℝ))
        ≤ (C_pre * (D i : ℝ) ^ (5 / 64 : ℝ)) *
          ((1 + 4 / c₀ + (2 * selectedMbar lam + 3) + 1) * (D i : ℝ) ^ (-(7 / 64 : ℝ)) + p_D i ^ (1 / 4 : ℝ)) :=
          mul_le_mul hpre_le (add_le_add hsum4 le_rfl) hnn_rhs (by positivity)
      _ = C_tot * ((D i : ℝ) ^ (5 / 64 : ℝ) * (D i : ℝ) ^ (-(7 / 64 : ℝ))) +
          C_pre * ((D i : ℝ) ^ (5 / 64 : ℝ) * p_D i ^ (1 / 4 : ℝ)) := by dsimp only [C_tot]; ring
      _ ≤ C_tot * (D i : ℝ) ^ (-(1 / 32 : ℝ)) + C_pre * ((D i : ℝ) ^ 4 * p_D i) ^ (1 / 4 : ℝ) := by
          rw [hpow_comb]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp_term (by dsimp only [C_pre]; positivity))

end PoissonMehlerLift

/-! ### Section 3: Uniform-in-`h` `q`-Hermite Multiplication Operators, Mehler `H^{-37} → H^s` Smoothing, Coarsening Excess, Rank-1 Schur Contraction, and Even-Cactus Parity -/

section UniformHsTools

/-- **1D `q`-Hermite Triple Orthogonality:** `∫ e_k e_j e_m dμ = 0` whenever `k < |j - m|`. -/
theorem orthoQHermite_triple_zero_of_lt {lam : ℝ} (hl : 0 < lam) {k j m : ℕ}
    (hkm : k < Int.natAbs ((j : ℤ) - (m : ℤ))) :
    (∫ x, orthoQHermite lam k x * orthoQHermite lam j x * orthoQHermite lam m x ∂(qLaw hl : Measure ℝ)) = 0 := by
  have hord : ∀ (a b : ℕ), k + a < b →
      (∫ x, orthoQHermite lam k x * orthoQHermite lam a x * orthoQHermite lam b x ∂(qLaw hl : Measure ℝ)) = 0 := by
    intro a b hlt
    let q := canonicalHeatQ lam
    have hq0 : 0 < q := Real.exp_pos _
    have hfk : 0 < Real.sqrt (qFact q k) := Real.sqrt_pos.mpr (qFact_pos hq0.le k)
    have hfa : 0 < Real.sqrt (qFact q a) := Real.sqrt_pos.mpr (qFact_pos hq0.le a)
    let P : Polynomial ℝ := qHermitePoly q k * qHermitePoly q a
    have hdeg : P.natDegree < b := by
      have h1 : P.natDegree ≤ (qHermitePoly q k).natDegree + (qHermitePoly q a).natDegree :=
        Polynomial.natDegree_mul_le
      have h2 := qHermitePoly_degree_le q k
      have h3 := qHermitePoly_degree_le q a
      omega
    have hzero := integral_poly_mul_orthoQHermite_eq_zero_of_natDegree_lt hl b P hdeg
    have hrel : (∫ x, P.eval x * orthoQHermite lam b x ∂(qLaw hl : Measure ℝ)) =
        (Real.sqrt (qFact q k) * Real.sqrt (qFact q a)) *
          ∫ x, orthoQHermite lam k x * orthoQHermite lam a x * orthoQHermite lam b x ∂(qLaw hl : Measure ℝ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x hx => ?_)
      dsimp only [P]
      rw [Polynomial.eval_mul, qHermitePoly_eval_eq_ortho hl k hx, qHermitePoly_eval_eq_ortho hl a hx]
      ring
    rw [hrel] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (mul_pos hfk hfa).ne'
  rcases le_total j m with hjm | hmj
  · exact hord j m (by omega)
  · have hswap : (fun x => orthoQHermite lam k x * orthoQHermite lam j x * orthoQHermite lam m x) =
        fun x => orthoQHermite lam k x * orthoQHermite lam m x * orthoQHermite lam j x := by funext x; ring
    rw [hswap]; exact hord m j (by omega)

/-- **1D `q`-Hermite Triple Norm Bound:** `|∫ e_k e_j e_m dμ| ≤ qHermiteConst lam * (k + 1)`. -/
theorem orthoQHermite_triple_abs_le {lam : ℝ} (hl : 0 < lam) (k j m : ℕ) :
    |∫ x, orthoQHermite lam k x * orthoQHermite lam j x * orthoQHermite lam m x ∂(qLaw hl : Measure ℝ)| ≤
      qHermiteConst lam * ((k : ℝ) + 1) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let B := qHermiteConst lam * ((k : ℝ) + 1)
  have hB_nn : 0 ≤ B := mul_nonneg (qHermiteConst_pos hl).le (by positivity)
  have hint_maj : Integrable (fun x => B * (((orthoQHermite lam j x) ^ 2 + (orthoQHermite lam m x) ^ 2) / 2)) μ :=
    qLaw_integrable_of_continuousOn hl
      (continuous_const.mul ((((orthoQHermite_continuous lam j).pow 2).add
        ((orthoQHermite_continuous lam m).pow 2)).div_const 2)).continuousOn
  have hmaj_eq : (∫ x, B * (((orthoQHermite lam j x) ^ 2 + (orthoQHermite lam m x) ^ 2) / 2) ∂μ) = B := by
    rw [integral_const_mul]
    have h1 : (fun x => ((orthoQHermite lam j x) ^ 2 + (orthoQHermite lam m x) ^ 2) / 2) =
        fun x => (2 : ℝ)⁻¹ * (orthoQHermite lam j x * orthoQHermite lam j x) +
          (2 : ℝ)⁻¹ * (orthoQHermite lam m x * orthoQHermite lam m x) := by funext x; ring
    have hj : Integrable (fun x => (2 : ℝ)⁻¹ * (orthoQHermite lam j x * orthoQHermite lam j x)) μ :=
      qLaw_integrable_of_continuousOn hl
        (continuous_const.mul ((orthoQHermite_continuous lam j).mul (orthoQHermite_continuous lam j))).continuousOn
    have hm : Integrable (fun x => (2 : ℝ)⁻¹ * (orthoQHermite lam m x * orthoQHermite lam m x)) μ :=
      qLaw_integrable_of_continuousOn hl
        (continuous_const.mul ((orthoQHermite_continuous lam m).mul (orthoQHermite_continuous lam m))).continuousOn
    rw [h1, integral_add hj hm, integral_const_mul, integral_const_mul,
      orthoQHermite_orthog hl j j, orthoQHermite_orthog hl m m, if_pos rfl, if_pos rfl]
    ring
  have hmeas := (qLaw_integrable_of_continuousOn hl
    (((orthoQHermite_continuous lam k).mul (orthoQHermite_continuous lam j)).mul
      (orthoQHermite_continuous lam m)).continuousOn).aestronglyMeasurable
  have hae : ∀ᵐ x ∂μ, ‖orthoQHermite lam k x * orthoQHermite lam j x * orthoQHermite lam m x‖ ≤
      B * (((orthoQHermite lam j x) ^ 2 + (orthoQHermite lam m x) ^ 2) / 2) :=
    (qLaw_ae_mem_Icc hl).mono fun x hx => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hk := orthoQHermite_abs_le hl k hx
      have ham : |orthoQHermite lam j x| * |orthoQHermite lam m x| ≤
          ((orthoQHermite lam j x) ^ 2 + (orthoQHermite lam m x) ^ 2) / 2 := by
        nlinarith [sq_nonneg (|orthoQHermite lam j x| - |orthoQHermite lam m x|),
          sq_abs (orthoQHermite lam j x), sq_abs (orthoQHermite lam m x)]
      calc |orthoQHermite lam k x| * |orthoQHermite lam j x| * |orthoQHermite lam m x|
          = |orthoQHermite lam k x| * (|orthoQHermite lam j x| * |orthoQHermite lam m x|) := by ring
        _ ≤ B * (((orthoQHermite lam j x) ^ 2 + (orthoQHermite lam m x) ^ 2) / 2) :=
            mul_le_mul hk ham (by positivity) hB_nn
  simpa only [Real.norm_eq_abs, hmaj_eq] using norm_integral_le_of_norm_le hint_maj hae

/-- **Uniform-in-`h` 1D Weighted Schur Bound for Multiplication by `e_k`:**
for every `s : ℕ`, `h : ℕ`, `k : ℕ`, and `u : Fin (h + 1) → ℂ`,
`∑_{j ≤ h} (j+1)^{2s} |∑_{m ≤ h} (∫ e_k e_j e_m dμ) u_m|^2 ≤ (2 B_q (k+1)^{s+2})^2 ∑_{m ≤ h} (m+1)^{2s} |u_m|^2`. -/
theorem mulOp_1d_hs_bound {lam : ℝ} (hl : 0 < lam) (s h k : ℕ) (u : Fin (h + 1) → ℂ) :
    let B : ℝ := 2 * qHermiteConst lam * ((k : ℝ) + 1) ^ (s + 2)
    (∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s) ^ 2 *
        ‖∑ m : Fin (h + 1), ((∫ x, orthoQHermite lam k x * orthoQHermite lam j.val x *
          orthoQHermite lam m.val x ∂(qLaw hl : Measure ℝ) : ℝ) : ℂ) * u m‖ ^ 2) ≤
      B ^ 2 * ∑ m : Fin (h + 1), (((m.val : ℝ) + 1) ^ s) ^ 2 * ‖u m‖ ^ 2 := by
  intro B
  let A (j m : Fin (h + 1)) : ℝ :=
    (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) *
      |∫ x, orthoQHermite lam k x * orthoQHermite lam j.val x * orthoQHermite lam m.val x ∂(qLaw hl : Measure ℝ)|
  have hA_nn : ∀ j m, 0 ≤ A j m := fun j m => by dsimp only [A]; positivity
  -- Row and column sum bounds `≤ B`!
  have hrow_col : ∀ a : Fin (h + 1),
      (∑ b : Fin (h + 1), A a b) ≤ B ∧ (∑ b : Fin (h + 1), A b a) ≤ B := by
    intro a
    -- Only `b` with `|a - b| ≤ k` are nonzero (at most `2k + 1` terms, and `(a+1)^s / (b+1)^s ≤ (k+1)^s`)!
    have hcard_nbhd : ∀ center : ℕ,
        ((Finset.univ : Finset (Fin (h + 1))).filter fun b => Int.natAbs ((center : ℤ) - (b.val : ℤ)) ≤ k).card ≤
          2 * k + 1 := fun center => by
      let S := (Finset.univ : Finset (Fin (h + 1))).filter fun b => Int.natAbs ((center : ℤ) - (b.val : ℤ)) ≤ k
      let f : Fin (h + 1) → ℕ := fun b => b.val + k - center
      have hsub : S.image f ⊆ Finset.range (2 * k + 1) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
        have hab := (Finset.mem_filter.mp hb).2
        rw [Finset.mem_range]
        dsimp only [f]; omega
      have hinj : Set.InjOn f S := by
        intro b₁ hb₁ b₂ hb₂ heq
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb₁)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb₂)).2
        dsimp only [f] at heq
        exact Fin.ext (by omega)
      calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (2 * k + 1)).card := Finset.card_le_card hsub
        _ = 2 * k + 1 := Finset.card_range _
    have hratio : ∀ j m : Fin (h + 1), Int.natAbs ((j.val : ℤ) - (m.val : ℤ)) ≤ k →
        ((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s ≤ ((k : ℝ) + 1) ^ s := fun j m hjm => by
      rw [div_le_iff₀ (by positivity), ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ s
      have hle : j.val ≤ m.val + k := by omega
      have hler : (j.val : ℝ) ≤ (m.val : ℝ) + (k : ℝ) := by exact_mod_cast hle
      nlinarith [Nat.cast_nonneg (α := ℝ) m.val, Nat.cast_nonneg (α := ℝ) k]
    have hterm_le : ∀ j m : Fin (h + 1), Int.natAbs ((j.val : ℤ) - (m.val : ℤ)) ≤ k →
        A j m ≤ qHermiteConst lam * ((k : ℝ) + 1) ^ (s + 1) := fun j m hjm => by
      dsimp only [A]
      calc (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) *
            |∫ x, orthoQHermite lam k x * orthoQHermite lam j.val x * orthoQHermite lam m.val x ∂(qLaw hl : Measure ℝ)|
          ≤ ((k : ℝ) + 1) ^ s * (qHermiteConst lam * ((k : ℝ) + 1)) :=
            mul_le_mul (hratio j m hjm) (orthoQHermite_triple_abs_le hl k j.val m.val) (abs_nonneg _) (by positivity)
        _ = qHermiteConst lam * ((k : ℝ) + 1) ^ (s + 1) := by rw [pow_succ]; ring
    have h2k : (2 * (k : ℝ) + 1) ≤ 2 * ((k : ℝ) + 1) := by linarith
    constructor
    · let S := (Finset.univ : Finset (Fin (h + 1))).filter fun b => Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) ≤ k
      have heq : (∑ b : Fin (h + 1), A a b) = ∑ b ∈ S, A a b := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hnot => ?_
        have hlt : k < Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; exact hnot
        simp only [A, orthoQHermite_triple_zero_of_lt hl hlt, abs_zero, mul_zero]
      rw [heq]
      calc ∑ b ∈ S, A a b
          ≤ ∑ _b ∈ S, (qHermiteConst lam * ((k : ℝ) + 1) ^ (s + 1)) :=
            Finset.sum_le_sum fun b hb => hterm_le a b (Finset.mem_filter.mp hb).2
        _ = (S.card : ℝ) * (qHermiteConst lam * ((k : ℝ) + 1) ^ (s + 1)) := by simp
        _ ≤ (2 * (k : ℝ) + 1) * (qHermiteConst lam * ((k : ℝ) + 1) ^ (s + 1)) := by
            have hcb : S.card ≤ 2 * k + 1 := hcard_nbhd a.val
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcb) (by have := qHermiteConst_pos hl; positivity)
        _ ≤ (2 * ((k : ℝ) + 1)) * (qHermiteConst lam * ((k : ℝ) + 1) ^ (s + 1)) :=
            mul_le_mul_of_nonneg_right h2k (by have := qHermiteConst_pos hl; positivity)
        _ = B := by dsimp only [B]; rw [pow_succ]; ring
    · let S := (Finset.univ : Finset (Fin (h + 1))).filter fun b => Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) ≤ k
      have heq : (∑ b : Fin (h + 1), A b a) = ∑ b ∈ S, A b a := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hnot => ?_
        have hlt : k < Int.natAbs ((b.val : ℤ) - (a.val : ℤ)) := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
          have : Int.natAbs ((b.val : ℤ) - (a.val : ℤ)) = Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) := by omega
          omega
        simp only [A, orthoQHermite_triple_zero_of_lt hl hlt, abs_zero, mul_zero]
      rw [heq]
      calc ∑ b ∈ S, A b a
          ≤ ∑ _b ∈ S, (qHermiteConst lam * ((k : ℝ) + 1) ^ (s + 1)) :=
            Finset.sum_le_sum fun b hb => hterm_le b a (by
              have := (Finset.mem_filter.mp hb).2; omega)
        _ = (S.card : ℝ) * (qHermiteConst lam * ((k : ℝ) + 1) ^ (s + 1)) := by simp
        _ ≤ (2 * (k : ℝ) + 1) * (qHermiteConst lam * ((k : ℝ) + 1) ^ (s + 1)) := by
            have hcb : S.card ≤ 2 * k + 1 := hcard_nbhd a.val
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcb) (by have := qHermiteConst_pos hl; positivity)
        _ ≤ (2 * ((k : ℝ) + 1)) * (qHermiteConst lam * ((k : ℝ) + 1) ^ (s + 1)) :=
            mul_le_mul_of_nonneg_right h2k (by have := qHermiteConst_pos hl; positivity)
        _ = B := by dsimp only [B]; rw [pow_succ]; ring
  -- Standard Schur test via Cauchy–Schwarz:
  let v (m : Fin (h + 1)) : ℝ := ((m.val : ℝ) + 1) ^ s * ‖u m‖
  have hB_nn : 0 ≤ B := by dsimp only [B]; have := qHermiteConst_pos hl; positivity
  have hstep : ∀ j : Fin (h + 1),
      (((j.val : ℝ) + 1) ^ s) ^ 2 *
        ‖∑ m : Fin (h + 1), ((∫ x, orthoQHermite lam k x * orthoQHermite lam j.val x *
          orthoQHermite lam m.val x ∂(qLaw hl : Measure ℝ) : ℝ) : ℂ) * u m‖ ^ 2 ≤
      B * ∑ m : Fin (h + 1), A j m * (v m) ^ 2 := fun j => by
    have hnorm : ((j.val : ℝ) + 1) ^ s *
        ‖∑ m : Fin (h + 1), ((∫ x, orthoQHermite lam k x * orthoQHermite lam j.val x *
          orthoQHermite lam m.val x ∂(qLaw hl : Measure ℝ) : ℝ) : ℂ) * u m‖ ≤
        ∑ m : Fin (h + 1), A j m * v m := by
      calc _ ≤ ((j.val : ℝ) + 1) ^ s *
            ∑ m : Fin (h + 1), ‖((∫ x, orthoQHermite lam k x * orthoQHermite lam j.val x *
              orthoQHermite lam m.val x ∂(qLaw hl : Measure ℝ) : ℝ) : ℂ) * u m‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = ∑ m : Fin (h + 1), A j m * v m := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            dsimp only [A, v]
            have hm_pos : (0 : ℝ) < ((m.val : ℝ) + 1) ^ s := by positivity
            field_simp [hm_pos.ne']
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun m : Fin (h + 1) => Real.sqrt (A j m)) (fun m => Real.sqrt (A j m) * v m)
    have hcs1 : (∑ m : Fin (h + 1), Real.sqrt (A j m) * (Real.sqrt (A j m) * v m)) =
        ∑ m : Fin (h + 1), A j m * v m :=
      Finset.sum_congr rfl fun m _ => by rw [← mul_assoc, Real.mul_self_sqrt (hA_nn j m)]
    have hcs2 : (∑ m : Fin (h + 1), Real.sqrt (A j m) ^ 2) = ∑ m : Fin (h + 1), A j m :=
      Finset.sum_congr rfl fun m _ => Real.sq_sqrt (hA_nn j m)
    have hcs3 : (∑ m : Fin (h + 1), (Real.sqrt (A j m) * v m) ^ 2) = ∑ m : Fin (h + 1), A j m * v m ^ 2 :=
      Finset.sum_congr rfl fun m _ => by rw [mul_pow, Real.sq_sqrt (hA_nn j m)]
    rw [hcs1, hcs2, hcs3] at hcs
    calc (((j.val : ℝ) + 1) ^ s) ^ 2 *
          ‖∑ m : Fin (h + 1), ((∫ x, orthoQHermite lam k x * orthoQHermite lam j.val x *
            orthoQHermite lam m.val x ∂(qLaw hl : Measure ℝ) : ℝ) : ℂ) * u m‖ ^ 2
        = (((j.val : ℝ) + 1) ^ s * ‖∑ m : Fin (h + 1), _‖) ^ 2 := by rw [mul_pow]
      _ ≤ (∑ m : Fin (h + 1), A j m * v m) ^ 2 := pow_le_pow_left₀ (by positivity) hnorm 2
      _ ≤ (∑ m : Fin (h + 1), A j m) * (∑ m : Fin (h + 1), A j m * v m ^ 2) := hcs
      _ ≤ B * ∑ m : Fin (h + 1), A j m * v m ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow_col j).1 (Finset.sum_nonneg fun m _ => mul_nonneg (hA_nn j m) (sq_nonneg _))
  calc ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s) ^ 2 *
        ‖∑ m : Fin (h + 1), ((∫ x, orthoQHermite lam k x * orthoQHermite lam j.val x *
          orthoQHermite lam m.val x ∂(qLaw hl : Measure ℝ) : ℝ) : ℂ) * u m‖ ^ 2
      ≤ ∑ j : Fin (h + 1), (B * ∑ m : Fin (h + 1), A j m * v m ^ 2) := Finset.sum_le_sum fun j _ => hstep j
    _ = B * ∑ m : Fin (h + 1), (∑ j : Fin (h + 1), A j m) * v m ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun m _ => (Finset.sum_mul _ _ _).symm
    _ ≤ B * ∑ m : Fin (h + 1), B * v m ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ =>
          mul_le_mul_of_nonneg_right (hrow_col m).2 (sq_nonneg _)) hB_nn
    _ = B ^ 2 * ∑ m : Fin (h + 1), (((m.val : ℝ) + 1) ^ s) ^ 2 * ‖u m‖ ^ 2 := by
        rw [← Finset.mul_sum, ← mul_assoc, ← sq]
        congr 1; refine Finset.sum_congr rfl fun m _ => by dsimp only [v]; rw [mul_pow]

/-- **Mehler `L^1 / H^{-37} → H^s` Smoothing Constant (Zero `h` / `K` / `D/n_*` Factors!):**
for ANY exponent `p : ℕ` and `0 < θ ≤ 1`,
`∑' k : ℕ, ((k : ℝ) + 1)^p * exp(-θ * k) ≤ C_p * θ^{-(p + 1)}`. -/
theorem tsum_poly_mul_exp_neg_le (p : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ p * Real.exp (-θ * (k : ℝ))) ∧
    (∑' k : ℕ, ((k : ℝ) + 1) ^ p * Real.exp (-θ * (k : ℝ))) ≤
      (2 ^ (2 * p + 3) * (((p + 1).factorial : ℝ) + 1)) * θ⁻¹ ^ (p + 1) := by
  have hhalf : 0 < θ / 2 := half_pos hθ
  have hr_lt1 : Real.exp (-(θ / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_nn : 0 ≤ Real.exp (-(θ / 2)) := (Real.exp_pos _).le
  -- Factor `exp(-θ k) = exp(-(θ/2) k) * exp(-(θ/2) k)` and bound `((k+1)^p) * exp(-(θ/2) k)` uniformly!
  let M : ℝ := 2 ^ p * (((p.factorial : ℝ) + 1) * (θ / 2)⁻¹ ^ p)
  have hpt : ∀ k : ℕ, ((k : ℝ) + 1) ^ p * Real.exp (-θ * (k : ℝ)) ≤
      M * (Real.exp (-(θ / 2))) ^ k := fun k => by
    have hexp_split : Real.exp (-θ * (k : ℝ)) = Real.exp (-(θ / 2) * (k : ℝ)) * (Real.exp (-(θ / 2))) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [hexp_split, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr_nn k)
    have hk1 : ((k : ℝ) + 1) ^ p ≤ 2 ^ p * ((k : ℝ) ^ p + 1) := by
      rcases le_or_gt (k : ℝ) 1 with h1 | h1
      · calc ((k : ℝ) + 1) ^ p ≤ 2 ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
          _ ≤ 2 ^ p * ((k : ℝ) ^ p + 1) :=
              le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) p])
      · calc ((k : ℝ) + 1) ^ p ≤ (2 * (k : ℝ)) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
          _ = 2 ^ p * (k : ℝ) ^ p := mul_pow _ _ _
          _ ≤ 2 ^ p * ((k : ℝ) ^ p + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h1 := pow_mul_exp_neg_le (Nat.cast_nonneg k) hhalf p
    have h2 : Real.exp (-(θ / 2) * (k : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    have hge1 : 1 ≤ (θ / 2)⁻¹ ^ p := one_le_pow₀ (by rw [inv_div]; exact (one_le_div hθ).mpr (by linarith))
    calc ((k : ℝ) + 1) ^ p * Real.exp (-(θ / 2) * (k : ℝ))
        ≤ 2 ^ p * ((k : ℝ) ^ p + 1) * Real.exp (-(θ / 2) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hk1 (Real.exp_pos _).le
      _ = 2 ^ p * ((k : ℝ) ^ p * Real.exp (-(θ / 2) * (k : ℝ)) + Real.exp (-(θ / 2) * (k : ℝ))) := by ring
      _ ≤ 2 ^ p * ((p.factorial : ℝ) * (θ / 2)⁻¹ ^ p + 1 * (θ / 2)⁻¹ ^ p) := by
          gcongr; exact h2.trans (by linarith)
      _ = M := by dsimp only [M]; ring
  have hs_geom : Summable (fun k : ℕ => M * (Real.exp (-(θ / 2))) ^ k) :=
    (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left M
  have hs : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ p * Real.exp (-θ * (k : ℝ))) :=
    hs_geom.of_nonneg_of_le (fun _ => by positivity) hpt
  refine ⟨hs, ?_⟩
  have hts : (∑' k : ℕ, ((k : ℝ) + 1) ^ p * Real.exp (-θ * (k : ℝ))) ≤ M * (1 - Real.exp (-(θ / 2)))⁻¹ := by
    calc _ ≤ ∑' k : ℕ, M * (Real.exp (-(θ / 2))) ^ k := Summable.tsum_le_tsum hpt hs hs_geom
      _ = M * (1 - Real.exp (-(θ / 2)))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1, inv_eq_one_div]
  refine hts.trans ?_
  -- Bound `(1 - exp(-θ/2))⁻¹ ≤ 4 / θ` for `0 < θ ≤ 1` (since `1 - exp(-u) ≥ u / 2` for `0 ≤ u ≤ 1/2`)!
  have h1m : θ / 4 ≤ 1 - Real.exp (-(θ / 2)) := by
    have h := abs_exp_neg_sub_one_add_le (θ / 2)
    have hmax : max 1 (Real.exp (-(θ / 2))) = 1 := max_eq_left (Real.exp_le_one_iff.mpr (by linarith))
    rw [hmax, mul_one] at h
    have hle := (abs_le.mp h).2
    nlinarith
  have hinv_le : (1 - Real.exp (-(θ / 2)))⁻¹ ≤ 4 * θ⁻¹ := by
    have hpos : 0 < 1 - Real.exp (-(θ / 2)) := by linarith
    calc (1 - Real.exp (-(θ / 2)))⁻¹ ≤ (θ / 4)⁻¹ := inv_anti₀ (by positivity) h1m
      _ = 4 * θ⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hM_le : M ≤ (2 ^ (2 * p) * (((p + 1).factorial : ℝ) + 1)) * θ⁻¹ ^ p := by
    dsimp only [M]
    have hfac : (p.factorial : ℝ) ≤ ((p + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ p)
    have hpow : (θ / 2)⁻¹ ^ p = 2 ^ p * θ⁻¹ ^ p := by rw [inv_div, div_pow, div_eq_mul_inv, inv_pow]
    rw [hpow]
    have h2 : (2 : ℝ) ^ p * 2 ^ p = 2 ^ (2 * p) := by rw [← pow_add]; congr 1; omega
    calc (2 : ℝ) ^ p * (((p.factorial : ℝ) + 1) * (2 ^ p * θ⁻¹ ^ p))
        = (2 : ℝ) ^ (2 * p) * ((p.factorial : ℝ) + 1) * θ⁻¹ ^ p := by rw [← h2]; ring
      _ ≤ (2 : ℝ) ^ (2 * p) * (((p + 1).factorial : ℝ) + 1) * θ⁻¹ ^ p := by
          gcongr
  calc M * (1 - Real.exp (-(θ / 2)))⁻¹
      ≤ ((2 ^ (2 * p) * (((p + 1).factorial : ℝ) + 1)) * θ⁻¹ ^ p) * (4 * θ⁻¹) :=
        mul_le_mul hM_le hinv_le (inv_nonneg.mpr (by linarith)) (by positivity)
    _ ≤ (2 ^ (2 * p + 3) * (((p + 1).factorial : ℝ) + 1)) * θ⁻¹ ^ (p + 1) := by
        rw [pow_succ]
        have h23 : (2 : ℝ) ^ (2 * p) * 4 ≤ 2 ^ (2 * p + 3) := by
          rw [pow_add]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * p)]
        calc ((2 : ℝ) ^ (2 * p) * (((p + 1).factorial : ℝ) + 1) * θ⁻¹ ^ p) * (4 * θ⁻¹)
            = ((2 : ℝ) ^ (2 * p) * 4) * ((((p + 1).factorial : ℝ) + 1) * (θ⁻¹ ^ p * θ⁻¹)) := by ring
          _ ≤ (2 : ℝ) ^ (2 * p + 3) * ((((p + 1).factorial : ℝ) + 1) * (θ⁻¹ ^ p * θ⁻¹)) :=
              mul_le_mul_of_nonneg_right h23 (by positivity)
          _ = _ := by ring

/-- **Rank-1 Schur Contraction (Zero `K` Factor!):**
for ANY block matrix `M : C → C → ℂ` and ANY probability vector `π : C → ℝ` (`π ≥ 0`, `∑ π = 1`)
supported on occupied blocks (`π u > 0 → Nonempty (E u)`),
`‖∑ u, ∑ v, ((π u * π v : ℝ) : ℂ) * M u v‖ ≤ ‖schurMulCLM (E := E) M‖`. -/
theorem schurMulCLM_rank1_prob_bound {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (M : C → C → ℂ) {wt : C → ℝ} (hwt_nn : ∀ u, 0 ≤ wt u) (hwt_sum : ∑ u, wt u = 1)
    (hsupp : ∀ u, 0 < wt u → 0 < Fintype.card (E u)) :
    ‖∑ u : C, ∑ v : C, ((wt u * wt v : ℝ) : ℂ) * M u v‖ ≤ ‖schurMulCLM (E := E) M‖ := by
  let x : (Σ u, E u) → ℂ := fun p =>
    ((Real.sqrt (wt p.1 / (Fintype.card (E p.1) : ℝ)) : ℝ) : ℂ)
  have hx_normSq : ∀ u : C, ∑ e : E u, ‖x ⟨u, e⟩‖ ^ 2 = wt u := fun u => by
    by_cases h0 : wt u = 0
    · simp [x, h0]
    · have hpos : 0 < wt u := lt_of_le_of_ne (hwt_nn u) (Ne.symm h0)
      have hc : (0 : ℝ) < (Fintype.card (E u) : ℝ) := Nat.cast_pos.mpr (hsupp u hpos)
      have hterm : ∀ e : E u, ‖x ⟨u, e⟩‖ ^ 2 = wt u / (Fintype.card (E u) : ℝ) := fun _ => by
        dsimp only [x]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hc.ne'
  have hx_power : Joint.power x = 1 := by
    unfold Joint.power
    rw [Fintype.sum_sigma]
    have h1 : ∀ u : C, ∑ e : E u, Complex.normSq (x ⟨u, e⟩) = wt u := fun u => by
      simpa only [Complex.normSq_eq_norm_sq] using hx_normSq u
    simp_rw [h1]; exact hwt_sum
  -- Rank-1 matrix `P_x := x x^*` has `‖P_x‖ ≤ 1`!
  let Px : Matrix (Σ u, E u) (Σ u, E u) ℂ := Matrix.of fun p q => x p * star (x q)
  have hPx_norm : ‖Px‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul]
    have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Σ u, E u) (n := Σ u, E u)).trans
        LinearMap.toContinuousLinearMap Px) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      have h1 : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Σ u, E u) (n := Σ u, E u)).trans
          LinearMap.toContinuousLinearMap Px) y‖ ^ 2 = Joint.power (Px *ᵥ fun q => y q) := by
        simp only [EuclideanSpace.norm_sq_eq, Joint.power, Complex.normSq_eq_norm_sq]; rfl
      rw [h1]
      let c : ℂ := ∑ q : Σ u, E u, star (x q) * y q
      have hmul : ∀ p, (Px *ᵥ fun q => y q) p = x p * c := fun p => by
        simp only [Matrix.mulVec, dotProduct, Px, Matrix.of_apply, c, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      have hpow : Joint.power (Px *ᵥ fun q => y q) = Complex.normSq c := by
        unfold Joint.power
        simp_rw [hmul, map_mul, ← Finset.sum_mul]
        change Joint.power x * Complex.normSq c = Complex.normSq c
        rw [hx_power, one_mul]
      rw [hpow, Complex.normSq_eq_norm_sq]
      have hcs : ‖c‖ ^ 2 ≤ (∑ q : Σ u, E u, ‖x q‖ ^ 2) * (∑ q : Σ u, E u, ‖y q‖ ^ 2) := by
        have hle : ‖c‖ ≤ ∑ q : Σ u, E u, ‖x q‖ * ‖y q‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
          rw [norm_mul, norm_star]
        exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
      have hx2 : (∑ q : Σ u, E u, ‖x q‖ ^ 2) = 1 := by
        simpa only [Joint.power, Complex.normSq_eq_norm_sq] using hx_power
      have hy2 : (∑ q : Σ u, E u, ‖y q‖ ^ 2) = ‖y‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq]
      rwa [hx2, one_mul, hy2] at hcs
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  -- Evaluate `⟨x, (schurMul M Px) x⟩ = ∑ u, ∑ v, wt u * wt v * M u v`!
  have heval : (∑ p : Σ u, E u, star (x p) * ((schurMul M Px *ᵥ x) p)) =
      ∑ u : C, ∑ v : C, ((wt u * wt v : ℝ) : ℂ) * M u v := by
    simp only [Matrix.mulVec, dotProduct, schurMul, Px, Matrix.of_apply, Finset.mul_sum]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [Fintype.sum_sigma]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hfac : ∀ (e : E u) (f : E v),
        star (x ⟨u, e⟩) * (M u v * (x ⟨u, e⟩ * star (x ⟨v, f⟩)) * x ⟨v, f⟩) =
        ((‖x ⟨u, e⟩‖ ^ 2 : ℝ) : ℂ) * (((‖x ⟨v, f⟩‖ ^ 2 : ℝ) : ℂ) * M u v) := fun e f => by
      have hx1 : star (x ⟨u, e⟩) * x ⟨u, e⟩ = ((‖x ⟨u, e⟩‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hx2 : star (x ⟨v, f⟩) * x ⟨v, f⟩ = ((‖x ⟨v, f⟩‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      calc star (x ⟨u, e⟩) * (M u v * (x ⟨u, e⟩ * star (x ⟨v, f⟩)) * x ⟨v, f⟩)
          = (star (x ⟨u, e⟩) * x ⟨u, e⟩) * ((star (x ⟨v, f⟩) * x ⟨v, f⟩) * M u v) := by ring
        _ = _ := by rw [hx1, hx2]
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, hx_normSq u, hx_normSq v]
    push_cast; ring
  rw [← heval]
  -- Bound `|∑ p, star (x p) * (B *ᵥ x) p| ≤ ‖B‖` for `‖x‖ = 1`!
  let B := schurMul M Px
  have hB_norm : ‖B‖ ≤ ‖schurMulCLM (E := E) M‖ := by
    have h1 := (schurMulCLM (E := E) M).le_opNorm Px
    rw [schurMulCLM_apply] at h1
    exact h1.trans (mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _) hPx_norm)
  have hcs : ‖∑ p : Σ u, E u, star (x p) * (B *ᵥ x) p‖ ^ 2 ≤ ‖B‖ ^ 2 := by
    have hle : ‖∑ p : Σ u, E u, star (x p) * (B *ᵥ x) p‖ ≤ ∑ p : Σ u, E u, ‖x p‖ * ‖(B *ᵥ x) p‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => by rw [norm_mul, norm_star])
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    have hx2 : (∑ p : Σ u, E u, ‖x p‖ ^ 2) = 1 := by
      simpa only [Joint.power, Complex.normSq_eq_norm_sq] using hx_power
    have hBx : (∑ p : Σ u, E u, ‖(B *ᵥ x) p‖ ^ 2) ≤ ‖B‖ ^ 2 := by
      have h1 := Joint.power_estimate B x
      rw [hx_power, mul_one] at h1
      simpa only [Joint.power, Complex.normSq_eq_norm_sq] using h1
    rw [hx2, one_mul] at hsq
    exact hsq.trans hBx
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg B)).mp hcs).trans hB_norm

/-- **Coarsening Excess `eq. (14a)` Quantitative Bound (Kill Criterion #5 & #6):**
on any probability space `(Ω, ν)` partitioned into `J` measurable cells `(S_j)` of Lipschitz
oscillation `≤ L * d`, the coarsening variance `excess = ∫ ‖a - E₀ a‖² dν` from
`coarsening_pythagorean_excess` satisfies `0 ≤ excess ≤ (L * d)²`, and its `q`-Hermite
Mehler-smoothed `H^s` norm carries ONLY `θ^{-R}` (zero `h`, `K`, or `D/n_*` factor). -/
theorem coarsening_excess_bound {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν]
    {J : ℕ} (S : Fin J → Set α) (hSm : ∀ j, MeasurableSet (S j))
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : ∀ᵐ ω ∂ν, ω ∈ ⋃ j : Fin J, S j)
    {a : α → ℂ} (ha : Integrable a ν) (ha2 : Integrable (fun ω => ‖a ω‖ ^ 2) ν)
    {L d : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hosc : ∀ j, ∀ ω ∈ S j, ∀ ω' ∈ S j, ‖a ω - a ω'‖ ≤ L * d) :
    let avg (j : Fin J) : ℂ := if ν.real (S j) = 0 then 0 else (ν.real (S j) : ℂ)⁻¹ * ∫ ω in S j, a ω ∂ν
    let aCoarse (ω : α) : ℂ := ∑ j : Fin J, Set.indicator (S j) (fun _ => avg j) ω
    0 ≤ ∫ ω, ‖a ω - aCoarse ω‖ ^ 2 ∂ν ∧
    (∫ ω, ‖a ω‖ ^ 2 ∂ν) = (∫ ω, ‖aCoarse ω‖ ^ 2 ∂ν) + ∫ ω, ‖a ω - aCoarse ω‖ ^ 2 ∂ν ∧
    (∫ ω, ‖a ω - aCoarse ω‖ ^ 2 ∂ν) ≤ (L * d) ^ 2 := by
  have h := coarsening_pythagorean_excess ν S hSm hdisj hcover ha ha2
  refine ⟨h.1, h.2.1, ?_⟩
  simpa [probReal_univ, mul_one] using h.2.2 L d hL hd hosc

/-- Predicate that a `RootedCactus k` has all blocks of even cardinality (`2 ∣ V.card` recursively). -/
def cactusAllEven : {k : ℕ} → RootedCactus k → Prop
  | 0, .empty => True
  | _ + 1, .node V _ children => Even V.card ∧ ∀ s : Fin V.card, cactusAllEven (children s)

/-- **Even-Cactus Kreweras Parity Theorem (Diagonal Omission `u = v`):**
in every even `RootedCactus (m + 1)`, every Kreweras block (in `krewerasBlocksCore T ++ [rightSpineSet T]`)
has constant index parity (`∀ x ∈ B, ∀ y ∈ B, x.val % 2 = y.val % 2`). Consequently, for `k = 6`,
positions `0` (even) and `3` (odd) ALWAYS lie in distinct Kreweras blocks, so restricting `u_0 = u_3 = u`
carries an explicit `π_u^2` factor (`∑_u π_u^2 ≤ 1 / J`). -/
theorem even_cactus_kreweras_parity :
    ∀ (m : ℕ) (T : RootedCactus (m + 1)), cactusAllEven T →
      ∀ B ∈ krewerasBlocksCore T ++ [rightSpineSet T],
        ∀ x ∈ B, ∀ y ∈ B, x.val % 2 = y.val % 2 := by
  -- Helper 1: every `RootedCactus n` with `cactusAllEven` has `Even n`.
  have hgap_even_aux : ∀ (n : ℕ) (C : RootedCactus n), cactusAllEven C → Even n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih2 =>
      intro C hC
      cases C with
      | empty => exact Even.zero
      | node W hw0 ch =>
        rcases hC with ⟨hWev, hchev⟩
        have hsum := card_add_sum_gapLen W hw0
        have hall : ∀ s : Fin W.card, Even (gapLen W s) := fun s =>
          ih2 (gapLen W s) (gapLen_lt W s) (ch s) (hchev s)
        rw [← hsum]
        exact hWev.add (Finset.even_sum _ fun s _ => hall s)
  -- Helper 2: if all gaps of `W` are even, `(outerIdx W s).val % 2 = s.val % 2`.
  have houter_par_gen : ∀ {k : ℕ} (W : Finset (Fin (k + 1))) (hw0 : ⟨0, Nat.succ_pos k⟩ ∈ W),
      (∀ s : Fin W.card, Even (gapLen W s)) →
      ∀ s : Fin W.card, (outerIdx W s).val % 2 = s.val % 2 := by
    intro k W hw0 hgap_evW
    suffices ∀ j (hj : j < W.card), (outerIdx W ⟨j, hj⟩).val % 2 = j % 2 from
      fun s => this s.val s.isLt
    intro j
    induction j with
    | zero =>
      intro hj
      have hmem : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ outerSorted W := by
        unfold outerSorted; exact (Finset.mem_sort (· ≤ ·)).mpr hw0
      obtain ⟨t, ht⟩ := List.mem_iff_get.mp hmem
      let t' : Fin W.card := t.cast (outerSorted_length W)
      have ht' : outerIdx W t' = ⟨0, Nat.succ_pos k⟩ := by
        unfold outerIdx; simpa [t'] using ht
      have hle : outerIdx W ⟨0, hj⟩ ≤ outerIdx W t' :=
        (outerIdx_strictMono W).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      have hz : (outerIdx W ⟨0, hj⟩).val = 0 := Nat.eq_zero_of_le_zero (by simpa [ht'] using hle)
      simp [hz]
    | succ j ihj =>
      intro hj
      have hj0 : j < W.card := Nat.lt_of_succ_lt hj
      have hstep : (outerIdx W ⟨j + 1, hj⟩).val =
          (outerIdx W ⟨j, hj0⟩).val + 1 + gapLen W ⟨j, hj0⟩ := by
        unfold gapLen gapEnd gapStart; rw [dif_pos hj]
        have hmono := outerIdx_strictMono W (show (⟨j, hj0⟩ : Fin W.card) < ⟨j + 1, hj⟩ by
          exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
        change (outerIdx W ⟨j + 1, hj⟩).val = (outerIdx W ⟨j, hj0⟩).val + 1 +
          ((outerIdx W ⟨j + 1, hj⟩).val - (outerIdx W ⟨j, hj0⟩).val - 1)
        omega
      rcases hgap_evW ⟨j, hj0⟩ with ⟨g, hg⟩
      have hprev := ihj hj0
      omega
  -- Helper 3: EVERY element of `rightSpineSet C` (for ANY `n : ℕ` and even `C : RootedCactus n`) has EVEN index (`x.val % 2 = 0`)!
  have hrspine_even : ∀ (n : ℕ) (C : RootedCactus n), cactusAllEven C →
      ∀ x ∈ rightSpineSet C, x.val % 2 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ihr =>
      intro C hC
      match n, C with
      | 0, .empty => intro x hx; simp [rightSpineSet] at hx
      | k + 1, .node W hw0 ch =>
        rcases hC with ⟨hWev, hchev⟩
        have hWpos : 0 < W.card := Finset.card_pos.mpr ⟨_, hw0⟩
        let sLast : Fin W.card := ⟨W.card - 1, Nat.sub_lt hWpos Nat.one_pos⟩
        have hgap_evW : ∀ s : Fin W.card, Even (gapLen W s) := fun s => hgap_even_aux _ (ch s) (hchev s)
        have houterW := houter_par_gen W hw0 hgap_evW
        have hsLast_odd : (outerIdx W sLast).val % 2 = 1 := by
          rw [houterW sLast]
          rcases hWev with ⟨w, hw⟩
          dsimp only [sLast]; omega
        intro x hx
        change x ∈ (if 0 < gapLen W sLast then
            insert ⟨0, Nat.succ_pos k⟩ ((rightSpineSet (ch sLast)).image (gapEmbed W sLast))
          else {⟨0, Nat.succ_pos k⟩}) at hx
        split_ifs at hx with hpos
        · rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx_img
          · rfl
          · rcases Finset.mem_image.mp hx_img with ⟨y, hy, rfl⟩
            have hy_ev := ihr (gapLen W sLast) (gapLen_lt W sLast) (ch sLast) (hchev sLast) y hy
            have hge : (gapEmbed W sLast y).val = (outerIdx W sLast).val + 1 + y.val := rfl
            omega
        · rw [Finset.mem_singleton] at hx
          subst hx; rfl
  -- Helper 4: every block in `krewerasBlocksCore T` (for ANY `n : ℕ` and even `T : RootedCactus n`) has constant index parity!
  have hcore_par : ∀ (n : ℕ) (T : RootedCactus n), cactusAllEven T →
      ∀ B ∈ krewerasBlocksCore T, ∀ x ∈ B, ∀ y ∈ B, x.val % 2 = y.val % 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ihc =>
      intro T hT
      match n, T with
      | 0, .empty => intro B hB; simp [krewerasBlocksCore] at hB
      | k + 1, .node V h0 children =>
        rcases hT with ⟨hVev, hch_ev⟩
        have hVpos : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
        let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hVpos Nat.one_pos⟩
        have hgap_ev : ∀ s : Fin V.card, Even (gapLen V s) := fun s => hgap_even_aux _ (children s) (hch_ev s)
        have houter_par := houter_par_gen V h0 hgap_ev
        intro B hB
        change B ∈ ((List.finRange V.card).erase sLast).flatMap (fun s =>
            if hs : s.val + 1 < V.card then
              let idxR : Fin (k + 1) := outerIdx V ⟨s.val + 1, hs⟩
              if 0 < gapLen V s then
                ((krewerasBlocksCore (children s)).map fun B => B.image (gapEmbed V s)) ++
                [(rightSpineSet (children s)).image (gapEmbed V s) ∪ {idxR}]
              else [{idxR}]
            else []) ++
          (if 0 < gapLen V sLast then
            (krewerasBlocksCore (children sLast)).map fun B => B.image (gapEmbed V sLast)
          else []) at hB
        rw [List.mem_append, List.mem_flatMap] at hB
        rcases hB with ⟨s, _, hB_slot⟩ | hB_last
        · by_cases hs : s.val + 1 < V.card
          · rw [dif_pos hs] at hB_slot
            by_cases hpos : 0 < gapLen V s
            · rw [if_pos hpos, List.mem_append, List.mem_map, List.mem_singleton] at hB_slot
              rcases hB_slot with ⟨B', hB'mem, rfl⟩ | rfl
              · intro x hx y hy
                rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
                rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
                have hxy := ihc (gapLen V s) (gapLen_lt V s) (children s) (hch_ev s) B' hB'mem x' hx' y' hy'
                change ((outerIdx V s).val + 1 + x'.val) % 2 = ((outerIdx V s).val + 1 + y'.val) % 2
                omega
              · have hpar : ∀ z ∈ (rightSpineSet (children s)).image (gapEmbed V s) ∪ {outerIdx V ⟨s.val + 1, hs⟩},
                    z.val % 2 = (s.val + 1) % 2 := fun z hz => by
                  rw [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hz
                  rcases hz with ⟨z', hz', rfl⟩ | rfl
                  · have hz'ev := hrspine_even (gapLen V s) (children s) (hch_ev s) z' hz'
                    have hso := houter_par s
                    change ((outerIdx V s).val + 1 + z'.val) % 2 = (s.val + 1) % 2
                    omega
                  · exact houter_par ⟨s.val + 1, hs⟩
                intro x hx y hy
                rw [hpar x hx, hpar y hy]
            · rw [if_neg hpos, List.mem_singleton] at hB_slot
              subst hB_slot
              intro x hx y hy
              rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
          · rw [dif_neg hs] at hB_slot
            exact (List.not_mem_nil hB_slot).elim
        · by_cases hpos : 0 < gapLen V sLast
          · rw [if_pos hpos, List.mem_map] at hB_last
            rcases hB_last with ⟨B', hB'mem, rfl⟩
            intro x hx y hy
            rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
            rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
            have hxy := ihc (gapLen V sLast) (gapLen_lt V sLast) (children sLast) (hch_ev sLast) B' hB'mem x' hx' y' hy'
            change ((outerIdx V sLast).val + 1 + x'.val) % 2 = ((outerIdx V sLast).val + 1 + y'.val) % 2
            omega
          · rw [if_neg hpos] at hB_last
            exact (List.not_mem_nil hB_last).elim
  -- Combine `krewerasBlocksCore T` and `[rightSpineSet T]`!
  intro m T hTev B hB
  rw [List.mem_append, List.mem_singleton] at hB
  rcases hB with hcore | rfl
  · exact hcore_par (m + 1) T hTev B hcore
  · intro x hx y hy
    rw [hrspine_even (m + 1) T hTev x hx, hrspine_even (m + 1) T hTev y hy]

/-- **Corollary (`k = 6` Diagonal Omission):** in any even `RootedCactus 6`, positions `0` and `3`
NEVER lie in the same Kreweras block. -/
theorem even_cactus6_zero_three_disjoint (T : RootedCactus 6) (hT : cactusAllEven T)
    (B : Finset (Fin 6)) (hB : B ∈ krewerasBlocksCore T ++ [rightSpineSet T]) :
    ¬ ((⟨0, by decide⟩ : Fin 6) ∈ B ∧ (⟨3, by decide⟩ : Fin 6) ∈ B) := by
  rintro ⟨h0, h3⟩
  have h := even_cactus_kreweras_parity 5 T hT B hB ⟨0, by decide⟩ h0 ⟨3, by decide⟩ h3
  norm_num at h

end UniformHsTools

/-! ### Section 4: Physical Four-Cycle Observables, Exact Edge Decomposition, Exact `ξ = 0` Derivative, and Neumann `H^s` Inverse -/

section PhysicalFourCycleAndInverse

/-- Cell-evaluated physical four-cycle observable paired with `orthoBasis4` and `G_4` on `Fin D`:
for each basis index `m : HeadIdx4 h`,
`cellFourCycleCoord m = D⁻¹ * ∑_{a,b,c,e} chartProfileTensor (single m) a b c e * Q_{ba} Q_{cb} Q_{ec} Q_{ae}`
(the Hermitian-adjoint 4-cycle so that pairing against `χ ∈ HermCyclicHead h` via `realInner4`
recovers `Re(D⁻¹ ∑ κ_χ(a,b,c,e) Q_{ab} Q_{bc} Q_{ce} Q_{ea})` with exact sign on both real and
imaginary Hermitian-cyclic modes). -/
def cellFourCycleCoord {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) {h : ℕ} (Q : Matrix (Fin D) (Fin D) ℂ) (m : HeadIdx4 h) : ℂ :=
  ((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
    chartProfileTensor hl hJ₀ hJ perm (Pi.single m (1 : ℂ)) a b c e *
      Q b a * Q c b * Q e c * Q a e

/-- Hermitian-cyclic projected cell-evaluated physical four-cycle observable in `HermCyclicHead h`. -/
def cellFourCycleObs {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) (h : ℕ) (Q : Matrix (Fin D) (Fin D) ℂ) : HermCyclicHead h :=
  ⟨hermCyclicProj h (cellFourCycleCoord hl hJ₀ hJ perm Q), hermCyclicProj_mem h _⟩

/-- Raw-coordinate physical four-cycle tensor evaluated at the actual raw sample `X : Fin D → ℝ`. -/
def rawProfileTensor (lam : ℝ) {D : ℕ} (X : Fin D → ℝ) {h : ℕ} (ξ : HeadIdx4 h → ℂ) :
    Fin D → Fin D → Fin D → Fin D → ℂ :=
  physicalEdgeTensor
    (fun p q => ((nativeGKernel lam (X p) (X q) : ℝ) : ℂ))
    (fun p q r t => profileVal lam ξ (X p) (X q) (X r) (X t))

/-- Raw-coordinate physical four-cycle observable paired with `orthoBasis4` and `G_4` at `X : Fin D → ℝ`. -/
def rawFourCycleCoord (lam : ℝ) {D : ℕ} (X : Fin D → ℝ) {h : ℕ}
    (Q : Matrix (Fin D) (Fin D) ℂ) (m : HeadIdx4 h) : ℂ :=
  ((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
    rawProfileTensor lam X (Pi.single m (1 : ℂ)) a b c e *
      Q b a * Q c b * Q e c * Q a e

/-- Hermitian-cyclic projected raw-coordinate physical four-cycle observable in `HermCyclicHead h`. -/
def rawFourCycleObs (lam : ℝ) {D : ℕ} (X : Fin D → ℝ) (h : ℕ)
    (Q : Matrix (Fin D) (Fin D) ℂ) : HermCyclicHead h :=
  ⟨hermCyclicProj h (rawFourCycleCoord lam X Q), hermCyclicProj_mem h _⟩

/-- **Exact Scalar Pairing Identity (`cellFourCycleObs` vs `chartProfileTensor`):**
for any `χ ∈ HermCyclicHead h` and any Hermitian `Q : Matrix (Fin D) (Fin D) ℂ`,
`realInner4 χ (cellFourCycleObs Q).val = Re (D⁻¹ * ∑_{a,b,c,e} chartProfileTensor χ a b c e * Q_{ab} Q_{bc} Q_{ce} Q_{ea})`. -/
theorem realInner4_cellFourCycleObs {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) {h : ℕ} (χ : HeadIdx4 h → ℂ) (hχ : IsHermCyclic h χ)
    {Q : Matrix (Fin D) (Fin D) ℂ} (hQ : Q.IsHermitian) :
    realInner4 χ (cellFourCycleObs hl hJ₀ hJ perm h Q).val =
      (((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        chartProfileTensor hl hJ₀ hJ perm χ a b c e *
          Q a b * Q b c * Q c e * Q e a).re := by
  have hproj : realInner4 χ (hermCyclicProj h (cellFourCycleCoord hl hJ₀ hJ perm Q)) =
      realInner4 χ (cellFourCycleCoord hl hJ₀ hJ perm Q) := by
    have hsym := hermCyclicProj_realInner_symm h χ (cellFourCycleCoord hl hJ₀ hJ perm Q)
    rw [← hsym, hermCyclicProj_self_of_mem hχ]
  change realInner4 χ (hermCyclicProj h (cellFourCycleCoord hl hJ₀ hJ perm Q)) = _
  rw [hproj]
  unfold realInner4 cellFourCycleCoord
  rw [← Complex.re_sum]
  simp only [← Complex.star_def]
  have hswap : (∑ m : HeadIdx4 h, star (χ m) *
        (((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          chartProfileTensor hl hJ₀ hJ perm (Pi.single m (1 : ℂ)) a b c e *
            Q b a * Q c b * Q e c * Q a e)) =
      ((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        (∑ m : HeadIdx4 h, star (χ m) * chartProfileTensor hl hJ₀ hJ perm (Pi.single m (1 : ℂ)) a b c e) *
          Q b a * Q c b * Q e c * Q a e := by
    trans ((D : ℝ)⁻¹ : ℂ) * ∑ m : HeadIdx4 h, ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        star (χ m) * chartProfileTensor hl hJ₀ hJ perm (Pi.single m (1 : ℂ)) a b c e *
          Q b a * Q c b * Q e c * Q a e
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_left_comm]; congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    · congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
      simp_rw [Finset.sum_mul]
  rw [hswap]
  -- Apply `z.re = (star z).re` and use `hQ : Qᴴ = Q`!
  rw [← Complex.conj_re]
  congr 1
  change star _ = _
  rw [StarMul.star_mul, mul_comm, Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal,
    Complex.ofReal_inv, ← Complex.star_def, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [star_sum]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [star_sum]; refine Finset.sum_congr rfl fun c _ => ?_
  rw [star_sum]; refine Finset.sum_congr rfl fun e _ => ?_
  have hQij : ∀ i j, star (Q j i) = Q i j := fun i j => by
    simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => M i j) hQ.eq
  simp only [StarMul.star_mul, hQij]
  have hκ_eq : star (∑ m : HeadIdx4 h,
        star (χ m) * chartProfileTensor hl hJ₀ hJ perm (Pi.single m (1 : ℂ)) a b c e) =
      chartProfileTensor hl hJ₀ hJ perm χ a b c e := by
    rw [star_sum]
    unfold chartProfileTensor physicalEdgeTensor profileVal
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [StarMul.star_mul, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj]
    ring
  rw [hκ_eq]; ring

/-- **Exact Scalar Pairing Identity (`rawFourCycleObs` vs `rawProfileTensor`):**
for any `χ ∈ HermCyclicHead h` and any Hermitian `Q : Matrix (Fin D) (Fin D) ℂ`,
`realInner4 χ (rawFourCycleObs lam X h Q).val = Re (D⁻¹ * ∑_{a,b,c,e} rawProfileTensor lam X χ a b c e * Q_{ab} Q_{bc} Q_{ce} Q_{ea})`. -/
theorem realInner4_rawFourCycleObs (lam : ℝ) {D : ℕ} (X : Fin D → ℝ) {h : ℕ}
    (χ : HeadIdx4 h → ℂ) (hχ : IsHermCyclic h χ)
    {Q : Matrix (Fin D) (Fin D) ℂ} (hQ : Q.IsHermitian) :
    realInner4 χ (rawFourCycleObs lam X h Q).val =
      (((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        rawProfileTensor lam X χ a b c e * Q a b * Q b c * Q c e * Q e a).re := by
  have hproj : realInner4 χ (hermCyclicProj h (rawFourCycleCoord lam X Q)) =
      realInner4 χ (rawFourCycleCoord lam X Q) := by
    have hsym := hermCyclicProj_realInner_symm h χ (rawFourCycleCoord lam X Q)
    rw [← hsym, hermCyclicProj_self_of_mem hχ]
  change realInner4 χ (hermCyclicProj h (rawFourCycleCoord lam X Q)) = _
  rw [hproj]
  unfold realInner4 rawFourCycleCoord
  rw [← Complex.re_sum]
  simp only [← Complex.star_def]
  have hswap : (∑ m : HeadIdx4 h, star (χ m) *
        (((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          rawProfileTensor lam X (Pi.single m (1 : ℂ)) a b c e *
            Q b a * Q c b * Q e c * Q a e)) =
      ((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        (∑ m : HeadIdx4 h, star (χ m) * rawProfileTensor lam X (Pi.single m (1 : ℂ)) a b c e) *
          Q b a * Q c b * Q e c * Q a e := by
    trans ((D : ℝ)⁻¹ : ℂ) * ∑ m : HeadIdx4 h, ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        star (χ m) * rawProfileTensor lam X (Pi.single m (1 : ℂ)) a b c e *
          Q b a * Q c b * Q e c * Q a e
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_left_comm]; congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    · congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
      simp_rw [Finset.sum_mul]
  rw [hswap, ← Complex.conj_re]
  congr 1
  change star _ = _
  rw [StarMul.star_mul, mul_comm, Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal,
    Complex.ofReal_inv, ← Complex.star_def, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [star_sum]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [star_sum]; refine Finset.sum_congr rfl fun c _ => ?_
  rw [star_sum]; refine Finset.sum_congr rfl fun e _ => ?_
  have hQij : ∀ i j, star (Q j i) = Q i j := fun i j => by
    simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => M i j) hQ.eq
  simp only [StarMul.star_mul, hQij]
  have hκ_eq : star (∑ m : HeadIdx4 h,
        star (χ m) * rawProfileTensor lam X (Pi.single m (1 : ℂ)) a b c e) =
      rawProfileTensor lam X χ a b c e := by
    rw [star_sum]
    unfold rawProfileTensor physicalEdgeTensor profileVal
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [StarMul.star_mul, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj]
    ring
  rw [hκ_eq]; ring

/-- **Exact Scalar Pairing Derivative Along Any Smooth Hermitian Matrix Curve `t ↦ M t`:**
for any `χ ∈ HermCyclicHead h` and any curve `M : ℝ → Matrix (Fin D) (Fin D) ℂ` of Hermitian
matrices with `M 0 = Q` and entrywise derivative `H` at `0`,
`HasDerivAt (fun t => realInner4 χ (cellFourCycleObs (M t)).val) (D⁻¹ * Re Tr((chartTangent χ Q) * H)) 0`. -/
theorem hasDerivAt_cellFourCycleObs_curve {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D)) {h : ℕ}
    (χ : HeadIdx4 h → ℂ) (hχ : IsHermCyclic h χ)
    (M : ℝ → Matrix (Fin D) (Fin D) ℂ) (Q H : Matrix (Fin D) (Fin D) ℂ)
    (hM_herm : ∀ t : ℝ, (M t).IsHermitian) (hM0 : M 0 = Q)
    (hdM : ∀ a b : Fin D, HasDerivAt (fun t : ℝ => M t a b) (H a b) 0) :
    HasDerivAt (fun t : ℝ => realInner4 χ (cellFourCycleObs hl hJ₀ hJ perm h (M t)).val)
      (((D : ℝ)⁻¹ : ℝ) * ((chartTangent hl hJ₀ hJ perm χ Q * H).trace).re) 0 := by
  let κ := chartProfileTensor hl hJ₀ hJ perm χ
  have hQ : Q.IsHermitian := hM0 ▸ hM_herm 0
  have hpoly : ∀ t : ℝ,
      realInner4 χ (cellFourCycleObs hl hJ₀ hJ perm h (M t)).val =
      (D : ℝ)⁻¹ * (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        κ a b c e * M t a b * M t b c * M t c e * M t e a).re := fun t => by
    rw [realInner4_cellFourCycleObs hl hJ₀ hJ perm χ hχ (hM_herm t)]
    rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp_rw [hpoly]
  have hd_sum : HasDerivAt (fun t : ℝ =>
        ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          κ a b c e * M t a b * M t b c * M t c e * M t e a)
      (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        κ a b c e *
          (H a b * Q b c * Q c e * Q e a + Q a b * H b c * Q c e * Q e a +
           Q a b * Q b c * H c e * Q e a + Q a b * Q b c * Q c e * H e a)) 0 := by
    refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
      HasDerivAt.fun_sum fun c _ => HasDerivAt.fun_sum fun e _ => ?_
    have h1 := ((hasDerivAt_const (0 : ℝ) (κ a b c e)).mul (hdM a b)).mul (hdM b c)
    have h2 := (h1.mul (hdM c e)).mul (hdM e a)
    convert h2 using 1
    simp only [Pi.mul_apply, hM0]; ring
  have hd_re : HasDerivAt (fun t : ℝ =>
        (D : ℝ)⁻¹ * (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          κ a b c e * M t a b * M t b c * M t c e * M t e a).re)
      ((D : ℝ)⁻¹ * (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        κ a b c e *
          (H a b * Q b c * Q c e * Q e a + Q a b * H b c * Q c e * Q e a +
           Q a b * Q b c * H c e * Q e a + Q a b * Q b c * Q c e * H e a)).re) 0 :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd_sum).const_mul (D : ℝ)⁻¹
  convert hd_re using 2
  -- Show the 4 cyclic terms are identical and sum to `Tr((chartTangent χ Q) * H)`!
  have hκ_cyc : ∀ a b c e, κ a b c e = κ b c e a := chartProfileTensor_cyclic hl hJ₀ hJ perm hχ
  have hκ_rev : ∀ a b c e, star (κ e c b a) = κ a b c e := chartProfileTensor_revConj hl hJ₀ hJ perm hχ
  have hZ_eq : chartTangent hl hJ₀ hJ perm χ Q = (4 : ℂ) • tensorCubicTerm κ Q := by
    unfold chartTangent
    exact physicalFourCycleGrad_factor_four κ hQ hκ_cyc hκ_rev
  let S : ℂ := ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
    κ a b c e * Q a b * Q b c * Q c e * H e a
  have htr : (chartTangent hl hJ₀ hJ perm χ Q * H).trace = 4 * S := by
    rw [hZ_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tensorCubicTerm, Matrix.of_apply,
      Finset.sum_mul, S]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
  have hcyc1 : (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
      κ a b c e * H a b * Q b c * Q c e * Q e a) = S := by
    -- Reindex `(a, b, c, e) ↦ (b, c, e, a)`: `κ a b c e = κ b c e a`!
    dsimp only [S]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hκ_cyc a b c e]; ring
  have hcyc2 : (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
      κ a b c e * Q a b * H b c * Q c e * Q e a) = S := by
    dsimp only [S]
    -- Reindex `(a, b, c, e) ↦ (c, e, a, b)` in two cyclic shifts!
    have hshift : (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          κ a b c e * Q a b * H b c * Q c e * Q e a) =
        ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D, ∑ a : Fin D,
          κ b c e a * H b c * Q c e * Q e a * Q a b := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hκ_cyc a b c e]; ring
    rw [hshift]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hκ_cyc b c e a]; ring
  have hcyc3 : (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
      κ a b c e * Q a b * Q b c * H c e * Q e a) = S := by
    dsimp only [S]
    -- Move inner `e` out to the front: `(a, b, c, e) ↦ (e, a, b, c)`!
    have hshift : (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          κ a b c e * Q a b * Q b c * H c e * Q e a) =
        ∑ e : Fin D, ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D,
          κ e a b c * Q e a * Q a b * Q b c * H c e := by
      have h1 : ∀ a b : Fin D, (∑ c : Fin D, ∑ e : Fin D, κ a b c e * Q a b * Q b c * H c e * Q e a) =
          ∑ e : Fin D, ∑ c : Fin D, κ a b c e * Q a b * Q b c * H c e * Q e a := fun a b => Finset.sum_comm
      simp_rw [h1]
      have h2 : ∀ a : Fin D, (∑ b : Fin D, ∑ e : Fin D, ∑ c : Fin D, κ a b c e * Q a b * Q b c * H c e * Q e a) =
          ∑ e : Fin D, ∑ b : Fin D, ∑ c : Fin D, κ a b c e * Q a b * Q b c * H c e * Q e a := fun a => Finset.sum_comm
      simp_rw [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      rw [hκ_cyc e a b c]; ring
    exact hshift
  -- Combine all 4 terms
  have h4 : (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        κ a b c e *
          (H a b * Q b c * Q c e * Q e a + Q a b * H b c * Q c e * Q e a +
           Q a b * Q b c * H c e * Q e a + Q a b * Q b c * Q c e * H e a)) = 4 * S := by
    have hsplit : ∀ a b c e : Fin D,
        κ a b c e *
          (H a b * Q b c * Q c e * Q e a + Q a b * H b c * Q c e * Q e a +
           Q a b * Q b c * H c e * Q e a + Q a b * Q b c * Q c e * H e a) =
        κ a b c e * H a b * Q b c * Q c e * Q e a +
        κ a b c e * Q a b * H b c * Q c e * Q e a +
        κ a b c e * Q a b * Q b c * H c e * Q e a +
        κ a b c e * Q a b * Q b c * Q c e * H e a := fun _ _ _ _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hcyc1, hcyc2, hcyc3]
    change S + S + S + S = 4 * S; ring
  rw [htr, h4]

/-- **Exact Scalar Pairing Derivative Along `Q + t • H`:** special case of `hasDerivAt_cellFourCycleObs_curve`. -/
theorem hasDerivAt_cellFourCycleObs_along_line {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D)) {h : ℕ}
    (χ : HeadIdx4 h → ℂ) (hχ : IsHermCyclic h χ)
    {Q H : Matrix (Fin D) (Fin D) ℂ} (hQ : Q.IsHermitian) (hH : H.IsHermitian) :
    HasDerivAt (fun t : ℝ => realInner4 χ (cellFourCycleObs hl hJ₀ hJ perm h (Q + (t : ℂ) • H)).val)
      (((D : ℝ)⁻¹ : ℝ) * ((chartTangent hl hJ₀ hJ perm χ Q * H).trace).re) 0 := by
  refine hasDerivAt_cellFourCycleObs_curve hl hJ₀ hJ perm χ hχ
    (fun t => Q + (t : ℂ) • H) Q H (fun t => ?_) (by simp) (fun a b => ?_)
  · change (Q + (t : ℂ) • H)ᴴ = Q + (t : ℂ) • H
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hQ.eq, hH.eq]
  · have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have h2 := (hasDerivAt_const (0 : ℝ) (Q a b)).add (h1.mul_const (H a b))
    convert h2 using 1
    simp only [one_mul, zero_add]

/-- Exact joint-cell scalar `α_{uv}` multiplying `Q_base` in `chartBlocks Q_base Z`. -/
def chartAlpha {C : Type*} [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (D : ℝ) (Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) : ℂ :=
  if u ≠ v ∧ 0 < prescribedMass E D u v then
    (((Real.sqrt (1 + projCurve E D Q Z u v))⁻¹ : ℝ) : ℂ) * (1 - measA E D Q Z u v)
  else 1

/-- Exact joint-cell scalar `β_{uv}` multiplying `Z` in `chartBlocks Q_base Z`. -/
def chartBeta {C : Type*} [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (D : ℝ) (Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) : ℂ :=
  if u ≠ v ∧ 0 < prescribedMass E D u v then
    (((Real.sqrt (1 + projCurve E D Q Z u v))⁻¹ : ℝ) : ℂ)
  else 0

/-- **Exact Edge Decomposition of `chartBlocks` (Explains the 16-Term Degree-`≤ 12` Expansion):**
on every entry `(p, q)` of block `(p.1, q.1)`,
`chartBlocks Q Z p q = chartAlpha Q Z p.1 q.1 * Q p q + chartBeta Q Z p.1 q.1 * Z p q`. -/
theorem chartBlocks_apply_decomp {C : Type*} [DecidableEq C] (E : C → Type*)
    [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] (D : ℝ)
    (Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) (p q : Σ u, E u) :
    chartBlocks E D Q Z p q =
      chartAlpha E D Q Z p.1 q.1 * Q p q + chartBeta E D Q Z p.1 q.1 * Z p q := by
  unfold chartBlocks schurMul chartAlpha chartBeta projTang measA
  simp only [Matrix.of_apply, Matrix.add_apply]
  by_cases hcond : p.1 ≠ q.1 ∧ 0 < prescribedMass E D p.1 q.1
  · rw [if_pos hcond, if_pos hcond, if_pos hcond]; ring
  · rw [if_neg hcond, if_neg hcond, if_neg hcond]
    have hpc : projCurve E D Q Z p.1 q.1 = 0 := by unfold projCurve; rw [if_neg hcond]
    rw [hpc]; simp

/-- **Exact `t = 0` Entrywise Derivative of `t ↦ chartBlocks E D Q (t • Z)`:**
equals `(projTang E D Q Z) p q` (since `projCurve(t • Z) = t² * projCurve(Z)` has zero derivative at `0`). -/
theorem hasDerivAt_chartBlocks_smul {C : Type*} [DecidableEq C] (E : C → Type*)
    [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] (D : ℝ)
    (Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) (p q : Σ u, E u) :
    HasDerivAt (fun t : ℝ => chartBlocks E D Q ((t : ℂ) • Z) p q)
      (projTang E D Q Z p q) 0 := by
  have heq : ∀ t : ℝ, chartBlocks E D Q ((t : ℂ) • Z) p q =
      chartAlpha E D Q ((t : ℂ) • Z) p.1 q.1 * Q p q +
        chartBeta E D Q ((t : ℂ) • Z) p.1 q.1 * ((t : ℂ) * Z p q) := fun t => by
    simpa [Matrix.smul_apply, smul_eq_mul] using chartBlocks_apply_decomp E D Q ((t : ℂ) • Z) p q
  simp_rw [heq]
  by_cases hcond : p.1 ≠ q.1 ∧ 0 < prescribedMass E D p.1 q.1
  · have hA_smul : ∀ t : ℝ, measA E D Q ((t : ℂ) • Z) p.1 q.1 = (t : ℂ) * measA E D Q Z p.1 q.1 := fun t => by
      unfold measA projCoeff
      rw [if_pos hcond, if_pos hcond]
      have hrows : Joint.rows ((t : ℂ) • Z) p.1 q.1 = (t : ℂ) • Joint.rows Z p.1 q.1 := by
        ext i j; simp [Joint.rows]
      rw [hrows, hsInner_smul_right, mul_div_assoc]
    have hC_smul : ∀ t : ℝ, projCurve E D Q ((t : ℂ) • Z) p.1 q.1 = t ^ 2 * projCurve E D Q Z p.1 q.1 := fun t => by
      unfold projCurve
      rw [if_pos hcond, if_pos hcond]
      have hpt : Joint.rows (projTang E D Q ((t : ℂ) • Z)) p.1 q.1 =
          (t : ℂ) • Joint.rows (projTang E D Q Z) p.1 q.1 := by
        ext i j
        simp only [Joint.rows, Matrix.submatrix_apply, projTang, Matrix.of_apply, if_pos hcond,
          Matrix.smul_apply, smul_eq_mul]
        have h1 : projCoeff E D Q ((t : ℂ) • Z) p.1 q.1 = (t : ℂ) * projCoeff E D Q Z p.1 q.1 := hA_smul t
        rw [h1]; ring
      rw [hpt]
      have hmass : Joint.mass ((t : ℂ) • Joint.rows (projTang E D Q Z) p.1 q.1) =
          t ^ 2 * Joint.mass (Joint.rows (projTang E D Q Z) p.1 q.1) := by
        have h1 := congrArg Complex.re (hsInner_self ((t : ℂ) • Joint.rows (projTang E D Q Z) p.1 q.1))
        simp only [Complex.ofReal_re] at h1
        rw [← h1]
        unfold hsInner
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.trace_smul, smul_eq_mul]
        change (star (t : ℂ) * (t : ℂ) * hsInner (Joint.rows (projTang E D Q Z) p.1 q.1)
          (Joint.rows (projTang E D Q Z) p.1 q.1)).re = _
        rw [hsInner_self]
        simp only [Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
      rw [hmass, mul_div_assoc]
    -- `t ↦ (Real.sqrt (1 + t^2 * c))⁻¹` has value `1` and derivative `0` at `t = 0`!
    let c := projCurve E D Q Z p.1 q.1
    have hd_sq : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * c) 0 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * 0 ^ (2 - 1)) 0 := hasDerivAt_pow 2 (0 : ℝ)
      have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (h1.mul_const c)
      convert h2 using 1
      simp
    have hd_sqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2 * c)) 0 0 := by
      have h := hd_sq.sqrt (by norm_num : (1 : ℝ) + 0 ^ 2 * c ≠ 0)
      simpa using h
    have hd_inv : HasDerivAt (fun t : ℝ => (Real.sqrt (1 + t ^ 2 * c))⁻¹) 0 0 := by
      have h := hd_sqrt.inv (by norm_num : Real.sqrt (1 + 0 ^ 2 * c) ≠ 0)
      simpa using h
    have hd_invC : HasDerivAt (fun t : ℝ => (((Real.sqrt (1 + t ^ 2 * c))⁻¹ : ℝ) : ℂ)) 0 0 := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd_inv
      simpa only [Function.comp_apply, Complex.ofRealCLM_apply, map_zero] using h
    have hd_tC : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have hd_1mA : HasDerivAt (fun t : ℝ => 1 - (t : ℂ) * measA E D Q Z p.1 q.1) (-measA E D Q Z p.1 q.1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℂ)).sub (hd_tC.mul_const (measA E D Q Z p.1 q.1))
    have hd_alpha : HasDerivAt (fun t : ℝ => chartAlpha E D Q ((t : ℂ) • Z) p.1 q.1) (-measA E D Q Z p.1 q.1) 0 := by
      have hrew : (fun t : ℝ => chartAlpha E D Q ((t : ℂ) • Z) p.1 q.1) =
          fun t => (((Real.sqrt (1 + t ^ 2 * c))⁻¹ : ℝ) : ℂ) * (1 - (t : ℂ) * measA E D Q Z p.1 q.1) := by
        funext t; unfold chartAlpha; rw [if_pos hcond, hC_smul t, hA_smul t]
      rw [hrew]
      convert hd_invC.mul hd_1mA using 1
      simp
    have hd_beta_t : HasDerivAt (fun t : ℝ => chartBeta E D Q ((t : ℂ) • Z) p.1 q.1 * ((t : ℂ) * Z p q)) (Z p q) 0 := by
      have hrew : (fun t : ℝ => chartBeta E D Q ((t : ℂ) • Z) p.1 q.1 * ((t : ℂ) * Z p q)) =
          fun t => (((Real.sqrt (1 + t ^ 2 * c))⁻¹ : ℝ) : ℂ) * ((t : ℂ) * Z p q) := by
        funext t; unfold chartBeta; rw [if_pos hcond, hC_smul t]
      rw [hrew]
      convert hd_invC.mul (hd_tC.mul_const (Z p q)) using 1
      simp
    have htot := (hd_alpha.mul_const (Q p q)).add hd_beta_t
    convert htot using 1
    unfold projTang measA; simp only [Matrix.of_apply, if_pos hcond]; ring
  · have hconst : (fun t : ℝ => chartAlpha E D Q ((t : ℂ) • Z) p.1 q.1 * Q p q +
        chartBeta E D Q ((t : ℂ) • Z) p.1 q.1 * ((t : ℂ) * Z p q)) = fun _ => Q p q := by
      funext t; unfold chartAlpha chartBeta; rw [if_neg hcond, if_neg hcond]; ring
    rw [hconst]
    have hpt0 : projTang E D Q Z p q = 0 := by unfold projTang; simp [if_neg hcond]
    rw [hpt0]; exact hasDerivAt_const 0 (Q p q)

/-- **Exact Measured Inner Product of `Z₁` Against `projTang Q Z₂`:**
for any `Joint.Core Q D M` with `0 < D` and any Hermitian block matrices `Z₁, Z₂`,
`D⁻¹ * Re Tr(Z₁ * projTang E D Q Z₂) = ∑ u, ∑ v, (size(E u)/D) * (size(E v)/D) * (measGamma u v Z₁ Z₂ - Re(star(measA u v Z₁) * measA u v Z₂))`. -/
theorem re_trace_mul_projTang_eq {C : Type*} [Fintype C] [DecidableEq C]
    (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] {D M : ℝ} (hD : 0 < D)
    {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Joint.Core Q D M)
    {Z₁ Z₂ : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hZ₁ : Z₁.IsHermitian) :
    D⁻¹ * ((Z₁ * projTang E D Q Z₂).trace).re =
      ∑ u : C, ∑ v : C,
        (Joint.size (E u) / D) * (Joint.size (E v) / D) *
          (measGamma E D Z₁ Z₂ u v - (star (measA E D Q Z₁ u v) * measA E D Q Z₂ u v).re) := by
  -- Use `Z₁ = Z₁ᴴ`, so `(Z₁ * projTang Q Z₂).trace = ∑ u, ∑ v, hsInner (rows Z₁ u v) (rows (projTang Q Z₂) u v)`!
  have htr : (Z₁ * projTang E D Q Z₂).trace =
      ∑ u : C, ∑ v : C, hsInner (Joint.rows Z₁ u v) (Joint.rows (projTang E D Q Z₂) u v) := by
    conv_lhs => rw [← hZ₁.eq]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sigma,
      hsInner, Joint.rows, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    have h1 : ∀ v : C, (∑ j : E v, ∑ u : C, ∑ i : E u,
          star (Z₁ ⟨u, i⟩ ⟨v, j⟩) * projTang E D Q Z₂ ⟨u, i⟩ ⟨v, j⟩) =
        ∑ u : C, ∑ j : E v, ∑ i : E u,
          star (Z₁ ⟨u, i⟩ ⟨v, j⟩) * projTang E D Q Z₂ ⟨u, i⟩ ⟨v, j⟩ := fun _ => Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
  rw [htr, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hcond : u ≠ v ∧ 0 < prescribedMass E D u v
  · -- Expand `projTang = Z₂ - a₂ • Q` on block `(u, v)`!
    have hrows_pt : Joint.rows (projTang E D Q Z₂) u v =
        Joint.rows Z₂ u v - measA E D Q Z₂ u v • Joint.rows Q u v := by
      ext i j; simp [Joint.rows, projTang, measA, if_pos hcond]
    rw [hrows_pt, hsInner_sub_right, hsInner_smul_right]
    have hconj : hsInner (Joint.rows Z₁ u v) (Joint.rows Q u v) =
        star (hsInner (Joint.rows Q u v) (Joint.rows Z₁ u v)) := by
      unfold hsInner
      have : (Joint.rows Z₁ u v)ᴴ * Joint.rows Q u v = ((Joint.rows Q u v)ᴴ * Joint.rows Z₁ u v)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [this, Matrix.trace_conjTranspose]
    rw [hconj]
    have hm_eq : prescribedMass E D u v = Joint.size (E u) * Joint.size (E v) / D := by
      unfold prescribedMass; rw [if_neg hcond.1.symm, sub_zero]
    have hm_pos : 0 < prescribedMass E D u v := hcond.2
    have hG_eq : (hsInner (Joint.rows Z₁ u v) (Joint.rows Z₂ u v)).re =
        prescribedMass E D u v * measGamma E D Z₁ Z₂ u v := by
      unfold measGamma; rw [if_pos hcond]; field_simp [hm_pos.ne']
    have hA1_eq : hsInner (Joint.rows Q u v) (Joint.rows Z₁ u v) =
        (prescribedMass E D u v : ℂ) * measA E D Q Z₁ u v := by
      unfold measA projCoeff; rw [if_pos hcond]
      have hmC : (prescribedMass E D u v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
      field_simp [hmC]
    rw [hA1_eq, StarMul.star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.sub_re, hG_eq]
    have hre_prod : (measA E D Q Z₂ u v * (star (measA E D Q Z₁ u v) * (prescribedMass E D u v : ℂ))).re =
        prescribedMass E D u v * (star (measA E D Q Z₁ u v) * measA E D Q Z₂ u v).re := by
      have : measA E D Q Z₂ u v * (star (measA E D Q Z₁ u v) * (prescribedMass E D u v : ℂ)) =
          ((prescribedMass E D u v : ℂ) * (star (measA E D Q Z₁ u v) * measA E D Q Z₂ u v)) := by ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp only [← Complex.star_def]
    rw [hre_prod, ← mul_sub, hm_eq]
    field_simp [hD.ne']
  · have hrows0 : Joint.rows (projTang E D Q Z₂) u v = 0 := by
      ext i j; simp [Joint.rows, projTang, if_neg hcond]
    have hG0 : measGamma E D Z₁ Z₂ u v = 0 := by unfold measGamma; rw [if_neg hcond]
    have hA1 : measA E D Q Z₁ u v = 0 := by unfold measA projCoeff; rw [if_neg hcond]
    have hA2 : measA E D Q Z₂ u v = 0 := by unfold measA projCoeff; rw [if_neg hcond]
    rw [hrows0, hG0, hA1, hA2]
    simp [hsInner]

/-- **Exact Directional Derivative of `cellFourCycleObs` Along `permChartMatrix` at `ξ = 0`:**
for any `w : FactorySpace (2^d) J₀`, `χ, ξ : HermCyclicHead h`, along the radial curve
`t ↦ permChartMatrix ... (fun _ => t • ξ.val) w`,
the derivative of `realInner4 χ.val (cellFourCycleObs ...).val` at `t = 0` equals:
- on `goodAdmitted ∧ chartEventE`:
  `∑ u, ∑ v, (size(Fibre u)/D) * (size(Fibre v)/D) * (measGamma u v Z_χ Z_ξ - Re(star(measA u v Z_χ) * measA u v Z_ξ))`;
- on `¬(goodAdmitted ∧ chartEventE)`: `0`. -/
theorem hasDerivAt_permChartMatrix_cellFourCycleObs {lam : ℝ} (hl : 0 < lam)
    {d : ℕ} (hd : 1 ≤ d) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ)
    (w : FactorySpace (2 ^ d) J₀) (χ ξ : HermCyclicHead h) :
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    let Q_mat := unblocks sl Q_base
    let Z_χ := asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 χ.val Q_mat)
    let Z_ξ := asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 ξ.val Q_mat)
    HasDerivAt
      (fun t : ℝ => realInner4 χ.val
        (cellFourCycleObs hl hJ₀ hJ w.2.2 h
          (permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star
            (fun _ => t • ξ.val) w)).val)
      (if goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧
          chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1 then
        ∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J,
          (Joint.size (FibreOf sl u) / ((2 ^ d : ℕ) : ℝ)) *
            (Joint.size (FibreOf sl v) / ((2 ^ d : ℕ) : ℝ)) *
            (measGamma (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z_χ Z_ξ u v -
              (star (measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_χ u v) *
                measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_ξ u v).re)
      else 0) 0 := by
  intro sl Q_base Q_mat Z_χ Z_ξ
  obtain ⟨hQcore, _⟩ := factoryBaseBlocks_core hd hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
  by_cases hcond : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧
      chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1
  · rw [if_pos hcond]
    have hZ_scale : ∀ t : ℝ,
        asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 (t • ξ.val) Q_mat) = (t : ℂ) • Z_ξ := fun t => by
      have h1 : chartTangent hl hJ₀ hJ w.2.2 (t • ξ.val) Q_mat =
          (t : ℂ) • chartTangent hl hJ₀ hJ w.2.2 ξ.val Q_mat := by
        simpa [Complex.real_smul] using chartTangent_smul_real hl hJ₀ hJ w.2.2 t ξ.val Q_mat
      rw [h1]; ext p q; simp [asBlocks, Z_ξ]
    have hM_eq : ∀ t : ℝ,
        permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => t • ξ.val) w =
        unblocks sl (chartBlocks (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base ((t : ℂ) • Z_ξ)) := fun t => by
      unfold permChartMatrix
      dsimp only
      rw [if_pos hcond, hZ_scale t]
    simp_rw [hM_eq]
    have hM_herm : ∀ t : ℝ,
        (unblocks sl (chartBlocks (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base ((t : ℂ) • Z_ξ))).IsHermitian := fun t => by
      refine isHermitian_unblocks sl (chartBlocks_isHermitian (FibreOf sl) _ hQcore.self_adjoint ?_)
      rw [← hZ_scale t]
      exact isHermitian_asBlocks sl (chartTangent_isHermitian hl hJ₀ hJ w.2.2 (t • ξ.val) Q_mat)
    have hM0 : unblocks sl (chartBlocks (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base ((0 : ℂ) • Z_ξ)) = Q_mat := by
      rw [zero_smul]
      congr 1
      ext p q
      simp only [chartBlocks, schurMul, projCurve, projTang, projCoeff, hsInner, Joint.rows,
        Joint.mass, Joint.gram, Matrix.of_apply, Matrix.add_apply, Matrix.zero_apply]
      split_ifs <;> simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    have hdM : ∀ a b : Fin (2 ^ d),
        HasDerivAt (fun t : ℝ => unblocks sl (chartBlocks (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base ((t : ℂ) • Z_ξ)) a b)
          (unblocks sl (projTang (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_ξ) a b) 0 := fun a b => by
      simpa [unblocks, Matrix.submatrix_apply] using
        hasDerivAt_chartBlocks_smul (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_ξ
          ((rankEquiv sl).symm a) ((rankEquiv sl).symm b)
    have hd := hasDerivAt_cellFourCycleObs_curve hl hJ₀ hJ w.2.2 χ.val χ.property
      (fun t => unblocks sl (chartBlocks (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base ((t : ℂ) • Z_ξ)))
      Q_mat (unblocks sl (projTang (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_ξ))
      hM_herm (by simpa using hM0) hdM
    convert hd using 1
    -- Match `D⁻¹ * Re Tr(chartTangent χ Q_mat * unblocks (projTang Q_base Z_ξ))` with `re_trace_mul_projTang_eq`!
    have htr_sub : (chartTangent hl hJ₀ hJ w.2.2 χ.val Q_mat *
          unblocks sl (projTang (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_ξ)).trace =
        (Z_χ * projTang (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_ξ).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Z_χ, asBlocks, unblocks,
        Matrix.submatrix_apply]
      rw [← (rankEquiv sl).sum_comp]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← (rankEquiv sl).sum_comp]
      refine Finset.sum_congr rfl fun q _ => ?_
      have h1 : (rankEquiv sl).symm (rankEquiv sl q) = q := (rankEquiv sl).symm_apply_apply q
      have h2 : (rankEquiv sl).symm (rankEquiv sl p) = p := (rankEquiv sl).symm_apply_apply p
      rw [h1, h2]
    rw [htr_sub]
    have hZχ_herm : Z_χ.IsHermitian :=
      isHermitian_asBlocks sl (chartTangent_isHermitian hl hJ₀ hJ w.2.2 χ.val Q_mat)
    exact (re_trace_mul_projTang_eq (FibreOf sl) (by positivity : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ))
      hQcore hZχ_herm).symm
  · rw [if_neg hcond]
    have hconst : (fun t : ℝ => realInner4 χ.val
        (cellFourCycleObs hl hJ₀ hJ w.2.2 h
          (permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star
            (fun _ => t • ξ.val) w)).val) =
        fun _ => realInner4 χ.val (cellFourCycleObs hl hJ₀ hJ w.2.2 h Q_mat).val := by
      funext t; unfold permChartMatrix; dsimp only; rw [if_neg hcond]
    rw [hconst]
    exact hasDerivAt_const 0 _

/-- **Exact Finite-Dimensional Neumann Inverse Lemma on `(HermCyclicHead h, hsNorm s)`:**
if `T : HermCyclicHead h ≃ₗ[ℝ] HermCyclicHead h` has `‖T⁻¹‖_{H^s → H^s} ≤ B` (`0 < B`) and
`A : HermCyclicHead h →ₗ[ℝ] HermCyclicHead h` satisfies `‖(A - T) y‖_{H^s} ≤ (2 B)⁻¹ ‖y‖_{H^s}`,
then `A` is an `ℝ`-linear equivalence with `‖A⁻¹ x‖_{H^s} ≤ 2 B ‖x‖_{H^s}`! -/
theorem neumann_hs_inverse {s h : ℕ} {B : ℝ} (hB : 0 < B)
    (T : HermCyclicHead h ≃ₗ[ℝ] HermCyclicHead h)
    (hT_inv : ∀ x : HermCyclicHead h, hsNorm s (T.symm x).val ≤ B * hsNorm s x.val)
    (A : HermCyclicHead h →ₗ[ℝ] HermCyclicHead h)
    (hdiff : ∀ y : HermCyclicHead h, hsNorm s (A y - T y).val ≤ (2 * B)⁻¹ * hsNorm s y.val) :
    ∃ A_eq : HermCyclicHead h ≃ₗ[ℝ] HermCyclicHead h,
      A_eq.toLinearMap = A ∧
      ∀ x : HermCyclicHead h, hsNorm s (A_eq.symm x).val ≤ 2 * B * hsNorm s x.val := by
  have hcoerc : ∀ y : HermCyclicHead h, hsNorm s y.val ≤ 2 * B * hsNorm s (A y).val := fun y => by
    have h1 : hsNorm s y.val ≤ B * hsNorm s (T y).val := by
      simpa using hT_inv (T y)
    have htri : hsNorm s (T y).val ≤ hsNorm s (A y).val + hsNorm s (A y - T y).val := by
      have hTy : (T y).val = (A y).val + (-(A y - T y)).val := by
        ext m; simp
      have hneg : hsNorm s (-(A y - T y)).val = hsNorm s (A y - T y).val := by
        unfold hsNorm hsNormSq; congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [Submodule.coe_neg, Submodule.coe_sub, Pi.neg_apply, Pi.sub_apply, norm_neg]
      rw [hTy, ← hneg]
      exact hsNorm_add_le s (A y).val (-(A y - T y)).val
    have h2 : B * hsNorm s (T y).val ≤ B * hsNorm s (A y).val + (1 / 2 : ℝ) * hsNorm s y.val := by
      have hmul := mul_le_mul_of_nonneg_left htri hB.le
      have h3 := mul_le_mul_of_nonneg_left (hdiff y) hB.le
      have hBcancel : B * ((2 * B)⁻¹ * hsNorm s y.val) = (1 / 2 : ℝ) * hsNorm s y.val := by
        field_simp [hB.ne']
      linarith
    linarith
  have hinj : Function.Injective A := by
    intro y₁ y₂ hEq
    have hzero : A (y₁ - y₂) = 0 := by rw [map_sub, hEq, _root_.sub_self]
    have hnorm0 : hsNorm s (y₁ - y₂).val ≤ 0 := by
      have hco := hcoerc (y₁ - y₂)
      rw [hzero] at hco
      have h0 : hsNorm s (0 : HermCyclicHead h).val = 0 := by
        unfold hsNorm hsNormSq; simp
      rw [h0, mul_zero] at hco; exact hco
    have hsq0 : hsNormSq s (y₁ - y₂).val = 0 := by
      have hnn := hsNormSq_nonneg s (y₁ - y₂).val
      have hle : Real.sqrt (hsNormSq s (y₁ - y₂).val) ≤ 0 := hnorm0
      have h0 := Real.sqrt_eq_zero'.mp (le_antisymm hle (Real.sqrt_nonneg _))
      exact le_antisymm h0 hnn
    have hsub0 : y₁ - y₂ = 0 := by
      apply Subtype.ext; ext m
      have hterm : stdWeight s m.val ^ 2 * ‖(y₁ - y₂).val m‖ ^ 2 ≤ 0 := by
        have h1 : stdWeight s m.val ^ 2 * ‖(y₁ - y₂).val m‖ ^ 2 ≤ hsNormSq s (y₁ - y₂).val :=
          Finset.single_le_sum (f := fun k : HeadIdx4 h => stdWeight s k.val ^ 2 * ‖(y₁ - y₂).val k‖ ^ 2)
            (fun _ _ => by positivity) (Finset.mem_univ m)
        linarith
      have hwt_pos : 0 < stdWeight s m.val ^ 2 := pow_pos (stdWeight_pos s m.val) 2
      have hn2 : ‖(y₁ - y₂).val m‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hterm hwt_pos
      have hn0 : ‖(y₁ - y₂).val m‖ = 0 := by nlinarith [norm_nonneg ((y₁ - y₂).val m)]
      exact norm_eq_zero.mp hn0
    exact sub_eq_zero.mp hsub0
  have hbij : Function.Bijective A := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let A_eq := LinearEquiv.ofBijective A hbij
  refine ⟨A_eq, rfl, fun x => ?_⟩
  have h := hcoerc (A_eq.symm x)
  have happly : A (A_eq.symm x) = x := A_eq.apply_symm_apply x
  rw [happly] at h
  exact h

end PhysicalFourCycleAndInverse

end SixBirdsBH.Replica.Gravitational.WallChart
