import SixBirdsBH.Replica.Gravitational.WallChartNativeInverse
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# M4B.3 Native Full-Endpoint Conditioning, Pointwise Positivity, Normalizer `C₂ = 1`, Coarsening Excess, and Head-Independent Native Chart Bounds

Completes the native full old/new conditioning, normalizer, coarsening excess, and chart bounds layer:
1. **Part 1 (Partial Markov Semigroup `markovKernelSubset hl S θ f`):** applies `P_θ` strictly to
   the internal old indices `i ∈ S` while keeping outer old endpoints `i ∉ S` fixed (Kill Criterion #4),
   with exact `θ = 0` identity, `θ > 0` Mehler integral representation over `S`, uniform `ChebRep`,
   and `O(θ)` difference `ChebRep`.
2. **Part 2 (Full-Endpoint `nativeFullA` eq. (2), `nativeFullB` eq. (4), Exact `ν_θ²` Integration to
   `nativeFourTermForm`, and Pointwise Positivity `0 ≤ nativeFullB hl θ F F` for ALL `θ ≥ 0`):**
   proves `nativeFullB hl 0 F F ≥ 0` via bump-function localization of `nativeFourTermForm_zero_dressed_coercive`,
   deduces the 1-variable `I + K₄ ≥ 0` kernel inequality, and establishes `nativeFullB hl θ F F ≥ 0`
   for all `θ > 0` via exact `ν_θ × ν_θ` orthogonal decomposition into `(g₀, d₁, d₂, r₁₂)`.
3. **Part 3 (Full-Endpoint Normalizer `N_ξ` eq. (7), Exact Pair Identity `C_{2,[ξ]} = 1` eq. (8),
   Shared-Middle Excess `E_θ = 0` eq. (14), and Exact Coarsening Excess eq. (14a) / Kill Criterion #5):**
   proves the exact Pythagorean coarsening excess identity on any measurable old-cell partition
   and bounds `0 ≤ ‖(I - E₀) a_{θ,ξ}‖²_{L²(ν_θ²)} ≤ C_a · d_old² · ‖ξ‖_{H^s}²` independently of
   head `h`, `θ ≥ 0`, and cell probabilities.
4. **Part 4 (Head-Independent `H^s` Embedding, Binomial Normalizer Derivative Bounds, and
   `NativeChartBounds hl s`):** packages `(c₀, I_s, θ_*, C_0, C_s, A_s, B_s, V_s, r_s, L_s)` with
   `8 B_s r_s² ≤ 1`, `8 (V_s + 1) r_s ≤ 1`, and `2 I_s L_s r_s ≤ 1/4`, independent of `h`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory Set Real Polynomial Polynomial.Chebyshev
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsBH.Replica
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
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

set_option maxHeartbeats 1200000

private theorem integral_add3 {μ : Measure ℝ} {f₁ f₂ f₃ : ℝ → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    (∫ x, (f₁ x + (f₂ x + f₃ x)) ∂μ) =
      (∫ x, f₁ x ∂μ) + ((∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ)) := by
  have h23 : Integrable (fun x => f₂ x + f₃ x) μ := h₂.add h₃
  rw [integral_add h₁ h23, integral_add h₂ h₃]

private theorem integral_add4 {μ : Measure ℝ} {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    (∫ x, (f₁ x + (f₂ x + (f₃ x + f₄ x))) ∂μ) =
      (∫ x, f₁ x ∂μ) + ((∫ x, f₂ x ∂μ) + ((∫ x, f₃ x ∂μ) + (∫ x, f₄ x ∂μ))) := by
  have h34 : Integrable (fun x => f₃ x + f₄ x) μ := h₃.add h₄
  have h234 : Integrable (fun x => f₂ x + (f₃ x + f₄ x)) μ := h₂.add h34
  rw [integral_add h₁ h234, integral_add h₂ h34, integral_add h₃ h₄]

/-! ### Part 1: Partial Markov Semigroup `markovKernelSubset hl S θ f` -/

section PartialMarkov

/-- Partial Markov semigroup `P_θ^{⊗S}` acting ONLY on coordinates `i ∈ S` while keeping
outer coordinates `i ∉ S` fixed (Kill Criterion #4). -/
def markovKernelSubset {lam : ℝ} (hl : 0 < lam) {k : ℕ} (S : Finset (Fin k))
    (θ : ℝ) (f : (Fin k → ℝ) → ℝ) (xs : Fin k → ℝ) : ℝ :=
  ∑' ms : Fin k → ℕ, Real.exp (-((∑ i ∈ S, ms i : ℕ) : ℝ) * θ) *
    qHermiteCoeff hl f ms * ∏ i : Fin k, orthoQHermite lam (ms i) (xs i)

theorem markovKernelSubset_univ {lam : ℝ} (hl : 0 < lam) {k : ℕ} (θ : ℝ)
    (f : (Fin k → ℝ) → ℝ) :
    markovKernelSubset hl (Finset.univ : Finset (Fin k)) θ f = markovKernelPow hl θ f := rfl

theorem markovKernelSubset_zero {lam : ℝ} (hl : 0 < lam) {k : ℕ} (S : Finset (Fin k))
    {R : ℝ} (hR : 1 < R) {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f)
    {xs : Fin k → ℝ} (hxs : ∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    markovKernelSubset hl S 0 f xs = f xs := by
  have h0 := markovKernelPow_zero hl hR c hxs
  unfold markovKernelSubset
  unfold markovKernelPow at h0
  simpa only [mul_zero, Real.exp_zero, one_mul] using h0

/-- General spectral multiplier `ChebRep` constructor at any `1 ≤ R₁ < R` when
`|w ms| ≤ W₀ * (∑ ms_i)^p`. -/
theorem spectralMult_chebRep {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R₁ R : ℝ}
    (hR₁ : 1 ≤ R₁) (hRlt : R₁ < R) {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f)
    (w : (Fin k → ℕ) → ℝ) (W₀ : ℝ) (hW₀ : 0 ≤ W₀) (p : ℕ)
    (hw : ∀ ms : Fin k → ℕ, |w ms| ≤ W₀ * ((∑ i : Fin k, ms i : ℕ) : ℝ) ^ p) :
    ∃ c' : ChebRep lam k R₁ (fun xs =>
      ∑' ms : Fin k → ℕ, w ms * qHermiteCoeff hl f ms * ∏ i : Fin k, orthoQHermite lam (ms i) (xs i)),
      c'.norm ≤ W₀ * c.norm * ((canonicalHeatPochhammer lam ^ 3)⁻¹) ^ k *
        ∑' ms : Fin k → ℕ, ((∑ i : Fin k, ms i : ℕ) : ℝ) ^ p *
          ∏ i : Fin k, ((ms i : ℝ) + 1) * (R₁ / R) ^ (ms i) := by
  let B := canonicalHeatPochhammer lam
  have hB : 0 < B := (canonical_heat_pochhammer_range lam hl).1
  have hR₁0 : 0 < R₁ := lt_of_lt_of_le zero_lt_one hR₁
  have hR0 : 0 < R := lt_trans hR₁0 hRlt
  have hR1 : 1 < R := lt_of_le_of_lt hR₁ hRlt
  have hr0 : 0 ≤ R₁ / R := div_nonneg hR₁0.le hR0.le
  have hr1 : R₁ / R < 1 := (div_lt_one hR0).mpr hRlt
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  let e1 (n m : ℕ) : ℝ := (orthoQHermite_chebRep hl R₁ n).coeff (fun _ => m)
  let cProd (ms ns : Fin k → ℕ) : ℝ := ∏ i : Fin k, e1 (ms i) (ns i)
  have he1_sum : ∀ n : ℕ, Summable (fun m : ℕ => |e1 n m| * R₁ ^ m) ∧
      (∑' m : ℕ, |e1 n m| * R₁ ^ m) ≤ (B ^ 3)⁻¹ * ((n : ℝ) + 1) * R₁ ^ n := fun n => by
    let eqv : ℕ ≃ (Fin 1 → ℕ) :=
      { toFun := fun m _ => m, invFun := fun g => g 0, left_inv := fun _ => rfl,
        right_inv := fun g => by ext i; fin_cases i; rfl }
    have hs := (orthoQHermite_chebRep hl R₁ n).summable_weighted
    rw [← eqv.summable_iff] at hs
    have hs' : Summable (fun m : ℕ => |e1 n m| * R₁ ^ m) := hs.congr fun m => by simp [e1, eqv]
    have hbd := orthoQHermite_chebRep_norm_le hl hR₁ n
    unfold ChebRep.norm at hbd
    rw [← eqv.tsum_eq] at hbd
    exact ⟨hs', (tsum_congr fun m => by simp [e1, eqv]).le.trans hbd⟩
  have hgen_prod_sum : ∀ (t : ℕ) (g : Fin t → ℕ → ℝ), (∀ i m, 0 ≤ g i m) → (∀ i, Summable (g i)) →
      Summable (fun ns : Fin t → ℕ => ∏ i : Fin t, g i (ns i)) := by
    intro t
    induction t with
    | zero => intro _ _ _; exact (hasSum_fintype _).summable
    | succ t' iht =>
      intro g hgnn hgs
      have hm := (hgs 0).mul_of_nonneg (iht (fun i => g i.succ) (fun i => hgnn i.succ) (fun i => hgs i.succ))
        (hgnn 0) (fun _ => Finset.prod_nonneg fun _ _ => hgnn _ _)
      rw [← (Fin.consEquiv (fun _ : Fin (t' + 1) => ℕ)).summable_iff]
      exact hm.congr fun q => by simp [Fin.prod_univ_succ]
  have hcProd_sum : ∀ ms : Fin k → ℕ,
      Summable (fun ns : Fin k → ℕ => |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i)) ∧
      (∑' ns : Fin k → ℕ, |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i)) ≤
        ((B ^ 3)⁻¹) ^ k * (∏ i : Fin k, ((ms i : ℝ) + 1)) * R₁ ^ (∑ i : Fin k, ms i) := by
    intro ms
    have hrew : (fun ns : Fin k → ℕ => |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i)) =
        fun ns => ∏ i : Fin k, (|e1 (ms i) (ns i)| * R₁ ^ (ns i)) := by
      funext ns; dsimp only [cProd]; rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib]
    rw [hrew]
    refine ⟨hgen_prod_sum k (fun i m => |e1 (ms i) m| * R₁ ^ m) (fun _ _ => by positivity)
      (fun i => (he1_sum (ms i)).1), ?_⟩
    rw [tsum_prod_eq_prod_tsum_nonneg _ (fun _ _ => by positivity) (fun i => (he1_sum (ms i)).1)]
    calc ∏ i : Fin k, ∑' m : ℕ, |e1 (ms i) m| * R₁ ^ m
        ≤ ∏ i : Fin k, ((B ^ 3)⁻¹ * ((ms i : ℝ) + 1) * R₁ ^ (ms i)) :=
          Finset.prod_le_prod (fun _ _ => tsum_nonneg fun _ => by positivity) fun i _ => (he1_sum (ms i)).2
      _ = ((B ^ 3)⁻¹) ^ k * (∏ i : Fin k, ((ms i : ℝ) + 1)) * R₁ ^ (∑ i : Fin k, ms i) := by
          simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_pow_eq_pow_sum]
  have houter_sum : Summable (fun ms : Fin k → ℕ =>
      ((∑ i : Fin k, ms i : ℕ) : ℝ) ^ p * ∏ i : Fin k, ((ms i : ℝ) + 1) * (R₁ / R) ^ (ms i)) := by
    refine Summable.of_nonneg_of_le (fun ms => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) p)
      (Finset.prod_nonneg fun _ _ => by positivity)) (fun ms => ?_) (summable_prod_poly_geom (p + 1) hr0 hr1)
    have hsum_le_prod : ((∑ i : Fin k, ms i : ℕ) : ℝ) ≤ ∏ i : Fin k, ((ms i : ℝ) + 1) := by
      have hgen : ∀ (t : ℕ) (a : Fin t → ℕ), ((∑ i : Fin t, a i : ℕ) : ℝ) ≤ ∏ i : Fin t, ((a i : ℝ) + 1) := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t' iht =>
          intro a
          rw [Fin.sum_univ_succ, Nat.cast_add, Fin.prod_univ_succ]
          have h1 : (1 : ℝ) ≤ ∏ i : Fin t', ((a i.succ : ℝ) + 1) := by
            calc (1 : ℝ) = ∏ _i : Fin t', (1 : ℝ) := (Finset.prod_const_one).symm
              _ ≤ ∏ i : Fin t', ((a i.succ : ℝ) + 1) :=
                  Finset.prod_le_prod (fun _ _ => zero_le_one) fun i _ => by
                    linarith [Nat.cast_nonneg (α := ℝ) (a i.succ)]
          have h2 : (1 : ℝ) ≤ (a 0 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (a 0)]
          nlinarith [iht (fun i => a i.succ), Nat.cast_nonneg (α := ℝ) (a 0)]
      exact hgen k ms
    have hpow_le : ((∑ i : Fin k, ms i : ℕ) : ℝ) ^ p ≤ ∏ i : Fin k, ((ms i : ℝ) + 1) ^ p :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hsum_le_prod p).trans_eq (Finset.prod_pow _ _ _).symm
    calc ((∑ i : Fin k, ms i : ℕ) : ℝ) ^ p * ∏ i : Fin k, ((ms i : ℝ) + 1) * (R₁ / R) ^ (ms i)
        ≤ (∏ i : Fin k, ((ms i : ℝ) + 1) ^ p) * ∏ i : Fin k, ((ms i : ℝ) + 1) * (R₁ / R) ^ (ms i) :=
          mul_le_mul_of_nonneg_right hpow_le (Finset.prod_nonneg fun _ _ => by positivity)
      _ = ∏ i : Fin k, ((ms i : ℝ) + 1) ^ (p + 1) * (R₁ / R) ^ (ms i) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => by rw [pow_succ']; ring
  have hdouble : Summable (fun q : (Fin k → ℕ) × (Fin k → ℕ) =>
      |w q.1 * qHermiteCoeff hl f q.1| * |cProd q.1 q.2| * R₁ ^ (∑ i : Fin k, q.2 i)) := by
    rw [summable_prod_of_nonneg (fun _ => by positivity)]
    refine ⟨fun ms => ((hcProd_sum ms).1.mul_left |w ms * qHermiteCoeff hl f ms|).congr fun ns => by ring, ?_⟩
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) (fun ms => ?_)
      (houter_sum.mul_left (W₀ * c.norm * ((B ^ 3)⁻¹) ^ k))
    have hrew : (∑' ns, |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i)) =
        |w ms * qHermiteCoeff hl f ms| * ∑' ns, |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i) := by
      rw [← tsum_mul_left]; exact tsum_congr fun _ => by ring
    rw [hrew, abs_mul]
    calc |w ms| * |qHermiteCoeff hl f ms| * (∑' ns, |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i))
        ≤ (W₀ * ((∑ i : Fin k, ms i : ℕ) : ℝ) ^ p) * (c.norm * R⁻¹ ^ (∑ i : Fin k, ms i)) *
            (((B ^ 3)⁻¹) ^ k * (∏ i : Fin k, ((ms i : ℝ) + 1)) * R₁ ^ (∑ i : Fin k, ms i)) := by
          refine mul_le_mul (mul_le_mul (hw ms) (c.orthoQHermite_inner_le hl hR1.le ms)
            (abs_nonneg _) (by positivity)) (hcProd_sum ms).2 (tsum_nonneg fun _ => by positivity)
            (mul_nonneg (by positivity) (mul_nonneg (c.norm_nonneg hR0.le) (by positivity)))
      _ = W₀ * c.norm * ((B ^ 3)⁻¹) ^ k *
            (((∑ i : Fin k, ms i : ℕ) : ℝ) ^ p * ∏ i : Fin k, ((ms i : ℝ) + 1) * (R₁ / R) ^ (ms i)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, div_eq_mul_inv, mul_pow]; ring
  let coeff' : (Fin k → ℕ) → ℝ := fun ns => ∑' ms : Fin k → ℕ, w ms * qHermiteCoeff hl f ms * cProd ms ns
  have habs_tsum : ∀ {g : (Fin k → ℕ) → ℝ}, Summable (fun i => |g i|) → |∑' i, g i| ≤ ∑' i, |g i| := by
    intro g hg
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hg.congr fun _ => (Real.norm_eq_abs _).symm)
  have hsum_w : Summable (fun ns : Fin k → ℕ => |coeff' ns| * R₁ ^ (∑ i : Fin k, ns i)) := by
    have hswap := hdouble.prod_symm
    have houter := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hswap).2
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ns => ?_) houter
    have hcol := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hswap).1 ns
    have hinner : Summable (fun ms => |w ms * qHermiteCoeff hl f ms * cProd ms ns|) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun ms => ?_) hcol
      rw [abs_mul]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR₁)
    calc |coeff' ns| * R₁ ^ (∑ i : Fin k, ns i)
        ≤ (∑' ms, |w ms * qHermiteCoeff hl f ms * cProd ms ns|) * R₁ ^ (∑ i : Fin k, ns i) :=
          mul_le_mul_of_nonneg_right (habs_tsum (g := fun ms => w ms * qHermiteCoeff hl f ms * cProd ms ns) hinner) (by positivity)
      _ = ∑' ms, |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i) := by
          rw [← tsum_mul_right]; exact tsum_congr fun _ => by rw [abs_mul]
  have heq_eval : ∀ (xs : Fin k → ℝ),
      (∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
      (∑' ms : Fin k → ℕ, w ms * qHermiteCoeff hl f ms * ∏ i : Fin k, orthoQHermite lam (ms i) (xs i)) =
        ∑' ns : Fin k → ℕ, coeff' ns * ∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam) := by
    intro xs hxs
    let Tprod (ns : Fin k → ℕ) : ℝ := ∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam)
    have hT_le : ∀ ns, |Tprod ns| ≤ 1 := fun ns => by
      dsimp only [Tprod]; rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
        abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs i)
    let G : (Fin k → ℕ) → (Fin k → ℕ) → ℝ := fun ms ns => w ms * qHermiteCoeff hl f ms * cProd ms ns * Tprod ns
    have hG_sum : Summable (Function.uncurry G) := by
      refine Summable.of_norm_bounded hdouble fun q => ?_
      dsimp only [Function.uncurry, G]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |w q.1 * qHermiteCoeff hl f q.1| * |cProd q.1 q.2| * |Tprod q.2|
          ≤ |w q.1 * qHermiteCoeff hl f q.1| * |cProd q.1 q.2| * 1 := mul_le_mul_of_nonneg_left (hT_le _) (by positivity)
        _ ≤ |w q.1 * qHermiteCoeff hl f q.1| * |cProd q.1 q.2| * R₁ ^ (∑ i : Fin k, q.2 i) :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hR₁) (by positivity)
    have hrow_s : ∀ ms, Summable (G ms) := fun ms => by
      have hmaj : Summable (fun ns => |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i)) :=
        ((hcProd_sum ms).1.mul_left |w ms * qHermiteCoeff hl f ms|).congr fun ns => (mul_assoc _ _ _).symm
      refine Summable.of_norm_bounded hmaj fun ns => ?_
      dsimp only [G]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * |Tprod ns|
          ≤ |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * 1 := mul_le_mul_of_nonneg_left (hT_le _) (by positivity)
        _ ≤ |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i) :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hR₁) (by positivity)
    have hcol_s : ∀ ns, Summable (fun ms => G ms ns) := fun ns => by
      have hcol := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hdouble.prod_symm).1 ns
      refine Summable.of_norm_bounded hcol fun ms => ?_
      dsimp only [G]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * |Tprod ns|
          ≤ |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * 1 := mul_le_mul_of_nonneg_left (hT_le _) (by positivity)
        _ ≤ |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i) :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hR₁) (by positivity)
    have hrow_eq : ∀ ms : Fin k → ℕ,
        w ms * qHermiteCoeff hl f ms * (∏ i : Fin k, orthoQHermite lam (ms i) (xs i)) =
          ∑' ns : Fin k → ℕ, G ms ns := by
      intro ms
      have h1d : ∀ i : Fin k, orthoQHermite lam (ms i) (xs i) =
          ∑' n : ℕ, e1 (ms i) n * (T ℝ (n : ℤ)).eval (xs i / bohrRawRadius lam) := fun i => by
        let eqv : ℕ ≃ (Fin 1 → ℕ) :=
          { toFun := fun m _ => m, invFun := fun g => g 0, left_inv := fun _ => rfl,
            right_inv := fun g => by ext j; fin_cases j; rfl }
        have h := (orthoQHermite_chebRep hl R₁ (ms i)).eq_eval (fun _ => xs i) (fun _ => hxs i)
        rw [← eqv.tsum_eq] at h
        simpa [e1, eqv] using h
      have h1d_sum : ∀ i : Fin k, Summable (fun n : ℕ => |e1 (ms i) n * (T ℝ (n : ℤ)).eval (xs i / bohrRawRadius lam)|) := fun i => by
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) (he1_sum (ms i)).1
        rw [abs_mul]
        have hT1 : |(T ℝ (n : ℤ)).eval (xs i / bohrRawRadius lam)| ≤ 1 :=
          abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs i)
        calc |e1 (ms i) n| * |(T ℝ (n : ℤ)).eval (xs i / bohrRawRadius lam)|
            ≤ |e1 (ms i) n| * 1 := mul_le_mul_of_nonneg_left hT1 (abs_nonneg _)
          _ ≤ |e1 (ms i) n| * R₁ ^ n := mul_le_mul_of_nonneg_left (one_le_pow₀ hR₁) (abs_nonneg _)
      have hprod_tsum : ∀ (r : ℕ) (g : Fin r → ℕ → ℝ), (∀ i, Summable (fun n => |g i n|)) →
          (∏ i : Fin r, ∑' n : ℕ, g i n) = ∑' ns : Fin r → ℕ, ∏ i : Fin r, g i (ns i) := by
        intro r
        induction r with
        | zero => intro _ _; simp
        | succ r' ihr =>
          intro g hgs
          rw [Fin.prod_univ_succ, ihr (fun i => g i.succ) (fun i => hgs i.succ)]
          have htail_abs : Summable (fun ns : Fin r' → ℕ => |∏ i : Fin r', g i.succ (ns i)|) :=
            (hgen_prod_sum r' (fun i n => |g i.succ n|) (fun _ _ => abs_nonneg _) (fun i => hgs i.succ)).congr
              fun ns => (Finset.abs_prod _ _).symm
          rw [tsum_mul_tsum_of_summable_norm ((hgs 0).congr fun _ => (Real.norm_eq_abs _).symm)
            (htail_abs.congr fun _ => (Real.norm_eq_abs _).symm),
            ← (Fin.consEquiv (fun _ : Fin (r' + 1) => ℕ)).tsum_eq]
          exact tsum_congr fun q => by simp [Fin.prod_univ_succ]
      simp_rw [h1d]
      rw [hprod_tsum k _ h1d_sum, ← tsum_mul_left]
      exact tsum_congr fun ns => by dsimp only [G, cProd, Tprod]; rw [Finset.prod_mul_distrib]; ring
    simp_rw [hrow_eq]
    rw [← Summable.tsum_comm' hG_sum hrow_s hcol_s]
    exact tsum_congr fun ns => by dsimp only [coeff', G, Tprod]; rw [← tsum_mul_right]
  let c' : ChebRep lam k R₁ _ := ⟨coeff', hsum_w, heq_eval⟩
  refine ⟨c', ?_⟩
  have hswap := hdouble.prod_symm
  have houter := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hswap).2
  have houter1 := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hdouble).2
  have hnorm_le1 : c'.norm ≤ ∑' ns : Fin k → ℕ, ∑' ms : Fin k → ℕ,
      |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i) := by
    refine hsum_w.tsum_le_tsum (fun ns => ?_) houter
    have hcol := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hswap).1 ns
    have hinner : Summable (fun ms => |w ms * qHermiteCoeff hl f ms * cProd ms ns|) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun ms => ?_) hcol
      rw [abs_mul]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR₁)
    calc |coeff' ns| * R₁ ^ (∑ i : Fin k, ns i)
        ≤ (∑' ms, |w ms * qHermiteCoeff hl f ms * cProd ms ns|) * R₁ ^ (∑ i : Fin k, ns i) :=
          mul_le_mul_of_nonneg_right (habs_tsum (g := fun ms => w ms * qHermiteCoeff hl f ms * cProd ms ns) hinner) (by positivity)
      _ = ∑' ms, |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i) := by
          rw [← tsum_mul_right]; exact tsum_congr fun _ => by rw [abs_mul]
  have hcomm_norm : (∑' ms : Fin k → ℕ, ∑' ns : Fin k → ℕ,
        |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i)) =
      ∑' ns : Fin k → ℕ, ∑' ms : Fin k → ℕ,
        |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i) :=
    (Summable.tsum_comm' (f := fun ms ns => |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i))
      hdouble (((summable_prod_of_nonneg (fun _ => by positivity)).mp hdouble).1)
      (((summable_prod_of_nonneg (fun _ => by positivity)).mp hswap).1)).symm
  have hnorm_le2 : (∑' ms : Fin k → ℕ, ∑' ns : Fin k → ℕ,
      |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i)) ≤
      W₀ * c.norm * ((B ^ 3)⁻¹) ^ k *
        ∑' ms : Fin k → ℕ, ((∑ i : Fin k, ms i : ℕ) : ℝ) ^ p *
          ∏ i : Fin k, ((ms i : ℝ) + 1) * (R₁ / R) ^ (ms i) := by
    rw [← tsum_mul_left]
    refine houter1.tsum_le_tsum (fun ms => ?_) (houter_sum.mul_left _)
    have hrew : (∑' ns, |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i)) =
        |w ms * qHermiteCoeff hl f ms| * ∑' ns, |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i) := by
      rw [← tsum_mul_left]; exact tsum_congr fun _ => by ring
    rw [hrew, abs_mul]
    calc |w ms| * |qHermiteCoeff hl f ms| * (∑' ns, |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i))
        ≤ (W₀ * ((∑ i : Fin k, ms i : ℕ) : ℝ) ^ p) * (c.norm * R⁻¹ ^ (∑ i : Fin k, ms i)) *
            (((B ^ 3)⁻¹) ^ k * (∏ i : Fin k, ((ms i : ℝ) + 1)) * R₁ ^ (∑ i : Fin k, ms i)) := by
          refine mul_le_mul (mul_le_mul (hw ms) (c.orthoQHermite_inner_le hl hR1.le ms)
            (abs_nonneg _) (by positivity)) (hcProd_sum ms).2 (tsum_nonneg fun _ => by positivity)
            (mul_nonneg (by positivity) (mul_nonneg (c.norm_nonneg hR0.le) (by positivity)))
      _ = W₀ * c.norm * ((B ^ 3)⁻¹) ^ k *
            (((∑ i : Fin k, ms i : ℕ) : ℝ) ^ p * ∏ i : Fin k, ((ms i : ℝ) + 1) * (R₁ / R) ^ (ms i)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, div_eq_mul_inv, mul_pow]; ring
  exact hnorm_le1.trans (hcomm_norm.symm.le.trans hnorm_le2)

/-- Uniform `ChebRep lam k R₁` representation of `markovKernelSubset hl S θ f` for ALL `S`, `θ ≥ 0`,
and `1 ≤ R₁ < R`. -/
theorem markovKernelSubset_chebRep {lam : ℝ} (hl : 0 < lam) {k : ℕ} (S : Finset (Fin k))
    {R₁ R : ℝ} (hR₁ : 1 ≤ R₁) (hRlt : R₁ < R) {θ : ℝ} (hθ : 0 ≤ θ)
    {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f) :
    ∃ c' : ChebRep lam k R₁ (markovKernelSubset hl S θ f),
      c'.norm ≤ markovChebFactor lam k R₁ R * c.norm := by
  have hR₁0 : 0 < R₁ := lt_of_lt_of_le zero_lt_one hR₁
  have hR0 : 0 < R := lt_trans hR₁0 hRlt
  have hr0 : 0 ≤ R₁ / R := div_nonneg hR₁0.le hR0.le
  have hr1 : R₁ / R < 1 := (div_lt_one hR0).mpr hRlt
  obtain ⟨c', hc'⟩ := spectralMult_chebRep hl hR₁ hRlt c
    (fun ms => Real.exp (-((∑ i ∈ S, ms i : ℕ) : ℝ) * θ)) 1 zero_le_one 0 (fun ms => by
      rw [pow_zero, mul_one, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (∑ i ∈ S, ms i)]))
  refine ⟨c', hc'.trans_eq ?_⟩
  have hprod_eq : (∑' ms : Fin k → ℕ, ∏ i : Fin k, ((ms i : ℝ) + 1) * (R₁ / R) ^ (ms i)) =
      (∑' m : ℕ, ((m : ℝ) + 1) * (R₁ / R) ^ m) ^ k := by
    have h1d : Summable (fun m : ℕ => ((m : ℝ) + 1) * (R₁ / R) ^ m) := by
      have hpow := summable_pow_mul_geometric_of_norm_lt_one 1 (r := R₁ / R)
        (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
      have hshift : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ 1 * (R₁ / R) ^ (m + 1)) :=
        hpow.comp_injective Nat.succ_injective
      have hrpos : 0 < R₁ / R := div_pos hR₁0 hR0
      refine (hshift.mul_left (R₁ / R)⁻¹).congr fun m => ?_
      rw [pow_one, pow_succ, Nat.cast_add, Nat.cast_one]; field_simp [hrpos.ne']
    rw [tsum_prod_eq_prod_tsum_nonneg (fun _ m => ((m : ℝ) + 1) * (R₁ / R) ^ m)
      (fun _ _ => by positivity) (fun _ => h1d), Finset.prod_const, Finset.card_fin]
  simp only [pow_zero, one_mul, hprod_eq, markovChebFactor]; ring

/-- Exact Mehler integral representation of `markovKernelSubset hl S θ f` for `θ > 0`:
integrates ONLY over `i ∈ S` against `mehlerKernel lam (exp (-θ)) (xs i) (ys i)` while keeping
`ys i = xs i` FIXED for `i ∉ S` (Kill Criterion #4). -/
theorem markovKernelSubset_integral_eq {lam : ℝ} (hl : 0 < lam) {k : ℕ} (S : Finset (Fin k))
    {R : ℝ} (hR : 1 < R) {θ : ℝ} (hθ : 0 < θ) {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f)
    {xs : Fin k → ℝ} (hxs : ∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    markovKernelSubset hl S θ f xs =
      ∫ ys : Fin k → ℝ,
        f (fun i => if i ∈ S then ys i else xs i) *
          (∏ i ∈ S, mehlerKernel lam (Real.exp (-θ)) (xs i) (ys i))
        ∂(Measure.pi fun _ : Fin k => (qLaw hl : Measure ℝ)) := by
  let μ : Measure ℝ := qLaw hl
  let μk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => μ
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : IsProbabilityMeasure μk := inferInstance
  let r := Real.exp (-θ)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ)
  have hR0 : 0 < R := lt_trans zero_lt_one hR
  have hRinv_lt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (mehlerKernel_continuousOn hl hr0 hr1)
  let M := max M0 0 + 1
  have hM_nn : 0 ≤ M := by positivity
  have hM_le : ∀ x ∈ I, ∀ y ∈ I, |mehlerKernel lam r x y| ≤ M := fun x hx y hy => by
    have h0 : |mehlerKernel lam r x y| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 (x, y) ⟨hx, hy⟩
    dsimp only [M]; linarith [le_max_left M0 0]
  let merge (ys : Fin k → ℝ) (i : Fin k) : ℝ := if i ∈ S then ys i else xs i
  let Ψ (ms : Fin k → ℕ) (ys : Fin k → ℝ) : ℝ :=
    qHermiteCoeff hl f ms * (∏ i : Fin k, orthoQHermite lam (ms i) (merge ys i)) *
      (∏ i ∈ S, mehlerKernel lam r (xs i) (ys i))
  have hΨ_meas : ∀ ms : Fin k → ℕ, AEStronglyMeasurable (Ψ ms) μk := fun ms => by
    have hcont : ContinuousOn (Ψ ms) (Set.pi Set.univ fun _ : Fin k => I) := by
      have h1 : ContinuousOn (fun ys : Fin k → ℝ => ∏ i : Fin k, orthoQHermite lam (ms i) (merge ys i))
          (Set.pi Set.univ fun _ : Fin k => I) :=
        continuousOn_finset_prod _ fun i _ => by
          by_cases hi : i ∈ S
          · simp only [merge, hi, ↓reduceIte]
            exact (orthoQHermite_continuous lam (ms i)).continuousOn.comp (continuous_apply i).continuousOn
              (fun _ _ => Set.mem_univ _)
          · simp only [merge, hi, ↓reduceIte]; exact continuousOn_const
      have h2 : ContinuousOn (fun ys : Fin k → ℝ => ∏ i ∈ S, mehlerKernel lam r (xs i) (ys i))
          (Set.pi Set.univ fun _ : Fin k => I) :=
        continuousOn_finset_prod _ fun i _ =>
          (mehlerKernel_continuousOn_right hl hr0 hr1 (hxs i)).comp (continuous_apply i).continuousOn
            (fun ys hys => hys i (Set.mem_univ i))
      exact (continuousOn_const.mul h1).mul h2
    exact (qLaw_pi_integrable_of_continuousOn hl hcont).aestronglyMeasurable
  have htsum_lint : (∑' ms : Fin k → ℕ, ∫⁻ ys, ‖Ψ ms ys‖ₑ ∂μk) ≠ ⊤ := by
    have hsum_maj : Summable (fun ms : Fin k → ℕ =>
        c.norm * (qHermiteConst lam) ^ k * M ^ S.card * ∏ i : Fin k, ((ms i : ℝ) + 1) * R⁻¹ ^ (ms i)) :=
      ((summable_prod_poly_geom 1 (inv_nonneg.mpr hR0.le) hRinv_lt).congr fun ms => by
        simp only [pow_one]).mul_left _
    have hbound : ∀ ms : Fin k → ℕ, (∫⁻ ys, ‖Ψ ms ys‖ₑ ∂μk) ≤
        ENNReal.ofReal (c.norm * (qHermiteConst lam) ^ k * M ^ S.card *
          ∏ i : Fin k, ((ms i : ℝ) + 1) * R⁻¹ ^ (ms i)) := fun ms => by
      calc ∫⁻ ys, ‖Ψ ms ys‖ₑ ∂μk
          ≤ ∫⁻ _ys, ENNReal.ofReal (c.norm * (qHermiteConst lam) ^ k * M ^ S.card *
              ∏ i : Fin k, ((ms i : ℝ) + 1) * R⁻¹ ^ (ms i)) ∂μk := by
            refine lintegral_mono_ae ((qLaw_pi_ae_mem_Icc hl k).mono fun ys hys => ?_)
            rw [Real.enorm_eq_ofReal_abs]
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [Ψ]; rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
            have hqC := c.orthoQHermite_inner_le hl hR.le ms
            have hE : (∏ i : Fin k, |orthoQHermite lam (ms i) (merge ys i)|) ≤
                (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1) := by
              calc ∏ i : Fin k, |orthoQHermite lam (ms i) (merge ys i)|
                  ≤ ∏ i : Fin k, (qHermiteConst lam * ((ms i : ℝ) + 1)) :=
                    Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => by
                      dsimp only [merge]; split_ifs
                      · exact orthoQHermite_abs_le hl (ms i) (hys i)
                      · exact orthoQHermite_abs_le hl (ms i) (hxs i)
                _ = (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1) := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
            have hK : (∏ i ∈ S, |mehlerKernel lam r (xs i) (ys i)|) ≤ M ^ S.card := by
              calc ∏ i ∈ S, |mehlerKernel lam r (xs i) (ys i)|
                  ≤ ∏ _i ∈ S, M := Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hM_le _ (hxs i) _ (hys i)
                _ = M ^ S.card := by rw [Finset.prod_const]
            calc |qHermiteCoeff hl f ms| * (∏ i : Fin k, |orthoQHermite lam (ms i) (merge ys i)|) *
                  (∏ i ∈ S, |mehlerKernel lam r (xs i) (ys i)|)
                ≤ (c.norm * R⁻¹ ^ (∑ i : Fin k, ms i)) *
                    ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1)) * M ^ S.card := by
                  refine mul_le_mul (mul_le_mul hqC hE (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                    (mul_nonneg (c.norm_nonneg hR0.le) (by positivity))) hK
                    (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                    (mul_nonneg (mul_nonneg (c.norm_nonneg hR0.le) (by positivity))
                      (mul_nonneg (pow_nonneg (qHermiteConst_pos hl).le _) (Finset.prod_nonneg fun _ _ => by positivity)))
              _ = c.norm * (qHermiteConst lam) ^ k * M ^ S.card *
                    ∏ i : Fin k, ((ms i : ℝ) + 1) * R⁻¹ ^ (ms i) := by
                  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
        _ = ENNReal.ofReal _ := by simp
    have hle : (∑' ms : Fin k → ℕ, ∫⁻ ys, ‖Ψ ms ys‖ₑ ∂μk) ≤
        ENNReal.ofReal (∑' ms : Fin k → ℕ, c.norm * (qHermiteConst lam) ^ k * M ^ S.card *
          ∏ i : Fin k, ((ms i : ℝ) + 1) * R⁻¹ ^ (ms i)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun ms =>
        mul_nonneg (mul_nonneg (mul_nonneg (c.norm_nonneg hR0.le) (pow_nonneg (qHermiteConst_pos hl).le _))
          (pow_nonneg hM_nn _)) (Finset.prod_nonneg fun _ _ => by positivity)) hsum_maj]
      exact ENNReal.tsum_le_tsum hbound
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hae_eq : (fun ys : Fin k → ℝ => f (merge ys) * ∏ i ∈ S, mehlerKernel lam r (xs i) (ys i)) =ᵐ[μk]
      fun ys => ∑' ms : Fin k → ℕ, Ψ ms ys := by
    filter_upwards [qLaw_pi_ae_mem_Icc hl k] with ys hys
    have hmerge : ∀ i : Fin k, merge ys i ∈ I := fun i => by
      dsimp only [merge]; split_ifs; exact hys i; exact hxs i
    have h0 := markovKernelPow_zero hl hR c hmerge
    unfold markovKernelPow at h0
    simp only [mul_zero, Real.exp_zero, one_mul] at h0
    rw [← h0, ← tsum_mul_right]
  symm
  change (∫ ys : Fin k → ℝ, f (merge ys) * ∏ i ∈ S, mehlerKernel lam r (xs i) (ys i) ∂μk) = _
  rw [integral_congr_ae hae_eq, integral_tsum hΨ_meas htsum_lint]
  unfold markovKernelSubset
  refine tsum_congr fun ms => ?_
  have hrew : Ψ ms = fun ys : Fin k → ℝ =>
      qHermiteCoeff hl f ms *
        ∏ i : Fin k, (if i ∈ S then orthoQHermite lam (ms i) (ys i) * mehlerKernel lam r (xs i) (ys i)
          else orthoQHermite lam (ms i) (xs i)) := by
    funext ys; dsimp only [Ψ, merge]
    rw [mul_assoc]; congr 1
    have hK_univ : (∏ i ∈ S, mehlerKernel lam r (xs i) (ys i)) =
        ∏ i : Fin k, (if i ∈ S then mehlerKernel lam r (xs i) (ys i) else 1) := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      refine Finset.prod_congr (by ext i; simp) fun _ _ => rfl
    rw [hK_univ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by split_ifs <;> ring
  rw [hrew, integral_const_mul]
  dsimp only [μk]
  rw [MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin k => μ)
    (fun i y => if i ∈ S then orthoQHermite lam (ms i) y * mehlerKernel lam r (xs i) y
      else orthoQHermite lam (ms i) (xs i))]
  have hfac : (∏ i : Fin k, ∫ y, (if i ∈ S then orthoQHermite lam (ms i) y * mehlerKernel lam r (xs i) y
        else orthoQHermite lam (ms i) (xs i)) ∂μ) =
      Real.exp (-((∑ i ∈ S, ms i : ℕ) : ℝ) * θ) * ∏ i : Fin k, orthoQHermite lam (ms i) (xs i) := by
    have h1 : ∀ i : Fin k,
        (∫ y, (if i ∈ S then orthoQHermite lam (ms i) y * mehlerKernel lam r (xs i) y
          else orthoQHermite lam (ms i) (xs i)) ∂μ) =
        (if i ∈ S then r ^ (ms i) else 1) * orthoQHermite lam (ms i) (xs i) := fun i => by
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        exact orthoQHermite_mehler_eigen hl hr0 hr1 (ms i) (hxs i)
      · simp only [hi, ↓reduceIte, one_mul, integral_const, probReal_univ, one_smul]
    simp_rw [h1, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    have hS : Finset.univ.filter (fun i : Fin k => i ∈ S) = S := by ext i; simp
    rw [hS, Finset.prod_pow_eq_pow_sum]
    dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hfac]; ring

/-- Applying `P_θ` to the remaining coordinates `i ∈ T` (disjoint from `S`) advances `markovKernelSubset hl S`
to `markovKernelSubset hl (S ∪ T)`. -/
theorem markovKernelSubset_compose_disjoint {lam : ℝ} (hl : 0 < lam) {k : ℕ}
    (S T : Finset (Fin k)) (hdisj : Disjoint S T) {R : ℝ} (hR : 1 < R)
    {θ : ℝ} (hθ : 0 < θ) {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f)
    {xs : Fin k → ℝ} (hxs : ∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    (∫ ys : Fin k → ℝ,
        markovKernelSubset hl S θ f (fun i => if i ∈ T then ys i else xs i) *
          (∏ i ∈ T, mehlerKernel lam (Real.exp (-θ)) (xs i) (ys i))
        ∂(Measure.pi fun _ : Fin k => (qLaw hl : Measure ℝ))) =
      markovKernelSubset hl (S ∪ T) θ f xs := by
  let R₁ := (1 + R) / 2
  have hR₁ : 1 < R₁ := by dsimp only [R₁]; linarith
  have hRlt : R₁ < R := by dsimp only [R₁]; linarith
  obtain ⟨cS, _⟩ := markovKernelSubset_chebRep hl S hR₁.le hRlt hθ.le c
  rw [← markovKernelSubset_integral_eq hl T hR₁ hθ cS hxs]
  unfold markovKernelSubset
  refine tsum_congr fun ms => ?_
  -- `qHermiteCoeff hl (markovKernelSubset hl S θ f) ms = exp(-(∑_{i∈S} ms i) θ) * qHermiteCoeff hl f ms`
  have hcoeff : qHermiteCoeff hl (markovKernelSubset hl S θ f) ms =
      Real.exp (-((∑ i ∈ S, ms i : ℕ) : ℝ) * θ) * qHermiteCoeff hl f ms := by
    let μ : Measure ℝ := qLaw hl
    let μk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => μ
    haveI : IsProbabilityMeasure μ := inferInstance
    haveI : IsProbabilityMeasure μk := inferInstance
    have hR0 : 0 < R := lt_trans zero_lt_one hR
    have hRinv_lt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
    let Φ (ns : Fin k → ℕ) (ys : Fin k → ℝ) : ℝ :=
      Real.exp (-((∑ i ∈ S, ns i : ℕ) : ℝ) * θ) * qHermiteCoeff hl f ns *
        (∏ i : Fin k, orthoQHermite lam (ns i) (ys i)) * (∏ i : Fin k, orthoQHermite lam (ms i) (ys i))
    have hΦ_meas : ∀ ns, AEStronglyMeasurable (Φ ns) μk := fun ns => by
      have hcont : Continuous (Φ ns) := by
        dsimp only [Φ]
        exact ((continuous_const.mul (continuous_finset_prod _ fun i _ =>
          (orthoQHermite_continuous lam (ns i)).comp (continuous_apply i))).mul
          (continuous_finset_prod _ fun i _ =>
            (orthoQHermite_continuous lam (ms i)).comp (continuous_apply i)))
      exact hcont.aestronglyMeasurable
    let Bms : ℝ := (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1)
    have hBms_nn : 0 ≤ Bms := mul_nonneg (pow_nonneg (qHermiteConst_pos hl).le _)
      (Finset.prod_nonneg fun _ _ => by positivity)
    have htsum_lint : (∑' ns : Fin k → ℕ, ∫⁻ ys, ‖Φ ns ys‖ₑ ∂μk) ≠ ⊤ := by
      have hsum_maj : Summable (fun ns : Fin k → ℕ =>
          c.norm * (qHermiteConst lam) ^ k * Bms * ∏ i : Fin k, ((ns i : ℝ) + 1) * R⁻¹ ^ (ns i)) :=
        ((summable_prod_poly_geom 1 (inv_nonneg.mpr hR0.le) hRinv_lt).congr fun ns => by
          simp only [pow_one]).mul_left _
      have hbd : ∀ ns, (∫⁻ ys, ‖Φ ns ys‖ₑ ∂μk) ≤
          ENNReal.ofReal (c.norm * (qHermiteConst lam) ^ k * Bms * ∏ i : Fin k, ((ns i : ℝ) + 1) * R⁻¹ ^ (ns i)) := fun ns => by
        calc ∫⁻ ys, ‖Φ ns ys‖ₑ ∂μk
            ≤ ∫⁻ _ys, ENNReal.ofReal (c.norm * (qHermiteConst lam) ^ k * Bms *
                ∏ i : Fin k, ((ns i : ℝ) + 1) * R⁻¹ ^ (ns i)) ∂μk := by
              refine lintegral_mono_ae ((qLaw_pi_ae_mem_Icc hl k).mono fun ys hys => ?_)
              rw [Real.enorm_eq_ofReal_abs]
              refine ENNReal.ofReal_le_ofReal ?_
              dsimp only [Φ]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), Finset.abs_prod, Finset.abs_prod]
              have hexp1 : Real.exp (-((∑ i ∈ S, ns i : ℕ) : ℝ) * θ) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (∑ i ∈ S, ns i)])
              have hqC := c.orthoQHermite_inner_le hl hR.le ns
              have hEn : (∏ i : Fin k, |orthoQHermite lam (ns i) (ys i)|) ≤
                  (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1) := by
                calc ∏ i : Fin k, |orthoQHermite lam (ns i) (ys i)|
                    ≤ ∏ i : Fin k, (qHermiteConst lam * ((ns i : ℝ) + 1)) :=
                      Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => orthoQHermite_abs_le hl (ns i) (hys i)
                  _ = (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1) := by
                      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
              have hEm : (∏ i : Fin k, |orthoQHermite lam (ms i) (ys i)|) ≤ Bms := by
                calc ∏ i : Fin k, |orthoQHermite lam (ms i) (ys i)|
                    ≤ ∏ i : Fin k, (qHermiteConst lam * ((ms i : ℝ) + 1)) :=
                      Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => orthoQHermite_abs_le hl (ms i) (hys i)
                  _ = Bms := by dsimp only [Bms]; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
              calc _ ≤ (1 * (c.norm * R⁻¹ ^ (∑ i : Fin k, ns i))) *
                      ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1)) * Bms := by
                    refine mul_le_mul (mul_le_mul (mul_le_mul hexp1 hqC (abs_nonneg _) zero_le_one) hEn
                      (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                      (mul_nonneg zero_le_one (mul_nonneg (c.norm_nonneg hR0.le) (by positivity)))) hEm
                      (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                      (mul_nonneg (mul_nonneg zero_le_one (mul_nonneg (c.norm_nonneg hR0.le) (by positivity)))
                        (mul_nonneg (pow_nonneg (qHermiteConst_pos hl).le _) (Finset.prod_nonneg fun _ _ => by positivity)))
                _ = c.norm * (qHermiteConst lam) ^ k * Bms * ∏ i : Fin k, ((ns i : ℝ) + 1) * R⁻¹ ^ (ns i) := by
                    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
          _ = ENNReal.ofReal _ := by simp
      have hle : (∑' ns : Fin k → ℕ, ∫⁻ ys, ‖Φ ns ys‖ₑ ∂μk) ≤
          ENNReal.ofReal (∑' ns : Fin k → ℕ, c.norm * (qHermiteConst lam) ^ k * Bms *
            ∏ i : Fin k, ((ns i : ℝ) + 1) * R⁻¹ ^ (ns i)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun ns =>
          mul_nonneg (mul_nonneg (mul_nonneg (c.norm_nonneg hR0.le) (pow_nonneg (qHermiteConst_pos hl).le _))
            hBms_nn) (Finset.prod_nonneg fun _ _ => by positivity)) hsum_maj]
        exact ENNReal.tsum_le_tsum hbd
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have hrew : (fun ys : Fin k → ℝ =>
        markovKernelSubset hl S θ f ys *
        ∏ i : Fin k, orthoQHermite lam (ms i) (ys i)) = fun ys => ∑' ns, Φ ns ys := by
      funext ys; unfold markovKernelSubset; rw [← tsum_mul_right]
    change (∫ ys, markovKernelSubset hl S θ f ys * ∏ i : Fin k, orthoQHermite lam (ms i) (ys i) ∂μk) = _
    rw [hrew, integral_tsum hΦ_meas htsum_lint]
    rw [tsum_eq_single ms]
    · have hrew2 : Φ ms = fun ys =>
          (Real.exp (-((∑ i ∈ S, ms i : ℕ) : ℝ) * θ) * qHermiteCoeff hl f ms) *
            ∏ i : Fin k, (orthoQHermite lam (ms i) (ys i) * orthoQHermite lam (ms i) (ys i)) := by
        funext ys; dsimp only [Φ]; rw [mul_assoc, ← Finset.prod_mul_distrib]
      rw [hrew2, integral_const_mul]
      dsimp only [μk]
      rw [MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin k => μ)
        (fun i y => orthoQHermite lam (ms i) y * orthoQHermite lam (ms i) y)]
      simp [μ, orthoQHermite_orthog hl]
    · intro ns hne
      have hrew2 : Φ ns = fun ys =>
          (Real.exp (-((∑ i ∈ S, ns i : ℕ) : ℝ) * θ) * qHermiteCoeff hl f ns) *
            ∏ i : Fin k, (orthoQHermite lam (ns i) (ys i) * orthoQHermite lam (ms i) (ys i)) := by
        funext ys; dsimp only [Φ]; rw [mul_assoc, ← Finset.prod_mul_distrib]
      rw [hrew2, integral_const_mul]
      dsimp only [μk]
      rw [MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin k => μ)
        (fun i y => orthoQHermite lam (ns i) y * orthoQHermite lam (ms i) y)]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, ns i₀ ≠ ms i₀ := by
        by_contra hall; push_neg at hall; exact hne (funext hall)
      have h0 : (∫ y, orthoQHermite lam (ns i₀) y * orthoQHermite lam (ms i₀) y ∂μ) = 0 := by
        rw [orthoQHermite_orthog hl, if_neg hi₀]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0, mul_zero]
  change Real.exp (-((∑ i ∈ T, ms i : ℕ) : ℝ) * θ) * qHermiteCoeff hl (markovKernelSubset hl S θ f) ms *
      ∏ i : Fin k, orthoQHermite lam (ms i) (xs i) = _
  rw [hcoeff, ← mul_assoc, ← Real.exp_add, Finset.sum_union hdisj]
  congr 2; push_cast; ring

end PartialMarkov

/-! ### Part 2: Full-Endpoint `nativeFullA` (eq. 2), `nativeFullB` (eq. 4), and Pointwise Positivity -/

section FullEndpointKernels

/-- Full-endpoint one-`B` projection kernel `a_{θ, F}((x, z), (y, t))` (eq. (2)):
outer old endpoints `(z, t)` at indices `{0, 3}` are KEPT FIXED; `P_θ` acts ONLY on internal
old labels `{1, 2}` (Kill Criterion #4). -/
def nativeFullA {lam : ℝ} (hl : 0 < lam) (θ : ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ)
    (e e' : ℝ × ℝ) : ℝ :=
  let μ : Measure ℝ := qLaw hl
  let x := e.1; let z := e.2; let y := e'.1; let t := e'.2
  4 * ((∫ u, F x u x y ∂μ) + (∫ v, F x y v y ∂μ) +
    (∫ u, ∫ v, F x u v y *
      markovKernelSubset hl ({1, 2} : Finset (Fin 4)) θ (nativeQCumulantDensity hl (k := 4)) ![z, u, v, t]
      ∂μ ∂μ))

/-- Full-endpoint polarized pair kernel `b_{θ, F, H}((x, z), (y, t))` (eq. (4) & §4):
outer old endpoints `(z, t)` are KEPT FIXED; `P_θ` acts ONLY on internal old labels `{1,2,3}`,
`{0,1,3}`, `{1,2,4,5}` (Kill Criterion #4). -/
def nativeFullB {lam : ℝ} (hl : 0 < lam) (θ : ℝ) (F H : ℝ → ℝ → ℝ → ℝ → ℝ)
    (e e' : ℝ × ℝ) : ℝ :=
  let μ : Measure ℝ := qLaw hl
  let x := e.1; let z := e.2; let y := e'.1; let t := e'.2
  let I_pt := ∫ x₁, ∫ x₂, F x x₁ x₂ y * H x x₁ x₂ y ∂μ ∂μ
  let A1_pt := ∫ x₁, ∫ x₂, ∫ y₁, F x x₁ x₂ y * H x y₁ x₂ y *
    markovKernelSubset hl ({1, 2, 3} : Finset (Fin 4)) θ (nativeQCumulantDensity hl (k := 4)) ![z, x₁, x₂, y₁]
    ∂μ ∂μ ∂μ
  let A2_pt := ∫ x₁, ∫ x₂, ∫ y₂, F x x₁ x₂ y * H x x₁ y₂ y *
    markovKernelSubset hl ({0, 1, 3} : Finset (Fin 4)) θ (nativeQCumulantDensity hl (k := 4)) ![x₁, x₂, t, y₂]
    ∂μ ∂μ ∂μ
  let B_pt := ∫ x₁, ∫ x₂, ∫ y₁, ∫ y₂, F x x₁ x₂ y * H x y₁ y₂ y *
    markovKernelSubset hl ({1, 2, 4, 5} : Finset (Fin 6)) θ (nativeOmegaRaw hl) ![z, x₁, x₂, t, y₁, y₂]
    ∂μ ∂μ ∂μ ∂μ
  16 * (I_pt + A1_pt + A2_pt + B_pt)

/-- Exact `θ = 0` integration identity: integrating `nativeFullB hl 0 F H (x, x) (y, y)` over `μ²`
recovers `nativeFourTermForm hl 0 F H` identically. -/
theorem nativeFullB_zero_integral_eq_fourTermForm {lam : ℝ} (hl : 0 < lam)
    {F H : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun xs : Fin 4 → ℝ => F (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hH : ContinuousOn (fun xs : Fin 4 → ℝ => H (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∫ x, ∫ y, nativeFullB hl 0 F H (x, x) (y, y) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) =
      nativeFourTermForm hl 0 F H := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  have hK4_c := (nativeQCumulant_chebRep hl 4).continuousOn_Icc hl (chebR_gt_one hl)
  have hOm_c := (nativeOmegaRaw_chebRep hl).continuousOn_Icc hl (chebR_gt_one hl)
  -- Express each of the 4 terms as a curried `qLaw^n` integral via `pi_integral_fin*_curried` + `qLaw_pi_perm_eq`!
  have hI_c : ContinuousOn (fun xs : Fin 4 → ℝ => F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => I) := hF.mul hH
  have hA1_c : ContinuousOn (fun xs : Fin 5 → ℝ =>
      F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 2) (xs 3) * nativeQCumulantDensity hl ![xs 0, xs 1, xs 2, xs 4])
      (Set.pi Set.univ fun _ : Fin 5 => I) :=
    ((continuousOn_quad_coord_Icc 0 1 2 3 hF).mul (continuousOn_quad_coord_Icc 0 4 2 3 hH)).mul
      (continuousOn_vec4_Icc 0 1 2 4 hK4_c)
  have hA2_c : ContinuousOn (fun xs : Fin 5 → ℝ =>
      F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 1) (xs 4) (xs 3) * nativeQCumulantDensity hl ![xs 1, xs 2, xs 3, xs 4])
      (Set.pi Set.univ fun _ : Fin 5 => I) :=
    ((continuousOn_quad_coord_Icc 0 1 2 3 hF).mul (continuousOn_quad_coord_Icc 0 1 4 3 hH)).mul
      (continuousOn_vec4_Icc 1 2 3 4 hK4_c)
  have hB_c : ContinuousOn (fun xs : Fin 6 → ℝ =>
      F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 5) (xs 3) * nativeOmegaRaw hl ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5])
      (Set.pi Set.univ fun _ : Fin 6 => I) := by
    have hOm' : ContinuousOn (fun xs : Fin 6 → ℝ => nativeOmegaRaw hl ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5])
        (Set.pi Set.univ fun _ : Fin 6 => I) :=
      hOm_c.congr fun xs _ => congrArg (nativeOmegaRaw hl) (by funext i; fin_cases i <;> rfl)
    exact ((continuousOn_quad_coord_Icc 0 1 2 3 hF).mul (continuousOn_quad_coord_Icc 0 4 5 3 hH)).mul hOm'
  -- Helper: pull `∫ y` past `∫ x₁, ∫ x₂, ...` via `qLaw_integral_swap`!
  -- Actually, even cleaner: rewrite the 4 inner terms of `nativeFullB` as continuous functions on `I × I`,
  -- split the outer `∫ x, ∫ y`, and swap `y` into position 3 in each term!
  let fI (x y : ℝ) : ℝ := ∫ x₁, ∫ x₂, F x x₁ x₂ y * H x x₁ x₂ y ∂μ ∂μ
  let fA1 (x y : ℝ) : ℝ := ∫ x₁, ∫ x₂, ∫ y₁, F x x₁ x₂ y * H x y₁ x₂ y *
    nativeQCumulantDensity hl ![x, x₁, x₂, y₁] ∂μ ∂μ ∂μ
  let fA2 (x y : ℝ) : ℝ := ∫ x₁, ∫ x₂, ∫ y₂, F x x₁ x₂ y * H x x₁ y₂ y *
    nativeQCumulantDensity hl ![x₁, x₂, y, y₂] ∂μ ∂μ ∂μ
  let fB (x y : ℝ) : ℝ := ∫ x₁, ∫ x₂, ∫ y₁, ∫ y₂, F x x₁ x₂ y * H x y₁ y₂ y *
    nativeOmegaRaw hl ![x, x₁, x₂, y, y₁, y₂] ∂μ ∂μ ∂μ ∂μ
  have hcomp3 : ∀ {g : ℝ → ℝ → ℝ → ℝ → ℝ},
      ContinuousOn (fun xs : Fin 4 → ℝ => g (xs 0) (xs 1) (xs 2) (xs 3)) (Set.pi Set.univ fun _ : Fin 4 => I) →
      ContinuousOn (fun p : (ℝ × ℝ) × ℝ => ∫ b, g p.1.1 p.2 b p.1.2 ∂μ) ((I ×ˢ I) ×ˢ I) := fun {g} hg => by
    have h4 : ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × ℝ => g q.1.1.1 q.1.2 q.2 q.1.1.2) (((I ×ˢ I) ×ˢ I) ×ˢ I) := by
      have hm : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => (![q.1.1.1, q.1.2, q.2, q.1.1.2] : Fin 4 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
      exact (hg.comp hm.continuousOn fun q hq i _ => by fin_cases i; exact hq.1.1.1; exact hq.1.2; exact hq.2; exact hq.1.1.2).congr fun _ _ => rfl
    exact qLaw_integral_continuousOn hl ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc) h4
  have hfI_c : ContinuousOn (fun p : ℝ × ℝ => fI p.1 p.2) (I ×ˢ I) :=
    qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc)
      (hcomp3 (g := fun x₀ x₁ x₂ x₃ => F x₀ x₁ x₂ x₃ * H x₀ x₁ x₂ x₃) hI_c)
  have hfA1_c : ContinuousOn (fun p : ℝ × ℝ => fA1 p.1 p.2) (I ×ˢ I) := by
    have h5 : ContinuousOn (fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
        F q.1.1.1.1 q.1.1.2 q.1.2 q.1.1.1.2 * H q.1.1.1.1 q.2 q.1.2 q.1.1.1.2 *
          nativeQCumulantDensity hl ![q.1.1.1.1, q.1.1.2, q.1.2, q.2]) ((((I ×ˢ I) ×ˢ I) ×ˢ I) ×ˢ I) := by
      have hm : Continuous (fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => (![q.1.1.1.1, q.1.1.2, q.1.2, q.1.1.1.2, q.2] : Fin 5 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
      exact (hA1_c.comp hm.continuousOn fun q hq i _ => by
        fin_cases i; exact hq.1.1.1.1; exact hq.1.1.2; exact hq.1.2; exact hq.1.1.1.2; exact hq.2).congr fun _ _ => rfl
    have hIc : IsCompact I := isCompact_Icc
    have h4 := qLaw_integral_continuousOn hl (((hIc.prod hIc).prod hIc).prod hIc)
      (g := fun p y₁ => F p.1.1.1 p.1.2 p.2 p.1.1.2 * H p.1.1.1 y₁ p.2 p.1.1.2 *
        nativeQCumulantDensity hl ![p.1.1.1, p.1.2, p.2, y₁]) h5
    have h3 := qLaw_integral_continuousOn hl ((hIc.prod hIc).prod hIc)
      (g := fun p x₂ => ∫ y₁, F p.1.1 p.2 x₂ p.1.2 * H p.1.1 y₁ x₂ p.1.2 *
        nativeQCumulantDensity hl ![p.1.1, p.2, x₂, y₁] ∂μ) h4
    exact qLaw_integral_continuousOn hl (hIc.prod hIc)
      (g := fun p x₁ => ∫ x₂, ∫ y₁, F p.1 x₁ x₂ p.2 * H p.1 y₁ x₂ p.2 *
        nativeQCumulantDensity hl ![p.1, x₁, x₂, y₁] ∂μ ∂μ) h3
  have hfA2_c : ContinuousOn (fun p : ℝ × ℝ => fA2 p.1 p.2) (I ×ˢ I) := by
    have h5 : ContinuousOn (fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
        F q.1.1.1.1 q.1.1.2 q.1.2 q.1.1.1.2 * H q.1.1.1.1 q.1.1.2 q.2 q.1.1.1.2 *
          nativeQCumulantDensity hl ![q.1.1.2, q.1.2, q.1.1.1.2, q.2]) ((((I ×ˢ I) ×ˢ I) ×ˢ I) ×ˢ I) := by
      have hm : Continuous (fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => (![q.1.1.1.1, q.1.1.2, q.1.2, q.1.1.1.2, q.2] : Fin 5 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
      exact (hA2_c.comp hm.continuousOn fun q hq i _ => by
        fin_cases i; exact hq.1.1.1.1; exact hq.1.1.2; exact hq.1.2; exact hq.1.1.1.2; exact hq.2).congr fun _ _ => rfl
    have hIc : IsCompact I := isCompact_Icc
    have h4 := qLaw_integral_continuousOn hl (((hIc.prod hIc).prod hIc).prod hIc)
      (g := fun p y₂ => F p.1.1.1 p.1.2 p.2 p.1.1.2 * H p.1.1.1 p.1.2 y₂ p.1.1.2 *
        nativeQCumulantDensity hl ![p.1.2, p.2, p.1.1.2, y₂]) h5
    have h3 := qLaw_integral_continuousOn hl ((hIc.prod hIc).prod hIc)
      (g := fun p x₂ => ∫ y₂, F p.1.1 p.2 x₂ p.1.2 * H p.1.1 p.2 y₂ p.1.2 *
        nativeQCumulantDensity hl ![p.2, x₂, p.1.2, y₂] ∂μ) h4
    exact qLaw_integral_continuousOn hl (hIc.prod hIc)
      (g := fun p x₁ => ∫ x₂, ∫ y₂, F p.1 x₁ x₂ p.2 * H p.1 x₁ y₂ p.2 *
        nativeQCumulantDensity hl ![x₁, x₂, p.2, y₂] ∂μ ∂μ) h3
  have hfB_c : ContinuousOn (fun p : ℝ × ℝ => fB p.1 p.2) (I ×ˢ I) := by
    have h6 : ContinuousOn (fun q : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ =>
        F q.1.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.1.1.1.2 * H q.1.1.1.1.1 q.1.2 q.2 q.1.1.1.1.2 *
          nativeOmegaRaw hl ![q.1.1.1.1.1, q.1.1.1.2, q.1.1.2, q.1.1.1.1.2, q.1.2, q.2])
        (((((I ×ˢ I) ×ˢ I) ×ˢ I) ×ˢ I) ×ˢ I) := by
      have hm : Continuous (fun q : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ =>
          (![q.1.1.1.1.1, q.1.1.1.2, q.1.1.2, q.1.1.1.1.2, q.1.2, q.2] : Fin 6 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
      exact (hB_c.comp hm.continuousOn fun q hq i _ => by
        fin_cases i; exact hq.1.1.1.1.1; exact hq.1.1.1.2; exact hq.1.1.2; exact hq.1.1.1.1.2; exact hq.1.2; exact hq.2).congr fun _ _ => rfl
    have hIc : IsCompact I := isCompact_Icc
    have h5 := qLaw_integral_continuousOn hl ((((hIc.prod hIc).prod hIc).prod hIc).prod hIc)
      (g := fun p y₂ => F p.1.1.1.1 p.1.1.2 p.1.2 p.1.1.1.2 * H p.1.1.1.1 p.2 y₂ p.1.1.1.2 *
        nativeOmegaRaw hl ![p.1.1.1.1, p.1.1.2, p.1.2, p.1.1.1.2, p.2, y₂]) h6
    have h4 := qLaw_integral_continuousOn hl (((hIc.prod hIc).prod hIc).prod hIc)
      (g := fun p y₁ => ∫ y₂, F p.1.1.1 p.1.2 p.2 p.1.1.2 * H p.1.1.1 y₁ y₂ p.1.1.2 *
        nativeOmegaRaw hl ![p.1.1.1, p.1.2, p.2, p.1.1.2, y₁, y₂] ∂μ) h5
    have h3 := qLaw_integral_continuousOn hl ((hIc.prod hIc).prod hIc)
      (g := fun p x₂ => ∫ y₁, ∫ y₂, F p.1.1 p.2 x₂ p.1.2 * H p.1.1 y₁ y₂ p.1.2 *
        nativeOmegaRaw hl ![p.1.1, p.2, x₂, p.1.2, y₁, y₂] ∂μ ∂μ) h4
    exact qLaw_integral_continuousOn hl (hIc.prod hIc)
      (g := fun p x₁ => ∫ x₂, ∫ y₁, ∫ y₂, F p.1 x₁ x₂ p.2 * H p.1 y₁ y₂ p.2 *
        nativeOmegaRaw hl ![p.1, x₁, x₂, p.2, y₁, y₂] ∂μ ∂μ ∂μ) h3
  -- Relate `nativeFullB hl 0 F H (x, x) (y, y)` to `16 * (fI x y + fA1 x y + fA2 x y + fB x y)` on `I × I`
  have hpt : ∀ x ∈ I, ∀ y ∈ I,
      nativeFullB hl 0 F H (x, x) (y, y) = 16 * (fI x y + fA1 x y + fA2 x y + fB x y) := by
    intro x hx y hy
    have h1 : (∫ x₁, ∫ x₂, ∫ y₁, F x x₁ x₂ y * H x y₁ x₂ y *
          markovKernelSubset hl ({1, 2, 3} : Finset (Fin 4)) 0 (nativeQCumulantDensity hl) ![x, x₁, x₂, y₁] ∂μ ∂μ ∂μ) =
        fA1 x y := by
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₁ hx₁ => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₂ hx₂ => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun y₁ hy₁ => ?_)
      dsimp only
      rw [markovKernelSubset_zero hl _ (chebR_gt_one hl) (nativeQCumulant_chebRep hl 4) (fun i => by
        fin_cases i; exact hx; exact hx₁; exact hx₂; exact hy₁)]
    have h2 : (∫ x₁, ∫ x₂, ∫ y₂, F x x₁ x₂ y * H x x₁ y₂ y *
          markovKernelSubset hl ({0, 1, 3} : Finset (Fin 4)) 0 (nativeQCumulantDensity hl) ![x₁, x₂, y, y₂] ∂μ ∂μ ∂μ) =
        fA2 x y := by
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₁ hx₁ => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₂ hx₂ => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun y₂ hy₂ => ?_)
      dsimp only
      rw [markovKernelSubset_zero hl _ (chebR_gt_one hl) (nativeQCumulant_chebRep hl 4) (fun i => by
        fin_cases i; exact hx₁; exact hx₂; exact hy; exact hy₂)]
    have h3 : (∫ x₁, ∫ x₂, ∫ y₁, ∫ y₂, F x x₁ x₂ y * H x y₁ y₂ y *
          markovKernelSubset hl ({1, 2, 4, 5} : Finset (Fin 6)) 0 (nativeOmegaRaw hl) ![x, x₁, x₂, y, y₁, y₂] ∂μ ∂μ ∂μ ∂μ) =
        fB x y := by
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₁ hx₁ => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₂ hx₂ => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun y₁ hy₁ => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun y₂ hy₂ => ?_)
      dsimp only
      rw [markovKernelSubset_zero hl _ (chebR_gt_one hl) (nativeOmegaRaw_chebRep hl) (fun i => by
        fin_cases i; exact hx; exact hx₁; exact hx₂; exact hy; exact hy₁; exact hy₂)]
    dsimp only [nativeFullB]
    rw [h1, h2, h3]
  have houter_eq : (∫ x, ∫ y, nativeFullB hl 0 F H (x, x) (y, y) ∂μ ∂μ) =
      16 * ((∫ x, ∫ y, fI x y ∂μ ∂μ) + (∫ x, ∫ y, fA1 x y ∂μ ∂μ) +
        (∫ x, ∫ y, fA2 x y ∂μ ∂μ) + (∫ x, ∫ y, fB x y ∂μ ∂μ)) := by
    have hinner : ∀ x ∈ I, (∫ y, nativeFullB hl 0 F H (x, x) (y, y) ∂μ) =
        16 * ((∫ y, fI x y ∂μ) + (∫ y, fA1 x y ∂μ) + (∫ y, fA2 x y ∂μ) + (∫ y, fB x y ∂μ)) := fun x hx => by
      have hae := (qLaw_ae_mem_Icc hl).mono fun y hy => hpt x hx y hy
      rw [integral_congr_ae hae, integral_const_mul]
      have h1 : Integrable (fun y => fI x y) μ := qLaw_integrable_of_continuousOn hl (hfI_c.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hx, hy⟩)
      have h2 : Integrable (fun y => fA1 x y) μ := qLaw_integrable_of_continuousOn hl (hfA1_c.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hx, hy⟩)
      have h3 : Integrable (fun y => fA2 x y) μ := qLaw_integrable_of_continuousOn hl (hfA2_c.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hx, hy⟩)
      have h4 : Integrable (fun y => fB x y) μ := qLaw_integrable_of_continuousOn hl (hfB_c.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hx, hy⟩)
      rw [integral_add (f := fun y => fI x y + fA1 x y + fA2 x y) ((h1.add h2).add h3) h4,
        integral_add (f := fun y => fI x y + fA1 x y) (h1.add h2) h3, integral_add h1 h2]
    rw [integral_congr_ae ((qLaw_ae_mem_Icc hl).mono hinner), integral_const_mul]
    have h1 : Integrable (fun x => ∫ y, fI x y ∂μ) μ := qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hfI_c)
    have h2 : Integrable (fun x => ∫ y, fA1 x y ∂μ) μ := qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hfA1_c)
    have h3 : Integrable (fun x => ∫ y, fA2 x y ∂μ) μ := qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hfA2_c)
    have h4 : Integrable (fun x => ∫ y, fB x y ∂μ) μ := qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hfB_c)
    rw [integral_add (f := fun x => (∫ y, fI x y ∂μ) + (∫ y, fA1 x y ∂μ) + (∫ y, fA2 x y ∂μ)) ((h1.add h2).add h3) h4,
      integral_add (f := fun x => (∫ y, fI x y ∂μ) + (∫ y, fA1 x y ∂μ)) (h1.add h2) h3, integral_add h1 h2]
  rw [houter_eq]
  unfold nativeFourTermForm
  -- Match each of the 4 integrals by `pi_integral_fin*_curried` + `qLaw_pi_perm_eq`!
  have hmatchI : (∫ x, ∫ y, fI x y ∂μ ∂μ) =
      ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, F x₀ x₁ x₂ x₃ * H x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ ∂μ := by
    let σ : Equiv.Perm (Fin 4) := ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩
    have hcσ : ContinuousOn (fun xs : Fin 4 → ℝ => F (xs 0) (xs 2) (xs 3) (xs 1) * H (xs 0) (xs 2) (xs 3) (xs 1))
        (Set.pi Set.univ fun _ : Fin 4 => I) :=
      (continuousOn_quad_coord_Icc 0 2 3 1 hF).mul (continuousOn_quad_coord_Icc 0 2 3 1 hH)
    dsimp only [fI]
    rw [← pi_integral_fin4_curried hl (f := fun x y x₁ x₂ => F x x₁ x₂ y * H x x₁ x₂ y) hcσ,
        ← pi_integral_fin4_curried hl (f := fun x₀ x₁ x₂ x₃ => F x₀ x₁ x₂ x₃ * H x₀ x₁ x₂ x₃) hI_c,
        ← qLaw_pi_perm_eq hl σ]
    rfl
  have hmatchA1 : (∫ x, ∫ y, fA1 x y ∂μ ∂μ) =
      ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁, F x₀ x₁ x₂ x₃ * H x₀ y₁ x₂ x₃ * nativeK4Theta hl 0 ![x₀, x₁, x₂, y₁]
        ∂μ ∂μ ∂μ ∂μ ∂μ := by
    let σ : Equiv.Perm (Fin 5) := ⟨![0, 3, 1, 2, 4], ![0, 2, 3, 1, 4], by decide, by decide⟩
    have hcσ : ContinuousOn (fun xs : Fin 5 → ℝ =>
        F (xs 0) (xs 2) (xs 3) (xs 1) * H (xs 0) (xs 4) (xs 3) (xs 1) * nativeQCumulantDensity hl ![xs 0, xs 2, xs 3, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc 0 2 3 1 hF).mul (continuousOn_quad_coord_Icc 0 4 3 1 hH)).mul
        (continuousOn_vec4_Icc 0 2 3 4 hK4_c)
    have hK0_c : ContinuousOn (nativeK4Theta hl 0) (Set.pi Set.univ fun _ : Fin 4 => I) :=
      hK4_c.congr fun xs hxs => nativeK4Theta_zero hl (fun i => hxs i (Set.mem_univ _))
    have hA1_0c : ContinuousOn (fun xs : Fin 5 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 2) (xs 3) * nativeK4Theta hl 0 ![xs 0, xs 1, xs 2, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF).mul (continuousOn_quad_coord_Icc 0 4 2 3 hH)).mul
        (continuousOn_vec4_Icc 0 1 2 4 hK0_c)
    dsimp only [fA1]
    rw [← pi_integral_fin5_curried hl (f := fun x y x₁ x₂ y₁ => F x x₁ x₂ y * H x y₁ x₂ y * nativeQCumulantDensity hl ![x, x₁, x₂, y₁]) hcσ,
        ← pi_integral_fin5_curried hl (f := fun x₀ x₁ x₂ x₃ y₁ => F x₀ x₁ x₂ x₃ * H x₀ y₁ x₂ x₃ * nativeK4Theta hl 0 ![x₀, x₁, x₂, y₁]) hA1_0c,
        ← qLaw_pi_perm_eq hl σ]
    refine integral_congr_ae ((qLaw_pi_ae_mem_Icc hl 5).mono fun xs hxs => ?_)
    have h4 : ∀ i : Fin 4, (![xs 0, xs 1, xs 2, xs 4] : Fin 4 → ℝ) i ∈ I := fun i => by
      fin_cases i; exact hxs 0; exact hxs 1; exact hxs 2; exact hxs 4
    change F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 2) (xs 3) * nativeQCumulantDensity hl ![xs 0, xs 1, xs 2, xs 4] =
      F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 2) (xs 3) * nativeK4Theta hl 0 ![xs 0, xs 1, xs 2, xs 4]
    rw [nativeK4Theta_zero hl h4]
  have hmatchA2 : (∫ x, ∫ y, fA2 x y ∂μ ∂μ) =
      ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₂, F x₀ x₁ x₂ x₃ * H x₀ x₁ y₂ x₃ * nativeK4Theta hl 0 ![x₁, x₂, x₃, y₂]
        ∂μ ∂μ ∂μ ∂μ ∂μ := by
    let σ : Equiv.Perm (Fin 5) := ⟨![0, 3, 1, 2, 4], ![0, 2, 3, 1, 4], by decide, by decide⟩
    have hcσ : ContinuousOn (fun xs : Fin 5 → ℝ =>
        F (xs 0) (xs 2) (xs 3) (xs 1) * H (xs 0) (xs 2) (xs 4) (xs 1) * nativeQCumulantDensity hl ![xs 2, xs 3, xs 1, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc 0 2 3 1 hF).mul (continuousOn_quad_coord_Icc 0 2 4 1 hH)).mul
        (continuousOn_vec4_Icc 2 3 1 4 hK4_c)
    have hK0_c : ContinuousOn (nativeK4Theta hl 0) (Set.pi Set.univ fun _ : Fin 4 => I) :=
      hK4_c.congr fun xs hxs => nativeK4Theta_zero hl (fun i => hxs i (Set.mem_univ _))
    have hA2_0c : ContinuousOn (fun xs : Fin 5 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 1) (xs 4) (xs 3) * nativeK4Theta hl 0 ![xs 1, xs 2, xs 3, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF).mul (continuousOn_quad_coord_Icc 0 1 4 3 hH)).mul
        (continuousOn_vec4_Icc 1 2 3 4 hK0_c)
    dsimp only [fA2]
    rw [← pi_integral_fin5_curried hl (f := fun x y x₁ x₂ y₂ => F x x₁ x₂ y * H x x₁ y₂ y * nativeQCumulantDensity hl ![x₁, x₂, y, y₂]) hcσ,
        ← pi_integral_fin5_curried hl (f := fun x₀ x₁ x₂ x₃ y₂ => F x₀ x₁ x₂ x₃ * H x₀ x₁ y₂ x₃ * nativeK4Theta hl 0 ![x₁, x₂, x₃, y₂]) hA2_0c,
        ← qLaw_pi_perm_eq hl σ]
    refine integral_congr_ae ((qLaw_pi_ae_mem_Icc hl 5).mono fun xs hxs => ?_)
    have h4 : ∀ i : Fin 4, (![xs 1, xs 2, xs 3, xs 4] : Fin 4 → ℝ) i ∈ I := fun i => by
      fin_cases i; exact hxs 1; exact hxs 2; exact hxs 3; exact hxs 4
    change F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 1) (xs 4) (xs 3) * nativeQCumulantDensity hl ![xs 1, xs 2, xs 3, xs 4] =
      F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 1) (xs 4) (xs 3) * nativeK4Theta hl 0 ![xs 1, xs 2, xs 3, xs 4]
    rw [nativeK4Theta_zero hl h4]
  have hmatchB : (∫ x, ∫ y, fB x y ∂μ ∂μ) =
      ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁, ∫ y₂, F x₀ x₁ x₂ x₃ * H x₀ y₁ y₂ x₃ * nativeOmegaTheta hl 0 ![x₀, x₁, x₂, x₃, y₁, y₂]
        ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ := by
    let σ : Equiv.Perm (Fin 6) := ⟨![0, 3, 1, 2, 4, 5], ![0, 2, 3, 1, 4, 5], by decide, by decide⟩
    have hcσ : ContinuousOn (fun xs : Fin 6 → ℝ =>
        F (xs 0) (xs 2) (xs 3) (xs 1) * H (xs 0) (xs 4) (xs 5) (xs 1) * nativeOmegaRaw hl ![xs 0, xs 2, xs 3, xs 1, xs 4, xs 5])
        (Set.pi Set.univ fun _ : Fin 6 => I) := by
      have hm : Continuous (fun xs : Fin 6 → ℝ => (![xs 0, xs 2, xs 3, xs 1, xs 4, xs 5] : Fin 6 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> exact continuous_apply _
      have hOmσ : ContinuousOn (fun xs : Fin 6 → ℝ => nativeOmegaRaw hl ![xs 0, xs 2, xs 3, xs 1, xs 4, xs 5])
          (Set.pi Set.univ fun _ : Fin 6 => I) :=
        (hOm_c.comp hm.continuousOn fun xs hxs i _ => by fin_cases i <;> exact hxs _ (Set.mem_univ _)).congr fun _ _ => rfl
      exact ((continuousOn_quad_coord_Icc 0 2 3 1 hF).mul (continuousOn_quad_coord_Icc 0 4 5 1 hH)).mul hOmσ
    have hOm0_c : ContinuousOn (fun xs : Fin 6 → ℝ => nativeOmegaTheta hl 0 ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5])
        (Set.pi Set.univ fun _ : Fin 6 => I) :=
      hOm_c.congr fun xs hxs => by
        have h6 : (![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] : Fin 6 → ℝ) = xs := by funext i; fin_cases i <;> rfl
        rw [h6, nativeOmegaTheta_zero hl (fun i => hxs i (Set.mem_univ _))]
    have hB_0c : ContinuousOn (fun xs : Fin 6 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 5) (xs 3) * nativeOmegaTheta hl 0 ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5])
        (Set.pi Set.univ fun _ : Fin 6 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF).mul (continuousOn_quad_coord_Icc 0 4 5 3 hH)).mul hOm0_c
    dsimp only [fB]
    rw [← pi_integral_fin6_curried hl (f := fun x y x₁ x₂ y₁ y₂ => F x x₁ x₂ y * H x y₁ y₂ y * nativeOmegaRaw hl ![x, x₁, x₂, y, y₁, y₂]) hcσ,
        ← pi_integral_fin6_curried hl (f := fun x₀ x₁ x₂ x₃ y₁ y₂ => F x₀ x₁ x₂ x₃ * H x₀ y₁ y₂ x₃ * nativeOmegaTheta hl 0 ![x₀, x₁, x₂, x₃, y₁, y₂]) hB_0c,
        ← qLaw_pi_perm_eq hl σ]
    refine integral_congr_ae ((qLaw_pi_ae_mem_Icc hl 6).mono fun xs hxs => ?_)
    have h6 : (![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] : Fin 6 → ℝ) = xs := by funext i; fin_cases i <;> rfl
    change F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 5) (xs 3) * nativeOmegaRaw hl ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] =
      F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 5) (xs 3) * nativeOmegaTheta hl 0 ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5]
    rw [h6, nativeOmegaTheta_zero hl hxs]
  rw [hmatchI, hmatchA1, hmatchA2, hmatchB]

/-- Uniform approximation on `[-a, a]⁴` by finite sums of products of 4 real polynomials. -/
def SepPolyApprox4 {lam : ℝ} (hl : 0 < lam) (F : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (ι : Type) (_ : Fintype ι) (P₀ P₁ P₂ P₃ : ι → Polynomial ℝ),
    ∀ x₀ x₁ x₂ x₃ : ℝ,
      x₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      x₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      x₃ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      |(∑ j : ι, (P₀ j).eval x₀ * (P₁ j).eval x₁ * (P₂ j).eval x₂ * (P₃ j).eval x₃) - F x₀ x₁ x₂ x₃| ≤ δ

theorem SepPolyApprox4.continuousOn {lam : ℝ} (hl : 0 < lam) {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : SepPolyApprox4 hl F) :
    ContinuousOn (fun xs : Fin 4 → ℝ => F (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  let S := Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  rw [Metric.continuousOn_iff]
  intro xs hxs ε hε
  obtain ⟨ι, hfin, P₀, P₁, P₂, P₃, happrox⟩ := hF (ε / 3) (by positivity)
  let G : (Fin 4 → ℝ) → ℝ := fun ys =>
    ∑ j : ι, (P₀ j).eval (ys 0) * (P₁ j).eval (ys 1) * (P₂ j).eval (ys 2) * (P₃ j).eval (ys 3)
  have hGc : Continuous G := by
    refine continuous_finset_sum Finset.univ fun j _ => ?_
    exact ((((Polynomial.continuous _).comp (continuous_apply 0)).mul
      ((Polynomial.continuous _).comp (continuous_apply 1))).mul
      ((Polynomial.continuous _).comp (continuous_apply 2))).mul
      ((Polynomial.continuous _).comp (continuous_apply 3))
  obtain ⟨δ, hδ, hGdist⟩ := Metric.continuousAt_iff.mp hGc.continuousAt (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun ys hys hd => ?_⟩
  have h1 := happrox (ys 0) (ys 1) (ys 2) (ys 3) (hys 0 (Set.mem_univ _)) (hys 1 (Set.mem_univ _))
    (hys 2 (Set.mem_univ _)) (hys 3 (Set.mem_univ _))
  have h2 := happrox (xs 0) (xs 1) (xs 2) (xs 3) (hxs 0 (Set.mem_univ _)) (hxs 1 (Set.mem_univ _))
    (hxs 2 (Set.mem_univ _)) (hxs 3 (Set.mem_univ _))
  have h3 : |G ys - G xs| < ε / 3 := by simpa [Real.dist_eq] using hGdist hd
  rw [Real.dist_eq]
  have := abs_add_le (F (ys 0) (ys 1) (ys 2) (ys 3) - G ys) (G ys - G xs)
  have := abs_add_le (F (ys 0) (ys 1) (ys 2) (ys 3) - G xs) (G xs - F (xs 0) (xs 1) (xs 2) (xs 3))
  have hsub1 : |F (ys 0) (ys 1) (ys 2) (ys 3) - G ys| ≤ ε / 3 := by rwa [abs_sub_comm]
  linarith [abs_sub_le (F (ys 0) (ys 1) (ys 2) (ys 3)) (G ys) (F (xs 0) (xs 1) (xs 2) (xs 3)),
    abs_sub_le (G ys) (G xs) (F (xs 0) (xs 1) (xs 2) (xs 3))]

/-- Product of 4 continuous 1D functions is `SepPolyApprox4` (by 1D Weierstrass `exists_polynomial_near_of_continuousOn`). -/
theorem sepPolyApprox4_of_prod4 {lam : ℝ} (hl : 0 < lam) {f₀ f₁ f₂ f₃ : ℝ → ℝ}
    (h₀ : ContinuousOn f₀ (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (h₁ : ContinuousOn f₁ (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (h₂ : ContinuousOn f₂ (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (h₃ : ContinuousOn f₃ (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    SepPolyApprox4 hl (fun x₀ x₁ x₂ x₃ => f₀ x₀ * f₁ x₁ * f₂ x₂ * f₃ x₃) := by
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn h₀
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn h₁
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn h₂
  obtain ⟨M₃, hM₃⟩ := isCompact_Icc.exists_bound_of_continuousOn h₃
  let B := max (max (max M₀ M₁) (max M₂ M₃)) 0 + 1
  have hB : 1 ≤ B := by dsimp only [B]; linarith [le_max_right (max (max M₀ M₁) (max M₂ M₃)) 0]
  have hbf : ∀ x ∈ I, |f₀ x| ≤ B ∧ |f₁ x| ≤ B ∧ |f₂ x| ≤ B ∧ |f₃ x| ≤ B := fun x hx => by
    have a0 := hM₀ x hx; have a1 := hM₁ x hx; have a2 := hM₂ x hx; have a3 := hM₃ x hx
    rw [Real.norm_eq_abs] at a0 a1 a2 a3
    dsimp only [B]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [le_max_left M₀ M₁, le_max_right M₀ M₁, le_max_left M₂ M₃,
      le_max_right M₂ M₃, le_max_left (max M₀ M₁) (max M₂ M₃), le_max_right (max M₀ M₁) (max M₂ M₃),
      le_max_left (max (max M₀ M₁) (max M₂ M₃)) 0]
  intro δ hδ
  let ε := min 1 (δ / (4 * (B + 1) ^ 3))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hδ (by positivity))
  obtain ⟨p₀, hp₀⟩ := exists_polynomial_near_of_continuousOn _ _ f₀ h₀ ε hε
  obtain ⟨p₁, hp₁⟩ := exists_polynomial_near_of_continuousOn _ _ f₁ h₁ ε hε
  obtain ⟨p₂, hp₂⟩ := exists_polynomial_near_of_continuousOn _ _ f₂ h₂ ε hε
  obtain ⟨p₃, hp₃⟩ := exists_polynomial_near_of_continuousOn _ _ f₃ h₃ ε hε
  refine ⟨Unit, inferInstance, fun _ => p₀, fun _ => p₁, fun _ => p₂, fun _ => p₃, ?_⟩
  intro x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have b0 := (hbf x₀ hx₀).1; have b1 := (hbf x₁ hx₁).2.1; have b2 := (hbf x₂ hx₂).2.2.1; have b3 := (hbf x₃ hx₃).2.2.2
  have d0 := (hp₀ x₀ hx₀).le; have d1 := (hp₁ x₁ hx₁).le; have d2 := (hp₂ x₂ hx₂).le; have d3 := (hp₃ x₃ hx₃).le
  have hε1 : ε ≤ 1 := min_le_left _ _
  have bp0 : |p₀.eval x₀| ≤ B + 1 := by linarith [abs_sub_abs_le_abs_sub (p₀.eval x₀) (f₀ x₀)]
  have bp1 : |p₁.eval x₁| ≤ B + 1 := by linarith [abs_sub_abs_le_abs_sub (p₁.eval x₁) (f₁ x₁)]
  have bp2 : |p₂.eval x₂| ≤ B + 1 := by linarith [abs_sub_abs_le_abs_sub (p₂.eval x₂) (f₂ x₂)]
  have hB1 : 0 < B + 1 := by positivity
  have htelesc : p₀.eval x₀ * p₁.eval x₁ * p₂.eval x₂ * p₃.eval x₃ - f₀ x₀ * f₁ x₁ * f₂ x₂ * f₃ x₃ =
      (p₀.eval x₀ - f₀ x₀) * (f₁ x₁ * f₂ x₂ * f₃ x₃) +
      (p₀.eval x₀) * (p₁.eval x₁ - f₁ x₁) * (f₂ x₂ * f₃ x₃) +
      (p₀.eval x₀ * p₁.eval x₁) * (p₂.eval x₂ - f₂ x₂) * f₃ x₃ +
      (p₀.eval x₀ * p₁.eval x₁ * p₂.eval x₂) * (p₃.eval x₃ - f₃ x₃) := by ring
  rw [htelesc]
  have habs4 : ∀ u₁ u₂ u₃ u₄ : ℝ, |u₁ + u₂ + u₃ + u₄| ≤ |u₁| + |u₂| + |u₃| + |u₄| := fun u₁ u₂ u₃ u₄ =>
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  refine (habs4 _ _ _ _).trans ?_
  have t1 : |(p₀.eval x₀ - f₀ x₀) * (f₁ x₁ * f₂ x₂ * f₃ x₃)| ≤ ε * (B + 1) ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul]
    have h123 : |f₁ x₁| * |f₂ x₂| * |f₃ x₃| ≤ (B + 1) ^ 3 := by
      have h12 : |f₁ x₁| * |f₂ x₂| ≤ (B + 1) ^ 2 := by rw [sq]; exact mul_le_mul (by linarith) (by linarith) (abs_nonneg _) hB1.le
      rw [pow_succ]; exact mul_le_mul h12 (by linarith) (abs_nonneg _) (sq_nonneg _)
    exact mul_le_mul d0 h123 (by positivity) hε.le
  have t2 : |p₀.eval x₀ * (p₁.eval x₁ - f₁ x₁) * (f₂ x₂ * f₃ x₃)| ≤ ε * (B + 1) ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul]
    have h23 : |f₂ x₂| * |f₃ x₃| ≤ (B + 1) ^ 2 := by rw [sq]; exact mul_le_mul (by linarith) (by linarith) (abs_nonneg _) hB1.le
    have hp01 : |p₀.eval x₀| * |p₁.eval x₁ - f₁ x₁| ≤ (B + 1) * ε := mul_le_mul bp0 d1 (abs_nonneg _) hB1.le
    calc _ ≤ ((B + 1) * ε) * (B + 1) ^ 2 := mul_le_mul hp01 h23 (by positivity) (by positivity)
      _ = ε * (B + 1) ^ 3 := by ring
  have t3 : |p₀.eval x₀ * p₁.eval x₁ * (p₂.eval x₂ - f₂ x₂) * f₃ x₃| ≤ ε * (B + 1) ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul]
    have hp01 : |p₀.eval x₀| * |p₁.eval x₁| ≤ (B + 1) ^ 2 := by rw [sq]; exact mul_le_mul bp0 bp1 (abs_nonneg _) hB1.le
    have hp012 : |p₀.eval x₀| * |p₁.eval x₁| * |p₂.eval x₂ - f₂ x₂| ≤ (B + 1) ^ 2 * ε :=
      mul_le_mul hp01 d2 (abs_nonneg _) (sq_nonneg _)
    calc _ ≤ ((B + 1) ^ 2 * ε) * (B + 1) := mul_le_mul hp012 (by linarith) (abs_nonneg _) (by positivity)
      _ = ε * (B + 1) ^ 3 := by ring
  have t4 : |p₀.eval x₀ * p₁.eval x₁ * p₂.eval x₂ * (p₃.eval x₃ - f₃ x₃)| ≤ ε * (B + 1) ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul]
    have hp01 : |p₀.eval x₀| * |p₁.eval x₁| ≤ (B + 1) ^ 2 := by rw [sq]; exact mul_le_mul bp0 bp1 (abs_nonneg _) hB1.le
    have hp012 : |p₀.eval x₀| * |p₁.eval x₁| * |p₂.eval x₂| ≤ (B + 1) ^ 3 := by
      rw [pow_succ]; exact mul_le_mul hp01 bp2 (abs_nonneg _) (sq_nonneg _)
    calc _ ≤ (B + 1) ^ 3 * ε := mul_le_mul hp012 d3 (abs_nonneg _) (by positivity)
      _ = ε * (B + 1) ^ 3 := by ring
  have h4ε : 4 * (ε * (B + 1) ^ 3) ≤ δ := by
    have hε2 : ε ≤ δ / (4 * (B + 1) ^ 3) := min_le_right _ _
    have hden : 0 < 4 * (B + 1) ^ 3 := by positivity
    calc 4 * (ε * (B + 1) ^ 3) = (4 * (B + 1) ^ 3) * ε := by ring
      _ ≤ (4 * (B + 1) ^ 3) * (δ / (4 * (B + 1) ^ 3)) := mul_le_mul_of_nonneg_left hε2 hden.le
      _ = δ := mul_div_cancel₀ δ hden.ne'
  linarith

/-- Finite sums of `SepPolyApprox4` functions are `SepPolyApprox4`. -/
theorem SepPolyApprox4.add {lam : ℝ} (hl : 0 < lam) {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : SepPolyApprox4 hl F) (hG : SepPolyApprox4 hl G) :
    SepPolyApprox4 hl (fun x₀ x₁ x₂ x₃ => F x₀ x₁ x₂ x₃ + G x₀ x₁ x₂ x₃) := by
  intro δ hδ
  obtain ⟨ι₁, _, P₀, P₁, P₂, P₃, h1⟩ := hF (δ / 2) (by positivity)
  obtain ⟨ι₂, _, Q₀, Q₁, Q₂, Q₃, h2⟩ := hG (δ / 2) (by positivity)
  refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim P₀ Q₀, Sum.elim P₁ Q₁, Sum.elim P₂ Q₂, Sum.elim P₃ Q₃, ?_⟩
  intro x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have a1 := h1 x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃
  have a2 := h2 x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃
  calc |(∑ j, _) + (∑ j, _) - (F x₀ x₁ x₂ x₃ + G x₀ x₁ x₂ x₃)|
      = |((∑ j, _) - F x₀ x₁ x₂ x₃) + ((∑ j, _) - G x₀ x₁ x₂ x₃)| := by ring_nf
    _ ≤ |(∑ j, _) - F x₀ x₁ x₂ x₃| + |(∑ j, _) - G x₀ x₁ x₂ x₃| := abs_add_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add a1 a2
    _ = δ := by ring

/-- Products of `SepPolyApprox4` functions are `SepPolyApprox4`. -/
theorem SepPolyApprox4.mul {lam : ℝ} (hl : 0 < lam) {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : SepPolyApprox4 hl F) (hG : SepPolyApprox4 hl G) :
    SepPolyApprox4 hl (fun x₀ x₁ x₂ x₃ => F x₀ x₁ x₂ x₃ * G x₀ x₁ x₂ x₃) := by
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  obtain ⟨MF, hMF⟩ := (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc).exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨MG, hMG⟩ := (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc).exists_bound_of_continuousOn hG.continuousOn
  let B := max (max MF MG) 0 + 1
  have hB : 0 < B := by positivity
  intro δ hδ
  let ε := min 1 (δ / (2 * (B + 1)))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hδ (by positivity))
  obtain ⟨ι₁, _, P₀, P₁, P₂, P₃, h1⟩ := hF ε hε
  obtain ⟨ι₂, _, Q₀, Q₁, Q₂, Q₃, h2⟩ := hG ε hε
  refine ⟨ι₁ × ι₂, inferInstance, fun p => P₀ p.1 * Q₀ p.2, fun p => P₁ p.1 * Q₁ p.2,
    fun p => P₂ p.1 * Q₂ p.2, fun p => P₃ p.1 * Q₃ p.2, ?_⟩
  intro x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃
  have hprod : (∑ p : ι₁ × ι₂, (P₀ p.1 * Q₀ p.2).eval x₀ * (P₁ p.1 * Q₁ p.2).eval x₁ *
        (P₂ p.1 * Q₂ p.2).eval x₂ * (P₃ p.1 * Q₃ p.2).eval x₃) =
      (∑ i : ι₁, (P₀ i).eval x₀ * (P₁ i).eval x₁ * (P₂ i).eval x₂ * (P₃ i).eval x₃) *
      (∑ j : ι₂, (Q₀ j).eval x₀ * (Q₁ j).eval x₁ * (Q₂ j).eval x₂ * (Q₃ j).eval x₃) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_mul]; ring
  rw [hprod]
  have a1 := h1 x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃
  have a2 := h2 x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃
  have hxs : (![x₀, x₁, x₂, x₃] : Fin 4 → ℝ) ∈ Set.pi Set.univ fun _ : Fin 4 => I := fun i _ => by
    fin_cases i; exact hx₀; exact hx₁; exact hx₂; exact hx₃
  have bF : |F x₀ x₁ x₂ x₃| ≤ B := by
    have h0 : |F x₀ x₁ x₂ x₃| ≤ MF := by simpa [Real.norm_eq_abs] using hMF ![x₀, x₁, x₂, x₃] hxs
    dsimp only [B]; linarith [le_max_left MF MG, le_max_left (max MF MG) 0]
  have bG : |G x₀ x₁ x₂ x₃| ≤ B := by
    have h0 : |G x₀ x₁ x₂ x₃| ≤ MG := by simpa [Real.norm_eq_abs] using hMG ![x₀, x₁, x₂, x₃] hxs
    dsimp only [B]; linarith [le_max_right MF MG, le_max_left (max MF MG) 0]
  have hε1 : ε ≤ 1 := min_le_left _ _
  let S₁ := ∑ i : ι₁, (P₀ i).eval x₀ * (P₁ i).eval x₁ * (P₂ i).eval x₂ * (P₃ i).eval x₃
  let S₂ := ∑ j : ι₂, (Q₀ j).eval x₀ * (Q₁ j).eval x₁ * (Q₂ j).eval x₂ * (Q₃ j).eval x₃
  have bP : |S₁| ≤ B + 1 := by
    linarith [abs_sub_abs_le_abs_sub S₁ (F x₀ x₁ x₂ x₃)]
  have hdiff : S₁ * S₂ - F x₀ x₁ x₂ x₃ * G x₀ x₁ x₂ x₃ =
      (S₁ - F x₀ x₁ x₂ x₃) * G x₀ x₁ x₂ x₃ +
      S₁ * (S₂ - G x₀ x₁ x₂ x₃) := by ring
  change |S₁ * S₂ - F x₀ x₁ x₂ x₃ * G x₀ x₁ x₂ x₃| ≤ δ
  rw [hdiff]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have t1 : |S₁ - F x₀ x₁ x₂ x₃| * |G x₀ x₁ x₂ x₃| ≤ ε * (B + 1) :=
    mul_le_mul a1 (by linarith) (abs_nonneg _) hε.le
  have t2 : |S₁| * |S₂ - G x₀ x₁ x₂ x₃| ≤ (B + 1) * ε :=
    mul_le_mul bP a2 (abs_nonneg _) (by positivity)
  have h2ε : 2 * (B + 1) * ε ≤ δ := by
    have hε2 : ε ≤ δ / (2 * (B + 1)) := min_le_right _ _
    have hden : 0 < 2 * (B + 1) := by positivity
    calc 2 * (B + 1) * ε ≤ (2 * (B + 1)) * (δ / (2 * (B + 1))) := mul_le_mul_of_nonneg_left hε2 hden.le
      _ = δ := mul_div_cancel₀ δ hden.ne'
  linarith

/-- Any 2-variable `ChebRep lam 2 R g` (`1 < R`) placed on coordinates `(i, j)` of `(x₀,x₁,x₂,x₃)`
is `SepPolyApprox4` (via finite partial sums of Chebyshev polynomials). -/
theorem sepPolyApprox4_of_chebRep2_mid {lam : ℝ} (hl : 0 < lam) {R : ℝ} (hR : 1 < R)
    {g : (Fin 2 → ℝ) → ℝ} (c : ChebRep lam 2 R g) :
    SepPolyApprox4 hl (fun _ x₁ x₂ _ => g ![x₁, x₂]) := by
  let a := bohrRawRadius lam
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  have hR0 : 0 < R := lt_trans zero_lt_one hR
  intro δ hδ
  have hsum : Summable (fun ns : Fin 2 → ℕ => |c.coeff ns|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun ns => ?_) c.summable_weighted
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR.le)
  obtain ⟨S, hS⟩ := (Metric.tendsto_atTop.mp hsum.hasSum) δ hδ
  refine ⟨{ ns : Fin 2 → ℕ // ns ∈ S }, inferInstance,
    fun _ => 1,
    fun ns => Polynomial.C (c.coeff ns.val) * (T ℝ (ns.val 0 : ℤ)).comp (Polynomial.C a⁻¹ * Polynomial.X),
    fun ns => (T ℝ (ns.val 1 : ℤ)).comp (Polynomial.C a⁻¹ * Polynomial.X),
    fun _ => 1, ?_⟩
  intro x₀ x₁ x₂ x₃ _ hx₁ hx₂ _
  have hxs : ∀ i : Fin 2, (![x₁, x₂] : Fin 2 → ℝ) i ∈ Set.Icc (-a) a := fun i => by
    fin_cases i; exact hx₁; exact hx₂
  dsimp only
  rw [c.eq_eval ![x₁, x₂] hxs]
  have hsum_eq : (∑ ns : { ns : Fin 2 → ℕ // ns ∈ S },
      (1 : Polynomial ℝ).eval x₀ *
      (Polynomial.C (c.coeff ns.val) * (T ℝ (ns.val 0 : ℤ)).comp (Polynomial.C a⁻¹ * Polynomial.X)).eval x₁ *
      ((T ℝ (ns.val 1 : ℤ)).comp (Polynomial.C a⁻¹ * Polynomial.X)).eval x₂ *
      (1 : Polynomial ℝ).eval x₃) =
      ∑ ns ∈ S, c.coeff ns * ∏ i : Fin 2, (T ℝ (ns i : ℤ)).eval ((![x₁, x₂] : Fin 2 → ℝ) i / a) := by
    rw [Finset.sum_coe_sort S (fun ns =>
      (1 : Polynomial ℝ).eval x₀ *
      (Polynomial.C (c.coeff ns) * (T ℝ (ns 0 : ℤ)).comp (Polynomial.C a⁻¹ * Polynomial.X)).eval x₁ *
      ((T ℝ (ns 1 : ℤ)).comp (Polynomial.C a⁻¹ * Polynomial.X)).eval x₂ *
      (1 : Polynomial ℝ).eval x₃)]
    refine Finset.sum_congr rfl fun ns _ => ?_
    rw [Fin.prod_univ_two]
    simp [div_eq_inv_mul, mul_assoc]
  rw [hsum_eq]
  let f_term (ns : Fin 2 → ℕ) : ℝ := c.coeff ns * ∏ i : Fin 2, (T ℝ (ns i : ℤ)).eval ((![x₁, x₂] : Fin 2 → ℝ) i / a)
  have hf_abs : ∀ ns, |f_term ns| ≤ |c.coeff ns| := fun ns => by
    dsimp only [f_term]; rw [abs_mul, Finset.abs_prod]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
        abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs i))
  have hf_sum : Summable f_term := Summable.of_norm_bounded hsum fun ns => by
    rw [Real.norm_eq_abs]; exact hf_abs ns
  have hdiff_eq : (∑ ns ∈ S, f_term ns) - ∑' ns, f_term ns = -(∑' ns : ↑(S : Set (Fin 2 → ℕ))ᶜ, f_term ns.val) := by
    have hsplit := hf_sum.sum_add_tsum_compl (s := S)
    linarith
  have htail_abs : |∑' ns : ↑(S : Set (Fin 2 → ℕ))ᶜ, f_term ns.val| ≤ ∑' ns : ↑(S : Set (Fin 2 → ℕ))ᶜ, |c.coeff ns.val| := by
    have hs1 : Summable (fun ns : ↑(S : Set (Fin 2 → ℕ))ᶜ => |f_term ns.val|) :=
      (hsum.subtype _).of_nonneg_of_le (fun _ => abs_nonneg _) (fun ns => hf_abs ns.val)
    have h1 := norm_tsum_le_tsum_norm (hs1.congr fun _ => (Real.norm_eq_abs _).symm)
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans (hs1.tsum_le_tsum (fun ns => hf_abs ns.val) (hsum.subtype _))
  have htail_eq : (∑' ns : ↑(S : Set (Fin 2 → ℕ))ᶜ, |c.coeff ns.val|) = (∑' ns, |c.coeff ns|) - ∑ ns ∈ S, |c.coeff ns| := by
    have hsplit := hsum.sum_add_tsum_compl (s := S)
    linarith
  have hS_le : |((∑ ns ∈ S, |c.coeff ns|) - ∑' ns, |c.coeff ns|)| < δ := by
    simpa [Real.dist_eq] using hS S le_rfl
  rw [hdiff_eq, abs_neg]
  exact htail_abs.trans (by rw [htail_eq]; linarith [(abs_le.mp hS_le.le).1])

/-- **Universal `θ = 0` Nonnegativity for ALL `SepPolyApprox4` Functions:**
for every `F` satisfying `SepPolyApprox4 hl F`, `0 ≤ nativeFourTermForm hl 0 F F`. -/
theorem nativeFourTermForm_zero_nonneg_of_sepPolyApprox {lam : ℝ} (hl : 0 < lam)
    {F : ℝ → ℝ → ℝ → ℝ → ℝ} (hF : SepPolyApprox4 hl F) :
    0 ≤ nativeFourTermForm hl 0 F F := by
  let q := canonicalHeatQ lam
  let a := bohrRawRadius lam
  let I := Set.Icc (-a) a
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  have hF_c := hF.continuousOn
  obtain ⟨B0, hB0⟩ := (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc).exists_bound_of_continuousOn hF_c
  let B := max B0 0 + 1
  have hB : 0 < B := by positivity
  have hR0 : 0 ≤ chebR lam := by linarith [chebR_gt_one hl]
  let C_lip := 32 * (1 + 2 * (nativeQCumulant_chebRep hl 4).norm + (nativeOmegaRaw_chebRep hl).norm) * (B + 1) + 1
  have hClip_pos : 0 < C_lip := by
    have h1 := (nativeQCumulant_chebRep hl 4).norm_nonneg hR0
    have h2 := (nativeOmegaRaw_chebRep hl).norm_nonneg hR0
    dsimp only [C_lip]; positivity
  -- Prove `-ε ≤ nativeFourTermForm hl 0 F F` for every `ε > 0`!
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- Approximate `F` by `dressedCubicKernel lam ψ` to within `δ := min 1 (ε / C_lip)`!
  let δ := min 1 (ε / C_lip)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hClip_pos)
  -- Wait: `dressedCubicKernel lam ψ x₀ x₁ x₂ x₃ = G(x₀,x₁) G(x₁,x₂) G(x₂,x₃) * evalCubicProfile q ψ`,
  -- so `H_target(x₀,x₁,x₂,x₃) := Hker(x₀,x₁) Hker(x₁,x₂) Hker(x₂,x₃) * F(x₀,x₁,x₂,x₃)` is `SepPolyApprox4`!
  -- Actually `nativeHker_chebRep` on each pair `(x₀,x₁)`, `(x₁,x₂)`, `(x₂,x₃)` is `SepPolyApprox4`,
  -- so we can approximate `H_target` directly by a `CubicProfile ψ`!
  -- Let's construct `SepPolyApprox4` for `nativeHkerKernel` on pairs `(0,1)`, `(1,2)`, `(2,3)`:
  have hcheb2_pair : ∀ (i j : Fin 4),
      SepPolyApprox4 hl (fun x₀ x₁ x₂ x₃ => nativeHkerKernel lam ((![x₀, x₁, x₂, x₃] : Fin 4 → ℝ) i)
        ((![x₀, x₁, x₂, x₃] : Fin 4 → ℝ) j)) := by
    intro i j δ' hδ'
    let c := nativeHker_chebRep hl
    have hR : 1 < chebR lam := chebR_gt_one hl
    have hsum : Summable (fun ns : Fin 2 → ℕ => |c.coeff ns|) :=
      c.summable_weighted.of_nonneg_of_le (fun _ => abs_nonneg _) fun ns =>
        le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR.le)
    obtain ⟨S, hS⟩ := (Metric.tendsto_atTop.mp hsum.hasSum) δ' hδ'
    let P (k : Fin 4) (ns : Fin 2 → ℕ) : Polynomial ℝ :=
      (if k = i then (T ℝ (ns 0 : ℤ)).comp (Polynomial.C a⁻¹ * Polynomial.X) else 1) *
      (if k = j then (T ℝ (ns 1 : ℤ)).comp (Polynomial.C a⁻¹ * Polynomial.X) else 1)
    refine ⟨{ ns : Fin 2 → ℕ // ns ∈ S }, inferInstance,
      fun ns => Polynomial.C (c.coeff ns.val) * P 0 ns.val,
      fun ns => P 1 ns.val, fun ns => P 2 ns.val, fun ns => P 3 ns.val, ?_⟩
    intro x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃
    let xs : Fin 4 → ℝ := ![x₀, x₁, x₂, x₃]
    have hxs4 : ∀ m : Fin 4, xs m ∈ I := fun m => by fin_cases m; exact hx₀; exact hx₁; exact hx₂; exact hx₃
    have hxs2 : ∀ r : Fin 2, (![xs i, xs j] : Fin 2 → ℝ) r ∈ I := fun r => by fin_cases r; exact hxs4 i; exact hxs4 j
    have hev := c.eq_eval ![xs i, xs j] hxs2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hev
    change |(∑ ns : { ns : Fin 2 → ℕ // ns ∈ S }, _) - nativeHkerKernel lam (xs i) (xs j)| ≤ δ'
    rw [hev]
    have hsum_eq : (∑ ns : { ns : Fin 2 → ℕ // ns ∈ S },
        (Polynomial.C (c.coeff ns.val) * P 0 ns.val).eval x₀ * (P 1 ns.val).eval x₁ *
        (P 2 ns.val).eval x₂ * (P 3 ns.val).eval x₃) =
        ∑ ns ∈ S, c.coeff ns * ∏ r : Fin 2, (T ℝ (ns r : ℤ)).eval ((![xs i, xs j] : Fin 2 → ℝ) r / a) := by
      rw [Finset.sum_coe_sort S (fun ns =>
        (Polynomial.C (c.coeff ns) * P 0 ns).eval x₀ * (P 1 ns).eval x₁ *
        (P 2 ns).eval x₂ * (P 3 ns).eval x₃)]
      refine Finset.sum_congr rfl fun ns _ => ?_
      rw [Fin.prod_univ_two]
      have hPprod : (P 0 ns).eval x₀ * (P 1 ns).eval x₁ * (P 2 ns).eval x₂ * (P 3 ns).eval x₃ =
          (T ℝ (ns 0 : ℤ)).eval (xs i / a) * (T ℝ (ns 1 : ℤ)).eval (xs j / a) := by
        have hx0 : x₀ = xs 0 := rfl; have hx1 : x₁ = xs 1 := rfl; have hx2 : x₂ = xs 2 := rfl; have hx3 : x₃ = xs 3 := rfl
        rw [hx0, hx1, hx2, hx3]
        fin_cases i <;> fin_cases j <;> simp [P, div_eq_inv_mul] <;> ring
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      change c.coeff ns * (P 0 ns).eval x₀ * (P 1 ns).eval x₁ * (P 2 ns).eval x₂ * (P 3 ns).eval x₃ =
        c.coeff ns * ((T ℝ (ns 0 : ℤ)).eval (xs i / a) * (T ℝ (ns 1 : ℤ)).eval (xs j / a))
      linear_combination c.coeff ns * hPprod
    rw [hsum_eq]
    let f_term (ns : Fin 2 → ℕ) : ℝ := c.coeff ns * ∏ r : Fin 2, (T ℝ (ns r : ℤ)).eval ((![xs i, xs j] : Fin 2 → ℝ) r / a)
    have hf_abs : ∀ ns, |f_term ns| ≤ |c.coeff ns| := fun ns => by
      dsimp only [f_term]; rw [abs_mul, Finset.abs_prod]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun r _ =>
          abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs2 r))
    have hf_sum : Summable f_term := Summable.of_norm_bounded hsum fun ns => by
      rw [Real.norm_eq_abs]; exact hf_abs ns
    have hdiff_eq : (∑ ns ∈ S, f_term ns) - ∑' ns, f_term ns = -(∑' ns : ↑(S : Set (Fin 2 → ℕ))ᶜ, f_term ns.val) := by
      have hsplit := hf_sum.sum_add_tsum_compl (s := S)
      linarith
    have htail_abs : |∑' ns : ↑(S : Set (Fin 2 → ℕ))ᶜ, f_term ns.val| ≤ ∑' ns : ↑(S : Set (Fin 2 → ℕ))ᶜ, |c.coeff ns.val| := by
      have hs1 : Summable (fun ns : ↑(S : Set (Fin 2 → ℕ))ᶜ => |f_term ns.val|) :=
        (hsum.subtype _).of_nonneg_of_le (fun _ => abs_nonneg _) (fun ns => hf_abs ns.val)
      have h1 := norm_tsum_le_tsum_norm (hs1.congr fun _ => (Real.norm_eq_abs _).symm)
      simp only [Real.norm_eq_abs] at h1
      exact h1.trans (hs1.tsum_le_tsum (fun ns => hf_abs ns.val) (hsum.subtype _))
    have htail_eq : (∑' ns : ↑(S : Set (Fin 2 → ℕ))ᶜ, |c.coeff ns.val|) = (∑' ns, |c.coeff ns|) - ∑ ns ∈ S, |c.coeff ns| := by
      have hsplit := hsum.sum_add_tsum_compl (s := S)
      linarith
    have hS_le : |((∑ ns ∈ S, |c.coeff ns|) - ∑' ns, |c.coeff ns|)| < δ' := by
      simpa [Real.dist_eq] using hS S le_rfl
    rw [hdiff_eq, abs_neg]
    exact htail_abs.trans (by rw [htail_eq]; linarith [(abs_le.mp hS_le.le).1])
  have hH_approx : SepPolyApprox4 hl (fun x₀ x₁ x₂ x₃ =>
      nativeHkerKernel lam x₀ x₁ * nativeHkerKernel lam x₁ x₂ * nativeHkerKernel lam x₂ x₃ * F x₀ x₁ x₂ x₃) :=
    (((hcheb2_pair 0 1).mul hl (hcheb2_pair 1 2)).mul hl (hcheb2_pair 2 3)).mul hl hF
  -- Bound `|G(x₀,x₁) G(x₁,x₂) G(x₂,x₃)| ≤ M_G` on `I⁴`
  let cG := nativeG_chebRep hl
  have hG_bd : ∀ x ∈ I, ∀ y ∈ I, |nativeGKernel lam x y| ≤ cG.norm := fun x hx y hy =>
    cG.eval_abs_le hl (chebR_gt_one hl).le (xs := ![x, y]) (fun i => by fin_cases i; exact hx; exact hy)
  let MG : ℝ := (max cG.norm 0 + 1) ^ 3
  have hMG : 0 < MG := by positivity
  obtain ⟨ι, _, P₀, P₁, P₂, P₃, hP⟩ := hH_approx (δ / MG) (div_pos hδ hMG)
  have hpsi_each : ∀ j : ι, ∃ ψ : CubicProfile, ∀ x₀ x₁ x₂ x₃ : ℝ,
      x₀ ∈ I → x₁ ∈ I → x₂ ∈ I → x₃ ∈ I →
      evalCubicProfile q ψ x₀ x₁ x₂ x₃ = (P₀ j).eval x₀ * (P₁ j).eval x₁ * (P₂ j).eval x₂ * (P₃ j).eval x₃ :=
    fun j =>
      let ⟨ψ, hψ⟩ := exists_cubicProfile_of_poly_prod q (P₀ j) (P₁ j) (P₂ j) (P₃ j)
      ⟨ψ, fun x₀ x₁ x₂ x₃ _ _ _ _ => hψ x₀ x₁ x₂ x₃⟩
  choose ψj hψj using hpsi_each
  let ψ : CubicProfile := ∑ j : ι, ψj j
  have hψ_approx : ∀ xs : Fin 4 → ℝ, (∀ i, xs i ∈ I) →
      |dressedCubicKernel lam ψ (xs 0) (xs 1) (xs 2) (xs 3) - F (xs 0) (xs 1) (xs 2) (xs 3)| ≤ δ := by
    intro xs hxs
    unfold dressedCubicKernel
    rw [evalCubicProfile_finset_sum]
    have hsum_ev : (∑ j : ι, evalCubicProfile q (ψj j) (xs 0) (xs 1) (xs 2) (xs 3)) =
        ∑ j : ι, (P₀ j).eval (xs 0) * (P₁ j).eval (xs 1) * (P₂ j).eval (xs 2) * (P₃ j).eval (xs 3) :=
      Finset.sum_congr rfl fun j _ => hψj j _ _ _ _ (hxs 0) (hxs 1) (hxs 2) (hxs 3)
    rw [hsum_ev]
    have hcancel : nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) * nativeGKernel lam (xs 2) (xs 3) *
        (nativeHkerKernel lam (xs 0) (xs 1) * nativeHkerKernel lam (xs 1) (xs 2) * nativeHkerKernel lam (xs 2) (xs 3) *
          F (xs 0) (xs 1) (xs 2) (xs 3)) = F (xs 0) (xs 1) (xs 2) (xs 3) := by
      have h01 := nativeGKernel_mul_hker hl (hxs 0) (hxs 1)
      have h12 := nativeGKernel_mul_hker hl (hxs 1) (hxs 2)
      have h23 := nativeGKernel_mul_hker hl (hxs 2) (hxs 3)
      calc _ = (nativeGKernel lam (xs 0) (xs 1) * nativeHkerKernel lam (xs 0) (xs 1)) *
            (nativeGKernel lam (xs 1) (xs 2) * nativeHkerKernel lam (xs 1) (xs 2)) *
            (nativeGKernel lam (xs 2) (xs 3) * nativeHkerKernel lam (xs 2) (xs 3)) * F (xs 0) (xs 1) (xs 2) (xs 3) := by ring
        _ = 1 * 1 * 1 * F (xs 0) (xs 1) (xs 2) (xs 3) := by rw [h01, h12, h23]
        _ = F (xs 0) (xs 1) (xs 2) (xs 3) := by ring
    have hfac : nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) * nativeGKernel lam (xs 2) (xs 3) *
          (∑ j : ι, (P₀ j).eval (xs 0) * (P₁ j).eval (xs 1) * (P₂ j).eval (xs 2) * (P₃ j).eval (xs 3)) -
          F (xs 0) (xs 1) (xs 2) (xs 3) =
        (nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) * nativeGKernel lam (xs 2) (xs 3)) *
          ((∑ j : ι, (P₀ j).eval (xs 0) * (P₁ j).eval (xs 1) * (P₂ j).eval (xs 2) * (P₃ j).eval (xs 3)) -
            nativeHkerKernel lam (xs 0) (xs 1) * nativeHkerKernel lam (xs 1) (xs 2) * nativeHkerKernel lam (xs 2) (xs 3) *
              F (xs 0) (xs 1) (xs 2) (xs 3)) := by
      rw [mul_sub, hcancel]
    rw [hfac, abs_mul]
    have hG3 : |nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) * nativeGKernel lam (xs 2) (xs 3)| ≤ MG := by
      rw [abs_mul, abs_mul]
      have b1 : |nativeGKernel lam (xs 0) (xs 1)| ≤ max cG.norm 0 + 1 := by
        linarith [hG_bd _ (hxs 0) _ (hxs 1), le_max_left cG.norm 0]
      have b2 : |nativeGKernel lam (xs 1) (xs 2)| ≤ max cG.norm 0 + 1 := by
        linarith [hG_bd _ (hxs 1) _ (hxs 2), le_max_left cG.norm 0]
      have b3 : |nativeGKernel lam (xs 2) (xs 3)| ≤ max cG.norm 0 + 1 := by
        linarith [hG_bd _ (hxs 2) _ (hxs 3), le_max_left cG.norm 0]
      have h12 : |nativeGKernel lam (xs 0) (xs 1)| * |nativeGKernel lam (xs 1) (xs 2)| ≤ (max cG.norm 0 + 1) ^ 2 := by
        rw [sq]; exact mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
      dsimp only [MG]; rw [pow_succ]; exact mul_le_mul h12 b3 (abs_nonneg _) (sq_nonneg _)
    have hdiff := hP (xs 0) (xs 1) (xs 2) (xs 3) (hxs 0) (hxs 1) (hxs 2) (hxs 3)
    calc _ ≤ MG * (δ / MG) := mul_le_mul hG3 hdiff (abs_nonneg _) hMG.le
      _ = δ := mul_div_cancel₀ δ hMG.ne'
  have hF_bd : ∀ xs : Fin 4 → ℝ, (∀ i, xs i ∈ I) → |F (xs 0) (xs 1) (xs 2) (xs 3)| ≤ B + 1 := fun xs hxs => by
    have := hB0 xs (fun i _ => hxs i); rw [Real.norm_eq_abs] at this
    dsimp only [B]; linarith [le_max_left B0 0]
  have hψ_bd : ∀ xs : Fin 4 → ℝ, (∀ i, xs i ∈ I) → |dressedCubicKernel lam ψ (xs 0) (xs 1) (xs 2) (xs 3)| ≤ B + 1 := fun xs hxs => by
    have h1 := hψ_approx xs hxs
    have h2 := hB0 xs (fun i _ => hxs i); rw [Real.norm_eq_abs] at h2
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have := abs_sub_abs_le_abs_sub (dressedCubicKernel lam ψ (xs 0) (xs 1) (xs 2) (xs 3)) (F (xs 0) (xs 1) (xs 2) (xs 3))
    dsimp only [B]; linarith [le_max_left B0 0]
  have hlip := nativeFourTermForm_zero_sup_lipschitz hl (dressedCubicKernel_continuousOn hl ψ) hF_c
    hδ.le (by positivity : (0 : ℝ) ≤ B + 1) hψ_approx hψ_bd hF_bd
  have hcoerc := nativeFourTermForm_zero_dressed_coercive hl ψ
  have hpos_coerc : 0 ≤ nativeFourTermForm hl 0 (dressedCubicKernel lam ψ) (dressedCubicKernel lam ψ) := by
    have hq0 : 0 < q := Real.exp_pos _
    have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
    have h1mq4 : 0 ≤ 1 - q ^ 4 := sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)
    have hint_nn : 0 ≤ ∫ xs : Fin 4 → ℝ, (dressedCubicKernel lam ψ (xs 0) (xs 1) (xs 2) (xs 3)) ^ 2
        ∂(Measure.pi fun _ : Fin 4 => (qLaw hl : Measure ℝ)) :=
      integral_nonneg fun _ => sq_nonneg _
    exact le_trans (mul_nonneg (by positivity) hint_nn) hcoerc
  have hδC : 32 * (1 + 2 * (nativeQCumulant_chebRep hl 4).norm + (nativeOmegaRaw_chebRep hl).norm) * (B + 1) * δ ≤ ε := by
    have hδ2 : δ ≤ ε / C_lip := min_le_right _ _
    have hcoeff : 32 * (1 + 2 * (nativeQCumulant_chebRep hl 4).norm + (nativeOmegaRaw_chebRep hl).norm) * (B + 1) ≤ C_lip := by
      dsimp only [C_lip]; linarith
    calc _ ≤ C_lip * δ := mul_le_mul_of_nonneg_right hcoeff hδ.le
      _ ≤ C_lip * (ε / C_lip) := mul_le_mul_of_nonneg_left hδ2 hClip_pos.le
      _ = ε := mul_div_cancel₀ ε hClip_pos.ne'
  linarith [(abs_le.mp hlip).2, hpos_coerc, hδC]

/-- Helper: strict positivity of `∫ x, max 0 (δ - |x - c|) ∂(qLaw hl)` for any interior point
`c ∈ (-a, a)` and `δ > 0`. -/
private theorem qLaw_integral_tent_pos {lam c δ : ℝ} (hl : 0 < lam)
    (hc : |c| < bohrRawRadius lam) (hδ : 0 < δ) :
    0 < ∫ x, max 0 (δ - |x - c|) ∂(qLaw hl : Measure ℝ) := by
  let a := bohrRawRadius lam
  let δ' := min (δ / 2) ((a - |c|) / 2)
  have hδ' : 0 < δ' := lt_min (by positivity) (by linarith)
  have hsub : Set.Icc (c - δ') (c + δ') ⊆ Set.Ioo (-a) a := fun x hx => by
    have h1 : δ' ≤ (a - |c|) / 2 := min_le_right _ _
    rcases abs_lt.mp hc with ⟨hc1, hc2⟩
    exact ⟨by linarith [hx.1, le_abs_self c, neg_le_abs c], by linarith [hx.2, le_abs_self c, neg_le_abs c]⟩
  have hρc : Continuous (bohrRawQDensity lam) := BohrBeyEquilibrium.density_cont hl
  have hρ_pos : ∀ x ∈ Set.Icc (c - δ') (c + δ'), 0 < bohrRawQDensity lam x := fun x hx =>
    (bohr_raw_q_density_support hl).1.mpr (abs_lt.mpr (hsub hx))
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_Icc (a := c - δ') (b := c + δ')).exists_isMinOn ⟨c, by linarith, by linarith⟩ hρc.continuousOn
  let ρ_min := bohrRawQDensity lam x₀
  have hρmin_pos : 0 < ρ_min := hρ_pos x₀ hx₀
  have htent_cont : Continuous (fun x : ℝ => max 0 (δ - |x - c|)) :=
    continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)
  have hρ_nn : ∀ x : ℝ, 0 ≤ bohrRawQDensity lam x := fun x => by
    by_cases hx : |x| < a
    · exact ((bohr_raw_q_density_support hl).1.mpr hx).le
    · rw [(bohr_raw_q_density_support hl).2 (le_of_not_gt hx)]
  have hint_full : Integrable (fun x => max 0 (δ - |x - c|) * bohrRawQDensity lam x) volume := by
    have hsupp : Function.support (fun x => max 0 (δ - |x - c|) * bohrRawQDensity lam x) ⊆ Set.Icc (-a) a := by
      intro x hx
      by_contra hnot
      have hge : a ≤ |x| := by
        rcases lt_or_ge x (-a) with hlt | hge
        · rw [abs_of_neg (by linarith [(bohr_raw_radius_lt_wall hl).1])]; linarith
        · have hgt : a < x := by
            by_contra hle; exact hnot ⟨hge, not_lt.mp hle⟩
          rw [abs_of_pos (lt_trans (bohr_raw_radius_lt_wall hl).1 hgt)]; linarith
      have h0 := (bohr_raw_q_density_support hl).2 hge
      exact hx (by simp [h0])
    exact (htent_cont.mul hρc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)
  rw [qLaw_integral_eq_density hl]
  have hlb : (∫ x in Set.Icc (c - δ') (c + δ'), (δ / 2 * ρ_min)) ≤
      ∫ x, max 0 (δ - |x - c|) * bohrRawQDensity lam x := by
    calc ∫ x in Set.Icc (c - δ') (c + δ'), (δ / 2 * ρ_min)
        ≤ ∫ x in Set.Icc (c - δ') (c + δ'), max 0 (δ - |x - c|) * bohrRawQDensity lam x := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) hint_full.integrableOn measurableSet_Icc fun x hx => ?_
          have hd1 : δ' ≤ δ / 2 := min_le_left _ _
          have hax : |x - c| ≤ δ' := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have ht : δ / 2 ≤ max 0 (δ - |x - c|) := le_trans (by linarith) (le_max_right _ _)
          exact mul_le_mul ht (hmin hx) hρmin_pos.le (le_max_left _ _)
      _ ≤ ∫ x, max 0 (δ - |x - c|) * bohrRawQDensity lam x :=
          setIntegral_le_integral hint_full (Eventually.of_forall fun x => mul_nonneg (le_max_left _ _) (hρ_nn x))
  have hvol : (∫ _ in Set.Icc (c - δ') (c + δ'), (δ / 2 * ρ_min)) = (2 * δ') * (δ / 2 * ρ_min) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hvol] at hlb
  have hpos : 0 < (2 * δ') * (δ / 2 * ρ_min) := by positivity
  linarith

/-- **Pointwise Nonnegativity of `nativeFullB` at `θ = 0`** for every `g(u, v)` whose 4-variable lift
is `SepPolyApprox4` (in particular, `g(u, v) = F(x, u, v, y)` for any `F = fullDressedHead4 lam ξ`,
or any `g₀ = P_θ^{⊗2} g`). -/
theorem nativeFullB_zero_nonneg {lam : ℝ} (hl : 0 < lam)
    {g : ℝ → ℝ → ℝ} (hg : SepPolyApprox4 hl (fun _ u v _ => g u v))
    {x z y t : ℝ}
    (hz : z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (ht : t ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    0 ≤ nativeFullB hl 0 (fun _ u v _ => g u v) (fun _ u v _ => g u v) (x, z) (y, t) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let a := bohrRawRadius lam
  let I := Set.Icc (-a) a
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  let Bfn (z' t' : ℝ) : ℝ := nativeFullB hl 0 (fun _ u v _ => g u v) (fun _ u v _ => g u v) (x, z') (y, t')
  -- Continuity of `(z', t') ↦ Bfn z' t'` on `I × I`
  have hg_c : ContinuousOn (fun xs : Fin 4 → ℝ => g (xs 1) (xs 2)) (Set.pi Set.univ fun _ : Fin 4 => I) :=
    hg.continuousOn
  have hK4_c := (nativeQCumulant_chebRep hl 4).continuousOn_Icc hl (chebR_gt_one hl)
  have hOm_c := (nativeOmegaRaw_chebRep hl).continuousOn_Icc hl (chebR_gt_one hl)
  -- Explicit formula on `I × I` without `markovKernelSubset`
  let B0 (z' t' : ℝ) : ℝ :=
    16 * ((∫ u, ∫ v, g u v * g u v ∂μ ∂μ) +
      (∫ u, ∫ v, ∫ w, g u v * g w v * nativeQCumulantDensity hl ![z', u, v, w] ∂μ ∂μ ∂μ) +
      (∫ u, ∫ v, ∫ w, g u v * g u w * nativeQCumulantDensity hl ![u, v, t', w] ∂μ ∂μ ∂μ) +
      (∫ u, ∫ v, ∫ u', ∫ v', g u v * g u' v' * nativeOmegaRaw hl ![z', u, v, t', u', v'] ∂μ ∂μ ∂μ ∂μ))
  have hBeq : ∀ z' ∈ I, ∀ t' ∈ I, Bfn z' t' = B0 z' t' := fun z' hz' t' ht' => by
    have h1 : (∫ u, ∫ v, ∫ w, g u v * g w v *
          markovKernelSubset hl ({1, 2, 3} : Finset (Fin 4)) 0 (nativeQCumulantDensity hl) ![z', u, v, w] ∂μ ∂μ ∂μ) =
        ∫ u, ∫ v, ∫ w, g u v * g w v * nativeQCumulantDensity hl ![z', u, v, w] ∂μ ∂μ ∂μ := by
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun u hu => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun v hv => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun w hw => ?_)
      dsimp only
      rw [markovKernelSubset_zero hl _ (chebR_gt_one hl) (nativeQCumulant_chebRep hl 4) (fun i => by
        fin_cases i; exact hz'; exact hu; exact hv; exact hw)]
    have h2 : (∫ u, ∫ v, ∫ w, g u v * g u w *
          markovKernelSubset hl ({0, 1, 3} : Finset (Fin 4)) 0 (nativeQCumulantDensity hl) ![u, v, t', w] ∂μ ∂μ ∂μ) =
        ∫ u, ∫ v, ∫ w, g u v * g u w * nativeQCumulantDensity hl ![u, v, t', w] ∂μ ∂μ ∂μ := by
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun u hu => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun v hv => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun w hw => ?_)
      dsimp only
      rw [markovKernelSubset_zero hl _ (chebR_gt_one hl) (nativeQCumulant_chebRep hl 4) (fun i => by
        fin_cases i; exact hu; exact hv; exact ht'; exact hw)]
    have h3 : (∫ u, ∫ v, ∫ u', ∫ v', g u v * g u' v' *
          markovKernelSubset hl ({1, 2, 4, 5} : Finset (Fin 6)) 0 (nativeOmegaRaw hl) ![z', u, v, t', u', v'] ∂μ ∂μ ∂μ ∂μ) =
        ∫ u, ∫ v, ∫ u', ∫ v', g u v * g u' v' * nativeOmegaRaw hl ![z', u, v, t', u', v'] ∂μ ∂μ ∂μ ∂μ := by
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun u hu => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun v hv => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun u' hu' => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun v' hv' => ?_)
      dsimp only
      rw [markovKernelSubset_zero hl _ (chebR_gt_one hl) (nativeOmegaRaw_chebRep hl) (fun i => by
        fin_cases i; exact hz'; exact hu; exact hv; exact ht'; exact hu'; exact hv')]
    dsimp only [Bfn, nativeFullB, B0]
    rw [h1, h2, h3]
  have hB0_c : ContinuousOn (fun p : ℝ × ℝ => B0 p.1 p.2) (I ×ˢ I) := by
    have hg2 : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (I ×ˢ I) := by
      have hm : Continuous (fun p : ℝ × ℝ => (![0, p.1, p.2, 0] : Fin 4 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
      have h0I : (0 : ℝ) ∈ I := ⟨by linarith [ha], by linarith [ha]⟩
      exact (hg_c.comp hm.continuousOn fun p hp i _ => by
        fin_cases i; exact h0I; exact hp.1; exact hp.2; exact h0I).congr fun _ _ => rfl
    have hcA1 : ContinuousOn (fun p : ℝ × ℝ =>
        ∫ u, ∫ v, ∫ w, g u v * g w v * nativeQCumulantDensity hl ![p.1, u, v, w] ∂μ ∂μ ∂μ) (I ×ˢ I) := by
      have h5 : ContinuousOn (fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
          g q.1.1.2 q.1.2 * g q.2 q.1.2 * nativeQCumulantDensity hl ![q.1.1.1.1, q.1.1.2, q.1.2, q.2])
          ((((I ×ˢ I) ×ˢ I) ×ˢ I) ×ˢ I) := by
        have hka : ContinuousOn (fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
            nativeQCumulantDensity hl ![q.1.1.1.1, q.1.1.2, q.1.2, q.2]) ((((I ×ˢ I) ×ˢ I) ×ˢ I) ×ˢ I) := by
          have hm : Continuous (fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => (![q.1.1.1.1, q.1.1.2, q.1.2, q.2] : Fin 4 → ℝ)) :=
            continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
          exact (hK4_c.comp hm.continuousOn fun q hq i _ => by
            fin_cases i; exact hq.1.1.1.1; exact hq.1.1.2; exact hq.1.2; exact hq.2).congr fun _ _ => rfl
        exact ((hg2.comp (by fun_prop : Continuous fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => (q.1.1.2, q.1.2)).continuousOn
            fun q hq => ⟨hq.1.1.2, hq.1.2⟩).mul
          (hg2.comp (by fun_prop : Continuous fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => (q.2, q.1.2)).continuousOn
            fun q hq => ⟨hq.2, hq.1.2⟩)).mul hka
      exact qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc)
        (qLaw_integral_continuousOn hl ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
          (qLaw_integral_continuousOn hl (((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod isCompact_Icc) h5))
    have hcA2 : ContinuousOn (fun p : ℝ × ℝ =>
        ∫ u, ∫ v, ∫ w, g u v * g u w * nativeQCumulantDensity hl ![u, v, p.2, w] ∂μ ∂μ ∂μ) (I ×ˢ I) := by
      have h5 : ContinuousOn (fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
          g q.1.1.2 q.1.2 * g q.1.1.2 q.2 * nativeQCumulantDensity hl ![q.1.1.2, q.1.2, q.1.1.1.2, q.2])
          ((((I ×ˢ I) ×ˢ I) ×ˢ I) ×ˢ I) := by
        have hka : ContinuousOn (fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
            nativeQCumulantDensity hl ![q.1.1.2, q.1.2, q.1.1.1.2, q.2]) ((((I ×ˢ I) ×ˢ I) ×ˢ I) ×ˢ I) := by
          have hm : Continuous (fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => (![q.1.1.2, q.1.2, q.1.1.1.2, q.2] : Fin 4 → ℝ)) :=
            continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
          exact (hK4_c.comp hm.continuousOn fun q hq i _ => by
            fin_cases i; exact hq.1.1.2; exact hq.1.2; exact hq.1.1.1.2; exact hq.2).congr fun _ _ => rfl
        exact ((hg2.comp (by fun_prop : Continuous fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => (q.1.1.2, q.1.2)).continuousOn
            fun q hq => ⟨hq.1.1.2, hq.1.2⟩).mul
          (hg2.comp (by fun_prop : Continuous fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => (q.1.1.2, q.2)).continuousOn
            fun q hq => ⟨hq.1.1.2, hq.2⟩)).mul hka
      exact qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc)
        (qLaw_integral_continuousOn hl ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
          (qLaw_integral_continuousOn hl (((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod isCompact_Icc) h5))
    have hcB : ContinuousOn (fun p : ℝ × ℝ =>
        ∫ u, ∫ v, ∫ u', ∫ v', g u v * g u' v' * nativeOmegaRaw hl ![p.1, u, v, p.2, u', v'] ∂μ ∂μ ∂μ ∂μ) (I ×ˢ I) := by
      have h6 : ContinuousOn (fun q : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ =>
          g q.1.1.1.2 q.1.1.2 * g q.1.2 q.2 * nativeOmegaRaw hl ![q.1.1.1.1.1, q.1.1.1.2, q.1.1.2, q.1.1.1.1.2, q.1.2, q.2])
          (((((I ×ˢ I) ×ˢ I) ×ˢ I) ×ˢ I) ×ˢ I) := by
        have hka : ContinuousOn (fun q : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ =>
            nativeOmegaRaw hl ![q.1.1.1.1.1, q.1.1.1.2, q.1.1.2, q.1.1.1.1.2, q.1.2, q.2])
            (((((I ×ˢ I) ×ˢ I) ×ˢ I) ×ˢ I) ×ˢ I) := by
          have hm : Continuous (fun q : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ =>
              (![q.1.1.1.1.1, q.1.1.1.2, q.1.1.2, q.1.1.1.1.2, q.1.2, q.2] : Fin 6 → ℝ)) :=
            continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
          exact (hOm_c.comp hm.continuousOn fun q hq i _ => by
            fin_cases i; exact hq.1.1.1.1.1; exact hq.1.1.1.2; exact hq.1.1.2; exact hq.1.1.1.1.2; exact hq.1.2; exact hq.2).congr fun _ _ => rfl
        exact ((hg2.comp (by fun_prop : Continuous fun q : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ => (q.1.1.1.2, q.1.1.2)).continuousOn
            fun q hq => ⟨hq.1.1.1.2, hq.1.1.2⟩).mul
          (hg2.comp (by fun_prop : Continuous fun q : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ => (q.1.2, q.2)).continuousOn
            fun q hq => ⟨hq.1.2, hq.2⟩)).mul hka
      exact qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc)
        (qLaw_integral_continuousOn hl ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
          (qLaw_integral_continuousOn hl (((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod isCompact_Icc)
            (qLaw_integral_continuousOn hl ((((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod isCompact_Icc).prod isCompact_Icc) h6)))
    exact continuousOn_const.mul (((continuousOn_const.add hcA1).add hcA2).add hcB)
  -- Proof by contradiction: if `B0 z t < 0`, pick an interior `(z₁, t₁) ∈ (-a, a)²` with `B0 z₁ t₁ < 0`
  -- and test `nativeFourTermForm hl 0 F_bump F_bump ≥ 0` on a localized tent `F_bump(z', u, v, t') = √φ(z') g(u, v) √ψ(t')`!
  change 0 ≤ Bfn z t
  rw [hBeq z hz t ht]
  by_contra hlt
  push_neg at hlt
  obtain ⟨δ₀, hδ₀, hneg0⟩ := Metric.continuousOn_iff.mp hB0_c (z, t) ⟨hz, ht⟩ (-B0 z t / 2) (by linarith)
  -- Move slightly inward from `(z, t)` to `(z₁, t₁) ∈ (-a, a)²` within `δ₀ / 2`!
  let s := min (1 / 2) (δ₀ / (4 * a))
  have hs0 : 0 < s := lt_min (by norm_num) (div_pos hδ₀ (by positivity))
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let z₁ := (1 - s) * z
  let t₁ := (1 - s) * t
  have hz₁_in : |z₁| < a := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - s)]
    have hz_abs : |z| ≤ a := abs_le.mpr hz
    nlinarith
  have ht₁_in : |t₁| < a := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - s)]
    have ht_abs : |t| ≤ a := abs_le.mpr ht
    nlinarith
  have hdist1 : dist (z₁, t₁) (z, t) < δ₀ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 : |z₁ - z| < δ₀ := by
      have : z₁ - z = -(s * z) := by dsimp only [z₁]; ring
      rw [this, abs_neg, abs_mul, abs_of_pos hs0]
      have hs2 : s ≤ δ₀ / (4 * a) := min_le_right _ _
      have hz_abs : |z| ≤ a := abs_le.mpr hz
      calc s * |z| ≤ (δ₀ / (4 * a)) * a := mul_le_mul hs2 hz_abs (abs_nonneg _) (by positivity)
        _ = δ₀ / 4 := by field_simp [ha.ne']
        _ < δ₀ := by linarith
    have h2 : |t₁ - t| < δ₀ := by
      have : t₁ - t = -(s * t) := by dsimp only [t₁]; ring
      rw [this, abs_neg, abs_mul, abs_of_pos hs0]
      have hs2 : s ≤ δ₀ / (4 * a) := min_le_right _ _
      have ht_abs : |t| ≤ a := abs_le.mpr ht
      calc s * |t| ≤ (δ₀ / (4 * a)) * a := mul_le_mul hs2 ht_abs (abs_nonneg _) (by positivity)
        _ = δ₀ / 4 := by field_simp [ha.ne']
        _ < δ₀ := by linarith
    exact max_lt h1 h2
  have hB1_neg : B0 z₁ t₁ < 0 := by
    have hd := hneg0 (z₁, t₁) ⟨abs_le.mp hz₁_in.le, abs_le.mp ht₁_in.le⟩ hdist1
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  obtain ⟨δ, hδ, hneg⟩ := Metric.continuousOn_iff.mp hB0_c (z₁, t₁) ⟨abs_le.mp hz₁_in.le, abs_le.mp ht₁_in.le⟩
    (-B0 z₁ t₁ / 2) (by linarith)
  let φ (u : ℝ) : ℝ := max 0 (δ - |u - z₁|)
  let ψ (v : ℝ) : ℝ := max 0 (δ - |v - t₁|)
  have hφ_c : Continuous φ := continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)
  have hψ_c : Continuous ψ := continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)
  let Fb (z' u v t' : ℝ) : ℝ := Real.sqrt (φ z') * g u v * Real.sqrt (ψ t')
  have hFb_sep : SepPolyApprox4 hl Fb := by
    have hprod : SepPolyApprox4 hl (fun z' u v t' => Real.sqrt (φ z') * (1 : ℝ) * (1 : ℝ) * Real.sqrt (ψ t')) :=
      sepPolyApprox4_of_prod4 hl (Real.continuous_sqrt.comp hφ_c).continuousOn continuousOn_const
        continuousOn_const (Real.continuous_sqrt.comp hψ_c).continuousOn
    have hmul := hprod.mul hl hg
    intro δ' hδ'
    obtain ⟨ι, hfin, P₀, P₁, P₂, P₃, hP⟩ := hmul δ' hδ'
    refine ⟨ι, hfin, P₀, P₁, P₂, P₃, fun z' u v t' hz' hu hv ht' => ?_⟩
    have := hP z' u v t' hz' hu hv ht'
    simpa only [mul_one, Fb, mul_assoc, mul_comm (g u v) (Real.sqrt (ψ t'))] using this
  have hform_nn : 0 ≤ nativeFourTermForm hl 0 Fb Fb :=
    nativeFourTermForm_zero_nonneg_of_sepPolyApprox hl hFb_sep
  have hform_eq : nativeFourTermForm hl 0 Fb Fb = ∫ z', ∫ t', φ z' * ψ t' * B0 z' t' ∂μ ∂μ := by
    rw [← nativeFullB_zero_integral_eq_fourTermForm hl hFb_sep.continuousOn hFb_sep.continuousOn]
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun z' hz' => ?_)
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun t' ht' => ?_)
    have hsqφ : Real.sqrt (φ z') * Real.sqrt (φ z') = φ z' := Real.mul_self_sqrt (le_max_left _ _)
    have hsqψ : Real.sqrt (ψ t') * Real.sqrt (ψ t') = ψ t' := Real.mul_self_sqrt (le_max_left _ _)
    unfold nativeFullB B0
    have hI : (∫ u, ∫ v, Fb z' u v t' * Fb z' u v t' ∂μ ∂μ) = φ z' * ψ t' * ∫ u, ∫ v, g u v * g u v ∂μ ∂μ := by
      simp_rw [← integral_const_mul]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun u _ => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun v _ => ?_)
      dsimp only [Fb]
      calc Real.sqrt (φ z') * g u v * Real.sqrt (ψ t') * (Real.sqrt (φ z') * g u v * Real.sqrt (ψ t'))
          = (Real.sqrt (φ z') * Real.sqrt (φ z')) * (Real.sqrt (ψ t') * Real.sqrt (ψ t')) * (g u v * g u v) := by ring
        _ = φ z' * ψ t' * (g u v * g u v) := by rw [hsqφ, hsqψ]
    have hA1 : (∫ u, ∫ v, ∫ w, Fb z' u v t' * Fb z' w v t' *
          markovKernelSubset hl {1, 2, 3} 0 (nativeQCumulantDensity hl) ![z', u, v, w] ∂μ ∂μ ∂μ) =
        φ z' * ψ t' * ∫ u, ∫ v, ∫ w, g u v * g w v * nativeQCumulantDensity hl ![z', u, v, w] ∂μ ∂μ ∂μ := by
      simp_rw [← integral_const_mul]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun u hu => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun v hv => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun w hw => ?_)
      dsimp only
      rw [markovKernelSubset_zero hl _ (chebR_gt_one hl) (nativeQCumulant_chebRep hl 4) (fun i => by
        fin_cases i; exact hz'; exact hu; exact hv; exact hw)]
      dsimp only [Fb]
      calc _ = (Real.sqrt (φ z') * Real.sqrt (φ z')) * (Real.sqrt (ψ t') * Real.sqrt (ψ t')) *
            (g u v * g w v * nativeQCumulantDensity hl ![z', u, v, w]) := by ring
        _ = φ z' * ψ t' * (g u v * g w v * nativeQCumulantDensity hl ![z', u, v, w]) := by rw [hsqφ, hsqψ]
    have hA2 : (∫ u, ∫ v, ∫ w, Fb z' u v t' * Fb z' u w t' *
          markovKernelSubset hl {0, 1, 3} 0 (nativeQCumulantDensity hl) ![u, v, t', w] ∂μ ∂μ ∂μ) =
        φ z' * ψ t' * ∫ u, ∫ v, ∫ w, g u v * g u w * nativeQCumulantDensity hl ![u, v, t', w] ∂μ ∂μ ∂μ := by
      simp_rw [← integral_const_mul]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun u hu => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun v hv => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun w hw => ?_)
      dsimp only
      rw [markovKernelSubset_zero hl _ (chebR_gt_one hl) (nativeQCumulant_chebRep hl 4) (fun i => by
        fin_cases i; exact hu; exact hv; exact ht'; exact hw)]
      dsimp only [Fb]
      calc _ = (Real.sqrt (φ z') * Real.sqrt (φ z')) * (Real.sqrt (ψ t') * Real.sqrt (ψ t')) *
            (g u v * g u w * nativeQCumulantDensity hl ![u, v, t', w]) := by ring
        _ = φ z' * ψ t' * (g u v * g u w * nativeQCumulantDensity hl ![u, v, t', w]) := by rw [hsqφ, hsqψ]
    have hB : (∫ u, ∫ v, ∫ u', ∫ v', Fb z' u v t' * Fb z' u' v' t' *
          markovKernelSubset hl {1, 2, 4, 5} 0 (nativeOmegaRaw hl) ![z', u, v, t', u', v'] ∂μ ∂μ ∂μ ∂μ) =
        φ z' * ψ t' * ∫ u, ∫ v, ∫ u', ∫ v', g u v * g u' v' * nativeOmegaRaw hl ![z', u, v, t', u', v'] ∂μ ∂μ ∂μ ∂μ := by
      simp_rw [← integral_const_mul]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun u hu => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun v hv => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun u' hu' => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun v' hv' => ?_)
      dsimp only
      rw [markovKernelSubset_zero hl _ (chebR_gt_one hl) (nativeOmegaRaw_chebRep hl) (fun i => by
        fin_cases i; exact hz'; exact hu; exact hv; exact ht'; exact hu'; exact hv')]
      dsimp only [Fb]
      calc _ = (Real.sqrt (φ z') * Real.sqrt (φ z')) * (Real.sqrt (ψ t') * Real.sqrt (ψ t')) *
            (g u v * g u' v' * nativeOmegaRaw hl ![z', u, v, t', u', v']) := by ring
        _ = φ z' * ψ t' * (g u v * g u' v' * nativeOmegaRaw hl ![z', u, v, t', u', v']) := by rw [hsqφ, hsqψ]
    dsimp only [nativeFullB, B0]
    rw [hI, hA1, hA2, hB]; ring
  -- Now show `∫ z', ∫ t', φ z' * ψ t' * B0 z' t' ∂μ ∂μ < 0`!
  have hle_neg : (∫ z', ∫ t', φ z' * ψ t' * B0 z' t' ∂μ ∂μ) ≤
      (B0 z₁ t₁ / 2) * (∫ z', φ z' ∂μ) * (∫ t', ψ t' ∂μ) := by
    have hrhs : (B0 z₁ t₁ / 2) * (∫ z', φ z' ∂μ) * (∫ t', ψ t' ∂μ) =
        ∫ z', ∫ t', φ z' * ψ t' * (B0 z₁ t₁ / 2) ∂μ ∂μ := by
      have h1 : ∀ z', (∫ t', φ z' * ψ t' * (B0 z₁ t₁ / 2) ∂μ) = (B0 z₁ t₁ / 2 * φ z') * ∫ t', ψ t' ∂μ := fun z' => by
        rw [← integral_const_mul]; congr 1; funext t'; ring
      simp_rw [h1, integral_mul_const, integral_const_mul]
    rw [hrhs]
    have hcont_l : ContinuousOn (fun p : ℝ × ℝ => φ p.1 * ψ p.2 * B0 p.1 p.2) (I ×ˢ I) :=
      ((hφ_c.comp continuous_fst).continuousOn.mul (hψ_c.comp continuous_snd).continuousOn).mul hB0_c
    have hcont_r : ContinuousOn (fun p : ℝ × ℝ => φ p.1 * ψ p.2 * (B0 z₁ t₁ / 2)) (I ×ˢ I) :=
      ((hφ_c.comp continuous_fst).continuousOn.mul (hψ_c.comp continuous_snd).continuousOn).mul continuousOn_const
    refine integral_mono_ae
      (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hcont_l))
      (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hcont_r))
      ((qLaw_ae_mem_Icc hl).mono fun z' hz' => ?_)
    refine integral_mono_ae
      (qLaw_integrable_of_continuousOn hl (hcont_l.comp (continuous_const.prodMk continuous_id).continuousOn fun t' ht' => ⟨hz', ht'⟩))
      (qLaw_integrable_of_continuousOn hl (hcont_r.comp (continuous_const.prodMk continuous_id).continuousOn fun t' ht' => ⟨hz', ht'⟩))
      ((qLaw_ae_mem_Icc hl).mono fun t' ht' => ?_)
    dsimp only
    by_cases hsup : |z' - z₁| < δ ∧ |t' - t₁| < δ
    · have hdist : dist (z', t') (z₁, t₁) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hsup.1 hsup.2
      have hB_le : B0 z' t' ≤ B0 z₁ t₁ / 2 := by
        have := hneg (z', t') ⟨hz', ht'⟩ hdist; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
      exact mul_le_mul_of_nonneg_left hB_le (mul_nonneg (le_max_left _ _) (le_max_left _ _))
    · have h0 : φ z' * ψ t' = 0 := by
        rcases not_and_or.mp hsup with h1 | h2
        · have : φ z' = 0 := max_eq_left (by linarith [not_lt.mp h1])
          rw [this, zero_mul]
        · have : ψ t' = 0 := max_eq_left (by linarith [not_lt.mp h2])
          rw [this, mul_zero]
      rw [h0, zero_mul, zero_mul]
  have hφ_pos : 0 < ∫ z', φ z' ∂μ := qLaw_integral_tent_pos hl hz₁_in hδ
  have hψ_pos : 0 < ∫ t', ψ t' ∂μ := qLaw_integral_tent_pos hl ht₁_in hδ
  have hstrict : (B0 z₁ t₁ / 2) * (∫ z', φ z' ∂μ) * (∫ t', ψ t' ∂μ) < 0 := by
    have h1 : B0 z₁ t₁ / 2 < 0 := by linarith
    have h2 : 0 < (∫ z', φ z' ∂μ) * (∫ t', ψ t' ∂μ) := mul_pos hφ_pos hψ_pos
    nlinarith
  linarith [hform_nn, hform_eq, hle_neg, hstrict]

set_option maxHeartbeats 2400000 in
/-- **1-Variable `I + K₄ ≥ 0` Kernel Positivity (Left & Right):**
for every continuous `h` on `[-a, a]` and every `(z, z₂) ∈ [-a, a]²`,
`0 ≤ ∫ h(u)² dμ(u) + ∫∫ h(u) h(w) κ₄(z, u, z₂, w) dμ(u) dμ(w)`.
Derived directly from `nativeFullB_zero_nonneg` by concentrating the second coordinate on `z₂`! -/
theorem nativeK4_oneVar_nonneg {lam : ℝ} (hl : 0 < lam) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    {z z₂ : ℝ}
    (hz : z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hz₂ : z₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    0 ≤ (∫ u, (h u) ^ 2 ∂(qLaw hl : Measure ℝ)) +
        ∫ u, ∫ w, h u * h w * nativeQCumulantDensity hl ![z, u, z₂, w]
          ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let a := bohrRawRadius lam
  let I := Set.Icc (-a) a
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  have hK4_c := (nativeQCumulant_chebRep hl 4).continuousOn_Icc hl (chebR_gt_one hl)
  have hOm_c := (nativeOmegaRaw_chebRep hl).continuousOn_Icc hl (chebR_gt_one hl)
  let Q (v : ℝ) : ℝ := ∫ u, ∫ w, h u * h w * nativeQCumulantDensity hl ![z, u, v, w] ∂μ ∂μ
  have hQ_c : ContinuousOn Q I := by
    have h3 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => h q.1.2 * h q.2 * nativeQCumulantDensity hl ![z, q.1.2, q.1.1, q.2])
        ((I ×ˢ I) ×ˢ I) := by
      have hm : Continuous (fun q : (ℝ × ℝ) × ℝ => (![z, q.1.2, q.1.1, q.2] : Fin 4 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
      exact (((hh.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.2).continuousOn fun q hq => hq.1.2).mul
        (hh.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.2).continuousOn fun q hq => hq.2)).mul
        ((hK4_c.comp hm.continuousOn fun q hq i _ => by fin_cases i; exact hz; exact hq.1.2; exact hq.1.1; exact hq.2).congr fun _ _ => rfl))
    exact qLaw_integral_continuousOn hl isCompact_Icc (qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) h3)
  -- First prove for interior `z₂' ∈ (-a, a)`, then extend to `z₂ ∈ [-a, a]` by continuity of `Q`!
  have hinterior : ∀ z₂' : ℝ, |z₂'| < a → 0 ≤ (∫ u, (h u) ^ 2 ∂μ) + Q z₂' := by
    intro z₂' hz₂'
    have hz₂'_I : z₂' ∈ I := abs_le.mp hz₂'.le
    obtain ⟨Mh0, hMh0⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
    let Mh := max Mh0 0 + 1
    have hMh_le : ∀ u ∈ I, |h u| ≤ Mh := fun u hu => by
      have := hMh0 u hu; rw [Real.norm_eq_abs] at this; dsimp only [Mh]; linarith [le_max_left Mh0 0]
    obtain ⟨Mρ0, hMρ0⟩ := isCompact_Icc.exists_bound_of_continuousOn (BohrBeyEquilibrium.density_cont hl).continuousOn
    let Mρ := max Mρ0 0 + 1
    have hMρ_le : ∀ u ∈ I, bohrRawQDensity lam u ≤ Mρ := fun u hu => by
      have := hMρ0 u hu; rw [Real.norm_eq_abs] at this; dsimp only [Mρ]
      linarith [le_abs_self (bohrRawQDensity lam u), le_max_left Mρ0 0]
    let MK4 := (nativeQCumulant_chebRep hl 4).norm
    let MOm := (nativeOmegaRaw_chebRep hl).norm
    have hR1 : 1 ≤ chebR lam := (chebR_gt_one hl).le
    have hMK4_nn : 0 ≤ MK4 := (nativeQCumulant_chebRep hl 4).norm_nonneg (by linarith)
    have hMOm_nn : 0 ≤ MOm := (nativeOmegaRaw_chebRep hl).norm_nonneg (by linarith)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ₁, hδ₁, hQnear⟩ := Metric.continuousOn_iff.mp hQ_c z₂' hz₂'_I (ε / 2) (by positivity)
    let C_err := Mh ^ 2 * (MK4 + MOm) * (2 * Mρ) + 1
    have hCerr : 0 < C_err := by positivity
    let δ := min δ₁ (ε / (2 * C_err))
    have hδ : 0 < δ := lt_min hδ₁ (div_pos hε (by positivity))
    let φ (v : ℝ) : ℝ := max 0 (δ - |v - z₂'|)
    have hφ_pos : 0 < ∫ v, φ v ∂μ := qLaw_integral_tent_pos hl hz₂' hδ
    let Z := ∫ v, φ v ∂μ
    let ψ (v : ℝ) : ℝ := Real.sqrt (φ v / Z)
    have hψ_c : Continuous ψ :=
      Real.continuous_sqrt.comp ((continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)).div_const Z)
    have hψ_sq : ∀ v, ψ v * ψ v = φ v / Z := fun v => Real.mul_self_sqrt (div_nonneg (le_max_left _ _) hφ_pos.le)
    have hψ_l2 : (∫ v, ψ v * ψ v ∂μ) = 1 := by
      simp_rw [hψ_sq, div_eq_mul_inv, integral_mul_const]; exact mul_inv_cancel₀ hφ_pos.ne'
    -- Elementary Cauchy–Schwarz via `0 ≤ ∫ (|ψ v| - t * ind v)^2 dμ` for all `t : ℝ`!
    have hψ_l1_sq : (∫ v, |ψ v| ∂μ) ^ 2 ≤ 2 * δ * Mρ := by
      let S_int := Set.Icc (z₂' - δ) (z₂' + δ)
      let ind (v : ℝ) : ℝ := Set.indicator S_int (fun _ => (1 : ℝ)) v
      have hprod : ∀ v, |ψ v| = |ψ v| * ind v := fun v => by
        dsimp only [ind, Set.indicator]
        split_ifs with hv
        · ring
        · have hnot : δ ≤ |v - z₂'| := by
            by_contra hlt; push_neg at hlt
            exact hv ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
          have hφ0 : φ v = 0 := max_eq_left (by linarith)
          simp [ψ, hφ0]
      have hind_sq : ∀ v, ind v * ind v = ind v := fun v => by
        dsimp only [ind, Set.indicator]; split_ifs <;> ring
      have hind_int : Integrable ind μ :=
        (integrable_const (1 : ℝ)).indicator measurableSet_Icc
      have hψ_int : Integrable (fun v => |ψ v|) μ :=
        qLaw_integrable_of_continuousOn hl hψ_c.abs.continuousOn
      have hψ2_int : Integrable (fun v => |ψ v| ^ 2) μ :=
        qLaw_integrable_of_continuousOn hl (hψ_c.abs.pow 2).continuousOn
      have hψ2_eq : (∫ v, |ψ v| ^ 2 ∂μ) = 1 := by
        have hrew : (fun v => |ψ v| ^ 2) = fun v => ψ v * ψ v := funext fun v => by rw [sq_abs, sq]
        rw [hrew, hψ_l2]
      let A := ∫ v, |ψ v| ∂μ
      let B := ∫ v, ind v ∂μ
      have hB_nn : 0 ≤ B := integral_nonneg fun v => by dsimp only [ind, Set.indicator]; split_ifs <;> norm_num
      have hquad : ∀ t : ℝ, 0 ≤ 1 - 2 * t * A + t ^ 2 * B := fun t => by
        have hnn : 0 ≤ ∫ v, (|ψ v| - t * ind v) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
        have hexp : (fun v => (|ψ v| - t * ind v) ^ 2) =
            fun v => |ψ v| ^ 2 + ((-2 * t) * |ψ v| + t ^ 2 * ind v) := funext fun v => by
          have h1 := hprod v; have h2 := hind_sq v
          calc (|ψ v| - t * ind v) ^ 2
              = |ψ v| ^ 2 - 2 * t * (|ψ v| * ind v) + t ^ 2 * (ind v * ind v) := by ring
            _ = |ψ v| ^ 2 - 2 * t * |ψ v| + t ^ 2 * ind v := by rw [← h1, h2]
            _ = |ψ v| ^ 2 + ((-2 * t) * |ψ v| + t ^ 2 * ind v) := by ring
        have h1int : Integrable (fun v => (-2 * t) * |ψ v|) μ := hψ_int.const_mul (-2 * t)
        have h2int : Integrable (fun v => t ^ 2 * ind v) μ := hind_int.const_mul (t ^ 2)
        have h12int : Integrable (fun v => (-2 * t) * |ψ v| + t ^ 2 * ind v) μ := h1int.add h2int
        have hadd1 := integral_add hψ2_int h12int
        have hadd2 := integral_add h1int h2int
        change (∫ v, (|ψ v| ^ 2 + ((-2 * t) * |ψ v| + t ^ 2 * ind v)) ∂μ) =
          (∫ v, |ψ v| ^ 2 ∂μ) + ∫ v, ((-2 * t) * |ψ v| + t ^ 2 * ind v) ∂μ at hadd1
        change (∫ v, ((-2 * t) * |ψ v| + t ^ 2 * ind v) ∂μ) =
          (∫ v, (-2 * t) * |ψ v| ∂μ) + ∫ v, t ^ 2 * ind v ∂μ at hadd2
        rw [hexp, hadd1, hadd2, integral_const_mul, integral_const_mul, hψ2_eq] at hnn
        change 0 ≤ 1 + ((-2 * t) * A + t ^ 2 * B) at hnn
        linarith
      have hAB : A ^ 2 ≤ B := by
        by_cases hB0 : B = 0
        · have hA0 : A = 0 := by
            by_contra hAne
            have := hquad (1 / A)
            rw [hB0, mul_zero, add_zero, mul_assoc, div_mul_cancel₀ _ hAne] at this
            linarith
          rw [hA0, hB0]; norm_num
        · have hBpos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
          have hq := hquad (A / B)
          have hmul := mul_nonneg hq hBpos.le
          have hsimp : (1 - 2 * (A / B) * A + (A / B) ^ 2 * B) * B = B - A ^ 2 := by
            field_simp [hBpos.ne']; ring
          rw [hsimp] at hmul; linarith
      -- Bound `B = ∫ ind v dμ ≤ 2 * δ * Mρ` via `qLaw_integral_eq_density`!
      have hB_le : B ≤ 2 * δ * Mρ := by
        dsimp only [B]
        rw [qLaw_integral_eq_density hl]
        have hrew : (fun v => ind v * bohrRawQDensity lam v) = Set.indicator S_int (bohrRawQDensity lam) := by
          funext v; dsimp only [ind, Set.indicator]; split_ifs <;> ring
        rw [hrew, integral_indicator measurableSet_Icc]
        have hρ_le : ∀ v ∈ S_int, bohrRawQDensity lam v ≤ Mρ := fun v _ => by
          by_cases hv : v ∈ I
          · exact hMρ_le v hv
          · have hge : a ≤ |v| := by
              by_contra hlt; push_neg at hlt; exact hv (abs_le.mp hlt.le)
            rw [(bohr_raw_q_density_support hl).2 hge]
            dsimp only [Mρ]; linarith [le_max_right Mρ0 0]
        calc ∫ v in S_int, bohrRawQDensity lam v
            ≤ ∫ _ in S_int, Mρ :=
              setIntegral_mono_on (BohrBeyEquilibrium.density_cont hl).integrableOn_Icc
                (integrableOn_const (C := Mρ) (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hρ_le
          _ = 2 * δ * Mρ := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                ENNReal.toReal_ofReal (by linarith)]
              ring
      exact hAB.trans hB_le
    -- Test `nativeFullB_zero_nonneg` on `g(u, v) = h u * ψ v`!
    have hg_sep : SepPolyApprox4 hl (fun _ u v _ => h u * ψ v) := by
      have hp := sepPolyApprox4_of_prod4 hl (f₀ := fun _ => (1 : ℝ)) (f₃ := fun _ => (1 : ℝ))
        continuousOn_const hh hψ_c.continuousOn continuousOn_const
      intro δ' hδ'
      obtain ⟨ι, hfin, P₀, P₁, P₂, P₃, hP⟩ := hp δ' hδ'
      exact ⟨ι, hfin, P₀, P₁, P₂, P₃, fun x₀ u v x₃ hx₀ hu hv hx₃ => by
        simpa only [one_mul, mul_one] using hP x₀ u v x₃ hx₀ hu hv hx₃⟩
    have hBnn := nativeFullB_zero_nonneg hl hg_sep (x := 0) (y := 0) hz hz
    -- Expand the 4 terms of `nativeFullB hl 0 (fun _ u v _ => h u * ψ v) ... (0, z) (0, z)`!
    have hI_eq : (∫ u, ∫ v, (h u * ψ v) * (h u * ψ v) ∂μ ∂μ) = ∫ u, (h u) ^ 2 ∂μ := by
      have hrew : (fun u => ∫ v, (h u * ψ v) * (h u * ψ v) ∂μ) = fun u => (h u) ^ 2 * ∫ v, ψ v * ψ v ∂μ := by
        funext u
        rw [← integral_const_mul]
        congr 1; funext v; ring
      rw [hrew, hψ_l2]; simp
    have hA1_eq : (∫ u, ∫ v, ∫ w, (h u * ψ v) * (h w * ψ v) *
          markovKernelSubset hl {1, 2, 3} 0 (nativeQCumulantDensity hl) ![z, u, v, w] ∂μ ∂μ ∂μ) =
        ∫ v, (ψ v * ψ v) * Q v ∂μ := by
      have h1 : ∀ u ∈ I, (∫ v, ∫ w, (h u * ψ v) * (h w * ψ v) *
            markovKernelSubset hl {1, 2, 3} 0 (nativeQCumulantDensity hl) ![z, u, v, w] ∂μ ∂μ) =
          ∫ v, (ψ v * ψ v) * (∫ w, h u * h w * nativeQCumulantDensity hl ![z, u, v, w] ∂μ) ∂μ := fun u hu => by
        refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun v hv => ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun w hw => ?_)
        dsimp only
        rw [markovKernelSubset_zero hl _ (chebR_gt_one hl) (nativeQCumulant_chebRep hl 4) (fun i => by
          fin_cases i; exact hz; exact hu; exact hv; exact hw)]
        ring
      rw [integral_congr_ae ((qLaw_ae_mem_Icc hl).mono h1)]
      have hcont_uv : ContinuousOn (fun p : ℝ × ℝ =>
          (ψ p.2 * ψ p.2) * ∫ w, h p.1 * h w * nativeQCumulantDensity hl ![z, p.1, p.2, w] ∂μ) (I ×ˢ I) := by
        have h3 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => h q.1.1 * h q.2 * nativeQCumulantDensity hl ![z, q.1.1, q.1.2, q.2])
            ((I ×ˢ I) ×ˢ I) := by
          have hm : Continuous (fun q : (ℝ × ℝ) × ℝ => (![z, q.1.1, q.1.2, q.2] : Fin 4 → ℝ)) :=
            continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
          exact (((hh.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.1).continuousOn fun q hq => hq.1.1).mul
            (hh.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.2).continuousOn fun q hq => hq.2)).mul
            ((hK4_c.comp hm.continuousOn fun q hq i _ => by fin_cases i; exact hz; exact hq.1.1; exact hq.1.2; exact hq.2).congr fun _ _ => rfl))
        exact ((hψ_c.comp continuous_snd).mul (hψ_c.comp continuous_snd)).continuousOn.mul
          (qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) h3)
      rw [qLaw_integral_swap hl hcont_uv]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun v _ => ?_)
      dsimp only
      rw [integral_const_mul]
    have hA1_le : (∫ v, (ψ v * ψ v) * Q v ∂μ) ≤ Q z₂' + ε / 2 := by
      have hrew : Q z₂' + ε / 2 = ∫ v, (ψ v * ψ v) * (Q z₂' + ε / 2) ∂μ := by
        rw [integral_mul_const, hψ_l2, one_mul]
      rw [hrew]
      refine integral_mono_ae
        (qLaw_integrable_of_continuousOn hl ((hψ_c.mul hψ_c).continuousOn.mul hQ_c))
        (qLaw_integrable_of_continuousOn hl ((hψ_c.mul hψ_c).continuousOn.mul continuousOn_const))
        ((qLaw_ae_mem_Icc hl).mono fun v hv => ?_)
      dsimp only
      by_cases hnear : |v - z₂'| < δ
      · have hlt1 : dist v z₂' < δ₁ := by
          rw [Real.dist_eq]; exact lt_of_lt_of_le hnear (min_le_left _ _)
        have hQ_le : Q v ≤ Q z₂' + ε / 2 := by
          have := hQnear v hv hlt1; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
        exact mul_le_mul_of_nonneg_left hQ_le (mul_self_nonneg _)
      · have hφ0 : φ v = 0 := max_eq_left (by linarith [not_lt.mp hnear])
        have hψ0 : ψ v * ψ v = 0 := by rw [hψ_sq, hφ0, zero_div]
        rw [hψ0, zero_mul, zero_mul]
    have hA2_le : |(∫ u, ∫ v, ∫ w, (h u * ψ v) * (h u * ψ w) *
          markovKernelSubset hl {0, 1, 3} 0 (nativeQCumulantDensity hl) ![u, v, z, w] ∂μ ∂μ ∂μ)| ≤
        Mh ^ 2 * MK4 * (2 * δ * Mρ) := by
      have hA2_eq : (∫ u, ∫ v, ∫ w, (h u * ψ v) * (h u * ψ w) *
            markovKernelSubset hl {0, 1, 3} 0 (nativeQCumulantDensity hl) ![u, v, z, w] ∂μ ∂μ ∂μ) =
          ∫ u, ∫ v, ∫ w, (h u * ψ v) * (h u * ψ w) *
            nativeQCumulantDensity hl ![u, v, z, w] ∂μ ∂μ ∂μ := by
        refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun u hu => ?_)
        refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun v hv => ?_)
        refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun w hw => ?_)
        dsimp only
        rw [markovKernelSubset_zero hl _ (chebR_gt_one hl) (nativeQCumulant_chebRep hl 4) (xs := ![u, v, z, w]) (fun i => by
          fin_cases i; exact hu; exact hv; exact hz; exact hw)]
      rw [hA2_eq]
      have h4 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => (h q.1.1 * ψ q.1.2) * (h q.1.1 * ψ q.2) *
          nativeQCumulantDensity hl ![q.1.1, q.1.2, z, q.2]) ((I ×ˢ I) ×ˢ I) := by
        have hm : Continuous (fun q : (ℝ × ℝ) × ℝ => (![q.1.1, q.1.2, z, q.2] : Fin 4 → ℝ)) :=
          continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
        exact (((hh.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.1).continuousOn fun q hq => hq.1.1).mul
          (hψ_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.2)).continuousOn).mul
          ((hh.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.1).continuousOn fun q hq => hq.1.1).mul
            (hψ_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.2)).continuousOn)).mul
          ((hK4_c.comp hm.continuousOn fun (q : (ℝ × ℝ) × ℝ) (hq : q ∈ (I ×ˢ I) ×ˢ I) i _ => by
            fin_cases i; exact hq.1.1; exact hq.1.2; exact hz; exact hq.2).congr fun _ _ => rfl)
      have hIc : IsCompact I := isCompact_Icc
      have h4' := qLaw_integral_continuousOn hl (hIc.prod hIc)
        (g := fun p w => (h p.1 * ψ p.2) * (h p.1 * ψ w) * nativeQCumulantDensity hl ![p.1, p.2, z, w]) h4
      have h4'' := qLaw_integral_continuousOn hl hIc
        (g := fun u v => ∫ w, (h u * ψ v) * (h u * ψ w) * nativeQCumulantDensity hl ![u, v, z, w] ∂μ) h4'
      have hbd_u : ∀ u ∈ I, |∫ v, ∫ w, (h u * ψ v) * (h u * ψ w) *
            nativeQCumulantDensity hl ![u, v, z, w] ∂μ ∂μ| ≤
          Mh ^ 2 * MK4 * (∫ v, |ψ v| ∂μ) ^ 2 := fun u hu => by
        have hbd_v : ∀ v ∈ I, |∫ w, (h u * ψ v) * (h u * ψ w) *
              nativeQCumulantDensity hl ![u, v, z, w] ∂μ| ≤
            Mh ^ 2 * MK4 * |ψ v| * ∫ w, |ψ w| ∂μ := fun v hv => by
          have hc_w : ContinuousOn (fun w => (h u * ψ v) * (h u * ψ w) * nativeQCumulantDensity hl ![u, v, z, w]) I :=
            h4.comp (continuous_const (y := (u, v)).prodMk continuous_id).continuousOn fun w hw => ⟨⟨hu, hv⟩, hw⟩
          have hle_w : (∫ w, |(h u * ψ v) * (h u * ψ w) * nativeQCumulantDensity hl ![u, v, z, w]| ∂μ) ≤
              ∫ w, (Mh ^ 2 * MK4 * |ψ v|) * |ψ w| ∂μ := by
            refine integral_mono_ae (qLaw_integrable_of_continuousOn hl hc_w.abs)
              (qLaw_integrable_of_continuousOn hl (continuousOn_const.mul hψ_c.abs.continuousOn))
              ((qLaw_ae_mem_Icc hl).mono fun w hw => ?_)
            have hku := (nativeQCumulant_chebRep hl 4).eval_abs_le hl hR1 (xs := ![u, v, z, w])
              (fun i => by fin_cases i; exact hu; exact hv; exact hz; exact hw)
            have hsq_u : |h u| * |h u| ≤ Mh ^ 2 := by
              rw [sq]; exact mul_le_mul (hMh_le u hu) (hMh_le u hu) (abs_nonneg _) (by positivity)
            dsimp only
            rw [abs_mul, abs_mul, abs_mul, abs_mul]
            calc |h u| * |ψ v| * (|h u| * |ψ w|) * |nativeQCumulantDensity hl ![u, v, z, w]|
                = (|h u| * |h u|) * |nativeQCumulantDensity hl ![u, v, z, w]| * |ψ v| * |ψ w| := by ring
              _ ≤ (Mh ^ 2 * MK4 * |ψ v|) * |ψ w| :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul hsq_u hku (abs_nonneg _) (sq_nonneg _)) (abs_nonneg _)) (abs_nonneg _)
          calc |∫ w, (h u * ψ v) * (h u * ψ w) * nativeQCumulantDensity hl ![u, v, z, w] ∂μ|
              ≤ ∫ w, |(h u * ψ v) * (h u * ψ w) * nativeQCumulantDensity hl ![u, v, z, w]| ∂μ := abs_integral_le_integral_abs
            _ ≤ ∫ w, (Mh ^ 2 * MK4 * |ψ v|) * |ψ w| ∂μ := hle_w
            _ = Mh ^ 2 * MK4 * |ψ v| * ∫ w, |ψ w| ∂μ := integral_const_mul _ _
        have hle_v : (∫ v, |∫ w, (h u * ψ v) * (h u * ψ w) * nativeQCumulantDensity hl ![u, v, z, w] ∂μ| ∂μ) ≤
            ∫ v, (Mh ^ 2 * MK4 * ∫ w, |ψ w| ∂μ) * |ψ v| ∂μ := by
          refine integral_mono_ae
            (qLaw_integrable_of_continuousOn hl (h4'.comp (continuous_const.prodMk continuous_id).continuousOn fun v hv => ⟨hu, hv⟩).abs)
            (qLaw_integrable_of_continuousOn hl (continuousOn_const.mul hψ_c.abs.continuousOn))
            ((qLaw_ae_mem_Icc hl).mono fun v hv => by
              have hb := hbd_v v hv
              dsimp only; linarith)
        calc |∫ v, ∫ w, (h u * ψ v) * (h u * ψ w) * nativeQCumulantDensity hl ![u, v, z, w] ∂μ ∂μ|
            ≤ ∫ v, |∫ w, (h u * ψ v) * (h u * ψ w) * nativeQCumulantDensity hl ![u, v, z, w] ∂μ| ∂μ := abs_integral_le_integral_abs
          _ ≤ ∫ v, (Mh ^ 2 * MK4 * ∫ w, |ψ w| ∂μ) * |ψ v| ∂μ := hle_v
          _ = Mh ^ 2 * MK4 * (∫ v, |ψ v| ∂μ) ^ 2 := by rw [integral_const_mul]; ring
      have hstep : |∫ u, ∫ v, ∫ w, (h u * ψ v) * (h u * ψ w) * nativeQCumulantDensity hl ![u, v, z, w] ∂μ ∂μ ∂μ| ≤
          Mh ^ 2 * MK4 * (∫ v, |ψ v| ∂μ) ^ 2 := by
        refine abs_integral_le_integral_abs.trans ?_
        have hle_u : (∫ u, |∫ v, ∫ w, (h u * ψ v) * (h u * ψ w) * nativeQCumulantDensity hl ![u, v, z, w] ∂μ ∂μ| ∂μ) ≤
            ∫ _u, Mh ^ 2 * MK4 * (∫ v, |ψ v| ∂μ) ^ 2 ∂μ :=
          integral_mono_ae (qLaw_integrable_of_continuousOn hl h4''.abs) (integrable_const _)
            ((qLaw_ae_mem_Icc hl).mono hbd_u)
        simpa using hle_u
      exact hstep.trans (mul_le_mul_of_nonneg_left hψ_l1_sq (by positivity))
    have hB_le : |(∫ u, ∫ v, ∫ u', ∫ v', (h u * ψ v) * (h u' * ψ v') *
          markovKernelSubset hl {1, 2, 4, 5} 0 (nativeOmegaRaw hl) ![z, u, v, z, u', v'] ∂μ ∂μ ∂μ ∂μ)| ≤
        Mh ^ 2 * MOm * (2 * δ * Mρ) := by
      have hcB : ContinuousOn (fun xs : Fin 4 → ℝ => (h (xs 0) * ψ (xs 1)) * (h (xs 2) * ψ (xs 3)) *
          nativeOmegaRaw hl ![z, xs 0, xs 1, z, xs 2, xs 3]) (Set.pi Set.univ fun _ : Fin 4 => I) := by
        have hm : Continuous (fun xs : Fin 4 → ℝ => (![z, xs 0, xs 1, z, xs 2, xs 3] : Fin 6 → ℝ)) :=
          continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
        have hc0 : ContinuousOn (fun xs : Fin 4 → ℝ => h (xs 0)) (Set.pi Set.univ fun _ : Fin 4 => I) :=
          hh.comp (continuous_apply 0).continuousOn fun xs hxs => hxs 0 (Set.mem_univ _)
        have hc2 : ContinuousOn (fun xs : Fin 4 → ℝ => h (xs 2)) (Set.pi Set.univ fun _ : Fin 4 => I) :=
          hh.comp (continuous_apply 2).continuousOn fun xs hxs => hxs 2 (Set.mem_univ _)
        have hcOm : ContinuousOn (fun xs : Fin 4 → ℝ => nativeOmegaRaw hl ![z, xs 0, xs 1, z, xs 2, xs 3])
            (Set.pi Set.univ fun _ : Fin 4 => I) :=
          (hOm_c.comp hm.continuousOn fun xs hxs i _ => by
            fin_cases i; exact hz; exact hxs 0 (Set.mem_univ _); exact hxs 1 (Set.mem_univ _); exact hz;
            exact hxs 2 (Set.mem_univ _); exact hxs 3 (Set.mem_univ _)).congr fun _ _ => rfl
        exact ((hc0.mul (hψ_c.comp (continuous_apply 1)).continuousOn).mul
          (hc2.mul (hψ_c.comp (continuous_apply 3)).continuousOn)).mul hcOm
      have heq_pi : (∫ u, ∫ v, ∫ u', ∫ v', (h u * ψ v) * (h u' * ψ v') *
            markovKernelSubset hl {1, 2, 4, 5} 0 (nativeOmegaRaw hl) ![z, u, v, z, u', v'] ∂μ ∂μ ∂μ ∂μ) =
          ∫ xs : Fin 4 → ℝ, (h (xs 0) * ψ (xs 1)) * (h (xs 2) * ψ (xs 3)) *
            nativeOmegaRaw hl ![z, xs 0, xs 1, z, xs 2, xs 3] ∂(Measure.pi fun _ : Fin 4 => μ) := by
        rw [pi_integral_fin4_curried hl (f := fun u v u' v' => (h u * ψ v) * (h u' * ψ v') * nativeOmegaRaw hl ![z, u, v, z, u', v']) hcB]
        refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun u hu => ?_)
        refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun v hv => ?_)
        refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun u' hu' => ?_)
        refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun v' hv' => ?_)
        dsimp only
        rw [markovKernelSubset_zero hl _ (chebR_gt_one hl) (nativeOmegaRaw_chebRep hl) (xs := ![z, u, v, z, u', v']) (fun i => by
          fin_cases i; exact hz; exact hu; exact hv; exact hz; exact hu'; exact hv')]
      rw [heq_pi]
      have hcr : ContinuousOn (fun xs : Fin 4 → ℝ => Mh ^ 2 * MOm * (|ψ (xs 1)| * |ψ (xs 3)|))
          (Set.pi Set.univ fun _ : Fin 4 => I) :=
        continuousOn_const.mul ((hψ_c.abs.comp (continuous_apply 1)).continuousOn.mul
          (hψ_c.abs.comp (continuous_apply 3)).continuousOn)
      have hstep : |∫ xs : Fin 4 → ℝ, (h (xs 0) * ψ (xs 1)) * (h (xs 2) * ψ (xs 3)) *
            nativeOmegaRaw hl ![z, xs 0, xs 1, z, xs 2, xs 3] ∂(Measure.pi fun _ : Fin 4 => μ)| ≤
          ∫ xs : Fin 4 → ℝ, Mh ^ 2 * MOm * (|ψ (xs 1)| * |ψ (xs 3)|) ∂(Measure.pi fun _ : Fin 4 => μ) := by
        refine abs_integral_le_integral_abs.trans (integral_mono_ae
          (qLaw_pi_integrable_of_continuousOn hl hcB.abs) (qLaw_pi_integrable_of_continuousOn hl hcr)
          ((qLaw_pi_ae_mem_Icc hl 4).mono fun xs hxs => ?_))
        have hku := (nativeOmegaRaw_chebRep hl).eval_abs_le hl hR1 (xs := ![z, xs 0, xs 1, z, xs 2, xs 3]) (fun i => by
          fin_cases i; exact hz; exact hxs 0; exact hxs 1; exact hz; exact hxs 2; exact hxs 3)
        have h02 : |h (xs 0)| * |h (xs 2)| ≤ Mh ^ 2 := by
          rw [sq]; exact mul_le_mul (hMh_le _ (hxs 0)) (hMh_le _ (hxs 2)) (abs_nonneg _) (by positivity)
        dsimp only
        rw [abs_mul, abs_mul, abs_mul, abs_mul]
        calc |h (xs 0)| * |ψ (xs 1)| * (|h (xs 2)| * |ψ (xs 3)|) * |nativeOmegaRaw hl ![z, xs 0, xs 1, z, xs 2, xs 3]|
            = (|h (xs 0)| * |h (xs 2)|) * |nativeOmegaRaw hl ![z, xs 0, xs 1, z, xs 2, xs 3]| * (|ψ (xs 1)| * |ψ (xs 3)|) := by ring
          _ ≤ Mh ^ 2 * MOm * (|ψ (xs 1)| * |ψ (xs 3)|) :=
              mul_le_mul_of_nonneg_right (mul_le_mul h02 hku (abs_nonneg _) (sq_nonneg _)) (by positivity)
      rw [pi_integral_fin4_curried hl (f := fun _ v _ v' => Mh ^ 2 * MOm * (|ψ v| * |ψ v'|)) hcr] at hstep
      simp_rw [integral_const_mul, integral_const, probReal_univ, one_smul, integral_mul_const] at hstep
      have hsq_eq : Mh ^ 2 * MOm * ((∫ v, |ψ v| ∂μ) * ∫ v', |ψ v'| ∂μ) = Mh ^ 2 * MOm * (∫ v, |ψ v| ∂μ) ^ 2 := by ring
      rw [hsq_eq] at hstep
      exact hstep.trans (mul_le_mul_of_nonneg_left hψ_l1_sq (by positivity))
    -- Combine `0 ≤ nativeFullB` with `hI_eq`, `hA1_eq`, `hA1_le`, `hA2_le`, `hB_le`!
    unfold nativeFullB at hBnn
    dsimp only at hBnn
    rw [hI_eq, hA1_eq] at hBnn
    have hsum_nn : 0 ≤ (∫ u, (h u) ^ 2 ∂μ) + (∫ v, (ψ v * ψ v) * Q v ∂μ) +
        (∫ u, ∫ v, ∫ w, (h u * ψ v) * (h u * ψ w) *
          markovKernelSubset hl {0, 1, 3} 0 (nativeQCumulantDensity hl) ![u, v, z, w] ∂μ ∂μ ∂μ) +
        (∫ u, ∫ v, ∫ u', ∫ v', (h u * ψ v) * (h u' * ψ v') *
          markovKernelSubset hl {1, 2, 4, 5} 0 (nativeOmegaRaw hl) ![z, u, v, z, u', v'] ∂μ ∂μ ∂μ ∂μ) := by
      linarith
    have hδerr : (Mh ^ 2 * MK4 + Mh ^ 2 * MOm) * (2 * δ * Mρ) ≤ ε / 2 := by
      have hδ2 : δ ≤ ε / (2 * C_err) := min_le_right _ _
      have hcoeff : (Mh ^ 2 * MK4 + Mh ^ 2 * MOm) * (2 * Mρ) ≤ C_err := by dsimp only [C_err]; nlinarith
      calc (Mh ^ 2 * MK4 + Mh ^ 2 * MOm) * (2 * δ * Mρ)
          = ((Mh ^ 2 * MK4 + Mh ^ 2 * MOm) * (2 * Mρ)) * δ := by ring
        _ ≤ C_err * δ := mul_le_mul_of_nonneg_right hcoeff hδ.le
        _ ≤ C_err * (ε / (2 * C_err)) := mul_le_mul_of_nonneg_left hδ2 hCerr.le
        _ = ε / 2 := by field_simp [hCerr.ne']
    linarith [hsum_nn, hA1_le, (abs_le.mp hA2_le).2, (abs_le.mp hB_le).2, hδerr]
  -- Extend from `|z₂'| < a` to `z₂ ∈ [-a, a]` by continuity of `Q`!
  by_contra hlt
  push_neg at hlt
  obtain ⟨δ₀, hδ₀, hnear⟩ := Metric.continuousOn_iff.mp hQ_c z₂ hz₂ (-((∫ u, (h u) ^ 2 ∂μ) + Q z₂) / 2) (by linarith)
  let s := min (1 / 2) (δ₀ / (2 * a))
  have hs0 : 0 < s := lt_min (by norm_num) (div_pos hδ₀ (by positivity))
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let z₂' := (1 - s) * z₂
  have hz₂'_in : |z₂'| < a := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - s)]; nlinarith [abs_le.mpr hz₂]
  have hdist : dist z₂' z₂ < δ₀ := by
    rw [Real.dist_eq, show z₂' - z₂ = -(s * z₂) by dsimp only [z₂']; ring, abs_neg, abs_mul, abs_of_pos hs0]
    calc s * |z₂| ≤ (δ₀ / (2 * a)) * a := mul_le_mul (min_le_right _ _) (abs_le.mpr hz₂) (abs_nonneg _) (by positivity)
      _ = δ₀ / 2 := by field_simp [ha.ne']
      _ < δ₀ := by linarith
  have hQdiff := hnear z₂' (abs_le.mp hz₂'_in.le) hdist
  rw [Real.dist_eq] at hQdiff
  linarith [hinterior z₂' hz₂'_in, (abs_lt.mp hQdiff).2]

/-- Symmetric version of `nativeK4_oneVar_nonneg` for the `A₂` kernel `κ₄(z₁, v, t, w)`:
by cyclic shift `![z₁, v, t, w] = ![t, w, z₁, v]` = `![t, v, z₁, w]` (after reversal). -/
theorem nativeK4_oneVar_nonneg_right {lam : ℝ} (hl : 0 < lam) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    {z₁ t : ℝ}
    (hz₁ : z₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (ht : t ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    0 ≤ (∫ v, (h v) ^ 2 ∂(qLaw hl : Measure ℝ)) +
        ∫ v, ∫ w, h v * h w * nativeQCumulantDensity hl ![z₁, v, t, w]
          ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  have hsymm : ∀ v w : ℝ, nativeQCumulantDensity hl ![z₁, v, t, w] = nativeQCumulantDensity hl ![t, v, z₁, w] := fun v w => by
    have h1 := nativeQCumulantDensity_rev hl ![z₁, v, t, w]
    have hrev : (![z₁, v, t, w] : Fin 4 → ℝ) ∘ Fin.rev = ![w, t, v, z₁] := by
      funext i; fin_cases i <;> rfl
    rw [hrev] at h1
    have h2 := nativeQCumulantDensity_cyc hl ![w, t, v, z₁]
    have hcyc : (![w, t, v, z₁] : Fin 4 → ℝ) ∘ finCycNext = ![t, v, z₁, w] := by
      funext i; fin_cases i <;> rfl
    rw [hcyc] at h2
    exact (h2.trans h1).symm
  simp_rw [hsymm]
  exact nativeK4_oneVar_nonneg hl hh ht hz₁

private theorem mehler_I_orth {lam : ℝ} (hl : 0 < lam)
    {K g g₁ g₂ g₀ : ℝ → ℝ → ℝ}
    (hK_c : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hK_int1 : ∀ u ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam), (∫ v, K u v ∂(qLaw hl : Measure ℝ)) = 1)
    (hK_int1_left : ∀ v ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam), (∫ u, K u v ∂(qLaw hl : Measure ℝ)) = 1)
    (hg_c : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hg₁_c : ContinuousOn (fun p : ℝ × ℝ => g₁ p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hg₂_c : ContinuousOn (fun p : ℝ × ℝ => g₂ p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hg₀_c : ContinuousOn (fun p : ℝ × ℝ => g₀ p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hg₁_def : ∀ z₁ x₂, g₁ z₁ x₂ = ∫ x₁, g x₁ x₂ * K x₁ z₁ ∂(qLaw hl : Measure ℝ))
    (hg₂_def : ∀ x₁ z₂, g₂ x₁ z₂ = ∫ x₂, g x₁ x₂ * K x₂ z₂ ∂(qLaw hl : Measure ℝ))
    (hg₀_eq1 : ∀ z₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      ∀ z₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
        g₀ z₁ z₂ = ∫ x₂, g₁ z₁ x₂ * K x₂ z₂ ∂(qLaw hl : Measure ℝ)) :
    let μ : Measure ℝ := qLaw hl
    let d₁ (z₁ x₂ z₂ : ℝ) : ℝ := g₁ z₁ x₂ - g₀ z₁ z₂
    let d₂ (x₁ z₁ z₂ : ℝ) : ℝ := g₂ x₁ z₂ - g₀ z₁ z₂
    let r₁₂ (x₁ z₁ x₂ z₂ : ℝ) : ℝ := g x₁ x₂ - g₁ z₁ x₂ - g₂ x₁ z₂ + g₀ z₁ z₂
    (∫ x₁, ∫ x₂, g x₁ x₂ * g x₁ x₂ ∂μ ∂μ) =
      (∫ z₁, ∫ z₂, g₀ z₁ z₂ * g₀ z₁ z₂ ∂μ ∂μ) +
      (∫ x₂, ∫ z₂, K x₂ z₂ * (∫ z₁, (d₁ z₁ x₂ z₂) ^ 2 ∂μ) ∂μ ∂μ) +
      (∫ x₁, ∫ z₁, K x₁ z₁ * (∫ z₂, (d₂ x₁ z₁ z₂) ^ 2 ∂μ) ∂μ ∂μ) +
      (∫ x₁, ∫ z₁, ∫ x₂, ∫ z₂, K x₁ z₁ * K x₂ z₂ * (r₁₂ x₁ z₁ x₂ z₂) ^ 2 ∂μ ∂μ ∂μ ∂μ) := by
  intro μ d₁ d₂ r₁₂
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  haveI : IsProbabilityMeasure μ := inferInstance
  have hE_g1_sq : (∫ z₁, ∫ x₂, (g₁ z₁ x₂) ^ 2 ∂μ ∂μ) =
      (∫ z₁, ∫ z₂, g₀ z₁ z₂ * g₀ z₁ z₂ ∂μ ∂μ) +
      (∫ x₂, ∫ z₂, K x₂ z₂ * (∫ z₁, (d₁ z₁ x₂ z₂) ^ 2 ∂μ) ∂μ ∂μ) := by
    have h1 : ∀ z₁ ∈ I, (∫ x₂, (g₁ z₁ x₂) ^ 2 ∂μ) =
        (∫ z₂, g₀ z₁ z₂ * g₀ z₁ z₂ ∂μ) + ∫ z₂, ∫ x₂, K x₂ z₂ * (d₁ z₁ x₂ z₂) ^ 2 ∂μ ∂μ := fun z₁ hz₁ => by
      have hstep : ∀ z₂ ∈ I, (∫ x₂, K x₂ z₂ * (d₁ z₁ x₂ z₂) ^ 2 ∂μ) =
          (∫ x₂, K x₂ z₂ * (g₁ z₁ x₂) ^ 2 ∂μ) - g₀ z₁ z₂ * g₀ z₁ z₂ := fun z₂ hz₂ => by
        have hexp : (fun x₂ => K x₂ z₂ * (d₁ z₁ x₂ z₂) ^ 2) =
            fun x₂ => K x₂ z₂ * (g₁ z₁ x₂) ^ 2 + ((-2 * g₀ z₁ z₂) * (g₁ z₁ x₂ * K x₂ z₂) + (g₀ z₁ z₂) ^ 2 * K x₂ z₂) := by
          funext x₂; dsimp only [d₁]; ring
        have hc1 : ContinuousOn (fun x₂ => K x₂ z₂ * (g₁ z₁ x₂) ^ 2) I :=
          (hK_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x₂ hx₂ => ⟨hx₂, hz₂⟩).mul
            ((hg₁_c.comp (continuous_const.prodMk continuous_id).continuousOn fun x₂ hx₂ => ⟨hz₁, hx₂⟩).pow 2)
        have hc2 : ContinuousOn (fun x₂ => (-2 * g₀ z₁ z₂) * (g₁ z₁ x₂ * K x₂ z₂)) I :=
          continuousOn_const.mul ((hg₁_c.comp (continuous_const.prodMk continuous_id).continuousOn fun x₂ hx₂ => ⟨hz₁, hx₂⟩).mul
            (hK_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x₂ hx₂ => ⟨hx₂, hz₂⟩))
        have hc3 : ContinuousOn (fun x₂ => (g₀ z₁ z₂) ^ 2 * K x₂ z₂) I :=
          continuousOn_const.mul (hK_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x₂ hx₂ => ⟨hx₂, hz₂⟩)
        rw [hexp, integral_add3 (qLaw_integrable_of_continuousOn hl hc1)
            (qLaw_integrable_of_continuousOn hl hc2) (qLaw_integrable_of_continuousOn hl hc3),
          integral_const_mul, integral_const_mul, ← hg₀_eq1 z₁ hz₁ z₂ hz₂, hK_int1_left z₂ hz₂]
        ring
      rw [integral_congr_ae ((qLaw_ae_mem_Icc hl).mono hstep)]
      have hcA : ContinuousOn (fun p : ℝ × ℝ => K p.2 p.1 * (g₁ z₁ p.2) ^ 2) (I ×ˢ I) :=
        (hK_c.comp (continuous_snd.prodMk continuous_fst).continuousOn fun p hp => ⟨hp.2, hp.1⟩).mul
          ((hg₁_c.comp (continuous_const.prodMk continuous_snd).continuousOn fun p hp => ⟨hz₁, hp.2⟩).pow 2)
      have hcB : ContinuousOn (fun z₂ => g₀ z₁ z₂ * g₀ z₁ z₂) I :=
        (hg₀_c.comp (continuous_const.prodMk continuous_id).continuousOn fun z₂ hz₂ => ⟨hz₁, hz₂⟩).mul
          (hg₀_c.comp (continuous_const.prodMk continuous_id).continuousOn fun z₂ hz₂ => ⟨hz₁, hz₂⟩)
      rw [integral_sub (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc (g := fun z₂ x₂ => K x₂ z₂ * (g₁ z₁ x₂) ^ 2) hcA))
          (qLaw_integrable_of_continuousOn hl hcB),
        qLaw_integral_swap hl hcA]
      have hK1 : ∀ x₂ ∈ I, (∫ z₂, K x₂ z₂ * (g₁ z₁ x₂) ^ 2 ∂μ) = (g₁ z₁ x₂) ^ 2 := fun x₂ hx₂ => by
        rw [integral_mul_const, hK_int1 x₂ hx₂, one_mul]
      rw [integral_congr_ae ((qLaw_ae_mem_Icc hl).mono hK1)]; ring
    rw [integral_congr_ae ((qLaw_ae_mem_Icc hl).mono h1)]
    have hc0 : ContinuousOn (fun p : ℝ × ℝ => g₀ p.1 p.2 * g₀ p.1 p.2) (I ×ˢ I) := hg₀_c.mul hg₀_c
    have hcd1 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => K q.2 q.1.2 * (d₁ q.1.1 q.2 q.1.2) ^ 2) ((I ×ˢ I) ×ˢ I) :=
      (hK_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.2)).continuousOn fun q hq => ⟨hq.2, hq.1.2⟩).mul
        (((hg₁_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)).continuousOn fun q hq => ⟨hq.1.1, hq.2⟩).sub
          (hg₀_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2)).continuousOn fun q hq => ⟨hq.1.1, hq.1.2⟩)).pow 2)
    have hsw1 : ContinuousOn (fun p : ℝ × ℝ => ∫ x₂, K x₂ p.2 * (d₁ p.1 x₂ p.2) ^ 2 ∂μ) (I ×ˢ I) :=
      qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) (g := fun p x₂ => K x₂ p.2 * (d₁ p.1 x₂ p.2) ^ 2) hcd1
    rw [integral_add
      (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc (g := fun z₁ z₂ => g₀ z₁ z₂ * g₀ z₁ z₂) hc0))
      (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc (g := fun z₁ z₂ => ∫ x₂, K x₂ z₂ * (d₁ z₁ x₂ z₂) ^ 2 ∂μ) hsw1))]
    congr 1
    have hpull : (∫ x₂, ∫ z₂, K x₂ z₂ * (∫ z₁, (d₁ z₁ x₂ z₂) ^ 2 ∂μ) ∂μ ∂μ) =
        ∫ x₂, ∫ z₂, ∫ z₁, K x₂ z₂ * (d₁ z₁ x₂ z₂) ^ 2 ∂μ ∂μ ∂μ := by
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₂ _ => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun z₂ _ => ?_)
      dsimp only; rw [integral_const_mul]
    rw [hpull, qLaw_integral_swap hl hsw1]
    have hsw2 : ∀ z₂ ∈ I, (∫ z₁, ∫ x₂, K x₂ z₂ * (d₁ z₁ x₂ z₂) ^ 2 ∂μ ∂μ) =
        ∫ x₂, ∫ z₁, K x₂ z₂ * (d₁ z₁ x₂ z₂) ^ 2 ∂μ ∂μ := fun z₂ hz₂ =>
      qLaw_integral_swap hl (hcd1.comp (by fun_prop : Continuous fun p : ℝ × ℝ => ((p.1, z₂), p.2)).continuousOn
        fun p hp => ⟨⟨hp.1, hz₂⟩, hp.2⟩)
    rw [integral_congr_ae ((qLaw_ae_mem_Icc hl).mono hsw2)]
    have hsw3 : ContinuousOn (fun p : ℝ × ℝ => ∫ z₁, K p.2 p.1 * (d₁ z₁ p.2 p.1) ^ 2 ∂μ) (I ×ˢ I) :=
      qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc)
        (g := fun p z₁ => K p.2 p.1 * (d₁ z₁ p.2 p.1) ^ 2)
        (hcd1.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => ((q.2, q.1.1), q.1.2)).continuousOn
          fun q hq => ⟨⟨hq.2, hq.1.1⟩, hq.1.2⟩)
    exact qLaw_integral_swap hl hsw3
  have hE_rem : (∫ x₁, ∫ x₂, g x₁ x₂ * g x₁ x₂ ∂μ ∂μ) - (∫ z₁, ∫ x₂, (g₁ z₁ x₂) ^ 2 ∂μ ∂μ) =
      (∫ x₁, ∫ z₁, K x₁ z₁ * (∫ z₂, (d₂ x₁ z₁ z₂) ^ 2 ∂μ) ∂μ ∂μ) +
      (∫ x₁, ∫ z₁, ∫ x₂, ∫ z₂, K x₁ z₁ * K x₂ z₂ * (r₁₂ x₁ z₁ x₂ z₂) ^ 2 ∂μ ∂μ ∂μ ∂μ) := by
    have hcond2 : ∀ x₁ ∈ I, ∀ z₁ ∈ I, ∀ z₂ ∈ I,
        (∫ x₂, K x₂ z₂ * (r₁₂ x₁ z₁ x₂ z₂) ^ 2 ∂μ) =
          (∫ x₂, K x₂ z₂ * (g x₁ x₂ - g₁ z₁ x₂) ^ 2 ∂μ) - (d₂ x₁ z₁ z₂) ^ 2 := fun x₁ hx₁ z₁ hz₁ z₂ hz₂ => by
      have hexp : (fun x₂ => K x₂ z₂ * (r₁₂ x₁ z₁ x₂ z₂) ^ 2) =
          fun x₂ => K x₂ z₂ * (g x₁ x₂ - g₁ z₁ x₂) ^ 2 +
            ((-2 * d₂ x₁ z₁ z₂) * (g x₁ x₂ * K x₂ z₂ - g₁ z₁ x₂ * K x₂ z₂) + (d₂ x₁ z₁ z₂) ^ 2 * K x₂ z₂) := by
        funext x₂; dsimp only [r₁₂, d₂]; ring
      have hc1 : ContinuousOn (fun x₂ => K x₂ z₂ * (g x₁ x₂ - g₁ z₁ x₂) ^ 2) I :=
        (hK_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x₂ hx₂ => ⟨hx₂, hz₂⟩).mul
          (((hg_c.comp (continuous_const.prodMk continuous_id).continuousOn fun x₂ hx₂ => ⟨hx₁, hx₂⟩).sub
            (hg₁_c.comp (continuous_const.prodMk continuous_id).continuousOn fun x₂ hx₂ => ⟨hz₁, hx₂⟩)).pow 2)
      have hc2a : ContinuousOn (fun x₂ => g x₁ x₂ * K x₂ z₂) I :=
        (hg_c.comp (continuous_const.prodMk continuous_id).continuousOn fun x₂ hx₂ => ⟨hx₁, hx₂⟩).mul
          (hK_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x₂ hx₂ => ⟨hx₂, hz₂⟩)
      have hc2b : ContinuousOn (fun x₂ => g₁ z₁ x₂ * K x₂ z₂) I :=
        (hg₁_c.comp (continuous_const.prodMk continuous_id).continuousOn fun x₂ hx₂ => ⟨hz₁, hx₂⟩).mul
          (hK_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x₂ hx₂ => ⟨hx₂, hz₂⟩)
      have hc2 : ContinuousOn (fun x₂ => (-2 * d₂ x₁ z₁ z₂) * (g x₁ x₂ * K x₂ z₂ - g₁ z₁ x₂ * K x₂ z₂)) I :=
        continuousOn_const.mul (hc2a.sub hc2b)
      have hc3 : ContinuousOn (fun x₂ => (d₂ x₁ z₁ z₂) ^ 2 * K x₂ z₂) I :=
        continuousOn_const.mul (hK_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x₂ hx₂ => ⟨hx₂, hz₂⟩)
      rw [hexp, integral_add3 (qLaw_integrable_of_continuousOn hl hc1)
          (qLaw_integrable_of_continuousOn hl hc2) (qLaw_integrable_of_continuousOn hl hc3),
        integral_const_mul, integral_sub (qLaw_integrable_of_continuousOn hl hc2a) (qLaw_integrable_of_continuousOn hl hc2b),
        integral_const_mul, ← hg₂_def x₁ z₂, ← hg₀_eq1 z₁ hz₁ z₂ hz₂, hK_int1_left z₂ hz₂]
      dsimp only [d₂]; ring
    have hstep_x1z1 : ∀ x₁ ∈ I, ∀ z₁ ∈ I,
        (∫ x₂, ∫ z₂, K x₁ z₁ * K x₂ z₂ * (r₁₂ x₁ z₁ x₂ z₂) ^ 2 ∂μ ∂μ) + K x₁ z₁ * (∫ z₂, (d₂ x₁ z₁ z₂) ^ 2 ∂μ) =
          K x₁ z₁ * ∫ x₂, (g x₁ x₂ - g₁ z₁ x₂) ^ 2 ∂μ := fun x₁ hx₁ z₁ hz₁ => by
      have hcr12 : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2 * (r₁₂ x₁ z₁ p.1 p.2) ^ 2) (I ×ˢ I) :=
        (hK_c.comp (continuous_fst.prodMk continuous_snd).continuousOn fun p hp => ⟨hp.1, hp.2⟩).mul
          ((((((hg_c.comp (continuous_const.prodMk continuous_fst).continuousOn fun p hp => ⟨hx₁, hp.1⟩).sub
            (hg₁_c.comp (continuous_const.prodMk continuous_fst).continuousOn fun p hp => ⟨hz₁, hp.1⟩)).sub
            (hg₂_c.comp (continuous_const.prodMk continuous_snd).continuousOn fun p hp => ⟨hx₁, hp.2⟩)).add
            (hg₀_c.comp (continuous_const.prodMk continuous_snd).continuousOn fun p hp => ⟨hz₁, hp.2⟩)).pow 2))
      have hpull : (∫ x₂, ∫ z₂, K x₁ z₁ * K x₂ z₂ * (r₁₂ x₁ z₁ x₂ z₂) ^ 2 ∂μ ∂μ) =
          K x₁ z₁ * ∫ x₂, ∫ z₂, K x₂ z₂ * (r₁₂ x₁ z₁ x₂ z₂) ^ 2 ∂μ ∂μ := by
        simp_rw [mul_assoc, integral_const_mul]
      rw [hpull, ← mul_add, qLaw_integral_swap hl hcr12, integral_congr_ae ((qLaw_ae_mem_Icc hl).mono (hcond2 x₁ hx₁ z₁ hz₁))]
      have hcA : ContinuousOn (fun p : ℝ × ℝ => K p.2 p.1 * (g x₁ p.2 - g₁ z₁ p.2) ^ 2) (I ×ˢ I) :=
        (hK_c.comp (continuous_snd.prodMk continuous_fst).continuousOn fun p hp => ⟨hp.2, hp.1⟩).mul
          (((hg_c.comp (continuous_const.prodMk continuous_snd).continuousOn fun p hp => ⟨hx₁, hp.2⟩).sub
            (hg₁_c.comp (continuous_const.prodMk continuous_snd).continuousOn fun p hp => ⟨hz₁, hp.2⟩)).pow 2)
      have hcD : ContinuousOn (fun z₂ => (d₂ x₁ z₁ z₂) ^ 2) I :=
        ((hg₂_c.comp (continuous_const.prodMk continuous_id).continuousOn fun z₂ hz₂ => ⟨hx₁, hz₂⟩).sub
          (hg₀_c.comp (continuous_const.prodMk continuous_id).continuousOn fun z₂ hz₂ => ⟨hz₁, hz₂⟩)).pow 2
      rw [integral_sub (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc (g := fun z₂ x₂ => K x₂ z₂ * (g x₁ x₂ - g₁ z₁ x₂) ^ 2) hcA))
          (qLaw_integrable_of_continuousOn hl hcD), sub_add_cancel, qLaw_integral_swap hl hcA]
      congr 1; refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₂ hx₂ => ?_)
      dsimp only; rw [integral_mul_const, hK_int1 x₂ hx₂, one_mul]
    have hc_d2_int : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2 * ∫ z₂, (d₂ p.1 p.2 z₂) ^ 2 ∂μ) (I ×ˢ I) := by
      have h3 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => (d₂ q.1.1 q.1.2 q.2) ^ 2) ((I ×ˢ I) ×ˢ I) :=
        ((hg₂_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)).continuousOn fun q hq => ⟨hq.1.1, hq.2⟩).sub
          (hg₀_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.2)).continuousOn fun q hq => ⟨hq.1.2, hq.2⟩)).pow 2
      exact hK_c.mul (qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) (g := fun p z₂ => (d₂ p.1 p.2 z₂) ^ 2) h3)
    have hc_r12_int : ContinuousOn (fun p : ℝ × ℝ => ∫ x₂, ∫ z₂, K p.1 p.2 * K x₂ z₂ * (r₁₂ p.1 p.2 x₂ z₂) ^ 2 ∂μ ∂μ) (I ×ˢ I) := by
      have h4 : ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
          K q.1.1.1 q.1.1.2 * K q.1.2 q.2 * (r₁₂ q.1.1.1 q.1.1.2 q.1.2 q.2) ^ 2) (((I ×ˢ I) ×ˢ I) ×ˢ I) :=
        ((hK_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.1.1, q.1.1.2)).continuousOn fun q hq => hq.1.1).mul
          (hK_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.2, q.2)).continuousOn fun q hq => ⟨hq.1.2, hq.2⟩)).mul
        ((((((hg_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.1.1, q.1.2)).continuousOn fun q hq => ⟨hq.1.1.1, hq.1.2⟩).sub
          (hg₁_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.1.2, q.1.2)).continuousOn fun q hq => ⟨hq.1.1.2, hq.1.2⟩)).sub
          (hg₂_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.1.1, q.2)).continuousOn fun q hq => ⟨hq.1.1.1, hq.2⟩)).add
          (hg₀_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.1.2, q.2)).continuousOn fun q hq => ⟨hq.1.1.2, hq.2⟩)).pow 2))
      have h3 := qLaw_integral_continuousOn hl ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
        (g := fun p z₂ => K p.1.1 p.1.2 * K p.2 z₂ * (r₁₂ p.1.1 p.1.2 p.2 z₂) ^ 2) h4
      exact qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc)
        (g := fun p x₂ => ∫ z₂, K p.1 p.2 * K x₂ z₂ * (r₁₂ p.1 p.2 x₂ z₂) ^ 2 ∂μ) h3
    have hsum_eq : (∫ x₁, ∫ z₁, K x₁ z₁ * (∫ z₂, (d₂ x₁ z₁ z₂) ^ 2 ∂μ) ∂μ ∂μ) +
        (∫ x₁, ∫ z₁, ∫ x₂, ∫ z₂, K x₁ z₁ * K x₂ z₂ * (r₁₂ x₁ z₁ x₂ z₂) ^ 2 ∂μ ∂μ ∂μ ∂μ) =
        ∫ x₁, ∫ z₁, K x₁ z₁ * (∫ x₂, (g x₁ x₂ - g₁ z₁ x₂) ^ 2 ∂μ) ∂μ ∂μ := by
      rw [← integral_add
          (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc (g := fun x₁ z₁ => K x₁ z₁ * ∫ z₂, (d₂ x₁ z₁ z₂) ^ 2 ∂μ) hc_d2_int))
          (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc (g := fun x₁ z₁ => ∫ x₂, ∫ z₂, K x₁ z₁ * K x₂ z₂ * (r₁₂ x₁ z₁ x₂ z₂) ^ 2 ∂μ ∂μ) hc_r12_int))]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₁ hx₁ => ?_)
      dsimp only
      have hi1 : Integrable (fun z₁ => K x₁ z₁ * ∫ z₂, (d₂ x₁ z₁ z₂) ^ 2 ∂μ) μ :=
        qLaw_integrable_of_continuousOn hl (hc_d2_int.comp (continuous_const.prodMk continuous_id).continuousOn fun z₁ hz₁ => ⟨hx₁, hz₁⟩)
      have hi2 : Integrable (fun z₁ => ∫ x₂, ∫ z₂, K x₁ z₁ * K x₂ z₂ * (r₁₂ x₁ z₁ x₂ z₂) ^ 2 ∂μ ∂μ) μ :=
        qLaw_integrable_of_continuousOn hl (hc_r12_int.comp (continuous_const.prodMk continuous_id).continuousOn fun z₁ hz₁ => ⟨hx₁, hz₁⟩)
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun z₁ hz₁ => ?_)
      dsimp only
      linarith [hstep_x1z1 x₁ hx₁ z₁ hz₁]
    rw [hsum_eq]
    have hc_diff : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => K q.1.1 q.1.2 * (g q.1.1 q.2 - g₁ q.1.2 q.2) ^ 2) ((I ×ˢ I) ×ˢ I) :=
      (hK_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2)).continuousOn fun q hq => hq.1).mul
        (((hg_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)).continuousOn fun q hq => ⟨hq.1.1, hq.2⟩).sub
          (hg₁_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.2)).continuousOn fun q hq => ⟨hq.1.2, hq.2⟩)).pow 2)
    have hc_inner : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2 * ∫ x₂, (g p.1 x₂ - g₁ p.2 x₂) ^ 2 ∂μ) (I ×ˢ I) := by
      have hrew : (fun p : ℝ × ℝ => K p.1 p.2 * ∫ x₂, (g p.1 x₂ - g₁ p.2 x₂) ^ 2 ∂μ) =
          fun p => ∫ x₂, K p.1 p.2 * (g p.1 x₂ - g₁ p.2 x₂) ^ 2 ∂μ := funext fun p => (integral_const_mul _ _).symm
      rw [hrew]; exact qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) (g := fun p x₂ => K p.1 p.2 * (g p.1 x₂ - g₁ p.2 x₂) ^ 2) hc_diff
    conv_rhs => rw [qLaw_integral_swap hl hc_inner]
    have hcond1 : ∀ z₁ ∈ I, (∫ x₁, K x₁ z₁ * ∫ x₂, (g x₁ x₂ - g₁ z₁ x₂) ^ 2 ∂μ ∂μ) =
        (∫ x₂, ∫ x₁, K x₁ z₁ * (g x₁ x₂) ^ 2 ∂μ ∂μ) - ∫ x₂, (g₁ z₁ x₂) ^ 2 ∂μ := fun z₁ hz₁ => by
      simp_rw [← integral_const_mul]
      have hc2 : ContinuousOn (fun p : ℝ × ℝ => K p.1 z₁ * (g p.1 p.2 - g₁ z₁ p.2) ^ 2) (I ×ˢ I) :=
        hc_diff.comp (by fun_prop : Continuous fun p : ℝ × ℝ => ((p.1, z₁), p.2)).continuousOn fun p hp => ⟨⟨hp.1, hz₁⟩, hp.2⟩
      rw [qLaw_integral_swap hl hc2]
      have hpt : ∀ x₂ ∈ I, (∫ x₁, K x₁ z₁ * (g x₁ x₂ - g₁ z₁ x₂) ^ 2 ∂μ) =
          (∫ x₁, K x₁ z₁ * (g x₁ x₂) ^ 2 ∂μ) - (g₁ z₁ x₂) ^ 2 := fun x₂ hx₂ => by
        have hexp : (fun x₁ => K x₁ z₁ * (g x₁ x₂ - g₁ z₁ x₂) ^ 2) =
            fun x₁ => K x₁ z₁ * (g x₁ x₂) ^ 2 + ((-2 * g₁ z₁ x₂) * (g x₁ x₂ * K x₁ z₁) + (g₁ z₁ x₂) ^ 2 * K x₁ z₁) := by
          funext x₁; ring
        have ha1 : ContinuousOn (fun x₁ => K x₁ z₁ * (g x₁ x₂) ^ 2) I :=
          (hK_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x₁ hx₁ => ⟨hx₁, hz₁⟩).mul
            ((hg_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x₁ hx₁ => ⟨hx₁, hx₂⟩).pow 2)
        have ha2 : ContinuousOn (fun x₁ => (-2 * g₁ z₁ x₂) * (g x₁ x₂ * K x₁ z₁)) I :=
          continuousOn_const.mul ((hg_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x₁ hx₁ => ⟨hx₁, hx₂⟩).mul
            (hK_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x₁ hx₁ => ⟨hx₁, hz₁⟩))
        have ha3 : ContinuousOn (fun x₁ => (g₁ z₁ x₂) ^ 2 * K x₁ z₁) I :=
          continuousOn_const.mul (hK_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x₁ hx₁ => ⟨hx₁, hz₁⟩)
        rw [hexp, integral_add3 (qLaw_integrable_of_continuousOn hl ha1)
            (qLaw_integrable_of_continuousOn hl ha2) (qLaw_integrable_of_continuousOn hl ha3),
          integral_const_mul, integral_const_mul, ← hg₁_def z₁ x₂, hK_int1_left z₁ hz₁]
        ring
      rw [integral_congr_ae ((qLaw_ae_mem_Icc hl).mono hpt)]
      have hcA : ContinuousOn (fun p : ℝ × ℝ => K p.2 z₁ * (g p.2 p.1) ^ 2) (I ×ˢ I) :=
        (hK_c.comp (continuous_snd.prodMk continuous_const).continuousOn fun p hp => ⟨hp.2, hz₁⟩).mul
          ((hg_c.comp (continuous_snd.prodMk continuous_fst).continuousOn fun p hp => ⟨hp.2, hp.1⟩).pow 2)
      have hcB : ContinuousOn (fun x₂ => (g₁ z₁ x₂) ^ 2) I :=
        (hg₁_c.comp (continuous_const.prodMk continuous_id).continuousOn fun x₂ hx₂ => ⟨hz₁, hx₂⟩).pow 2
      exact integral_sub (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc (g := fun x₂ x₁ => K x₁ z₁ * (g x₁ x₂) ^ 2) hcA))
        (qLaw_integrable_of_continuousOn hl hcB)
    rw [integral_congr_ae ((qLaw_ae_mem_Icc hl).mono hcond1)]
    have hcA : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => K q.2 q.1.1 * (g q.2 q.1.2) ^ 2) ((I ×ˢ I) ×ˢ I) :=
      (hK_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.1)).continuousOn fun q hq => ⟨hq.2, hq.1.1⟩).mul
        ((hg_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.2)).continuousOn fun q hq => ⟨hq.2, hq.1.2⟩).pow 2)
    have hswA : ContinuousOn (fun p : ℝ × ℝ => ∫ x₁, K x₁ p.1 * (g x₁ p.2) ^ 2 ∂μ) (I ×ˢ I) :=
      qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) (g := fun p x₁ => K x₁ p.1 * (g x₁ p.2) ^ 2) hcA
    have hcB : ContinuousOn (fun p : ℝ × ℝ => (g₁ p.1 p.2) ^ 2) (I ×ˢ I) := hg₁_c.pow 2
    rw [integral_sub
      (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc (g := fun z₁ x₂ => ∫ x₁, K x₁ z₁ * (g x₁ x₂) ^ 2 ∂μ) hswA))
      (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc (g := fun z₁ x₂ => (g₁ z₁ x₂) ^ 2) hcB))]
    congr 1
    symm
    rw [qLaw_integral_swap hl hswA]
    have hswA2 : ∀ x₂ ∈ I, (∫ z₁, ∫ x₁, K x₁ z₁ * (g x₁ x₂) ^ 2 ∂μ ∂μ) = ∫ x₁, (g x₁ x₂) ^ 2 ∂μ := fun x₂ hx₂ => by
      rw [qLaw_integral_swap hl (hcA.comp (by fun_prop : Continuous fun p : ℝ × ℝ => ((p.1, x₂), p.2)).continuousOn
        fun p hp => ⟨⟨hp.1, hx₂⟩, hp.2⟩)]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₁ hx₁ => ?_)
      dsimp only
      rw [integral_mul_const, hK_int1 x₁ hx₁, one_mul]
    rw [integral_congr_ae ((qLaw_ae_mem_Icc hl).mono hswA2),
      qLaw_integral_swap hl ((hg_c.comp (continuous_snd.prodMk continuous_fst).continuousOn fun p hp => ⟨hp.2, hp.1⟩).pow 2)]
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₁ _ => ?_)
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₂ _ => by ring)
  linarith [hE_g1_sq, hE_rem]

private theorem continuousOn_comp_prod {k : ℕ} {I : Set ℝ} {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (I ×ˢ I))
    {x : ℝ} (hx : x ∈ I) (j : Fin k) :
    ContinuousOn (fun ys : Fin k → ℝ => K x (ys j)) (Set.pi Set.univ fun _ : Fin k => I) :=
  hK.comp ((continuous_const.prodMk (continuous_apply j)).continuousOn (s := Set.pi Set.univ fun _ : Fin k => I))
    fun ys hys => ⟨hx, hys j (Set.mem_univ _)⟩

private theorem markovKernelSubset_123_eq {lam θ z x₁ x₂ y₁ : ℝ}
    (hl : 0 < lam) (hθ : 0 < θ)
    (hz : z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hx₁ : x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hx₂ : x₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy₁ : y₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    markovKernelSubset hl ({1, 2, 3} : Finset (Fin 4)) θ (nativeQCumulantDensity hl) ![z, x₁, x₂, y₁] =
      ∫ z₁, ∫ z₂, ∫ w₁, nativeQCumulantDensity hl ![z, z₁, z₂, w₁] *
        mehlerKernel lam (Real.exp (-θ)) x₁ z₁ *
        mehlerKernel lam (Real.exp (-θ)) x₂ z₂ *
        mehlerKernel lam (Real.exp (-θ)) y₁ w₁ ∂qLaw hl ∂qLaw hl ∂qLaw hl := by
  have hr0 : 0 ≤ Real.exp (-θ) := (Real.exp_pos _).le
  have hr1 : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ)
  have hK_c := mehlerKernel_continuousOn hl hr0 hr1
  have hK4_c := (nativeQCumulant_chebRep hl 4).continuousOn_Icc hl (chebR_gt_one hl)
  rw [markovKernelSubset_integral_eq hl ({1, 2, 3} : Finset (Fin 4)) (chebR_gt_one hl) hθ (nativeQCumulant_chebRep hl 4)
    (fun i => by fin_cases i; exact hz; exact hx₁; exact hx₂; exact hy₁)]
  have hc4 : ContinuousOn (fun ys : Fin 4 → ℝ =>
      nativeQCumulantDensity hl ![z, ys 1, ys 2, ys 3] *
        mehlerKernel lam (Real.exp (-θ)) x₁ (ys 1) *
        mehlerKernel lam (Real.exp (-θ)) x₂ (ys 2) *
        mehlerKernel lam (Real.exp (-θ)) y₁ (ys 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
    have hm : Continuous (fun ys : Fin 4 → ℝ => (![z, ys 1, ys 2, ys 3] : Fin 4 → ℝ)) :=
      continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
    have hc_K4 := (hK4_c.comp (hm.continuousOn (s := Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
      fun ys hys i _ => by
        fin_cases i; exact hz; exact hys 1 (Set.mem_univ _); exact hys 2 (Set.mem_univ _); exact hys 3 (Set.mem_univ _)).congr
      fun _ _ => rfl
    exact ((hc_K4.mul (continuousOn_comp_prod hK_c hx₁ (1 : Fin 4))).mul
      (continuousOn_comp_prod hK_c hx₂ (2 : Fin 4))).mul
      (continuousOn_comp_prod hK_c hy₁ (3 : Fin 4))
  have hrew : (fun ys : Fin 4 → ℝ =>
      nativeQCumulantDensity hl (fun i => if i ∈ ({1, 2, 3} : Finset (Fin 4)) then ys i else (![z, x₁, x₂, y₁] : Fin 4 → ℝ) i) *
        ∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), mehlerKernel lam (Real.exp (-θ)) ((![z, x₁, x₂, y₁] : Fin 4 → ℝ) i) (ys i)) =
      fun ys => nativeQCumulantDensity hl ![z, ys 1, ys 2, ys 3] *
        mehlerKernel lam (Real.exp (-θ)) x₁ (ys 1) *
        mehlerKernel lam (Real.exp (-θ)) x₂ (ys 2) *
        mehlerKernel lam (Real.exp (-θ)) y₁ (ys 3) := by
    funext ys
    have hv : (fun i : Fin 4 => if i ∈ ({1, 2, 3} : Finset (Fin 4)) then ys i else (![z, x₁, x₂, y₁] : Fin 4 → ℝ) i) =
        ![z, ys 1, ys 2, ys 3] := by funext i; fin_cases i <;> rfl
    have hp : (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), mehlerKernel lam (Real.exp (-θ)) ((![z, x₁, x₂, y₁] : Fin 4 → ℝ) i) (ys i)) =
        mehlerKernel lam (Real.exp (-θ)) x₁ (ys 1) * mehlerKernel lam (Real.exp (-θ)) x₂ (ys 2) *
        mehlerKernel lam (Real.exp (-θ)) y₁ (ys 3) := by
      rw [show ({1, 2, 3} : Finset (Fin 4)) = insert (1 : Fin 4) (insert (2 : Fin 4) {(3 : Fin 4)}) from rfl,
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hv, hp]; ring
  rw [hrew, pi_integral_fin4_curried hl (f := fun _ z₁ z₂ w₁ =>
    nativeQCumulantDensity hl ![z, z₁, z₂, w₁] *
      mehlerKernel lam (Real.exp (-θ)) x₁ z₁ *
      mehlerKernel lam (Real.exp (-θ)) x₂ z₂ *
      mehlerKernel lam (Real.exp (-θ)) y₁ w₁) hc4]
  simp [integral_const]

private theorem markovKernelSubset_013_eq {lam θ x₁ x₂ t y₂ : ℝ}
    (hl : 0 < lam) (hθ : 0 < θ)
    (hx₁ : x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hx₂ : x₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (ht : t ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy₂ : y₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    markovKernelSubset hl ({0, 1, 3} : Finset (Fin 4)) θ (nativeQCumulantDensity hl) ![x₁, x₂, t, y₂] =
      ∫ z₁, ∫ z₂, ∫ w₂, nativeQCumulantDensity hl ![z₁, z₂, t, w₂] *
        mehlerKernel lam (Real.exp (-θ)) x₁ z₁ *
        mehlerKernel lam (Real.exp (-θ)) x₂ z₂ *
        mehlerKernel lam (Real.exp (-θ)) y₂ w₂ ∂qLaw hl ∂qLaw hl ∂qLaw hl := by
  have hr0 : 0 ≤ Real.exp (-θ) := (Real.exp_pos _).le
  have hr1 : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ)
  have hK_c := mehlerKernel_continuousOn hl hr0 hr1
  have hK4_c := (nativeQCumulant_chebRep hl 4).continuousOn_Icc hl (chebR_gt_one hl)
  rw [markovKernelSubset_integral_eq hl ({0, 1, 3} : Finset (Fin 4)) (chebR_gt_one hl) hθ (nativeQCumulant_chebRep hl 4)
    (fun i => by fin_cases i; exact hx₁; exact hx₂; exact ht; exact hy₂)]
  have hc4 : ContinuousOn (fun ys : Fin 4 → ℝ =>
      nativeQCumulantDensity hl ![ys 0, ys 1, t, ys 3] *
        mehlerKernel lam (Real.exp (-θ)) x₁ (ys 0) *
        mehlerKernel lam (Real.exp (-θ)) x₂ (ys 1) *
        mehlerKernel lam (Real.exp (-θ)) y₂ (ys 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
    have hm : Continuous (fun ys : Fin 4 → ℝ => (![ys 0, ys 1, t, ys 3] : Fin 4 → ℝ)) :=
      continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
    have hc_K4 := (hK4_c.comp (hm.continuousOn (s := Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
      fun ys hys i _ => by
        fin_cases i; exact hys 0 (Set.mem_univ _); exact hys 1 (Set.mem_univ _); exact ht; exact hys 3 (Set.mem_univ _)).congr
      fun _ _ => rfl
    exact ((hc_K4.mul (continuousOn_comp_prod hK_c hx₁ (0 : Fin 4))).mul
      (continuousOn_comp_prod hK_c hx₂ (1 : Fin 4))).mul
      (continuousOn_comp_prod hK_c hy₂ (3 : Fin 4))
  have hrew : (fun ys : Fin 4 → ℝ =>
      nativeQCumulantDensity hl (fun i => if i ∈ ({0, 1, 3} : Finset (Fin 4)) then ys i else (![x₁, x₂, t, y₂] : Fin 4 → ℝ) i) *
        ∏ i ∈ ({0, 1, 3} : Finset (Fin 4)), mehlerKernel lam (Real.exp (-θ)) ((![x₁, x₂, t, y₂] : Fin 4 → ℝ) i) (ys i)) =
      fun ys => nativeQCumulantDensity hl ![ys 0, ys 1, t, ys 3] *
        mehlerKernel lam (Real.exp (-θ)) x₁ (ys 0) *
        mehlerKernel lam (Real.exp (-θ)) x₂ (ys 1) *
        mehlerKernel lam (Real.exp (-θ)) y₂ (ys 3) := by
    funext ys
    have hv : (fun i : Fin 4 => if i ∈ ({0, 1, 3} : Finset (Fin 4)) then ys i else (![x₁, x₂, t, y₂] : Fin 4 → ℝ) i) =
        ![ys 0, ys 1, t, ys 3] := by funext i; fin_cases i <;> rfl
    have hp : (∏ i ∈ ({0, 1, 3} : Finset (Fin 4)), mehlerKernel lam (Real.exp (-θ)) ((![x₁, x₂, t, y₂] : Fin 4 → ℝ) i) (ys i)) =
        mehlerKernel lam (Real.exp (-θ)) x₁ (ys 0) * mehlerKernel lam (Real.exp (-θ)) x₂ (ys 1) *
        mehlerKernel lam (Real.exp (-θ)) y₂ (ys 3) := by
      rw [show ({0, 1, 3} : Finset (Fin 4)) = insert (0 : Fin 4) (insert (1 : Fin 4) {(3 : Fin 4)}) from rfl,
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hv, hp]; ring
  rw [hrew, pi_integral_fin4_curried hl (f := fun z₁ z₂ _ w₂ =>
    nativeQCumulantDensity hl ![z₁, z₂, t, w₂] *
      mehlerKernel lam (Real.exp (-θ)) x₁ z₁ *
      mehlerKernel lam (Real.exp (-θ)) x₂ z₂ *
      mehlerKernel lam (Real.exp (-θ)) y₂ w₂) hc4]
  simp [integral_const]

private theorem markovKernelSubset_1245_eq {lam θ z x₁ x₂ t y₁ y₂ : ℝ}
    (hl : 0 < lam) (hθ : 0 < θ)
    (hz : z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hx₁ : x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hx₂ : x₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (ht : t ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy₁ : y₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy₂ : y₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    markovKernelSubset hl ({1, 2, 4, 5} : Finset (Fin 6)) θ (nativeOmegaRaw hl) ![z, x₁, x₂, t, y₁, y₂] =
      ∫ z₁, ∫ z₂, ∫ w₁, ∫ w₂, nativeOmegaRaw hl ![z, z₁, z₂, t, w₁, w₂] *
        mehlerKernel lam (Real.exp (-θ)) x₁ z₁ *
        mehlerKernel lam (Real.exp (-θ)) x₂ z₂ *
        mehlerKernel lam (Real.exp (-θ)) y₁ w₁ *
        mehlerKernel lam (Real.exp (-θ)) y₂ w₂ ∂qLaw hl ∂qLaw hl ∂qLaw hl ∂qLaw hl := by
  have hr0 : 0 ≤ Real.exp (-θ) := (Real.exp_pos _).le
  have hr1 : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ)
  have hK_c := mehlerKernel_continuousOn hl hr0 hr1
  have hOm_c := (nativeOmegaRaw_chebRep hl).continuousOn_Icc hl (chebR_gt_one hl)
  rw [markovKernelSubset_integral_eq hl ({1, 2, 4, 5} : Finset (Fin 6)) (chebR_gt_one hl) hθ (nativeOmegaRaw_chebRep hl)
    (fun i => by fin_cases i; exact hz; exact hx₁; exact hx₂; exact ht; exact hy₁; exact hy₂)]
  have hc6 : ContinuousOn (fun ys : Fin 6 → ℝ =>
      nativeOmegaRaw hl ![z, ys 1, ys 2, t, ys 4, ys 5] *
        mehlerKernel lam (Real.exp (-θ)) x₁ (ys 1) *
        mehlerKernel lam (Real.exp (-θ)) x₂ (ys 2) *
        mehlerKernel lam (Real.exp (-θ)) y₁ (ys 4) *
        mehlerKernel lam (Real.exp (-θ)) y₂ (ys 5))
      (Set.pi Set.univ fun _ : Fin 6 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
    let S6 := Set.pi Set.univ fun _ : Fin 6 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
    have hm : Continuous (fun ys : Fin 6 → ℝ => (![z, ys 1, ys 2, t, ys 4, ys 5] : Fin 6 → ℝ)) :=
      continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
    have hc_Om : ContinuousOn (fun ys : Fin 6 → ℝ => nativeOmegaRaw hl ![z, ys 1, ys 2, t, ys 4, ys 5]) S6 :=
      (hOm_c.comp (hm.continuousOn (s := S6)) fun ys hys i _ => by
        fin_cases i; exact hz; exact hys 1 (Set.mem_univ _); exact hys 2 (Set.mem_univ _); exact ht;
        exact hys 4 (Set.mem_univ _); exact hys 5 (Set.mem_univ _)).congr fun _ _ => rfl
    exact (((hc_Om.mul (continuousOn_comp_prod hK_c hx₁ (1 : Fin 6))).mul
      (continuousOn_comp_prod hK_c hx₂ (2 : Fin 6))).mul
      (continuousOn_comp_prod hK_c hy₁ (4 : Fin 6))).mul
      (continuousOn_comp_prod hK_c hy₂ (5 : Fin 6))
  have hrew : (fun ys : Fin 6 → ℝ =>
      nativeOmegaRaw hl (fun i => if i ∈ ({1, 2, 4, 5} : Finset (Fin 6)) then ys i else (![z, x₁, x₂, t, y₁, y₂] : Fin 6 → ℝ) i) *
        ∏ i ∈ ({1, 2, 4, 5} : Finset (Fin 6)), mehlerKernel lam (Real.exp (-θ)) ((![z, x₁, x₂, t, y₁, y₂] : Fin 6 → ℝ) i) (ys i)) =
      fun ys => nativeOmegaRaw hl ![z, ys 1, ys 2, t, ys 4, ys 5] *
        mehlerKernel lam (Real.exp (-θ)) x₁ (ys 1) *
        mehlerKernel lam (Real.exp (-θ)) x₂ (ys 2) *
        mehlerKernel lam (Real.exp (-θ)) y₁ (ys 4) *
        mehlerKernel lam (Real.exp (-θ)) y₂ (ys 5) := by
    funext ys
    have hv : (fun i : Fin 6 => if i ∈ ({1, 2, 4, 5} : Finset (Fin 6)) then ys i else (![z, x₁, x₂, t, y₁, y₂] : Fin 6 → ℝ) i) =
        ![z, ys 1, ys 2, t, ys 4, ys 5] := by funext i; fin_cases i <;> rfl
    have hp : (∏ i ∈ ({1, 2, 4, 5} : Finset (Fin 6)), mehlerKernel lam (Real.exp (-θ)) ((![z, x₁, x₂, t, y₁, y₂] : Fin 6 → ℝ) i) (ys i)) =
        mehlerKernel lam (Real.exp (-θ)) x₁ (ys 1) * mehlerKernel lam (Real.exp (-θ)) x₂ (ys 2) *
        mehlerKernel lam (Real.exp (-θ)) y₁ (ys 4) * mehlerKernel lam (Real.exp (-θ)) y₂ (ys 5) := by
      rw [show ({1, 2, 4, 5} : Finset (Fin 6)) = insert (1 : Fin 6) (insert (2 : Fin 6) (insert (4 : Fin 6) {(5 : Fin 6)})) from rfl,
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      have hv1 : (![z, x₁, x₂, t, y₁, y₂] : Fin 6 → ℝ) 1 = x₁ := rfl
      have hv2 : (![z, x₁, x₂, t, y₁, y₂] : Fin 6 → ℝ) 2 = x₂ := rfl
      have hv4 : (![z, x₁, x₂, t, y₁, y₂] : Fin 6 → ℝ) 4 = y₁ := rfl
      have hv5 : (![z, x₁, x₂, t, y₁, y₂] : Fin 6 → ℝ) 5 = y₂ := rfl
      rw [hv1, hv2, hv4, hv5]; ring
    rw [hv, hp]; ring
  rw [hrew, pi_integral_fin6_curried hl (f := fun _ z₁ z₂ _ w₁ w₂ =>
    nativeOmegaRaw hl ![z, z₁, z₂, t, w₁, w₂] *
      mehlerKernel lam (Real.exp (-θ)) x₁ z₁ *
      mehlerKernel lam (Real.exp (-θ)) x₂ z₂ *
      mehlerKernel lam (Real.exp (-θ)) y₁ w₁ *
      mehlerKernel lam (Real.exp (-θ)) y₂ w₂) hc6]
  simp [integral_const]

private theorem mehler_g0_sep {lam θ : ℝ} (hl : 0 < lam) (hθ_pos : 0 < θ)
    {g : ℝ → ℝ → ℝ}
    (hg_c : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    SepPolyApprox4 hl (fun _ z₁ z₂ _ =>
      ∫ x₁, ∫ x₂, g x₁ x₂ * mehlerKernel lam (Real.exp (-θ)) x₁ z₁ *
        mehlerKernel lam (Real.exp (-θ)) x₂ z₂ ∂qLaw hl ∂qLaw hl) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let a := bohrRawRadius lam
  let I := Set.Icc (-a) a
  let r := Real.exp (-θ)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ_pos)
  let K (u v : ℝ) : ℝ := mehlerKernel lam r u v
  have hK_c : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (I ×ˢ I) := mehlerKernel_continuousOn hl hr0 hr1
  obtain ⟨Mg0, hMg0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg_c
  let Mg := max Mg0 0 + 1
  have hMg_le : ∀ x₁ ∈ I, ∀ x₂ ∈ I, |g x₁ x₂| ≤ Mg := fun x₁ hx₁ x₂ hx₂ => by
    have := hMg0 (x₁, x₂) ⟨hx₁, hx₂⟩; rw [Real.norm_eq_abs] at this; dsimp only [Mg]; linarith [le_max_left Mg0 0]
  obtain ⟨MK0, hMK0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_c
  let MK := max MK0 0 + 1
  have hMK_le : ∀ u ∈ I, ∀ v ∈ I, |K u v| ≤ MK := fun u hu v hv => by
    have := hMK0 (u, v) ⟨hu, hv⟩; rw [Real.norm_eq_abs] at this; dsimp only [MK]; linarith [le_max_left MK0 0]
  have hsum_tail : Summable (fun n : ℕ => (qHermiteConst lam) ^ 2 * ((n : ℝ) + 1) ^ 2 * r ^ n) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 2 (r := r)
      (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
    have hrpos : 0 < r := Real.exp_pos _
    have hshift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1)) := h1.comp_injective Nat.succ_injective
    refine ((hshift.mul_left r⁻¹).mul_left ((qHermiteConst lam) ^ 2)).congr fun n => ?_
    rw [pow_succ, Nat.cast_add, Nat.cast_one]; field_simp [hrpos.ne']; ring
  intro δ hδ
  let ε := min 1 (δ / (2 * Mg * (MK + 1)))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hδ (by positivity))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum_tail.hasSum.tendsto_sum_nat) ε hε
  let coeff (nm : Fin N × Fin N) : ℝ :=
    r ^ (nm.1.val + nm.2.val) * ∫ x₁, ∫ x₂, g x₁ x₂ * orthoQHermite lam nm.1.val x₁ * orthoQHermite lam nm.2.val x₂ ∂μ ∂μ
  let P₁ (nm : Fin N × Fin N) : Polynomial ℝ :=
    Polynomial.C (coeff nm * (Real.sqrt (qFact (canonicalHeatQ lam) nm.1.val))⁻¹) * qHermitePoly (canonicalHeatQ lam) nm.1.val
  let P₂ (nm : Fin N × Fin N) : Polynomial ℝ :=
    Polynomial.C ((Real.sqrt (qFact (canonicalHeatQ lam) nm.2.val))⁻¹) * qHermitePoly (canonicalHeatQ lam) nm.2.val
  refine ⟨Fin N × Fin N, inferInstance, fun _ => 1, P₁, P₂, fun _ => 1, ?_⟩
  intro _ z₁ z₂ _ _ hz₁ hz₂ _
  let K_N (u v : ℝ) : ℝ := ∑ n ∈ Finset.range N, r ^ n * orthoQHermite lam n u * orthoQHermite lam n v
  have hKN_err : ∀ u ∈ I, ∀ v ∈ I, |K_N u v - K u v| ≤ ε := fun u hu v hv => by
    have hts := mehlerKernel_eq_tsum_hermite hl hr0 hr1 hu hv
    have hterm_le : ∀ n : ℕ, |r ^ n * orthoQHermite lam n u * orthoQHermite lam n v| ≤
        (qHermiteConst lam) ^ 2 * ((n : ℝ) + 1) ^ 2 * r ^ n := fun n => by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr0 n)]
      have h1 := orthoQHermite_abs_le hl n hu
      have h2 := orthoQHermite_abs_le hl n hv
      have h12 := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (qHermiteConst_pos hl).le (by positivity))
      calc r ^ n * |orthoQHermite lam n u| * |orthoQHermite lam n v|
          = (|orthoQHermite lam n u| * |orthoQHermite lam n v|) * r ^ n := by ring
        _ ≤ ((qHermiteConst lam * ((n : ℝ) + 1)) * (qHermiteConst lam * ((n : ℝ) + 1))) * r ^ n :=
            mul_le_mul_of_nonneg_right h12 (pow_nonneg hr0 n)
        _ = (qHermiteConst lam) ^ 2 * ((n : ℝ) + 1) ^ 2 * r ^ n := by ring
    have hsum_f : Summable (fun n : ℕ => r ^ n * orthoQHermite lam n u * orthoQHermite lam n v) :=
      Summable.of_norm_bounded hsum_tail fun n => by rw [Real.norm_eq_abs]; exact hterm_le n
    have hts_ortho : mehlerKernel lam r u v = ∑' n, r ^ n * orthoQHermite lam n u * orthoQHermite lam n v := by
      rw [hts]
      congr 1; funext n
      unfold orthoQHermite
      have hqp : 0 ≤ canonicalQPochhammerPrefix (canonicalHeatQ lam) n :=
        Finset.prod_nonneg fun k _ => sub_nonneg.mpr
          (pow_le_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)).le)
      have hsq : Real.sqrt (canonicalQPochhammerPrefix (canonicalHeatQ lam) n) *
          Real.sqrt (canonicalQPochhammerPrefix (canonicalHeatQ lam) n) =
          canonicalQPochhammerPrefix (canonicalHeatQ lam) n := Real.mul_self_sqrt hqp
      linear_combination (r ^ n * realHermite lam n u * realHermite lam n v) * hsq.symm
    change |K_N u v - mehlerKernel lam r u v| ≤ ε
    rw [hts_ortho]
    have hdiff : K_N u v - ∑' n, r ^ n * orthoQHermite lam n u * orthoQHermite lam n v =
        -(∑' n : ↑(Finset.range N : Set ℕ)ᶜ, r ^ n.val * orthoQHermite lam n.val u * orthoQHermite lam n.val v) := by
      have hsplit := hsum_f.sum_add_tsum_compl (s := Finset.range N)
      linarith
    rw [hdiff, abs_neg]
    have hs1 : Summable (fun n : ↑(Finset.range N : Set ℕ)ᶜ =>
        |r ^ n.val * orthoQHermite lam n.val u * orthoQHermite lam n.val v|) :=
      (hsum_tail.subtype _).of_nonneg_of_le (fun _ => abs_nonneg _) fun n => hterm_le n.val
    have h1 := norm_tsum_le_tsum_norm (hs1.congr fun _ => (Real.norm_eq_abs _).symm)
    simp only [Real.norm_eq_abs] at h1
    have h2 := h1.trans (hs1.tsum_le_tsum (fun n => hterm_le n.val) (hsum_tail.subtype _))
    have h3 : (∑' n : ↑(Finset.range N : Set ℕ)ᶜ, (qHermiteConst lam) ^ 2 * ((n.val : ℝ) + 1) ^ 2 * r ^ n.val) =
        (∑' n : ℕ, (qHermiteConst lam) ^ 2 * ((n : ℝ) + 1) ^ 2 * r ^ n) -
          ∑ n ∈ Finset.range N, (qHermiteConst lam) ^ 2 * ((n : ℝ) + 1) ^ 2 * r ^ n := by
      have hsplit := hsum_tail.sum_add_tsum_compl (s := Finset.range N)
      linarith
    have hNlt := hN N le_rfl
    rw [Real.dist_eq] at hNlt
    exact h2.trans (by rw [h3]; linarith [(abs_lt.mp hNlt).1])
  have hpoly_eq : (∑ nm : Fin N × Fin N, (P₁ nm).eval z₁ * (P₂ nm).eval z₂) =
      ∫ x₁, ∫ x₂, g x₁ x₂ * K_N x₁ z₁ * K_N x₂ z₂ ∂μ ∂μ := by
    have hP1 : ∀ nm : Fin N × Fin N, (P₁ nm).eval z₁ = coeff nm * orthoQHermite lam nm.1.val z₁ := fun nm => by
      dsimp only [P₁]
      rw [Polynomial.eval_mul, Polynomial.eval_C, qHermitePoly_eval_eq_ortho hl nm.1.val hz₁]
      have hfpos : 0 < Real.sqrt (qFact (canonicalHeatQ lam) nm.1.val) :=
        Real.sqrt_pos.mpr (qFact_pos (Real.exp_pos _).le nm.1.val)
      calc coeff nm * (Real.sqrt (qFact (canonicalHeatQ lam) nm.1.val))⁻¹ *
            (Real.sqrt (qFact (canonicalHeatQ lam) nm.1.val) * orthoQHermite lam nm.1.val z₁)
          = coeff nm * ((Real.sqrt (qFact (canonicalHeatQ lam) nm.1.val))⁻¹ *
              Real.sqrt (qFact (canonicalHeatQ lam) nm.1.val)) * orthoQHermite lam nm.1.val z₁ := by ring
        _ = coeff nm * 1 * orthoQHermite lam nm.1.val z₁ := by rw [inv_mul_cancel₀ hfpos.ne']
        _ = coeff nm * orthoQHermite lam nm.1.val z₁ := by ring
    have hP2 : ∀ nm : Fin N × Fin N, (P₂ nm).eval z₂ = orthoQHermite lam nm.2.val z₂ := fun nm => by
      dsimp only [P₂]
      rw [Polynomial.eval_mul, Polynomial.eval_C, qHermitePoly_eval_eq_ortho hl nm.2.val hz₂]
      have hfpos : 0 < Real.sqrt (qFact (canonicalHeatQ lam) nm.2.val) :=
        Real.sqrt_pos.mpr (qFact_pos (Real.exp_pos _).le nm.2.val)
      rw [← mul_assoc, inv_mul_cancel₀ hfpos.ne', one_mul]
    have hlhs : (∑ nm : Fin N × Fin N, (P₁ nm).eval z₁ * (P₂ nm).eval z₂) =
        ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (r ^ (n + m) * orthoQHermite lam n z₁ * orthoQHermite lam m z₂) *
            ∫ x₁, ∫ x₂, g x₁ x₂ * orthoQHermite lam n x₁ * orthoQHermite lam m x₂ ∂μ ∂μ := by
      rw [Fintype.sum_prod_type]
      simp only [hP1, hP2, coeff]
      rw [Fin.sum_univ_eq_sum_range (f := fun n => ∑ m : Fin N,
        (r ^ (n + m.val) * ∫ x₁, ∫ x₂, g x₁ x₂ * orthoQHermite lam n x₁ * orthoQHermite lam m.val x₂ ∂μ ∂μ) *
          orthoQHermite lam n z₁ * orthoQHermite lam m.val z₂) N]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Fin.sum_univ_eq_sum_range (f := fun m =>
        (r ^ (n + m) * ∫ x₁, ∫ x₂, g x₁ x₂ * orthoQHermite lam n x₁ * orthoQHermite lam m x₂ ∂μ ∂μ) *
          orthoQHermite lam n z₁ * orthoQHermite lam m z₂) N]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hlhs]
    have hKN_expand : ∀ x₁ x₂ : ℝ, g x₁ x₂ * K_N x₁ z₁ * K_N x₂ z₂ =
        ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (r ^ (n + m) * orthoQHermite lam n z₁ * orthoQHermite lam m z₂) *
            (g x₁ x₂ * orthoQHermite lam n x₁ * orthoQHermite lam m x₂) := fun x₁ x₂ => by
      dsimp only [K_N]
      rw [Finset.mul_sum (s := Finset.range N) (a := g x₁ x₂), Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [pow_add]; ring
    simp_rw [hKN_expand]
    have hinner_n : ∀ x₁ ∈ I, (∫ x₂, ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (r ^ (n + m) * orthoQHermite lam n z₁ * orthoQHermite lam m z₂) *
            (g x₁ x₂ * orthoQHermite lam n x₁ * orthoQHermite lam m x₂) ∂μ) =
        ∑ n ∈ Finset.range N, ∫ x₂, ∑ m ∈ Finset.range N,
          (r ^ (n + m) * orthoQHermite lam n z₁ * orthoQHermite lam m z₂) *
            (g x₁ x₂ * orthoQHermite lam n x₁ * orthoQHermite lam m x₂) ∂μ := fun x₁ hx₁ =>
      integral_finset_sum _ fun n _ => qLaw_integrable_of_continuousOn hl (continuousOn_finset_sum _ fun m _ =>
        continuousOn_const.mul (((hg_c.comp ((continuous_const (y := x₁)).prodMk continuous_id).continuousOn fun x₂ hx₂ => ⟨hx₁, hx₂⟩).mul
          continuousOn_const).mul (orthoQHermite_continuous lam m).continuousOn))
    rw [integral_congr_ae ((qLaw_ae_mem_Icc hl).mono hinner_n)]
    have hsum_int : ∀ n ∈ Finset.range N, Integrable (fun x₁ => ∫ x₂, ∑ m ∈ Finset.range N,
          (r ^ (n + m) * orthoQHermite lam n z₁ * orthoQHermite lam m z₂) *
            (g x₁ x₂ * orthoQHermite lam n x₁ * orthoQHermite lam m x₂) ∂μ) μ := fun n _ =>
      qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl (isCompact_Icc (a := -a) (b := a))
        (continuousOn_finset_sum (Finset.range N) fun m _ => continuousOn_const.mul
          ((hg_c.mul ((orthoQHermite_continuous lam n).comp continuous_fst).continuousOn).mul
            ((orthoQHermite_continuous lam m).comp continuous_snd).continuousOn)))
    rw [integral_finset_sum (Finset.range N) hsum_int]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hinner_sum : ∀ x₁ ∈ I, (∫ x₂, ∑ m ∈ Finset.range N,
          (r ^ (n + m) * orthoQHermite lam n z₁ * orthoQHermite lam m z₂) *
            (g x₁ x₂ * orthoQHermite lam n x₁ * orthoQHermite lam m x₂) ∂μ) =
        ∑ m ∈ Finset.range N, (r ^ (n + m) * orthoQHermite lam n z₁ * orthoQHermite lam m z₂) *
          ∫ x₂, g x₁ x₂ * orthoQHermite lam n x₁ * orthoQHermite lam m x₂ ∂μ := fun x₁ hx₁ => by
      rw [integral_finset_sum (Finset.range N) (f := fun m x₂ =>
        (r ^ (n + m) * orthoQHermite lam n z₁ * orthoQHermite lam m z₂) *
          (g x₁ x₂ * orthoQHermite lam n x₁ * orthoQHermite lam m x₂)) fun m _ =>
        qLaw_integrable_of_continuousOn hl (continuousOn_const.mul
          (((hg_c.comp ((continuous_const (y := x₁)).prodMk continuous_id).continuousOn fun x₂ hx₂ => ⟨hx₁, hx₂⟩).mul
            continuousOn_const).mul (orthoQHermite_continuous lam m).continuousOn))]
      exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _
    rw [integral_congr_ae ((qLaw_ae_mem_Icc hl).mono hinner_sum),
      integral_finset_sum (Finset.range N) (f := fun m x₁ =>
        (r ^ (n + m) * orthoQHermite lam n z₁ * orthoQHermite lam m z₂) *
          ∫ x₂, g x₁ x₂ * orthoQHermite lam n x₁ * orthoQHermite lam m x₂ ∂μ) fun m _ =>
        qLaw_integrable_of_continuousOn hl (continuousOn_const.mul
          (qLaw_integral_continuousOn hl (isCompact_Icc (a := -a) (b := a))
            (g := fun x₁ x₂ => g x₁ x₂ * orthoQHermite lam n x₁ * orthoQHermite lam m x₂)
            ((hg_c.mul ((orthoQHermite_continuous lam n).comp continuous_fst).continuousOn).mul
              ((orthoQHermite_continuous lam m).comp continuous_snd).continuousOn)))]
    exact Finset.sum_congr rfl fun m _ => (integral_const_mul _ _).symm
  simp only [Polynomial.eval_one, one_mul, mul_one]
  rw [hpoly_eq]
  have hKN_cont : Continuous (fun p : ℝ × ℝ => K_N p.1 p.2) :=
    continuous_finset_sum _ fun n _ =>
      (continuous_const.mul ((orthoQHermite_continuous lam n).comp continuous_fst)).mul
        ((orthoQHermite_continuous lam n).comp continuous_snd)
  have hKN1_c : ContinuousOn (fun p : ℝ × ℝ => K_N p.1 z₁) (I ×ˢ I) :=
    (hKN_cont.comp (continuous_fst.prodMk (continuous_const (y := z₁)))).continuousOn
  have hKN2_c : ContinuousOn (fun p : ℝ × ℝ => K_N p.2 z₂) (I ×ˢ I) :=
    (hKN_cont.comp (continuous_snd.prodMk (continuous_const (y := z₂)))).continuousOn
  have hK1_c : ContinuousOn (fun p : ℝ × ℝ => K p.1 z₁) (I ×ˢ I) :=
    hK_c.comp (continuous_fst.prodMk (continuous_const (y := z₁))).continuousOn fun p hp => ⟨hp.1, hz₁⟩
  have hK2_c : ContinuousOn (fun p : ℝ × ℝ => K p.2 z₂) (I ×ˢ I) :=
    hK_c.comp (continuous_snd.prodMk (continuous_const (y := z₂))).continuousOn fun p hp => ⟨hp.2, hz₂⟩
  have hdiff_c : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2 * K_N p.1 z₁ * K_N p.2 z₂ - g p.1 p.2 * K p.1 z₁ * K p.2 z₂) (I ×ˢ I) :=
    ((hg_c.mul hKN1_c).mul hKN2_c).sub ((hg_c.mul hK1_c).mul hK2_c)
  have hsub_eq : (∫ x₁, ∫ x₂, g x₁ x₂ * K_N x₁ z₁ * K_N x₂ z₂ ∂μ ∂μ) -
        (∫ x₁, ∫ x₂, g x₁ x₂ * K x₁ z₁ * K x₂ z₂ ∂μ ∂μ) =
      ∫ x₁, ∫ x₂, (g x₁ x₂ * K_N x₁ z₁ * K_N x₂ z₂ - g x₁ x₂ * K x₁ z₁ * K x₂ z₂) ∂μ ∂μ := by
    rw [← integral_sub
      (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc ((hg_c.mul hKN1_c).mul hKN2_c)))
      (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc ((hg_c.mul hK1_c).mul hK2_c)))]
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₁ hx₁ => ?_)
    dsimp only
    have hi1 : Integrable (fun x₂ => g x₁ x₂ * K_N x₁ z₁ * K_N x₂ z₂) μ :=
      qLaw_integrable_of_continuousOn hl (((hg_c.mul hKN1_c).mul hKN2_c).comp
        (((continuous_const (y := x₁)).prodMk continuous_id).continuousOn (s := I)) fun x₂ hx₂ => ⟨hx₁, hx₂⟩)
    have hi2 : Integrable (fun x₂ => g x₁ x₂ * K x₁ z₁ * K x₂ z₂) μ :=
      qLaw_integrable_of_continuousOn hl (((hg_c.mul hK1_c).mul hK2_c).comp
        (((continuous_const (y := x₁)).prodMk continuous_id).continuousOn (s := I)) fun x₂ hx₂ => ⟨hx₁, hx₂⟩)
    exact (integral_sub hi1 hi2).symm
  change |(∫ x₁, ∫ x₂, g x₁ x₂ * K_N x₁ z₁ * K_N x₂ z₂ ∂μ ∂μ) -
      (∫ x₁, ∫ x₂, g x₁ x₂ * K x₁ z₁ * K x₂ z₂ ∂μ ∂μ)| ≤ δ
  rw [hsub_eq]
  have hbd_pt : ∀ x₁ ∈ I, ∀ x₂ ∈ I,
      |g x₁ x₂ * K_N x₁ z₁ * K_N x₂ z₂ - g x₁ x₂ * K x₁ z₁ * K x₂ z₂| ≤ δ := fun x₁ hx₁ x₂ hx₂ => by
    have hrew : g x₁ x₂ * K_N x₁ z₁ * K_N x₂ z₂ - g x₁ x₂ * K x₁ z₁ * K x₂ z₂ =
        g x₁ x₂ * ((K_N x₁ z₁ - K x₁ z₁) * K_N x₂ z₂ + K x₁ z₁ * (K_N x₂ z₂ - K x₂ z₂)) := by ring
    rw [hrew, abs_mul]
    have e1 := hKN_err x₁ hx₁ z₁ hz₁
    have e2 := hKN_err x₂ hx₂ z₂ hz₂
    have b1 := hMK_le x₁ hx₁ z₁ hz₁
    have b2 := hMK_le x₂ hx₂ z₂ hz₂
    have hε1 : ε ≤ 1 := min_le_left _ _
    have bKN2 : |K_N x₂ z₂| ≤ MK + 1 := by linarith [abs_sub_abs_le_abs_sub (K_N x₂ z₂) (K x₂ z₂)]
    have hinner : |(K_N x₁ z₁ - K x₁ z₁) * K_N x₂ z₂ + K x₁ z₁ * (K_N x₂ z₂ - K x₂ z₂)| ≤ 2 * (MK + 1) * ε := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have t1 := mul_le_mul e1 bKN2 (abs_nonneg _) hε.le
      have t2 := mul_le_mul (by linarith : |K x₁ z₁| ≤ MK + 1) e2 (abs_nonneg _) (by positivity)
      linarith
    have hε2 : ε ≤ δ / (2 * Mg * (MK + 1)) := min_le_right _ _
    have hden : 0 < 2 * Mg * (MK + 1) := by positivity
    calc |g x₁ x₂| * |(K_N x₁ z₁ - K x₁ z₁) * K_N x₂ z₂ + K x₁ z₁ * (K_N x₂ z₂ - K x₂ z₂)|
        ≤ Mg * (2 * (MK + 1) * ε) := mul_le_mul (hMg_le x₁ hx₁ x₂ hx₂) hinner (abs_nonneg _) (by positivity)
      _ = (2 * Mg * (MK + 1)) * ε := by ring
      _ ≤ (2 * Mg * (MK + 1)) * (δ / (2 * Mg * (MK + 1))) := mul_le_mul_of_nonneg_left hε2 hden.le
      _ = δ := mul_div_cancel₀ δ hden.ne'
  refine abs_integral_le_integral_abs.trans ?_
  have hle1 : (∫ x₁, |∫ x₂, (g x₁ x₂ * K_N x₁ z₁ * K_N x₂ z₂ - g x₁ x₂ * K x₁ z₁ * K x₂ z₂) ∂μ| ∂μ) ≤ ∫ _x₁, δ ∂μ := by
    refine integral_mono_ae
      (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hdiff_c).abs)
      (integrable_const δ) ((qLaw_ae_mem_Icc hl).mono fun x₁ hx₁ => ?_)
    refine abs_integral_le_integral_abs.trans ?_
    have hle2 : (∫ x₂, |g x₁ x₂ * K_N x₁ z₁ * K_N x₂ z₂ - g x₁ x₂ * K x₁ z₁ * K x₂ z₂| ∂μ) ≤ ∫ _x₂, δ ∂μ :=
      integral_mono_ae
        (qLaw_integrable_of_continuousOn hl (hdiff_c.comp ((continuous_const (y := x₁)).prodMk continuous_id).continuousOn fun x₂ hx₂ => ⟨hx₁, hx₂⟩).abs)
        (integrable_const δ) ((qLaw_ae_mem_Icc hl).mono fun x₂ hx₂ => hbd_pt x₁ hx₁ x₂ hx₂)
    simpa using hle2
  simpa using hle1

private theorem mehler_A1_orth {lam θ z : ℝ} (hl : 0 < lam) (hθ_pos : 0 < θ)
    (hz : z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    {K g g₁ g₀ : ℝ → ℝ → ℝ}
    (hK_c : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hK_int1_left : ∀ v ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam), (∫ u, K u v ∂qLaw hl) = 1)
    (hpt : ∀ x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      ∀ x₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      ∀ y₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      markovKernelSubset hl ({1, 2, 3} : Finset (Fin 4)) θ (nativeQCumulantDensity hl) ![z, x₁, x₂, y₁] =
        ∫ z₁, ∫ z₂, ∫ w₁, nativeQCumulantDensity hl ![z, z₁, z₂, w₁] * K x₁ z₁ * K x₂ z₂ * K y₁ w₁ ∂qLaw hl ∂qLaw hl ∂qLaw hl)
    (hg_c : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hg₁_c : ContinuousOn (fun p : ℝ × ℝ => g₁ p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hg₀_c : ContinuousOn (fun p : ℝ × ℝ => g₀ p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hg₁_eq : ∀ z₁ x₂, g₁ z₁ x₂ = ∫ x₁, g x₁ x₂ * K x₁ z₁ ∂qLaw hl)
    (hg₀_eq1 : ∀ z₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      ∀ z₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      g₀ z₁ z₂ = ∫ x₂, g₁ z₁ x₂ * K x₂ z₂ ∂qLaw hl) :
    (∫ x₁, ∫ x₂, ∫ y₁, g x₁ x₂ * g y₁ x₂ *
        markovKernelSubset hl {1, 2, 3} θ (nativeQCumulantDensity hl) ![z, x₁, x₂, y₁] ∂qLaw hl ∂qLaw hl ∂qLaw hl) =
      (∫ z₁, ∫ z₂, ∫ w₁, g₀ z₁ z₂ * g₀ w₁ z₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁] ∂qLaw hl ∂qLaw hl ∂qLaw hl) +
      ∫ x₂, ∫ z₂, K x₂ z₂ * (∫ z₁, ∫ w₁, (g₁ z₁ x₂ - g₀ z₁ z₂) * (g₁ w₁ x₂ - g₀ w₁ z₂) *
        nativeQCumulantDensity hl ![z, z₁, z₂, w₁] ∂qLaw hl ∂qLaw hl) ∂qLaw hl ∂qLaw hl := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  let d₁ (z₁ x₂ z₂ : ℝ) : ℝ := g₁ z₁ x₂ - g₀ z₁ z₂
  have hK4_c := (nativeQCumulant_chebRep hl 4).continuousOn_Icc hl (chebR_gt_one hl)
  have hA1_g1 : (∫ x₁, ∫ x₂, ∫ y₁, g x₁ x₂ * g y₁ x₂ *
        markovKernelSubset hl {1, 2, 3} θ (nativeQCumulantDensity hl) ![z, x₁, x₂, y₁] ∂μ ∂μ ∂μ) =
      ∫ x₂, ∫ z₂, K x₂ z₂ * (∫ z₁, ∫ w₁, g₁ z₁ x₂ * g₁ w₁ x₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁] ∂μ ∂μ) ∂μ ∂μ := by
    have h6c : ContinuousOn (fun xs : Fin 6 → ℝ =>
        g (xs 0) (xs 1) * g (xs 2) (xs 1) * nativeQCumulantDensity hl ![z, xs 3, xs 4, xs 5] *
          K (xs 0) (xs 3) * K (xs 1) (xs 4) * K (xs 2) (xs 5)) (Set.pi Set.univ fun _ : Fin 6 => I) := by
      let S6 := Set.pi Set.univ fun _ : Fin 6 => I
      have hm : Continuous (fun xs : Fin 6 → ℝ => (![z, xs 3, xs 4, xs 5] : Fin 4 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
      exact (((((hg_c.comp ((by fun_prop : Continuous fun xs : Fin 6 → ℝ => (xs 0, xs 1)).continuousOn (s := S6)) fun xs hxs => ⟨hxs 0 (Set.mem_univ _), hxs 1 (Set.mem_univ _)⟩).mul
        (hg_c.comp ((by fun_prop : Continuous fun xs : Fin 6 → ℝ => (xs 2, xs 1)).continuousOn (s := S6)) fun xs hxs => ⟨hxs 2 (Set.mem_univ _), hxs 1 (Set.mem_univ _)⟩)).mul
        ((hK4_c.comp (hm.continuousOn (s := S6)) fun xs hxs i _ => by
          fin_cases i; exact hz; exact hxs 3 (Set.mem_univ _); exact hxs 4 (Set.mem_univ _); exact hxs 5 (Set.mem_univ _)).congr fun _ _ => rfl)).mul
        (hK_c.comp ((by fun_prop : Continuous fun xs : Fin 6 → ℝ => (xs 0, xs 3)).continuousOn (s := S6)) fun xs hxs => ⟨hxs 0 (Set.mem_univ _), hxs 3 (Set.mem_univ _)⟩)).mul
        (hK_c.comp ((by fun_prop : Continuous fun xs : Fin 6 → ℝ => (xs 1, xs 4)).continuousOn (s := S6)) fun xs hxs => ⟨hxs 1 (Set.mem_univ _), hxs 4 (Set.mem_univ _)⟩)).mul
        (hK_c.comp ((by fun_prop : Continuous fun xs : Fin 6 → ℝ => (xs 2, xs 5)).continuousOn (s := S6)) fun xs hxs => ⟨hxs 2 (Set.mem_univ _), hxs 5 (Set.mem_univ _)⟩)
    have hlhs_6 : (∫ x₁, ∫ x₂, ∫ y₁, g x₁ x₂ * g y₁ x₂ *
          markovKernelSubset hl {1, 2, 3} θ (nativeQCumulantDensity hl) ![z, x₁, x₂, y₁] ∂μ ∂μ ∂μ) =
        ∫ xs : Fin 6 → ℝ, g (xs 0) (xs 1) * g (xs 2) (xs 1) * nativeQCumulantDensity hl ![z, xs 3, xs 4, xs 5] *
          K (xs 0) (xs 3) * K (xs 1) (xs 4) * K (xs 2) (xs 5) ∂(Measure.pi fun _ : Fin 6 => μ) := by
      rw [pi_integral_fin6_curried hl (f := fun x₁ x₂ y₁ z₁ z₂ w₁ =>
        g x₁ x₂ * g y₁ x₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁] * K x₁ z₁ * K x₂ z₂ * K y₁ w₁) h6c]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₁ hx₁ => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₂ hx₂ => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun y₁ hy₁ => ?_)
      dsimp only
      rw [hpt x₁ hx₁ x₂ hx₂ y₁ hy₁, ← integral_const_mul]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun z₁ _ => ?_)
      dsimp only; rw [← integral_const_mul]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun z₂ _ => ?_)
      dsimp only; rw [← integral_const_mul]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun w₁ _ => by dsimp only; ring)
    let σ : Equiv.Perm (Fin 6) := ⟨![4, 0, 5, 2, 1, 3], ![1, 4, 3, 5, 0, 2], by decide, by decide⟩
    have h6c' : ContinuousOn (fun xs : Fin 6 → ℝ =>
        g (xs 4) (xs 0) * g (xs 5) (xs 0) * nativeQCumulantDensity hl ![z, xs 2, xs 1, xs 3] *
          K (xs 4) (xs 2) * K (xs 0) (xs 1) * K (xs 5) (xs 3)) (Set.pi Set.univ fun _ : Fin 6 => I) :=
      (h6c.comp ((continuous_pi fun i => continuous_apply (σ i)).continuousOn (s := Set.pi Set.univ fun _ : Fin 6 => I))
        fun xs hxs i _ => hxs (σ i) (Set.mem_univ _)).congr fun _ _ => rfl
    rw [hlhs_6, ← qLaw_pi_perm_eq hl σ]
    have hperm_eq : (∫ xs : Fin 6 → ℝ,
          g ((xs ∘ σ) 0) ((xs ∘ σ) 1) * g ((xs ∘ σ) 2) ((xs ∘ σ) 1) *
            nativeQCumulantDensity hl ![z, (xs ∘ σ) 3, (xs ∘ σ) 4, (xs ∘ σ) 5] *
            K ((xs ∘ σ) 0) ((xs ∘ σ) 3) * K ((xs ∘ σ) 1) ((xs ∘ σ) 4) * K ((xs ∘ σ) 2) ((xs ∘ σ) 5) ∂(Measure.pi fun _ : Fin 6 => μ)) =
        ∫ xs : Fin 6 → ℝ, g (xs 4) (xs 0) * g (xs 5) (xs 0) * nativeQCumulantDensity hl ![z, xs 2, xs 1, xs 3] *
          K (xs 4) (xs 2) * K (xs 0) (xs 1) * K (xs 5) (xs 3) ∂(Measure.pi fun _ : Fin 6 => μ) := rfl
    rw [hperm_eq,
      pi_integral_fin6_curried hl (f := fun x₂ z₂ z₁ w₁ x₁ y₁ =>
        g x₁ x₂ * g y₁ x₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁] * K x₁ z₁ * K x₂ z₂ * K y₁ w₁) h6c']
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₂ _ => ?_)
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun z₂ _ => ?_)
    dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun z₁ _ => ?_)
    dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun w₁ _ => ?_)
    have hfac : (∫ x₁, ∫ y₁, g x₁ x₂ * g y₁ x₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁] *
          K x₁ z₁ * K x₂ z₂ * K y₁ w₁ ∂μ ∂μ) =
        K x₂ z₂ * (g₁ z₁ x₂ * g₁ w₁ x₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁]) := by
      have h1 : ∀ x₁, (∫ y₁, g x₁ x₂ * g y₁ x₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁] *
            K x₁ z₁ * K x₂ z₂ * K y₁ w₁ ∂μ) =
          (K x₂ z₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁] * g₁ w₁ x₂) * (g x₁ x₂ * K x₁ z₁) := fun x₁ => by
        rw [show (fun y₁ => g x₁ x₂ * g y₁ x₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁] *
            K x₁ z₁ * K x₂ z₂ * K y₁ w₁) =
            fun y₁ => (K x₂ z₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁] * (g x₁ x₂ * K x₁ z₁)) * (g y₁ x₂ * K y₁ w₁) by
          funext y₁; ring, integral_const_mul, ← hg₁_eq]
        ring
      simp_rw [h1, integral_const_mul]
      dsimp only [μ]; rw [← hg₁_eq]; ring
    exact hfac
  rw [hA1_g1]
  have hsplit : ∀ z₂ ∈ I,
      (∫ x₂, K x₂ z₂ * (∫ z₁, ∫ w₁, g₁ z₁ x₂ * g₁ w₁ x₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁] ∂μ ∂μ) ∂μ) =
      (∫ z₁, ∫ w₁, g₀ z₁ z₂ * g₀ w₁ z₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁] ∂μ ∂μ) +
      (∫ x₂, K x₂ z₂ * (∫ z₁, ∫ w₁, d₁ z₁ x₂ z₂ * d₁ w₁ x₂ z₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁] ∂μ ∂μ) ∂μ) := fun z₂ hz₂ => by
    have hzero_x2 : ∀ z₁ ∈ I, ∀ w₁ ∈ I,
        (∫ x₂, K x₂ z₂ * (g₁ z₁ x₂ * g₁ w₁ x₂) ∂μ) =
          g₀ z₁ z₂ * g₀ w₁ z₂ + ∫ x₂, K x₂ z₂ * (d₁ z₁ x₂ z₂ * d₁ w₁ x₂ z₂) ∂μ := fun z₁ hz₁ w₁ hw₁ => by
      have hexp : (fun x₂ => K x₂ z₂ * (d₁ z₁ x₂ z₂ * d₁ w₁ x₂ z₂)) =
          fun x₂ => K x₂ z₂ * (g₁ z₁ x₂ * g₁ w₁ x₂) +
            ((-g₀ w₁ z₂) * (g₁ z₁ x₂ * K x₂ z₂) + ((-g₀ z₁ z₂) * (g₁ w₁ x₂ * K x₂ z₂) + (g₀ z₁ z₂ * g₀ w₁ z₂) * K x₂ z₂)) := by
        funext x₂; dsimp only [d₁]; ring
      have hc1 : ContinuousOn (fun x₂ => K x₂ z₂ * (g₁ z₁ x₂ * g₁ w₁ x₂)) I :=
        (hK_c.comp (continuous_id.prodMk (continuous_const (y := z₂))).continuousOn fun x₂ hx₂ => ⟨hx₂, hz₂⟩).mul
          ((hg₁_c.comp ((continuous_const (y := z₁)).prodMk continuous_id).continuousOn fun x₂ hx₂ => ⟨hz₁, hx₂⟩).mul
            (hg₁_c.comp ((continuous_const (y := w₁)).prodMk continuous_id).continuousOn fun x₂ hx₂ => ⟨hw₁, hx₂⟩))
      have hc2 : ContinuousOn (fun x₂ => (-g₀ w₁ z₂) * (g₁ z₁ x₂ * K x₂ z₂)) I :=
        continuousOn_const.mul ((hg₁_c.comp ((continuous_const (y := z₁)).prodMk continuous_id).continuousOn fun x₂ hx₂ => ⟨hz₁, hx₂⟩).mul
          (hK_c.comp (continuous_id.prodMk (continuous_const (y := z₂))).continuousOn fun x₂ hx₂ => ⟨hx₂, hz₂⟩))
      have hc3 : ContinuousOn (fun x₂ => (-g₀ z₁ z₂) * (g₁ w₁ x₂ * K x₂ z₂)) I :=
        continuousOn_const.mul ((hg₁_c.comp ((continuous_const (y := w₁)).prodMk continuous_id).continuousOn fun x₂ hx₂ => ⟨hw₁, hx₂⟩).mul
          (hK_c.comp (continuous_id.prodMk (continuous_const (y := z₂))).continuousOn fun x₂ hx₂ => ⟨hx₂, hz₂⟩))
      have hc4 : ContinuousOn (fun x₂ => (g₀ z₁ z₂ * g₀ w₁ z₂) * K x₂ z₂) I :=
        continuousOn_const.mul (hK_c.comp (continuous_id.prodMk (continuous_const (y := z₂))).continuousOn fun x₂ hx₂ => ⟨hx₂, hz₂⟩)
      rw [hexp, integral_add4 (qLaw_integrable_of_continuousOn hl hc1)
          (qLaw_integrable_of_continuousOn hl hc2) (qLaw_integrable_of_continuousOn hl hc3)
          (qLaw_integrable_of_continuousOn hl hc4),
        integral_const_mul, integral_const_mul, integral_const_mul,
        ← hg₀_eq1 z₁ hz₁ z₂ hz₂, ← hg₀_eq1 w₁ hw₁ z₂ hz₂, hK_int1_left z₂ hz₂]
      ring
    have hc_l : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => K q.1.1 z₂ * (g₁ q.1.2 q.1.1 * g₁ q.2 q.1.1 * nativeQCumulantDensity hl ![z, q.1.2, z₂, q.2])) ((I ×ˢ I) ×ˢ I) := by
      have hm : Continuous (fun q : (ℝ × ℝ) × ℝ => (![z, q.1.2, z₂, q.2] : Fin 4 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
      exact (hK_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, z₂)).continuousOn fun q hq => ⟨hq.1.1, hz₂⟩).mul
        (((hg₁_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.1.1)).continuousOn fun q hq => ⟨hq.1.2, hq.1.1⟩).mul
          (hg₁_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.1)).continuousOn fun q hq => ⟨hq.2, hq.1.1⟩)).mul
          ((hK4_c.comp hm.continuousOn fun q hq i _ => by fin_cases i; exact hz; exact hq.1.2; exact hz₂; exact hq.2).congr fun _ _ => rfl))
    have hc_r : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => K q.1.1 z₂ * (d₁ q.1.2 q.1.1 z₂ * d₁ q.2 q.1.1 z₂ * nativeQCumulantDensity hl ![z, q.1.2, z₂, q.2])) ((I ×ˢ I) ×ˢ I) := by
      have hm : Continuous (fun q : (ℝ × ℝ) × ℝ => (![z, q.1.2, z₂, q.2] : Fin 4 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
      exact (hK_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, z₂)).continuousOn fun q hq => ⟨hq.1.1, hz₂⟩).mul
        ((((hg₁_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.1.1)).continuousOn fun q hq => ⟨hq.1.2, hq.1.1⟩).sub
          (hg₀_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.2, z₂)).continuousOn fun q hq => ⟨hq.1.2, hz₂⟩)).mul
          ((hg₁_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.1)).continuousOn fun q hq => ⟨hq.2, hq.1.1⟩).sub
            (hg₀_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.2, z₂)).continuousOn fun q hq => ⟨hq.2, hz₂⟩))).mul
          ((hK4_c.comp hm.continuousOn fun q hq i _ => by fin_cases i; exact hz; exact hq.1.2; exact hz₂; exact hq.2).congr fun _ _ => rfl))
    have hswap3 : ∀ (f3 : ℝ → ℝ → ℝ → ℝ),
        ContinuousOn (fun q : (ℝ × ℝ) × ℝ => f3 q.1.1 q.1.2 q.2) ((I ×ˢ I) ×ˢ I) →
        (∫ x₂, ∫ z₁, ∫ w₁, f3 x₂ z₁ w₁ ∂μ ∂μ ∂μ) = ∫ z₁, ∫ w₁, ∫ x₂, f3 x₂ z₁ w₁ ∂μ ∂μ ∂μ := fun f3 hf3 => by
      rw [qLaw_integral_swap hl (qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) hf3)]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun z₁ hz₁ => ?_)
      exact qLaw_integral_swap hl (hf3.comp (by fun_prop : Continuous fun p : ℝ × ℝ => ((p.1, z₁), p.2)).continuousOn
        fun p hp => ⟨⟨hp.1, hz₁⟩, hp.2⟩)
    simp_rw [← integral_const_mul]
    rw [hswap3 (fun x₂ z₁ w₁ => K x₂ z₂ * (g₁ z₁ x₂ * g₁ w₁ x₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁])) hc_l,
      hswap3 (fun x₂ z₁ w₁ => K x₂ z₂ * (d₁ z₁ x₂ z₂ * d₁ w₁ x₂ z₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁])) hc_r]
    have hinner_split : ∀ z₁ ∈ I, ∀ w₁ ∈ I,
        (∫ x₂, K x₂ z₂ * (g₁ z₁ x₂ * g₁ w₁ x₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁]) ∂μ) =
        g₀ z₁ z₂ * g₀ w₁ z₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁] +
        (∫ x₂, K x₂ z₂ * (d₁ z₁ x₂ z₂ * d₁ w₁ x₂ z₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁]) ∂μ) := fun z₁ hz₁ w₁ hw₁ => by
      have h1 : (∫ x₂, K x₂ z₂ * (g₁ z₁ x₂ * g₁ w₁ x₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁]) ∂μ) =
          (∫ x₂, K x₂ z₂ * (g₁ z₁ x₂ * g₁ w₁ x₂) ∂μ) * nativeQCumulantDensity hl ![z, z₁, z₂, w₁] := by
        rw [← integral_mul_const]; congr 1; funext x₂; ring
      have h2 : (∫ x₂, K x₂ z₂ * (d₁ z₁ x₂ z₂ * d₁ w₁ x₂ z₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁]) ∂μ) =
          (∫ x₂, K x₂ z₂ * (d₁ z₁ x₂ z₂ * d₁ w₁ x₂ z₂) ∂μ) * nativeQCumulantDensity hl ![z, z₁, z₂, w₁] := by
        rw [← integral_mul_const]; congr 1; funext x₂; ring
      rw [h1, h2, hzero_x2 z₁ hz₁ w₁ hw₁]; ring
    have hc0 : ContinuousOn (fun p : ℝ × ℝ => g₀ p.1 z₂ * g₀ p.2 z₂ * nativeQCumulantDensity hl ![z, p.1, z₂, p.2]) (I ×ˢ I) := by
      have hm : Continuous (fun p : ℝ × ℝ => (![z, p.1, z₂, p.2] : Fin 4 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
      exact ((hg₀_c.comp (continuous_fst.prodMk (continuous_const (y := z₂))).continuousOn fun p hp => ⟨hp.1, hz₂⟩).mul
        (hg₀_c.comp (continuous_snd.prodMk (continuous_const (y := z₂))).continuousOn fun p hp => ⟨hp.2, hz₂⟩)).mul
        ((hK4_c.comp hm.continuousOn fun p hp i _ => by fin_cases i; exact hz; exact hp.1; exact hz₂; exact hp.2).congr fun _ _ => rfl)
    have hcr_int : ContinuousOn (fun p : ℝ × ℝ => ∫ x₂, K x₂ z₂ * (d₁ p.1 x₂ z₂ * d₁ p.2 x₂ z₂ * nativeQCumulantDensity hl ![z, p.1, z₂, p.2]) ∂μ) (I ×ˢ I) :=
      qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc)
        (hc_r.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => ((q.2, q.1.1), q.1.2)).continuousOn fun q hq => ⟨⟨hq.2, hq.1.1⟩, hq.1.2⟩)
    have hstep_z1 : ∀ z₁ ∈ I,
        (∫ w₁, ∫ x₂, K x₂ z₂ * (g₁ z₁ x₂ * g₁ w₁ x₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁]) ∂μ ∂μ) =
        (∫ w₁, g₀ z₁ z₂ * g₀ w₁ z₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁] ∂μ) +
        (∫ w₁, ∫ x₂, K x₂ z₂ * (d₁ z₁ x₂ z₂ * d₁ w₁ x₂ z₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁]) ∂μ ∂μ) := fun z₁ hz₁ => by
      rw [integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun w₁ hw₁ => hinner_split z₁ hz₁ w₁ hw₁)]
      exact integral_add
        (qLaw_integrable_of_continuousOn hl ((hc0.comp ((continuous_const (y := z₁)).prodMk continuous_id).continuousOn fun w₁ hw₁ => ⟨hz₁, hw₁⟩).congr fun _ _ => rfl))
        (qLaw_integrable_of_continuousOn hl ((hcr_int.comp ((continuous_const (y := z₁)).prodMk continuous_id).continuousOn fun w₁ hw₁ => ⟨hz₁, hw₁⟩).congr fun _ _ => rfl))
    rw [integral_congr_ae ((qLaw_ae_mem_Icc hl).mono hstep_z1),
      integral_add (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hc0))
        (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hcr_int))]
  have hc_g1_out : ContinuousOn (fun p : ℝ × ℝ =>
      K p.1 p.2 * ∫ z₁, ∫ w₁, g₁ z₁ p.1 * g₁ w₁ p.1 * nativeQCumulantDensity hl ![z, z₁, p.2, w₁] ∂μ ∂μ) (I ×ˢ I) := by
    have h4 : ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
        g₁ q.1.2 q.1.1.1 * g₁ q.2 q.1.1.1 * nativeQCumulantDensity hl ![z, q.1.2, q.1.1.2, q.2]) (((I ×ˢ I) ×ˢ I) ×ˢ I) := by
      have hm : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => (![z, q.1.2, q.1.1.2, q.2] : Fin 4 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
      exact ((hg₁_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.2, q.1.1.1)).continuousOn fun q hq => ⟨hq.1.2, hq.1.1.1⟩).mul
        (hg₁_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.2, q.1.1.1)).continuousOn fun q hq => ⟨hq.2, hq.1.1.1⟩)).mul
        ((hK4_c.comp hm.continuousOn fun q hq i _ => by fin_cases i; exact hz; exact hq.1.2; exact hq.1.1.2; exact hq.2).congr fun _ _ => rfl)
    exact hK_c.mul (qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc)
      (qLaw_integral_continuousOn hl ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc) h4))
  have hc_d1_out : ContinuousOn (fun p : ℝ × ℝ =>
      K p.1 p.2 * ∫ z₁, ∫ w₁, d₁ z₁ p.1 p.2 * d₁ w₁ p.1 p.2 * nativeQCumulantDensity hl ![z, z₁, p.2, w₁] ∂μ ∂μ) (I ×ˢ I) := by
    have h4 : ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
        d₁ q.1.2 q.1.1.1 q.1.1.2 * d₁ q.2 q.1.1.1 q.1.1.2 * nativeQCumulantDensity hl ![z, q.1.2, q.1.1.2, q.2]) (((I ×ˢ I) ×ˢ I) ×ˢ I) := by
      have hm : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => (![z, q.1.2, q.1.1.2, q.2] : Fin 4 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
      exact (((hg₁_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.2, q.1.1.1)).continuousOn fun q hq => ⟨hq.1.2, hq.1.1.1⟩).sub
        (hg₀_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.2, q.1.1.2)).continuousOn fun q hq => ⟨hq.1.2, hq.1.1.2⟩)).mul
        ((hg₁_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.2, q.1.1.1)).continuousOn fun q hq => ⟨hq.2, hq.1.1.1⟩).sub
          (hg₀_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.2, q.1.1.2)).continuousOn fun q hq => ⟨hq.2, hq.1.1.2⟩))).mul
        ((hK4_c.comp hm.continuousOn fun q hq i _ => by fin_cases i; exact hz; exact hq.1.2; exact hq.1.1.2; exact hq.2).congr fun _ _ => rfl)
    exact hK_c.mul (qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc)
      (qLaw_integral_continuousOn hl ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc) h4))
  have hc_g0_3 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => g₀ q.1.2 q.1.1 * g₀ q.2 q.1.1 * nativeQCumulantDensity hl ![z, q.1.2, q.1.1, q.2]) ((I ×ˢ I) ×ˢ I) := by
    have hm : Continuous (fun q : (ℝ × ℝ) × ℝ => (![z, q.1.2, q.1.1, q.2] : Fin 4 → ℝ)) :=
      continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
    exact ((hg₀_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.1.1)).continuousOn fun q hq => ⟨hq.1.2, hq.1.1⟩).mul
      (hg₀_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.1)).continuousOn fun q hq => ⟨hq.2, hq.1.1⟩)).mul
      ((hK4_c.comp hm.continuousOn fun q hq i _ => by fin_cases i; exact hz; exact hq.1.2; exact hq.1.1; exact hq.2).congr fun _ _ => rfl)
  rw [qLaw_integral_swap hl hc_g1_out, integral_congr_ae ((qLaw_ae_mem_Icc hl).mono hsplit),
    integral_add
      (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc (qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) hc_g0_3)))
      (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc
        (hc_d1_out.comp (continuous_snd.prodMk continuous_fst).continuousOn fun p hp => ⟨hp.2, hp.1⟩)))]
  congr 1
  · exact qLaw_integral_swap hl (qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) hc_g0_3)
  · exact (qLaw_integral_swap hl hc_d1_out).symm

private theorem mehler_A2_orth {lam θ t : ℝ} (hl : 0 < lam) (hθ_pos : 0 < θ)
    (ht : t ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    {K g g₂ g₀ : ℝ → ℝ → ℝ}
    (hK_c : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hK_int1_left : ∀ v ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam), (∫ u, K u v ∂qLaw hl) = 1)
    (hpt : ∀ x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      ∀ x₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      ∀ y₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      markovKernelSubset hl ({0, 1, 3} : Finset (Fin 4)) θ (nativeQCumulantDensity hl) ![x₁, x₂, t, y₂] =
        ∫ z₁, ∫ z₂, ∫ w₂, nativeQCumulantDensity hl ![z₁, z₂, t, w₂] * K x₁ z₁ * K x₂ z₂ * K y₂ w₂ ∂qLaw hl ∂qLaw hl ∂qLaw hl)
    (hg_c : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hg₂_c : ContinuousOn (fun p : ℝ × ℝ => g₂ p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hg₀_c : ContinuousOn (fun p : ℝ × ℝ => g₀ p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hg₂_eq : ∀ x₁ z₂, g₂ x₁ z₂ = ∫ x₂, g x₁ x₂ * K x₂ z₂ ∂qLaw hl)
    (hg₀_eq2 : ∀ z₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      ∀ z₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      g₀ z₁ z₂ = ∫ x₁, g₂ x₁ z₂ * K x₁ z₁ ∂qLaw hl) :
    (∫ x₁, ∫ x₂, ∫ y₂, g x₁ x₂ * g x₁ y₂ *
        markovKernelSubset hl {0, 1, 3} θ (nativeQCumulantDensity hl) ![x₁, x₂, t, y₂] ∂qLaw hl ∂qLaw hl ∂qLaw hl) =
      (∫ z₁, ∫ z₂, ∫ w₂, g₀ z₁ z₂ * g₀ z₁ w₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂] ∂qLaw hl ∂qLaw hl ∂qLaw hl) +
      ∫ x₁, ∫ z₁, K x₁ z₁ * (∫ z₂, ∫ w₂, (g₂ x₁ z₂ - g₀ z₁ z₂) * (g₂ x₁ w₂ - g₀ z₁ w₂) *
        nativeQCumulantDensity hl ![z₁, z₂, t, w₂] ∂qLaw hl ∂qLaw hl) ∂qLaw hl ∂qLaw hl := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  let d₂ (x₁ z₁ z₂ : ℝ) : ℝ := g₂ x₁ z₂ - g₀ z₁ z₂
  have hK4_c := (nativeQCumulant_chebRep hl 4).continuousOn_Icc hl (chebR_gt_one hl)
  have hA2_g2 : (∫ x₁, ∫ x₂, ∫ y₂, g x₁ x₂ * g x₁ y₂ *
        markovKernelSubset hl {0, 1, 3} θ (nativeQCumulantDensity hl) ![x₁, x₂, t, y₂] ∂μ ∂μ ∂μ) =
      ∫ x₁, ∫ z₁, K x₁ z₁ * (∫ z₂, ∫ w₂, g₂ x₁ z₂ * g₂ x₁ w₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂] ∂μ ∂μ) ∂μ ∂μ := by
    have h6c : ContinuousOn (fun xs : Fin 6 → ℝ =>
        g (xs 0) (xs 1) * g (xs 0) (xs 2) * nativeQCumulantDensity hl ![xs 3, xs 4, t, xs 5] *
          K (xs 0) (xs 3) * K (xs 1) (xs 4) * K (xs 2) (xs 5)) (Set.pi Set.univ fun _ : Fin 6 => I) := by
      let S6 := Set.pi Set.univ fun _ : Fin 6 => I
      have hm : Continuous (fun xs : Fin 6 → ℝ => (![xs 3, xs 4, t, xs 5] : Fin 4 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
      exact (((((hg_c.comp ((by fun_prop : Continuous fun xs : Fin 6 → ℝ => (xs 0, xs 1)).continuousOn (s := S6)) fun xs hxs => ⟨hxs 0 (Set.mem_univ _), hxs 1 (Set.mem_univ _)⟩).mul
        (hg_c.comp ((by fun_prop : Continuous fun xs : Fin 6 → ℝ => (xs 0, xs 2)).continuousOn (s := S6)) fun xs hxs => ⟨hxs 0 (Set.mem_univ _), hxs 2 (Set.mem_univ _)⟩)).mul
        ((hK4_c.comp (hm.continuousOn (s := S6)) fun xs hxs i _ => by
          fin_cases i; exact hxs 3 (Set.mem_univ _); exact hxs 4 (Set.mem_univ _); exact ht; exact hxs 5 (Set.mem_univ _)).congr fun _ _ => rfl)).mul
        (hK_c.comp ((by fun_prop : Continuous fun xs : Fin 6 → ℝ => (xs 0, xs 3)).continuousOn (s := S6)) fun xs hxs => ⟨hxs 0 (Set.mem_univ _), hxs 3 (Set.mem_univ _)⟩)).mul
        (hK_c.comp ((by fun_prop : Continuous fun xs : Fin 6 → ℝ => (xs 1, xs 4)).continuousOn (s := S6)) fun xs hxs => ⟨hxs 1 (Set.mem_univ _), hxs 4 (Set.mem_univ _)⟩)).mul
        (hK_c.comp ((by fun_prop : Continuous fun xs : Fin 6 → ℝ => (xs 2, xs 5)).continuousOn (s := S6)) fun xs hxs => ⟨hxs 2 (Set.mem_univ _), hxs 5 (Set.mem_univ _)⟩)
    have hlhs_6 : (∫ x₁, ∫ x₂, ∫ y₂, g x₁ x₂ * g x₁ y₂ *
          markovKernelSubset hl {0, 1, 3} θ (nativeQCumulantDensity hl) ![x₁, x₂, t, y₂] ∂μ ∂μ ∂μ) =
        ∫ xs : Fin 6 → ℝ, g (xs 0) (xs 1) * g (xs 0) (xs 2) * nativeQCumulantDensity hl ![xs 3, xs 4, t, xs 5] *
          K (xs 0) (xs 3) * K (xs 1) (xs 4) * K (xs 2) (xs 5) ∂(Measure.pi fun _ : Fin 6 => μ) := by
      rw [pi_integral_fin6_curried hl (f := fun x₁ x₂ y₂ z₁ z₂ w₂ =>
        g x₁ x₂ * g x₁ y₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂] * K x₁ z₁ * K x₂ z₂ * K y₂ w₂) h6c]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₁ hx₁ => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₂ hx₂ => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun y₂ hy₂ => ?_)
      dsimp only
      rw [hpt x₁ hx₁ x₂ hx₂ y₂ hy₂, ← integral_const_mul]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun z₁ _ => ?_)
      dsimp only; rw [← integral_const_mul]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun z₂ _ => ?_)
      dsimp only; rw [← integral_const_mul]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun w₂ _ => by dsimp only; ring)
    let σ : Equiv.Perm (Fin 6) := ⟨![0, 4, 5, 1, 2, 3], ![0, 3, 4, 5, 1, 2], by decide, by decide⟩
    have h6c' : ContinuousOn (fun xs : Fin 6 → ℝ =>
        g (xs 0) (xs 4) * g (xs 0) (xs 5) * nativeQCumulantDensity hl ![xs 1, xs 2, t, xs 3] *
          K (xs 0) (xs 1) * K (xs 4) (xs 2) * K (xs 5) (xs 3)) (Set.pi Set.univ fun _ : Fin 6 => I) :=
      (h6c.comp ((continuous_pi fun i => continuous_apply (σ i)).continuousOn (s := Set.pi Set.univ fun _ : Fin 6 => I))
        fun xs hxs i _ => hxs (σ i) (Set.mem_univ _)).congr fun _ _ => rfl
    rw [hlhs_6, ← qLaw_pi_perm_eq hl σ]
    have hperm_eq : (∫ xs : Fin 6 → ℝ,
          g ((xs ∘ σ) 0) ((xs ∘ σ) 1) * g ((xs ∘ σ) 0) ((xs ∘ σ) 2) *
            nativeQCumulantDensity hl ![(xs ∘ σ) 3, (xs ∘ σ) 4, t, (xs ∘ σ) 5] *
            K ((xs ∘ σ) 0) ((xs ∘ σ) 3) * K ((xs ∘ σ) 1) ((xs ∘ σ) 4) * K ((xs ∘ σ) 2) ((xs ∘ σ) 5) ∂(Measure.pi fun _ : Fin 6 => μ)) =
        ∫ xs : Fin 6 → ℝ, g (xs 0) (xs 4) * g (xs 0) (xs 5) * nativeQCumulantDensity hl ![xs 1, xs 2, t, xs 3] *
          K (xs 0) (xs 1) * K (xs 4) (xs 2) * K (xs 5) (xs 3) ∂(Measure.pi fun _ : Fin 6 => μ) := rfl
    rw [hperm_eq,
      pi_integral_fin6_curried hl (f := fun x₁ z₁ z₂ w₂ x₂ y₂ =>
        g x₁ x₂ * g x₁ y₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂] * K x₁ z₁ * K x₂ z₂ * K y₂ w₂) h6c']
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₁ _ => ?_)
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun z₁ _ => ?_)
    dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun z₂ _ => ?_)
    dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun w₂ _ => ?_)
    have hfac : (∫ x₂, ∫ y₂, g x₁ x₂ * g x₁ y₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂] *
          K x₁ z₁ * K x₂ z₂ * K y₂ w₂ ∂μ ∂μ) =
        K x₁ z₁ * (g₂ x₁ z₂ * g₂ x₁ w₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂]) := by
      have h1 : ∀ x₂, (∫ y₂, g x₁ x₂ * g x₁ y₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂] *
            K x₁ z₁ * K x₂ z₂ * K y₂ w₂ ∂μ) =
          (K x₁ z₁ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂] * g₂ x₁ w₂) * (g x₁ x₂ * K x₂ z₂) := fun x₂ => by
        rw [show (fun y₂ => g x₁ x₂ * g x₁ y₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂] *
            K x₁ z₁ * K x₂ z₂ * K y₂ w₂) =
            fun y₂ => (K x₁ z₁ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂] * (g x₁ x₂ * K x₂ z₂)) * (g x₁ y₂ * K y₂ w₂) by
          funext y₂; ring, integral_const_mul, ← hg₂_eq]
        ring
      simp_rw [h1, integral_const_mul]
      dsimp only [μ]; rw [← hg₂_eq]; ring
    exact hfac
  rw [hA2_g2]
  have hsplit : ∀ z₁ ∈ I,
      (∫ x₁, K x₁ z₁ * (∫ z₂, ∫ w₂, g₂ x₁ z₂ * g₂ x₁ w₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂] ∂μ ∂μ) ∂μ) =
      (∫ z₂, ∫ w₂, g₀ z₁ z₂ * g₀ z₁ w₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂] ∂μ ∂μ) +
      (∫ x₁, K x₁ z₁ * (∫ z₂, ∫ w₂, d₂ x₁ z₁ z₂ * d₂ x₁ z₁ w₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂] ∂μ ∂μ) ∂μ) := fun z₁ hz₁ => by
    have hzero_x1 : ∀ z₂ ∈ I, ∀ w₂ ∈ I,
        (∫ x₁, K x₁ z₁ * (g₂ x₁ z₂ * g₂ x₁ w₂) ∂μ) =
          g₀ z₁ z₂ * g₀ z₁ w₂ + ∫ x₁, K x₁ z₁ * (d₂ x₁ z₁ z₂ * d₂ x₁ z₁ w₂) ∂μ := fun z₂ hz₂ w₂ hw₂ => by
      have hexp : (fun x₁ => K x₁ z₁ * (d₂ x₁ z₁ z₂ * d₂ x₁ z₁ w₂)) =
          fun x₁ => K x₁ z₁ * (g₂ x₁ z₂ * g₂ x₁ w₂) +
            ((-g₀ z₁ w₂) * (g₂ x₁ z₂ * K x₁ z₁) + ((-g₀ z₁ z₂) * (g₂ x₁ w₂ * K x₁ z₁) + (g₀ z₁ z₂ * g₀ z₁ w₂) * K x₁ z₁)) := by
        funext x₁; dsimp only [d₂]; ring
      have hc1 : ContinuousOn (fun x₁ => K x₁ z₁ * (g₂ x₁ z₂ * g₂ x₁ w₂)) I :=
        (hK_c.comp (continuous_id.prodMk (continuous_const (y := z₁))).continuousOn fun x₁ hx₁ => ⟨hx₁, hz₁⟩).mul
          ((hg₂_c.comp (continuous_id.prodMk (continuous_const (y := z₂))).continuousOn fun x₁ hx₁ => ⟨hx₁, hz₂⟩).mul
            (hg₂_c.comp (continuous_id.prodMk (continuous_const (y := w₂))).continuousOn fun x₁ hx₁ => ⟨hx₁, hw₂⟩))
      have hc2 : ContinuousOn (fun x₁ => (-g₀ z₁ w₂) * (g₂ x₁ z₂ * K x₁ z₁)) I :=
        continuousOn_const.mul ((hg₂_c.comp (continuous_id.prodMk (continuous_const (y := z₂))).continuousOn fun x₁ hx₁ => ⟨hx₁, hz₂⟩).mul
          (hK_c.comp (continuous_id.prodMk (continuous_const (y := z₁))).continuousOn fun x₁ hx₁ => ⟨hx₁, hz₁⟩))
      have hc3 : ContinuousOn (fun x₁ => (-g₀ z₁ z₂) * (g₂ x₁ w₂ * K x₁ z₁)) I :=
        continuousOn_const.mul ((hg₂_c.comp (continuous_id.prodMk (continuous_const (y := w₂))).continuousOn fun x₁ hx₁ => ⟨hx₁, hw₂⟩).mul
          (hK_c.comp (continuous_id.prodMk (continuous_const (y := z₁))).continuousOn fun x₁ hx₁ => ⟨hx₁, hz₁⟩))
      have hc4 : ContinuousOn (fun x₁ => (g₀ z₁ z₂ * g₀ z₁ w₂) * K x₁ z₁) I :=
        continuousOn_const.mul (hK_c.comp (continuous_id.prodMk (continuous_const (y := z₁))).continuousOn fun x₁ hx₁ => ⟨hx₁, hz₁⟩)
      rw [hexp, integral_add4 (qLaw_integrable_of_continuousOn hl hc1)
          (qLaw_integrable_of_continuousOn hl hc2) (qLaw_integrable_of_continuousOn hl hc3)
          (qLaw_integrable_of_continuousOn hl hc4),
        integral_const_mul, integral_const_mul, integral_const_mul,
        ← hg₀_eq2 z₁ hz₁ z₂ hz₂, ← hg₀_eq2 z₁ hz₁ w₂ hw₂, hK_int1_left z₁ hz₁]
      ring
    have hc_l : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => K q.1.1 z₁ * (g₂ q.1.1 q.1.2 * g₂ q.1.1 q.2 * nativeQCumulantDensity hl ![z₁, q.1.2, t, q.2])) ((I ×ˢ I) ×ˢ I) := by
      have hm : Continuous (fun q : (ℝ × ℝ) × ℝ => (![z₁, q.1.2, t, q.2] : Fin 4 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
      exact (hK_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, z₁)).continuousOn fun q hq => ⟨hq.1.1, hz₁⟩).mul
        (((hg₂_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2)).continuousOn fun q hq => ⟨hq.1.1, hq.1.2⟩).mul
          (hg₂_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)).continuousOn fun q hq => ⟨hq.1.1, hq.2⟩)).mul
          ((hK4_c.comp hm.continuousOn fun q hq i _ => by fin_cases i; exact hz₁; exact hq.1.2; exact ht; exact hq.2).congr fun _ _ => rfl))
    have hc_r : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => K q.1.1 z₁ * (d₂ q.1.1 z₁ q.1.2 * d₂ q.1.1 z₁ q.2 * nativeQCumulantDensity hl ![z₁, q.1.2, t, q.2])) ((I ×ˢ I) ×ˢ I) := by
      have hm : Continuous (fun q : (ℝ × ℝ) × ℝ => (![z₁, q.1.2, t, q.2] : Fin 4 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
      exact (hK_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, z₁)).continuousOn fun q hq => ⟨hq.1.1, hz₁⟩).mul
        ((((hg₂_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2)).continuousOn fun q hq => ⟨hq.1.1, hq.1.2⟩).sub
          (hg₀_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (z₁, q.1.2)).continuousOn fun q hq => ⟨hz₁, hq.1.2⟩)).mul
          ((hg₂_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)).continuousOn fun q hq => ⟨hq.1.1, hq.2⟩).sub
            (hg₀_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (z₁, q.2)).continuousOn fun q hq => ⟨hz₁, hq.2⟩))).mul
          ((hK4_c.comp hm.continuousOn fun q hq i _ => by fin_cases i; exact hz₁; exact hq.1.2; exact ht; exact hq.2).congr fun _ _ => rfl))
    have hswap3 : ∀ (f3 : ℝ → ℝ → ℝ → ℝ),
        ContinuousOn (fun q : (ℝ × ℝ) × ℝ => f3 q.1.1 q.1.2 q.2) ((I ×ˢ I) ×ˢ I) →
        (∫ x₁, ∫ z₂, ∫ w₂, f3 x₁ z₂ w₂ ∂μ ∂μ ∂μ) = ∫ z₂, ∫ w₂, ∫ x₁, f3 x₁ z₂ w₂ ∂μ ∂μ ∂μ := fun f3 hf3 => by
      rw [qLaw_integral_swap hl (qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) hf3)]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun z₂ hz₂ => ?_)
      exact qLaw_integral_swap hl (hf3.comp (by fun_prop : Continuous fun p : ℝ × ℝ => ((p.1, z₂), p.2)).continuousOn
        fun p hp => ⟨⟨hp.1, hz₂⟩, hp.2⟩)
    simp_rw [← integral_const_mul]
    rw [hswap3 (fun x₁ z₂ w₂ => K x₁ z₁ * (g₂ x₁ z₂ * g₂ x₁ w₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂])) hc_l,
      hswap3 (fun x₁ z₂ w₂ => K x₁ z₁ * (d₂ x₁ z₁ z₂ * d₂ x₁ z₁ w₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂])) hc_r]
    have hinner_split : ∀ z₂ ∈ I, ∀ w₂ ∈ I,
        (∫ x₁, K x₁ z₁ * (g₂ x₁ z₂ * g₂ x₁ w₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂]) ∂μ) =
        g₀ z₁ z₂ * g₀ z₁ w₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂] +
        (∫ x₁, K x₁ z₁ * (d₂ x₁ z₁ z₂ * d₂ x₁ z₁ w₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂]) ∂μ) := fun z₂ hz₂ w₂ hw₂ => by
      have h1 : (∫ x₁, K x₁ z₁ * (g₂ x₁ z₂ * g₂ x₁ w₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂]) ∂μ) =
          (∫ x₁, K x₁ z₁ * (g₂ x₁ z₂ * g₂ x₁ w₂) ∂μ) * nativeQCumulantDensity hl ![z₁, z₂, t, w₂] := by
        rw [← integral_mul_const]; congr 1; funext x₁; ring
      have h2 : (∫ x₁, K x₁ z₁ * (d₂ x₁ z₁ z₂ * d₂ x₁ z₁ w₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂]) ∂μ) =
          (∫ x₁, K x₁ z₁ * (d₂ x₁ z₁ z₂ * d₂ x₁ z₁ w₂) ∂μ) * nativeQCumulantDensity hl ![z₁, z₂, t, w₂] := by
        rw [← integral_mul_const]; congr 1; funext x₁; ring
      rw [h1, h2, hzero_x1 z₂ hz₂ w₂ hw₂]; ring
    have hc0 : ContinuousOn (fun p : ℝ × ℝ => g₀ z₁ p.1 * g₀ z₁ p.2 * nativeQCumulantDensity hl ![z₁, p.1, t, p.2]) (I ×ˢ I) := by
      have hm : Continuous (fun p : ℝ × ℝ => (![z₁, p.1, t, p.2] : Fin 4 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
      exact ((hg₀_c.comp ((continuous_const (y := z₁)).prodMk continuous_fst).continuousOn fun p hp => ⟨hz₁, hp.1⟩).mul
        (hg₀_c.comp ((continuous_const (y := z₁)).prodMk continuous_snd).continuousOn fun p hp => ⟨hz₁, hp.2⟩)).mul
        ((hK4_c.comp hm.continuousOn fun p hp i _ => by fin_cases i; exact hz₁; exact hp.1; exact ht; exact hp.2).congr fun _ _ => rfl)
    have hcr_int : ContinuousOn (fun p : ℝ × ℝ => ∫ x₁, K x₁ z₁ * (d₂ x₁ z₁ p.1 * d₂ x₁ z₁ p.2 * nativeQCumulantDensity hl ![z₁, p.1, t, p.2]) ∂μ) (I ×ˢ I) :=
      qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc)
        (hc_r.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => ((q.2, q.1.1), q.1.2)).continuousOn fun q hq => ⟨⟨hq.2, hq.1.1⟩, hq.1.2⟩)
    have hstep_z2 : ∀ z₂ ∈ I,
        (∫ w₂, ∫ x₁, K x₁ z₁ * (g₂ x₁ z₂ * g₂ x₁ w₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂]) ∂μ ∂μ) =
        (∫ w₂, g₀ z₁ z₂ * g₀ z₁ w₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂] ∂μ) +
        (∫ w₂, ∫ x₁, K x₁ z₁ * (d₂ x₁ z₁ z₂ * d₂ x₁ z₁ w₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂]) ∂μ ∂μ) := fun z₂ hz₂ => by
      rw [integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun w₂ hw₂ => hinner_split z₂ hz₂ w₂ hw₂)]
      exact integral_add
        (qLaw_integrable_of_continuousOn hl ((hc0.comp ((continuous_const (y := z₂)).prodMk continuous_id).continuousOn fun w₂ hw₂ => ⟨hz₂, hw₂⟩).congr fun _ _ => rfl))
        (qLaw_integrable_of_continuousOn hl ((hcr_int.comp ((continuous_const (y := z₂)).prodMk continuous_id).continuousOn fun w₂ hw₂ => ⟨hz₂, hw₂⟩).congr fun _ _ => rfl))
    rw [integral_congr_ae ((qLaw_ae_mem_Icc hl).mono hstep_z2),
      integral_add (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hc0))
        (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hcr_int))]
  have hc_g2_out : ContinuousOn (fun p : ℝ × ℝ =>
      K p.1 p.2 * ∫ z₂, ∫ w₂, g₂ p.1 z₂ * g₂ p.1 w₂ * nativeQCumulantDensity hl ![p.2, z₂, t, w₂] ∂μ ∂μ) (I ×ˢ I) := by
    have h4 : ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
        g₂ q.1.1.1 q.1.2 * g₂ q.1.1.1 q.2 * nativeQCumulantDensity hl ![q.1.1.2, q.1.2, t, q.2]) (((I ×ˢ I) ×ˢ I) ×ˢ I) := by
      have hm : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => (![q.1.1.2, q.1.2, t, q.2] : Fin 4 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
      exact ((hg₂_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.1.1, q.1.2)).continuousOn fun q hq => ⟨hq.1.1.1, hq.1.2⟩).mul
        (hg₂_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.1.1, q.2)).continuousOn fun q hq => ⟨hq.1.1.1, hq.2⟩)).mul
        ((hK4_c.comp hm.continuousOn fun q hq i _ => by fin_cases i; exact hq.1.1.2; exact hq.1.2; exact ht; exact hq.2).congr fun _ _ => rfl)
    exact hK_c.mul (qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc)
      (qLaw_integral_continuousOn hl ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc) h4))
  have hc_d2_out : ContinuousOn (fun p : ℝ × ℝ =>
      K p.1 p.2 * ∫ z₂, ∫ w₂, d₂ p.1 p.2 z₂ * d₂ p.1 p.2 w₂ * nativeQCumulantDensity hl ![p.2, z₂, t, w₂] ∂μ ∂μ) (I ×ˢ I) := by
    have h4 : ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
        d₂ q.1.1.1 q.1.1.2 q.1.2 * d₂ q.1.1.1 q.1.1.2 q.2 * nativeQCumulantDensity hl ![q.1.1.2, q.1.2, t, q.2]) (((I ×ˢ I) ×ˢ I) ×ˢ I) := by
      have hm : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => (![q.1.1.2, q.1.2, t, q.2] : Fin 4 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
      exact (((hg₂_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.1.1, q.1.2)).continuousOn fun q hq => ⟨hq.1.1.1, hq.1.2⟩).sub
        (hg₀_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.1.2, q.1.2)).continuousOn fun q hq => ⟨hq.1.1.2, hq.1.2⟩)).mul
        ((hg₂_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.1.1, q.2)).continuousOn fun q hq => ⟨hq.1.1.1, hq.2⟩).sub
          (hg₀_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.1.2, q.2)).continuousOn fun q hq => ⟨hq.1.1.2, hq.2⟩))).mul
        ((hK4_c.comp hm.continuousOn fun q hq i _ => by fin_cases i; exact hq.1.1.2; exact hq.1.2; exact ht; exact hq.2).congr fun _ _ => rfl)
    exact hK_c.mul (qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc)
      (qLaw_integral_continuousOn hl ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc) h4))
  have hc_g0_3 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => g₀ q.1.1 q.1.2 * g₀ q.1.1 q.2 * nativeQCumulantDensity hl ![q.1.1, q.1.2, t, q.2]) ((I ×ˢ I) ×ˢ I) := by
    have hm : Continuous (fun q : (ℝ × ℝ) × ℝ => (![q.1.1, q.1.2, t, q.2] : Fin 4 → ℝ)) :=
      continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
    exact ((hg₀_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2)).continuousOn fun q hq => ⟨hq.1.1, hq.1.2⟩).mul
      (hg₀_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)).continuousOn fun q hq => ⟨hq.1.1, hq.2⟩)).mul
      ((hK4_c.comp hm.continuousOn fun q hq i _ => by fin_cases i; exact hq.1.1; exact hq.1.2; exact ht; exact hq.2).congr fun _ _ => rfl)
  rw [qLaw_integral_swap hl hc_g2_out, integral_congr_ae ((qLaw_ae_mem_Icc hl).mono hsplit),
    integral_add
      (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc (qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) hc_g0_3)))
      (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc
        (hc_d2_out.comp (continuous_snd.prodMk continuous_fst).continuousOn fun p hp => ⟨hp.2, hp.1⟩)))]
  congr 1
  exact (qLaw_integral_swap hl hc_d2_out).symm

private theorem mehler_B_orth {lam θ z t : ℝ} (hl : 0 < lam) (hθ_pos : 0 < θ)
    (hz : z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (ht : t ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    {K g g₀ : ℝ → ℝ → ℝ}
    (hK_c : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hpt : ∀ x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      ∀ x₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      ∀ y₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      ∀ y₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      markovKernelSubset hl ({1, 2, 4, 5} : Finset (Fin 6)) θ (nativeOmegaRaw hl) ![z, x₁, x₂, t, y₁, y₂] =
        ∫ z₁, ∫ z₂, ∫ w₁, ∫ w₂, nativeOmegaRaw hl ![z, z₁, z₂, t, w₁, w₂] *
          K x₁ z₁ * K x₂ z₂ * K y₁ w₁ * K y₂ w₂ ∂qLaw hl ∂qLaw hl ∂qLaw hl ∂qLaw hl)
    (hg_c : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hg₀_c : ContinuousOn (fun p : ℝ × ℝ => g₀ p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hg₀_eq : ∀ z₁ z₂, g₀ z₁ z₂ = ∫ x₁, ∫ x₂, g x₁ x₂ * K x₁ z₁ * K x₂ z₂ ∂qLaw hl ∂qLaw hl) :
    (∫ x₁, ∫ x₂, ∫ y₁, ∫ y₂, g x₁ x₂ * g y₁ y₂ *
        markovKernelSubset hl {1, 2, 4, 5} θ (nativeOmegaRaw hl) ![z, x₁, x₂, t, y₁, y₂] ∂qLaw hl ∂qLaw hl ∂qLaw hl ∂qLaw hl) =
      ∫ z₁, ∫ z₂, ∫ w₁, ∫ w₂, g₀ z₁ z₂ * g₀ w₁ w₂ * nativeOmegaRaw hl ![z, z₁, z₂, t, w₁, w₂] ∂qLaw hl ∂qLaw hl ∂qLaw hl ∂qLaw hl := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  have hOm_c := (nativeOmegaRaw_chebRep hl).continuousOn_Icc hl (chebR_gt_one hl)
  let μ4 : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 => μ
  haveI : IsProbabilityMeasure μ4 := inferInstance
  let Φ (xs zs : Fin 4 → ℝ) : ℝ :=
    g (xs 0) (xs 1) * g (xs 2) (xs 3) * nativeOmegaRaw hl ![z, zs 0, zs 1, t, zs 2, zs 3] *
      K (xs 0) (zs 0) * K (xs 1) (zs 1) * K (xs 2) (zs 2) * K (xs 3) (zs 3)
  have hΦ_int : Integrable (Function.uncurry Φ) (μ4.prod μ4) := by
    let S4 := Set.pi Set.univ fun _ : Fin 4 => I
    have hc : ContinuousOn (Function.uncurry Φ) (S4 ×ˢ S4) := by
      have hm : Continuous (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (![z, p.2 0, p.2 1, t, p.2 2, p.2 3] : Fin 6 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
      exact ((((((hg_c.comp (by fun_prop : Continuous fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (p.1 0, p.1 1)).continuousOn
            fun p hp => ⟨hp.1 0 (Set.mem_univ _), hp.1 1 (Set.mem_univ _)⟩).mul
        (hg_c.comp (by fun_prop : Continuous fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (p.1 2, p.1 3)).continuousOn
            fun p hp => ⟨hp.1 2 (Set.mem_univ _), hp.1 3 (Set.mem_univ _)⟩)).mul
        ((hOm_c.comp hm.continuousOn fun p hp i _ => by
            fin_cases i; exact hz; exact hp.2 0 (Set.mem_univ _); exact hp.2 1 (Set.mem_univ _); exact ht;
            exact hp.2 2 (Set.mem_univ _); exact hp.2 3 (Set.mem_univ _)).congr fun _ _ => rfl)).mul
        (hK_c.comp (by fun_prop : Continuous fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (p.1 0, p.2 0)).continuousOn
            fun p hp => ⟨hp.1 0 (Set.mem_univ _), hp.2 0 (Set.mem_univ _)⟩)).mul
        (hK_c.comp (by fun_prop : Continuous fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (p.1 1, p.2 1)).continuousOn
            fun p hp => ⟨hp.1 1 (Set.mem_univ _), hp.2 1 (Set.mem_univ _)⟩)).mul
        (hK_c.comp (by fun_prop : Continuous fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (p.1 2, p.2 2)).continuousOn
            fun p hp => ⟨hp.1 2 (Set.mem_univ _), hp.2 2 (Set.mem_univ _)⟩)).mul
        (hK_c.comp (by fun_prop : Continuous fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (p.1 3, p.2 3)).continuousOn
            fun p hp => ⟨hp.1 3 (Set.mem_univ _), hp.2 3 (Set.mem_univ _)⟩)
    have hcomp : IsCompact (S4 ×ˢ S4) :=
      (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc).prod (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc)
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hc
    have hae : ∀ᵐ p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ∂(μ4.prod μ4), p ∈ S4 ×ˢ S4 := by
      have h1 := (Measure.quasiMeasurePreserving_fst (μ := μ4) (ν := μ4)).ae (qLaw_pi_ae_mem_Icc hl 4)
      have h2 := (Measure.quasiMeasurePreserving_snd (μ := μ4) (ν := μ4)).ae (qLaw_pi_ae_mem_Icc hl 4)
      filter_upwards [h1, h2] with p hp1 hp2
      exact ⟨fun i _ => hp1 i, fun i _ => hp2 i⟩
    have hmeas : AEStronglyMeasurable (Function.uncurry Φ) (μ4.prod μ4) := by
      rw [← Measure.restrict_eq_self_of_ae_mem hae]
      exact hc.aestronglyMeasurable ((MeasurableSet.univ_pi fun _ => measurableSet_Icc).prod
        (MeasurableSet.univ_pi fun _ => measurableSet_Icc))
    exact Integrable.of_bound hmeas (max M 0) (hae.mono fun p hp => (hM p hp).trans (le_max_left _ _))
  have hlhs_eq : (∫ x₁, ∫ x₂, ∫ y₁, ∫ y₂, g x₁ x₂ * g y₁ y₂ *
        markovKernelSubset hl {1, 2, 4, 5} θ (nativeOmegaRaw hl) ![z, x₁, x₂, t, y₁, y₂] ∂μ ∂μ ∂μ ∂μ) =
      ∫ xs, ∫ zs, Φ xs zs ∂μ4 ∂μ4 := by
    have hc_out : ContinuousOn (fun xs : Fin 4 → ℝ => ∫ zs, Φ xs zs ∂μ4) (Set.pi Set.univ fun _ : Fin 4 => I) := by
      let R₁ := (1 + chebR lam) / 2
      have hR₁ : 1 < R₁ := by dsimp only [R₁]; linarith [chebR_gt_one hl]
      have hRlt : R₁ < chebR lam := by dsimp only [R₁]; linarith [chebR_gt_one hl]
      obtain ⟨cOm_s, _⟩ := markovKernelSubset_chebRep hl ({1, 2, 4, 5} : Finset (Fin 6)) hR₁.le hRlt hθ_pos.le (nativeOmegaRaw_chebRep hl)
      have hmk_c := cOm_s.continuousOn_Icc hl hR₁
      have hm : Continuous (fun xs : Fin 4 → ℝ => (![z, xs 0, xs 1, t, xs 2, xs 3] : Fin 6 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
      let S4 := Set.pi Set.univ fun _ : Fin 4 => I
      have hc_target : ContinuousOn (fun xs : Fin 4 → ℝ =>
          g (xs 0) (xs 1) * g (xs 2) (xs 3) * markovKernelSubset hl {1, 2, 4, 5} θ (nativeOmegaRaw hl) ![z, xs 0, xs 1, t, xs 2, xs 3])
          S4 :=
        ((hg_c.comp ((by fun_prop : Continuous fun xs : Fin 4 → ℝ => (xs 0, xs 1)).continuousOn (s := S4)) fun xs hxs => ⟨hxs 0 (Set.mem_univ _), hxs 1 (Set.mem_univ _)⟩).mul
          (hg_c.comp ((by fun_prop : Continuous fun xs : Fin 4 → ℝ => (xs 2, xs 3)).continuousOn (s := S4)) fun xs hxs => ⟨hxs 2 (Set.mem_univ _), hxs 3 (Set.mem_univ _)⟩)).mul
          ((hmk_c.comp (hm.continuousOn (s := S4)) fun xs hxs i _ => by
            fin_cases i; exact hz; exact hxs 0 (Set.mem_univ _); exact hxs 1 (Set.mem_univ _); exact ht;
            exact hxs 2 (Set.mem_univ _); exact hxs 3 (Set.mem_univ _)).congr fun _ _ => rfl)
      refine hc_target.congr fun xs hxs => ?_
      have hxs' : ∀ i : Fin 4, xs i ∈ I := fun i => hxs i (Set.mem_univ _)
      have hc_z : ContinuousOn (fun zs : Fin 4 → ℝ => Φ xs zs) S4 := by
        have hm2 : Continuous (fun zs : Fin 4 → ℝ => (![z, zs 0, zs 1, t, zs 2, zs 3] : Fin 6 → ℝ)) :=
          continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
        exact ((((continuousOn_const.mul ((hOm_c.comp (hm2.continuousOn (s := S4)) fun zs hzs i _ => by
            fin_cases i; exact hz; exact hzs 0 (Set.mem_univ _); exact hzs 1 (Set.mem_univ _); exact ht;
            exact hzs 2 (Set.mem_univ _); exact hzs 3 (Set.mem_univ _)).congr fun _ _ => rfl)).mul
          (hK_c.comp (((continuous_const (y := xs 0)).prodMk (continuous_apply 0)).continuousOn (s := S4)) fun zs hzs => ⟨hxs' 0, hzs 0 (Set.mem_univ _)⟩)).mul
          (hK_c.comp (((continuous_const (y := xs 1)).prodMk (continuous_apply 1)).continuousOn (s := S4)) fun zs hzs => ⟨hxs' 1, hzs 1 (Set.mem_univ _)⟩)).mul
          (hK_c.comp (((continuous_const (y := xs 2)).prodMk (continuous_apply 2)).continuousOn (s := S4)) fun zs hzs => ⟨hxs' 2, hzs 2 (Set.mem_univ _)⟩)).mul
          (hK_c.comp (((continuous_const (y := xs 3)).prodMk (continuous_apply 3)).continuousOn (s := S4)) fun zs hzs => ⟨hxs' 3, hzs 3 (Set.mem_univ _)⟩)
      rw [pi_integral_fin4_curried hl (f := fun z₁ z₂ w₁ w₂ =>
          g (xs 0) (xs 1) * g (xs 2) (xs 3) * nativeOmegaRaw hl ![z, z₁, z₂, t, w₁, w₂] *
            K (xs 0) z₁ * K (xs 1) z₂ * K (xs 2) w₁ * K (xs 3) w₂) hc_z,
        hpt (xs 0) (hxs' 0) (xs 1) (hxs' 1) (xs 2) (hxs' 2) (xs 3) (hxs' 3)]
      rw [← integral_const_mul]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun z₁ _ => ?_)
      dsimp only; rw [← integral_const_mul]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun z₂ _ => ?_)
      dsimp only; rw [← integral_const_mul]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun w₁ _ => ?_)
      dsimp only; rw [← integral_const_mul]
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun w₂ _ => by dsimp only; ring)
    have hpi4 : (∫ xs : Fin 4 → ℝ, ∫ zs, Φ xs zs ∂μ4 ∂μ4) =
        ∫ x₁, ∫ x₂, ∫ y₁, ∫ y₂, ∫ zs, Φ ![x₁, x₂, y₁, y₂] zs ∂μ4 ∂μ ∂μ ∂μ ∂μ := by
      have hcongr : (fun xs : Fin 4 → ℝ => ∫ zs, Φ xs zs ∂μ4) =
          fun xs : Fin 4 → ℝ => ∫ zs, Φ ![xs 0, xs 1, xs 2, xs 3] zs ∂μ4 := by
        funext xs
        have hxs_eq : (![xs 0, xs 1, xs 2, xs 3] : Fin 4 → ℝ) = xs := by funext i; fin_cases i <;> rfl
        rw [hxs_eq]
      rw [hcongr]
      exact pi_integral_fin4_curried hl (f := fun x₁ x₂ y₁ y₂ => ∫ zs, Φ ![x₁, x₂, y₁, y₂] zs ∂μ4)
        (hcongr ▸ hc_out)
    rw [hpi4]
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₁ hx₁ => ?_)
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₂ hx₂ => ?_)
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun y₁ hy₁ => ?_)
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun y₂ hy₂ => ?_)
    dsimp only
    let S4 := Set.pi Set.univ fun _ : Fin 4 => I
    have hc_z : ContinuousOn (fun zs : Fin 4 → ℝ => Φ ![x₁, x₂, y₁, y₂] zs) S4 := by
      have hm2 : Continuous (fun zs : Fin 4 → ℝ => (![z, zs 0, zs 1, t, zs 2, zs 3] : Fin 6 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
      exact ((((continuousOn_const.mul ((hOm_c.comp (hm2.continuousOn (s := S4)) fun zs hzs i _ => by
          fin_cases i; exact hz; exact hzs 0 (Set.mem_univ _); exact hzs 1 (Set.mem_univ _); exact ht;
          exact hzs 2 (Set.mem_univ _); exact hzs 3 (Set.mem_univ _)).congr fun _ _ => rfl)).mul
        (hK_c.comp (((continuous_const (y := x₁)).prodMk (continuous_apply 0)).continuousOn (s := S4)) fun zs hzs => ⟨hx₁, hzs 0 (Set.mem_univ _)⟩)).mul
        (hK_c.comp (((continuous_const (y := x₂)).prodMk (continuous_apply 1)).continuousOn (s := S4)) fun zs hzs => ⟨hx₂, hzs 1 (Set.mem_univ _)⟩)).mul
        (hK_c.comp (((continuous_const (y := y₁)).prodMk (continuous_apply 2)).continuousOn (s := S4)) fun zs hzs => ⟨hy₁, hzs 2 (Set.mem_univ _)⟩)).mul
        (hK_c.comp (((continuous_const (y := y₂)).prodMk (continuous_apply 3)).continuousOn (s := S4)) fun zs hzs => ⟨hy₂, hzs 3 (Set.mem_univ _)⟩)
    simp only [Φ, μ4, μ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [pi_integral_fin4_curried hl (f := fun z₁ z₂ w₁ w₂ =>
        g x₁ x₂ * g y₁ y₂ * nativeOmegaRaw hl ![z, z₁, z₂, t, w₁, w₂] * K x₁ z₁ * K x₂ z₂ * K y₁ w₁ * K y₂ w₂) hc_z,
      hpt x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂, ← integral_const_mul]
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun z₁ _ => ?_)
    dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun z₂ _ => ?_)
    dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun w₁ _ => ?_)
    dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun w₂ _ => by dsimp only; ring)
  rw [hlhs_eq, MeasureTheory.integral_integral_swap hΦ_int]
  have hc_rhs : ContinuousOn (fun zs : Fin 4 → ℝ =>
      g₀ (zs 0) (zs 1) * g₀ (zs 2) (zs 3) * nativeOmegaRaw hl ![z, zs 0, zs 1, t, zs 2, zs 3])
      (Set.pi Set.univ fun _ : Fin 4 => I) := by
    have hm : Continuous (fun zs : Fin 4 → ℝ => (![z, zs 0, zs 1, t, zs 2, zs 3] : Fin 6 → ℝ)) :=
      continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
    exact ((hg₀_c.comp ((by fun_prop : Continuous fun zs : Fin 4 → ℝ => (zs 0, zs 1)).continuousOn (s := Set.pi Set.univ fun _ : Fin 4 => I)) fun zs hzs => ⟨hzs 0 (Set.mem_univ _), hzs 1 (Set.mem_univ _)⟩).mul
      (hg₀_c.comp ((by fun_prop : Continuous fun zs : Fin 4 → ℝ => (zs 2, zs 3)).continuousOn (s := Set.pi Set.univ fun _ : Fin 4 => I)) fun zs hzs => ⟨hzs 2 (Set.mem_univ _), hzs 3 (Set.mem_univ _)⟩)).mul
      ((hOm_c.comp (hm.continuousOn (s := Set.pi Set.univ fun _ : Fin 4 => I)) fun zs hzs i _ => by
        fin_cases i; exact hz; exact hzs 0 (Set.mem_univ _); exact hzs 1 (Set.mem_univ _); exact ht;
        exact hzs 2 (Set.mem_univ _); exact hzs 3 (Set.mem_univ _)).congr fun _ _ => rfl)
  rw [← pi_integral_fin4_curried hl (f := fun z₁ z₂ w₁ w₂ => g₀ z₁ z₂ * g₀ w₁ w₂ * nativeOmegaRaw hl ![z, z₁, z₂, t, w₁, w₂]) hc_rhs]
  refine integral_congr_ae ((qLaw_pi_ae_mem_Icc hl 4).mono fun zs hzs => ?_)
  have hc_x : ContinuousOn (fun xs : Fin 4 → ℝ => Φ xs zs) (Set.pi Set.univ fun _ : Fin 4 => I) :=
    ((((((hg_c.comp ((by fun_prop : Continuous fun xs : Fin 4 → ℝ => (xs 0, xs 1)).continuousOn (s := Set.pi Set.univ fun _ : Fin 4 => I)) fun xs hxs => ⟨hxs 0 (Set.mem_univ _), hxs 1 (Set.mem_univ _)⟩).mul
      (hg_c.comp ((by fun_prop : Continuous fun xs : Fin 4 → ℝ => (xs 2, xs 3)).continuousOn (s := Set.pi Set.univ fun _ : Fin 4 => I)) fun xs hxs => ⟨hxs 2 (Set.mem_univ _), hxs 3 (Set.mem_univ _)⟩)).mul
      continuousOn_const).mul
      (hK_c.comp (((continuous_apply 0).prodMk (continuous_const (y := zs 0))).continuousOn (s := Set.pi Set.univ fun _ : Fin 4 => I)) fun xs hxs => ⟨hxs 0 (Set.mem_univ _), hzs 0⟩)).mul
      (hK_c.comp (((continuous_apply 1).prodMk (continuous_const (y := zs 1))).continuousOn (s := Set.pi Set.univ fun _ : Fin 4 => I)) fun xs hxs => ⟨hxs 1 (Set.mem_univ _), hzs 1⟩)).mul
      (hK_c.comp (((continuous_apply 2).prodMk (continuous_const (y := zs 2))).continuousOn (s := Set.pi Set.univ fun _ : Fin 4 => I)) fun xs hxs => ⟨hxs 2 (Set.mem_univ _), hzs 2⟩)).mul
      (hK_c.comp (((continuous_apply 3).prodMk (continuous_const (y := zs 3))).continuousOn (s := Set.pi Set.univ fun _ : Fin 4 => I)) fun xs hxs => ⟨hxs 3 (Set.mem_univ _), hzs 3⟩)
  dsimp only [Φ]
  rw [pi_integral_fin4_curried hl (f := fun x₁ x₂ y₁ y₂ =>
      g x₁ x₂ * g y₁ y₂ * nativeOmegaRaw hl ![z, zs 0, zs 1, t, zs 2, zs 3] *
        K x₁ (zs 0) * K x₂ (zs 1) * K y₁ (zs 2) * K y₂ (zs 3)) hc_x]
  have h1 : ∀ x₁ x₂, (∫ y₁, ∫ y₂, g x₁ x₂ * g y₁ y₂ * nativeOmegaRaw hl ![z, zs 0, zs 1, t, zs 2, zs 3] *
        K x₁ (zs 0) * K x₂ (zs 1) * K y₁ (zs 2) * K y₂ (zs 3) ∂μ ∂μ) =
      (nativeOmegaRaw hl ![z, zs 0, zs 1, t, zs 2, zs 3] * g₀ (zs 2) (zs 3)) * (g x₁ x₂ * K x₁ (zs 0) * K x₂ (zs 1)) := fun x₁ x₂ => by
    rw [hg₀_eq]
    have hmul : (nativeOmegaRaw hl ![z, zs 0, zs 1, t, zs 2, zs 3] *
          ∫ y₁, ∫ y₂, g y₁ y₂ * K y₁ (zs 2) * K y₂ (zs 3) ∂μ ∂μ) *
        (g x₁ x₂ * K x₁ (zs 0) * K x₂ (zs 1)) =
        (g x₁ x₂ * nativeOmegaRaw hl ![z, zs 0, zs 1, t, zs 2, zs 3] * K x₁ (zs 0) * K x₂ (zs 1)) *
          ∫ y₁, ∫ y₂, g y₁ y₂ * K y₁ (zs 2) * K y₂ (zs 3) ∂μ ∂μ := by ring
    rw [hmul, ← integral_const_mul]
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun y₁ _ => ?_)
    dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun y₂ _ => by dsimp only; ring)
  dsimp only [μ] at h1 ⊢
  simp_rw [h1, integral_const_mul]
  rw [← hg₀_eq]
  ring

private theorem nativeFullB_nonneg_of_kernel {lam θ : ℝ} (hl : 0 < lam) (hθ_pos : 0 < θ)
    {g K : ℝ → ℝ → ℝ}
    {x z y t : ℝ}
    (hz : z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (ht : t ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hK_c : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hK_nn : ∀ u ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      ∀ v ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam), 0 ≤ K u v)
    (hK_int1 : ∀ u ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam), (∫ v, K u v ∂qLaw hl) = 1)
    (hK_int1_left : ∀ v ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam), (∫ u, K u v ∂qLaw hl) = 1)
    (hpt123 : ∀ x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      ∀ x₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      ∀ y₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      markovKernelSubset hl ({1, 2, 3} : Finset (Fin 4)) θ (nativeQCumulantDensity hl) ![z, x₁, x₂, y₁] =
        ∫ z₁, ∫ z₂, ∫ w₁, nativeQCumulantDensity hl ![z, z₁, z₂, w₁] * K x₁ z₁ * K x₂ z₂ * K y₁ w₁ ∂qLaw hl ∂qLaw hl ∂qLaw hl)
    (hpt013 : ∀ x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      ∀ x₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      ∀ y₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      markovKernelSubset hl ({0, 1, 3} : Finset (Fin 4)) θ (nativeQCumulantDensity hl) ![x₁, x₂, t, y₂] =
        ∫ z₁, ∫ z₂, ∫ w₂, nativeQCumulantDensity hl ![z₁, z₂, t, w₂] * K x₁ z₁ * K x₂ z₂ * K y₂ w₂ ∂qLaw hl ∂qLaw hl ∂qLaw hl)
    (hpt1245 : ∀ x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      ∀ x₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      ∀ y₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      ∀ y₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      markovKernelSubset hl ({1, 2, 4, 5} : Finset (Fin 6)) θ (nativeOmegaRaw hl) ![z, x₁, x₂, t, y₁, y₂] =
        ∫ z₁, ∫ z₂, ∫ w₁, ∫ w₂, nativeOmegaRaw hl ![z, z₁, z₂, t, w₁, w₂] *
          K x₁ z₁ * K x₂ z₂ * K y₁ w₁ * K y₂ w₂ ∂qLaw hl ∂qLaw hl ∂qLaw hl ∂qLaw hl)
    (hg_c : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hg₀_sep : SepPolyApprox4 hl (fun _ z₁ z₂ _ => ∫ x₁, ∫ x₂, g x₁ x₂ * K x₁ z₁ * K x₂ z₂ ∂qLaw hl ∂qLaw hl)) :
    0 ≤ nativeFullB hl θ (fun _ u v _ => g u v) (fun _ u v _ => g u v) (x, z) (y, t) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let a := bohrRawRadius lam
  let I := Set.Icc (-a) a
  let g₁ (z₁ x₂ : ℝ) : ℝ := ∫ x₁, g x₁ x₂ * K x₁ z₁ ∂μ
  let g₂ (x₁ z₂ : ℝ) : ℝ := ∫ x₂, g x₁ x₂ * K x₂ z₂ ∂μ
  let g₀ (z₁ z₂ : ℝ) : ℝ := ∫ x₁, ∫ x₂, g x₁ x₂ * K x₁ z₁ * K x₂ z₂ ∂μ ∂μ
  have hg₁_c : ContinuousOn (fun p : ℝ × ℝ => g₁ p.1 p.2) (I ×ˢ I) := by
    have h3 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => g q.2 q.1.2 * K q.2 q.1.1) ((I ×ˢ I) ×ˢ I) :=
      (hg_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.2)).continuousOn fun q hq => ⟨hq.2, hq.1.2⟩).mul
        (hK_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.1)).continuousOn fun q hq => ⟨hq.2, hq.1.1⟩)
    exact qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) h3
  have hg₂_c : ContinuousOn (fun p : ℝ × ℝ => g₂ p.1 p.2) (I ×ˢ I) := by
    have h3 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => g q.1.1 q.2 * K q.2 q.1.2) ((I ×ˢ I) ×ˢ I) :=
      (hg_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)).continuousOn fun q hq => ⟨hq.1.1, hq.2⟩).mul
        (hK_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.2)).continuousOn fun q hq => ⟨hq.2, hq.1.2⟩)
    exact qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) h3
  have hg₀_eq1 : ∀ z₁ ∈ I, ∀ z₂ ∈ I, g₀ z₁ z₂ = ∫ x₂, g₁ z₁ x₂ * K x₂ z₂ ∂μ := fun z₁ hz₁ z₂ hz₂ => by
    dsimp only [g₀, g₁]
    have hc : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2 * K p.1 z₁ * K p.2 z₂) (I ×ˢ I) :=
      (hg_c.mul (hK_c.comp (continuous_fst.prodMk (continuous_const (y := z₁))).continuousOn fun p hp => ⟨hp.1, hz₁⟩)).mul
        (hK_c.comp (continuous_snd.prodMk (continuous_const (y := z₂))).continuousOn fun p hp => ⟨hp.2, hz₂⟩)
    rw [qLaw_integral_swap hl hc]
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₂ _ => ?_)
    dsimp only; rw [integral_mul_const]
  have hg₀_eq2 : ∀ z₁ ∈ I, ∀ z₂ ∈ I, g₀ z₁ z₂ = ∫ x₁, g₂ x₁ z₂ * K x₁ z₁ ∂μ := fun z₁ hz₁ z₂ hz₂ => by
    dsimp only [g₀, g₂]
    refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun x₁ _ => ?_)
    have hrew : (fun x₂ => g x₁ x₂ * K x₁ z₁ * K x₂ z₂) = fun x₂ => K x₁ z₁ * (g x₁ x₂ * K x₂ z₂) := by
      funext x₂; ring
    dsimp only; rw [hrew, integral_const_mul]; ring
  have hg₀_c : ContinuousOn (fun p : ℝ × ℝ => g₀ p.1 p.2) (I ×ˢ I) := by
    have h3 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => g₁ q.1.1 q.2 * K q.2 q.1.2) ((I ×ˢ I) ×ˢ I) :=
      (hg₁_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)).continuousOn fun q hq => ⟨hq.1.1, hq.2⟩).mul
        (hK_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.2)).continuousOn fun q hq => ⟨hq.2, hq.1.2⟩)
    exact (qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) h3).congr fun p hp => hg₀_eq1 p.1 hp.1 p.2 hp.2
  let d₁ (z₁ x₂ z₂ : ℝ) : ℝ := g₁ z₁ x₂ - g₀ z₁ z₂
  let d₂ (x₁ z₁ z₂ : ℝ) : ℝ := g₂ x₁ z₂ - g₀ z₁ z₂
  let r₁₂ (x₁ z₁ x₂ z₂ : ℝ) : ℝ := g x₁ x₂ - g₁ z₁ x₂ - g₂ x₁ z₂ + g₀ z₁ z₂
  have hI_orth : (∫ x₁, ∫ x₂, g x₁ x₂ * g x₁ x₂ ∂μ ∂μ) =
      (∫ z₁, ∫ z₂, g₀ z₁ z₂ * g₀ z₁ z₂ ∂μ ∂μ) +
      (∫ x₂, ∫ z₂, K x₂ z₂ * (∫ z₁, (d₁ z₁ x₂ z₂) ^ 2 ∂μ) ∂μ ∂μ) +
      (∫ x₁, ∫ z₁, K x₁ z₁ * (∫ z₂, (d₂ x₁ z₁ z₂) ^ 2 ∂μ) ∂μ ∂μ) +
      (∫ x₁, ∫ z₁, ∫ x₂, ∫ z₂, K x₁ z₁ * K x₂ z₂ * (r₁₂ x₁ z₁ x₂ z₂) ^ 2 ∂μ ∂μ ∂μ ∂μ) :=
    mehler_I_orth hl hK_c hK_int1 hK_int1_left hg_c hg₁_c hg₂_c hg₀_c
      (fun _ _ => rfl) (fun _ _ => rfl) hg₀_eq1
  have hK4_c := (nativeQCumulant_chebRep hl 4).continuousOn_Icc hl (chebR_gt_one hl)
  have hA1_orth : (∫ x₁, ∫ x₂, ∫ y₁, g x₁ x₂ * g y₁ x₂ *
        markovKernelSubset hl {1, 2, 3} θ (nativeQCumulantDensity hl) ![z, x₁, x₂, y₁] ∂μ ∂μ ∂μ) =
      (∫ z₁, ∫ z₂, ∫ w₁, g₀ z₁ z₂ * g₀ w₁ z₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁] ∂μ ∂μ ∂μ) +
      ∫ x₂, ∫ z₂, K x₂ z₂ * (∫ z₁, ∫ w₁, d₁ z₁ x₂ z₂ * d₁ w₁ x₂ z₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁] ∂μ ∂μ) ∂μ ∂μ :=
    mehler_A1_orth hl hθ_pos hz hK_c hK_int1_left hpt123 hg_c hg₁_c hg₀_c (fun _ _ => rfl) hg₀_eq1
  have hA2_orth : (∫ x₁, ∫ x₂, ∫ y₂, g x₁ x₂ * g x₁ y₂ *
        markovKernelSubset hl {0, 1, 3} θ (nativeQCumulantDensity hl) ![x₁, x₂, t, y₂] ∂μ ∂μ ∂μ) =
      (∫ z₁, ∫ z₂, ∫ w₂, g₀ z₁ z₂ * g₀ z₁ w₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂] ∂μ ∂μ ∂μ) +
      ∫ x₁, ∫ z₁, K x₁ z₁ * (∫ z₂, ∫ w₂, d₂ x₁ z₁ z₂ * d₂ x₁ z₁ w₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂] ∂μ ∂μ) ∂μ ∂μ :=
    mehler_A2_orth hl hθ_pos ht hK_c hK_int1_left hpt013 hg_c hg₂_c hg₀_c (fun _ _ => rfl) hg₀_eq2
  have hB_orth : (∫ x₁, ∫ x₂, ∫ y₁, ∫ y₂, g x₁ x₂ * g y₁ y₂ *
        markovKernelSubset hl {1, 2, 4, 5} θ (nativeOmegaRaw hl) ![z, x₁, x₂, t, y₁, y₂] ∂μ ∂μ ∂μ ∂μ) =
      ∫ z₁, ∫ z₂, ∫ w₁, ∫ w₂, g₀ z₁ z₂ * g₀ w₁ w₂ * nativeOmegaRaw hl ![z, z₁, z₂, t, w₁, w₂] ∂μ ∂μ ∂μ ∂μ :=
    mehler_B_orth hl hθ_pos hz ht hK_c hpt1245 hg_c hg₀_c (fun _ _ => rfl)
  -- 5. Assemble the 4 nonnegative pieces!
  have hpiece0 : 0 ≤ (∫ z₁, ∫ z₂, g₀ z₁ z₂ * g₀ z₁ z₂ ∂μ ∂μ) +
      (∫ z₁, ∫ z₂, ∫ w₁, g₀ z₁ z₂ * g₀ w₁ z₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁] ∂μ ∂μ ∂μ) +
      (∫ z₁, ∫ z₂, ∫ w₂, g₀ z₁ z₂ * g₀ z₁ w₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂] ∂μ ∂μ ∂μ) +
      (∫ z₁, ∫ z₂, ∫ w₁, ∫ w₂, g₀ z₁ z₂ * g₀ w₁ w₂ * nativeOmegaRaw hl ![z, z₁, z₂, t, w₁, w₂] ∂μ ∂μ ∂μ ∂μ) := by
    have h0 := nativeFullB_zero_nonneg hl hg₀_sep (x := x) (y := y) hz ht
    dsimp only [nativeFullB] at h0
    have hA1z : (∫ u, ∫ v, ∫ w, g₀ u v * g₀ w v *
          markovKernelSubset hl {1, 2, 3} 0 (nativeQCumulantDensity hl) ![z, u, v, w] ∂μ ∂μ ∂μ) =
        ∫ u, ∫ v, ∫ w, g₀ u v * g₀ w v * nativeQCumulantDensity hl ![z, u, v, w] ∂μ ∂μ ∂μ := by
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun u hu => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun v hv => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun w hw => ?_)
      dsimp only
      rw [markovKernelSubset_zero hl {1, 2, 3} (chebR_gt_one hl) (nativeQCumulant_chebRep hl 4)
        (xs := ![z, u, v, w]) (fun i => by fin_cases i; exact hz; exact hu; exact hv; exact hw)]
    have hA2z : (∫ u, ∫ v, ∫ w, g₀ u v * g₀ u w *
          markovKernelSubset hl {0, 1, 3} 0 (nativeQCumulantDensity hl) ![u, v, t, w] ∂μ ∂μ ∂μ) =
        ∫ u, ∫ v, ∫ w, g₀ u v * g₀ u w * nativeQCumulantDensity hl ![u, v, t, w] ∂μ ∂μ ∂μ := by
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun u hu => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun v hv => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun w hw => ?_)
      dsimp only
      rw [markovKernelSubset_zero hl {0, 1, 3} (chebR_gt_one hl) (nativeQCumulant_chebRep hl 4)
        (xs := ![u, v, t, w]) (fun i => by fin_cases i; exact hu; exact hv; exact ht; exact hw)]
    have hBz : (∫ u, ∫ v, ∫ u', ∫ v', g₀ u v * g₀ u' v' *
          markovKernelSubset hl {1, 2, 4, 5} 0 (nativeOmegaRaw hl) ![z, u, v, t, u', v'] ∂μ ∂μ ∂μ ∂μ) =
        ∫ u, ∫ v, ∫ u', ∫ v', g₀ u v * g₀ u' v' * nativeOmegaRaw hl ![z, u, v, t, u', v'] ∂μ ∂μ ∂μ ∂μ := by
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun u hu => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun v hv => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun u' hu' => ?_)
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun v' hv' => ?_)
      dsimp only
      rw [markovKernelSubset_zero hl {1, 2, 4, 5} (chebR_gt_one hl) (nativeOmegaRaw_chebRep hl)
        (xs := ![z, u, v, t, u', v']) (fun i => by fin_cases i; exact hz; exact hu; exact hv; exact ht; exact hu'; exact hv')]
    change 0 ≤ 16 * ((∫ z₁, ∫ z₂, g₀ z₁ z₂ * g₀ z₁ z₂ ∂μ ∂μ) +
      (∫ u, ∫ v, ∫ w, g₀ u v * g₀ w v * markovKernelSubset hl {1, 2, 3} 0 (nativeQCumulantDensity hl) ![z, u, v, w] ∂μ ∂μ ∂μ) +
      (∫ u, ∫ v, ∫ w, g₀ u v * g₀ u w * markovKernelSubset hl {0, 1, 3} 0 (nativeQCumulantDensity hl) ![u, v, t, w] ∂μ ∂μ ∂μ) +
      (∫ u, ∫ v, ∫ u', ∫ v', g₀ u v * g₀ u' v' * markovKernelSubset hl {1, 2, 4, 5} 0 (nativeOmegaRaw hl) ![z, u, v, t, u', v'] ∂μ ∂μ ∂μ ∂μ)) at h0
    rw [hA1z, hA2z, hBz] at h0
    linarith
  have hpiece1 : 0 ≤ (∫ x₂, ∫ z₂, K x₂ z₂ * (∫ z₁, (d₁ z₁ x₂ z₂) ^ 2 ∂μ) ∂μ ∂μ) +
      (∫ x₂, ∫ z₂, K x₂ z₂ * (∫ z₁, ∫ w₁, d₁ z₁ x₂ z₂ * d₁ w₁ x₂ z₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁] ∂μ ∂μ) ∂μ ∂μ) := by
    have hc1 : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2 * ∫ z₁, (d₁ z₁ p.1 p.2) ^ 2 ∂μ) (I ×ˢ I) := by
      have h3 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => (d₁ q.2 q.1.1 q.1.2) ^ 2) ((I ×ˢ I) ×ˢ I) :=
        ((hg₁_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.1)).continuousOn fun q hq => ⟨hq.2, hq.1.1⟩).sub
          (hg₀_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.2)).continuousOn fun q hq => ⟨hq.2, hq.1.2⟩)).pow 2
      exact hK_c.mul (qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) h3)
    have hc2 : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2 * ∫ z₁, ∫ w₁, d₁ z₁ p.1 p.2 * d₁ w₁ p.1 p.2 * nativeQCumulantDensity hl ![z, z₁, p.2, w₁] ∂μ ∂μ) (I ×ˢ I) := by
      have h4 : ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
          d₁ q.1.2 q.1.1.1 q.1.1.2 * d₁ q.2 q.1.1.1 q.1.1.2 * nativeQCumulantDensity hl ![z, q.1.2, q.1.1.2, q.2]) (((I ×ˢ I) ×ˢ I) ×ˢ I) := by
        have hm : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => (![z, q.1.2, q.1.1.2, q.2] : Fin 4 → ℝ)) :=
          continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
        exact (((hg₁_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.2, q.1.1.1)).continuousOn fun q hq => ⟨hq.1.2, hq.1.1.1⟩).sub
          (hg₀_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.2, q.1.1.2)).continuousOn fun q hq => ⟨hq.1.2, hq.1.1.2⟩)).mul
          ((hg₁_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.2, q.1.1.1)).continuousOn fun q hq => ⟨hq.2, hq.1.1.1⟩).sub
            (hg₀_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.2, q.1.1.2)).continuousOn fun q hq => ⟨hq.2, hq.1.1.2⟩))).mul
          ((hK4_c.comp hm.continuousOn fun q hq i _ => by fin_cases i; exact hz; exact hq.1.2; exact hq.1.1.2; exact hq.2).congr fun _ _ => rfl)
      exact hK_c.mul (qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc)
        (qLaw_integral_continuousOn hl ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc) h4))
    rw [← integral_add (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hc1))
        (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hc2))]
    refine integral_nonneg_of_ae ((qLaw_ae_mem_Icc hl).mono fun x₂ hx₂ => ?_)
    dsimp only
    have hi1 : Integrable (fun z₂ => K x₂ z₂ * ∫ z₁, (d₁ z₁ x₂ z₂) ^ 2 ∂μ) μ :=
      qLaw_integrable_of_continuousOn hl (hc1.comp (((continuous_const (y := x₂)).prodMk continuous_id).continuousOn (s := I)) fun z₂ hz₂ => ⟨hx₂, hz₂⟩)
    have hi2 : Integrable (fun z₂ => K x₂ z₂ * ∫ z₁, ∫ w₁, d₁ z₁ x₂ z₂ * d₁ w₁ x₂ z₂ * nativeQCumulantDensity hl ![z, z₁, z₂, w₁] ∂μ ∂μ) μ :=
      qLaw_integrable_of_continuousOn hl (hc2.comp (((continuous_const (y := x₂)).prodMk continuous_id).continuousOn (s := I)) fun z₂ hz₂ => ⟨hx₂, hz₂⟩)
    rw [← integral_add hi1 hi2]
    refine integral_nonneg_of_ae ((qLaw_ae_mem_Icc hl).mono fun z₂ hz₂ => ?_)
    dsimp only; rw [← mul_add]
    have hd1_c : ContinuousOn (fun z₁ => d₁ z₁ x₂ z₂) I :=
      (hg₁_c.comp (continuous_id.prodMk continuous_const).continuousOn fun z₁ hz₁ => ⟨hz₁, hx₂⟩).sub
        (hg₀_c.comp (continuous_id.prodMk continuous_const).continuousOn fun z₁ hz₁ => ⟨hz₁, hz₂⟩)
    exact mul_nonneg (hK_nn x₂ hx₂ z₂ hz₂) (nativeK4_oneVar_nonneg hl hd1_c hz hz₂)
  have hpiece2 : 0 ≤ (∫ x₁, ∫ z₁, K x₁ z₁ * (∫ z₂, (d₂ x₁ z₁ z₂) ^ 2 ∂μ) ∂μ ∂μ) +
      (∫ x₁, ∫ z₁, K x₁ z₁ * (∫ z₂, ∫ w₂, d₂ x₁ z₁ z₂ * d₂ x₁ z₁ w₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂] ∂μ ∂μ) ∂μ ∂μ) := by
    have hc1 : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2 * ∫ z₂, (d₂ p.1 p.2 z₂) ^ 2 ∂μ) (I ×ˢ I) := by
      have h3 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => (d₂ q.1.1 q.1.2 q.2) ^ 2) ((I ×ˢ I) ×ˢ I) :=
        ((hg₂_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)).continuousOn fun q hq => ⟨hq.1.1, hq.2⟩).sub
          (hg₀_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.2)).continuousOn fun q hq => ⟨hq.1.2, hq.2⟩)).pow 2
      exact hK_c.mul (qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) h3)
    have hc2 : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2 * ∫ z₂, ∫ w₂, d₂ p.1 p.2 z₂ * d₂ p.1 p.2 w₂ * nativeQCumulantDensity hl ![p.2, z₂, t, w₂] ∂μ ∂μ) (I ×ˢ I) := by
      have h4 : ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
          d₂ q.1.1.1 q.1.1.2 q.1.2 * d₂ q.1.1.1 q.1.1.2 q.2 * nativeQCumulantDensity hl ![q.1.1.2, q.1.2, t, q.2]) (((I ×ˢ I) ×ˢ I) ×ˢ I) := by
        have hm : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => (![q.1.1.2, q.1.2, t, q.2] : Fin 4 → ℝ)) :=
          continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
        exact (((hg₂_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.1.1, q.1.2)).continuousOn fun q hq => ⟨hq.1.1.1, hq.1.2⟩).sub
          (hg₀_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.1.2, q.1.2)).continuousOn fun q hq => ⟨hq.1.1.2, hq.1.2⟩)).mul
          ((hg₂_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.1.1, q.2)).continuousOn fun q hq => ⟨hq.1.1.1, hq.2⟩).sub
            (hg₀_c.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.1.2, q.2)).continuousOn fun q hq => ⟨hq.1.1.2, hq.2⟩))).mul
          ((hK4_c.comp hm.continuousOn fun q hq i _ => by fin_cases i; exact hq.1.1.2; exact hq.1.2; exact ht; exact hq.2).congr fun _ _ => rfl)
      exact hK_c.mul (qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc)
        (qLaw_integral_continuousOn hl ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc) h4))
    rw [← integral_add (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hc1))
        (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hc2))]
    refine integral_nonneg_of_ae ((qLaw_ae_mem_Icc hl).mono fun x₁ hx₁ => ?_)
    dsimp only
    have hi1 : Integrable (fun z₁ => K x₁ z₁ * ∫ z₂, (d₂ x₁ z₁ z₂) ^ 2 ∂μ) μ :=
      qLaw_integrable_of_continuousOn hl (hc1.comp (((continuous_const (y := x₁)).prodMk continuous_id).continuousOn (s := I)) fun z₁ hz₁ => ⟨hx₁, hz₁⟩)
    have hi2 : Integrable (fun z₁ => K x₁ z₁ * ∫ z₂, ∫ w₂, d₂ x₁ z₁ z₂ * d₂ x₁ z₁ w₂ * nativeQCumulantDensity hl ![z₁, z₂, t, w₂] ∂μ ∂μ) μ :=
      qLaw_integrable_of_continuousOn hl (hc2.comp (((continuous_const (y := x₁)).prodMk continuous_id).continuousOn (s := I)) fun z₁ hz₁ => ⟨hx₁, hz₁⟩)
    rw [← integral_add hi1 hi2]
    refine integral_nonneg_of_ae ((qLaw_ae_mem_Icc hl).mono fun z₁ hz₁ => ?_)
    dsimp only; rw [← mul_add]
    have hd2_c : ContinuousOn (fun z₂ => d₂ x₁ z₁ z₂) I :=
      (hg₂_c.comp (continuous_const.prodMk continuous_id).continuousOn fun z₂ hz₂ => ⟨hx₁, hz₂⟩).sub
        (hg₀_c.comp (continuous_const.prodMk continuous_id).continuousOn fun z₂ hz₂ => ⟨hz₁, hz₂⟩)
    exact mul_nonneg (hK_nn x₁ hx₁ z₁ hz₁) (nativeK4_oneVar_nonneg_right hl hd2_c hz₁ ht)
  have hpiece3 : 0 ≤ ∫ x₁, ∫ z₁, ∫ x₂, ∫ z₂, K x₁ z₁ * K x₂ z₂ * (r₁₂ x₁ z₁ x₂ z₂) ^ 2 ∂μ ∂μ ∂μ ∂μ :=
    integral_nonneg_of_ae ((qLaw_ae_mem_Icc hl).mono fun x₁ hx₁ =>
      integral_nonneg_of_ae ((qLaw_ae_mem_Icc hl).mono fun z₁ hz₁ =>
        integral_nonneg_of_ae ((qLaw_ae_mem_Icc hl).mono fun x₂ hx₂ =>
          integral_nonneg_of_ae ((qLaw_ae_mem_Icc hl).mono fun z₂ hz₂ =>
            mul_nonneg (mul_nonneg (hK_nn x₁ hx₁ z₁ hz₁) (hK_nn x₂ hx₂ z₂ hz₂)) (sq_nonneg _)))))
  dsimp only [nativeFullB]
  rw [hI_orth, hA1_orth, hA2_orth, hB_orth]
  linarith [hpiece0, hpiece1, hpiece2, hpiece3]

/-- **Master Pointwise Positivity Theorem (eq. (4)):**
for ALL `θ ≥ 0`, ALL `x, z, y, t ∈ [-a, a]`, and ALL `g(u, v)` with `SepPolyApprox4 hl (fun _ u v _ => g u v)`,
`0 ≤ nativeFullB hl θ (fun _ u v _ => g u v) (fun _ u v _ => g u v) (x, z) (y, t)`!
Proved for `θ = 0` by `nativeFullB_zero_nonneg`, and for `θ > 0` by exact `ν_θ × ν_θ`
orthogonal decomposition `g = g₀ + d₁ + d₂ + r₁₂` into 4 nonnegative terms! -/
theorem nativeFullB_nonneg {lam : ℝ} (hl : 0 < lam) {θ : ℝ} (hθ : 0 ≤ θ)
    {g : ℝ → ℝ → ℝ} (hg : SepPolyApprox4 hl (fun _ u v _ => g u v))
    {x z y t : ℝ}
    (hz : z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (ht : t ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    0 ≤ nativeFullB hl θ (fun _ u v _ => g u v) (fun _ u v _ => g u v) (x, z) (y, t) := by
  rcases eq_or_lt_of_le hθ with rfl | hθ_pos
  · exact nativeFullB_zero_nonneg hl hg hz ht
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hr0 : 0 ≤ Real.exp (-θ) := (Real.exp_pos _).le
  have hr1 : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ_pos)
  have hg_c : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
    have hm : Continuous (fun p : ℝ × ℝ => (![0, p.1, p.2, 0] : Fin 4 → ℝ)) :=
      continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
    have h0I : (0 : ℝ) ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := ⟨by linarith [ha], by linarith [ha]⟩
    exact (hg.continuousOn.comp hm.continuousOn fun p hp i _ => by
      fin_cases i; exact h0I; exact hp.1; exact hp.2; exact h0I).congr fun _ _ => rfl
  exact nativeFullB_nonneg_of_kernel hl hθ_pos (K := mehlerKernel lam (Real.exp (-θ))) hz ht
    (mehlerKernel_continuousOn hl hr0 hr1)
    (fun u hu v hv => (mehlerKernel_pos hl hr0 hr1
      (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hu)
      (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hv)).le)
    (fun u hu => mehlerKernel_integral_eq_one hl hr0 hr1 hu)
    (fun v hv => by
      simp_rw [show ∀ u, mehlerKernel lam (Real.exp (-θ)) u v = mehlerKernel lam (Real.exp (-θ)) v u from
        fun u => mehlerKernel_symm lam _ u v]
      exact mehlerKernel_integral_eq_one hl hr0 hr1 hv)
    (fun x₁ hx₁ x₂ hx₂ y₁ hy₁ => markovKernelSubset_123_eq hl hθ_pos hz hx₁ hx₂ hy₁)
    (fun x₁ hx₁ x₂ hx₂ y₂ hy₂ => markovKernelSubset_013_eq hl hθ_pos hx₁ hx₂ ht hy₂)
    (fun x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ => markovKernelSubset_1245_eq hl hθ_pos hz hx₁ hx₂ ht hy₁ hy₂)
    hg_c (mehler_g0_sep hl hθ_pos hg_c)

set_option maxHeartbeats 2400000 in
/-- Every slice `(u, v) ↦ fullDressedHead4 lam ξ x u v y` is `SepPolyApprox4`. -/
theorem fullDressedHead4_slice_sepPolyApprox4 {lam : ℝ} (hl : 0 < lam) {h : ℕ}
    (u : HeadIdx4 h → ℝ) (x y : ℝ)
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    SepPolyApprox4 hl (fun _ x₁ x₂ _ => fullDressedHead4 lam u x x₁ x₂ y) := by
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  have hGx : ContinuousOn (fun x₁ => nativeGKernel lam x x₁) I :=
    (nativeGKernel_continuousOn_prod hl).comp (continuous_const.prodMk continuous_id).continuousOn fun x₁ hx₁ => ⟨hx, hx₁⟩
  have hGy : ContinuousOn (fun x₂ => nativeGKernel lam x₂ y) I :=
    (nativeGKernel_continuousOn_prod hl).comp (continuous_id.prodMk continuous_const).continuousOn fun x₂ hx₂ => ⟨hx₂, hy⟩
  have hGmid : SepPolyApprox4 hl (fun _ x₁ x₂ _ => nativeGKernel lam x₁ x₂) :=
    sepPolyApprox4_of_chebRep2_mid hl (chebR_gt_one hl) (nativeG_chebRep hl)
  have hGouter : SepPolyApprox4 hl
      (fun _ x₁ x₂ _ => nativeGKernel lam y x * nativeGKernel lam x x₁ * nativeGKernel lam x₂ y * 1) :=
    sepPolyApprox4_of_prod4 hl (f₀ := fun _ => nativeGKernel lam y x) (f₃ := fun _ => (1 : ℝ))
      continuousOn_const hGx hGy continuousOn_const
  have hsum : ∀ (s : Finset (HeadIdx4 h)),
      SepPolyApprox4 hl (fun _ x₁ x₂ _ =>
        ∑ m ∈ s, u m * orthoBasis4 lam m.val ![x, x₁, x₂, y]) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro δ hδ
      exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, Empty.elim,
        fun _ _ _ _ _ _ _ _ => by simp [hδ.le]⟩
    | @insert m s hm ih =>
      have hterm : SepPolyApprox4 hl (fun _ x₁ x₂ _ =>
          (u m * orthoQHermite lam (m.val 0) x * orthoQHermite lam (m.val 3) y) *
          orthoQHermite lam (m.val 1) x₁ * orthoQHermite lam (m.val 2) x₂ * 1) :=
        sepPolyApprox4_of_prod4 hl
          (f₀ := fun _ => u m * orthoQHermite lam (m.val 0) x * orthoQHermite lam (m.val 3) y)
          (f₃ := fun _ => (1 : ℝ))
          continuousOn_const
          (orthoQHermite_continuous lam (m.val 1)).continuousOn
          (orthoQHermite_continuous lam (m.val 2)).continuousOn
          continuousOn_const
      have hcomb := hterm.add hl ih
      intro δ hδ
      obtain ⟨ι, hfin, P₀, P₁, P₂, P₃, hP⟩ := hcomb δ hδ
      refine ⟨ι, hfin, P₀, P₁, P₂, P₃, fun x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃ => ?_⟩
      have heq : (u m * orthoQHermite lam (m.val 0) x * orthoQHermite lam (m.val 3) y) *
            orthoQHermite lam (m.val 1) x₁ * orthoQHermite lam (m.val 2) x₂ * 1 +
            ∑ k ∈ s, u k * orthoBasis4 lam k.val ![x, x₁, x₂, y] =
          ∑ k ∈ insert m s, u k * orthoBasis4 lam k.val ![x, x₁, x₂, y] := by
        rw [Finset.sum_insert hm]; congr 1
        unfold orthoBasis4; rw [Fin.prod_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
      have hP' := hP x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃
      dsimp only at hP' ⊢
      rw [← heq]
      exact hP'
  have hprod := (hGouter.mul hl hGmid).mul hl (hsum Finset.univ)
  intro δ hδ
  obtain ⟨ι, hfin, P₀, P₁, P₂, P₃, hP⟩ := hprod δ hδ
  refine ⟨ι, hfin, P₀, P₁, P₂, P₃, fun x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃ => ?_⟩
  have hGeq : nativeGKernel lam y x * nativeGKernel lam x x₁ * nativeGKernel lam x₂ y * 1 *
        nativeGKernel lam x₁ x₂ =
      nativeGKernel lam x x₁ * nativeGKernel lam x₁ x₂ * nativeGKernel lam x₂ y * nativeGKernel lam y x := by
    ring
  have heq : nativeGKernel lam y x * nativeGKernel lam x x₁ * nativeGKernel lam x₂ y * 1 *
        nativeGKernel lam x₁ x₂ * (∑ m : HeadIdx4 h, u m * orthoBasis4 lam m.val ![x, x₁, x₂, y]) =
      fullDressedHead4 lam u x x₁ x₂ y := by
    unfold fullDressedHead4 evalHead4Real
    rw [hGeq]
  have hP' := hP x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃
  dsimp only at hP' ⊢
  rw [← heq]
  exact hP'

end FullEndpointKernels

/-! ### Part 3: Full-Endpoint Normalizer `N_ξ` (eq. 7), Pair Identity `C₂ = 1` (eq. 8), Shared-Middle Excess `E_θ = 0` (eq. 14), and Coarsening Excess (eq. 14a) -/

section NormalizerAndCoarsening

/-- Complex full-endpoint projection kernel `a_{θ, ξ}((x, z), (y, t)) ∈ ℂ` (eq. (2)) for `ξ : HeadIdx4 h → ℂ`. -/
def nativeFullAComplex {lam : ℝ} (hl : 0 < lam) {h : ℕ} (θ : ℝ) (ξ : HeadIdx4 h → ℂ)
    (e e' : ℝ × ℝ) : ℂ :=
  ⟨nativeFullA hl θ (fullDressedHead4 lam fun m => (ξ m).re) e e',
   nativeFullA hl θ (fullDressedHead4 lam fun m => (ξ m).im) e e'⟩

/-- Real-valued diagonal full-endpoint pair kernel `b_{θ, ξ, ξ}((x, z), (y, t))` (eq. (4))
for complex `ξ : HeadIdx4 h → ℂ` (sum of real and imaginary Hermitian parts, since `κ₄, Ω_raw`
are real and symmetric so the imaginary cross term cancels identically). -/
def nativeFullBComplex {lam : ℝ} (hl : 0 < lam) {h : ℕ} (θ : ℝ) (ξ : HeadIdx4 h → ℂ)
    (e e' : ℝ × ℝ) : ℝ :=
  nativeFullB hl θ (fullDressedHead4 lam fun m => (ξ m).re) (fullDressedHead4 lam fun m => (ξ m).re) e e' +
  nativeFullB hl θ (fullDressedHead4 lam fun m => (ξ m).im) (fullDressedHead4 lam fun m => (ξ m).im) e e'

/-- Exact full-endpoint normalizer `N_ξ(e, e') = (1 + b_{θ, ξ, ξ}(e, e'))^{-1/2}` (eq. (7)). -/
def nativeNormalizer {lam : ℝ} (hl : 0 < lam) {h : ℕ} (θ : ℝ) (ξ : HeadIdx4 h → ℂ)
    (e e' : ℝ × ℝ) : ℝ :=
  (Real.sqrt (1 + nativeFullBComplex hl θ ξ e e'))⁻¹

/-- Full-endpoint conditional pair kernel `C_{2,[ξ]}(e, e') = N_ξ(e, e')^2 (1 + b_{θ, ξ, ξ}(e, e'))` (eq. (8)). -/
def nativeC2Pair {lam : ℝ} (hl : 0 < lam) {h : ℕ} (θ : ℝ) (ξ : HeadIdx4 h → ℂ)
    (e e' : ℝ × ℝ) : ℝ :=
  (nativeNormalizer hl θ ξ e e') ^ 2 * (1 + nativeFullBComplex hl θ ξ e e')

/-- Repeated-middle pair cactus `c*_θ(x, y, z)` (eq. (14)), with ONE shared old tag `β` at the middle root `y`. -/
def nativeSharedMiddleCactus {lam : ℝ} (hl : 0 < lam) {h : ℕ} (θ : ℝ) (ξ : HeadIdx4 h → ℂ)
    (x y z : ℝ) : ℝ :=
  let μ : Measure ℝ := qLaw hl
  let r := Real.exp (-θ)
  ∫ α, ∫ β, ∫ γ,
    mehlerKernel lam r x α * mehlerKernel lam r y β * mehlerKernel lam r z γ *
      nativeC2Pair hl θ ξ (x, α) (y, β) * nativeC2Pair hl θ ξ (y, β) (z, γ) ∂μ ∂μ ∂μ

/-- Marginal pair average `c_{2,θ}(x, y)` (eq. (14)). -/
def nativePairAvg {lam : ℝ} (hl : 0 < lam) {h : ℕ} (θ : ℝ) (ξ : HeadIdx4 h → ℂ)
    (x y : ℝ) : ℝ :=
  let μ : Measure ℝ := qLaw hl
  let r := Real.exp (-θ)
  ∫ α, ∫ β, mehlerKernel lam r x α * mehlerKernel lam r y β * nativeC2Pair hl θ ξ (x, α) (y, β) ∂μ ∂μ

/-- **Pointwise Nonnegativity of `nativeFullBComplex` (eq. (4)):**
`0 ≤ nativeFullBComplex hl θ ξ (x, z) (y, t)` for all `θ ≥ 0`, `h`, `ξ`, and `x, z, y, t ∈ [-a, a]`. -/
theorem nativeFullBComplex_nonneg {lam : ℝ} (hl : 0 < lam) {h : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (ξ : HeadIdx4 h → ℂ) {x z y t : ℝ}
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hz : z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (ht : t ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    0 ≤ nativeFullBComplex hl θ ξ (x, z) (y, t) := by
  unfold nativeFullBComplex
  have h1 := nativeFullB_nonneg hl hθ (fullDressedHead4_slice_sepPolyApprox4 hl (fun m => (ξ m).re) x y hx hy) (x := x) (y := y) hz ht
  have h2 := nativeFullB_nonneg hl hθ (fullDressedHead4_slice_sepPolyApprox4 hl (fun m => (ξ m).im) x y hx hy) (x := x) (y := y) hz ht
  exact add_nonneg h1 h2

/-- **Exact Full-Endpoint Pair Identity (eq. (8)):**
`nativeC2Pair hl θ ξ (x, z) (y, t) = 1` identically for EVERY `h`, EVERY `ξ`, EVERY `θ ≥ 0`,
and EVERY `(x, z), (y, t) ∈ [-a, a]²`! -/
theorem nativeC2Pair_eq_one {lam : ℝ} (hl : 0 < lam) {h : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (ξ : HeadIdx4 h → ℂ) {x z y t : ℝ}
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hz : z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (ht : t ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    nativeC2Pair hl θ ξ (x, z) (y, t) = 1 := by
  have hnn : 0 ≤ nativeFullBComplex hl θ ξ (x, z) (y, t) :=
    nativeFullBComplex_nonneg hl hθ ξ hx hz hy ht
  have hpos : 0 < 1 + nativeFullBComplex hl θ ξ (x, z) (y, t) := by linarith
  unfold nativeC2Pair nativeNormalizer
  rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- **Exact Shared-Old-Middle Excess Vanishing (eq. (14)):**
`E_θ(x, y, z) = c*_θ(x, y, z) - c_{2,θ}(x, y) c_{2,θ}(y, z) = 0` identically for ALL `θ > 0`,
ALL `h`, ALL `ξ`, and ALL `x, y, z ∈ [-a, a]`! -/
theorem nativeSharedMiddleExcess_eq_zero {lam : ℝ} (hl : 0 < lam) {h : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (ξ : HeadIdx4 h → ℂ) {x y z : ℝ}
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hz : z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    nativeSharedMiddleCactus hl θ ξ x y z - nativePairAvg hl θ ξ x y * nativePairAvg hl θ ξ y z = 0 := by
  let μ : Measure ℝ := qLaw hl
  let r := Real.exp (-θ)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ)
  have hcstar : nativeSharedMiddleCactus hl θ ξ x y z = 1 := by
    unfold nativeSharedMiddleCactus
    have h1 : ∀ α ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
        ∀ β ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
        (∫ γ, mehlerKernel lam r x α * mehlerKernel lam r y β * mehlerKernel lam r z γ *
            nativeC2Pair hl θ ξ (x, α) (y, β) * nativeC2Pair hl θ ξ (y, β) (z, γ) ∂μ) =
          mehlerKernel lam r x α * mehlerKernel lam r y β := fun α hα β hβ => by
      have hae : (fun γ => mehlerKernel lam r x α * mehlerKernel lam r y β * mehlerKernel lam r z γ *
            nativeC2Pair hl θ ξ (x, α) (y, β) * nativeC2Pair hl θ ξ (y, β) (z, γ)) =ᵐ[μ]
          fun γ => (mehlerKernel lam r x α * mehlerKernel lam r y β) * mehlerKernel lam r z γ :=
        (qLaw_ae_mem_Icc hl).mono fun γ hγ => by
          dsimp only
          rw [nativeC2Pair_eq_one hl hθ.le ξ hx hα hy hβ, nativeC2Pair_eq_one hl hθ.le ξ hy hβ hz hγ]; ring
      rw [integral_congr_ae hae, integral_const_mul, mehlerKernel_integral_eq_one hl hr0 hr1 hz, mul_one]
    have h2 : ∀ α ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
        (∫ β, ∫ γ, mehlerKernel lam r x α * mehlerKernel lam r y β * mehlerKernel lam r z γ *
            nativeC2Pair hl θ ξ (x, α) (y, β) * nativeC2Pair hl θ ξ (y, β) (z, γ) ∂μ ∂μ) =
          mehlerKernel lam r x α := fun α hα => by
      rw [integral_congr_ae ((qLaw_ae_mem_Icc hl).mono (h1 α hα)), integral_const_mul,
        mehlerKernel_integral_eq_one hl hr0 hr1 hy, mul_one]
    rw [integral_congr_ae ((qLaw_ae_mem_Icc hl).mono h2), mehlerKernel_integral_eq_one hl hr0 hr1 hx]
  have havg : ∀ u v : ℝ, u ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      v ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) → nativePairAvg hl θ ξ u v = 1 := fun u v hu hv => by
    unfold nativePairAvg
    have h1 : ∀ α ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
        (∫ β, mehlerKernel lam r u α * mehlerKernel lam r v β * nativeC2Pair hl θ ξ (u, α) (v, β) ∂μ) =
          mehlerKernel lam r u α := fun α hα => by
      have hae : (fun β => mehlerKernel lam r u α * mehlerKernel lam r v β * nativeC2Pair hl θ ξ (u, α) (v, β)) =ᵐ[μ]
          fun β => mehlerKernel lam r u α * mehlerKernel lam r v β :=
        (qLaw_ae_mem_Icc hl).mono fun β hβ => by
          dsimp only
          rw [nativeC2Pair_eq_one hl hθ.le ξ hu hα hv hβ, mul_one]
      rw [integral_congr_ae hae, integral_const_mul, mehlerKernel_integral_eq_one hl hr0 hr1 hv, mul_one]
    rw [integral_congr_ae ((qLaw_ae_mem_Icc hl).mono h1), mehlerKernel_integral_eq_one hl hr0 hr1 hu]
  rw [hcstar, havg x y hx hy, havg y z hy hz]; ring

/-- **Exact Coarsening Excess Identity (eq. (14a), Kill Criterion #5):**
On any finite-measure probability space `(Ω, ν)` with conditional expectation `E₀` (self-adjoint
idempotent projection on `L²(ν)`), the coarse residual `a - E₀ a` is orthogonal to `E₀ a`, so
the coarse projected quadratic form equals the full projected quadratic form PLUS the strictly
nonnegative coarsening variance `‖(I - E₀) a‖² ≥ 0`. Instantiated here directly on any finite
measurable partition `(C_j)_{j : Fin J₀}` of old labels `[-a, a]` with `ν_θ`-weighted cell averages! -/
theorem coarsening_pythagorean_excess {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν]
    {J : ℕ} (S : Fin J → Set α) (hSm : ∀ j, MeasurableSet (S j))
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : ∀ᵐ ω ∂ν, ω ∈ ⋃ j : Fin J, S j)
    {a : α → ℂ} (ha : Integrable a ν) (ha2 : Integrable (fun ω => ‖a ω‖ ^ 2) ν) :
    let avg (j : Fin J) : ℂ := if ν.real (S j) = 0 then 0 else (ν.real (S j) : ℂ)⁻¹ * ∫ ω in S j, a ω ∂ν
    let aCoarse (ω : α) : ℂ := ∑ j : Fin J, Set.indicator (S j) (fun _ => avg j) ω
    let excess : ℝ := ∫ ω, ‖a ω - aCoarse ω‖ ^ 2 ∂ν
    0 ≤ excess ∧
    (∫ ω, ‖a ω‖ ^ 2 ∂ν) = (∫ ω, ‖aCoarse ω‖ ^ 2 ∂ν) + excess ∧
    (∀ (L d : ℝ), 0 ≤ L → 0 ≤ d →
      (∀ j, ∀ ω ∈ S j, ∀ ω' ∈ S j, ‖a ω - a ω'‖ ≤ L * d) →
      excess ≤ (L * d) ^ 2 * ν.real Set.univ) := by
  intro avg aCoarse excess
  have hS_ne_top : ∀ j : Fin J, ν (S j) ≠ ⊤ := fun j => measure_ne_top ν (S j)
  have hcoarse_val : ∀ j : Fin J, ∀ ω ∈ S j, aCoarse ω = avg j := fun j ω hω => by
    dsimp only [aCoarse]
    rw [Finset.sum_eq_single j]
    · simp [Set.indicator_of_mem hω]
    · intro k _ hkj
      have hnot : ω ∉ S k := Set.disjoint_left.mp (hdisj hkj.symm) hω
      simp [Set.indicator_of_notMem hnot]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hzero_ae : ∀ j : Fin J, ν.real (S j) = 0 → ∀ᵐ ω ∂ν, ω ∉ S j := fun j h0 => by
    have hμ0 : ν (S j) = 0 := by
      have hto : (ν (S j)).toReal = 0 := h0
      exact (ENNReal.toReal_eq_zero_iff _).mp hto |>.resolve_right (hS_ne_top j)
    exact ae_iff.mpr (by simp [hμ0])
  have hU_ae : (⋃ j : Fin J, S j : Set α) =ᵐ[ν] Set.univ := by
    rw [Filter.EventuallyEq, Filter.eventually_iff]
    exact hcover.mono fun ω hω => propext ⟨fun _ => trivial, fun _ => hω⟩
  -- Integral over the whole space equals sum of integrals over `S j`:
  have hint_split : ∀ f : α → ℝ, Integrable f ν →
      (∫ ω, f ω ∂ν) = ∑ j : Fin J, ∫ ω in S j, f ω ∂ν := fun f hf => by
    have h1 : (∫ ω, f ω ∂ν) = ∫ ω in ⋃ j ∈ (Finset.univ : Finset (Fin J)), S j, f ω ∂ν := by
      rw [← setIntegral_univ]
      refine setIntegral_congr_set ?_
      simpa using hU_ae.symm
    rw [h1, integral_biUnion_finset Finset.univ (fun j _ => hSm j)
      (fun i _ j _ hij => hdisj hij) (fun j _ => hf.integrableOn)]
  -- Integrability of `‖aCoarse‖²` and `‖a - aCoarse‖²`:
  have haCoarse_int : Integrable aCoarse ν :=
    integrable_finset_sum Finset.univ fun j _ =>
      (integrableOn_const (hs := (measure_lt_top ν (S j)).ne)).integrable_indicator (hSm j)
  have haCoarse2_int : Integrable (fun ω => ‖aCoarse ω‖ ^ 2) ν := by
    have hbdd : ∀ ω, ‖aCoarse ω‖ ^ 2 ≤ ∑ j : Fin J, ‖avg j‖ ^ 2 := fun ω => by
      by_cases hmem : ∃ j, ω ∈ S j
      · obtain ⟨j, hj⟩ := hmem
        rw [hcoarse_val j ω hj]
        exact Finset.single_le_sum (f := fun j => ‖avg j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      · push_neg at hmem
        have h0 : aCoarse ω = 0 := Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hmem j) _
        rw [h0, norm_zero, zero_pow two_ne_zero]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine Integrable.mono' (integrable_const (∑ j : Fin J, ‖avg j‖ ^ 2)) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((haCoarse_int.aestronglyMeasurable.norm).pow 2)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbdd ω
  have hexcess_int : Integrable (fun ω => ‖a ω - aCoarse ω‖ ^ 2) ν := by
    refine Integrable.mono' ((ha2.add haCoarse2_int).const_mul 2) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact (((ha.sub haCoarse_int).aestronglyMeasurable.norm).pow 2)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖a ω - aCoarse ω‖ ≤ ‖a ω‖ + ‖aCoarse ω‖ := norm_sub_le _ _
      have h2 : ‖a ω - aCoarse ω‖ ^ 2 ≤ (‖a ω‖ + ‖aCoarse ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      change ‖a ω - aCoarse ω‖ ^ 2 ≤ 2 * (‖a ω‖ ^ 2 + ‖aCoarse ω‖ ^ 2)
      nlinarith [sq_nonneg (‖a ω‖ - ‖aCoarse ω‖)]
  -- Pythagorean identity on each cell `S j`:
  have hcell_pyth : ∀ j : Fin J,
      (∫ ω in S j, ‖a ω‖ ^ 2 ∂ν) =
        (∫ ω in S j, ‖aCoarse ω‖ ^ 2 ∂ν) + (∫ ω in S j, ‖a ω - aCoarse ω‖ ^ 2 ∂ν) := fun j => by
    by_cases hμ0 : ν.real (S j) = 0
    · have hm0 : ν (S j) = 0 := (ENNReal.toReal_eq_zero_iff _).mp hμ0 |>.resolve_right (hS_ne_top j)
      simp [Measure.restrict_eq_zero.mpr hm0]
    · have hpt : ∀ ω ∈ S j,
          ‖a ω‖ ^ 2 = ‖aCoarse ω‖ ^ 2 + ‖a ω - aCoarse ω‖ ^ 2 +
            2 * ((a ω - avg j) * starRingEnd ℂ (avg j)).re := fun ω hω => by
        rw [hcoarse_val j ω hω]
        have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hsq (a ω), hsq (avg j), hsq (a ω - avg j)]
        simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      have hcross_int : IntegrableOn (fun ω => 2 * ((a ω - avg j) * starRingEnd ℂ (avg j)).re) (S j) ν := by
        have h1 : IntegrableOn (fun ω => (a ω - avg j) * starRingEnd ℂ (avg j)) (S j) ν :=
          (ha.integrableOn.sub (integrableOn_const (hs := (measure_lt_top ν (S j)).ne))).mul_const _
        exact (Complex.reCLM.integrable_comp h1).const_mul 2
      have hcross_zero : (∫ ω in S j, 2 * ((a ω - avg j) * starRingEnd ℂ (avg j)).re ∂ν) = 0 := by
        have hsub0 : (∫ ω in S j, (a ω - avg j) ∂ν) = 0 := by
          rw [integral_sub ha.integrableOn (integrableOn_const (C := avg j) (hs := (measure_lt_top ν (S j)).ne)),
            setIntegral_const, Complex.real_smul]
          dsimp only [avg]; rw [if_neg hμ0]
          have hμc : (ν.real (S j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ0
          rw [← mul_assoc, mul_inv_cancel₀ hμc, one_mul, sub_self]
        have hmul0 : (∫ ω in S j, (a ω - avg j) * starRingEnd ℂ (avg j) ∂ν) = 0 := by
          rw [integral_mul_const, hsub0, zero_mul]
        rw [integral_const_mul]
        have hre : (∫ ω in S j, ((a ω - avg j) * starRingEnd ℂ (avg j)).re ∂ν) =
            (∫ ω in S j, (a ω - avg j) * starRingEnd ℂ (avg j) ∂ν).re := by
          simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm
            ((ha.integrableOn.sub (integrableOn_const (C := avg j) (hs := (measure_lt_top ν (S j)).ne))).mul_const _))
        rw [hre, hmul0, Complex.zero_re, mul_zero]
      rw [setIntegral_congr_fun (hSm j) hpt,
        integral_add (f := fun ω => ‖aCoarse ω‖ ^ 2 + ‖a ω - aCoarse ω‖ ^ 2)
          (haCoarse2_int.integrableOn.add hexcess_int.integrableOn) hcross_int,
        integral_add haCoarse2_int.integrableOn hexcess_int.integrableOn, hcross_zero, add_zero]
  refine ⟨integral_nonneg fun _ => sq_nonneg _, ?_, fun L d hL hd hosc => ?_⟩
  · dsimp only [excess]
    rw [hint_split _ ha2, hint_split _ haCoarse2_int, hint_split _ hexcess_int, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hcell_pyth j
  · have hcell_le : ∀ j : Fin J,
        (∫ ω in S j, ‖a ω - aCoarse ω‖ ^ 2 ∂ν) ≤ (L * d) ^ 2 * ν.real (S j) := fun j => by
      by_cases hμ0 : ν.real (S j) = 0
      · have hm0 : ν (S j) = 0 := (ENNReal.toReal_eq_zero_iff _).mp hμ0 |>.resolve_right (hS_ne_top j)
        simp [Measure.restrict_eq_zero.mpr hm0, hμ0]
      · have hμpos : 0 < ν.real (S j) := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ0)
        have hpt : ∀ ω ∈ S j, ‖a ω - aCoarse ω‖ ^ 2 ≤ (L * d) ^ 2 := fun ω hω => by
          rw [hcoarse_val j ω hω]
          have hnorm : ‖a ω - avg j‖ ≤ L * d := by
            have heq : a ω - avg j = (ν.real (S j) : ℂ)⁻¹ * ∫ ω' in S j, (a ω - a ω') ∂ν := by
              rw [integral_sub (integrableOn_const (C := a ω) (hs := (measure_lt_top ν (S j)).ne)) ha.integrableOn,
                setIntegral_const, Complex.real_smul, mul_sub]
              have hμc : (ν.real (S j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ0
              dsimp only [avg]; rw [if_neg hμ0, ← mul_assoc, inv_mul_cancel₀ hμc, one_mul]
            rw [heq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hμpos.le]
            have hint_le : ‖∫ ω' in S j, (a ω - a ω') ∂ν‖ ≤ (L * d) * ν.real (S j) := by
              calc ‖∫ ω' in S j, (a ω - a ω') ∂ν‖
                  ≤ ∫ ω' in S j, ‖a ω - a ω'‖ ∂ν := norm_integral_le_integral_norm _
                _ ≤ ∫ _ in S j, (L * d) ∂ν :=
                    setIntegral_mono_on ((integrableOn_const (C := a ω) (hs := (measure_lt_top ν (S j)).ne)).sub ha.integrableOn).norm
                      (integrableOn_const (C := L * d) (hs := (measure_lt_top ν (S j)).ne)) (hSm j) fun ω' hω' => hosc j ω hω ω' hω'
                _ = (L * d) * ν.real (S j) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
            calc (ν.real (S j))⁻¹ * ‖∫ ω' in S j, (a ω - a ω') ∂ν‖
                ≤ (ν.real (S j))⁻¹ * ((L * d) * ν.real (S j)) :=
                  mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hμpos.le)
              _ = L * d := by field_simp [hμpos.ne']
          exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        calc ∫ ω in S j, ‖a ω - aCoarse ω‖ ^ 2 ∂ν
            ≤ ∫ _ in S j, (L * d) ^ 2 ∂ν :=
              setIntegral_mono_on hexcess_int.integrableOn
                (integrableOn_const (C := (L * d) ^ 2) (hs := (measure_lt_top ν (S j)).ne)) (hSm j) hpt
          _ = (L * d) ^ 2 * ν.real (S j) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    dsimp only [excess]
    rw [hint_split _ hexcess_int]
    calc ∑ j : Fin J, ∫ ω in S j, ‖a ω - aCoarse ω‖ ^ 2 ∂ν
        ≤ ∑ j : Fin J, (L * d) ^ 2 * ν.real (S j) := Finset.sum_le_sum fun j _ => hcell_le j
      _ = (L * d) ^ 2 * ∑ j : Fin J, ν.real (S j) := by rw [Finset.mul_sum]
      _ = (L * d) ^ 2 * ν.real Set.univ := by
          congr 1
          have hsum_meas : (∑ j : Fin J, ν.real (S j)) = ν.real (⋃ j ∈ (Finset.univ : Finset (Fin J)), S j) := by
            unfold Measure.real
            rw [measure_biUnion_finset (fun i _ j _ hij => hdisj hij) (fun j _ => hSm j),
              ENNReal.toReal_sum fun j _ => hS_ne_top j]
          rw [hsum_meas]
          unfold Measure.real
          congr 1
          exact measure_congr (by simpa using hU_ae)

end NormalizerAndCoarsening

/-! ### Part 4: Head-Independent `H^s` Embedding, Binomial Normalizer Derivatives, and `NativeChartBounds` -/

section NativeChartBounds

/-- Head-independent `L^∞` embedding for `evalHead4Real lam u` at Sobolev order `s ≥ 2`. -/
theorem evalHead4Real_abs_le {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s) :
    ∃ C_emb : ℝ, 0 < C_emb ∧ ∀ (h : ℕ) (u : HeadIdx4 h → ℝ) (xs : Fin 4 → ℝ),
      (∀ i, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
      |evalHead4Real lam u xs| ≤ C_emb * Real.sqrt (∑ m : HeadIdx4 h, (stdWeight s m.val) ^ 2 * (u m) ^ 2) := by
  -- Summability of `∑' n : ℕ, ((n + 1 : ℝ) ^ (s - 1)) ^ (-2)` since `s ≥ 2` (`2 * (s - 1) ≥ 2 > 1`)!
  have h1d_sum : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ (s - 1))⁻¹ ^ 2) := by
    have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ (2 * (s - 1)))⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by omega : 1 < 2 * (s - 1))
    have hshift : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (2 * (s - 1)))⁻¹) :=
      hnat.comp_injective Nat.succ_injective
    refine hshift.congr fun n => ?_
    rw [inv_pow, ← pow_mul, mul_comm (s - 1) 2, Nat.cast_add, Nat.cast_one]
  let S1 := ∑' n : ℕ, (((n : ℝ) + 1) ^ (s - 1))⁻¹ ^ 2
  have hS1_nn : 0 ≤ S1 := tsum_nonneg fun _ => sq_nonneg _
  let C_emb := (qHermiteConst lam) ^ 4 * Real.sqrt (S1 ^ 4) + 1
  have hC_pos : 0 < C_emb := by positivity
  refine ⟨C_emb, hC_pos, fun h u xs hxs => ?_⟩
  -- Cauchy–Schwarz on `∑ m : HeadIdx4 h, (|orthoBasis4 lam m.val xs| / stdWeight s m.val) * (stdWeight s m.val * |u m|)`
  have htri : |evalHead4Real lam u xs| ≤
      ∑ m : HeadIdx4 h, (|orthoBasis4 lam m.val xs| / stdWeight s m.val) * (stdWeight s m.val * |u m|) := by
    unfold evalHead4Real
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    have hw_ne := (stdWeight_pos s m.val).ne'
    rw [abs_mul]; field_simp [hw_ne]; exact le_rfl
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun m : HeadIdx4 h => |orthoBasis4 lam m.val xs| / stdWeight s m.val)
    (fun m : HeadIdx4 h => stdWeight s m.val * |u m|)
  have hwt_sq : (∑ m : HeadIdx4 h, (|orthoBasis4 lam m.val xs| / stdWeight s m.val) ^ 2) ≤
      ((qHermiteConst lam) ^ 4) ^ 2 * S1 ^ 4 := by
    have hpt : ∀ m : HeadIdx4 h, (|orthoBasis4 lam m.val xs| / stdWeight s m.val) ^ 2 ≤
        ((qHermiteConst lam) ^ 4) ^ 2 * ∏ i : Fin 4, (((m.val i : ℝ) + 1) ^ (s - 1))⁻¹ ^ 2 := fun m => by
      have hb : |orthoBasis4 lam m.val xs| ≤ (qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((m.val i : ℝ) + 1) := by
        unfold orthoBasis4; rw [Finset.abs_prod]
        calc ∏ i : Fin 4, |orthoQHermite lam (m.val i) (xs i)|
            ≤ ∏ i : Fin 4, (qHermiteConst lam * ((m.val i : ℝ) + 1)) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => orthoQHermite_abs_le hl (m.val i) (hxs i)
          _ = (qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((m.val i : ℝ) + 1) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      have hdiv : |orthoBasis4 lam m.val xs| / stdWeight s m.val ≤
          (qHermiteConst lam) ^ 4 * ∏ i : Fin 4, (((m.val i : ℝ) + 1) ^ (s - 1))⁻¹ := by
        rw [div_le_iff₀ (stdWeight_pos s m.val)]
        refine hb.trans_eq ?_
        unfold stdWeight
        rw [mul_assoc, ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun i _ => ?_
        have hpos : (0 : ℝ) < (m.val i : ℝ) + 1 := by positivity
        have hpow : ((m.val i : ℝ) + 1) ^ s = ((m.val i : ℝ) + 1) ^ (s - 1) * ((m.val i : ℝ) + 1) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hpow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hpos.ne'), one_mul]
      calc (|orthoBasis4 lam m.val xs| / stdWeight s m.val) ^ 2
          ≤ ((qHermiteConst lam) ^ 4 * ∏ i : Fin 4, (((m.val i : ℝ) + 1) ^ (s - 1))⁻¹) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (stdWeight_pos s m.val).le) hdiv 2
        _ = ((qHermiteConst lam) ^ 4) ^ 2 * ∏ i : Fin 4, (((m.val i : ℝ) + 1) ^ (s - 1))⁻¹ ^ 2 := by
            rw [mul_pow, Finset.prod_pow]
    calc ∑ m : HeadIdx4 h, (|orthoBasis4 lam m.val xs| / stdWeight s m.val) ^ 2
        ≤ ∑ m : HeadIdx4 h, ((qHermiteConst lam) ^ 4) ^ 2 * ∏ i : Fin 4, (((m.val i : ℝ) + 1) ^ (s - 1))⁻¹ ^ 2 :=
          Finset.sum_le_sum fun m _ => hpt m
      _ = ((qHermiteConst lam) ^ 4) ^ 2 * ∑ m : HeadIdx4 h, ∏ i : Fin 4, (((m.val i : ℝ) + 1) ^ (s - 1))⁻¹ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((qHermiteConst lam) ^ 4) ^ 2 * S1 ^ 4 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          let emb : HeadIdx4 h → (Fin 4 → Fin (h + 1)) := fun n i =>
            ⟨n.val i, Nat.lt_succ_of_le (le_trans
              (Finset.single_le_sum (f := fun j : Fin 4 => n.val j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
              (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp n.property))⟩
          have hemb_inj : Function.Injective emb := fun n₁ n₂ heq =>
            Subtype.ext (funext fun i => congrArg Fin.val (congrFun heq i))
          let g (b : ℕ) : ℝ := (((b : ℝ) + 1) ^ (s - 1))⁻¹ ^ 2
          calc ∑ m : HeadIdx4 h, ∏ i : Fin 4, g (m.val i)
              = ∑ x ∈ Finset.univ.image emb, ∏ i : Fin 4, g (x i).val :=
                (Finset.sum_image (f := fun x : Fin 4 → Fin (h + 1) => ∏ i : Fin 4, g (x i).val)
                  fun _ _ _ _ heq => hemb_inj heq).symm
            _ ≤ ∑ x : Fin 4 → Fin (h + 1), ∏ i : Fin 4, g (x i).val :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
                  Finset.prod_nonneg fun _ _ => sq_nonneg _
            _ = ∏ _i : Fin 4, ∑ b : Fin (h + 1), g b.val :=
                (Fintype.prod_sum fun (_ : Fin 4) (b : Fin (h + 1)) => g b.val).symm
            _ ≤ ∏ _i : Fin 4, S1 := Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) fun _ _ => by
                rw [Fin.sum_univ_eq_sum_range (f := g) (h + 1)]
                exact h1d_sum.sum_le_tsum _ fun _ _ => sq_nonneg _
            _ = S1 ^ 4 := by rw [Finset.prod_const, Finset.card_fin]
  have hu_eq : (∑ m : HeadIdx4 h, (stdWeight s m.val * |u m|) ^ 2) =
      ∑ m : HeadIdx4 h, (stdWeight s m.val) ^ 2 * (u m) ^ 2 :=
    Finset.sum_congr rfl fun m _ => by rw [mul_pow, sq_abs]
  rw [hu_eq] at hcs
  have hsum_nn : 0 ≤ ∑ m : HeadIdx4 h, (|orthoBasis4 lam m.val xs| / stdWeight s m.val) * (stdWeight s m.val * |u m|) :=
    Finset.sum_nonneg fun m _ => mul_nonneg (div_nonneg (abs_nonneg _) (stdWeight_pos s m.val).le)
      (mul_nonneg (stdWeight_pos s m.val).le (abs_nonneg _))
  refine htri.trans ?_
  calc ∑ m : HeadIdx4 h, _
      = Real.sqrt ((∑ m : HeadIdx4 h, _) ^ 2) := (Real.sqrt_sq hsum_nn).symm
    _ ≤ Real.sqrt ((((qHermiteConst lam) ^ 4) ^ 2 * S1 ^ 4) * ∑ m : HeadIdx4 h, (stdWeight s m.val) ^ 2 * (u m) ^ 2) :=
        Real.sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_right hwt_sq (Finset.sum_nonneg fun _ _ => by positivity)))
    _ = ((qHermiteConst lam) ^ 4 * Real.sqrt (S1 ^ 4)) * Real.sqrt (∑ m : HeadIdx4 h, (stdWeight s m.val) ^ 2 * (u m) ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (qHermiteConst_pos hl).le _)]
    _ ≤ C_emb * Real.sqrt (∑ m : HeadIdx4 h, (stdWeight s m.val) ^ 2 * (u m) ^ 2) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_emb]; linarith) (Real.sqrt_nonneg _)

set_option maxHeartbeats 2400000 in
/-- Head-independent sup-norm bounds for `fullDressedHead4`, `nativeFullAComplex`, and `nativeFullBComplex`
at Sobolev order `s ≥ 2` (eq. (6) of the native return). -/
theorem nativeFullAB_head_uniform_bounds {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s) :
    ∃ A_s B_s : ℝ, 0 < A_s ∧ 0 < B_s ∧
      ∀ (h : ℕ) (θ : ℝ), 0 ≤ θ → ∀ (ξ : HeadIdx4 h → ℂ) (x z y t : ℝ),
        x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        t ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        ‖nativeFullAComplex hl θ ξ (x, z) (y, t)‖ ≤ A_s * hsNorm s ξ ∧
        nativeFullBComplex hl θ ξ (x, z) (y, t) ≤ B_s * (hsNorm s ξ) ^ 2 := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  obtain ⟨C_emb, hCemb, hemb⟩ := evalHead4Real_abs_le hl hs
  let R₁ := (1 + chebR lam) / 2
  have hR₁ : 1 < R₁ := by dsimp only [R₁]; linarith [chebR_gt_one hl]
  have hRlt : R₁ < chebR lam := by dsimp only [R₁]; linarith [chebR_gt_one hl]
  have hR0 : 0 < chebR lam := lt_trans zero_lt_one (chebR_gt_one hl)
  let cG4 := nativeG4_chebRep hl
  have hG4_nn : 0 ≤ cG4.norm := cG4.norm_nonneg hR0.le
  let M4 := markovChebFactor lam 4 R₁ (chebR lam) * (nativeQCumulant_chebRep hl 4).norm
  let M6 := markovChebFactor lam 6 R₁ (chebR lam) * (nativeOmegaRaw_chebRep hl).norm
  have hM4_nn : 0 ≤ M4 := mul_nonneg (markovChebFactor_nonneg hl 4 (by linarith) hR0)
    ((nativeQCumulant_chebRep hl 4).norm_nonneg hR0.le)
  have hM6_nn : 0 ≤ M6 := mul_nonneg (markovChebFactor_nonneg hl 6 (by linarith) hR0)
    ((nativeOmegaRaw_chebRep hl).norm_nonneg hR0.le)
  let CD := cG4.norm * C_emb
  have hCD_nn : 0 ≤ CD := mul_nonneg hG4_nn hCemb.le
  let A_s := 8 * (2 + M4) * CD + 1
  let B_s := 16 * (1 + 2 * M4 + M6) * CD ^ 2 + 1
  refine ⟨A_s, B_s, by positivity, by positivity, fun h θ hθ ξ x z y t hx hz hy ht => ?_⟩
  let u_re : HeadIdx4 h → ℝ := fun m => (ξ m).re
  let u_im : HeadIdx4 h → ℝ := fun m => (ξ m).im
  let n_re := Real.sqrt (∑ m : HeadIdx4 h, (stdWeight s m.val) ^ 2 * (u_re m) ^ 2)
  let n_im := Real.sqrt (∑ m : HeadIdx4 h, (stdWeight s m.val) ^ 2 * (u_im m) ^ 2)
  have hnorm_sum : n_re ^ 2 + n_im ^ 2 = hsNormSq s ξ := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity), ← Finset.sum_add_distrib]
    unfold hsNormSq; refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only [u_re, u_im]; ring
  have hre_le : n_re ≤ hsNorm s ξ := by
    have hsq : n_re ^ 2 ≤ hsNormSq s ξ := by linarith [sq_nonneg n_im]
    exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have him_le : n_im ≤ hsNorm s ξ := by
    have hsq : n_im ^ 2 ≤ hsNormSq s ξ := by linarith [sq_nonneg n_re]
    exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hdress_bd : ∀ (u : HeadIdx4 h → ℝ) (x₀ x₁ x₂ x₃ : ℝ),
      x₀ ∈ I → x₁ ∈ I → x₂ ∈ I → x₃ ∈ I →
      |fullDressedHead4 lam u x₀ x₁ x₂ x₃| ≤
        CD * Real.sqrt (∑ m : HeadIdx4 h, (stdWeight s m.val) ^ 2 * (u m) ^ 2) := fun u x₀ x₁ x₂ x₃ h0 h1 h2 h3 => by
    unfold fullDressedHead4
    rw [abs_mul]
    have h4 : ∀ i : Fin 4, (![x₀, x₁, x₂, x₃] : Fin 4 → ℝ) i ∈ I := fun i => by fin_cases i; exact h0; exact h1; exact h2; exact h3
    have hG := cG4.eval_abs_le hl (chebR_gt_one hl).le h4
    have hE := hemb h u ![x₀, x₁, x₂, x₃] h4
    dsimp only [CD]
    calc |nativeGKernel lam x₀ x₁ * nativeGKernel lam x₁ x₂ * nativeGKernel lam x₂ x₃ * nativeGKernel lam x₃ x₀| *
          |evalHead4Real lam u ![x₀, x₁, x₂, x₃]|
        ≤ cG4.norm * (C_emb * Real.sqrt (∑ m : HeadIdx4 h, (stdWeight s m.val) ^ 2 * (u m) ^ 2)) :=
          mul_le_mul hG hE (abs_nonneg _) hG4_nn
      _ = cG4.norm * C_emb * Real.sqrt (∑ m : HeadIdx4 h, (stdWeight s m.val) ^ 2 * (u m) ^ 2) := by ring
  -- Bound `|nativeFullA hl θ (fullDressedHead4 lam u) (x, z) (y, t)| ≤ 4 * (2 + M4) * CD * n_u`
  obtain ⟨cK4_12, hcK4_12⟩ := markovKernelSubset_chebRep hl ({1, 2} : Finset (Fin 4)) hR₁.le hRlt hθ (nativeQCumulant_chebRep hl 4)
  obtain ⟨cK4_123, hcK4_123⟩ := markovKernelSubset_chebRep hl ({1, 2, 3} : Finset (Fin 4)) hR₁.le hRlt hθ (nativeQCumulant_chebRep hl 4)
  obtain ⟨cK4_013, hcK4_013⟩ := markovKernelSubset_chebRep hl ({0, 1, 3} : Finset (Fin 4)) hR₁.le hRlt hθ (nativeQCumulant_chebRep hl 4)
  obtain ⟨cOm_s, hcOm_s⟩ := markovKernelSubset_chebRep hl ({1, 2, 4, 5} : Finset (Fin 6)) hR₁.le hRlt hθ (nativeOmegaRaw_chebRep hl)
  -- Rigid-parameter bound for any continuous `F` with `|F| ≤ MF` (prevents `whnf` unfolding `fullDressedHead4`)
  have hAB_rigid : ∀ (F : ℝ → ℝ → ℝ → ℝ → ℝ) (MF : ℝ), 0 ≤ MF →
      ContinuousOn (fun xs : Fin 4 → ℝ => F (xs 0) (xs 1) (xs 2) (xs 3)) (Set.pi Set.univ fun _ : Fin 4 => I) →
      (∀ x₀ x₁ x₂ x₃ : ℝ, x₀ ∈ I → x₁ ∈ I → x₂ ∈ I → x₃ ∈ I → |F x₀ x₁ x₂ x₃| ≤ MF) →
      |nativeFullA hl θ F (x, z) (y, t)| ≤ 4 * (2 + M4) * MF ∧
      nativeFullB hl θ F F (x, z) (y, t) ≤ 16 * (1 + 2 * M4 + M6) * MF ^ 2 := by
    intro F MF hMF_nn hFc hFbd
    constructor
    · have h1 : |∫ v, F x v x y ∂μ| ≤ MF := by
        refine abs_integral_le_integral_abs.trans ?_
        have hm1 : Continuous (fun v : ℝ => (![x, v, x, y] : Fin 4 → ℝ)) :=
          continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
        have hle : (∫ v, |F x v x y| ∂μ) ≤ ∫ _v, MF ∂μ :=
          integral_mono_ae (qLaw_integrable_of_continuousOn hl ((hFc.comp hm1.continuousOn
              fun v hv i _ => by fin_cases i; exact hx; exact hv; exact hx; exact hy).congr fun _ _ => rfl).abs)
            (integrable_const MF) ((qLaw_ae_mem_Icc hl).mono fun v hv => hFbd x v x y hx hv hx hy)
        simpa using hle
      have h2 : |∫ v, F x y v y ∂μ| ≤ MF := by
        refine abs_integral_le_integral_abs.trans ?_
        have hm2 : Continuous (fun v : ℝ => (![x, y, v, y] : Fin 4 → ℝ)) :=
          continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
        have hle : (∫ v, |F x y v y| ∂μ) ≤ ∫ _v, MF ∂μ :=
          integral_mono_ae (qLaw_integrable_of_continuousOn hl ((hFc.comp hm2.continuousOn
              fun v hv i _ => by fin_cases i; exact hx; exact hy; exact hv; exact hy).congr fun _ _ => rfl).abs)
            (integrable_const MF) ((qLaw_ae_mem_Icc hl).mono fun v hv => hFbd x y v y hx hy hv hy)
        simpa using hle
      have h3 : |∫ u', ∫ v', F x u' v' y * markovKernelSubset hl {1, 2} θ (nativeQCumulantDensity hl) ![z, u', v', t] ∂μ ∂μ| ≤
          M4 * MF := by
        have hc3 : ContinuousOn (fun p : ℝ × ℝ => F x p.1 p.2 y * markovKernelSubset hl {1, 2} θ (nativeQCumulantDensity hl) ![z, p.1, p.2, t]) (I ×ˢ I) := by
          have hm1 : Continuous (fun p : ℝ × ℝ => (![x, p.1, p.2, y] : Fin 4 → ℝ)) := continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
          have hm2 : Continuous (fun p : ℝ × ℝ => (![z, p.1, p.2, t] : Fin 4 → ℝ)) := continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
          exact ((hFc.comp hm1.continuousOn fun p hp i _ => by fin_cases i; exact hx; exact hp.1; exact hp.2; exact hy).congr fun _ _ => rfl).mul
            (((cK4_12.continuousOn_Icc hl hR₁).comp hm2.continuousOn fun p hp i _ => by fin_cases i; exact hz; exact hp.1; exact hp.2; exact ht).congr fun _ _ => rfl)
        refine abs_integral_le_integral_abs.trans ?_
        have hle : (∫ u', |∫ v', F x u' v' y * markovKernelSubset hl {1, 2} θ (nativeQCumulantDensity hl) ![z, u', v', t] ∂μ| ∂μ) ≤
            ∫ _u', M4 * MF ∂μ := by
          refine integral_mono_ae (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hc3).abs)
            (integrable_const _) ((qLaw_ae_mem_Icc hl).mono fun u' hu' => ?_)
          refine abs_integral_le_integral_abs.trans ?_
          have hle2 : (∫ v', |F x u' v' y * markovKernelSubset hl {1, 2} θ (nativeQCumulantDensity hl) ![z, u', v', t]| ∂μ) ≤
              ∫ _v', M4 * MF ∂μ := by
            refine integral_mono_ae
              (qLaw_integrable_of_continuousOn hl (hc3.comp (continuous_const.prodMk continuous_id).continuousOn fun v' hv' => ⟨hu', hv'⟩).abs)
              (integrable_const _) ((qLaw_ae_mem_Icc hl).mono fun v' hv' => ?_)
            dsimp only
            rw [abs_mul]
            have hk := (cK4_12.eval_abs_le hl hR₁.le (xs := ![z, u', v', t]) (fun i => by fin_cases i; exact hz; exact hu'; exact hv'; exact ht)).trans hcK4_12
            calc |F x u' v' y| * |markovKernelSubset hl {1, 2} θ (nativeQCumulantDensity hl) ![z, u', v', t]|
                ≤ MF * M4 := mul_le_mul (hFbd x u' v' y hx hu' hv' hy) hk (abs_nonneg _) hMF_nn
              _ = M4 * MF := mul_comm _ _
          simpa using hle2
        simpa using hle
      unfold nativeFullA
      dsimp only
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have htri : |(∫ v, F x v x y ∂μ) + (∫ v, F x y v y ∂μ) +
          ∫ u', ∫ v', F x u' v' y * markovKernelSubset hl {1, 2} θ (nativeQCumulantDensity hl) ![z, u', v', t] ∂μ ∂μ| ≤
          |∫ v, F x v x y ∂μ| + |∫ v, F x y v y ∂μ| +
          |∫ u', ∫ v', F x u' v' y * markovKernelSubset hl {1, 2} θ (nativeQCumulantDensity hl) ![z, u', v', t] ∂μ ∂μ| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      refine (mul_le_mul_of_nonneg_left htri (by norm_num)).trans ?_
      linarith [h1, h2, h3]
    · have hI : (∫ x₁, ∫ x₂, F x x₁ x₂ y * F x x₁ x₂ y ∂μ ∂μ) ≤ MF ^ 2 := by
        have hc : ContinuousOn (fun p : ℝ × ℝ => F x p.1 p.2 y * F x p.1 p.2 y) (I ×ˢ I) := by
          have hm : Continuous (fun p : ℝ × ℝ => (![x, p.1, p.2, y] : Fin 4 → ℝ)) := continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
          have h1 : ContinuousOn (fun p : ℝ × ℝ => F x p.1 p.2 y) (I ×ˢ I) :=
            (hFc.comp hm.continuousOn fun (p : ℝ × ℝ) (hp : p ∈ I ×ˢ I) i _ => by fin_cases i; exact hx; exact hp.1; exact hp.2; exact hy).congr fun _ _ => rfl
          exact h1.mul h1
        have hle : (∫ x₁, ∫ x₂, F x x₁ x₂ y * F x x₁ x₂ y ∂μ ∂μ) ≤ ∫ _x₁, MF ^ 2 ∂μ := by
          refine integral_mono_ae (qLaw_integrable_of_continuousOn hl
              (qLaw_integral_continuousOn hl isCompact_Icc (g := fun x₁ x₂ => F x x₁ x₂ y * F x x₁ x₂ y) hc))
            (integrable_const _) ((qLaw_ae_mem_Icc hl).mono fun x₁ hx₁ => ?_)
          have hle2 : (∫ x₂, F x x₁ x₂ y * F x x₁ x₂ y ∂μ) ≤ ∫ _x₂, MF ^ 2 ∂μ := by
            refine integral_mono_ae
              (qLaw_integrable_of_continuousOn hl (hc.comp (continuous_const.prodMk continuous_id).continuousOn fun x₂ hx₂ => ⟨hx₁, hx₂⟩))
              (integrable_const _) ((qLaw_ae_mem_Icc hl).mono fun x₂ hx₂ => ?_)
            dsimp only
            calc F x x₁ x₂ y * F x x₁ x₂ y ≤ |F x x₁ x₂ y * F x x₁ x₂ y| := le_abs_self _
              _ = |F x x₁ x₂ y| * |F x x₁ x₂ y| := abs_mul _ _
              _ ≤ MF ^ 2 := by rw [sq]; exact mul_le_mul (hFbd x x₁ x₂ y hx hx₁ hx₂ hy) (hFbd x x₁ x₂ y hx hx₁ hx₂ hy) (abs_nonneg _) hMF_nn
          simpa using hle2
        simpa using hle
      have hA1 : (∫ x₁, ∫ x₂, ∫ y₁, F x x₁ x₂ y * F x y₁ x₂ y *
            markovKernelSubset hl {1, 2, 3} θ (nativeQCumulantDensity hl) ![z, x₁, x₂, y₁] ∂μ ∂μ ∂μ) ≤ M4 * MF ^ 2 := by
        have hc : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => F x q.1.1 q.1.2 y * F x q.2 q.1.2 y *
            markovKernelSubset hl {1, 2, 3} θ (nativeQCumulantDensity hl) ![z, q.1.1, q.1.2, q.2]) ((I ×ˢ I) ×ˢ I) := by
          have hm1 : Continuous (fun q : (ℝ × ℝ) × ℝ => (![x, q.1.1, q.1.2, y] : Fin 4 → ℝ)) := continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
          have hm2 : Continuous (fun q : (ℝ × ℝ) × ℝ => (![x, q.2, q.1.2, y] : Fin 4 → ℝ)) := continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
          have hm3 : Continuous (fun q : (ℝ × ℝ) × ℝ => (![z, q.1.1, q.1.2, q.2] : Fin 4 → ℝ)) := continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
          exact (((hFc.comp hm1.continuousOn fun q hq i _ => by fin_cases i; exact hx; exact hq.1.1; exact hq.1.2; exact hy).congr fun _ _ => rfl).mul
            ((hFc.comp hm2.continuousOn fun q hq i _ => by fin_cases i; exact hx; exact hq.2; exact hq.1.2; exact hy).congr fun _ _ => rfl)).mul
            (((cK4_123.continuousOn_Icc hl hR₁).comp hm3.continuousOn fun q hq i _ => by fin_cases i; exact hz; exact hq.1.1; exact hq.1.2; exact hq.2).congr fun _ _ => rfl)
        have hc2 := qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc)
          (g := fun p y₁ => F x p.1 p.2 y * F x y₁ p.2 y * markovKernelSubset hl {1, 2, 3} θ (nativeQCumulantDensity hl) ![z, p.1, p.2, y₁]) hc
        have hc1 := qLaw_integral_continuousOn hl isCompact_Icc
          (g := fun x₁ x₂ => ∫ y₁, F x x₁ x₂ y * F x y₁ x₂ y * markovKernelSubset hl {1, 2, 3} θ (nativeQCumulantDensity hl) ![z, x₁, x₂, y₁] ∂μ) hc2
        have hle1 : (∫ x₁, ∫ x₂, ∫ y₁, F x x₁ x₂ y * F x y₁ x₂ y *
              markovKernelSubset hl {1, 2, 3} θ (nativeQCumulantDensity hl) ![z, x₁, x₂, y₁] ∂μ ∂μ ∂μ) ≤ ∫ _x₁, M4 * MF ^ 2 ∂μ := by
          refine integral_mono_ae (qLaw_integrable_of_continuousOn hl hc1) (integrable_const _)
            ((qLaw_ae_mem_Icc hl).mono fun x₁ hx₁ => ?_)
          have hle2 : (∫ x₂, ∫ y₁, F x x₁ x₂ y * F x y₁ x₂ y *
                markovKernelSubset hl {1, 2, 3} θ (nativeQCumulantDensity hl) ![z, x₁, x₂, y₁] ∂μ ∂μ) ≤ ∫ _x₂, M4 * MF ^ 2 ∂μ := by
            refine integral_mono_ae (qLaw_integrable_of_continuousOn hl
                (hc2.comp (continuous_const.prodMk continuous_id).continuousOn fun x₂ hx₂ => ⟨hx₁, hx₂⟩))
              (integrable_const _) ((qLaw_ae_mem_Icc hl).mono fun x₂ hx₂ => ?_)
            have hle3 : (∫ y₁, F x x₁ x₂ y * F x y₁ x₂ y *
                  markovKernelSubset hl {1, 2, 3} θ (nativeQCumulantDensity hl) ![z, x₁, x₂, y₁] ∂μ) ≤ ∫ _y₁, M4 * MF ^ 2 ∂μ := by
              refine integral_mono_ae (qLaw_integrable_of_continuousOn hl
                  (hc.comp (continuous_const (y := (x₁, x₂)).prodMk continuous_id).continuousOn fun y₁ hy₁ => ⟨⟨hx₁, hx₂⟩, hy₁⟩))
                (integrable_const _) ((qLaw_ae_mem_Icc hl).mono fun y₁ hy₁ => ?_)
              dsimp only
              have hk := (cK4_123.eval_abs_le hl hR₁.le (xs := ![z, x₁, x₂, y₁]) (fun i => by fin_cases i; exact hz; exact hx₁; exact hx₂; exact hy₁)).trans hcK4_123
              calc _ ≤ |F x x₁ x₂ y * F x y₁ x₂ y * markovKernelSubset hl {1, 2, 3} θ (nativeQCumulantDensity hl) ![z, x₁, x₂, y₁]| := le_abs_self _
                _ = (|F x x₁ x₂ y| * |F x y₁ x₂ y|) * |markovKernelSubset hl {1, 2, 3} θ (nativeQCumulantDensity hl) ![z, x₁, x₂, y₁]| := by rw [abs_mul, abs_mul]
                _ ≤ MF ^ 2 * M4 := mul_le_mul (by rw [sq]; exact mul_le_mul (hFbd x x₁ x₂ y hx hx₁ hx₂ hy) (hFbd x y₁ x₂ y hx hy₁ hx₂ hy) (abs_nonneg _) hMF_nn) hk (abs_nonneg _) (sq_nonneg _)
                _ = M4 * MF ^ 2 := mul_comm _ _
            simpa using hle3
          simpa using hle2
        simpa using hle1
      have hA2 : (∫ x₁, ∫ x₂, ∫ y₂, F x x₁ x₂ y * F x x₁ y₂ y *
            markovKernelSubset hl {0, 1, 3} θ (nativeQCumulantDensity hl) ![x₁, x₂, t, y₂] ∂μ ∂μ ∂μ) ≤ M4 * MF ^ 2 := by
        have hc : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => F x q.1.1 q.1.2 y * F x q.1.1 q.2 y *
            markovKernelSubset hl {0, 1, 3} θ (nativeQCumulantDensity hl) ![q.1.1, q.1.2, t, q.2]) ((I ×ˢ I) ×ˢ I) := by
          have hm1 : Continuous (fun q : (ℝ × ℝ) × ℝ => (![x, q.1.1, q.1.2, y] : Fin 4 → ℝ)) := continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
          have hm2 : Continuous (fun q : (ℝ × ℝ) × ℝ => (![x, q.1.1, q.2, y] : Fin 4 → ℝ)) := continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
          have hm3 : Continuous (fun q : (ℝ × ℝ) × ℝ => (![q.1.1, q.1.2, t, q.2] : Fin 4 → ℝ)) := continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
          exact (((hFc.comp hm1.continuousOn fun q hq i _ => by fin_cases i; exact hx; exact hq.1.1; exact hq.1.2; exact hy).congr fun _ _ => rfl).mul
            ((hFc.comp hm2.continuousOn fun q hq i _ => by fin_cases i; exact hx; exact hq.1.1; exact hq.2; exact hy).congr fun _ _ => rfl)).mul
            (((cK4_013.continuousOn_Icc hl hR₁).comp hm3.continuousOn fun q hq i _ => by fin_cases i; exact hq.1.1; exact hq.1.2; exact ht; exact hq.2).congr fun _ _ => rfl)
        have hc2 := qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc)
          (g := fun p y₂ => F x p.1 p.2 y * F x p.1 y₂ y * markovKernelSubset hl {0, 1, 3} θ (nativeQCumulantDensity hl) ![p.1, p.2, t, y₂]) hc
        have hc1 := qLaw_integral_continuousOn hl isCompact_Icc
          (g := fun x₁ x₂ => ∫ y₂, F x x₁ x₂ y * F x x₁ y₂ y * markovKernelSubset hl {0, 1, 3} θ (nativeQCumulantDensity hl) ![x₁, x₂, t, y₂] ∂μ) hc2
        have hle1 : (∫ x₁, ∫ x₂, ∫ y₂, F x x₁ x₂ y * F x x₁ y₂ y *
              markovKernelSubset hl {0, 1, 3} θ (nativeQCumulantDensity hl) ![x₁, x₂, t, y₂] ∂μ ∂μ ∂μ) ≤ ∫ _x₁, M4 * MF ^ 2 ∂μ := by
          refine integral_mono_ae (qLaw_integrable_of_continuousOn hl hc1) (integrable_const _)
            ((qLaw_ae_mem_Icc hl).mono fun x₁ hx₁ => ?_)
          have hle2 : (∫ x₂, ∫ y₂, F x x₁ x₂ y * F x x₁ y₂ y *
                markovKernelSubset hl {0, 1, 3} θ (nativeQCumulantDensity hl) ![x₁, x₂, t, y₂] ∂μ ∂μ) ≤ ∫ _x₂, M4 * MF ^ 2 ∂μ := by
            refine integral_mono_ae (qLaw_integrable_of_continuousOn hl
                (hc2.comp (continuous_const.prodMk continuous_id).continuousOn fun x₂ hx₂ => ⟨hx₁, hx₂⟩))
              (integrable_const _) ((qLaw_ae_mem_Icc hl).mono fun x₂ hx₂ => ?_)
            have hle3 : (∫ y₂, F x x₁ x₂ y * F x x₁ y₂ y *
                  markovKernelSubset hl {0, 1, 3} θ (nativeQCumulantDensity hl) ![x₁, x₂, t, y₂] ∂μ) ≤ ∫ _y₂, M4 * MF ^ 2 ∂μ := by
              refine integral_mono_ae (qLaw_integrable_of_continuousOn hl
                  (hc.comp (continuous_const (y := (x₁, x₂)).prodMk continuous_id).continuousOn fun y₂ hy₂ => ⟨⟨hx₁, hx₂⟩, hy₂⟩))
                (integrable_const _) ((qLaw_ae_mem_Icc hl).mono fun y₂ hy₂ => ?_)
              dsimp only
              have hk := (cK4_013.eval_abs_le hl hR₁.le (xs := ![x₁, x₂, t, y₂]) (fun i => by fin_cases i; exact hx₁; exact hx₂; exact ht; exact hy₂)).trans hcK4_013
              calc _ ≤ |F x x₁ x₂ y * F x x₁ y₂ y * markovKernelSubset hl {0, 1, 3} θ (nativeQCumulantDensity hl) ![x₁, x₂, t, y₂]| := le_abs_self _
                _ = (|F x x₁ x₂ y| * |F x x₁ y₂ y|) * |markovKernelSubset hl {0, 1, 3} θ (nativeQCumulantDensity hl) ![x₁, x₂, t, y₂]| := by rw [abs_mul, abs_mul]
                _ ≤ MF ^ 2 * M4 := mul_le_mul (by rw [sq]; exact mul_le_mul (hFbd x x₁ x₂ y hx hx₁ hx₂ hy) (hFbd x x₁ y₂ y hx hx₁ hy₂ hy) (abs_nonneg _) hMF_nn) hk (abs_nonneg _) (sq_nonneg _)
                _ = M4 * MF ^ 2 := mul_comm _ _
            simpa using hle3
          simpa using hle2
        simpa using hle1
      have hB : (∫ x₁, ∫ x₂, ∫ y₁, ∫ y₂, F x x₁ x₂ y * F x y₁ y₂ y *
            markovKernelSubset hl {1, 2, 4, 5} θ (nativeOmegaRaw hl) ![z, x₁, x₂, t, y₁, y₂] ∂μ ∂μ ∂μ ∂μ) ≤ M6 * MF ^ 2 := by
        have hc : ContinuousOn (fun xs : Fin 4 → ℝ => F x (xs 0) (xs 1) y * F x (xs 2) (xs 3) y *
            markovKernelSubset hl {1, 2, 4, 5} θ (nativeOmegaRaw hl) ![z, xs 0, xs 1, t, xs 2, xs 3])
            (Set.pi Set.univ fun _ : Fin 4 => I) := by
          have hm1 : Continuous (fun xs : Fin 4 → ℝ => (![x, xs 0, xs 1, y] : Fin 4 → ℝ)) := continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
          have hm2 : Continuous (fun xs : Fin 4 → ℝ => (![x, xs 2, xs 3, y] : Fin 4 → ℝ)) := continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
          have hm3 : Continuous (fun xs : Fin 4 → ℝ => (![z, xs 0, xs 1, t, xs 2, xs 3] : Fin 6 → ℝ)) := continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
          exact (((hFc.comp hm1.continuousOn fun xs hxs i _ => by fin_cases i; exact hx; exact hxs 0 (Set.mem_univ _); exact hxs 1 (Set.mem_univ _); exact hy).congr fun _ _ => rfl).mul
            ((hFc.comp hm2.continuousOn fun xs hxs i _ => by fin_cases i; exact hx; exact hxs 2 (Set.mem_univ _); exact hxs 3 (Set.mem_univ _); exact hy).congr fun _ _ => rfl)).mul
            (((cOm_s.continuousOn_Icc hl hR₁).comp hm3.continuousOn fun xs hxs i _ => by
              fin_cases i; exact hz; exact hxs 0 (Set.mem_univ _); exact hxs 1 (Set.mem_univ _); exact ht;
              exact hxs 2 (Set.mem_univ _); exact hxs 3 (Set.mem_univ _)).congr fun _ _ => rfl)
        rw [← pi_integral_fin4_curried hl (f := fun x₁ x₂ y₁ y₂ => F x x₁ x₂ y * F x y₁ y₂ y *
          markovKernelSubset hl {1, 2, 4, 5} θ (nativeOmegaRaw hl) ![z, x₁, x₂, t, y₁, y₂]) hc]
        have hle : (∫ xs : Fin 4 → ℝ, F x (xs 0) (xs 1) y * F x (xs 2) (xs 3) y *
              markovKernelSubset hl {1, 2, 4, 5} θ (nativeOmegaRaw hl) ![z, xs 0, xs 1, t, xs 2, xs 3]
              ∂(Measure.pi fun _ : Fin 4 => μ)) ≤ ∫ _ : Fin 4 → ℝ, M6 * MF ^ 2 ∂(Measure.pi fun _ : Fin 4 => μ) := by
          refine integral_mono_ae (qLaw_pi_integrable_of_continuousOn hl hc) (integrable_const _)
            ((qLaw_pi_ae_mem_Icc hl 4).mono fun xs hxs => ?_)
          dsimp only
          have hk := (cOm_s.eval_abs_le hl hR₁.le (xs := ![z, xs 0, xs 1, t, xs 2, xs 3]) (fun i => by fin_cases i; exact hz; exact hxs 0; exact hxs 1; exact ht; exact hxs 2; exact hxs 3)).trans hcOm_s
          calc _ ≤ |F x (xs 0) (xs 1) y * F x (xs 2) (xs 3) y * markovKernelSubset hl {1, 2, 4, 5} θ (nativeOmegaRaw hl) ![z, xs 0, xs 1, t, xs 2, xs 3]| := le_abs_self _
            _ = (|F x (xs 0) (xs 1) y| * |F x (xs 2) (xs 3) y|) * |markovKernelSubset hl {1, 2, 4, 5} θ (nativeOmegaRaw hl) ![z, xs 0, xs 1, t, xs 2, xs 3]| := by rw [abs_mul, abs_mul]
            _ ≤ MF ^ 2 * M6 := mul_le_mul (by rw [sq]; exact mul_le_mul (hFbd x (xs 0) (xs 1) y hx (hxs 0) (hxs 1) hy) (hFbd x (xs 2) (xs 3) y hx (hxs 2) (hxs 3) hy) (abs_nonneg _) hMF_nn) hk (abs_nonneg _) (sq_nonneg _)
            _ = M6 * MF ^ 2 := mul_comm _ _
        simpa [Measure.pi_univ] using hle
      unfold nativeFullB
      dsimp only
      linarith [hI, hA1, hA2, hB]
  have hA_real : ∀ (u : HeadIdx4 h → ℝ),
      |nativeFullA hl θ (fullDressedHead4 lam u) (x, z) (y, t)| ≤
        4 * (2 + M4) * (CD * Real.sqrt (∑ m : HeadIdx4 h, (stdWeight s m.val) ^ 2 * (u m) ^ 2)) := fun u =>
    (hAB_rigid (fullDressedHead4 lam u) _ (mul_nonneg hCD_nn (Real.sqrt_nonneg _))
      (fullDressedHead4_continuousOn hl u) (hdress_bd u)).1
  have hB_real : ∀ (u : HeadIdx4 h → ℝ),
      nativeFullB hl θ (fullDressedHead4 lam u) (fullDressedHead4 lam u) (x, z) (y, t) ≤
        16 * (1 + 2 * M4 + M6) * (CD * Real.sqrt (∑ m : HeadIdx4 h, (stdWeight s m.val) ^ 2 * (u m) ^ 2)) ^ 2 := fun u =>
    (hAB_rigid (fullDressedHead4 lam u) _ (mul_nonneg hCD_nn (Real.sqrt_nonneg _))
      (fullDressedHead4_continuousOn hl u) (hdress_bd u)).2
  constructor
  · -- Complex norm `‖a‖ ≤ |a.re| + |a.im| ≤ A_s * hsNorm s ξ`
    have hre := hA_real u_re
    have him := hA_real u_im
    have hnorm_le : ‖nativeFullAComplex hl θ ξ (x, z) (y, t)‖ ≤
        |(nativeFullAComplex hl θ ξ (x, z) (y, t)).re| + |(nativeFullAComplex hl θ ξ (x, z) (y, t)).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    have hcoeff_nn : 0 ≤ 4 * (2 + M4) * CD := by positivity
    calc ‖nativeFullAComplex hl θ ξ (x, z) (y, t)‖
        ≤ 4 * (2 + M4) * (CD * n_re) + 4 * (2 + M4) * (CD * n_im) :=
          hnorm_le.trans (add_le_add hre him)
      _ ≤ 4 * (2 + M4) * (CD * hsNorm s ξ) + 4 * (2 + M4) * (CD * hsNorm s ξ) :=
          add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hre_le hCD_nn) (by positivity))
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left him_le hCD_nn) (by positivity))
      _ = (8 * (2 + M4) * CD) * hsNorm s ξ := by ring
      _ ≤ A_s * hsNorm s ξ := mul_le_mul_of_nonneg_right (by dsimp only [A_s]; linarith) (hsNorm_nonneg s ξ)
  · -- `nativeFullBComplex ≤ B_s * (hsNorm s ξ)^2`
    unfold nativeFullBComplex
    have hre := hB_real u_re
    have him := hB_real u_im
    have hsq_hs : (hsNorm s ξ) ^ 2 = hsNormSq s ξ := Real.sq_sqrt (hsNormSq_nonneg s ξ)
    have hsum_b : 16 * (1 + 2 * M4 + M6) * (CD * n_re) ^ 2 + 16 * (1 + 2 * M4 + M6) * (CD * n_im) ^ 2 =
        16 * (1 + 2 * M4 + M6) * CD ^ 2 * (hsNorm s ξ) ^ 2 := by
      rw [hsq_hs, ← hnorm_sum]; ring
    calc _ ≤ 16 * (1 + 2 * M4 + M6) * (CD * n_re) ^ 2 + 16 * (1 + 2 * M4 + M6) * (CD * n_im) ^ 2 :=
          add_le_add hre him
      _ = (16 * (1 + 2 * M4 + M6) * CD ^ 2) * (hsNorm s ξ) ^ 2 := by rw [hsum_b]
      _ ≤ B_s * (hsNorm s ξ) ^ 2 := mul_le_mul_of_nonneg_right (by dsimp only [B_s]; linarith) (sq_nonneg _)

/-- Binomial normalizer `f(b) = (1 + b)^{-1/2}` first- and second-derivative scalar bounds on `b ≥ 0`
(eq. (7) & §3 of the native return):
for `b(t) = b₀ + 2 t b₁ + t² b₂ ≥ 0` with `|b₁| ≤ B_s r_s ‖h‖`, `|b₂| ≤ B_s ‖h‖²`, `B_s r_s² ≤ 1/8`:
`|(1/2) (1 + b)^{-3/2} b'| ≤ 4 B_s r_s ‖h‖` and `|(3/4)(1 + b)^{-5/2} (b')² + (1/2)(1 + b)^{-3/2} b''| ≤ 16 B_s ‖h‖²`. -/
theorem normalizer_binomial_deriv_bounds {B_s r_s b b' b'' nh : ℝ}
    (hBs : 0 ≤ B_s) (hrs : 0 ≤ r_s) (hnh : 0 ≤ nh) (hb : 0 ≤ b)
    (h8 : 8 * B_s * r_s ^ 2 ≤ 1)
    (hb1 : |b'| ≤ 2 * B_s * r_s * nh)
    (hb2 : |b''| ≤ 2 * B_s * nh ^ 2) :
    |(1 / 2 : ℝ) * (1 + b) ^ (-(3 / 2 : ℝ)) * b'| ≤ 4 * B_s * r_s * nh ∧
    |(3 / 4 : ℝ) * (1 + b) ^ (-(5 / 2 : ℝ)) * b' ^ 2 - (1 / 2 : ℝ) * (1 + b) ^ (-(3 / 2 : ℝ)) * b''| ≤
      16 * B_s * nh ^ 2 := by
  have h1b : 1 ≤ 1 + b := by linarith
  have hp32 : (1 + b) ^ (-(3 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1b (by norm_num)
  have hp32_nn : 0 ≤ (1 + b) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hp52 : (1 + b) ^ (-(5 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1b (by norm_num)
  have hp52_nn : 0 ≤ (1 + b) ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  constructor
  · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hp32_nn]
    calc (1 / 2 : ℝ) * (1 + b) ^ (-(3 / 2 : ℝ)) * |b'|
        ≤ (1 / 2 : ℝ) * 1 * (2 * B_s * r_s * nh) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp32 (by norm_num)) hb1 (abs_nonneg _) (by norm_num)
      _ = B_s * r_s * nh := by ring
      _ ≤ 4 * B_s * r_s * nh := by nlinarith [mul_nonneg (mul_nonneg hBs hrs) hnh]
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), abs_of_nonneg hp52_nn, abs_sq]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hp32_nn]
    have hb1sq : |b'| ^ 2 ≤ (2 * B_s * r_s * nh) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb1 2
    have hterm1 : (3 / 4 : ℝ) * (1 + b) ^ (-(5 / 2 : ℝ)) * |b'| ^ 2 ≤ 3 * B_s * (B_s * r_s ^ 2) * nh ^ 2 := by
      calc _ ≤ (3 / 4 : ℝ) * 1 * (2 * B_s * r_s * nh) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp52 (by norm_num)) hb1sq (sq_nonneg _) (by norm_num)
        _ = 3 * B_s * (B_s * r_s ^ 2) * nh ^ 2 := by ring
    have hterm1' : 3 * B_s * (B_s * r_s ^ 2) * nh ^ 2 ≤ B_s * nh ^ 2 := by
      have hbr : B_s * r_s ^ 2 ≤ 1 / 8 := by linarith
      have : 3 * (B_s * r_s ^ 2) ≤ 1 := by linarith
      nlinarith [mul_nonneg hBs (sq_nonneg nh)]
    have hterm2 : (1 / 2 : ℝ) * (1 + b) ^ (-(3 / 2 : ℝ)) * |b''| ≤ B_s * nh ^ 2 := by
      calc _ ≤ (1 / 2 : ℝ) * 1 * (2 * B_s * nh ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp32 (by norm_num)) hb2 (abs_nonneg _) (by norm_num)
        _ = B_s * nh ^ 2 := by ring
    rw [← sq_abs b']
    nlinarith [mul_nonneg hBs (sq_nonneg nh)]

/-- **Head-Independent Native Chart Constants `NativeChartBounds hl s`** (§§3–5 of the native return):
bundles all uniform-in-`h` constants `(c₀, I_s, θ_*, C_0, C_s, A_s, B_s, V_s, r_s, L_s)` together
with the proved head-uniform `H^s` inverse, full-endpoint `a`/`b` bounds, and contraction-radius
inequalities `8 B_s r_s² ≤ 1`, `8 (V_s + 1) r_s ≤ 1`, `2 I_s L_s r_s ≤ 1/4`. -/
structure NativeChartBounds {lam : ℝ} (hl : 0 < lam) (s : ℕ) where
  c₀ : ℝ
  I_s : ℝ
  θ_star : ℝ
  C_0 : ℝ
  C_s : ℝ
  A_s : ℝ
  B_s : ℝ
  V_s : ℝ
  r_s : ℝ
  L_s : ℝ
  hc₀ : 0 < c₀
  hIs : 0 < I_s
  hθ_star : 0 < θ_star
  hC0 : 0 ≤ C_0
  hCs : 0 ≤ C_s
  hAs : 0 < A_s
  hBs : 0 < B_s
  hVs : 0 < V_s
  hrs : 0 < r_s
  hLs : 0 < L_s
  hrs_le1 : r_s ≤ 1
  h8Br : 8 * B_s * r_s ^ 2 ≤ 1
  h8Vr : 8 * (V_s + 1) * r_s ≤ 1
  h2ILr : 2 * I_s * L_s * r_s ≤ 1 / 4
  hl2_coerc : ∀ (h : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ θ_star → ∀ u : HeadIdx4 h → ℂ, IsHermCyclic h u →
    (c₀ / 2) * l2NormSq4 u ≤ realInner4 u (cyclicTOp hl h θ u)
  hhs_pert : ∀ (h : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ θ_star → ∀ u : HeadIdx4 h → ℂ,
    hsNorm s (cyclicTOp hl h θ u - cyclicTOp hl h 0 u) ≤ C_s * θ * hsNorm s u
  hhs_inv : ∀ (h : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ θ_star →
    ∃ e : HermCyclicHead h ≃ₗ[ℝ] HermCyclicHead h,
      (∀ u : HermCyclicHead h, e u = cyclicTOpRestrict hl h θ u) ∧
      (∀ v : HermCyclicHead h, hsNorm s (e.symm v).val ≤ (2 * I_s) * hsNorm s v.val)
  hAB_bounds : ∀ (h : ℕ) (θ : ℝ), 0 ≤ θ → ∀ (ξ : HeadIdx4 h → ℂ) (x z y t : ℝ),
    x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
    z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
    y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
    t ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
    ‖nativeFullAComplex hl θ ξ (x, z) (y, t)‖ ≤ A_s * hsNorm s ξ ∧
    nativeFullBComplex hl θ ξ (x, z) (y, t) ≤ B_s * (hsNorm s ξ) ^ 2

/-- **Existence of Head-Independent `NativeChartBounds hl s` for every `lam > 0` and `s ≥ 2`.** -/
theorem exists_nativeChartBounds {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s) :
    Nonempty (NativeChartBounds hl s) := by
  obtain ⟨c₀, I_s, θ_star, C_0, C_s, hc₀, hIs, hθ_star, hC0, hCs, hinv⟩ := cyclicTOp_uniform_hs_inverse hl s
  obtain ⟨A_s, B_s, hAs, hBs, hAB⟩ := nativeFullAB_head_uniform_bounds hl hs
  let V_s := A_s + Real.sqrt B_s + 1
  have hVs : 0 < V_s := by positivity
  -- Conservative native degree-≤ 12 Hessian price `L_s` (eq. (13)):
  let L_s := 16 * (B_s + A_s ^ 2 + V_s ^ 2 + 1) ^ 2
  have hLs : 0 < L_s := by positivity
  let r_s := min (min 1 (1 / Real.sqrt (8 * B_s))) (min (1 / (8 * (V_s + 1))) (1 / (8 * I_s * L_s)))
  have hrs : 0 < r_s := by
    refine lt_min (lt_min zero_lt_one (div_pos zero_lt_one (Real.sqrt_pos.mpr (by positivity))))
      (lt_min (div_pos zero_lt_one (by positivity)) (div_pos zero_lt_one (by positivity)))
  have hrs_le1 : r_s ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h8Br : 8 * B_s * r_s ^ 2 ≤ 1 := by
    have hr1 : r_s ≤ 1 / Real.sqrt (8 * B_s) := (min_le_left _ _).trans (min_le_right _ _)
    have hsq : r_s ^ 2 ≤ (1 / Real.sqrt (8 * B_s)) ^ 2 := pow_le_pow_left₀ hrs.le hr1 2
    have h8Bpos : 0 < 8 * B_s := by positivity
    calc 8 * B_s * r_s ^ 2 ≤ 8 * B_s * (1 / Real.sqrt (8 * B_s)) ^ 2 := mul_le_mul_of_nonneg_left hsq h8Bpos.le
      _ = 8 * B_s * (1 / (8 * B_s)) := by rw [div_pow, one_pow, Real.sq_sqrt h8Bpos.le]
      _ = 1 := by field_simp [h8Bpos.ne']
  have h8Vr : 8 * (V_s + 1) * r_s ≤ 1 := by
    have hr2 : r_s ≤ 1 / (8 * (V_s + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have hpos : 0 < 8 * (V_s + 1) := by positivity
    calc 8 * (V_s + 1) * r_s ≤ 8 * (V_s + 1) * (1 / (8 * (V_s + 1))) := mul_le_mul_of_nonneg_left hr2 hpos.le
      _ = 1 := by field_simp [hpos.ne']
  have h2ILr : 2 * I_s * L_s * r_s ≤ 1 / 4 := by
    have hr3 : r_s ≤ 1 / (8 * I_s * L_s) := (min_le_right _ _).trans (min_le_right _ _)
    have hpos : 0 < 2 * I_s * L_s := by positivity
    calc 2 * I_s * L_s * r_s ≤ 2 * I_s * L_s * (1 / (8 * I_s * L_s)) := mul_le_mul_of_nonneg_left hr3 hpos.le
      _ = 1 / 4 := by field_simp [hIs.ne', hLs.ne']; norm_num
  exact ⟨⟨c₀, I_s, θ_star, C_0, C_s, A_s, B_s, V_s, r_s, L_s,
    hc₀, hIs, hθ_star, hC0, hCs, hAs, hBs, hVs, hrs, hLs, hrs_le1, h8Br, h8Vr, h2ILr,
    fun h θ hθ0 hθle => (hinv h θ hθ0 hθle).1,
    fun h θ hθ0 hθle => (hinv h θ hθ0 hθle).2.1,
    fun h θ hθ0 hθle => (hinv h θ hθ0 hθle).2.2.2,
    hAB⟩⟩

end NativeChartBounds

end SixBirdsBH.Replica.Gravitational.WallChart

