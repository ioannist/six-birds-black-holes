import SixBirdsBH.Replica.Gravitational.WallChartNativeCoercive

/-!
# M4B.3 Exponential Matrix-Distance Decay, Softened-Weight Schur Conjugation, and Head-Uniform Mixed-`H^s` Inverse

Establishes the head-uniform mixed-`H^s` inverse for the native four-term response operator
`cyclicTOp hl h θ = P_h T_{full, θ} P_h` on `HermCyclicHead h` (eqs. (11)–(12) of the native
full-conditioning return):
1. **1D and `k`-D Chebyshev-Multiplication Orthogonality (`ChebRep.orthoQHermite_pair_inner_le`):**
   for any `c : ChebRep lam k R f` (`1 ≤ R`) and multiindices `a, b : Fin k → ℕ`,
   `|∫ f(xs) ∏ e_{a_i}(x_i) e_{b_i}(x_i) dμ^k| ≤ c.norm · R⁻¹^{∑ |a_i - b_i|}`.
2. **Exponential Matrix-Distance Decay (`rawTMat_decay`, `rawTMat_sub_zero_decay`):**
   uniform in `h` and `θ ≥ 0`, both `|rawTMat hl h θ m n|` and
   `|rawTMat hl h θ m n - rawTMat hl h 0 m n|` decay as `R₁⁻¹^{d₁(m, n)}` with
   `R₁ = (1 + chebR lam)/2 > 1`, and the difference carries an explicit factor `θ`.
3. **Softened Weights `W_δ(m) = ∏_{i<4} (1 + δ m_i)^s` & Schur Test:**
   head-independent equivalence `δ^{4s} stdWeight ≤ softWeight ≤ stdWeight`, commutation with
   `hermCyclicProj h`, and `|W_δ(m)/W_δ(n) - 1| ≤ δ (4s) d₁(m,n) (1 + d₁(m,n))^{4s}`.
4. **Head-Uniform Mixed-`H^s` Inverse (`cyclicTOp_uniform_hs_inverse`):**
   fixed `c₀ > 0`, `I_s > 0`, `θ_* > 0` independent of `h` such that for ALL `h : ℕ` and ALL
   `0 ≤ θ ≤ θ_*`, `cyclicTOp hl h θ` restricts to an `ℝ`-linear equivalence on `HermCyclicHead h`
   with `‖(P_h T_{full,θ} P_h)^{-1}‖_{H^s → H^s} ≤ 2 I_s` and `L²` coercivity `≥ c₀ / 2`.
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

section NativeHsInverse

/-! ### 1. Chebyshev-Multiplication Pair Orthogonality and Exponential Matrix Decay -/

/-- Upper bound on the degree of the real Chebyshev polynomial `T ℝ (n : ℤ)`. -/
private theorem chebT_natDegree_le (n : ℕ) : (T ℝ (n : ℤ)).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [T_zero]
    | 1 => simp [T_one]
    | k + 2 =>
      have hrec : T ℝ ((k + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * T ℝ ((k + 1 : ℕ) : ℤ) - T ℝ (k : ℤ) := by
        have h := T_add_two ℝ (k : ℤ)
        push_cast at h ⊢
        simpa only [add_assoc] using h
      rw [hrec]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · refine le_trans Polynomial.natDegree_mul_le ?_
        have h1 : (2 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
          refine le_trans Polynomial.natDegree_mul_le ?_
          rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, Polynomial.natDegree_C,
            Polynomial.natDegree_X]
        have h2 := ih (k + 1) (by omega)
        omega
      · exact le_trans (ih k (by omega)) (by omega)

/-- **1D Chebyshev-Multiplication Orthogonality:**
`∫ T_n(x/a) e_j(x) e_m(x) dμ_q(x) = 0` whenever `n < |j - m|`. -/
theorem integral_chebT_mul_orthoQHermite_pair_eq_zero_of_lt {lam : ℝ} (hl : 0 < lam)
    {n j m : ℕ} (hnm : n < Int.natAbs ((j : ℤ) - (m : ℤ))) :
    (∫ x, (T ℝ (n : ℤ)).eval (x / bohrRawRadius lam) *
        orthoQHermite lam j x * orthoQHermite lam m x ∂(qLaw hl : Measure ℝ)) = 0 := by
  have hord : ∀ (a b : ℕ), n + a < b →
      (∫ x, (T ℝ (n : ℤ)).eval (x / bohrRawRadius lam) *
        orthoQHermite lam a x * orthoQHermite lam b x ∂(qLaw hl : Measure ℝ)) = 0 := by
    intro a b hlt
    let q := canonicalHeatQ lam
    let rad := bohrRawRadius lam
    have hq0 : 0 < q := Real.exp_pos _
    have hfa : 0 < Real.sqrt (qFact q a) := Real.sqrt_pos.mpr (qFact_pos hq0.le a)
    let P : Polynomial ℝ :=
      ((T ℝ (n : ℤ)).comp (Polynomial.C rad⁻¹ * Polynomial.X)) * qHermitePoly q a
    have hP_deg : P.natDegree < b := by
      have h1 : ((T ℝ (n : ℤ)).comp (Polynomial.C rad⁻¹ * Polynomial.X)).natDegree ≤ n := by
        refine le_trans Polynomial.natDegree_comp_le ?_
        have hlin : (Polynomial.C rad⁻¹ * Polynomial.X).natDegree ≤ 1 := by
          refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
        exact le_trans (Nat.mul_le_mul_left _ hlin) (by rw [mul_one]; exact chebT_natDegree_le n)
      have h2 : (qHermitePoly q a).natDegree ≤ a := qHermitePoly_degree_le q a
      have h3 : P.natDegree ≤ ((T ℝ (n : ℤ)).comp (Polynomial.C rad⁻¹ * Polynomial.X)).natDegree +
          (qHermitePoly q a).natDegree := Polynomial.natDegree_mul_le
      omega
    have hzero := integral_poly_mul_orthoQHermite_eq_zero_of_natDegree_lt hl b P hP_deg
    have hrel : (∫ x, P.eval x * orthoQHermite lam b x ∂(qLaw hl : Measure ℝ)) =
        Real.sqrt (qFact q a) *
          ∫ x, (T ℝ (n : ℤ)).eval (x / rad) * orthoQHermite lam a x * orthoQHermite lam b x
            ∂(qLaw hl : Measure ℝ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [qLaw_ae_mem_Icc hl] with x hx
      dsimp only [P]
      rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, ← div_eq_inv_mul, qHermitePoly_eval_eq_ortho hl a hx]
      ring
    rw [hrel] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left hfa.ne'
  rcases le_total j m with hjm | hmj
  · have hlt : n + j < m := by omega
    exact hord j m hlt
  · have hlt : n + m < j := by omega
    have hswap : (fun x => (T ℝ (n : ℤ)).eval (x / bohrRawRadius lam) *
          orthoQHermite lam j x * orthoQHermite lam m x) =
        fun x => (T ℝ (n : ℤ)).eval (x / bohrRawRadius lam) *
          orthoQHermite lam m x * orthoQHermite lam j x := by
      funext x; ring
    rw [hswap]
    exact hord m j hlt

/-- **1D Chebyshev-Multiplication Norm Bound:** `|∫ T_n(x/a) e_j(x) e_m(x) dμ_q(x)| ≤ 1`. -/
theorem abs_integral_chebT_mul_orthoQHermite_pair_le_one {lam : ℝ} (hl : 0 < lam)
    (n j m : ℕ) :
    |∫ x, (T ℝ (n : ℤ)).eval (x / bohrRawRadius lam) *
        orthoQHermite lam j x * orthoQHermite lam m x ∂(qLaw hl : Measure ℝ)| ≤ 1 := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hint1 : Integrable (fun x => |(T ℝ (n : ℤ)).eval (x / bohrRawRadius lam) *
      orthoQHermite lam j x * orthoQHermite lam m x|) μ := by
    refine qLaw_integrable_of_continuousOn hl ?_
    have hT : Continuous (fun x : ℝ => (T ℝ (n : ℤ)).eval (x / bohrRawRadius lam)) :=
      (Polynomial.continuous _).comp (continuous_id.div_const _)
    exact ((hT.mul (orthoQHermite_continuous lam j)).mul (orthoQHermite_continuous lam m)).abs.continuousOn
  have hint2 : Integrable (fun x => ((orthoQHermite lam j x) ^ 2 + (orthoQHermite lam m x) ^ 2) / 2) μ := by
    refine qLaw_integrable_of_continuousOn hl ?_
    exact ((((orthoQHermite_continuous lam j).pow 2).add
      ((orthoQHermite_continuous lam m).pow 2)).div_const 2).continuousOn
  have hint2_eq : (∫ x, ((orthoQHermite lam j x) ^ 2 + (orthoQHermite lam m x) ^ 2) / 2 ∂μ) = 1 := by
    have hsplit : (fun x => ((orthoQHermite lam j x) ^ 2 + (orthoQHermite lam m x) ^ 2) / 2) =
        fun x => (2 : ℝ)⁻¹ * (orthoQHermite lam j x * orthoQHermite lam j x) +
          (2 : ℝ)⁻¹ * (orthoQHermite lam m x * orthoQHermite lam m x) := by
      funext x; ring
    have hj : Integrable (fun x => (2 : ℝ)⁻¹ * (orthoQHermite lam j x * orthoQHermite lam j x)) μ :=
      qLaw_integrable_of_continuousOn hl
        (continuous_const.mul ((orthoQHermite_continuous lam j).mul (orthoQHermite_continuous lam j))).continuousOn
    have hm : Integrable (fun x => (2 : ℝ)⁻¹ * (orthoQHermite lam m x * orthoQHermite lam m x)) μ :=
      qLaw_integrable_of_continuousOn hl
        (continuous_const.mul ((orthoQHermite_continuous lam m).mul (orthoQHermite_continuous lam m))).continuousOn
    rw [hsplit, integral_add hj hm, integral_const_mul, integral_const_mul,
      orthoQHermite_orthog hl j j, orthoQHermite_orthog hl m m, if_pos rfl, if_pos rfl]
    norm_num
  calc |∫ x, (T ℝ (n : ℤ)).eval (x / bohrRawRadius lam) *
          orthoQHermite lam j x * orthoQHermite lam m x ∂μ|
      ≤ ∫ x, |(T ℝ (n : ℤ)).eval (x / bohrRawRadius lam) *
          orthoQHermite lam j x * orthoQHermite lam m x| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, ((orthoQHermite lam j x) ^ 2 + (orthoQHermite lam m x) ^ 2) / 2 ∂μ := by
        refine integral_mono_ae hint1 hint2 ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with x hx
        have hT : |(T ℝ (n : ℤ)).eval (x / bohrRawRadius lam)| ≤ 1 :=
          abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hx)
        rw [abs_mul, abs_mul]
        calc |(T ℝ (n : ℤ)).eval (x / bohrRawRadius lam)| * |orthoQHermite lam j x| * |orthoQHermite lam m x|
            ≤ 1 * |orthoQHermite lam j x| * |orthoQHermite lam m x| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT (abs_nonneg _)) (abs_nonneg _)
          _ = |orthoQHermite lam j x| * |orthoQHermite lam m x| := by ring
          _ ≤ ((orthoQHermite lam j x) ^ 2 + (orthoQHermite lam m x) ^ 2) / 2 := by
              nlinarith [sq_abs (orthoQHermite lam j x), sq_abs (orthoQHermite lam m x),
                sq_nonneg (|orthoQHermite lam j x| - |orthoQHermite lam m x|)]
    _ = 1 := hint2_eq

/-- **Master `k`-Variable Exponential Matrix-Distance Decay Theorem:**
for any `c : ChebRep lam k R f` (`1 ≤ R`) and ANY two multiindices `a b : Fin k → ℕ`,
`|∫ f(xs) ∏ (e_{a_i}(x_i) e_{b_i}(x_i)) dμ^k| ≤ c.norm · R⁻¹^{∑ |a_i - b_i|}`.
(Setting `b i = 0` covers single-coordinate integrals via `orthoQHermite_zero`!) -/
theorem ChebRep.orthoQHermite_pair_inner_le {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f) (a b : Fin k → ℕ) :
    |∫ xs : Fin k → ℝ, f xs * (∏ i : Fin k, orthoQHermite lam (a i) (xs i) * orthoQHermite lam (b i) (xs i))
      ∂(Measure.pi fun _ : Fin k => (qLaw hl : Measure ℝ))| ≤
      c.norm * R⁻¹ ^ (∑ i : Fin k, Int.natAbs ((a i : ℤ) - (b i : ℤ))) := by
  let μ : Measure ℝ := qLaw hl
  let μk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => μ
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : IsProbabilityMeasure μk := inferInstance
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hae_pi := qLaw_pi_ae_mem_Icc hl k
  let Φ (ns : Fin k → ℕ) (xs : Fin k → ℝ) : ℝ :=
    c.coeff ns * (∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam)) *
      (∏ i : Fin k, orthoQHermite lam (a i) (xs i) * orthoQHermite lam (b i) (xs i))
  let B_ab : ℝ := ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((a i : ℝ) + 1)) *
      ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((b i : ℝ) + 1))
  have hB_ab_nn : 0 ≤ B_ab := by
    have hqC := (qHermiteConst_pos hl).le
    dsimp only [B_ab]
    exact mul_nonneg (mul_nonneg (pow_nonneg hqC k) (Finset.prod_nonneg fun _ _ => by positivity))
      (mul_nonneg (pow_nonneg hqC k) (Finset.prod_nonneg fun _ _ => by positivity))
  have hprod_bound : ∀ ns : Fin k → ℕ,
      (∫⁻ xs, ‖Φ ns xs‖ₑ ∂μk) ≤
        ENNReal.ofReal (|c.coeff ns| * R ^ (∑ i : Fin k, ns i) * B_ab) := fun ns => by
    have hbound_ae : ∀ᵐ xs ∂μk,
        ‖Φ ns xs‖ ≤ |c.coeff ns| * R ^ (∑ i : Fin k, ns i) * B_ab := by
      filter_upwards [hae_pi] with xs hxs
      dsimp only [Φ]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
      have hT : (∏ i : Fin k, |(T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam)|) ≤ 1 :=
        Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
          abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs i)
      have hE : (∏ i : Fin k, |orthoQHermite lam (a i) (xs i) * orthoQHermite lam (b i) (xs i)|) ≤ B_ab := by
        simp_rw [abs_mul, Finset.prod_mul_distrib]
        have hEa : (∏ i : Fin k, |orthoQHermite lam (a i) (xs i)|) ≤
            (qHermiteConst lam) ^ k * ∏ i : Fin k, ((a i : ℝ) + 1) := by
          calc ∏ i : Fin k, |orthoQHermite lam (a i) (xs i)|
              ≤ ∏ i : Fin k, (qHermiteConst lam * ((a i : ℝ) + 1)) :=
                Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => orthoQHermite_abs_le hl (a i) (hxs i)
            _ = (qHermiteConst lam) ^ k * ∏ i : Fin k, ((a i : ℝ) + 1) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        have hEb : (∏ i : Fin k, |orthoQHermite lam (b i) (xs i)|) ≤
            (qHermiteConst lam) ^ k * ∏ i : Fin k, ((b i : ℝ) + 1) := by
          calc ∏ i : Fin k, |orthoQHermite lam (b i) (xs i)|
              ≤ ∏ i : Fin k, (qHermiteConst lam * ((b i : ℝ) + 1)) :=
                Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => orthoQHermite_abs_le hl (b i) (hxs i)
            _ = (qHermiteConst lam) ^ k * ∏ i : Fin k, ((b i : ℝ) + 1) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        exact mul_le_mul hEa hEb (Finset.prod_nonneg fun _ _ => abs_nonneg _)
          (mul_nonneg (pow_nonneg (qHermiteConst_pos hl).le k) (Finset.prod_nonneg fun _ _ => by positivity))
      have h1 : |c.coeff ns| * (∏ i : Fin k, |(T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam)|) ≤
          |c.coeff ns| * R ^ (∑ i : Fin k, ns i) := by
        calc |c.coeff ns| * (∏ i : Fin k, |(T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam)|)
            ≤ |c.coeff ns| * 1 := mul_le_mul_of_nonneg_left hT (abs_nonneg _)
          _ ≤ |c.coeff ns| * R ^ (∑ i : Fin k, ns i) :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ hR) (abs_nonneg _)
      exact mul_le_mul h1 hE (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        (mul_nonneg (abs_nonneg _) (pow_nonneg hR0.le _))
    calc ∫⁻ xs, ‖Φ ns xs‖ₑ ∂μk
        ≤ ∫⁻ _xs, ENNReal.ofReal (|c.coeff ns| * R ^ (∑ i : Fin k, ns i) * B_ab) ∂μk := by
          refine lintegral_mono_ae ?_
          filter_upwards [hbound_ae] with xs hxs
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hxs)
      _ = ENNReal.ofReal (|c.coeff ns| * R ^ (∑ i : Fin k, ns i) * B_ab) := by simp
  have hΦ_meas : ∀ ns : Fin k → ℕ, AEStronglyMeasurable (Φ ns) μk := fun ns => by
    have hcont : Continuous (Φ ns) := by
      dsimp only [Φ]
      refine (continuous_const.mul (continuous_finset_prod _ fun i _ =>
        ((Polynomial.continuous _).comp ((continuous_apply i).div_const _)))).mul
        (continuous_finset_prod _ fun i _ =>
          ((orthoQHermite_continuous lam (a i)).comp (continuous_apply i)).mul
            ((orthoQHermite_continuous lam (b i)).comp (continuous_apply i)))
    exact hcont.aestronglyMeasurable
  have htsum_lint : (∑' ns : Fin k → ℕ, ∫⁻ xs, ‖Φ ns xs‖ₑ ∂μk) ≠ ⊤ := by
    have hsum_maj : Summable (fun ns : Fin k → ℕ => |c.coeff ns| * R ^ (∑ i : Fin k, ns i) * B_ab) :=
      c.summable_weighted.mul_right B_ab
    have hle : (∑' ns : Fin k → ℕ, ∫⁻ xs, ‖Φ ns xs‖ₑ ∂μk) ≤
        ENNReal.ofReal (∑' ns : Fin k → ℕ, |c.coeff ns| * R ^ (∑ i : Fin k, ns i) * B_ab) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun ns => mul_nonneg (mul_nonneg (abs_nonneg _)
        (pow_nonneg hR0.le _)) hB_ab_nn) hsum_maj]
      exact ENNReal.tsum_le_tsum hprod_bound
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hae_eq : (fun xs : Fin k → ℝ =>
        f xs * (∏ i : Fin k, orthoQHermite lam (a i) (xs i) * orthoQHermite lam (b i) (xs i))) =ᵐ[μk]
      fun xs => ∑' ns : Fin k → ℕ, Φ ns xs := by
    filter_upwards [hae_pi] with xs hxs
    rw [c.eq_eval xs hxs, ← tsum_mul_right]
  rw [integral_congr_ae hae_eq, integral_tsum hΦ_meas htsum_lint]
  let D_ab : ℕ := ∑ i : Fin k, Int.natAbs ((a i : ℤ) - (b i : ℤ))
  have hterm_le : ∀ ns : Fin k → ℕ,
      |∫ xs, Φ ns xs ∂μk| ≤ |c.coeff ns| * R ^ (∑ i : Fin k, ns i) * R⁻¹ ^ D_ab := by
    intro ns
    have hfac : (∫ xs, Φ ns xs ∂μk) =
        c.coeff ns * ∏ i : Fin k,
          ∫ x, (T ℝ (ns i : ℤ)).eval (x / bohrRawRadius lam) *
            orthoQHermite lam (a i) x * orthoQHermite lam (b i) x ∂μ := by
      have hrew : Φ ns = fun xs : Fin k → ℝ =>
          c.coeff ns * ∏ i : Fin k,
            ((T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam) *
              orthoQHermite lam (a i) (xs i) * orthoQHermite lam (b i) (xs i)) := by
        funext xs; dsimp only [Φ]
        rw [mul_assoc]; congr 1
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => by ring
      rw [hrew, integral_const_mul]
      dsimp only [μk]
      rw [MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin k => μ)
        (fun i x => (T ℝ (ns i : ℤ)).eval (x / bohrRawRadius lam) *
          orthoQHermite lam (a i) x * orthoQHermite lam (b i) x)]
    rw [hfac, abs_mul, Finset.abs_prod]
    by_cases hge : ∀ i : Fin k, Int.natAbs ((a i : ℤ) - (b i : ℤ)) ≤ ns i
    · have hprod1 : (∏ i : Fin k, |∫ x, (T ℝ (ns i : ℤ)).eval (x / bohrRawRadius lam) *
          orthoQHermite lam (a i) x * orthoQHermite lam (b i) x ∂μ|) ≤ 1 :=
        Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
          abs_integral_chebT_mul_orthoQHermite_pair_le_one hl (ns i) (a i) (b i)
      have hsum_le : D_ab ≤ ∑ i : Fin k, ns i := Finset.sum_le_sum fun i _ => hge i
      have hRinv_le : R⁻¹ ^ (∑ i : Fin k, ns i) ≤ R⁻¹ ^ D_ab :=
        pow_le_pow_of_le_one (inv_nonneg.mpr hR0.le) (inv_le_one_of_one_le₀ hR) hsum_le
      calc |c.coeff ns| * ∏ i : Fin k, _
          ≤ |c.coeff ns| * 1 := mul_le_mul_of_nonneg_left hprod1 (abs_nonneg _)
        _ = |c.coeff ns| * R ^ (∑ i : Fin k, ns i) * R⁻¹ ^ (∑ i : Fin k, ns i) := by
            rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hR0.ne', one_pow]
        _ ≤ |c.coeff ns| * R ^ (∑ i : Fin k, ns i) * R⁻¹ ^ D_ab :=
            mul_le_mul_of_nonneg_left hRinv_le (mul_nonneg (abs_nonneg _) (pow_nonneg hR0.le _))
    · push_neg at hge
      obtain ⟨i₀, hi₀⟩ := hge
      have h0 : (∫ x, (T ℝ (ns i₀ : ℤ)).eval (x / bohrRawRadius lam) *
          orthoQHermite lam (a i₀) x * orthoQHermite lam (b i₀) x ∂μ) = 0 :=
        integral_chebT_mul_orthoQHermite_pair_eq_zero_of_lt hl hi₀
      have hp0 : (∏ i : Fin k, |∫ x, (T ℝ (ns i : ℤ)).eval (x / bohrRawRadius lam) *
          orthoQHermite lam (a i) x * orthoQHermite lam (b i) x ∂μ|) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [h0, abs_zero])
      rw [hp0, mul_zero]
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hR0.le _)) (pow_nonneg (inv_nonneg.mpr hR0.le) _)
  have hsum_rhs : Summable (fun ns : Fin k → ℕ => |c.coeff ns| * R ^ (∑ i : Fin k, ns i) * R⁻¹ ^ D_ab) :=
    c.summable_weighted.mul_right _
  have hsum_lhs : Summable (fun ns : Fin k → ℕ => |∫ xs, Φ ns xs ∂μk|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le hsum_rhs
  have hnorm_le : |∑' ns : Fin k → ℕ, ∫ xs, Φ ns xs ∂μk| ≤ ∑' ns : Fin k → ℕ, |∫ xs, Φ ns xs ∂μk| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hsum_lhs.congr fun _ => (Real.norm_eq_abs _).symm)
  calc |∑' ns : Fin k → ℕ, ∫ xs, Φ ns xs ∂μk|
      ≤ ∑' ns : Fin k → ℕ, |∫ xs, Φ ns xs ∂μk| := hnorm_le
    _ ≤ ∑' ns : Fin k → ℕ, |c.coeff ns| * R ^ (∑ i : Fin k, ns i) * R⁻¹ ^ D_ab :=
        hsum_lhs.tsum_le_tsum hterm_le hsum_rhs
    _ = c.norm * R⁻¹ ^ D_ab := by rw [tsum_mul_right]; rfl

/-! ### 2. `L¹` Multiindex Distance and Exponential Decay of `rawTMat` and `rawTMat θ - rawTMat 0` -/

/-- `L¹` distance between two 4-coordinate multiindices. -/
def l1Dist4 (m n : Fin 4 → ℕ) : ℕ :=
  ∑ i : Fin 4, Int.natAbs ((m i : ℤ) - (n i : ℤ))

theorem l1Dist4_comm (m n : Fin 4 → ℕ) : l1Dist4 m n = l1Dist4 n m := by
  unfold l1Dist4
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.natAbs_neg, neg_sub]

/-- `ChebRep` of the 4-factor `G` dressing `G(x₀,x₁) G(x₁,x₂) G(x₂,x₃) G(x₃,x₀)` at radius `chebR lam`. -/
def nativeG4_chebRep {lam : ℝ} (hl : 0 < lam) :
    ChebRep lam 4 (chebR lam) (fun xs : Fin 4 → ℝ =>
      nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
        nativeGKernel lam (xs 2) (xs 3) * nativeGKernel lam (xs 3) (xs 0)) := by
  have hR1 : 1 ≤ chebR lam := (chebR_gt_one hl).le
  have hR0 : 0 ≤ chebR lam := le_trans zero_le_one hR1
  let e01 : Fin 2 ↪ Fin 4 := ⟨![0, 1], by decide⟩
  let e12 : Fin 2 ↪ Fin 4 := ⟨![1, 2], by decide⟩
  let e23 : Fin 2 ↪ Fin 4 := ⟨![2, 3], by decide⟩
  let e30 : Fin 2 ↪ Fin 4 := ⟨![3, 0], by decide⟩
  let r01 := (nativeG_chebRep hl).pullbackEmb hR0 e01
  let r12 := (nativeG_chebRep hl).pullbackEmb hR0 e12
  let r23 := (nativeG_chebRep hl).pullbackEmb hR0 e23
  let r30 := (nativeG_chebRep hl).pullbackEmb hR0 e30
  exact (((r01.mul hl hR1 r12).mul hl hR1 r23).mul hl hR1 r30).congr fun xs _ => by
    change nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
      nativeGKernel lam (xs 2) (xs 3) * nativeGKernel lam (xs 3) (xs 0) = _
    rfl

/-- Pullback of `ChebRep` to a smaller radius `0 ≤ R₁ ≤ R`. -/
def ChebRep.weakenRadius {lam : ℝ} {k : ℕ} {R₁ R : ℝ} (hR₁ : 0 ≤ R₁) (hRle : R₁ ≤ R)
    {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f) : ChebRep lam k R₁ f where
  coeff := c.coeff
  summable_weighted := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ns => ?_) c.summable_weighted
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₁ hRle _) (abs_nonneg _)
  eq_eval := c.eq_eval

theorem ChebRep.weakenRadius_norm_le {lam : ℝ} {k : ℕ} {R₁ R : ℝ} (hR₁ : 0 ≤ R₁) (hRle : R₁ ≤ R)
    {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f) :
    (c.weakenRadius hR₁ hRle).norm ≤ c.norm := by
  unfold ChebRep.norm ChebRep.weakenRadius
  exact (c.weakenRadius hR₁ hRle).summable_weighted.tsum_le_tsum
    (fun ns => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₁ hRle _) (abs_nonneg _))
    c.summable_weighted

/-- Unified 4-term matrix decay bound for ANY `ChebRep lam 4 R₁ K4` and `ChebRep lam 6 R₁ Om` (`1 < R₁ ≤ chebR lam`). -/
private theorem fourTerm_basis_decay_aux {lam : ℝ} (hl : 0 < lam) {R₁ : ℝ}
    (hR₁ : 1 < R₁) (hRle : R₁ ≤ chebR lam)
    {K4 : (Fin 4 → ℝ) → ℝ} (cK4 : ChebRep lam 4 R₁ K4)
    {Om : (Fin 6 → ℝ) → ℝ} (cOm : ChebRep lam 6 R₁ Om)
    (m n : Fin 4 → ℕ) :
    let μ : Measure ℝ := qLaw hl
    let F := fullDressedBasis4 lam m
    let H := fullDressedBasis4 lam n
    let cG4 := (nativeG4_chebRep hl).weakenRadius (by linarith) hRle
    |∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, F x₀ x₁ x₂ x₃ * H x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ ∂μ| ≤
      cG4.norm * cG4.norm * R₁⁻¹ ^ (l1Dist4 m n) ∧
    |∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁,
        F x₀ x₁ x₂ x₃ * H x₀ y₁ x₂ x₃ * K4 ![x₀, x₁, x₂, y₁] ∂μ ∂μ ∂μ ∂μ ∂μ| ≤
      cG4.norm * cG4.norm * cK4.norm * R₁⁻¹ ^ (l1Dist4 m n) ∧
    |∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₂,
        F x₀ x₁ x₂ x₃ * H x₀ x₁ y₂ x₃ * K4 ![x₁, x₂, x₃, y₂] ∂μ ∂μ ∂μ ∂μ ∂μ| ≤
      cG4.norm * cG4.norm * cK4.norm * R₁⁻¹ ^ (l1Dist4 m n) ∧
    |∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁, ∫ y₂,
        F x₀ x₁ x₂ x₃ * H x₀ y₁ y₂ x₃ * Om ![x₀, x₁, x₂, x₃, y₁, y₂] ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ| ≤
      cG4.norm * cG4.norm * cOm.norm * R₁⁻¹ ^ (l1Dist4 m n) := by
  intro μ F H cG4
  haveI : IsProbabilityMeasure μ := inferInstance
  have hR₁0 : 0 < R₁ := lt_trans zero_lt_one hR₁
  have hR₁_inv_le : R₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR₁.le
  have hR₁_inv_nn : 0 ≤ R₁⁻¹ := inv_nonneg.mpr hR₁0.le
  have hG4_nn : 0 ≤ cG4.norm := cG4.norm_nonneg hR₁0.le
  have hK4_nn : 0 ≤ cK4.norm := cK4.norm_nonneg hR₁0.le
  have hOm_nn : 0 ≤ cOm.norm := cOm.norm_nonneg hR₁0.le
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  have hF_c := fullDressedBasis4_continuousOn hl m
  have hH_c := fullDressedBasis4_continuousOn hl n
  have hK4_c := cK4.continuousOn_Icc hl hR₁
  have hOm_c := cOm.continuousOn_Icc hl hR₁
  have hnatAbs_le_add : ∀ a b : ℕ, Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ a + b := fun a b => by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) I term (`Fin 4`)
    have hc4 : ContinuousOn (fun xs : Fin 4 → ℝ => F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 1) (xs 2) (xs 3))
        (Set.pi Set.univ fun _ : Fin 4 => I) := hF_c.mul hH_c
    rw [← pi_integral_fin4_curried hl (f := fun a b c d => F a b c d * H a b c d) hc4]
    let cI := cG4.mul hl hR₁.le cG4
    have hnormI : cI.norm ≤ cG4.norm * cG4.norm := cG4.mul_norm_le hl hR₁.le cG4
    have heq : (fun xs : Fin 4 → ℝ => F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 1) (xs 2) (xs 3)) =
        fun xs =>
          ((nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
            nativeGKernel lam (xs 2) (xs 3) * nativeGKernel lam (xs 3) (xs 0)) *
           (nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
            nativeGKernel lam (xs 2) (xs 3) * nativeGKernel lam (xs 3) (xs 0))) *
          (∏ i : Fin 4, orthoQHermite lam (m i) (xs i) * orthoQHermite lam (n i) (xs i)) := by
      funext xs; dsimp only [F, H, fullDressedBasis4, orthoBasis4]
      rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]; ring
    rw [heq]
    exact (cI.orthoQHermite_pair_inner_le hl hR₁.le m n).trans
      (mul_le_mul_of_nonneg_right hnormI (pow_nonneg hR₁_inv_nn _))
  · -- (2) A1 term (`Fin 5`)
    have hc5 : ContinuousOn (fun xs : Fin 5 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 2) (xs 3) * K4 ![xs 0, xs 1, xs 2, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF_c).mul (continuousOn_quad_coord_Icc 0 4 2 3 hH_c)).mul
        (continuousOn_vec4_Icc 0 1 2 4 hK4_c)
    rw [← pi_integral_fin5_curried hl (f := fun a b c d e => F a b c d * H a e c d * K4 ![a, b, c, e]) hc5]
    let eF : Fin 4 ↪ Fin 5 := ⟨![0, 1, 2, 3], by decide⟩
    let eH : Fin 4 ↪ Fin 5 := ⟨![0, 4, 2, 3], by decide⟩
    let eK : Fin 4 ↪ Fin 5 := ⟨![0, 1, 2, 4], by decide⟩
    let cF5 := cG4.pullbackEmb hR₁0.le eF
    let cH5 := cG4.pullbackEmb hR₁0.le eH
    let cK5 := cK4.pullbackEmb hR₁0.le eK
    let cA1 := (cF5.mul hl hR₁.le cH5).mul hl hR₁.le cK5
    have hnormA1 : cA1.norm ≤ cG4.norm * cG4.norm * cK4.norm := by
      have h1 : (cF5.mul hl hR₁.le cH5).norm ≤ cF5.norm * cH5.norm := cF5.mul_norm_le hl hR₁.le cH5
      have h2 : cA1.norm ≤ (cF5.mul hl hR₁.le cH5).norm * cK5.norm := (cF5.mul hl hR₁.le cH5).mul_norm_le hl hR₁.le cK5
      rw [cG4.pullbackEmb_norm hR₁0.le eF, cG4.pullbackEmb_norm hR₁0.le eH] at h1
      rw [cK4.pullbackEmb_norm hR₁0.le eK] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right h1 hK4_nn)
    let a5 : Fin 5 → ℕ := ![m 0, m 1, m 2, m 3, n 1]
    let b5 : Fin 5 → ℕ := ![n 0, 0, n 2, n 3, 0]
    have hD_le : l1Dist4 m n ≤ ∑ i : Fin 5, Int.natAbs ((a5 i : ℤ) - (b5 i : ℤ)) := by
      unfold l1Dist4
      rw [Fin.sum_univ_four, Fin.sum_univ_five]
      dsimp only [a5, b5]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Nat.cast_zero, sub_zero, Int.natAbs_natCast]
      have := hnatAbs_le_add (m 1) (n 1); omega
    have heq : (fun xs : Fin 5 → ℝ =>
          F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 2) (xs 3) * K4 ![xs 0, xs 1, xs 2, xs 4]) =
        fun xs =>
          ((nativeGKernel lam (xs (eF 0)) (xs (eF 1)) * nativeGKernel lam (xs (eF 1)) (xs (eF 2)) *
            nativeGKernel lam (xs (eF 2)) (xs (eF 3)) * nativeGKernel lam (xs (eF 3)) (xs (eF 0))) *
           (nativeGKernel lam (xs (eH 0)) (xs (eH 1)) * nativeGKernel lam (xs (eH 1)) (xs (eH 2)) *
            nativeGKernel lam (xs (eH 2)) (xs (eH 3)) * nativeGKernel lam (xs (eH 3)) (xs (eH 0))) *
           K4 (fun i => xs (eK i))) *
          (∏ i : Fin 5, orthoQHermite lam (a5 i) (xs i) * orthoQHermite lam (b5 i) (xs i)) := by
      funext xs
      have hKeq : (fun i : Fin 4 => xs (eK i)) = ![xs 0, xs 1, xs 2, xs 4] := by
        funext i; fin_cases i <;> rfl
      rw [hKeq]
      dsimp only [F, H, fullDressedBasis4, orthoBasis4, eF, eH, a5, b5]
      rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_five]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Function.Embedding.coeFn_mk, orthoQHermite_zero]
      ring
    rw [heq]
    calc |∫ xs : Fin 5 → ℝ, _ ∂(Measure.pi fun _ : Fin 5 => μ)|
        ≤ cA1.norm * R₁⁻¹ ^ (∑ i : Fin 5, Int.natAbs ((a5 i : ℤ) - (b5 i : ℤ))) :=
          cA1.orthoQHermite_pair_inner_le hl hR₁.le a5 b5
      _ ≤ (cG4.norm * cG4.norm * cK4.norm) * R₁⁻¹ ^ (l1Dist4 m n) :=
          mul_le_mul hnormA1 (pow_le_pow_of_le_one hR₁_inv_nn hR₁_inv_le hD_le)
            (pow_nonneg hR₁_inv_nn _) (by positivity)
  · -- (3) A2 term (`Fin 5`)
    have hc5 : ContinuousOn (fun xs : Fin 5 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 1) (xs 4) (xs 3) * K4 ![xs 1, xs 2, xs 3, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF_c).mul (continuousOn_quad_coord_Icc 0 1 4 3 hH_c)).mul
        (continuousOn_vec4_Icc 1 2 3 4 hK4_c)
    rw [← pi_integral_fin5_curried hl (f := fun a b c d e => F a b c d * H a b e d * K4 ![b, c, d, e]) hc5]
    let eF : Fin 4 ↪ Fin 5 := ⟨![0, 1, 2, 3], by decide⟩
    let eH : Fin 4 ↪ Fin 5 := ⟨![0, 1, 4, 3], by decide⟩
    let eK : Fin 4 ↪ Fin 5 := ⟨![1, 2, 3, 4], by decide⟩
    let cF5 := cG4.pullbackEmb hR₁0.le eF
    let cH5 := cG4.pullbackEmb hR₁0.le eH
    let cK5 := cK4.pullbackEmb hR₁0.le eK
    let cA2 := (cF5.mul hl hR₁.le cH5).mul hl hR₁.le cK5
    have hnormA2 : cA2.norm ≤ cG4.norm * cG4.norm * cK4.norm := by
      have h1 : (cF5.mul hl hR₁.le cH5).norm ≤ cF5.norm * cH5.norm := cF5.mul_norm_le hl hR₁.le cH5
      have h2 : cA2.norm ≤ (cF5.mul hl hR₁.le cH5).norm * cK5.norm := (cF5.mul hl hR₁.le cH5).mul_norm_le hl hR₁.le cK5
      rw [cG4.pullbackEmb_norm hR₁0.le eF, cG4.pullbackEmb_norm hR₁0.le eH] at h1
      rw [cK4.pullbackEmb_norm hR₁0.le eK] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right h1 hK4_nn)
    let a5 : Fin 5 → ℕ := ![m 0, m 1, m 2, m 3, n 2]
    let b5 : Fin 5 → ℕ := ![n 0, n 1, 0, n 3, 0]
    have hD_le : l1Dist4 m n ≤ ∑ i : Fin 5, Int.natAbs ((a5 i : ℤ) - (b5 i : ℤ)) := by
      unfold l1Dist4
      rw [Fin.sum_univ_four, Fin.sum_univ_five]
      dsimp only [a5, b5]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Nat.cast_zero, sub_zero, Int.natAbs_natCast]
      have := hnatAbs_le_add (m 2) (n 2); omega
    have heq : (fun xs : Fin 5 → ℝ =>
          F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 1) (xs 4) (xs 3) * K4 ![xs 1, xs 2, xs 3, xs 4]) =
        fun xs =>
          ((nativeGKernel lam (xs (eF 0)) (xs (eF 1)) * nativeGKernel lam (xs (eF 1)) (xs (eF 2)) *
            nativeGKernel lam (xs (eF 2)) (xs (eF 3)) * nativeGKernel lam (xs (eF 3)) (xs (eF 0))) *
           (nativeGKernel lam (xs (eH 0)) (xs (eH 1)) * nativeGKernel lam (xs (eH 1)) (xs (eH 2)) *
            nativeGKernel lam (xs (eH 2)) (xs (eH 3)) * nativeGKernel lam (xs (eH 3)) (xs (eH 0))) *
           K4 (fun i => xs (eK i))) *
          (∏ i : Fin 5, orthoQHermite lam (a5 i) (xs i) * orthoQHermite lam (b5 i) (xs i)) := by
      funext xs
      have hKeq : (fun i : Fin 4 => xs (eK i)) = ![xs 1, xs 2, xs 3, xs 4] := by
        funext i; fin_cases i <;> rfl
      rw [hKeq]
      dsimp only [F, H, fullDressedBasis4, orthoBasis4, eF, eH, a5, b5]
      rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_five]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Function.Embedding.coeFn_mk, orthoQHermite_zero]
      ring
    rw [heq]
    calc |∫ xs : Fin 5 → ℝ, _ ∂(Measure.pi fun _ : Fin 5 => μ)|
        ≤ cA2.norm * R₁⁻¹ ^ (∑ i : Fin 5, Int.natAbs ((a5 i : ℤ) - (b5 i : ℤ))) :=
          cA2.orthoQHermite_pair_inner_le hl hR₁.le a5 b5
      _ ≤ (cG4.norm * cG4.norm * cK4.norm) * R₁⁻¹ ^ (l1Dist4 m n) :=
          mul_le_mul hnormA2 (pow_le_pow_of_le_one hR₁_inv_nn hR₁_inv_le hD_le)
            (pow_nonneg hR₁_inv_nn _) (by positivity)
  · -- (4) B term (`Fin 6`)
    have hOm_c' : ContinuousOn (fun xs : Fin 6 → ℝ => Om ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5])
        (Set.pi Set.univ fun _ : Fin 6 => I) :=
      hOm_c.congr fun xs _ => congrArg Om (by funext i; fin_cases i <;> rfl)
    have hc6 : ContinuousOn (fun xs : Fin 6 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 5) (xs 3) * Om ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5])
        (Set.pi Set.univ fun _ : Fin 6 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF_c).mul (continuousOn_quad_coord_Icc 0 4 5 3 hH_c)).mul hOm_c'
    rw [← pi_integral_fin6_curried hl (f := fun a b c d e f' => F a b c d * H a e f' d * Om ![a, b, c, d, e, f']) hc6]
    let eF : Fin 4 ↪ Fin 6 := ⟨![0, 1, 2, 3], by decide⟩
    let eH : Fin 4 ↪ Fin 6 := ⟨![0, 4, 5, 3], by decide⟩
    let cF6 := cG4.pullbackEmb hR₁0.le eF
    let cH6 := cG4.pullbackEmb hR₁0.le eH
    let cB := (cF6.mul hl hR₁.le cH6).mul hl hR₁.le cOm
    have hnormB : cB.norm ≤ cG4.norm * cG4.norm * cOm.norm := by
      have h1 : (cF6.mul hl hR₁.le cH6).norm ≤ cF6.norm * cH6.norm := cF6.mul_norm_le hl hR₁.le cH6
      have h2 : cB.norm ≤ (cF6.mul hl hR₁.le cH6).norm * cOm.norm := (cF6.mul hl hR₁.le cH6).mul_norm_le hl hR₁.le cOm
      rw [cG4.pullbackEmb_norm hR₁0.le eF, cG4.pullbackEmb_norm hR₁0.le eH] at h1
      exact h2.trans (mul_le_mul_of_nonneg_right h1 hOm_nn)
    let a6 : Fin 6 → ℕ := ![m 0, m 1, m 2, m 3, n 1, n 2]
    let b6 : Fin 6 → ℕ := ![n 0, 0, 0, n 3, 0, 0]
    have hD_le : l1Dist4 m n ≤ ∑ i : Fin 6, Int.natAbs ((a6 i : ℤ) - (b6 i : ℤ)) := by
      unfold l1Dist4
      rw [Fin.sum_univ_four, Fin.sum_univ_six]
      have ha5 : a6 5 = n 2 := rfl
      have hb5 : b6 5 = 0 := rfl
      rw [ha5, hb5]
      dsimp only [a6, b6]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Nat.cast_zero, sub_zero, Int.natAbs_natCast]
      have h1 := hnatAbs_le_add (m 1) (n 1)
      have h2 := hnatAbs_le_add (m 2) (n 2)
      omega
    have heq : (fun xs : Fin 6 → ℝ =>
          F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 5) (xs 3) * Om ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5]) =
        fun xs =>
          ((nativeGKernel lam (xs (eF 0)) (xs (eF 1)) * nativeGKernel lam (xs (eF 1)) (xs (eF 2)) *
            nativeGKernel lam (xs (eF 2)) (xs (eF 3)) * nativeGKernel lam (xs (eF 3)) (xs (eF 0))) *
           (nativeGKernel lam (xs (eH 0)) (xs (eH 1)) * nativeGKernel lam (xs (eH 1)) (xs (eH 2)) *
            nativeGKernel lam (xs (eH 2)) (xs (eH 3)) * nativeGKernel lam (xs (eH 3)) (xs (eH 0))) *
           Om xs) *
          (∏ i : Fin 6, orthoQHermite lam (a6 i) (xs i) * orthoQHermite lam (b6 i) (xs i)) := by
      funext xs
      have hxs6 : (![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] : Fin 6 → ℝ) = xs := by
        funext i; fin_cases i <;> rfl
      rw [hxs6]
      dsimp only [F, H, fullDressedBasis4, orthoBasis4, eF, eH]
      rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_six]
      have ha5 : a6 5 = n 2 := rfl
      have hb5 : b6 5 = 0 := rfl
      rw [ha5, hb5]
      dsimp only [a6, b6]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Function.Embedding.coeFn_mk, orthoQHermite_zero]
      ring
    rw [heq]
    calc |∫ xs : Fin 6 → ℝ, _ ∂(Measure.pi fun _ : Fin 6 => μ)|
        ≤ cB.norm * R₁⁻¹ ^ (∑ i : Fin 6, Int.natAbs ((a6 i : ℤ) - (b6 i : ℤ))) :=
          cB.orthoQHermite_pair_inner_le hl hR₁.le a6 b6
      _ ≤ (cG4.norm * cG4.norm * cOm.norm) * R₁⁻¹ ^ (l1Dist4 m n) :=
          mul_le_mul hnormB (pow_le_pow_of_le_one hR₁_inv_nn hR₁_inv_le hD_le)
            (pow_nonneg hR₁_inv_nn _) (by positivity)

/-- **Uniform Exponential Matrix-Distance Decay of `rawTMat hl h θ`:**
independent of `h` and `θ ≥ 0`! -/
theorem rawTMat_decay {lam : ℝ} (hl : 0 < lam) :
    ∃ M_T : ℝ, 0 ≤ M_T ∧ ∀ (h : ℕ) (θ : ℝ), 0 ≤ θ → ∀ m n : HeadIdx4 h,
      |rawTMat hl h θ m n| ≤ M_T * ((1 + chebR lam) / 2)⁻¹ ^ (l1Dist4 m.val n.val) := by
  let R₁ := (1 + chebR lam) / 2
  have hR₁ : 1 < R₁ := by dsimp only [R₁]; linarith [chebR_gt_one hl]
  have hRlt : R₁ < chebR lam := by dsimp only [R₁]; linarith [chebR_gt_one hl]
  have hR₁0 : 0 < R₁ := lt_trans zero_lt_one hR₁
  let cG4 := (nativeG4_chebRep hl).weakenRadius hR₁0.le hRlt.le
  let M4 := markovChebFactor lam 4 R₁ (chebR lam) * (nativeQCumulant_chebRep hl 4).norm
  let M6 := markovChebFactor lam 6 R₁ (chebR lam) * (nativeOmegaRaw_chebRep hl).norm
  let M_T := 16 * (cG4.norm * cG4.norm * (1 + 2 * M4 + M6))
  have hG4_nn : 0 ≤ cG4.norm := cG4.norm_nonneg hR₁0.le
  have hM4_nn : 0 ≤ M4 := mul_nonneg (markovChebFactor_nonneg hl 4 hR₁0.le (by linarith [chebR_gt_one hl]))
    ((nativeQCumulant_chebRep hl 4).norm_nonneg (by linarith [chebR_gt_one hl]))
  have hM6_nn : 0 ≤ M6 := mul_nonneg (markovChebFactor_nonneg hl 6 hR₁0.le (by linarith [chebR_gt_one hl]))
    ((nativeOmegaRaw_chebRep hl).norm_nonneg (by linarith [chebR_gt_one hl]))
  refine ⟨M_T, by dsimp only [M_T]; positivity, fun h θ hθ m n => ?_⟩
  obtain ⟨cK4, hcK4⟩ := markovKernelPow_chebRep hl hR₁.le hRlt hθ (nativeQCumulant_chebRep hl 4)
  obtain ⟨cOm, hcOm⟩ := markovKernelPow_chebRep hl hR₁.le hRlt hθ (nativeOmegaRaw_chebRep hl)
  have ⟨hI, hA1, hA2, hB⟩ := fourTerm_basis_decay_aux hl hR₁ hRlt.le cK4 cOm m.val n.val
  have habs4 : ∀ u₁ u₂ u₃ u₄ : ℝ, |u₁ + u₂ + u₃ + u₄| ≤ |u₁| + |u₂| + |u₃| + |u₄| := fun u₁ u₂ u₃ u₄ =>
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  unfold rawTMat nativeFourTermForm
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  refine (mul_le_mul_of_nonneg_left (habs4 _ _ _ _) (by norm_num)).trans ?_
  have hpow_nn : 0 ≤ R₁⁻¹ ^ (l1Dist4 m.val n.val) := pow_nonneg (inv_nonneg.mpr hR₁0.le) _
  have hA1' := hA1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcK4 (by positivity)) hpow_nn)
  have hA2' := hA2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcK4 (by positivity)) hpow_nn)
  have hB' := hB.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcOm (by positivity)) hpow_nn)
  unfold nativeK4Theta nativeOmegaTheta
  dsimp only [M_T, R₁] at hI hA1' hA2' hB' ⊢
  linarith [hI, hA1', hA2', hB']

/-- **Uniform `O(θ)` Exponential Matrix-Distance Decay of `rawTMat hl h θ - rawTMat hl h 0`:**
independent of `h` and `θ ≥ 0`! -/
theorem rawTMat_sub_zero_decay {lam : ℝ} (hl : 0 < lam) :
    ∃ M_diff : ℝ, 0 ≤ M_diff ∧ ∀ (h : ℕ) (θ : ℝ), 0 ≤ θ → ∀ m n : HeadIdx4 h,
      |rawTMat hl h θ m n - rawTMat hl h 0 m n| ≤
        M_diff * θ * ((1 + chebR lam) / 2)⁻¹ ^ (l1Dist4 m.val n.val) := by
  let R₁ := (1 + chebR lam) / 2
  have hR₁ : 1 < R₁ := by dsimp only [R₁]; linarith [chebR_gt_one hl]
  have hRlt : R₁ < chebR lam := by dsimp only [R₁]; linarith [chebR_gt_one hl]
  have hR₁0 : 0 < R₁ := lt_trans zero_lt_one hR₁
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  let cG4 := (nativeG4_chebRep hl).weakenRadius hR₁0.le hRlt.le
  let D4 := markovDiffChebFactor lam 4 R₁ (chebR lam) * (nativeQCumulant_chebRep hl 4).norm
  let D6 := markovDiffChebFactor lam 6 R₁ (chebR lam) * (nativeOmegaRaw_chebRep hl).norm
  let M_diff := 16 * (cG4.norm * cG4.norm * (2 * D4 + D6))
  have hG4_nn : 0 ≤ cG4.norm := cG4.norm_nonneg hR₁0.le
  have hD4_nn : 0 ≤ D4 := mul_nonneg (markovDiffChebFactor_nonneg hl 4 hR₁0.le (by linarith [chebR_gt_one hl]))
    ((nativeQCumulant_chebRep hl 4).norm_nonneg (by linarith [chebR_gt_one hl]))
  have hD6_nn : 0 ≤ D6 := mul_nonneg (markovDiffChebFactor_nonneg hl 6 hR₁0.le (by linarith [chebR_gt_one hl]))
    ((nativeOmegaRaw_chebRep hl).norm_nonneg (by linarith [chebR_gt_one hl]))
  refine ⟨M_diff, by dsimp only [M_diff]; positivity, fun h θ hθ m n => ?_⟩
  obtain ⟨cK4_θ, _⟩ := markovKernelPow_chebRep hl hR₁.le hRlt hθ (nativeQCumulant_chebRep hl 4)
  obtain ⟨cOm_θ, _⟩ := markovKernelPow_chebRep hl hR₁.le hRlt hθ (nativeOmegaRaw_chebRep hl)
  obtain ⟨cK4_d, hcK4_d⟩ := markovKernelPow_sub_self_chebRep hl hR₁.le hRlt hθ (nativeQCumulant_chebRep hl 4)
  obtain ⟨cOm_d, hcOm_d⟩ := markovKernelPow_sub_self_chebRep hl hR₁.le hRlt hθ (nativeOmegaRaw_chebRep hl)
  -- Express `rawTMat hl h θ m n - rawTMat hl h 0 m n` as `16 * (A1_diff + A2_diff + B_diff)`!
  let F := fullDressedBasis4 lam m.val
  let H := fullDressedBasis4 lam n.val
  have hF_c := fullDressedBasis4_continuousOn hl m.val
  have hH_c := fullDressedBasis4_continuousOn hl n.val
  have hK4θ_c := cK4_θ.continuousOn_Icc hl hR₁
  have hK40_c : ContinuousOn (nativeK4Theta hl 0) (Set.pi Set.univ fun _ : Fin 4 => I) :=
    ((nativeQCumulant_chebRep hl 4).continuousOn_Icc hl (chebR_gt_one hl)).congr fun xs hxs =>
      nativeK4Theta_zero hl (fun i => hxs i (Set.mem_univ _))
  have hK4d_c := cK4_d.continuousOn_Icc hl hR₁
  have hOmθ_c := cOm_θ.continuousOn_Icc hl hR₁
  have hOm0_c : ContinuousOn (nativeOmegaTheta hl 0) (Set.pi Set.univ fun _ : Fin 6 => I) :=
    ((nativeOmegaRaw_chebRep hl).continuousOn_Icc hl (chebR_gt_one hl)).congr fun xs hxs =>
      nativeOmegaTheta_zero hl (fun i => hxs i (Set.mem_univ _))
  have hOmd_c := cOm_d.continuousOn_Icc hl hR₁
  have hA1_eq : (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁,
        F x₀ x₁ x₂ x₃ * H x₀ y₁ x₂ x₃ * nativeK4Theta hl θ ![x₀, x₁, x₂, y₁] ∂μ ∂μ ∂μ ∂μ ∂μ) -
      (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁,
        F x₀ x₁ x₂ x₃ * H x₀ y₁ x₂ x₃ * nativeK4Theta hl 0 ![x₀, x₁, x₂, y₁] ∂μ ∂μ ∂μ ∂μ ∂μ) =
      ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁,
        F x₀ x₁ x₂ x₃ * H x₀ y₁ x₂ x₃ *
          (markovKernelPow hl θ (nativeQCumulantDensity hl) ![x₀, x₁, x₂, y₁] -
            nativeQCumulantDensity hl ![x₀, x₁, x₂, y₁]) ∂μ ∂μ ∂μ ∂μ ∂μ := by
    have hc1 : ContinuousOn (fun xs : Fin 5 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 2) (xs 3) * nativeK4Theta hl θ ![xs 0, xs 1, xs 2, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF_c).mul (continuousOn_quad_coord_Icc 0 4 2 3 hH_c)).mul
        (continuousOn_vec4_Icc 0 1 2 4 hK4θ_c)
    have hc2 : ContinuousOn (fun xs : Fin 5 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 2) (xs 3) * nativeK4Theta hl 0 ![xs 0, xs 1, xs 2, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF_c).mul (continuousOn_quad_coord_Icc 0 4 2 3 hH_c)).mul
        (continuousOn_vec4_Icc 0 1 2 4 hK40_c)
    have hcd : ContinuousOn (fun xs : Fin 5 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 2) (xs 3) *
          (markovKernelPow hl θ (nativeQCumulantDensity hl) ![xs 0, xs 1, xs 2, xs 4] -
            nativeQCumulantDensity hl ![xs 0, xs 1, xs 2, xs 4]))
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF_c).mul (continuousOn_quad_coord_Icc 0 4 2 3 hH_c)).mul
        (continuousOn_vec4_Icc 0 1 2 4 hK4d_c)
    rw [← pi_integral_fin5_curried hl (f := fun a b c d e => F a b c d * H a e c d * nativeK4Theta hl θ ![a, b, c, e]) hc1,
      ← pi_integral_fin5_curried hl (f := fun a b c d e => F a b c d * H a e c d * nativeK4Theta hl 0 ![a, b, c, e]) hc2,
      ← pi_integral_fin5_curried hl (f := fun a b c d e => F a b c d * H a e c d *
        (markovKernelPow hl θ (nativeQCumulantDensity hl) ![a, b, c, e] - nativeQCumulantDensity hl ![a, b, c, e])) hcd,
      ← integral_sub (qLaw_pi_integrable_of_continuousOn hl hc1) (qLaw_pi_integrable_of_continuousOn hl hc2)]
    refine integral_congr_ae ((qLaw_pi_ae_mem_Icc hl 5).mono fun xs hxs => ?_)
    have h4 : ∀ i : Fin 4, (![xs 0, xs 1, xs 2, xs 4] : Fin 4 → ℝ) i ∈ I := fun i => by
      fin_cases i; exact hxs 0; exact hxs 1; exact hxs 2; exact hxs 4
    dsimp only; rw [nativeK4Theta_zero hl h4]; unfold nativeK4Theta; ring
  have hA2_eq : (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₂,
        F x₀ x₁ x₂ x₃ * H x₀ x₁ y₂ x₃ * nativeK4Theta hl θ ![x₁, x₂, x₃, y₂] ∂μ ∂μ ∂μ ∂μ ∂μ) -
      (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₂,
        F x₀ x₁ x₂ x₃ * H x₀ x₁ y₂ x₃ * nativeK4Theta hl 0 ![x₁, x₂, x₃, y₂] ∂μ ∂μ ∂μ ∂μ ∂μ) =
      ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₂,
        F x₀ x₁ x₂ x₃ * H x₀ x₁ y₂ x₃ *
          (markovKernelPow hl θ (nativeQCumulantDensity hl) ![x₁, x₂, x₃, y₂] -
            nativeQCumulantDensity hl ![x₁, x₂, x₃, y₂]) ∂μ ∂μ ∂μ ∂μ ∂μ := by
    have hc1 : ContinuousOn (fun xs : Fin 5 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 1) (xs 4) (xs 3) * nativeK4Theta hl θ ![xs 1, xs 2, xs 3, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF_c).mul (continuousOn_quad_coord_Icc 0 1 4 3 hH_c)).mul
        (continuousOn_vec4_Icc 1 2 3 4 hK4θ_c)
    have hc2 : ContinuousOn (fun xs : Fin 5 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 1) (xs 4) (xs 3) * nativeK4Theta hl 0 ![xs 1, xs 2, xs 3, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF_c).mul (continuousOn_quad_coord_Icc 0 1 4 3 hH_c)).mul
        (continuousOn_vec4_Icc 1 2 3 4 hK40_c)
    have hcd : ContinuousOn (fun xs : Fin 5 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 1) (xs 4) (xs 3) *
          (markovKernelPow hl θ (nativeQCumulantDensity hl) ![xs 1, xs 2, xs 3, xs 4] -
            nativeQCumulantDensity hl ![xs 1, xs 2, xs 3, xs 4]))
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF_c).mul (continuousOn_quad_coord_Icc 0 1 4 3 hH_c)).mul
        (continuousOn_vec4_Icc 1 2 3 4 hK4d_c)
    rw [← pi_integral_fin5_curried hl (f := fun a b c d e => F a b c d * H a b e d * nativeK4Theta hl θ ![b, c, d, e]) hc1,
      ← pi_integral_fin5_curried hl (f := fun a b c d e => F a b c d * H a b e d * nativeK4Theta hl 0 ![b, c, d, e]) hc2,
      ← pi_integral_fin5_curried hl (f := fun a b c d e => F a b c d * H a b e d *
        (markovKernelPow hl θ (nativeQCumulantDensity hl) ![b, c, d, e] - nativeQCumulantDensity hl ![b, c, d, e])) hcd,
      ← integral_sub (qLaw_pi_integrable_of_continuousOn hl hc1) (qLaw_pi_integrable_of_continuousOn hl hc2)]
    refine integral_congr_ae ((qLaw_pi_ae_mem_Icc hl 5).mono fun xs hxs => ?_)
    have h4 : ∀ i : Fin 4, (![xs 1, xs 2, xs 3, xs 4] : Fin 4 → ℝ) i ∈ I := fun i => by
      fin_cases i; exact hxs 1; exact hxs 2; exact hxs 3; exact hxs 4
    dsimp only; rw [nativeK4Theta_zero hl h4]; unfold nativeK4Theta; ring
  have hB_eq : (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁, ∫ y₂,
        F x₀ x₁ x₂ x₃ * H x₀ y₁ y₂ x₃ * nativeOmegaTheta hl θ ![x₀, x₁, x₂, x₃, y₁, y₂] ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ) -
      (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁, ∫ y₂,
        F x₀ x₁ x₂ x₃ * H x₀ y₁ y₂ x₃ * nativeOmegaTheta hl 0 ![x₀, x₁, x₂, x₃, y₁, y₂] ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ) =
      ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁, ∫ y₂,
        F x₀ x₁ x₂ x₃ * H x₀ y₁ y₂ x₃ *
          (markovKernelPow hl θ (nativeOmegaRaw hl) ![x₀, x₁, x₂, x₃, y₁, y₂] -
            nativeOmegaRaw hl ![x₀, x₁, x₂, x₃, y₁, y₂]) ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ := by
    have hOmθ_c' : ContinuousOn (fun xs : Fin 6 → ℝ => nativeOmegaTheta hl θ ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5])
        (Set.pi Set.univ fun _ : Fin 6 => I) :=
      hOmθ_c.congr fun xs _ => congrArg (nativeOmegaTheta hl θ) (by funext i; fin_cases i <;> rfl)
    have hOm0_c' : ContinuousOn (fun xs : Fin 6 → ℝ => nativeOmegaTheta hl 0 ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5])
        (Set.pi Set.univ fun _ : Fin 6 => I) :=
      hOm0_c.congr fun xs _ => congrArg (nativeOmegaTheta hl 0) (by funext i; fin_cases i <;> rfl)
    have hOmd_c' : ContinuousOn (fun xs : Fin 6 → ℝ =>
        markovKernelPow hl θ (nativeOmegaRaw hl) ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] -
          nativeOmegaRaw hl ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5])
        (Set.pi Set.univ fun _ : Fin 6 => I) :=
      hOmd_c.congr fun xs _ => by
        have hxs6 : (![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] : Fin 6 → ℝ) = xs := by funext i; fin_cases i <;> rfl
        rw [hxs6]
    have hc1 : ContinuousOn (fun xs : Fin 6 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 5) (xs 3) * nativeOmegaTheta hl θ ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5])
        (Set.pi Set.univ fun _ : Fin 6 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF_c).mul (continuousOn_quad_coord_Icc 0 4 5 3 hH_c)).mul hOmθ_c'
    have hc2 : ContinuousOn (fun xs : Fin 6 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 5) (xs 3) * nativeOmegaTheta hl 0 ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5])
        (Set.pi Set.univ fun _ : Fin 6 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF_c).mul (continuousOn_quad_coord_Icc 0 4 5 3 hH_c)).mul hOm0_c'
    have hcd : ContinuousOn (fun xs : Fin 6 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 5) (xs 3) *
          (markovKernelPow hl θ (nativeOmegaRaw hl) ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] -
            nativeOmegaRaw hl ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5]))
        (Set.pi Set.univ fun _ : Fin 6 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF_c).mul (continuousOn_quad_coord_Icc 0 4 5 3 hH_c)).mul hOmd_c'
    rw [← pi_integral_fin6_curried hl (f := fun a b c d e f' => F a b c d * H a e f' d * nativeOmegaTheta hl θ ![a, b, c, d, e, f']) hc1,
      ← pi_integral_fin6_curried hl (f := fun a b c d e f' => F a b c d * H a e f' d * nativeOmegaTheta hl 0 ![a, b, c, d, e, f']) hc2,
      ← pi_integral_fin6_curried hl (f := fun a b c d e f' => F a b c d * H a e f' d *
        (markovKernelPow hl θ (nativeOmegaRaw hl) ![a, b, c, d, e, f'] - nativeOmegaRaw hl ![a, b, c, d, e, f'])) hcd,
      ← integral_sub (qLaw_pi_integrable_of_continuousOn hl hc1) (qLaw_pi_integrable_of_continuousOn hl hc2)]
    refine integral_congr_ae ((qLaw_pi_ae_mem_Icc hl 6).mono fun xs hxs => ?_)
    have hxs6 : (![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] : Fin 6 → ℝ) = xs := by funext i; fin_cases i <;> rfl
    dsimp only; rw [hxs6, nativeOmegaTheta_zero hl hxs]; unfold nativeOmegaTheta; ring
  have ⟨_, hA1, hA2, hB⟩ := fourTerm_basis_decay_aux hl hR₁ hRlt.le cK4_d cOm_d m.val n.val
  have hpow_nn : 0 ≤ R₁⁻¹ ^ (l1Dist4 m.val n.val) := pow_nonneg (inv_nonneg.mpr hR₁0.le) _
  have hA1' := hA1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by dsimp only [D4]; linarith [hcK4_d] : cK4_d.norm ≤ D4 * θ) (by positivity)) hpow_nn)
  have hA2' := hA2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by dsimp only [D4]; linarith [hcK4_d] : cK4_d.norm ≤ D4 * θ) (by positivity)) hpow_nn)
  have hB' := hB.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by dsimp only [D6]; linarith [hcOm_d] : cOm_d.norm ≤ D6 * θ) (by positivity)) hpow_nn)
  have hrew : ∀ i0 a₁ a₂ b a₁' a₂' b' : ℝ,
      16 * (i0 + a₁ + a₂ + b) - 16 * (i0 + a₁' + a₂' + b') =
      16 * ((a₁ - a₁') + (a₂ - a₂') + (b - b')) := fun _ _ _ _ _ _ _ => by ring
  unfold rawTMat nativeFourTermForm
  change |16 * (_ + _ + _ + _) - 16 * (_ + _ + _ + _)| ≤ _
  rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  have habs3 : ∀ u₁ u₂ u₃ : ℝ, |u₁ + u₂ + u₃| ≤ |u₁| + |u₂| + |u₃| := fun u₁ u₂ u₃ =>
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  dsimp only [F, H, μ] at hA1_eq hA2_eq hB_eq hA1' hA2' hB'
  rw [hA1_eq, hA2_eq, hB_eq]
  refine (mul_le_mul_of_nonneg_left (habs3 _ _ _) (by norm_num)).trans ?_
  dsimp only [M_diff, R₁] at hA1' hA2' hB' ⊢
  linarith [hA1', hA2', hB']

/-! ### 3. Mixed-`H^s` Weights, Softened Weights `W_δ`, Schur Test, and Uniform Row/Column Sums -/

/-- Standard mixed-`H^s` weight `∏_{i<4} (m_i + 1)^s`. -/
def stdWeight (s : ℕ) (m : Fin 4 → ℕ) : ℝ :=
  ∏ i : Fin 4, ((m i : ℝ) + 1) ^ s

/-- Softened mixed-`H^s` weight `W_δ(m) = ∏_{i<4} (1 + δ m_i)^s`. -/
def softWeight (s : ℕ) (δ : ℝ) (m : Fin 4 → ℕ) : ℝ :=
  ∏ i : Fin 4, (1 + δ * (m i : ℝ)) ^ s

theorem stdWeight_pos (s : ℕ) (m : Fin 4 → ℕ) : 0 < stdWeight s m :=
  Finset.prod_pos fun _ _ => pow_pos (by positivity) s

theorem softWeight_pos (s : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (m : Fin 4 → ℕ) : 0 < softWeight s δ m :=
  Finset.prod_pos fun _ _ => pow_pos (by positivity) s

theorem stdWeight_cyc (s : ℕ) (m : Fin 4 → ℕ) : stdWeight s (cycShift4 m) = stdWeight s m := by
  unfold stdWeight cycShift4
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]; ring

theorem stdWeight_rev (s : ℕ) (m : Fin 4 → ℕ) : stdWeight s (revShift4 m) = stdWeight s m := by
  unfold stdWeight revShift4
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]; ring

theorem softWeight_cyc (s : ℕ) (δ : ℝ) (m : Fin 4 → ℕ) :
    softWeight s δ (cycShift4 m) = softWeight s δ m := by
  unfold softWeight cycShift4
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]; ring

theorem softWeight_rev (s : ℕ) (δ : ℝ) (m : Fin 4 → ℕ) :
    softWeight s δ (revShift4 m) = softWeight s δ m := by
  unfold softWeight revShift4
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]; ring

/-- Head-independent equivalence `δ^{4s} stdWeight s m ≤ softWeight s δ m ≤ stdWeight s m` for `0 < δ ≤ 1`. -/
theorem softWeight_equiv_stdWeight (s : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (m : Fin 4 → ℕ) :
    δ ^ (4 * s) * stdWeight s m ≤ softWeight s δ m ∧ softWeight s δ m ≤ stdWeight s m := by
  unfold stdWeight softWeight
  constructor
  · have hpow : δ ^ (4 * s) = ∏ _i : Fin 4, δ ^ s := by
      rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ s
    nlinarith [Nat.cast_nonneg (α := ℝ) (m i)]
  · refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
    refine pow_le_pow_left₀ (by positivity) ?_ s
    nlinarith [Nat.cast_nonneg (α := ℝ) (m i)]

/-- Elementary inequality `(1 + x)^k - 1 ≤ k * x * (1 + x)^k` for `x ≥ 0`. -/
private theorem one_add_pow_sub_one_le {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (1 + x) ^ k - 1 ≤ (k : ℝ) * x * (1 + x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1x : 1 ≤ 1 + x := by linarith
    have hp : 1 ≤ (1 + x) ^ k := one_le_pow₀ h1x
    have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 + x)
    have hx_le : x ≤ x * (1 + x) ^ k := le_mul_of_one_le_right hx hp
    have hx_le2 : x * (1 + x) ^ k ≤ x * ((1 + x) * (1 + x) ^ k) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h1x) hx
    rw [pow_succ', Nat.cast_add, Nat.cast_one]
    linarith

/-- Key softened-weight ratio bound:
`|softWeight s δ m / softWeight s δ n - 1| ≤ δ * (4 * s) * d₁(m,n) * (1 + d₁(m,n))^{4s}`
for ALL `0 < δ ≤ 1` and ALL `m, n : Fin 4 → ℕ`. -/
theorem softWeight_ratio_sub_one_le (s : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (m n : Fin 4 → ℕ) :
    |softWeight s δ m / softWeight s δ n - 1| ≤
      δ * (4 * (s : ℝ)) * (l1Dist4 m n : ℝ) * (1 + (l1Dist4 m n : ℝ)) ^ (4 * s) := by
  have h1d : ∀ a b : ℕ,
      1 + δ * (a : ℝ) ≤ (1 + δ * (b : ℝ)) * (1 + δ * (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ)) := fun a b => by
    have hab : (a : ℝ) ≤ (b : ℝ) + (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ) := by
      have : a ≤ b + Int.natAbs ((a : ℤ) - (b : ℤ)) := by omega
      exact_mod_cast this
    have hd_nn : 0 ≤ (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ) := Nat.cast_nonneg _
    have hprod_nn : 0 ≤ (δ * (b : ℝ)) * (δ * (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ)) := by positivity
    have hmul_hab : δ * (a : ℝ) ≤ δ * ((b : ℝ) + (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ)) :=
      mul_le_mul_of_nonneg_left hab hδ0.le
    linarith
  have hratio_le : ∀ p q : Fin 4 → ℕ,
      softWeight s δ p / softWeight s δ q ≤ (1 + δ * (l1Dist4 p q : ℝ)) ^ (4 * s) := fun p q => by
    unfold softWeight
    rw [← Finset.prod_div_distrib]
    have hprod_le : (∏ i : Fin 4, ((1 + δ * (p i : ℝ)) / (1 + δ * (q i : ℝ))) ^ s) ≤
        ∏ i : Fin 4, (1 + δ * (Int.natAbs ((p i : ℤ) - (q i : ℤ)) : ℝ)) ^ s := by
      refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
      refine pow_le_pow_left₀ (by positivity) ?_ s
      rw [div_le_iff₀ (by positivity)]
      exact (h1d (p i) (q i)).trans_eq (mul_comm _ _)
    have hstep1 : (∏ i : Fin 4, (1 + δ * (p i : ℝ)) ^ s / (1 + δ * (q i : ℝ)) ^ s) =
        ∏ i : Fin 4, ((1 + δ * (p i : ℝ)) / (1 + δ * (q i : ℝ))) ^ s :=
      Finset.prod_congr rfl fun i _ => (div_pow _ _ s).symm
    rw [hstep1]
    refine hprod_le.trans ?_
    have hpow4 : (1 + δ * (l1Dist4 p q : ℝ)) ^ (4 * s) =
        ∏ _i : Fin 4, (1 + δ * (l1Dist4 p q : ℝ)) ^ s := by
      rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm s 4]
    rw [hpow4]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
    refine pow_le_pow_left₀ (by positivity) ?_ s
    have hle : Int.natAbs ((p i : ℤ) - (q i : ℤ)) ≤ l1Dist4 p q :=
      Finset.single_le_sum (f := fun j : Fin 4 => Int.natAbs ((p j : ℤ) - (q j : ℤ)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hleR : (Int.natAbs ((p i : ℤ) - (q i : ℤ)) : ℝ) ≤ (l1Dist4 p q : ℝ) := by exact_mod_cast hle
    nlinarith
  let d : ℝ := (l1Dist4 m n : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hU : softWeight s δ m / softWeight s δ n ≤ (1 + δ * d) ^ (4 * s) := hratio_le m n
  have hL_inv : softWeight s δ n / softWeight s δ m ≤ (1 + δ * d) ^ (4 * s) := by
    have h := hratio_le n m
    rwa [l1Dist4_comm] at h
  have hwm : 0 < softWeight s δ m := softWeight_pos s hδ0.le m
  have hwn : 0 < softWeight s δ n := softWeight_pos s hδ0.le n
  have h1dd : 0 < (1 + δ * d) ^ (4 * s) := by positivity
  have hL : ((1 + δ * d) ^ (4 * s))⁻¹ ≤ softWeight s δ m / softWeight s δ n := by
    rw [inv_le_comm₀ h1dd (div_pos hwm hwn), inv_div]
    exact hL_inv
  have hbound_pow : (1 + δ * d) ^ (4 * s) - 1 ≤ δ * (4 * (s : ℝ)) * d * (1 + d) ^ (4 * s) := by
    have h1 := one_add_pow_sub_one_le (mul_nonneg hδ0.le hd) (4 * s)
    have h2 : (1 + δ * d) ^ (4 * s) ≤ (1 + d) ^ (4 * s) :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) (4 * s)
    push_cast at h1
    calc (1 + δ * d) ^ (4 * s) - 1
        ≤ (4 * (s : ℝ)) * (δ * d) * (1 + δ * d) ^ (4 * s) := h1
      _ ≤ (4 * (s : ℝ)) * (δ * d) * (1 + d) ^ (4 * s) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = δ * (4 * (s : ℝ)) * d * (1 + d) ^ (4 * s) := by ring
  have hbound_inv : 1 - ((1 + δ * d) ^ (4 * s))⁻¹ ≤ δ * (4 * (s : ℝ)) * d * (1 + d) ^ (4 * s) := by
    have h1 : 1 - ((1 + δ * d) ^ (4 * s))⁻¹ = ((1 + δ * d) ^ (4 * s) - 1) / (1 + δ * d) ^ (4 * s) := by
      field_simp [h1dd.ne']
    have h2 : ((1 + δ * d) ^ (4 * s) - 1) / (1 + δ * d) ^ (4 * s) ≤ (1 + δ * d) ^ (4 * s) - 1 := by
      refine div_le_self ?_ (one_le_pow₀ (by nlinarith))
      linarith [one_le_pow₀ (n := 4 * s) (show (1 : ℝ) ≤ 1 + δ * d by nlinarith)]
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Standard weight ratio bound `stdWeight s m / stdWeight s n ≤ (1 + d₁(m,n))^{4s}`. -/
theorem stdWeight_ratio_le (s : ℕ) (m n : Fin 4 → ℕ) :
    stdWeight s m / stdWeight s n ≤ (1 + (l1Dist4 m n : ℝ)) ^ (4 * s) := by
  have heq : ∀ p : Fin 4 → ℕ, stdWeight s p = softWeight s 1 p := fun p => by
    unfold stdWeight softWeight
    refine Finset.prod_congr rfl fun i _ => by ring
  rw [heq m, heq n]
  have h := softWeight_ratio_sub_one_le s zero_lt_one le_rfl m n
  -- Directly via `hratio_le` at `δ = 1`:
  unfold softWeight
  rw [← Finset.prod_div_distrib]
  have hstep1 : (∏ i : Fin 4, (1 + 1 * (m i : ℝ)) ^ s / (1 + 1 * (n i : ℝ)) ^ s) =
      ∏ i : Fin 4, ((1 + (m i : ℝ)) / (1 + (n i : ℝ))) ^ s :=
    Finset.prod_congr rfl fun i _ => by rw [one_mul, one_mul, div_pow]
  rw [hstep1]
  have hpow4 : (1 + (l1Dist4 m n : ℝ)) ^ (4 * s) = ∏ _i : Fin 4, (1 + (l1Dist4 m n : ℝ)) ^ s := by
    rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
  rw [hpow4]
  refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
  refine pow_le_pow_left₀ (by positivity) ?_ s
  rw [div_le_iff₀ (by positivity)]
  have hle : m i ≤ n i + l1Dist4 m n := by
    have h1 : Int.natAbs ((m i : ℤ) - (n i : ℤ)) ≤ l1Dist4 m n :=
      Finset.single_le_sum (f := fun j : Fin 4 => Int.natAbs ((m j : ℤ) - (n j : ℤ)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hleR : (m i : ℝ) ≤ (n i : ℝ) + (l1Dist4 m n : ℝ) := by exact_mod_cast hle
  nlinarith [Nat.cast_nonneg (α := ℝ) (n i), Nat.cast_nonneg (α := ℝ) (l1Dist4 m n)]

/-- Mixed-`H^s` norm squared on `HeadIdx4 h → ℂ`. -/
def hsNormSq (s : ℕ) {h : ℕ} (v : HeadIdx4 h → ℂ) : ℝ :=
  ∑ m : HeadIdx4 h, (stdWeight s m.val) ^ 2 * ‖v m‖ ^ 2

/-- Mixed-`H^s` norm on `HeadIdx4 h → ℂ`. -/
def hsNorm (s : ℕ) {h : ℕ} (v : HeadIdx4 h → ℂ) : ℝ :=
  Real.sqrt (hsNormSq s v)

theorem hsNormSq_nonneg (s : ℕ) {h : ℕ} (v : HeadIdx4 h → ℂ) : 0 ≤ hsNormSq s v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem hsNorm_nonneg (s : ℕ) {h : ℕ} (v : HeadIdx4 h → ℂ) : 0 ≤ hsNorm s v :=
  Real.sqrt_nonneg _

theorem hsNorm_eq_zero_iff (s : ℕ) {h : ℕ} {v : HeadIdx4 h → ℂ} :
    hsNorm s v = 0 ↔ v = 0 := by
  unfold hsNorm hsNormSq
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => by positivity),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)]
  constructor
  · intro h0; funext m
    have hm := h0 m (Finset.mem_univ m)
    rcases mul_eq_zero.mp hm with hw | hv
    · exact absurd (sq_eq_zero_iff.mp hw) (stdWeight_pos s m.val).ne'
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv)
  · intro hv m _; subst hv; simp

theorem hsNorm_sub_comm (s : ℕ) {h : ℕ} (u v : HeadIdx4 h → ℂ) :
    hsNorm s (u - v) = hsNorm s (v - u) := by
  unfold hsNorm hsNormSq
  congr 1; refine Finset.sum_congr rfl fun m _ => ?_
  rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev]

theorem hsNorm_add_le (s : ℕ) {h : ℕ} (u v : HeadIdx4 h → ℂ) :
    hsNorm s (u + v) ≤ hsNorm s u + hsNorm s v := by
  have hsq : hsNormSq s (u + v) ≤ (hsNorm s u + hsNorm s v) ^ 2 := by
    have hcs : ∑ m : HeadIdx4 h, (stdWeight s m.val * ‖u m‖) * (stdWeight s m.val * ‖v m‖) ≤
        hsNorm s u * hsNorm s v := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun m : HeadIdx4 h => stdWeight s m.val * ‖u m‖)
        (fun m : HeadIdx4 h => stdWeight s m.val * ‖v m‖)
      have hsq_u : (∑ m : HeadIdx4 h, (stdWeight s m.val * ‖u m‖) ^ 2) = hsNormSq s u := by
        unfold hsNormSq; refine Finset.sum_congr rfl fun m _ => by ring
      have hsq_v : (∑ m : HeadIdx4 h, (stdWeight s m.val * ‖v m‖) ^ 2) = hsNormSq s v := by
        unfold hsNormSq; refine Finset.sum_congr rfl fun m _ => by ring
      rw [hsq_u, hsq_v] at h1
      have hnn : 0 ≤ ∑ m : HeadIdx4 h, (stdWeight s m.val * ‖u m‖) * (stdWeight s m.val * ‖v m‖) :=
        Finset.sum_nonneg fun m _ =>
          mul_nonneg (mul_nonneg (stdWeight_pos s m.val).le (norm_nonneg _))
            (mul_nonneg (stdWeight_pos s m.val).le (norm_nonneg _))
      calc ∑ m : HeadIdx4 h, (stdWeight s m.val * ‖u m‖) * (stdWeight s m.val * ‖v m‖)
          = Real.sqrt ((∑ m : HeadIdx4 h, (stdWeight s m.val * ‖u m‖) * (stdWeight s m.val * ‖v m‖)) ^ 2) :=
            (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt (hsNormSq s u * hsNormSq s v) := Real.sqrt_le_sqrt h1
        _ = hsNorm s u * hsNorm s v := Real.sqrt_mul (hsNormSq_nonneg s u) _
    have htri : hsNormSq s (u + v) ≤
        hsNormSq s u + 2 * (∑ m : HeadIdx4 h, (stdWeight s m.val * ‖u m‖) * (stdWeight s m.val * ‖v m‖)) + hsNormSq s v := by
      unfold hsNormSq
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [Pi.add_apply]
      have hnm := norm_add_le (u m) (v m)
      have hsq_nm : ‖u m + v m‖ ^ 2 ≤ (‖u m‖ + ‖v m‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnm 2
      have hw : 0 ≤ (stdWeight s m.val) ^ 2 := sq_nonneg _
      have hmul_sq := mul_le_mul_of_nonneg_left hsq_nm hw
      linarith
    have hsu : (hsNorm s u) ^ 2 = hsNormSq s u := Real.sq_sqrt (hsNormSq_nonneg s u)
    have hsv : (hsNorm s v) ^ 2 = hsNormSq s v := Real.sq_sqrt (hsNormSq_nonneg s v)
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (hsNorm_nonneg s u) (hsNorm_nonneg s v), hsq⟩

theorem hsNorm_sub_le (s : ℕ) {h : ℕ} (u v : HeadIdx4 h → ℂ) :
    hsNorm s u - hsNorm s v ≤ hsNorm s (u - v) := by
  have h := hsNorm_add_le s (u - v) v
  rw [sub_add_cancel] at h
  linarith

/-- `hermCyclicProj h` is an `H^s`-contraction (since `stdWeight s` is cyclic/reversal invariant). -/
theorem hsNorm_hermCyclicProj_le (s : ℕ) (h : ℕ) (v : HeadIdx4 h → ℂ) :
    hsNorm s (hermCyclicProj h v) ≤ hsNorm s v := by
  refine Real.sqrt_le_sqrt ?_
  have hw_eq : ∀ u : HeadIdx4 h → ℂ, hsNormSq s u = l2NormSq4 (fun m => (stdWeight s m.val : ℂ) * u m) := fun u => by
    unfold hsNormSq l2NormSq4
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (stdWeight_pos s m.val).le, mul_pow]
  rw [hw_eq, hw_eq, ← hermCyclicProj_comm_symWeight h (fun m => stdWeight s m.val)
    (fun m => stdWeight_cyc s m.val) (fun m => stdWeight_rev s m.val) v]
  exact hermCyclicProj_l2_le h _

/-- Cauchy–Schwarz for `realInner4`. -/
theorem abs_realInner4_le {h : ℕ} (u v : HeadIdx4 h → ℂ) :
    |realInner4 u v| ≤ Real.sqrt (l2NormSq4 u) * Real.sqrt (l2NormSq4 v) := by
  have h1 : |realInner4 u v| ≤ ∑ m : HeadIdx4 h, ‖u m‖ * ‖v m‖ := by
    unfold realInner4
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    calc |(conj (u m) * v m).re| ≤ ‖conj (u m) * v m‖ := Complex.abs_re_le_norm _
      _ = ‖u m‖ * ‖v m‖ := by rw [norm_mul, RCLike.norm_conj]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m : HeadIdx4 h => ‖u m‖) (fun m : HeadIdx4 h => ‖v m‖)
  have hnn : 0 ≤ ∑ m : HeadIdx4 h, ‖u m‖ * ‖v m‖ := Finset.sum_nonneg fun _ _ => by positivity
  refine h1.trans ?_
  calc ∑ m : HeadIdx4 h, ‖u m‖ * ‖v m‖
      = Real.sqrt ((∑ m : HeadIdx4 h, ‖u m‖ * ‖v m‖) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (l2NormSq4 u * l2NormSq4 v) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt (l2NormSq4 u) * Real.sqrt (l2NormSq4 v) := Real.sqrt_mul (l2NormSq4_nonneg u) _

/-- **Finite-Dimensional Schur Test on `HeadIdx4 h → ℂ`:**
if every row sum and column sum of `|K m n|` is `≤ M`, then the matrix operator has `L² → L²` norm `≤ M`. -/
theorem schur_test_l2 {h : ℕ} (K : HeadIdx4 h → HeadIdx4 h → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hrow : ∀ m : HeadIdx4 h, ∑ n : HeadIdx4 h, |K m n| ≤ M)
    (hcol : ∀ n : HeadIdx4 h, ∑ m : HeadIdx4 h, |K m n| ≤ M)
    (v : HeadIdx4 h → ℂ) :
    l2NormSq4 (fun m => ∑ n : HeadIdx4 h, (K m n : ℂ) * v n) ≤ M ^ 2 * l2NormSq4 v := by
  unfold l2NormSq4
  have hrow_sq : ∀ m : HeadIdx4 h,
      ‖∑ n : HeadIdx4 h, (K m n : ℂ) * v n‖ ^ 2 ≤
        M * ∑ n : HeadIdx4 h, |K m n| * ‖v n‖ ^ 2 := fun m => by
    have htri : ‖∑ n : HeadIdx4 h, (K m n : ℂ) * v n‖ ≤ ∑ n : HeadIdx4 h, |K m n| * ‖v n‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun n : HeadIdx4 h => Real.sqrt |K m n|)
      (fun n : HeadIdx4 h => Real.sqrt |K m n| * ‖v n‖)
    have hlhs : (∑ n : HeadIdx4 h, Real.sqrt |K m n| * (Real.sqrt |K m n| * ‖v n‖)) =
        ∑ n : HeadIdx4 h, |K m n| * ‖v n‖ := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have hr1 : (∑ n : HeadIdx4 h, (Real.sqrt |K m n|) ^ 2) = ∑ n : HeadIdx4 h, |K m n| :=
      Finset.sum_congr rfl fun n _ => Real.sq_sqrt (abs_nonneg _)
    have hr2 : (∑ n : HeadIdx4 h, (Real.sqrt |K m n| * ‖v n‖) ^ 2) = ∑ n : HeadIdx4 h, |K m n| * ‖v n‖ ^ 2 :=
      Finset.sum_congr rfl fun n _ => by rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
    rw [hlhs, hr1, hr2] at hcs
    calc ‖∑ n : HeadIdx4 h, (K m n : ℂ) * v n‖ ^ 2
        ≤ (∑ n : HeadIdx4 h, |K m n| * ‖v n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ n : HeadIdx4 h, |K m n|) * (∑ n : HeadIdx4 h, |K m n| * ‖v n‖ ^ 2) := hcs
      _ ≤ M * (∑ n : HeadIdx4 h, |K m n| * ‖v n‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (hrow m) (Finset.sum_nonneg fun _ _ => by positivity)
  calc ∑ m : HeadIdx4 h, ‖∑ n : HeadIdx4 h, (K m n : ℂ) * v n‖ ^ 2
      ≤ ∑ m : HeadIdx4 h, M * ∑ n : HeadIdx4 h, |K m n| * ‖v n‖ ^ 2 :=
        Finset.sum_le_sum fun m _ => hrow_sq m
    _ = M * ∑ m : HeadIdx4 h, ∑ n : HeadIdx4 h, |K m n| * ‖v n‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = M * ∑ n : HeadIdx4 h, (∑ m : HeadIdx4 h, |K m n|) * ‖v n‖ ^ 2 := by
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ => (Finset.sum_mul _ _ _).symm
    _ ≤ M * ∑ n : HeadIdx4 h, M * ‖v n‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ =>
          mul_le_mul_of_nonneg_right (hcol n) (sq_nonneg _)) hM
    _ = M ^ 2 * ∑ n : HeadIdx4 h, ‖v n‖ ^ 2 := by rw [← Finset.mul_sum, sq, mul_assoc]

/-- 1D geometric-polynomial sum bound independent of `N` and `a`:
`∑ b ∈ range N, ((|b - a| : ℝ) + 1)^p * r^|b - a| ≤ 2 * ∑' d, ((d : ℝ) + 1)^p * r^d`. -/
private theorem sum_range_natAbs_poly_geom_le (p : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (N a : ℕ) :
    (∑ b ∈ Finset.range N, ((Int.natAbs ((b : ℤ) - (a : ℤ)) : ℝ) + 1) ^ p *
        r ^ (Int.natAbs ((b : ℤ) - (a : ℤ)))) ≤
      2 * ∑' d : ℕ, ((d : ℝ) + 1) ^ p * r ^ d := by
  have hsum : Summable (fun d : ℕ => ((d : ℝ) + 1) ^ p * r ^ d) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one p (r := r)
      (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
    by_cases hr_zero : r = 0
    · subst hr_zero
      refine summable_of_ne_finset_zero (s := {0}) fun d hd => ?_
      have hd0 : d ≠ 0 := by simpa using hd
      simp [zero_pow hd0]
    · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      have hshift : Summable (fun d : ℕ => ((d + 1 : ℕ) : ℝ) ^ p * r ^ (d + 1)) :=
        h1.comp_injective Nat.succ_injective
      refine (hshift.mul_left r⁻¹).congr fun d => ?_
      rw [pow_succ, Nat.cast_add, Nat.cast_one]; field_simp [hrpos.ne']
  let f (d : ℕ) : ℝ := ((d : ℝ) + 1) ^ p * r ^ d
  have hf_nn : ∀ d, 0 ≤ f d := fun d => by positivity
  -- Split `Finset.range N` into `b ≥ a` (`d = b - a`) and `b < a` (`d = a - b`)!
  let S₁ := (Finset.range N).filter (fun b => a ≤ b)
  let S₂ := (Finset.range N).filter (fun b => ¬ a ≤ b)
  have hsplit : (∑ b ∈ Finset.range N, f (Int.natAbs ((b : ℤ) - (a : ℤ)))) =
      (∑ b ∈ S₁, f (Int.natAbs ((b : ℤ) - (a : ℤ)))) +
      (∑ b ∈ S₂, f (Int.natAbs ((b : ℤ) - (a : ℤ)))) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hle1 : (∑ b ∈ S₁, f (Int.natAbs ((b : ℤ) - (a : ℤ)))) ≤ ∑' d, f d := by
    have hinj : Set.InjOn (fun b => b - a) (S₁ : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      omega
    have heq : (∑ b ∈ S₁, f (Int.natAbs ((b : ℤ) - (a : ℤ)))) =
        ∑ d ∈ S₁.image (fun b => b - a), f d := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hab := (Finset.mem_filter.mp hb).2
      congr 1; omega
    rw [heq]
    exact hsum.sum_le_tsum _ (fun d _ => hf_nn d)
  have hle2 : (∑ b ∈ S₂, f (Int.natAbs ((b : ℤ) - (a : ℤ)))) ≤ ∑' d, f d := by
    have hinj : Set.InjOn (fun b => a - b) (S₂ : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      omega
    have heq : (∑ b ∈ S₂, f (Int.natAbs ((b : ℤ) - (a : ℤ)))) =
        ∑ d ∈ S₂.image (fun b => a - b), f d := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hab := (Finset.mem_filter.mp hb).2
      congr 1; omega
    rw [heq]
    exact hsum.sum_le_tsum _ (fun d _ => hf_nn d)
  change ∑ b ∈ Finset.range N, f (Int.natAbs ((b : ℤ) - (a : ℤ))) ≤ 2 * ∑' d, f d
  linarith

/-- **Head-Independent Uniform Row/Column Sum Bound:**
for any `p : ℕ`, `0 ≤ r < 1`, `h : ℕ`, and `m : HeadIdx4 h`,
`∑ n : HeadIdx4 h, (1 + d₁(m, n))^p * r^{d₁(m, n)} ≤ (2 * ∑' d, (d + 1)^p * r^d)^4`. -/
theorem sum_l1Dist4_poly_geom_le (p : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ℕ) (m : HeadIdx4 h) :
    (∑ n : HeadIdx4 h, (1 + (l1Dist4 m.val n.val : ℝ)) ^ p * r ^ (l1Dist4 m.val n.val)) ≤
      (2 * ∑' d : ℕ, ((d : ℝ) + 1) ^ p * r ^ d) ^ 4 := by
  let S1 := 2 * ∑' d : ℕ, ((d : ℝ) + 1) ^ p * r ^ d
  have hS1_nn : 0 ≤ S1 := mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)
  -- Upper bound `(1 + ∑_{i<4} d_i)^p ≤ ∏_{i<4} (d_i + 1)^p`
  have hterm : ∀ n : Fin 4 → ℕ,
      (1 + (l1Dist4 m.val n : ℝ)) ^ p * r ^ (l1Dist4 m.val n) ≤
        ∏ i : Fin 4, ((Int.natAbs ((n i : ℤ) - (m.val i : ℤ)) : ℝ) + 1) ^ p *
          r ^ (Int.natAbs ((n i : ℤ) - (m.val i : ℤ))) := fun n => by
    have hd_eq : ∀ i : Fin 4, Int.natAbs ((m.val i : ℤ) - (n i : ℤ)) = Int.natAbs ((n i : ℤ) - (m.val i : ℤ)) :=
      fun i => by rw [← Int.natAbs_neg, neg_sub]
    have hsum_le_prod : 1 + (l1Dist4 m.val n : ℝ) ≤
        ∏ i : Fin 4, ((Int.natAbs ((n i : ℤ) - (m.val i : ℤ)) : ℝ) + 1) := by
      unfold l1Dist4
      simp_rw [hd_eq]
      rw [Fin.sum_univ_four, Fin.prod_univ_four]
      push_cast
      have h0 : 0 ≤ (Int.natAbs ((n 0 : ℤ) - (m.val 0 : ℤ)) : ℝ) := Nat.cast_nonneg _
      have h1 : 0 ≤ (Int.natAbs ((n 1 : ℤ) - (m.val 1 : ℤ)) : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ (Int.natAbs ((n 2 : ℤ) - (m.val 2 : ℤ)) : ℝ) := Nat.cast_nonneg _
      have h3 : 0 ≤ (Int.natAbs ((n 3 : ℤ) - (m.val 3 : ℤ)) : ℝ) := Nat.cast_nonneg _
      set a0 : ℝ := (Int.natAbs ((n 0 : ℤ) - (m.val 0 : ℤ)) : ℝ)
      set a1 : ℝ := (Int.natAbs ((n 1 : ℤ) - (m.val 1 : ℤ)) : ℝ)
      set a2 : ℝ := (Int.natAbs ((n 2 : ℤ) - (m.val 2 : ℤ)) : ℝ)
      set a3 : ℝ := (Int.natAbs ((n 3 : ℤ) - (m.val 3 : ℤ)) : ℝ)
      have h01 : 1 + a0 + a1 ≤ (a0 + 1) * (a1 + 1) := by nlinarith
      have h23 : 1 + a2 + a3 ≤ (a2 + 1) * (a3 + 1) := by nlinarith
      have h012 : 1 + a0 + a1 + a2 ≤ (a0 + 1) * (a1 + 1) * (a2 + 1) := by nlinarith
      nlinarith
    have hpow_r : r ^ (l1Dist4 m.val n) = ∏ i : Fin 4, r ^ (Int.natAbs ((n i : ℤ) - (m.val i : ℤ))) := by
      unfold l1Dist4; simp_rw [hd_eq, Finset.prod_pow_eq_pow_sum]
    have hprod_p : (∏ i : Fin 4, ((Int.natAbs ((n i : ℤ) - (m.val i : ℤ)) : ℝ) + 1) ^ p) =
        (∏ i : Fin 4, ((Int.natAbs ((n i : ℤ) - (m.val i : ℤ)) : ℝ) + 1)) ^ p :=
      Finset.prod_pow Finset.univ p (fun i : Fin 4 => (Int.natAbs ((n i : ℤ) - (m.val i : ℤ)) : ℝ) + 1)
    rw [Finset.prod_mul_distrib, ← hpow_r, hprod_p]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsum_le_prod p) (pow_nonneg hr0 _)
  -- Embed `HeadIdx4 h` injectively into `Fin 4 → Fin (h + 1)` and apply `Fintype.prod_sum`!
  let emb : HeadIdx4 h → (Fin 4 → Fin (h + 1)) := fun n i =>
    ⟨n.val i, by
      have hmem := mem_headIdx4Finset_iff.mp n.property
      fin_cases i
      · change n.val 0 < h + 1; omega
      · change n.val 1 < h + 1; omega
      · change n.val 2 < h + 1; omega
      · change n.val 3 < h + 1; omega⟩
  have hemb_inj : Function.Injective emb := by
    intro n₁ n₂ heq
    apply Subtype.ext; funext i
    exact congrArg Fin.val (congrFun heq i)
  let g (i : Fin 4) (b : ℕ) : ℝ :=
    ((Int.natAbs ((b : ℤ) - (m.val i : ℤ)) : ℝ) + 1) ^ p * r ^ (Int.natAbs ((b : ℤ) - (m.val i : ℤ)))
  have h1 : (∑ n : HeadIdx4 h, (1 + (l1Dist4 m.val n.val : ℝ)) ^ p * r ^ (l1Dist4 m.val n.val)) ≤
      ∑ n : HeadIdx4 h, ∏ i : Fin 4, g i ((emb n i).val) :=
    Finset.sum_le_sum fun n _ => hterm n.val
  have h2 : (∑ n : HeadIdx4 h, ∏ i : Fin 4, g i ((emb n i).val)) =
      ∑ x ∈ Finset.univ.image emb, ∏ i : Fin 4, g i ((x i).val) :=
    (Finset.sum_image (f := fun x : Fin 4 → Fin (h + 1) => ∏ i : Fin 4, g i (x i).val)
      fun _ _ _ _ h => hemb_inj h).symm
  have h3 : (∑ x ∈ Finset.univ.image emb, ∏ i : Fin 4, g i ((x i).val)) ≤
      ∑ x : Fin 4 → Fin (h + 1), ∏ i : Fin 4, g i ((x i).val) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      Finset.prod_nonneg fun _ _ => by dsimp only [g]; positivity
  have h4 : (∑ x : Fin 4 → Fin (h + 1), ∏ i : Fin 4, g i ((x i).val)) =
      ∏ i : Fin 4, ∑ b : Fin (h + 1), g i b.val :=
    (Fintype.prod_sum fun (i : Fin 4) (b : Fin (h + 1)) => g i b.val).symm
  have h5 : (∏ i : Fin 4, ∑ b : Fin (h + 1), g i b.val) ≤ ∏ _i : Fin 4, S1 :=
    Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only [g]; positivity) fun i _ => by
      rw [Fin.sum_univ_eq_sum_range (f := g i) (h + 1)]
      exact sum_range_natAbs_poly_geom_le p hr0 hr1 (h + 1) (m.val i)
  calc ∑ n : HeadIdx4 h, (1 + (l1Dist4 m.val n.val : ℝ)) ^ p * r ^ (l1Dist4 m.val n.val)
      ≤ ∏ _i : Fin 4, S1 := h1.trans (h2.le.trans (h3.trans (h4.le.trans h5)))
    _ = S1 ^ 4 := by rw [Finset.prod_const, Finset.card_fin]

/-! ### 4. Softened-Weight Conjugation and Head-Uniform Mixed-`H^s` Inverse `cyclicTOp_uniform_hs_inverse` -/

/-- **Head-Uniform Mixed-`H^s` Lower Bound at `θ = 0` via Softened-Weight Conjugation:**
for every `s : ℕ`, there exists `I_s > 0` INDEPENDENT of `h` such that for all `h` and all
`u ∈ HermCyclicHead h`, `hsNorm s u ≤ I_s * hsNorm s (cyclicTOp hl h 0 u)`. -/
theorem cyclicTOp_zero_hs_lower {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ I_s : ℝ, 0 < I_s ∧ ∀ (h : ℕ) (u : HeadIdx4 h → ℂ),
      IsHermCyclic h u → hsNorm s u ≤ I_s * hsNorm s (cyclicTOp hl h 0 u) := by
  obtain ⟨c₀, hc₀, hraw_coerc, _⟩ := cyclicTOp_zero_coercive hl
  obtain ⟨M_T, hM_T, hdecay⟩ := rawTMat_decay hl
  let R₁ := (1 + chebR lam) / 2
  have hR₁ : 1 < R₁ := by dsimp only [R₁]; linarith [chebR_gt_one hl]
  have hr0 : 0 ≤ R₁⁻¹ := inv_nonneg.mpr (by linarith)
  have hr1 : R₁⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR₁
  let S_conj : ℝ := M_T * (4 * (s : ℝ)) * (2 * ∑' d : ℕ, ((d : ℝ) + 1) ^ (4 * s + 1) * R₁⁻¹ ^ d) ^ 4
  have hS_nn : 0 ≤ S_conj := by
    have hts : 0 ≤ ∑' d : ℕ, ((d : ℝ) + 1) ^ (4 * s + 1) * R₁⁻¹ ^ d :=
      tsum_nonneg fun _ => by positivity
    dsimp only [S_conj]; positivity
  let δ₀ : ℝ := min 1 (c₀ / (2 * (S_conj + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (div_pos hc₀ (by positivity))
  have hδ₀_le1 : δ₀ ≤ 1 := min_le_left _ _
  have hδ₀_S : δ₀ * S_conj ≤ c₀ / 2 := by
    have h1 : δ₀ ≤ c₀ / (2 * (S_conj + 1)) := min_le_right _ _
    have h2 : 0 < 2 * (S_conj + 1) := by positivity
    calc δ₀ * S_conj ≤ (c₀ / (2 * (S_conj + 1))) * (S_conj + 1) :=
          mul_le_mul h1 (by linarith) hS_nn (by positivity)
      _ = c₀ / 2 := by field_simp [h2.ne']
  let I_s : ℝ := ((c₀ / 2) * δ₀ ^ (4 * s))⁻¹
  have hI_pos : 0 < I_s := inv_pos.mpr (by positivity)
  refine ⟨I_s, hI_pos, fun h u hu => ?_⟩
  let w : HeadIdx4 h → ℂ := fun m => (softWeight s δ₀ m.val : ℂ) * u m
  have hw_cyc : IsHermCyclic h w := by
    have hfix := hermCyclicProj_self_of_mem hu
    have hcomm := hermCyclicProj_comm_symWeight h (fun m => softWeight s δ₀ m.val)
      (fun m => softWeight_cyc s δ₀ m.val) (fun m => softWeight_rev s δ₀ m.val) u
    rw [hfix] at hcomm
    have hmem := hermCyclicProj_mem h w
    rwa [hcomm] at hmem
  let y : HeadIdx4 h → ℂ := fun m => (softWeight s δ₀ m.val : ℂ) * cyclicTOp hl h 0 u m
  -- Express `realInner4 w y = realInner4 w (rawTOp hl h 0 w) + realInner4 w (E w)` where `E = W T_0 W⁻¹ - T_0`!
  let K_err : HeadIdx4 h → HeadIdx4 h → ℝ := fun m n =>
    (softWeight s δ₀ m.val / softWeight s δ₀ n.val - 1) * rawTMat hl h 0 m n
  let Ew : HeadIdx4 h → ℂ := fun m => ∑ n : HeadIdx4 h, (K_err m n : ℂ) * w n
  have hy_eq : y = hermCyclicProj h (rawTOp hl h 0 w + Ew) := by
    have hfix_u : hermCyclicProj h u = u := hermCyclicProj_self_of_mem hu
    have hcomm := (hermCyclicProj_comm_symWeight h (fun m => softWeight s δ₀ m.val)
      (fun m => softWeight_cyc s δ₀ m.val) (fun m => softWeight_rev s δ₀ m.val) (rawTOp hl h 0 u)).symm
    change (fun m => (softWeight s δ₀ m.val : ℂ) * hermCyclicProj h (rawTOp hl h 0 (hermCyclicProj h u)) m) = _
    rw [hfix_u, hcomm]
    congr 1; funext m
    simp only [Pi.add_apply, rawTOp, LinearMap.coe_mk, AddHom.coe_mk, Ew, K_err, w, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hwn : (softWeight s δ₀ n.val : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (softWeight_pos s hδ₀_pos.le n.val).ne'
    push_cast
    field_simp [hwn]; ring
  have hinner_split : realInner4 w y = realInner4 w (rawTOp hl h 0 w) + realInner4 w Ew := by
    rw [hy_eq, ← hermCyclicProj_realInner_symm, hermCyclicProj_self_of_mem hw_cyc, realInner4_add_right]
  -- Bound `|K_err m n|` and apply `schur_test_l2`!
  have hK_bd : ∀ m n : HeadIdx4 h,
      |K_err m n| ≤ δ₀ * M_T * (4 * (s : ℝ)) *
        (1 + (l1Dist4 m.val n.val : ℝ)) ^ (4 * s + 1) * R₁⁻¹ ^ (l1Dist4 m.val n.val) := fun m n => by
    dsimp only [K_err]
    rw [abs_mul]
    have h1 := softWeight_ratio_sub_one_le s hδ₀_pos hδ₀_le1 m.val n.val
    have h2 := hdecay h 0 le_rfl m n
    have hdl : (l1Dist4 m.val n.val : ℝ) ≤ 1 + (l1Dist4 m.val n.val : ℝ) := by linarith
    have hp1 : (l1Dist4 m.val n.val : ℝ) * (1 + (l1Dist4 m.val n.val : ℝ)) ^ (4 * s) ≤
        (1 + (l1Dist4 m.val n.val : ℝ)) ^ (4 * s + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hdl (by positivity)
    have h1' : |softWeight s δ₀ m.val / softWeight s δ₀ n.val - 1| ≤
        δ₀ * (4 * (s : ℝ)) * (1 + (l1Dist4 m.val n.val : ℝ)) ^ (4 * s + 1) := by
      calc _ ≤ δ₀ * (4 * (s : ℝ)) * ((l1Dist4 m.val n.val : ℝ) * (1 + (l1Dist4 m.val n.val : ℝ)) ^ (4 * s)) := by
              linarith [h1]
        _ ≤ δ₀ * (4 * (s : ℝ)) * (1 + (l1Dist4 m.val n.val : ℝ)) ^ (4 * s + 1) :=
              mul_le_mul_of_nonneg_left hp1 (by positivity)
    calc _ ≤ (δ₀ * (4 * (s : ℝ)) * (1 + (l1Dist4 m.val n.val : ℝ)) ^ (4 * s + 1)) *
            (M_T * R₁⁻¹ ^ (l1Dist4 m.val n.val)) :=
          mul_le_mul h1' h2 (abs_nonneg _) (by positivity)
      _ = δ₀ * M_T * (4 * (s : ℝ)) * (1 + (l1Dist4 m.val n.val : ℝ)) ^ (4 * s + 1) * R₁⁻¹ ^ (l1Dist4 m.val n.val) := by
          ring
  have hrow : ∀ m : HeadIdx4 h, ∑ n : HeadIdx4 h, |K_err m n| ≤ δ₀ * S_conj := fun m => by
    calc ∑ n : HeadIdx4 h, |K_err m n|
        ≤ ∑ n : HeadIdx4 h, (δ₀ * M_T * (4 * (s : ℝ))) *
            ((1 + (l1Dist4 m.val n.val : ℝ)) ^ (4 * s + 1) * R₁⁻¹ ^ (l1Dist4 m.val n.val)) :=
          Finset.sum_le_sum fun n _ => by linarith [hK_bd m n]
      _ = (δ₀ * M_T * (4 * (s : ℝ))) *
            ∑ n : HeadIdx4 h, (1 + (l1Dist4 m.val n.val : ℝ)) ^ (4 * s + 1) * R₁⁻¹ ^ (l1Dist4 m.val n.val) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (δ₀ * M_T * (4 * (s : ℝ))) * (2 * ∑' d : ℕ, ((d : ℝ) + 1) ^ (4 * s + 1) * R₁⁻¹ ^ d) ^ 4 :=
          mul_le_mul_of_nonneg_left (sum_l1Dist4_poly_geom_le (4 * s + 1) hr0 hr1 h m) (by positivity)
      _ = δ₀ * S_conj := by dsimp only [S_conj]; ring
  have hcol : ∀ n : HeadIdx4 h, ∑ m : HeadIdx4 h, |K_err m n| ≤ δ₀ * S_conj := fun n => by
    calc ∑ m : HeadIdx4 h, |K_err m n|
        ≤ ∑ m : HeadIdx4 h, (δ₀ * M_T * (4 * (s : ℝ))) *
            ((1 + (l1Dist4 n.val m.val : ℝ)) ^ (4 * s + 1) * R₁⁻¹ ^ (l1Dist4 n.val m.val)) :=
          Finset.sum_le_sum fun m _ => by rw [l1Dist4_comm n.val m.val]; linarith [hK_bd m n]
      _ = (δ₀ * M_T * (4 * (s : ℝ))) *
            ∑ m : HeadIdx4 h, (1 + (l1Dist4 n.val m.val : ℝ)) ^ (4 * s + 1) * R₁⁻¹ ^ (l1Dist4 n.val m.val) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (δ₀ * M_T * (4 * (s : ℝ))) * (2 * ∑' d : ℕ, ((d : ℝ) + 1) ^ (4 * s + 1) * R₁⁻¹ ^ d) ^ 4 :=
          mul_le_mul_of_nonneg_left (sum_l1Dist4_poly_geom_le (4 * s + 1) hr0 hr1 h n) (by positivity)
      _ = δ₀ * S_conj := by dsimp only [S_conj]; ring
  have hEw_l2 : Real.sqrt (l2NormSq4 Ew) ≤ (δ₀ * S_conj) * Real.sqrt (l2NormSq4 w) := by
    have hsq := schur_test_l2 K_err (by positivity : 0 ≤ δ₀ * S_conj) hrow hcol w
    calc Real.sqrt (l2NormSq4 Ew)
        ≤ Real.sqrt ((δ₀ * S_conj) ^ 2 * l2NormSq4 w) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ((δ₀ * S_conj) ^ 2) * Real.sqrt (l2NormSq4 w) := Real.sqrt_mul (sq_nonneg _) _
      _ = (δ₀ * S_conj) * Real.sqrt (l2NormSq4 w) := by rw [Real.sqrt_sq (by positivity)]
  have hEw_inner : |realInner4 w Ew| ≤ (c₀ / 2) * l2NormSq4 w := by
    calc |realInner4 w Ew|
        ≤ Real.sqrt (l2NormSq4 w) * Real.sqrt (l2NormSq4 Ew) := abs_realInner4_le w Ew
      _ ≤ Real.sqrt (l2NormSq4 w) * ((δ₀ * S_conj) * Real.sqrt (l2NormSq4 w)) :=
          mul_le_mul_of_nonneg_left hEw_l2 (Real.sqrt_nonneg _)
      _ = (δ₀ * S_conj) * l2NormSq4 w := by
          rw [mul_left_comm, Real.mul_self_sqrt (l2NormSq4_nonneg w)]
      _ ≤ (c₀ / 2) * l2NormSq4 w := mul_le_mul_of_nonneg_right hδ₀_S (l2NormSq4_nonneg w)
  have hmain_inner : (c₀ / 2) * l2NormSq4 w ≤ realInner4 w y := by
    have hco : c₀ * l2NormSq4 w ≤ realInner4 w (rawTOp hl h 0 w) := by
      have h1 := hraw_coerc h w
      rw [Complex.re_sum] at h1
      exact h1
    linarith [(abs_le.mp hEw_inner).1, hinner_split]
  have hsoft_lb : (c₀ / 2) * Real.sqrt (l2NormSq4 w) ≤ Real.sqrt (l2NormSq4 y) := by
    by_cases hw0 : l2NormSq4 w = 0
    · rw [hw0, Real.sqrt_zero, mul_zero]; exact Real.sqrt_nonneg _
    · have hw_pos : 0 < Real.sqrt (l2NormSq4 w) := Real.sqrt_pos.mpr (lt_of_le_of_ne (l2NormSq4_nonneg w) (Ne.symm hw0))
      have hcs := (le_abs_self (realInner4 w y)).trans (abs_realInner4_le w y)
      have h1 : (c₀ / 2) * Real.sqrt (l2NormSq4 w) * Real.sqrt (l2NormSq4 w) ≤
          Real.sqrt (l2NormSq4 y) * Real.sqrt (l2NormSq4 w) := by
        rw [mul_assoc, Real.mul_self_sqrt (l2NormSq4_nonneg w), mul_comm (Real.sqrt (l2NormSq4 y))]
        exact hmain_inner.trans hcs
      exact le_of_mul_le_mul_right h1 hw_pos
  -- Convert `softWeight` norm to `stdWeight` norm `hsNorm s`!
  have hw_ge_u : δ₀ ^ (4 * s) * hsNorm s u ≤ Real.sqrt (l2NormSq4 w) := by
    have hsq : (δ₀ ^ (4 * s)) ^ 2 * hsNormSq s u ≤ l2NormSq4 w := by
      unfold hsNormSq l2NormSq4
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (softWeight_pos s hδ₀_pos.le m.val).le,
        mul_pow, ← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hδ₀_pos.le _) (stdWeight_pos s m.val).le)
          (softWeight_equiv_stdWeight s hδ₀_pos hδ₀_le1 m.val).1 2)
        (sq_nonneg _)
    calc δ₀ ^ (4 * s) * hsNorm s u
        = Real.sqrt ((δ₀ ^ (4 * s)) ^ 2 * hsNormSq s u) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; rfl
      _ ≤ Real.sqrt (l2NormSq4 w) := Real.sqrt_le_sqrt hsq
  have hy_le_T : Real.sqrt (l2NormSq4 y) ≤ hsNorm s (cyclicTOp hl h 0 u) := by
    refine Real.sqrt_le_sqrt ?_
    unfold l2NormSq4 hsNormSq
    refine Finset.sum_le_sum fun m _ => ?_
    dsimp only [y]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (softWeight_pos s hδ₀_pos.le m.val).le, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (softWeight_pos s hδ₀_pos.le m.val).le (softWeight_equiv_stdWeight s hδ₀_pos hδ₀_le1 m.val).2 2)
      (sq_nonneg _)
  have hcomb : ((c₀ / 2) * δ₀ ^ (4 * s)) * hsNorm s u ≤ hsNorm s (cyclicTOp hl h 0 u) := by
    calc ((c₀ / 2) * δ₀ ^ (4 * s)) * hsNorm s u
        = (c₀ / 2) * (δ₀ ^ (4 * s) * hsNorm s u) := by ring
      _ ≤ (c₀ / 2) * Real.sqrt (l2NormSq4 w) := mul_le_mul_of_nonneg_left hw_ge_u (by positivity)
      _ ≤ Real.sqrt (l2NormSq4 y) := hsoft_lb
      _ ≤ hsNorm s (cyclicTOp hl h 0 u) := hy_le_T
  calc hsNorm s u = I_s * (((c₀ / 2) * δ₀ ^ (4 * s)) * hsNorm s u) := by
        dsimp only [I_s]; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    _ ≤ I_s * hsNorm s (cyclicTOp hl h 0 u) := mul_le_mul_of_nonneg_left hcomb hI_pos.le

/-- **Head-Uniform `O(θ)` Perturbation Bound in Mixed-`H^s` Operator Norm (eq. (11)):**
for every `s : ℕ`, there exists `C_s ≥ 0` INDEPENDENT of `h` and `θ` such that
`hsNorm s (cyclicTOp hl h θ u - cyclicTOp hl h 0 u) ≤ C_s * θ * hsNorm s u` for all `θ ≥ 0`. -/
theorem cyclicTOp_sub_zero_hs_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_s : ℝ, 0 ≤ C_s ∧ ∀ (h : ℕ) (θ : ℝ), 0 ≤ θ → ∀ u : HeadIdx4 h → ℂ,
      hsNorm s (cyclicTOp hl h θ u - cyclicTOp hl h 0 u) ≤ C_s * θ * hsNorm s u := by
  obtain ⟨M_diff, hMd, hdecay⟩ := rawTMat_sub_zero_decay hl
  let R₁ := (1 + chebR lam) / 2
  have hR₁ : 1 < R₁ := by dsimp only [R₁]; linarith [chebR_gt_one hl]
  have hr0 : 0 ≤ R₁⁻¹ := inv_nonneg.mpr (by linarith)
  have hr1 : R₁⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR₁
  let C_s : ℝ := M_diff * (2 * ∑' d : ℕ, ((d : ℝ) + 1) ^ (4 * s) * R₁⁻¹ ^ d) ^ 4
  have hCs_nn : 0 ≤ C_s := by
    have hts : 0 ≤ ∑' d : ℕ, ((d : ℝ) + 1) ^ (4 * s) * R₁⁻¹ ^ d := tsum_nonneg fun _ => by positivity
    dsimp only [C_s]; positivity
  refine ⟨C_s, hCs_nn, fun h θ hθ u => ?_⟩
  let v := hermCyclicProj h u
  have hv_le : hsNorm s v ≤ hsNorm s u := hsNorm_hermCyclicProj_le s h u
  have hdiff_eq : cyclicTOp hl h θ u - cyclicTOp hl h 0 u =
      hermCyclicProj h (rawTOp hl h θ v - rawTOp hl h 0 v) := by
    change hermCyclicProj h (rawTOp hl h θ v) - hermCyclicProj h (rawTOp hl h 0 v) = _
    rw [← map_sub]
  rw [hdiff_eq]
  refine (hsNorm_hermCyclicProj_le s h _).trans ?_
  -- Conjugate `rawTOp hl h θ - rawTOp hl h 0` by `stdWeight s` and apply `schur_test_l2`!
  let K : HeadIdx4 h → HeadIdx4 h → ℝ := fun m n =>
    (stdWeight s m.val / stdWeight s n.val) * (rawTMat hl h θ m n - rawTMat hl h 0 m n)
  let w : HeadIdx4 h → ℂ := fun m => (stdWeight s m.val : ℂ) * v m
  have hK_bd : ∀ m n : HeadIdx4 h,
      |K m n| ≤ (M_diff * θ) * ((1 + (l1Dist4 m.val n.val : ℝ)) ^ (4 * s) * R₁⁻¹ ^ (l1Dist4 m.val n.val)) := fun m n => by
    dsimp only [K]
    rw [abs_mul, abs_of_pos (div_pos (stdWeight_pos s m.val) (stdWeight_pos s n.val))]
    have h1 := stdWeight_ratio_le s m.val n.val
    have h2 := hdecay h θ hθ m n
    calc _ ≤ (1 + (l1Dist4 m.val n.val : ℝ)) ^ (4 * s) * (M_diff * θ * R₁⁻¹ ^ (l1Dist4 m.val n.val)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (M_diff * θ) * ((1 + (l1Dist4 m.val n.val : ℝ)) ^ (4 * s) * R₁⁻¹ ^ (l1Dist4 m.val n.val)) := by ring
  have hrow : ∀ m : HeadIdx4 h, ∑ n : HeadIdx4 h, |K m n| ≤ C_s * θ := fun m => by
    calc ∑ n : HeadIdx4 h, |K m n|
        ≤ ∑ n : HeadIdx4 h, (M_diff * θ) *
            ((1 + (l1Dist4 m.val n.val : ℝ)) ^ (4 * s) * R₁⁻¹ ^ (l1Dist4 m.val n.val)) :=
          Finset.sum_le_sum fun n _ => hK_bd m n
      _ = (M_diff * θ) * ∑ n : HeadIdx4 h, (1 + (l1Dist4 m.val n.val : ℝ)) ^ (4 * s) * R₁⁻¹ ^ (l1Dist4 m.val n.val) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (M_diff * θ) * (2 * ∑' d : ℕ, ((d : ℝ) + 1) ^ (4 * s) * R₁⁻¹ ^ d) ^ 4 :=
          mul_le_mul_of_nonneg_left (sum_l1Dist4_poly_geom_le (4 * s) hr0 hr1 h m) (by positivity)
      _ = C_s * θ := by dsimp only [C_s]; ring
  have hcol : ∀ n : HeadIdx4 h, ∑ m : HeadIdx4 h, |K m n| ≤ C_s * θ := fun n => by
    calc ∑ m : HeadIdx4 h, |K m n|
        ≤ ∑ m : HeadIdx4 h, (M_diff * θ) *
            ((1 + (l1Dist4 n.val m.val : ℝ)) ^ (4 * s) * R₁⁻¹ ^ (l1Dist4 n.val m.val)) :=
          Finset.sum_le_sum fun m _ => by rw [l1Dist4_comm n.val m.val]; exact hK_bd m n
      _ = (M_diff * θ) * ∑ m : HeadIdx4 h, (1 + (l1Dist4 n.val m.val : ℝ)) ^ (4 * s) * R₁⁻¹ ^ (l1Dist4 n.val m.val) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (M_diff * θ) * (2 * ∑' d : ℕ, ((d : ℝ) + 1) ^ (4 * s) * R₁⁻¹ ^ d) ^ 4 :=
          mul_le_mul_of_nonneg_left (sum_l1Dist4_poly_geom_le (4 * s) hr0 hr1 h n) (by positivity)
      _ = C_s * θ := by dsimp only [C_s]; ring
  have hnorm_eq : hsNormSq s (rawTOp hl h θ v - rawTOp hl h 0 v) =
      l2NormSq4 (fun m => ∑ n : HeadIdx4 h, (K m n : ℂ) * w n) := by
    unfold hsNormSq l2NormSq4
    refine Finset.sum_congr rfl fun m _ => ?_
    have hvec : (stdWeight s m.val : ℂ) * (rawTOp hl h θ v - rawTOp hl h 0 v) m =
        ∑ n : HeadIdx4 h, (K m n : ℂ) * w n := by
      simp only [Pi.sub_apply, rawTOp, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_sub_distrib,
        Finset.mul_sum, K, w]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hwn : (stdWeight s n.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (stdWeight_pos s n.val).ne'
      push_cast; field_simp [hwn]
    dsimp only
    rw [← hvec, norm_mul, Complex.norm_real, Real.norm_of_nonneg (stdWeight_pos s m.val).le, mul_pow]
  have hw_eq : l2NormSq4 w = hsNormSq s v := by
    unfold l2NormSq4 hsNormSq
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (stdWeight_pos s m.val).le, mul_pow]
  have hschur := schur_test_l2 K (by positivity : 0 ≤ C_s * θ) hrow hcol w
  rw [← hnorm_eq, hw_eq] at hschur
  calc hsNorm s (rawTOp hl h θ v - rawTOp hl h 0 v)
      ≤ Real.sqrt ((C_s * θ) ^ 2 * hsNormSq s v) := Real.sqrt_le_sqrt hschur
    _ = C_s * θ * hsNorm s v := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; rfl
    _ ≤ C_s * θ * hsNorm s u := mul_le_mul_of_nonneg_left hv_le (by positivity)

/-- Restriction of `cyclicTOp hl h θ` as an `ℝ`-linear endomorphism of the finite-dimensional
subspace `HermCyclicHead h`. -/
def cyclicTOpRestrict {lam : ℝ} (hl : 0 < lam) (h : ℕ) (θ : ℝ) :
    HermCyclicHead h →ₗ[ℝ] HermCyclicHead h where
  toFun u := ⟨cyclicTOp hl h θ u.val, hermCyclicProj_mem h _⟩
  map_add' u v := Subtype.ext (map_add (cyclicTOp hl h θ) u.val v.val)
  map_smul' c u := Subtype.ext (map_smul (cyclicTOp hl h θ) c u.val)

/-- **Master Head-Uniform Mixed-`H^s` Inverse Theorem (eqs. (11)–(12)):**
for every `lam > 0` and every Sobolev order `s : ℕ`, there exist explicit **head-independent**
constants `c₀ > 0`, `I_s > 0`, `θ_* > 0`, `C_0 ≥ 0`, `C_s ≥ 0` such that for ALL `h : ℕ`
and ALL `0 ≤ θ ≤ θ_*`:
1. `L²` coercivity: `(c₀ / 2) * l2NormSq4 u ≤ realInner4 u (cyclicTOp hl h θ u)` for all `u ∈ HermCyclicHead h`;
2. `O(θ)` `H^s`-operator norm perturbation: `hsNorm s (cyclicTOp hl h θ u - cyclicTOp hl h 0 u) ≤ C_s * θ * hsNorm s u`;
3. `cyclicTOpRestrict hl h θ` is a bijective `ℝ`-linear equivalence `HermCyclicHead h ≃ₗ[ℝ] HermCyclicHead h`;
4. Head-uniform `H^s → H^s` inverse bound: `hsNorm s (T_inv v).val ≤ (2 * I_s) * hsNorm s v.val` for all `v : HermCyclicHead h`. -/
theorem cyclicTOp_uniform_hs_inverse {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ (c₀ I_s θ_star C_0 C_s : ℝ),
      0 < c₀ ∧ 0 < I_s ∧ 0 < θ_star ∧ 0 ≤ C_0 ∧ 0 ≤ C_s ∧
      (∀ (h : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ θ_star →
        (∀ u : HeadIdx4 h → ℂ, IsHermCyclic h u →
          (c₀ / 2) * l2NormSq4 u ≤ realInner4 u (cyclicTOp hl h θ u)) ∧
        (∀ u : HeadIdx4 h → ℂ,
          hsNorm s (cyclicTOp hl h θ u - cyclicTOp hl h 0 u) ≤ C_s * θ * hsNorm s u) ∧
        (∀ u : HeadIdx4 h → ℂ,
          Real.sqrt (l2NormSq4 (cyclicTOp hl h θ u - cyclicTOp hl h 0 u)) ≤
            C_0 * θ * Real.sqrt (l2NormSq4 u)) ∧
        (∃ e : HermCyclicHead h ≃ₗ[ℝ] HermCyclicHead h,
          (∀ u : HermCyclicHead h, e u = cyclicTOpRestrict hl h θ u) ∧
          (∀ v : HermCyclicHead h, hsNorm s (e.symm v).val ≤ (2 * I_s) * hsNorm s v.val))) := by
  obtain ⟨c₀, hc₀, _, hcyc_coerc⟩ := cyclicTOp_zero_coercive hl
  obtain ⟨I_s, hIs, hhs_lb⟩ := cyclicTOp_zero_hs_lower hl s
  obtain ⟨C_0, hC0, hpert0⟩ := cyclicTOp_sub_zero_hs_le hl 0
  obtain ⟨C_s, hCs, hperts⟩ := cyclicTOp_sub_zero_hs_le hl s
  let θ_star : ℝ := min (c₀ / (2 * (C_0 + 1))) (1 / (2 * I_s * (C_s + 1)))
  have hθ_pos : 0 < θ_star := lt_min (div_pos hc₀ (by positivity)) (div_pos zero_lt_one (by positivity))
  -- Note `hsNorm 0 v = Real.sqrt (l2NormSq4 v)` since `stdWeight 0 m = 1`!
  have hhs0_eq : ∀ {h : ℕ} (v : HeadIdx4 h → ℂ), hsNorm 0 v = Real.sqrt (l2NormSq4 v) := fun v => by
    unfold hsNorm hsNormSq l2NormSq4 stdWeight
    congr 1; refine Finset.sum_congr rfl fun m _ => by simp
  refine ⟨c₀, I_s, θ_star, C_0, C_s, hc₀, hIs, hθ_pos, hC0, hCs, fun h θ hθ0 hθle => ?_⟩
  have hC0θ : C_0 * θ ≤ c₀ / 2 := by
    have h1 : θ ≤ c₀ / (2 * (C_0 + 1)) := hθle.trans (min_le_left _ _)
    have h2 : 0 < 2 * (C_0 + 1) := by positivity
    calc C_0 * θ ≤ (C_0 + 1) * (c₀ / (2 * (C_0 + 1))) :=
          mul_le_mul (by linarith) h1 hθ0 (by positivity)
      _ = c₀ / 2 := by field_simp [h2.ne']
  have hCsθ : I_s * (C_s * θ) ≤ 1 / 2 := by
    have h1 : θ ≤ 1 / (2 * I_s * (C_s + 1)) := hθle.trans (min_le_right _ _)
    have h2 : 0 < 2 * I_s * (C_s + 1) := by positivity
    calc I_s * (C_s * θ) ≤ I_s * ((C_s + 1) * (1 / (2 * I_s * (C_s + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) h1 hθ0 (by positivity)) hIs.le
      _ = 1 / 2 := by field_simp [h2.ne']
  have hl2_pert : ∀ u : HeadIdx4 h → ℂ,
      Real.sqrt (l2NormSq4 (cyclicTOp hl h θ u - cyclicTOp hl h 0 u)) ≤
        C_0 * θ * Real.sqrt (l2NormSq4 u) := fun u => by
    simpa only [hhs0_eq] using hpert0 h θ hθ0 u
  have hl2_coerc : ∀ u : HeadIdx4 h → ℂ, IsHermCyclic h u →
      (c₀ / 2) * l2NormSq4 u ≤ realInner4 u (cyclicTOp hl h θ u) := fun u hu => by
    have h0 : c₀ * l2NormSq4 u ≤ realInner4 u (cyclicTOp hl h 0 u) := by
      have h1 := hcyc_coerc h u hu
      rw [Complex.re_sum] at h1
      exact h1
    have hsplit : realInner4 u (cyclicTOp hl h θ u) =
        realInner4 u (cyclicTOp hl h 0 u) + realInner4 u (cyclicTOp hl h θ u - cyclicTOp hl h 0 u) := by
      rw [← realInner4_add_right, add_sub_cancel]
    have hdiff : |realInner4 u (cyclicTOp hl h θ u - cyclicTOp hl h 0 u)| ≤ (c₀ / 2) * l2NormSq4 u := by
      calc _ ≤ Real.sqrt (l2NormSq4 u) * Real.sqrt (l2NormSq4 (cyclicTOp hl h θ u - cyclicTOp hl h 0 u)) :=
            abs_realInner4_le _ _
        _ ≤ Real.sqrt (l2NormSq4 u) * (C_0 * θ * Real.sqrt (l2NormSq4 u)) :=
            mul_le_mul_of_nonneg_left (hl2_pert u) (Real.sqrt_nonneg _)
        _ = (C_0 * θ) * l2NormSq4 u := by
            rw [mul_left_comm, Real.mul_self_sqrt (l2NormSq4_nonneg u)]
        _ ≤ (c₀ / 2) * l2NormSq4 u := mul_le_mul_of_nonneg_right hC0θ (l2NormSq4_nonneg u)
    linarith [(abs_le.mp hdiff).1, hsplit]
  have hhs_lb_θ : ∀ u : HeadIdx4 h → ℂ, IsHermCyclic h u →
      hsNorm s u ≤ (2 * I_s) * hsNorm s (cyclicTOp hl h θ u) := fun u hu => by
    have h1 := hhs_lb h u hu
    have h2 := hperts h θ hθ0 u
    have htri : hsNorm s (cyclicTOp hl h 0 u) ≤
        hsNorm s (cyclicTOp hl h θ u) + hsNorm s (cyclicTOp hl h θ u - cyclicTOp hl h 0 u) := by
      have := hsNorm_add_le s (cyclicTOp hl h θ u) (cyclicTOp hl h 0 u - cyclicTOp hl h θ u)
      rw [add_sub_cancel, hsNorm_sub_comm] at this
      exact this
    have h3 : hsNorm s u ≤ I_s * hsNorm s (cyclicTOp hl h θ u) + (I_s * (C_s * θ)) * hsNorm s u := by
      calc hsNorm s u ≤ I_s * hsNorm s (cyclicTOp hl h 0 u) := h1
        _ ≤ I_s * (hsNorm s (cyclicTOp hl h θ u) + C_s * θ * hsNorm s u) :=
            mul_le_mul_of_nonneg_left (htri.trans (add_le_add le_rfl h2)) hIs.le
        _ = I_s * hsNorm s (cyclicTOp hl h θ u) + (I_s * (C_s * θ)) * hsNorm s u := by ring
    have h4 : (I_s * (C_s * θ)) * hsNorm s u ≤ (1 / 2) * hsNorm s u :=
      mul_le_mul_of_nonneg_right hCsθ (hsNorm_nonneg s u)
    linarith
  -- Deduce injectivity, hence bijectivity (`LinearEquiv`) on the finite-dimensional space `HermCyclicHead h`!
  have hinj : Function.Injective (cyclicTOpRestrict hl h θ) := by
    rw [injective_iff_map_eq_zero]
    intro u hu0
    have hval0 : cyclicTOp hl h θ u.val = 0 := congrArg Subtype.val hu0
    have hle := hhs_lb_θ u.val u.property
    rw [hval0, (hsNorm_eq_zero_iff s).mpr rfl, mul_zero] at hle
    have hu_zero : hsNorm s u.val = 0 := le_antisymm hle (hsNorm_nonneg s u.val)
    exact Subtype.ext ((hsNorm_eq_zero_iff s).mp hu_zero)
  have hsurj : Function.Surjective (cyclicTOpRestrict hl h θ) :=
    LinearMap.injective_iff_surjective.mp hinj
  let e : HermCyclicHead h ≃ₗ[ℝ] HermCyclicHead h :=
    LinearEquiv.ofBijective (cyclicTOpRestrict hl h θ) ⟨hinj, hsurj⟩
  refine ⟨hl2_coerc, fun u => hperts h θ hθ0 u, hl2_pert, ⟨e, fun _ => rfl, fun v => ?_⟩⟩
  have hv_eq : cyclicTOp hl h θ (e.symm v).val = v.val := by
    have h1 := congrArg Subtype.val (e.apply_symm_apply v)
    exact h1
  have hle := hhs_lb_θ (e.symm v).val (e.symm v).property
  rwa [hv_eq] at hle

end NativeHsInverse

end SixBirdsBH.Replica.Gravitational.WallChart
