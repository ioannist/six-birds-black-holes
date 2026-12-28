import SixBirdsBH.Replica.Gravitational.WallChartNativeOps

/-!
# M4B.3 Analytic Weighted-Chebyshev Banach Algebra, Native `c_k^Q` Densities, Individual `RootedCactus` Weak Errors, and Head-Uniform Mixed-`H^s` Inverse

Builds on `WallChartNative` (three-color algebraic Wick coercivity) and `WallChartNativeOps`
(connected `B`-cumulant coefficients `connectedBNormCoeff` and `nativeBCumulantDensity`) to deliver:

1. **Section 2B (`ChebRep` Banach algebra & `nativeQCumulantDensity`):**
   - Weighted `ℓ¹` Chebyshev Banach algebra `ChebRep lam k R f` at collar radius `R = q^{-1/4} > 1`
     closed under `const`, `add`, `neg`, `smul`, `singleMode`, pointwise `mul` (`‖f·g‖ ≤ ‖f‖·‖g‖`),
     `exp` (`‖exp f‖ ≤ exp ‖f‖`), and arbitrary coordinate pullback `σ : Fin m → Fin k`
     (including shared vertices and cyclic edge shifts).
   - Automatic sup bound, coordinatewise Lipschitz bound, and **exact exponential `q`-Hermite
     coefficient decay** `|⟨f, ⨂ e_{m_i}⟩| ≤ ‖f‖_{A_R} · R^{-∑ m_i}` via polynomial-degree
     orthogonality `∫ T_n(x/a) e_m(x) dμ_q(x) = 0` for `n < m`.
   - `nativeGKernel = K^{1/2}` and `nativeHkerKernel = K^{-1/2}` in `ChebRep lam 2 (chebR lam)`
     via `BohrMehlerSchur.bohr_mehler_log_ratio_series`.
   - `nativeBCumulant_chebRep` and `nativeQCumulantDensity` (`c_2^Q = 1`, odd vanishing,
     Lipschitz bounds, and exponential `q`-Hermite decay).
2. **Section 3 (Q6 Transfer #1):** Individual `RootedCactus` `H^{-37}` weak error bounds
   `≤ C_T d_{0,j}`, repeated-middle `≤ C_T J_0 d_{0,j}^2`, and square-root edge absorption
   `J_0^{-1} ≤ C d_{0,j}^{3/2}` from `BohrBeyPotential.bey_raw_edge_shape`.
3. **Section 4 (Conditional projected Gram, 4-term `T_{full,θ}`, head-uniform mixed-`H^s` inverse,
   and `O(θ)` perturbation).**
-/

noncomputable section

open Matrix Filter MeasureTheory Set Real Polynomial Polynomial.Chebyshev
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate

open SixBirdsBH.Replica
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Replica.Gravitational.Pinch
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open SixBirdsBH.Replica.Gravitational.WallChart
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

namespace SixBirdsBH.Replica.Gravitational.WallChart

set_option maxHeartbeats 250000

/-! ### Section 2B: Weighted `ℓ¹` Chebyshev Banach Algebra, `G = K^{1/2}`, `Hker = K^{-1/2}`, and `c_k^Q` -/

section NativeQCumulants

private theorem abs_tsum_le_tsum_abs {ι : Type*} {f : ι → ℝ}
    (hf : Summable (fun i => |f i|)) :
    |∑' i, f i| ≤ ∑' i, |f i| := by
  have h1 : Summable (fun i => ‖f i‖) := hf.congr fun _ => (Real.norm_eq_abs _).symm
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h1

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
  have hmk : |(k : ℝ)| = (m : ℝ) := by simp [m]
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

/-- Canonical collar radius `R = q^{-1/4} > 1` for the weighted `ℓ¹` Chebyshev algebra. -/
def chebR (lam : ℝ) : ℝ :=
  (canonicalHeatQ lam) ^ (-(1 / 4 : ℝ))

theorem chebR_gt_one {lam : ℝ} (hl : 0 < lam) : 1 < chebR lam := by
  unfold chebR
  have hq0 : 0 < canonicalHeatQ lam := Real.exp_pos _
  have hq1 : canonicalHeatQ lam < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have hpow : (canonicalHeatQ lam) ^ (-(1 / 4 : ℝ)) = Real.exp (lam / 4) := by
    unfold canonicalHeatQ
    rw [← Real.exp_mul]; ring_nf
  rw [hpow]
  exact Real.one_lt_exp_iff.mpr (by linarith)

theorem chebR_pos {lam : ℝ} (hl : 0 < lam) : 0 < chebR lam :=
  lt_trans zero_lt_one (chebR_gt_one hl)

theorem q_mul_chebR_lt_one {lam : ℝ} (hl : 0 < lam) :
    canonicalHeatQ lam * chebR lam < 1 := by
  have hrew : canonicalHeatQ lam * chebR lam = Real.exp (-(3 * lam / 4)) := by
    unfold chebR canonicalHeatQ
    rw [← Real.exp_mul, ← Real.exp_add]; ring_nf
  rw [hrew]
  exact Real.exp_lt_one_iff.mpr (by linarith)

theorem q_sq_mul_chebR_sq_lt_one {lam : ℝ} (hl : 0 < lam) :
    canonicalHeatQ lam ^ 2 * (chebR lam) ^ 2 < 1 := by
  have hrew : canonicalHeatQ lam ^ 2 * (chebR lam) ^ 2 = Real.exp (-(3 * lam / 2)) := by
    unfold chebR canonicalHeatQ
    rw [← Real.exp_nat_mul, ← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  rw [hrew]
  exact Real.exp_lt_one_iff.mpr (by linarith)

/-- Exact product identity for Chebyshev polynomials of the first kind on `[-1, 1]`:
`T_m(u) * T_n(u) = (1/2) * (T_{m+n}(u) + T_{|m-n|}(u))`. -/
theorem chebT_mul_eval {m n : ℕ} {u : ℝ} (hu : |u| ≤ 1) :
    (T ℝ (m : ℤ)).eval u * (T ℝ (n : ℤ)).eval u =
      (2 : ℝ)⁻¹ * ((T ℝ ((m + n : ℕ) : ℤ)).eval u +
        (T ℝ ((Int.natAbs ((m : ℤ) - (n : ℤ)) : ℕ) : ℤ)).eval u) := by
  have hu1 : -1 ≤ u ∧ u ≤ 1 := abs_le.mp hu
  let θ := Real.arccos u
  have hcos : Real.cos θ = u := Real.cos_arccos hu1.1 hu1.2
  rw [← hcos, T_real_cos, T_real_cos, T_real_cos, T_real_cos]
  have hcos_abs : Real.cos (((Int.natAbs ((m : ℤ) - (n : ℤ)) : ℕ) : ℤ) * θ) =
      Real.cos (((m : ℝ) - (n : ℝ)) * θ) := by
    push_cast
    rcases le_or_gt (n : ℝ) (m : ℝ) with hnm | hmn
    · rw [abs_of_nonneg (sub_nonneg.mpr hnm)]
    · rw [abs_of_neg (sub_neg.mpr hmn), neg_mul, Real.cos_neg]
  rw [hcos_abs]
  push_cast
  have hadd := Real.cos_add ((m : ℝ) * θ) ((n : ℝ) * θ)
  have hsub := Real.cos_sub ((m : ℝ) * θ) ((n : ℝ) * θ)
  rw [show ((m : ℝ) + (n : ℝ)) * θ = (m : ℝ) * θ + (n : ℝ) * θ by ring,
    show ((m : ℝ) - (n : ℝ)) * θ = (m : ℝ) * θ - (n : ℝ) * θ by ring, hadd, hsub]
  ring

/-- Single-coordinate Chebyshev multiplication mode index (`true ↦ m + n`, `false ↦ |m - n|`). -/
def chebStep (m n : ℕ) (b : Bool) : ℕ :=
  if b then m + n else Int.natAbs ((m : ℤ) - (n : ℤ))

theorem chebStep_le_add (m n : ℕ) (b : Bool) : chebStep m n b ≤ m + n := by
  cases b with
  | true => simp [chebStep]
  | false =>
    simp only [chebStep, Bool.false_eq_true, ↓reduceIte]
    omega

theorem chebT_mul_eq_sum_bool {m n : ℕ} {u : ℝ} (hu : |u| ≤ 1) :
    (T ℝ (m : ℤ)).eval u * (T ℝ (n : ℤ)).eval u =
      ∑ b : Bool, (2 : ℝ)⁻¹ * (T ℝ (chebStep m n b : ℤ)).eval u := by
  rw [Fintype.sum_bool, chebT_mul_eval hu]
  simp only [chebStep, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Weighted `ℓ¹` Chebyshev representation of a `k`-variable function `f` on `[-a_λ, a_λ]^k`
at collar radius `R ≥ 1`. -/
structure ChebRep (lam : ℝ) (k : ℕ) (R : ℝ) (f : (Fin k → ℝ) → ℝ) where
  coeff : (Fin k → ℕ) → ℝ
  summable_weighted : Summable (fun ns : Fin k → ℕ => |coeff ns| * R ^ (∑ i : Fin k, ns i))
  eq_eval : ∀ xs : Fin k → ℝ,
    (∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
    f xs = ∑' ns : Fin k → ℕ, coeff ns *
      ∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam)

/-- The weighted `ℓ¹` Chebyshev norm `‖c‖_{A_R} = ∑' ns, |c.coeff ns| · R^{∑ ns}`. -/
def ChebRep.norm {lam : ℝ} {k : ℕ} {R : ℝ} {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f) : ℝ :=
  ∑' ns : Fin k → ℕ, |c.coeff ns| * R ^ (∑ i : Fin k, ns i)

theorem ChebRep.norm_nonneg {lam : ℝ} {k : ℕ} {R : ℝ} (hR : 0 ≤ R) {f : (Fin k → ℝ) → ℝ}
    (c : ChebRep lam k R f) : 0 ≤ c.norm :=
  tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (pow_nonneg hR _)

theorem ChebRep.summable_eval {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f)
    {xs : Fin k → ℝ} (hxs : ∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    Summable (fun ns : Fin k → ℕ =>
      c.coeff ns * ∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam)) := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  refine Summable.of_norm_bounded c.summable_weighted fun ns => ?_
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  have hT_le : (∏ i : Fin k, |(T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam)|) ≤ 1 := by
    refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => ?_
    have hi : |xs i / bohrRawRadius lam| ≤ 1 := by
      rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs i
    exact abs_eval_T_real_le_one _ hi
  have hR_ge : 1 ≤ R ^ (∑ i : Fin k, ns i) := one_le_pow₀ hR
  calc |c.coeff ns| * ∏ i : Fin k, |(T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam)|
      ≤ |c.coeff ns| * 1 := mul_le_mul_of_nonneg_left hT_le (abs_nonneg _)
    _ ≤ |c.coeff ns| * R ^ (∑ i : Fin k, ns i) := mul_le_mul_of_nonneg_left hR_ge (abs_nonneg _)

theorem ChebRep.eval_abs_le {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f)
    {xs : Fin k → ℝ} (hxs : ∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    |f xs| ≤ c.norm := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  rw [c.eq_eval xs hxs]
  calc |∑' ns : Fin k → ℕ, c.coeff ns * ∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam)|
      ≤ ∑' ns : Fin k → ℕ, |c.coeff ns * ∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (c.summable_eval hl hR hxs).norm
    _ ≤ ∑' ns : Fin k → ℕ, |c.coeff ns| * R ^ (∑ i : Fin k, ns i) := by
        refine (c.summable_eval hl hR hxs).abs.tsum_le_tsum (fun ns => ?_) c.summable_weighted
        rw [abs_mul, Finset.abs_prod]
        have hT_le : (∏ i : Fin k, |(T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam)|) ≤ 1 :=
          Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
            abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs i)
        calc |c.coeff ns| * ∏ i : Fin k, |(T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam)|
            ≤ |c.coeff ns| * 1 := mul_le_mul_of_nonneg_left hT_le (abs_nonneg _)
          _ ≤ |c.coeff ns| * R ^ (∑ i : Fin k, ns i) :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ hR) (abs_nonneg _)

/-- Congruence constructor for `ChebRep`. -/
def ChebRep.congr {lam : ℝ} {k : ℕ} {R : ℝ} {f g : (Fin k → ℝ) → ℝ}
    (c : ChebRep lam k R f)
    (hfg : ∀ xs : Fin k → ℝ,
      (∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) → f xs = g xs) :
    ChebRep lam k R g where
  coeff := c.coeff
  summable_weighted := c.summable_weighted
  eq_eval := fun xs hxs => (hfg xs hxs).symm.trans (c.eq_eval xs hxs)

theorem ChebRep.congr_norm {lam : ℝ} {k : ℕ} {R : ℝ} {f g : (Fin k → ℝ) → ℝ}
    (c : ChebRep lam k R f)
    (hfg : ∀ xs, (∀ i, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) → f xs = g xs) :
    (c.congr hfg).norm = c.norm := rfl

/-- Constant function in `ChebRep`. -/
def ChebRep.const (lam : ℝ) (k : ℕ) (R : ℝ) (a : ℝ) : ChebRep lam k R (fun _ => a) where
  coeff := fun ns => if ns = 0 then a else 0
  summable_weighted := by
    refine summable_of_ne_finset_zero (s := {0}) fun ns hns => ?_
    have hne : ns ≠ 0 := Finset.notMem_singleton.mp hns
    simp [hne]
  eq_eval := fun xs _ => by
    have hterm : ∀ ns : Fin k → ℕ,
        (if ns = 0 then a else 0) * ∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam) =
        if ns = 0 then a else 0 := by
      intro ns
      by_cases h0 : ns = 0
      · subst h0; simp
      · simp [h0]
    simp_rw [hterm, tsum_ite_eq]

theorem ChebRep.const_norm (lam : ℝ) (k : ℕ) (R : ℝ) (a : ℝ) :
    (ChebRep.const lam k R a).norm = |a| := by
  unfold ChebRep.norm ChebRep.const
  have hterm : ∀ ns : Fin k → ℕ,
      |if ns = 0 then a else 0| * R ^ (∑ i : Fin k, ns i) = if ns = 0 then |a| else 0 := by
    intro ns; by_cases h0 : ns = 0
    · subst h0; simp
    · simp [h0]
  simp_rw [hterm, tsum_ite_eq]

/-- Single Chebyshev mode `∏_i T_{m_i}(x_i / a)` in `ChebRep`. -/
def ChebRep.singleMode (lam : ℝ) {k : ℕ} (R : ℝ) (ms : Fin k → ℕ) :
    ChebRep lam k R (fun xs => ∏ i : Fin k, (T ℝ (ms i : ℤ)).eval (xs i / bohrRawRadius lam)) where
  coeff := fun ns => if ns = ms then 1 else 0
  summable_weighted := by
    refine summable_of_ne_finset_zero (s := {ms}) fun ns hns => ?_
    have hne : ns ≠ ms := Finset.notMem_singleton.mp hns
    simp [hne]
  eq_eval := fun xs _ => by
    have hterm : ∀ ns : Fin k → ℕ,
        (if ns = ms then (1 : ℝ) else 0) * ∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam) =
        if ns = ms then ∏ i : Fin k, (T ℝ (ms i : ℤ)).eval (xs i / bohrRawRadius lam) else 0 := by
      intro ns; by_cases h : ns = ms
      · subst h; simp
      · simp [h]
    simp_rw [hterm, tsum_ite_eq]

theorem ChebRep.singleMode_norm (lam : ℝ) {k : ℕ} (R : ℝ) (ms : Fin k → ℕ) :
    (ChebRep.singleMode lam R ms).norm = R ^ (∑ i : Fin k, ms i) := by
  unfold ChebRep.norm ChebRep.singleMode
  have hterm : ∀ ns : Fin k → ℕ,
      |if ns = ms then (1 : ℝ) else 0| * R ^ (∑ i : Fin k, ns i) =
      if ns = ms then R ^ (∑ i : Fin k, ms i) else 0 := by
    intro ns; by_cases h : ns = ms
    · subst h; simp
    · simp [h]
  simp_rw [hterm, tsum_ite_eq]

/-- Scalar multiplication in `ChebRep`. -/
def ChebRep.smul {lam : ℝ} (_hl : 0 < lam) {k : ℕ} {R : ℝ} (_hR : 1 ≤ R)
    (a : ℝ) {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f) :
    ChebRep lam k R (fun xs => a * f xs) where
  coeff := fun ns => a * c.coeff ns
  summable_weighted := by
    have h := c.summable_weighted.mul_left |a|
    refine h.congr fun ns => ?_
    rw [abs_mul, mul_assoc]
  eq_eval := fun xs hxs => by
    rw [c.eq_eval xs hxs, ← tsum_mul_left]
    exact tsum_congr fun ns => by ring

theorem ChebRep.smul_norm {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    (a : ℝ) {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f) :
    (c.smul hl hR a).norm = |a| * c.norm := by
  unfold ChebRep.norm ChebRep.smul
  rw [← tsum_mul_left]
  exact tsum_congr fun ns => by rw [abs_mul, mul_assoc]

/-- Addition in `ChebRep`. -/
def ChebRep.add {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {f g : (Fin k → ℝ) → ℝ} (c₁ : ChebRep lam k R f) (c₂ : ChebRep lam k R g) :
    ChebRep lam k R (fun xs => f xs + g xs) where
  coeff := fun ns => c₁.coeff ns + c₂.coeff ns
  summable_weighted := by
    have hsum := c₁.summable_weighted.add c₂.summable_weighted
    refine Summable.of_nonneg_of_le (fun ns => mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) _))
      (fun ns => ?_) hsum
    calc |c₁.coeff ns + c₂.coeff ns| * R ^ (∑ i : Fin k, ns i)
        ≤ (|c₁.coeff ns| + |c₂.coeff ns|) * R ^ (∑ i : Fin k, ns i) :=
          mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg (by linarith) _)
      _ = |c₁.coeff ns| * R ^ (∑ i : Fin k, ns i) + |c₂.coeff ns| * R ^ (∑ i : Fin k, ns i) := by ring
  eq_eval := fun xs hxs => by
    rw [c₁.eq_eval xs hxs, c₂.eq_eval xs hxs,
      ← (c₁.summable_eval hl hR hxs).tsum_add (c₂.summable_eval hl hR hxs)]
    exact tsum_congr fun ns => by ring

theorem ChebRep.add_norm_le {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {f g : (Fin k → ℝ) → ℝ} (c₁ : ChebRep lam k R f) (c₂ : ChebRep lam k R g) :
    (c₁.add hl hR c₂).norm ≤ c₁.norm + c₂.norm := by
  change (∑' ns : Fin k → ℕ, |c₁.coeff ns + c₂.coeff ns| * R ^ (∑ i : Fin k, ns i)) ≤
      (∑' ns : Fin k → ℕ, |c₁.coeff ns| * R ^ (∑ i : Fin k, ns i)) +
      (∑' ns : Fin k → ℕ, |c₂.coeff ns| * R ^ (∑ i : Fin k, ns i))
  rw [← c₁.summable_weighted.tsum_add c₂.summable_weighted]
  refine (c₁.add hl hR c₂).summable_weighted.tsum_le_tsum (fun ns => ?_)
    (c₁.summable_weighted.add c₂.summable_weighted)
  calc |c₁.coeff ns + c₂.coeff ns| * R ^ (∑ i : Fin k, ns i)
      ≤ (|c₁.coeff ns| + |c₂.coeff ns|) * R ^ (∑ i : Fin k, ns i) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg (by linarith) _)
    _ = |c₁.coeff ns| * R ^ (∑ i : Fin k, ns i) + |c₂.coeff ns| * R ^ (∑ i : Fin k, ns i) := by ring

/-- Pointwise multiplication in `ChebRep` (Banach algebra law: `‖c₁.mul c₂‖ ≤ ‖c₁‖ · ‖c₂‖`). -/
private def chebMulMap {k : ℕ} (x : (Fin k → ℕ) × (Fin k → ℕ) × (Fin k → Bool)) : Fin k → ℕ :=
  fun i => chebStep (x.1 i) (x.2.1 i) (x.2.2 i)

private def chebMulCoeff {k : ℕ} (a b : (Fin k → ℕ) → ℝ) (p : Fin k → ℕ) : ℝ :=
  ∑' x : {x // chebMulMap x = p}, (2 : ℝ)⁻¹ ^ k * a x.val.1 * b x.val.2.1

private theorem chebMul_fullWeight_summable {lam : ℝ} {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {f g : (Fin k → ℝ) → ℝ} (c₁ : ChebRep lam k R f) (c₂ : ChebRep lam k R g) :
    Summable (fun x : (Fin k → ℕ) × (Fin k → ℕ) × (Fin k → Bool) =>
      (2 : ℝ)⁻¹ ^ k * |c₁.coeff x.1| * |c₂.coeff x.2.1| *
        R ^ (∑ i : Fin k, x.1 i + ∑ i : Fin k, x.2.1 i)) := by
  have hR0 : 0 ≤ R := by linarith
  have hprod12 :=
    c₁.summable_weighted.mul_of_nonneg c₂.summable_weighted
      (fun _ => mul_nonneg (abs_nonneg _) (pow_nonneg hR0 _))
      (fun _ => mul_nonneg (abs_nonneg _) (pow_nonneg hR0 _))
  have hprod3 :=
    hprod12.mul_of_nonneg (hasSum_fintype (fun _ : Fin k → Bool => (2 : ℝ)⁻¹ ^ k)).summable
      (fun _ => mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hR0 _))
        (mul_nonneg (abs_nonneg _) (pow_nonneg hR0 _)))
      (fun _ => by positivity)
  let eAssoc : ((Fin k → ℕ) × (Fin k → ℕ) × (Fin k → Bool)) ≃
      (((Fin k → ℕ) × (Fin k → ℕ)) × (Fin k → Bool)) := (Equiv.prodAssoc _ _ _).symm
  rw [← eAssoc.summable_iff] at hprod3
  refine hprod3.congr fun x => ?_
  dsimp only [Function.comp_apply, eAssoc, Equiv.prodAssoc_symm_apply]
  rw [pow_add]; ring

private theorem chebMul_termW_summable {lam : ℝ} {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {f g : (Fin k → ℝ) → ℝ} (c₁ : ChebRep lam k R f) (c₂ : ChebRep lam k R g) :
    Summable (fun x : (Fin k → ℕ) × (Fin k → ℕ) × (Fin k → Bool) =>
      |(2 : ℝ)⁻¹ ^ k * c₁.coeff x.1 * c₂.coeff x.2.1 * R ^ (∑ i : Fin k, chebMulMap x i)|) := by
  have hR0 : 0 ≤ R := by linarith
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => ?_)
    (chebMul_fullWeight_summable hR c₁ c₂)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k),
    abs_of_nonneg (pow_nonneg hR0 _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact pow_le_pow_right₀ hR (by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => chebStep_le_add (x.1 i) (x.2.1 i) (x.2.2 i))

private theorem chebMul_termRaw_summable {lam : ℝ} {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {f g : (Fin k → ℝ) → ℝ} (c₁ : ChebRep lam k R f) (c₂ : ChebRep lam k R g) :
    Summable (fun x : (Fin k → ℕ) × (Fin k → ℕ) × (Fin k → Bool) =>
      |(2 : ℝ)⁻¹ ^ k * c₁.coeff x.1 * c₂.coeff x.2.1|) := by
  have hR0 : 0 ≤ R := by linarith
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => ?_)
    (chebMul_termW_summable hR c₁ c₂)
  calc |(2 : ℝ)⁻¹ ^ k * c₁.coeff x.1 * c₂.coeff x.2.1|
      ≤ |(2 : ℝ)⁻¹ ^ k * c₁.coeff x.1 * c₂.coeff x.2.1| * R ^ (∑ i : Fin k, chebMulMap x i) :=
        le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR)
    _ = |(2 : ℝ)⁻¹ ^ k * c₁.coeff x.1 * c₂.coeff x.2.1 * R ^ (∑ i : Fin k, chebMulMap x i)| := by
        symm; rw [abs_mul, abs_of_nonneg (pow_nonneg hR0 _)]

private theorem chebMulCoeff_summable_weighted {lam : ℝ} {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {f g : (Fin k → ℝ) → ℝ} (c₁ : ChebRep lam k R f) (c₂ : ChebRep lam k R g) :
    Summable (fun p : Fin k → ℕ => |chebMulCoeff c₁.coeff c₂.coeff p| * R ^ (∑ i : Fin k, p i)) := by
  have hR0 : 0 ≤ R := by linarith
  have hsig : Summable (fun s : (p : Fin k → ℕ) × {x // chebMulMap x = p} =>
      |(2 : ℝ)⁻¹ ^ k * c₁.coeff s.2.val.1 * c₂.coeff s.2.val.2.1 *
        R ^ (∑ i : Fin k, chebMulMap s.2.val i)|) :=
    (Equiv.sigmaFiberEquiv chebMulMap).summable_iff.mpr (chebMul_termW_summable hR c₁ c₂)
  have houter := ((summable_sigma_of_nonneg (fun _ => abs_nonneg _)).mp hsig).2
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (abs_nonneg _) (pow_nonneg hR0 _))
    (fun p => ?_) houter
  have h1 : |chebMulCoeff c₁.coeff c₂.coeff p| ≤
      ∑' x : {x // chebMulMap x = p}, |(2 : ℝ)⁻¹ ^ k * c₁.coeff x.val.1 * c₂.coeff x.val.2.1| :=
    abs_tsum_le_tsum_abs ((chebMul_termRaw_summable hR c₁ c₂).subtype _)
  calc |chebMulCoeff c₁.coeff c₂.coeff p| * R ^ (∑ i : Fin k, p i)
      ≤ (∑' x : {x // chebMulMap x = p}, |(2 : ℝ)⁻¹ ^ k * c₁.coeff x.val.1 * c₂.coeff x.val.2.1|) *
          R ^ (∑ i : Fin k, p i) := mul_le_mul_of_nonneg_right h1 (pow_nonneg hR0 _)
    _ = ∑' x : {x // chebMulMap x = p}, |(2 : ℝ)⁻¹ ^ k * c₁.coeff x.val.1 * c₂.coeff x.val.2.1| *
          R ^ (∑ i : Fin k, p i) := tsum_mul_right.symm
    _ = ∑' x : {x // chebMulMap x = p},
          |(2 : ℝ)⁻¹ ^ k * c₁.coeff x.val.1 * c₂.coeff x.val.2.1 * R ^ (∑ i : Fin k, chebMulMap x.val i)| := by
        refine tsum_congr fun x => ?_
        rw [x.property]; symm; rw [abs_mul, abs_of_nonneg (pow_nonneg hR0 _)]

private theorem chebMulCoeff_eq_eval {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {f g : (Fin k → ℝ) → ℝ} (c₁ : ChebRep lam k R f) (c₂ : ChebRep lam k R g)
    (xs : Fin k → ℝ) (hxs : ∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    f xs * g xs = ∑' p : Fin k → ℕ, chebMulCoeff c₁.coeff c₂.coeff p *
      ∏ i : Fin k, (T ℝ (p i : ℤ)).eval (xs i / bohrRawRadius lam) := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hu : ∀ i : Fin k, |xs i / bohrRawRadius lam| ≤ 1 := fun i => by
    rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs i
  let Tprod (p : Fin k → ℕ) : ℝ :=
    ∏ i : Fin k, (T ℝ (p i : ℤ)).eval (xs i / bohrRawRadius lam)
  have hT_le : ∀ p, |Tprod p| ≤ 1 := fun p => by
    dsimp only [Tprod]; rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => abs_eval_T_real_le_one _ (hu i)
  let gFull (x : (Fin k → ℕ) × (Fin k → ℕ) × (Fin k → Bool)) : ℝ :=
    ((2 : ℝ)⁻¹ ^ k * c₁.coeff x.1 * c₂.coeff x.2.1) * Tprod (chebMulMap x)
  have hgFull_sum : Summable gFull := by
    refine Summable.of_norm_bounded (chebMul_termRaw_summable hR c₁ c₂) fun x => ?_
    dsimp only [gFull]; rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hT_le _)
  have hsig_g := (Equiv.sigmaFiberEquiv chebMulMap).summable_iff.mpr hgFull_sum
  have htsig := hsig_g.tsum_sigma' hsig_g.sigma_factor
  dsimp only [Function.comp_apply, Equiv.sigmaFiberEquiv_apply] at htsig
  have hrhs : (∑' p : Fin k → ℕ, chebMulCoeff c₁.coeff c₂.coeff p * Tprod p) = ∑' x, gFull x := by
    rw [← (Equiv.sigmaFiberEquiv chebMulMap).tsum_eq]
    dsimp only [Equiv.sigmaFiberEquiv_apply]
    rw [htsig]
    refine tsum_congr fun p => ?_
    unfold chebMulCoeff
    rw [← tsum_mul_right]
    exact tsum_congr fun x => by dsimp only [gFull]; rw [x.property]
  change f xs * g xs = ∑' p : Fin k → ℕ, chebMulCoeff c₁.coeff c₂.coeff p * Tprod p
  rw [hrhs]
  let eAssoc : ((Fin k → ℕ) × (Fin k → ℕ) × (Fin k → Bool)) ≃
      (((Fin k → ℕ) × (Fin k → ℕ)) × (Fin k → Bool)) := (Equiv.prodAssoc _ _ _).symm
  rw [← eAssoc.symm.tsum_eq]
  have hgAssoc := eAssoc.symm.summable_iff.mpr hgFull_sum
  have hprod_g := hgAssoc.tsum_prod' (fun _ => (hasSum_fintype _).summable)
  dsimp only [Function.comp_apply] at hprod_g
  rw [hprod_g]
  have hinner : ∀ p : (Fin k → ℕ) × (Fin k → ℕ),
      (∑' b : Fin k → Bool, gFull (eAssoc.symm (p, b))) =
        (c₁.coeff p.1 * Tprod p.1) * (c₂.coeff p.2 * Tprod p.2) := by
    intro ⟨ns, ms⟩
    rw [tsum_fintype]
    have hstep : ∀ b : Fin k → Bool,
        gFull (eAssoc.symm ((ns, ms), b)) =
          c₁.coeff ns * c₂.coeff ms *
            ∏ i : Fin k, ((2 : ℝ)⁻¹ * (T ℝ (chebStep (ns i) (ms i) (b i) : ℤ)).eval (xs i / bohrRawRadius lam)) := by
      intro b
      dsimp only [gFull, Tprod, chebMulMap, eAssoc, Equiv.symm_symm, Equiv.prodAssoc_apply]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]; ring
    rw [Finset.sum_congr rfl fun b _ => hstep b, ← Finset.mul_sum]
    have hfs : (∑ b : Fin k → Bool, ∏ i : Fin k,
          ((2 : ℝ)⁻¹ * (T ℝ (chebStep (ns i) (ms i) (b i) : ℤ)).eval (xs i / bohrRawRadius lam))) =
        ∏ i : Fin k, ∑ b : Bool,
          ((2 : ℝ)⁻¹ * (T ℝ (chebStep (ns i) (ms i) b : ℤ)).eval (xs i / bohrRawRadius lam)) :=
      (Fintype.prod_sum (fun (i : Fin k) (b : Bool) =>
        (2 : ℝ)⁻¹ * (T ℝ (chebStep (ns i) (ms i) b : ℤ)).eval (xs i / bohrRawRadius lam))).symm
    rw [hfs]
    have hprod_eq : (∏ i : Fin k, ∑ b : Bool,
          (2 : ℝ)⁻¹ * (T ℝ (chebStep (ns i) (ms i) b : ℤ)).eval (xs i / bohrRawRadius lam)) =
        Tprod ns * Tprod ms := by
      dsimp only [Tprod]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (chebT_mul_eq_sum_bool (hu i)).symm
    rw [hprod_eq]; ring
  simp_rw [hinner]
  rw [c₁.eq_eval xs hxs, c₂.eq_eval xs hxs,
    tsum_mul_tsum_of_summable_norm (c₁.summable_eval hl hR hxs).norm (c₂.summable_eval hl hR hxs).norm]

def ChebRep.mul {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {f g : (Fin k → ℝ) → ℝ} (c₁ : ChebRep lam k R f) (c₂ : ChebRep lam k R g) :
    ChebRep lam k R (fun xs => f xs * g xs) where
  coeff := chebMulCoeff c₁.coeff c₂.coeff
  summable_weighted := chebMulCoeff_summable_weighted hR c₁ c₂
  eq_eval := chebMulCoeff_eq_eval hl hR c₁ c₂

theorem ChebRep.mul_norm_le {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {f g : (Fin k → ℝ) → ℝ} (c₁ : ChebRep lam k R f) (c₂ : ChebRep lam k R g) :
    (c₁.mul hl hR c₂).norm ≤ c₁.norm * c₂.norm := by
  have hR0 : 0 ≤ R := by linarith
  let fullWeight : (Fin k → ℕ) × (Fin k → ℕ) × (Fin k → Bool) → ℝ :=
    fun x => (2 : ℝ)⁻¹ ^ k * |c₁.coeff x.1| * |c₂.coeff x.2.1| *
      R ^ (∑ i : Fin k, x.1 i + ∑ i : Fin k, x.2.1 i)
  let termW : (Fin k → ℕ) × (Fin k → ℕ) × (Fin k → Bool) → ℝ :=
    fun x => (2 : ℝ)⁻¹ ^ k * c₁.coeff x.1 * c₂.coeff x.2.1 *
      R ^ (∑ i : Fin k, chebMulMap x i)
  have hfull_sum : Summable fullWeight := chebMul_fullWeight_summable hR c₁ c₂
  have htermW_sum : Summable (fun x => |termW x|) := chebMul_termW_summable hR c₁ c₂
  have htermRaw_sum := chebMul_termRaw_summable hR c₁ c₂
  have hsig := (Equiv.sigmaFiberEquiv chebMulMap).summable_iff.mpr htermW_sum
  have houter := ((summable_sigma_of_nonneg (fun _ => abs_nonneg _)).mp hsig).2
  have htsig := hsig.tsum_sigma' hsig.sigma_factor
  dsimp only [Function.comp_apply, Equiv.sigmaFiberEquiv_apply] at houter htsig
  have hfull_eq : ∑' x, fullWeight x = c₁.norm * c₂.norm := by
    let eAssoc : ((Fin k → ℕ) × (Fin k → ℕ) × (Fin k → Bool)) ≃
        (((Fin k → ℕ) × (Fin k → ℕ)) × (Fin k → Bool)) := (Equiv.prodAssoc _ _ _).symm
    rw [← eAssoc.symm.tsum_eq]
    have hq := eAssoc.symm.summable_iff.mpr hfull_sum
    have hprod_q := hq.tsum_prod' (fun _ => (hasSum_fintype _).summable)
    dsimp only [Function.comp_apply] at hprod_q
    rw [hprod_q]
    have hinner : ∀ p : (Fin k → ℕ) × (Fin k → ℕ),
        (∑' b : Fin k → Bool, fullWeight (eAssoc.symm (p, b))) =
          (|c₁.coeff p.1| * R ^ (∑ i : Fin k, p.1 i)) * (|c₂.coeff p.2| * R ^ (∑ i : Fin k, p.2 i)) := by
      intro p
      rw [tsum_fintype]
      dsimp only [fullWeight, eAssoc, Equiv.symm_symm, Equiv.prodAssoc_apply]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
      have h2 : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
      calc (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ k * |c₁.coeff p.1| * |c₂.coeff p.2| *
              (R ^ (∑ i : Fin k, p.1 i) * R ^ (∑ i : Fin k, p.2 i)))
          = ((2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k) * ((|c₁.coeff p.1| * R ^ (∑ i : Fin k, p.1 i)) *
              (|c₂.coeff p.2| * R ^ (∑ i : Fin k, p.2 i))) := by ring
        _ = (|c₁.coeff p.1| * R ^ (∑ i : Fin k, p.1 i)) * (|c₂.coeff p.2| * R ^ (∑ i : Fin k, p.2 i)) := by
            rw [h2, one_mul]
    simp_rw [hinner]
    unfold ChebRep.norm
    exact (tsum_mul_tsum_of_summable_norm c₁.summable_weighted.norm c₂.summable_weighted.norm).symm
  calc (c₁.mul hl hR c₂).norm
      ≤ ∑' p : Fin k → ℕ, ∑' x : {x // chebMulMap x = p}, |termW x.val| := by
        refine (c₁.mul hl hR c₂).summable_weighted.tsum_le_tsum (fun p => ?_) houter
        change |chebMulCoeff c₁.coeff c₂.coeff p| * R ^ (∑ i : Fin k, p i) ≤ _
        have h1 : |chebMulCoeff c₁.coeff c₂.coeff p| ≤
            ∑' x : {x // chebMulMap x = p}, |(2 : ℝ)⁻¹ ^ k * c₁.coeff x.val.1 * c₂.coeff x.val.2.1| :=
          abs_tsum_le_tsum_abs (htermRaw_sum.subtype _)
        calc |chebMulCoeff c₁.coeff c₂.coeff p| * R ^ (∑ i : Fin k, p i)
            ≤ (∑' x : {x // chebMulMap x = p}, |(2 : ℝ)⁻¹ ^ k * c₁.coeff x.val.1 * c₂.coeff x.val.2.1|) *
                R ^ (∑ i : Fin k, p i) := mul_le_mul_of_nonneg_right h1 (pow_nonneg hR0 _)
          _ = ∑' x : {x // chebMulMap x = p}, |(2 : ℝ)⁻¹ ^ k * c₁.coeff x.val.1 * c₂.coeff x.val.2.1| *
                R ^ (∑ i : Fin k, p i) := tsum_mul_right.symm
          _ = ∑' x : {x // chebMulMap x = p}, |termW x.val| := by
              refine tsum_congr fun x => ?_
              dsimp only [termW]; rw [x.property]; symm; rw [abs_mul, abs_of_nonneg (pow_nonneg hR0 _)]
    _ = ∑' x, |termW x| := by
        rw [← htsig]
        exact (Equiv.sigmaFiberEquiv chebMulMap).tsum_eq (fun x => |termW x|)
    _ ≤ ∑' x, fullWeight x := by
        refine htermW_sum.tsum_le_tsum (fun x => ?_) hfull_sum
        dsimp only [termW, fullWeight]
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k),
          abs_of_nonneg (pow_nonneg hR0 _)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_right₀ hR (by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ => chebStep_le_add (x.1 i) (x.2.1 i) (x.2.2 i))
    _ = c₁.norm * c₂.norm := hfull_eq

/-- Powers `f^j` in `ChebRep`, with `‖c^j‖ ≤ ‖c‖^j`. -/
def ChebRep.pow {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f) :
    (j : ℕ) → ChebRep lam k R (fun xs => (f xs) ^ j)
  | 0 => (ChebRep.const lam k R 1).congr fun _ _ => (pow_zero _).symm
  | j + 1 => (c.mul hl hR (c.pow hl hR j)).congr fun _ _ => (pow_succ' _ j).symm

theorem ChebRep.pow_norm_le {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f) :
    ∀ j : ℕ, (c.pow hl hR j).norm ≤ c.norm ^ j
  | 0 => by simp [ChebRep.pow, ChebRep.congr_norm, ChebRep.const_norm]
  | j + 1 => by
    calc (c.pow hl hR (j + 1)).norm
        = (c.mul hl hR (c.pow hl hR j)).norm := rfl
      _ ≤ c.norm * (c.pow hl hR j).norm := c.mul_norm_le hl hR (c.pow hl hR j)
      _ ≤ c.norm * c.norm ^ j :=
          mul_le_mul_of_nonneg_left (c.pow_norm_le hl hR j) (c.norm_nonneg (by linarith))
      _ = c.norm ^ (j + 1) := (pow_succ' _ j).symm

/-- Exponential `exp ∘ f` in `ChebRep`, with `‖exp c‖ ≤ exp ‖c‖`. -/
private def chebExpCoeff {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f) (ns : Fin k → ℕ) : ℝ :=
  ∑' j : ℕ, ((j.factorial : ℝ)⁻¹) * (c.pow hl hR j).coeff ns

private theorem chebExp_double_summable {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f) :
    Summable (fun p : ℕ × (Fin k → ℕ) =>
      ((p.1.factorial : ℝ)⁻¹) * |(c.pow hl hR p.1).coeff p.2| * R ^ (∑ i : Fin k, p.2 i)) := by
  have hR0 : 0 ≤ R := by linarith
  have hexp_sum : Summable (fun j : ℕ => c.norm ^ j / (j.factorial : ℝ)) :=
    Real.summable_pow_div_factorial c.norm
  rw [summable_prod_of_nonneg (fun _ => by positivity)]
  refine ⟨fun j => ?_, ?_⟩
  · have h := (c.pow hl hR j).summable_weighted.mul_left ((j.factorial : ℝ)⁻¹)
    exact h.congr fun ns => by ring
  · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) (fun j => ?_) hexp_sum
    have hrew : (∑' ns : Fin k → ℕ,
        ((j.factorial : ℝ)⁻¹) * |(c.pow hl hR j).coeff ns| * R ^ (∑ i : Fin k, ns i)) =
        ((j.factorial : ℝ)⁻¹) * (c.pow hl hR j).norm := by
      unfold ChebRep.norm
      rw [← tsum_mul_left]; exact tsum_congr fun ns => by ring
    rw [hrew, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (c.pow_norm_le hl hR j) (by positivity)

private theorem chebExpCoeff_summable_weighted {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f) :
    Summable (fun ns : Fin k → ℕ => |chebExpCoeff hl hR c ns| * R ^ (∑ i : Fin k, ns i)) := by
  have hR0 : 0 ≤ R := by linarith
  have hswap := (chebExp_double_summable hl hR c).prod_symm
  have houter := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hswap).2
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (pow_nonneg hR0 _))
    (fun ns => ?_) houter
  have hinner_abs : Summable (fun j : ℕ => |((j.factorial : ℝ)⁻¹) * (c.pow hl hR j).coeff ns|) := by
    have hcol := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hswap).1 ns
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_) hcol
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j.factorial : ℝ)⁻¹)]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR)
  have h1 : |chebExpCoeff hl hR c ns| ≤
      ∑' j : ℕ, |((j.factorial : ℝ)⁻¹) * (c.pow hl hR j).coeff ns| :=
    abs_tsum_le_tsum_abs hinner_abs
  calc |chebExpCoeff hl hR c ns| * R ^ (∑ i : Fin k, ns i)
      ≤ (∑' j : ℕ, |((j.factorial : ℝ)⁻¹) * (c.pow hl hR j).coeff ns|) * R ^ (∑ i : Fin k, ns i) :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg hR0 _)
    _ = ∑' j : ℕ, ((j.factorial : ℝ)⁻¹) * |(c.pow hl hR j).coeff ns| * R ^ (∑ i : Fin k, ns i) := by
        rw [← tsum_mul_right]
        exact tsum_congr fun j => by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j.factorial : ℝ)⁻¹)]

private theorem chebExpCoeff_eq_eval {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f)
    (xs : Fin k → ℝ) (hxs : ∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    Real.exp (f xs) = ∑' ns : Fin k → ℕ, chebExpCoeff hl hR c ns *
      ∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam) := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hdouble := chebExp_double_summable hl hR c
  let Tprod (ns : Fin k → ℕ) : ℝ :=
    ∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam)
  have hT_le : ∀ ns, |Tprod ns| ≤ 1 := fun ns => by
    dsimp only [Tprod]; rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
      abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs i)
  let G : ℕ → (Fin k → ℕ) → ℝ := fun j ns => ((j.factorial : ℝ)⁻¹) * (c.pow hl hR j).coeff ns * Tprod ns
  have hterm_sum : Summable (Function.uncurry G) := by
    refine Summable.of_norm_bounded hdouble fun p => ?_
    dsimp only [Function.uncurry, G]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p.1.factorial : ℝ)⁻¹)]
    calc (p.1.factorial : ℝ)⁻¹ * |(c.pow hl hR p.1).coeff p.2| * |Tprod p.2|
        ≤ (p.1.factorial : ℝ)⁻¹ * |(c.pow hl hR p.1).coeff p.2| * 1 :=
          mul_le_mul_of_nonneg_left (hT_le _) (by positivity)
      _ ≤ (p.1.factorial : ℝ)⁻¹ * |(c.pow hl hR p.1).coeff p.2| * R ^ (∑ i : Fin k, p.2 i) :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hR) (by positivity)
  have hrow_sum : ∀ j : ℕ, Summable (G j) := fun j => by
    have h := ((c.pow hl hR j).summable_eval hl hR hxs).mul_left ((j.factorial : ℝ)⁻¹)
    exact h.congr fun ns => by dsimp only [G, Tprod]; ring
  have hcol_sum : ∀ ns : Fin k → ℕ, Summable (fun j => G j ns) := fun ns => by
    have hcol := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hdouble.prod_symm).1 ns
    refine Summable.of_norm_bounded hcol fun j => ?_
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j.factorial : ℝ)⁻¹)]
    calc (j.factorial : ℝ)⁻¹ * |(c.pow hl hR j).coeff ns| * |Tprod ns|
        ≤ (j.factorial : ℝ)⁻¹ * |(c.pow hl hR j).coeff ns| * 1 :=
          mul_le_mul_of_nonneg_left (hT_le _) (by positivity)
      _ ≤ (j.factorial : ℝ)⁻¹ * |(c.pow hl hR j).coeff ns| * R ^ (∑ i : Fin k, ns i) :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hR) (by positivity)
  have hcomm := Summable.tsum_comm' hterm_sum hrow_sum hcol_sum
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hrow : ∀ j : ℕ, (f xs) ^ j / (j.factorial : ℝ) = ∑' ns : Fin k → ℕ, G j ns := by
    intro j
    rw [div_eq_inv_mul, (c.pow hl hR j).eq_eval xs hxs, ← tsum_mul_left]
    exact tsum_congr fun ns => by dsimp only [G, Tprod]; ring
  simp_rw [hrow]
  rw [← hcomm]
  exact tsum_congr fun ns => by unfold chebExpCoeff; dsimp only [G, Tprod]; rw [← tsum_mul_right]

def ChebRep.exp {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f) :
    ChebRep lam k R (fun xs => Real.exp (f xs)) where
  coeff := chebExpCoeff hl hR c
  summable_weighted := chebExpCoeff_summable_weighted hl hR c
  eq_eval := chebExpCoeff_eq_eval hl hR c

/-- Coordinate pullback of a `ChebRep` along an INJECTIVE index map `σ : Fin m ↪ Fin k`,
preserving the weighted `ℓ¹` norm identically! -/
private def chebEmbIdx {m k : ℕ} (σ : Fin m ↪ Fin k) (ms : Fin m → ℕ) : Fin k → ℕ :=
  fun j => by classical exact if h : ∃ i : Fin m, σ i = j then ms (Classical.choose h) else 0

private def chebPullbackCoeff {m k : ℕ} (σ : Fin m ↪ Fin k) (a : (Fin m → ℕ) → ℝ)
    (ns : Fin k → ℕ) : ℝ := by
  classical exact if h : ∃ ms, chebEmbIdx σ ms = ns then a (Classical.choose h) else 0

private theorem chebEmbIdx_apply {m k : ℕ} (σ : Fin m ↪ Fin k) (ms : Fin m → ℕ) (i : Fin m) :
    chebEmbIdx σ ms (σ i) = ms i := by
  classical
  unfold chebEmbIdx
  have hex : ∃ i' : Fin m, σ i' = σ i := ⟨i, rfl⟩
  rw [dif_pos hex]
  congr 1; exact σ.injective (Classical.choose_spec hex)

private theorem chebEmbIdx_zero {m k : ℕ} (σ : Fin m ↪ Fin k) (ms : Fin m → ℕ) (j : Fin k)
    (h : ∀ i : Fin m, σ i ≠ j) : chebEmbIdx σ ms j = 0 := by
  classical
  unfold chebEmbIdx
  rw [dif_neg (by push_neg; exact h)]

private theorem chebEmbIdx_injective {m k : ℕ} (σ : Fin m ↪ Fin k) :
    Function.Injective (chebEmbIdx σ) := fun ms₁ ms₂ heq => by
  funext i; rw [← chebEmbIdx_apply σ ms₁ i, ← chebEmbIdx_apply σ ms₂ i, heq]

private theorem chebEmbIdx_sum {m k : ℕ} (σ : Fin m ↪ Fin k) (ms : Fin m → ℕ) :
    ∑ j : Fin k, chebEmbIdx σ ms j = ∑ i : Fin m, ms i := by
  classical
  have hsub : Finset.univ.image σ ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h)]
    exact Finset.sum_congr rfl fun i _ => chebEmbIdx_apply σ ms i
  · intro j _ hj
    exact chebEmbIdx_zero σ ms j fun i hi => hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)

private theorem chebPullbackCoeff_apply {m k : ℕ} (σ : Fin m ↪ Fin k) (a : (Fin m → ℕ) → ℝ)
    (ms : Fin m → ℕ) : chebPullbackCoeff σ a (chebEmbIdx σ ms) = a ms := by
  classical
  unfold chebPullbackCoeff
  have hex : ∃ ms', chebEmbIdx σ ms' = chebEmbIdx σ ms := ⟨ms, rfl⟩
  rw [dif_pos hex, chebEmbIdx_injective σ (Classical.choose_spec hex)]

private theorem chebPullbackCoeff_summable_weighted {lam : ℝ} {m k : ℕ} {R : ℝ}
    (σ : Fin m ↪ Fin k) {f : (Fin m → ℝ) → ℝ} (c : ChebRep lam m R f) :
    Summable (fun ns : Fin k → ℕ => |chebPullbackCoeff σ c.coeff ns| * R ^ (∑ i : Fin k, ns i)) := by
  classical
  have hcomp : Summable (fun ms : Fin m → ℕ =>
      |chebPullbackCoeff σ c.coeff (chebEmbIdx σ ms)| * R ^ (∑ j : Fin k, chebEmbIdx σ ms j)) := by
    refine c.summable_weighted.congr fun ms => ?_
    rw [chebPullbackCoeff_apply, chebEmbIdx_sum]
  rw [← Function.Injective.summable_iff (chebEmbIdx_injective σ) (fun ns hns => ?_)]
  · exact hcomp
  · have hnot : ¬ ∃ ms, chebEmbIdx σ ms = ns := by
      rintro ⟨ms, rfl⟩; exact hns ⟨ms, rfl⟩
    simp [chebPullbackCoeff, hnot]

private theorem chebPullbackCoeff_eq_eval {lam : ℝ} {m k : ℕ} {R : ℝ}
    (σ : Fin m ↪ Fin k) {f : (Fin m → ℝ) → ℝ} (c : ChebRep lam m R f)
    (xs : Fin k → ℝ) (hxs : ∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    f (fun i => xs (σ i)) = ∑' ns : Fin k → ℕ, chebPullbackCoeff σ c.coeff ns *
      ∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam) := by
  classical
  rw [c.eq_eval (fun i => xs (σ i)) (fun i => hxs (σ i))]
  have hts := (chebEmbIdx_injective σ).tsum_eq (f := fun ns : Fin k → ℕ =>
      chebPullbackCoeff σ c.coeff ns * ∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam))
    (fun ns hns => by
      by_contra hnot
      apply hns
      simp [chebPullbackCoeff, Set.mem_range.not.mp hnot])
  rw [← hts]
  refine tsum_congr fun ms => ?_
  dsimp only
  rw [chebPullbackCoeff_apply]
  congr 1
  have hsub : Finset.univ.image σ ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_image (fun _ _ _ _ h => σ.injective h)]
    exact Finset.prod_congr rfl fun i _ => by rw [chebEmbIdx_apply]
  · intro j _ hj
    rw [chebEmbIdx_zero σ ms j fun i hi => hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)]
    simp

def ChebRep.pullbackEmb {lam : ℝ} {m k : ℕ} {R : ℝ} (_hR : 0 ≤ R)
    (σ : Fin m ↪ Fin k) {f : (Fin m → ℝ) → ℝ} (c : ChebRep lam m R f) :
    ChebRep lam k R (fun xs => f (fun i => xs (σ i))) where
  coeff := chebPullbackCoeff σ c.coeff
  summable_weighted := chebPullbackCoeff_summable_weighted σ c
  eq_eval := chebPullbackCoeff_eq_eval σ c

theorem ChebRep.pullbackEmb_norm {lam : ℝ} {m k : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (σ : Fin m ↪ Fin k) {f : (Fin m → ℝ) → ℝ} (c : ChebRep lam m R f) :
    (c.pullbackEmb hR σ).norm = c.norm := by
  classical
  change (∑' ns : Fin k → ℕ, |chebPullbackCoeff σ c.coeff ns| * R ^ (∑ i : Fin k, ns i)) =
      ∑' ms : Fin m → ℕ, |c.coeff ms| * R ^ (∑ i : Fin m, ms i)
  have hts := (chebEmbIdx_injective σ).tsum_eq (f := fun ns : Fin k → ℕ =>
      |chebPullbackCoeff σ c.coeff ns| * R ^ (∑ i : Fin k, ns i))
    (fun ns hns => by
      by_contra hnot
      apply hns
      simp [chebPullbackCoeff, Set.mem_range.not.mp hnot])
  rw [← hts]
  exact tsum_congr fun ms => by dsimp only; rw [chebPullbackCoeff_apply, chebEmbIdx_sum]

/-- **1D Polynomial-Degree Orthogonality:** every polynomial of degree `< m` is orthogonal to
`orthoQHermite lam m` under `qLaw hl`. -/
theorem integral_poly_mul_orthoQHermite_eq_zero_of_natDegree_lt {lam : ℝ} (hl : 0 < lam)
    (m : ℕ) (P : Polynomial ℝ) (hdeg : P.natDegree < m) :
    (∫ x, P.eval x * orthoQHermite lam m x ∂(qLaw hl : Measure ℝ)) = 0 := by
  let q := canonicalHeatQ lam
  have hq0 : 0 < q := Real.exp_pos _
  have hfm : 0 < qFact q m := qFact_pos hq0.le m
  have hsq_pos : 0 < Real.sqrt (qFact q m) := Real.sqrt_pos.mpr hfm
  -- Show `P` is a linear combination of `qHermitePoly q j` for `j < m` by strong induction on `P.natDegree`!
  have hspan : ∀ (d : ℕ) (Q : Polynomial ℝ), Q.natDegree ≤ d → d < m →
      (∫ x, Q.eval x * (qHermitePoly q m).eval x ∂(qLaw hl : Measure ℝ)) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro Q hQd hdm
      by_cases hQ0 : Q = 0
      · subst hQ0; simp
      · -- `qHermitePoly q k` is monic of degree `k`!
        have hmonic : ∀ k : ℕ, (qHermitePoly q k).Monic ∧ (qHermitePoly q k).natDegree = k := by
          intro k
          induction k using Nat.strong_induction_on with
          | h k ihk =>
            match k with
            | 0 => exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
            | 1 => exact ⟨Polynomial.monic_X, Polynomial.natDegree_X⟩
            | j + 2 =>
              have h1 := ihk (j + 1) (by omega)
              have h0 := ihk j (by omega)
              unfold qHermitePoly
              have hdeg1 : (Polynomial.X * qHermitePoly q (j + 1)).natDegree = j + 2 := by
                rw [Polynomial.natDegree_X_mul (h1.1.ne_zero), h1.2]
              have hmon1 : (Polynomial.X * qHermitePoly q (j + 1)).Monic :=
                Polynomial.monic_X.mul h1.1
              have hdeg2 : (Polynomial.C (qInt q (j + 1)) * qHermitePoly q j).natDegree < j + 2 := by
                calc (Polynomial.C (qInt q (j + 1)) * qHermitePoly q j).natDegree
                    ≤ (Polynomial.C (qInt q (j + 1))).natDegree + (qHermitePoly q j).natDegree :=
                      Polynomial.natDegree_mul_le
                  _ = j := by rw [Polynomial.natDegree_C, zero_add, h0.2]
                  _ < j + 2 := by omega
              refine ⟨?_, ?_⟩
              · exact hmon1.sub_of_left (Polynomial.degree_lt_degree (by rw [hdeg1]; exact hdeg2))
              · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hdeg1]
        let k := Q.natDegree
        have hkm : k < m := lt_of_le_of_lt hQd hdm
        let c := Q.leadingCoeff
        let R := Q - Polynomial.C c * qHermitePoly q k
        have hQ_eq : Q = Polynomial.C c * qHermitePoly q k + R := by dsimp only [R]; ring
        have horth_k : (∫ x, (qHermitePoly q k).eval x * (qHermitePoly q m).eval x ∂(qLaw hl : Measure ℝ)) = 0 := by
          have ht := synchronizedTrace_qHermite_orthog (c := 2) (nativeQ q) q rfl k m
          rw [if_neg hkm.ne] at ht
          have htr : synchronizedTrace (nativeQ q) (qHermiteAlg (c := 2) q k * qHermiteAlg (c := 2) q m) =
              ∫ x, (qHermitePoly q k).eval x * (qHermitePoly q m).eval x ∂(qLaw hl : Measure ℝ) := by
            rw [← evalPolyA_qHermitePoly (c := 2) q k, ← evalPolyA_qHermitePoly (c := 2) q m]
            have hmul : evalPolyA (c := 2) (qHermitePoly q k) * evalPolyA (c := 2) (qHermitePoly q m) =
                evalPolyA (c := 2) (qHermitePoly q k * qHermitePoly q m) := by
              unfold evalPolyA; rw [map_mul]
            rw [hmul, synchronizedTrace_evalPolyA_eq_integral hl (nativeQ q) rfl]
            refine integral_congr_ae (Eventually.of_forall fun x => by simp)
          exact htr.symm.trans ht
        have hR_int : (∫ x, R.eval x * (qHermitePoly q m).eval x ∂(qLaw hl : Measure ℝ)) = 0 := by
          by_cases hR0 : R = 0
          · rw [hR0]; simp
          · have hR_lt : R.natDegree < k := by
              have hc0 : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
              have hdeg_lead : (Polynomial.C c * qHermitePoly q k).natDegree = k := by
                rw [Polynomial.natDegree_C_mul hc0, (hmonic k).2]
              have hne_lead : Polynomial.C c * qHermitePoly q k ≠ 0 :=
                mul_ne_zero (Polynomial.C_ne_zero.mpr hc0) (hmonic k).1.ne_zero
              have hdeg_eq : Q.degree = (Polynomial.C c * qHermitePoly q k).degree := by
                rw [Polynomial.degree_eq_natDegree hQ0, Polynomial.degree_eq_natDegree hne_lead, hdeg_lead]
              have hlead_eq : Q.leadingCoeff = (Polynomial.C c * qHermitePoly q k).leadingCoeff := by
                rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, (hmonic k).1.leadingCoeff, mul_one]
              have hlt := Polynomial.degree_sub_lt hdeg_eq hQ0 hlead_eq
              rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hQ0] at hlt
              exact WithBot.coe_lt_coe.mp hlt
            exact ih R.natDegree (lt_of_lt_of_le hR_lt hQd) R le_rfl (lt_trans hR_lt hkm)
        have hsplit : (fun x => Q.eval x * (qHermitePoly q m).eval x) =
            fun x => c * ((qHermitePoly q k).eval x * (qHermitePoly q m).eval x) +
              R.eval x * (qHermitePoly q m).eval x := by
          funext x; rw [hQ_eq]; simp; ring
        have hint_k : Integrable (fun x => c * ((qHermitePoly q k).eval x * (qHermitePoly q m).eval x))
            (qLaw hl : Measure ℝ) :=
          qLaw_integrable_of_continuousOn hl
            (continuous_const.mul ((Polynomial.continuous _).mul (Polynomial.continuous _))).continuousOn
        have hint_R : Integrable (fun x => R.eval x * (qHermitePoly q m).eval x) (qLaw hl : Measure ℝ) :=
          qLaw_integrable_of_continuousOn hl
            ((Polynomial.continuous _).mul (Polynomial.continuous _)).continuousOn
        rw [hsplit, integral_add hint_k hint_R, integral_const_mul, horth_k, hR_int, mul_zero, add_zero]
  have hzero : (∫ x, P.eval x * (qHermitePoly q m).eval x ∂(qLaw hl : Measure ℝ)) = 0 :=
    hspan P.natDegree P le_rfl hdeg
  have hrel : (∫ x, P.eval x * (qHermitePoly q m).eval x ∂(qLaw hl : Measure ℝ)) =
      Real.sqrt (qFact q m) * ∫ x, P.eval x * orthoQHermite lam m x ∂(qLaw hl : Measure ℝ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [qLaw_ae_mem_Icc hl] with x hx
    rw [qHermitePoly_eval_eq_ortho hl m hx]; ring
  rw [hrel] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hsq_pos.ne'

/-- **1D Chebyshev-vs-`q`-Hermite Orthogonality:** `∫ T_n(x/a) e_m(x) dμ_q(x) = 0` for `n < m`. -/
theorem integral_chebT_mul_orthoQHermite_eq_zero_of_lt {lam : ℝ} (hl : 0 < lam)
    {n m : ℕ} (hnm : n < m) :
    (∫ x, (T ℝ (n : ℤ)).eval (x / bohrRawRadius lam) * orthoQHermite lam m x
      ∂(qLaw hl : Measure ℝ)) = 0 := by
  let a := bohrRawRadius lam
  let P : Polynomial ℝ := (T ℝ (n : ℤ)).comp (Polynomial.C a⁻¹ * Polynomial.X)
  have hP_eval : ∀ x : ℝ, P.eval x = (T ℝ (n : ℤ)).eval (x / a) := fun x => by
    simp [P, div_eq_inv_mul]
  have hP_deg : P.natDegree < m := by
    have hT_deg : ∀ r : ℕ, (T ℝ (r : ℤ)).natDegree ≤ r := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ihr =>
        match r with
        | 0 => simp [Polynomial.Chebyshev.T_zero]
        | 1 => simp [Polynomial.Chebyshev.T_one]
        | j + 2 =>
          have h1 := ihr (j + 1) (by omega)
          have h0 := ihr j (by omega)
          have hrec : T ℝ ((j + 2 : ℕ) : ℤ) = 2 * Polynomial.X * T ℝ ((j + 1 : ℕ) : ℤ) - T ℝ (j : ℤ) := by
            simp [Nat.cast_add, Nat.cast_one, Polynomial.Chebyshev.T_add_two]
          rw [hrec]
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (h0.trans (by omega)))
          calc (2 * Polynomial.X * T ℝ ((j + 1 : ℕ) : ℤ)).natDegree
              ≤ (2 * Polynomial.X).natDegree + (T ℝ ((j + 1 : ℕ) : ℤ)).natDegree := Polynomial.natDegree_mul_le
            _ ≤ 1 + (j + 1) := by
                have h2x : (2 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
                  calc (2 * Polynomial.X : Polynomial ℝ).natDegree
                      ≤ (2 : Polynomial ℝ).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
                    _ ≤ 0 + 1 := by simp
                    _ = 1 := zero_add 1
                exact Nat.add_le_add h2x h1
            _ = j + 2 := by omega
    have hX_deg : (Polynomial.C a⁻¹ * Polynomial.X).natDegree ≤ 1 := by
      calc (Polynomial.C a⁻¹ * Polynomial.X).natDegree
          ≤ (Polynomial.C a⁻¹).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + 1 := by simp
        _ = 1 := zero_add 1
    calc P.natDegree
        ≤ (T ℝ (n : ℤ)).natDegree * (Polynomial.C a⁻¹ * Polynomial.X).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ n * 1 := Nat.mul_le_mul (hT_deg n) hX_deg
      _ = n := mul_one n
      _ < m := hnm
  refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans
    (integral_poly_mul_orthoQHermite_eq_zero_of_natDegree_lt hl m P hP_deg)
  rw [hP_eval]

/-- **1D Chebyshev-vs-`q`-Hermite Uniform Bound:** `|∫ T_n(x/a) e_m(x) dμ_q(x)| ≤ 1` for all `n, m`. -/
theorem abs_integral_chebT_mul_orthoQHermite_le_one {lam : ℝ} (hl : 0 < lam) (n m : ℕ) :
    |∫ x, (T ℝ (n : ℤ)).eval (x / bohrRawRadius lam) * orthoQHermite lam m x
      ∂(qLaw hl : Measure ℝ)| ≤ 1 := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hcont1 : Continuous (fun x => (T ℝ (n : ℤ)).eval (x / bohrRawRadius lam) * orthoQHermite lam m x) :=
    ((Polynomial.continuous _).comp (continuous_id.div_const _)).mul (orthoQHermite_continuous lam m)
  have hcont2 : Continuous (fun x => ((orthoQHermite lam m x) ^ 2 + 1) / 2) :=
    (((orthoQHermite_continuous lam m).pow 2).add continuous_const).div_const 2
  have hint1 : Integrable (fun x => |(T ℝ (n : ℤ)).eval (x / bohrRawRadius lam) * orthoQHermite lam m x|)
      (qLaw hl : Measure ℝ) :=
    qLaw_integrable_of_continuousOn hl hcont1.abs.continuousOn
  have hint2 : Integrable (fun x => ((orthoQHermite lam m x) ^ 2 + 1) / 2) (qLaw hl : Measure ℝ) :=
    qLaw_integrable_of_continuousOn hl hcont2.continuousOn
  have hprob : (qLaw hl : Measure ℝ).real Set.univ = 1 := by
    haveI : IsProbabilityMeasure (qLaw hl : Measure ℝ) := inferInstance
    simp
  have hint2_eq : (∫ x, ((orthoQHermite lam m x) ^ 2 + 1) / 2 ∂(qLaw hl : Measure ℝ)) = 1 := by
    have hsplit : (fun x => ((orthoQHermite lam m x) ^ 2 + 1) / 2) =
        fun x => (2 : ℝ)⁻¹ * (orthoQHermite lam m x * orthoQHermite lam m x) + (2 : ℝ)⁻¹ := by
      funext x; ring
    have hint_sq : Integrable (fun x => (2 : ℝ)⁻¹ * (orthoQHermite lam m x * orthoQHermite lam m x))
        (qLaw hl : Measure ℝ) :=
      qLaw_integrable_of_continuousOn hl
        (continuous_const.mul ((orthoQHermite_continuous lam m).mul (orthoQHermite_continuous lam m))).continuousOn
    rw [hsplit, integral_add hint_sq (integrable_const _), integral_const_mul,
      orthoQHermite_orthog hl m m, if_pos rfl, integral_const, hprob]
    norm_num
  calc |∫ x, (T ℝ (n : ℤ)).eval (x / bohrRawRadius lam) * orthoQHermite lam m x ∂(qLaw hl : Measure ℝ)|
      ≤ ∫ x, |(T ℝ (n : ℤ)).eval (x / bohrRawRadius lam) * orthoQHermite lam m x| ∂(qLaw hl : Measure ℝ) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, ((orthoQHermite lam m x) ^ 2 + 1) / 2 ∂(qLaw hl : Measure ℝ) := by
        refine integral_mono_ae hint1 hint2 ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with x hx
        have hT : |(T ℝ (n : ℤ)).eval (x / bohrRawRadius lam)| ≤ 1 :=
          abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hx)
        rw [abs_mul]
        calc |(T ℝ (n : ℤ)).eval (x / bohrRawRadius lam)| * |orthoQHermite lam m x|
            ≤ 1 * |orthoQHermite lam m x| := mul_le_mul_of_nonneg_right hT (abs_nonneg _)
          _ = |orthoQHermite lam m x| := one_mul _
          _ ≤ ((orthoQHermite lam m x) ^ 2 + 1) / 2 := by
              nlinarith [sq_abs (orthoQHermite lam m x), sq_nonneg (|orthoQHermite lam m x| - 1)]
    _ = 1 := hint2_eq

/-- **Master Exponential `q`-Hermite Decay Theorem:** every function `f` admitting a weighted `ℓ¹`
Chebyshev representation `c : ChebRep lam k R f` (`1 ≤ R`) has exponentially decaying `q`-Hermite
tensor inner products:
`|∫ xs, f xs * (∏_i e_{m_i}(xs i)) dμ^k| ≤ c.norm · R⁻¹ ^ (∑ m_i)`. -/
theorem ChebRep.orthoQHermite_inner_le {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f) (ms : Fin k → ℕ) :
    |∫ xs : Fin k → ℝ, f xs * (∏ i : Fin k, orthoQHermite lam (ms i) (xs i))
      ∂(Measure.pi fun _ : Fin k => (qLaw hl : Measure ℝ))| ≤
      c.norm * R⁻¹ ^ (∑ i : Fin k, ms i) := by
  let μ := (qLaw hl : Measure ℝ)
  let μk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => μ
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : IsProbabilityMeasure μk := inferInstance
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hae_pi : ∀ᵐ xs ∂μk, ∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
    rw [ae_all_iff]
    intro i
    have hmp : MeasurePreserving (Function.eval i) μk μ := measurePreserving_eval (fun _ : Fin k => μ) i
    exact hmp.quasiMeasurePreserving.ae (qLaw_ae_mem_Icc hl)
  let Φ (ns : Fin k → ℕ) (xs : Fin k → ℝ) : ℝ :=
    c.coeff ns * (∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam)) *
      (∏ i : Fin k, orthoQHermite lam (ms i) (xs i))
  have hprod_bound : ∀ ns : Fin k → ℕ,
      (∫⁻ xs, ‖Φ ns xs‖ₑ ∂μk) ≤
        ENNReal.ofReal (|c.coeff ns| * R ^ (∑ i : Fin k, ns i) *
          ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1))) := by
    intro ns
    have hbound_ae : ∀ᵐ xs ∂μk,
        ‖Φ ns xs‖ ≤ |c.coeff ns| * R ^ (∑ i : Fin k, ns i) *
          ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1)) := by
      filter_upwards [hae_pi] with xs hxs
      dsimp only [Φ]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
      have hT : (∏ i : Fin k, |(T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam)|) ≤ 1 :=
        Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
          abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs i)
      have hE : (∏ i : Fin k, |orthoQHermite lam (ms i) (xs i)|) ≤
          (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1) := by
        calc ∏ i : Fin k, |orthoQHermite lam (ms i) (xs i)|
            ≤ ∏ i : Fin k, (qHermiteConst lam * ((ms i : ℝ) + 1)) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => orthoQHermite_abs_le hl (ms i) (hxs i)
          _ = (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      have h1 : |c.coeff ns| * (∏ i : Fin k, |(T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam)|) ≤
          |c.coeff ns| * R ^ (∑ i : Fin k, ns i) := by
        calc |c.coeff ns| * (∏ i : Fin k, |(T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam)|)
            ≤ |c.coeff ns| * 1 := mul_le_mul_of_nonneg_left hT (abs_nonneg _)
          _ ≤ |c.coeff ns| * R ^ (∑ i : Fin k, ns i) :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ hR) (abs_nonneg _)
      exact mul_le_mul h1 hE (Finset.prod_nonneg fun _ _ => abs_nonneg _) (mul_nonneg (abs_nonneg _) (pow_nonneg hR0.le _))
    calc ∫⁻ xs, ‖Φ ns xs‖ₑ ∂μk
        ≤ ∫⁻ _xs, ENNReal.ofReal (|c.coeff ns| * R ^ (∑ i : Fin k, ns i) *
            ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1))) ∂μk := by
          refine lintegral_mono_ae ?_
          filter_upwards [hbound_ae] with xs hxs
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hxs)
      _ = ENNReal.ofReal (|c.coeff ns| * R ^ (∑ i : Fin k, ns i) *
            ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1))) := by
          simp
  have hΦ_meas : ∀ ns : Fin k → ℕ, AEStronglyMeasurable (Φ ns) μk := fun ns => by
    have hcont : Continuous (Φ ns) := by
      dsimp only [Φ]
      refine (continuous_const.mul (continuous_finset_prod _ fun i _ =>
        (Polynomial.continuous _).comp ((continuous_apply i).div_const _))).mul
        (continuous_finset_prod _ fun i _ => (orthoQHermite_continuous lam (ms i)).comp (continuous_apply i))
    exact hcont.aestronglyMeasurable
  have htsum_lint : (∑' ns : Fin k → ℕ, ∫⁻ xs, ‖Φ ns xs‖ₑ ∂μk) ≠ ⊤ := by
    have hqC_nn : 0 ≤ qHermiteConst lam := (qHermiteConst_pos hl).le
    have hC_nn : 0 ≤ (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1) := by positivity
    have hsum_r : Summable (fun ns : Fin k → ℕ =>
        |c.coeff ns| * R ^ (∑ i : Fin k, ns i) *
          ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1))) :=
      c.summable_weighted.mul_right _
    have hle : (∑' ns : Fin k → ℕ, ∫⁻ xs, ‖Φ ns xs‖ₑ ∂μk) ≤
        ENNReal.ofReal (∑' ns : Fin k → ℕ, |c.coeff ns| * R ^ (∑ i : Fin k, ns i) *
          ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1))) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hR0.le _)) hC_nn) hsum_r]
      exact ENNReal.tsum_le_tsum hprod_bound
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hint_eq : (∫ xs : Fin k → ℝ, f xs * (∏ i : Fin k, orthoQHermite lam (ms i) (xs i)) ∂μk) =
      ∑' ns : Fin k → ℕ, ∫ xs : Fin k → ℝ, Φ ns xs ∂μk := by
    have hae_eq : (fun xs : Fin k → ℝ => f xs * (∏ i : Fin k, orthoQHermite lam (ms i) (xs i))) =ᵐ[μk]
        fun xs => ∑' ns : Fin k → ℕ, Φ ns xs := by
      filter_upwards [hae_pi] with xs hxs
      rw [c.eq_eval xs hxs, ← tsum_mul_right]
    rw [integral_congr_ae hae_eq, integral_tsum hΦ_meas htsum_lint]
  have hΦ_eval : ∀ ns : Fin k → ℕ,
      (∫ xs : Fin k → ℝ, Φ ns xs ∂μk) =
        c.coeff ns * ∏ i : Fin k,
          ∫ x : ℝ, (T ℝ (ns i : ℤ)).eval (x / bohrRawRadius lam) * orthoQHermite lam (ms i) x ∂μ := by
    intro ns
    have hrew : Φ ns = fun xs : Fin k → ℝ =>
        c.coeff ns * ∏ i : Fin k,
          ((T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam) * orthoQHermite lam (ms i) (xs i)) := by
      funext xs; dsimp only [Φ]; rw [Finset.prod_mul_distrib, mul_assoc]
    rw [hrew, integral_const_mul]
    congr 1
    dsimp only [μk]
    exact MeasureTheory.integral_fintype_prod_eq_prod
      (fun i x => (T ℝ (ns i : ℤ)).eval (x / bohrRawRadius lam) * orthoQHermite lam (ms i) x)
  have hterm_le : ∀ ns : Fin k → ℕ,
      |∫ xs : Fin k → ℝ, Φ ns xs ∂μk| ≤
        |c.coeff ns| * R ^ (∑ i : Fin k, ns i) * R⁻¹ ^ (∑ i : Fin k, ms i) := by
    intro ns
    rw [hΦ_eval ns, abs_mul, Finset.abs_prod]
    by_cases hle : ∀ i : Fin k, ms i ≤ ns i
    · have hprod1 : (∏ i : Fin k,
          |∫ x : ℝ, (T ℝ (ns i : ℤ)).eval (x / bohrRawRadius lam) * orthoQHermite lam (ms i) x ∂μ|) ≤ 1 :=
        Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
          abs_integral_chebT_mul_orthoQHermite_le_one hl (ns i) (ms i)
      have hsum_le : ∑ i : Fin k, ms i ≤ ∑ i : Fin k, ns i :=
        Finset.sum_le_sum fun i _ => hle i
      have hR_ge : 1 ≤ R ^ (∑ i : Fin k, ns i) * R⁻¹ ^ (∑ i : Fin k, ms i) := by
        have h1 : R ^ (∑ i : Fin k, ms i) ≤ R ^ (∑ i : Fin k, ns i) := pow_le_pow_right₀ hR hsum_le
        have h2 : R ^ (∑ i : Fin k, ms i) * R⁻¹ ^ (∑ i : Fin k, ms i) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hR0.ne', one_pow]
        calc (1 : ℝ) = R ^ (∑ i : Fin k, ms i) * R⁻¹ ^ (∑ i : Fin k, ms i) := h2.symm
          _ ≤ R ^ (∑ i : Fin k, ns i) * R⁻¹ ^ (∑ i : Fin k, ms i) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
      calc _ ≤ |c.coeff ns| * 1 := mul_le_mul_of_nonneg_left hprod1 (abs_nonneg _)
        _ ≤ |c.coeff ns| * (R ^ (∑ i : Fin k, ns i) * R⁻¹ ^ (∑ i : Fin k, ms i)) :=
            mul_le_mul_of_nonneg_left hR_ge (abs_nonneg _)
        _ = |c.coeff ns| * R ^ (∑ i : Fin k, ns i) * R⁻¹ ^ (∑ i : Fin k, ms i) := by ring
    · push_neg at hle
      obtain ⟨i₀, hi₀⟩ := hle
      have hz : (∏ i : Fin k,
          |∫ x : ℝ, (T ℝ (ns i : ℤ)).eval (x / bohrRawRadius lam) * orthoQHermite lam (ms i) x ∂μ|) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by
          rw [integral_chebT_mul_orthoQHermite_eq_zero_of_lt hl hi₀, abs_zero])
      rw [hz, mul_zero]
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hR0.le _)) (by positivity)
  have hmaj : Summable (fun ns : Fin k → ℕ =>
      |c.coeff ns| * R ^ (∑ i : Fin k, ns i) * R⁻¹ ^ (∑ i : Fin k, ms i)) :=
    c.summable_weighted.mul_right _
  have hsum_Φ : Summable (fun ns : Fin k → ℕ => |∫ xs : Fin k → ℝ, Φ ns xs ∂μk|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le hmaj
  rw [hint_eq]
  calc |∑' ns : Fin k → ℕ, ∫ xs : Fin k → ℝ, Φ ns xs ∂μk|
      ≤ ∑' ns : Fin k → ℕ, |∫ xs : Fin k → ℝ, Φ ns xs ∂μk| := abs_tsum_le_tsum_abs hsum_Φ
    _ ≤ ∑' ns : Fin k → ℕ, |c.coeff ns| * R ^ (∑ i : Fin k, ns i) * R⁻¹ ^ (∑ i : Fin k, ms i) :=
        hsum_Φ.tsum_le_tsum hterm_le hmaj
    _ = c.norm * R⁻¹ ^ (∑ i : Fin k, ms i) := tsum_mul_right

/-- **Coordinatewise Lipschitz bound from `ChebRep` for `R > 1`:**
using the elementary bound `n^2 · R^{-n} ≤ 1 + 4 / (R - 1)^2` for every `n : ℕ` when `R > 1`,
every `ChebRep lam k R f` is Lipschitz on `[-a, a]^k`! -/
theorem nat_sq_div_pow_le {R : ℝ} (hR : 1 < R) (n : ℕ) :
    ((n : ℝ) ^ 2) * R⁻¹ ^ n ≤ 1 + 4 / (R - 1) ^ 2 := by
  have hR0 : 0 < R := lt_trans zero_lt_one hR
  have hδ : 0 < R - 1 := sub_pos.mpr hR
  match n with
  | 0 => simp; positivity
  | 1 =>
    have hinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR.le
    have h4 : 0 ≤ 4 / (R - 1) ^ 2 := by positivity
    simpa using add_le_add hinv h4
  | k + 2 =>
    have hstep : ∀ j : ℕ, (1 : ℝ) + (j : ℝ) * (R - 1) +
        ((j : ℝ) * ((j : ℝ) - 1) / 2) * (R - 1) ^ 2 ≤ R ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ r ihr =>
        have hR_eq : R = 1 + (R - 1) := by ring
        have hnn : 0 ≤ (r : ℝ) * ((r : ℝ) - 1) := by
          cases r with
          | zero => simp
          | succ r' =>
            have hr' : (0 : ℝ) ≤ (r' : ℝ) := Nat.cast_nonneg r'
            have : (((r' + 1 : ℕ) : ℝ) * (((r' + 1 : ℕ) : ℝ) - 1)) = ((r' : ℝ) + 1) * (r' : ℝ) := by
              push_cast; ring
            rw [this]; positivity
        have hdiff_nn : 0 ≤ ((r : ℝ) * ((r : ℝ) - 1) / 2) * (R - 1) ^ 3 :=
          mul_nonneg (div_nonneg hnn (by norm_num)) (pow_nonneg hδ.le 3)
        have hid : (1 + (r : ℝ) * (R - 1) + ((r : ℝ) * ((r : ℝ) - 1) / 2) * (R - 1) ^ 2) * (1 + (R - 1)) -
            ((1 : ℝ) + (((r : ℝ) + 1) * (R - 1)) +
              (((r : ℝ) + 1) * (((r : ℝ) + 1) - 1) / 2) * (R - 1) ^ 2) =
            ((r : ℝ) * ((r : ℝ) - 1) / 2) * (R - 1) ^ 3 := by ring
        calc (1 : ℝ) + ((r + 1 : ℕ) : ℝ) * (R - 1) +
              (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 1) / 2) * (R - 1) ^ 2
            ≤ (1 + (r : ℝ) * (R - 1) + ((r : ℝ) * ((r : ℝ) - 1) / 2) * (R - 1) ^ 2) * (1 + (R - 1)) := by
              push_cast; linarith
          _ ≤ R ^ r * R := by rw [← hR_eq]; exact mul_le_mul_of_nonneg_right ihr hR0.le
          _ = R ^ (r + 1) := (pow_succ R r).symm
    have hbin : (1 : ℝ) + ((k + 2 : ℕ) : ℝ) * (R - 1) +
        ((k + 2 : ℕ) * (k + 1 : ℕ) / 2 : ℝ) * (R - 1) ^ 2 ≤ R ^ (k + 2) := by
      have hs := hstep (k + 2)
      have heq : (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) / 2) =
          ((k + 2 : ℕ) * (k + 1 : ℕ) / 2 : ℝ) := by push_cast; ring
      rwa [heq] at hs
    have hquad : (((k + 2 : ℕ) : ℝ) ^ 2) / 4 ≤ ((k + 2 : ℕ) * (k + 1 : ℕ) / 2 : ℝ) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hsq : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg (k : ℝ)
      push_cast; linarith
    have hprod_le : (((k + 2 : ℕ) : ℝ) ^ 2 / 4) * (R - 1) ^ 2 ≤
        ((k + 2 : ℕ) * (k + 1 : ℕ) / 2 : ℝ) * (R - 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hquad (sq_nonneg _)
    have hlin_nn : 0 ≤ (1 : ℝ) + ((k + 2 : ℕ) : ℝ) * (R - 1) := by positivity
    have h1 : (((k + 2 : ℕ) : ℝ) ^ 2) * (R - 1) ^ 2 / 4 ≤ R ^ (k + 2) := by linarith
    have hRn_pos : 0 < R ^ (k + 2) := pow_pos hR0 (k + 2)
    have h4le : (((k + 2 : ℕ) : ℝ) ^ 2) * R⁻¹ ^ (k + 2) ≤ 4 / (R - 1) ^ 2 := by
      rw [inv_pow, mul_inv_le_iff₀ hRn_pos, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδ)]
      linarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4)]
    linarith

theorem ChebRep.lipschitz {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R : ℝ} (hR : 1 < R)
    {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f)
    {xs ys : Fin k → ℝ}
    (hxs : ∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hys : ∀ i : Fin k, ys i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    |f xs - f ys| ≤
      ((1 + 4 / (R - 1) ^ 2) / bohrRawRadius lam) * c.norm * ∑ i : Fin k, |xs i - ys i| := by
  let a := bohrRawRadius lam
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  have hR1 : 1 ≤ R := hR.le
  have hR0 : 0 < R := lt_trans zero_lt_one hR
  have hδ : 0 < R - 1 := sub_pos.mpr hR
  have hT_lip : ∀ (n : ℕ) (i : Fin k),
      |(T ℝ (n : ℤ)).eval (xs i / a) - (T ℝ (n : ℤ)).eval (ys i / a)| ≤
        ((n : ℝ) ^ 2 / a) * |xs i - ys i| := by
    intro n i
    have hxi : -1 ≤ xs i / a ∧ xs i / a ≤ 1 := abs_le.mp (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs i)
    have hyi : -1 ≤ ys i / a ∧ ys i / a ≤ 1 := abs_le.mp (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hys i)
    have hcx : Real.cos (Real.arccos (xs i / a)) = xs i / a := Real.cos_arccos hxi.1 hxi.2
    have hcy : Real.cos (Real.arccos (ys i / a)) = ys i / a := Real.cos_arccos hyi.1 hyi.2
    rw [← hcx, ← hcy, T_real_cos, T_real_cos]
    have hdiff := abs_cos_int_mul_sub_le (n : ℤ) (Real.arccos (xs i / a)) (Real.arccos (ys i / a))
    rw [hcx, hcy, ← sub_div, abs_div, abs_of_pos ha] at hdiff
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hdiff
  have hprod_diff : ∀ ns : Fin k → ℕ,
      |(∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / a)) -
        (∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (ys i / a))| ≤
      ((1 + 4 / (R - 1) ^ 2) / a) * R ^ (∑ i : Fin k, ns i) * ∑ i : Fin k, |xs i - ys i| := by
    intro ns
    have htele : ∀ (S : Finset (Fin k)),
        |(∏ i ∈ S, (T ℝ (ns i : ℤ)).eval (xs i / a)) - (∏ i ∈ S, (T ℝ (ns i : ℤ)).eval (ys i / a))| ≤
        ∑ j ∈ S, |(T ℝ (ns j : ℤ)).eval (xs j / a) - (T ℝ (ns j : ℤ)).eval (ys j / a)| := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert r S' hr ih =>
        rw [Finset.prod_insert hr, Finset.prod_insert hr, Finset.sum_insert hr]
        have hsplit : (T ℝ (ns r : ℤ)).eval (xs r / a) * (∏ i ∈ S', (T ℝ (ns i : ℤ)).eval (xs i / a)) -
            (T ℝ (ns r : ℤ)).eval (ys r / a) * (∏ i ∈ S', (T ℝ (ns i : ℤ)).eval (ys i / a)) =
            ((T ℝ (ns r : ℤ)).eval (xs r / a) - (T ℝ (ns r : ℤ)).eval (ys r / a)) *
              (∏ i ∈ S', (T ℝ (ns i : ℤ)).eval (xs i / a)) +
            (T ℝ (ns r : ℤ)).eval (ys r / a) *
              ((∏ i ∈ S', (T ℝ (ns i : ℤ)).eval (xs i / a)) - (∏ i ∈ S', (T ℝ (ns i : ℤ)).eval (ys i / a))) := by
          ring
        rw [hsplit]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, Finset.abs_prod]
          exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
            abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs i))
        · rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (abs_eval_T_real_le_one _
            (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hys r))).trans ih
    refine (htele Finset.univ).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := hT_lip (ns j) j
    have h2 := nat_sq_div_pow_le hR (ns j)
    have hpow_j : R ^ (ns j) ≤ R ^ (∑ i : Fin k, ns i) :=
      pow_le_pow_right₀ hR1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    have hsq_le : ((ns j : ℝ) ^ 2) ≤ (1 + 4 / (R - 1) ^ 2) * R ^ (∑ i : Fin k, ns i) := by
      have hpos_j : 0 < R ^ (ns j) := pow_pos hR0 (ns j)
      have h3 : ((ns j : ℝ) ^ 2) ≤ (1 + 4 / (R - 1) ^ 2) * R ^ (ns j) := by
        rwa [inv_pow, mul_inv_le_iff₀ hpos_j] at h2
      exact h3.trans (mul_le_mul_of_nonneg_left hpow_j (by positivity))
    calc |(T ℝ (ns j : ℤ)).eval (xs j / a) - (T ℝ (ns j : ℤ)).eval (ys j / a)|
        ≤ ((ns j : ℝ) ^ 2 / a) * |xs j - ys j| := h1
      _ ≤ (((1 + 4 / (R - 1) ^ 2) * R ^ (∑ i : Fin k, ns i)) / a) * |xs j - ys j| := by gcongr
      _ = ((1 + 4 / (R - 1) ^ 2) / a) * R ^ (∑ i : Fin k, ns i) * |xs j - ys j| := by ring
  have hsub_sum : Summable (fun ns : Fin k → ℕ =>
      c.coeff ns * ((∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / a)) -
        (∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (ys i / a)))) :=
    ((c.summable_eval hl hR1 hxs).sub (c.summable_eval hl hR1 hys)).congr fun ns => by ring
  have hmaj : Summable (fun ns : Fin k → ℕ =>
      ((1 + 4 / (R - 1) ^ 2) / a) * (∑ i : Fin k, |xs i - ys i|) *
        (|c.coeff ns| * R ^ (∑ i : Fin k, ns i))) :=
    c.summable_weighted.mul_left _
  rw [c.eq_eval xs hxs, c.eq_eval ys hys,
    ← (c.summable_eval hl hR1 hxs).tsum_sub (c.summable_eval hl hR1 hys)]
  have hrew_sub : (∑' ns : Fin k → ℕ,
      (c.coeff ns * (∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / a)) -
       c.coeff ns * (∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (ys i / a)))) =
      ∑' ns : Fin k → ℕ, c.coeff ns * ((∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / a)) -
        (∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (ys i / a))) :=
    tsum_congr fun ns => by ring
  rw [hrew_sub]
  calc |∑' ns : Fin k → ℕ, c.coeff ns * ((∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / a)) -
          (∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (ys i / a)))|
      ≤ ∑' ns : Fin k → ℕ, |c.coeff ns * ((∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / a)) -
          (∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (ys i / a)))| := abs_tsum_le_tsum_abs hsub_sum.abs
    _ ≤ ∑' ns : Fin k → ℕ, ((1 + 4 / (R - 1) ^ 2) / a) * (∑ i : Fin k, |xs i - ys i|) *
          (|c.coeff ns| * R ^ (∑ i : Fin k, ns i)) := by
        refine hsub_sum.abs.tsum_le_tsum (fun ns => ?_) hmaj
        rw [abs_mul]
        calc |c.coeff ns| * |(∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / a)) -
              (∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (ys i / a))|
            ≤ |c.coeff ns| * (((1 + 4 / (R - 1) ^ 2) / a) * R ^ (∑ i : Fin k, ns i) *
                ∑ i : Fin k, |xs i - ys i|) :=
              mul_le_mul_of_nonneg_left (hprod_diff ns) (abs_nonneg _)
          _ = ((1 + 4 / (R - 1) ^ 2) / a) * (∑ i : Fin k, |xs i - ys i|) *
                (|c.coeff ns| * R ^ (∑ i : Fin k, ns i)) := by ring
    _ = ((1 + 4 / (R - 1) ^ 2) / a) * c.norm * ∑ i : Fin k, |xs i - ys i| := by
        rw [tsum_mul_left]; unfold ChebRep.norm; ring

/-! #### Native Square-Root Kernels `G = K^{1/2}` and `Hker = K^{-1/2}` in `ChebRep` -/

/-- The native square-root Mehler kernel `G(x, y) = √(K(x, y))`. -/
def nativeGKernel (lam x y : ℝ) : ℝ :=
  Real.sqrt (bohrMehlerKernel lam x y)

/-- The native reciprocal square-root Mehler kernel `Hker(x, y) = 1 / √(K(x, y))`. -/
def nativeHkerKernel (lam x y : ℝ) : ℝ :=
  (Real.sqrt (bohrMehlerKernel lam x y))⁻¹

theorem nativeGKernel_pos {lam x y : ℝ} (hl : 0 < lam)
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    0 < nativeGKernel lam x y := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hx1 : |x / bohrRawRadius lam| ≤ 1 := by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hx
  have hy1 : |y / bohrRawRadius lam| ≤ 1 := by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hy
  exact Real.sqrt_pos.mpr (bohr_mehler_kernel_pos hl hx1 hy1)

theorem nativeHkerKernel_pos {lam x y : ℝ} (hl : 0 < lam)
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    0 < nativeHkerKernel lam x y :=
  inv_pos.mpr (nativeGKernel_pos hl hx hy)

theorem nativeGKernel_symm (lam x y : ℝ) : nativeGKernel lam x y = nativeGKernel lam y x := by
  unfold nativeGKernel bohrMehlerKernel bohrMehlerDenomFactor
  dsimp only
  congr 1; congr 1; congr 1; funext j; ring

theorem nativeHkerKernel_symm (lam x y : ℝ) : nativeHkerKernel lam x y = nativeHkerKernel lam y x := by
  unfold nativeHkerKernel; rw [show Real.sqrt (bohrMehlerKernel lam x y) = nativeGKernel lam x y from rfl,
    show Real.sqrt (bohrMehlerKernel lam y x) = nativeGKernel lam y x from rfl, nativeGKernel_symm]

theorem nativeGKernel_mul_nativeHkerKernel {lam x y : ℝ} (hl : 0 < lam)
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    nativeGKernel lam x y * nativeHkerKernel lam x y = 1 :=
  mul_inv_cancel₀ (nativeGKernel_pos hl hx hy).ne'

theorem nativeHkerKernel_sq_mul_bohrMehlerKernel {lam x y : ℝ} (hl : 0 < lam)
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    (nativeHkerKernel lam x y) ^ 2 * bohrMehlerKernel lam x y = 1 := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hx1 : |x / bohrRawRadius lam| ≤ 1 := by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hx
  have hy1 : |y / bohrRawRadius lam| ≤ 1 := by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hy
  have hKpos : 0 < bohrMehlerKernel lam x y := bohr_mehler_kernel_pos hl hx1 hy1
  unfold nativeHkerKernel
  rw [inv_pow, Real.sq_sqrt hKpos.le, inv_mul_cancel₀ hKpos.ne']

/-- Weighted `ℓ¹` Chebyshev representation of `(1/2) * log (K(x, y) / K(0, 0))` at radius `chebR lam`. -/
private def halfLogMehlerC0 (lam : ℝ) : ℝ :=
  -(∑' m : ℕ, bohrMehlerLogCoeff lam m *
    ((T ℝ ((m : ℤ) + 1)).eval 0 * (T ℝ ((m : ℤ) + 1)).eval 0))

private def halfLogMehlerCoeff (lam : ℝ) (ns : Fin 2 → ℕ) : ℝ :=
  if ns = 0 then halfLogMehlerC0 lam
  else if ns 0 = ns 1 ∧ 0 < ns 0 then bohrMehlerLogCoeff lam (ns 0 - 1)
  else 0

private theorem halfLogMehlerCoeff_summable_weighted {lam : ℝ} (hl : 0 < lam) :
    Summable (fun ns : Fin 2 → ℕ => |halfLogMehlerCoeff lam ns| * (chebR lam) ^ (∑ i : Fin 2, ns i)) := by
  let q := canonicalHeatQ lam
  let R := chebR lam
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have hR1 : 1 < R := chebR_gt_one hl
  have hqR : q ^ 2 * R ^ 2 < 1 := q_sq_mul_chebR_sq_lt_one hl
  have hc_nn : ∀ m : ℕ, 0 ≤ bohrMehlerLogCoeff lam m := fun m => by
    unfold bohrMehlerLogCoeff
    have hden : 0 < 1 - q ^ (m + 1) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m))
    positivity
  have hlog_R_sum : Summable (fun m : ℕ => bohrMehlerLogCoeff lam m * R ^ (2 * (m + 1))) := by
    have hgeom : Summable (fun m : ℕ => (2 / (1 - q)) * (q ^ 2 * R ^ 2) ^ (m + 1)) :=
      ((summable_geometric_of_lt_one (by positivity) hqR).comp_injective Nat.succ_injective).mul_left _
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (hc_nn m) (by positivity)) (fun m => ?_) hgeom
    unfold bohrMehlerLogCoeff
    have h1mq : 0 < 1 - q := sub_pos.mpr hq1
    have hden_ge : 1 - q ≤ 1 - q ^ (m + 1) := by
      have : q ^ (m + 1) ≤ q := by rw [pow_succ']; exact mul_le_of_le_one_right hq0.le (pow_le_one₀ hq0.le hq1.le)
      linarith
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hden_le : 1 - q ≤ ((m : ℝ) + 1) * (1 - q ^ (m + 1)) := by
      calc 1 - q = 1 * (1 - q) := (one_mul _).symm
        _ ≤ ((m : ℝ) + 1) * (1 - q ^ (m + 1)) := mul_le_mul hm1 hden_ge h1mq.le (by positivity)
    have hdiv : 2 * (q ^ 2) ^ (m + 1) / (((m : ℝ) + 1) * (1 - q ^ (m + 1))) ≤
        (2 / (1 - q)) * (q ^ 2) ^ (m + 1) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) h1mq hden_le
    calc 2 * (q ^ 2) ^ (m + 1) / (((m : ℝ) + 1) * (1 - q ^ (m + 1))) * R ^ (2 * (m + 1))
        ≤ (2 / (1 - q)) * (q ^ 2) ^ (m + 1) * R ^ (2 * (m + 1)) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (2 / (1 - q)) * (q ^ 2 * R ^ 2) ^ (m + 1) := by
          rw [pow_mul, mul_pow]; ring
  let eDiag : ℕ ↪ (Fin 2 → ℕ) :=
    ⟨fun m => ![m + 1, m + 1], fun m₁ m₂ h => by
      have := congrFun h 0; simp at this; exact this⟩
  have hdiag_sum : Summable (fun ns : Fin 2 → ℕ =>
      if ns 0 = ns 1 ∧ 0 < ns 0 then bohrMehlerLogCoeff lam (ns 0 - 1) * R ^ (∑ i : Fin 2, ns i) else 0) := by
    rw [← Function.Injective.summable_iff eDiag.injective (fun ns hns => ?_)]
    · refine hlog_R_sum.congr fun m => ?_
      simp only [Function.comp_apply, eDiag, Function.Embedding.coeFn_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Nat.succ_pos, and_self, ↓reduceIte, Nat.add_sub_cancel, Fin.sum_univ_two]
      rw [← two_mul]
    · rw [if_neg]
      rintro ⟨heq, hpos⟩
      apply hns
      refine ⟨ns 0 - 1, ?_⟩
      ext i; fin_cases i <;> (simp [eDiag]; omega)
  have h0_sum : Summable (fun ns : Fin 2 → ℕ => if ns = 0 then |halfLogMehlerC0 lam| else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun ns hns => if_neg (Finset.notMem_singleton.mp hns)
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (by positivity))
    (fun ns => ?_) (h0_sum.add hdiag_sum)
  unfold halfLogMehlerCoeff
  by_cases h0 : ns = 0
  · subst h0; simp
  · rw [if_neg h0, if_neg h0, zero_add]
    by_cases hd : ns 0 = ns 1 ∧ 0 < ns 0
    · rw [if_pos hd, if_pos hd, abs_of_nonneg (hc_nn _)]
    · simp [hd]

private theorem halfLogMehlerCoeff_eq_eval {lam : ℝ} (hl : 0 < lam)
    (xs : Fin 2 → ℝ) (hxs : ∀ i : Fin 2, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    (1 / 2 : ℝ) * Real.log (bohrMehlerKernel lam (xs 0) (xs 1) / bohrMehlerKernel lam 0 0) =
      ∑' ns : Fin 2 → ℕ, halfLogMehlerCoeff lam ns *
        ∏ i : Fin 2, (T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam) := by
  let q := canonicalHeatQ lam
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have hc_nn : ∀ m : ℕ, 0 ≤ bohrMehlerLogCoeff lam m := fun m => by
    unfold bohrMehlerLogCoeff
    have hden : 0 < 1 - q ^ (m + 1) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m))
    positivity
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hx0 : |xs 0 / bohrRawRadius lam| ≤ 1 := by
    rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs 0
  have hx1 : |xs 1 / bohrRawRadius lam| ≤ 1 := by
    rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs 1
  have h01 : |(0 : ℝ) / bohrRawRadius lam| ≤ 1 := by simp
  have hser := bohr_mehler_log_ratio_series hl hx0 hx1 h01 h01
  have hsum_xy : Summable (fun m : ℕ => bohrMehlerLogCoeff lam m *
      ((T ℝ ((m : ℤ) + 1)).eval (xs 0 / bohrRawRadius lam) *
       (T ℝ ((m : ℤ) + 1)).eval (xs 1 / bohrRawRadius lam))) := by
    refine Summable.of_norm_bounded (bohr_mehler_log_price_summable hl) fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hc_nn m)]
    exact mul_le_of_le_one_right (hc_nn m)
      (mul_le_one₀ (abs_eval_T_real_le_one _ hx0) (abs_nonneg _) (abs_eval_T_real_le_one _ hx1))
  have hsum_00 : Summable (fun m : ℕ => bohrMehlerLogCoeff lam m *
      ((T ℝ ((m : ℤ) + 1)).eval 0 * (T ℝ ((m : ℤ) + 1)).eval 0)) := by
    refine Summable.of_norm_bounded (bohr_mehler_log_price_summable hl) fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hc_nn m)]
    exact mul_le_of_le_one_right (hc_nn m)
      (mul_le_one₀ (abs_eval_T_real_le_one _ (by simp)) (abs_nonneg _) (abs_eval_T_real_le_one _ (by simp)))
  have hval_eq : (1 / 2 : ℝ) * Real.log (bohrMehlerKernel lam (xs 0) (xs 1) / bohrMehlerKernel lam 0 0) =
      halfLogMehlerC0 lam + ∑' m : ℕ, bohrMehlerLogCoeff lam m *
        ((T ℝ ((m : ℤ) + 1)).eval (xs 0 / bohrRawRadius lam) *
         (T ℝ ((m : ℤ) + 1)).eval (xs 1 / bohrRawRadius lam)) := by
    rw [← hser.tsum_eq]
    have hrew : (fun m : ℕ => bohrMehlerLogCoeff lam m *
        ((T ℝ ((m : ℤ) + 1)).eval (xs 0 / bohrRawRadius lam) *
          (T ℝ ((m : ℤ) + 1)).eval (xs 1 / bohrRawRadius lam) -
         (T ℝ ((m : ℤ) + 1)).eval (0 / bohrRawRadius lam) *
          (T ℝ ((m : ℤ) + 1)).eval (0 / bohrRawRadius lam))) =
        fun m => bohrMehlerLogCoeff lam m *
          ((T ℝ ((m : ℤ) + 1)).eval (xs 0 / bohrRawRadius lam) *
           (T ℝ ((m : ℤ) + 1)).eval (xs 1 / bohrRawRadius lam)) -
          bohrMehlerLogCoeff lam m *
          ((T ℝ ((m : ℤ) + 1)).eval 0 * (T ℝ ((m : ℤ) + 1)).eval 0) := by
      funext m; simp [zero_div]; ring
    rw [hrew, hsum_xy.tsum_sub hsum_00]; unfold halfLogMehlerC0; ring
  rw [hval_eq]
  let f0 (ns : Fin 2 → ℕ) : ℝ := if ns = 0 then halfLogMehlerC0 lam else 0
  let fD (ns : Fin 2 → ℕ) : ℝ :=
    if ns 0 = ns 1 ∧ 0 < ns 0 then
      bohrMehlerLogCoeff lam (ns 0 - 1) *
        ∏ i : Fin 2, (T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam)
    else 0
  have hf0_sum : Summable f0 :=
    summable_of_ne_finset_zero (s := {0}) fun ns hns => if_neg (Finset.notMem_singleton.mp hns)
  let eDiag : ℕ ↪ (Fin 2 → ℕ) :=
    ⟨fun m => ![m + 1, m + 1], fun m₁ m₂ h => by have := congrFun h 0; simp at this; exact this⟩
  have hfD_sum : Summable fD := by
    rw [← Function.Injective.summable_iff eDiag.injective (fun ns hns => ?_)]
    · refine hsum_xy.congr fun m => ?_
      simp only [Function.comp_apply, eDiag, Function.Embedding.coeFn_mk, fD, Matrix.cons_val_zero,
        Matrix.cons_val_one, Nat.succ_pos, and_self, ↓reduceIte, Nat.add_sub_cancel, Fin.prod_univ_two,
        Nat.cast_add, Nat.cast_one]
    · dsimp only [fD]; rw [if_neg]; rintro ⟨heq, hpos⟩; apply hns
      refine ⟨ns 0 - 1, ?_⟩
      ext i; fin_cases i <;> (simp [eDiag]; omega)
  have htot : ∀ ns : Fin 2 → ℕ,
      halfLogMehlerCoeff lam ns *
        ∏ i : Fin 2, (T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam) =
      f0 ns + fD ns := by
    intro ns
    unfold halfLogMehlerCoeff
    by_cases h0 : ns = 0
    · subst h0; simp [f0, fD]
    · simp only [f0, fD, h0, ↓reduceIte, zero_add]
      split_ifs <;> ring
  simp_rw [htot]
  rw [hf0_sum.tsum_add hfD_sum]
  congr 1
  · simp [f0]
  · have hts := eDiag.injective.tsum_eq (f := fD) (fun ns hns => by
      by_contra hnot
      apply hns
      dsimp only [fD]; rw [if_neg]
      rintro ⟨heq, hpos⟩; apply hnot
      refine ⟨ns 0 - 1, ?_⟩
      ext i; fin_cases i <;> (simp [eDiag]; omega))
    rw [← hts]
    refine tsum_congr fun m => ?_
    simp only [eDiag, Function.Embedding.coeFn_mk, fD, Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.succ_pos, and_self, ↓reduceIte, Nat.add_sub_cancel, Fin.prod_univ_two, Nat.cast_add,
      Nat.cast_one]

def halfLogMehler_chebRep {lam : ℝ} (hl : 0 < lam) :
    ChebRep lam 2 (chebR lam) (fun xs =>
      (1 / 2 : ℝ) * Real.log (bohrMehlerKernel lam (xs 0) (xs 1) / bohrMehlerKernel lam 0 0)) where
  coeff := halfLogMehlerCoeff lam
  summable_weighted := halfLogMehlerCoeff_summable_weighted hl
  eq_eval := halfLogMehlerCoeff_eq_eval hl

/-- Weighted `ℓ¹` Chebyshev representation of `nativeGKernel = K^{1/2}` at radius `chebR lam`. -/
def nativeG_chebRep {lam : ℝ} (hl : 0 < lam) :
    ChebRep lam 2 (chebR lam) (fun xs => nativeGKernel lam (xs 0) (xs 1)) :=
  let hR1 : 1 ≤ chebR lam := (chebR_gt_one hl).le
  (((halfLogMehler_chebRep hl).exp hl hR1).smul hl hR1 (Real.sqrt (bohrMehlerKernel lam 0 0))).congr
    fun xs hxs => by
      have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
      have hx0 : |xs 0 / bohrRawRadius lam| ≤ 1 := by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs 0
      have hx1 : |xs 1 / bohrRawRadius lam| ≤ 1 := by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs 1
      have hK0 : 0 < bohrMehlerKernel lam 0 0 := bohr_mehler_kernel_pos hl (by simp) (by simp)
      have hKxy : 0 < bohrMehlerKernel lam (xs 0) (xs 1) := bohr_mehler_kernel_pos hl hx0 hx1
      have hdiv : 0 < bohrMehlerKernel lam (xs 0) (xs 1) / bohrMehlerKernel lam 0 0 := div_pos hKxy hK0
      have hexp : Real.exp ((1 / 2 : ℝ) * Real.log (bohrMehlerKernel lam (xs 0) (xs 1) / bohrMehlerKernel lam 0 0)) =
          Real.sqrt (bohrMehlerKernel lam (xs 0) (xs 1) / bohrMehlerKernel lam 0 0) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdiv, mul_comm]
      rw [hexp, Real.sqrt_div hKxy.le, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hK0).ne']
      rfl

/-- Weighted `ℓ¹` Chebyshev representation of `nativeHkerKernel = K^{-1/2}` at radius `chebR lam`. -/
def nativeHker_chebRep {lam : ℝ} (hl : 0 < lam) :
    ChebRep lam 2 (chebR lam) (fun xs => nativeHkerKernel lam (xs 0) (xs 1)) :=
  let hR1 : 1 ≤ chebR lam := (chebR_gt_one hl).le
  ((((halfLogMehler_chebRep hl).smul hl hR1 (-1)).exp hl hR1).smul hl hR1
      (Real.sqrt (bohrMehlerKernel lam 0 0))⁻¹).congr
    fun xs hxs => by
      have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
      have hx0 : |xs 0 / bohrRawRadius lam| ≤ 1 := by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs 0
      have hx1 : |xs 1 / bohrRawRadius lam| ≤ 1 := by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs 1
      have hK0 : 0 < bohrMehlerKernel lam 0 0 := bohr_mehler_kernel_pos hl (by simp) (by simp)
      have hKxy : 0 < bohrMehlerKernel lam (xs 0) (xs 1) := bohr_mehler_kernel_pos hl hx0 hx1
      have hdiv : 0 < bohrMehlerKernel lam (xs 0) (xs 1) / bohrMehlerKernel lam 0 0 := div_pos hKxy hK0
      have hexp : Real.exp ((-1 : ℝ) * ((1 / 2 : ℝ) *
            Real.log (bohrMehlerKernel lam (xs 0) (xs 1) / bohrMehlerKernel lam 0 0))) =
          (Real.sqrt (bohrMehlerKernel lam (xs 0) (xs 1) / bohrMehlerKernel lam 0 0))⁻¹ := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdiv, ← Real.exp_neg]; congr 1; ring
      rw [hexp, Real.sqrt_div hKxy.le, inv_div, inv_mul_eq_div,
        div_div_cancel_left' (Real.sqrt_pos.mpr hK0).ne']
      rfl

/-! #### `orthoQHermite`, `nativeBCumulantDensity`, and `nativeQCumulantDensity` in `ChebRep` -/

/-- Exact 1D weighted `ℓ¹` Chebyshev representation of `orthoQHermite lam n` at any radius `R ≥ 1`,
with explicit norm bound `≤ (B^3)⁻¹ · (n + 1) · R^n`. -/
private def orthoQHermiteChebCoeff (lam : ℝ) (n : ℕ) (ms : Fin 1 → ℕ) : ℝ :=
  let q := canonicalHeatQ lam
  let s := Real.sqrt (canonicalQPochhammerPrefix q n) * (canonicalQPochhammerPrefix q n)⁻¹
  ∑ j ∈ Finset.range (n + 1),
    if Int.natAbs ((n : ℤ) - 2 * (j : ℤ)) = ms 0 then s * canonicalQChoose q n j else 0

private theorem orthoQHermiteChebCoeff_summable_weighted (lam R : ℝ) (n : ℕ) :
    Summable (fun ms : Fin 1 → ℕ => |orthoQHermiteChebCoeff lam n ms| * R ^ (∑ i : Fin 1, ms i)) := by
  refine summable_of_ne_finset_zero (s := (Finset.range (n + 1)).image (fun m : ℕ => (fun _ : Fin 1 => m)))
    fun ms hms => ?_
  have hgt : n < ms 0 := by
    by_contra hle; push_neg at hle
    apply hms
    exact Finset.mem_image.mpr ⟨ms 0, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), by ext i; fin_cases i; rfl⟩
  have hz : orthoQHermiteChebCoeff lam n ms = 0 := by
    unfold orthoQHermiteChebCoeff
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [if_neg]; omega
  simp [hz]

private theorem orthoQHermiteChebCoeff_eq_eval {lam : ℝ} (hl : 0 < lam) (n : ℕ)
    (xs : Fin 1 → ℝ) (hxs : ∀ i : Fin 1, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    orthoQHermite lam n (xs 0) = ∑' ms : Fin 1 → ℕ, orthoQHermiteChebCoeff lam n ms *
      ∏ i : Fin 1, (T ℝ (ms i : ℤ)).eval (xs i / bohrRawRadius lam) := by
  let q := canonicalHeatQ lam
  let a := bohrRawRadius lam
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  have hx0 : -1 ≤ xs 0 / a ∧ xs 0 / a ≤ 1 :=
    abs_le.mp (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs 0)
  have hcos_eq : Real.cos (Real.arccos (xs 0 / a)) = xs 0 / a := Real.cos_arccos hx0.1 hx0.2
  unfold orthoQHermite
  rw [realHermite_eq_cos_sum hl n (xs 0)]
  let s := Real.sqrt (canonicalQPochhammerPrefix q n) * (canonicalQPochhammerPrefix q n)⁻¹
  let S : Finset (Fin 1 → ℕ) := (Finset.range (n + 1)).image (fun m : ℕ => fun _ : Fin 1 => m)
  rw [tsum_eq_sum (s := S) (fun ms hms => ?_)]
  · simp only [Fin.prod_univ_one]
    have hsum_swap :
        (∑ ms ∈ S, orthoQHermiteChebCoeff lam n ms * (T ℝ (ms 0 : ℤ)).eval (xs 0 / a)) =
        ∑ j ∈ Finset.range (n + 1), ∑ ms ∈ S,
            if Int.natAbs ((n : ℤ) - 2 * (j : ℤ)) = ms 0 then
              s * canonicalQChoose q n j * (T ℝ (ms 0 : ℤ)).eval (xs 0 / a)
            else 0 := by
      unfold orthoQHermiteChebCoeff
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      exact Finset.sum_comm
    rw [hsum_swap]
    have hinner : ∀ j ∈ Finset.range (n + 1),
        (∑ ms ∈ S, if Int.natAbs ((n : ℤ) - 2 * (j : ℤ)) = ms 0 then
            s * canonicalQChoose q n j * (T ℝ (ms 0 : ℤ)).eval (xs 0 / a)
          else 0) =
        s * canonicalQChoose q n j * Real.cos ((((n : ℤ) - 2 * (j : ℤ)) : ℝ) * Real.arccos (xs 0 / a)) := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      let m₀ : ℕ := Int.natAbs ((n : ℤ) - 2 * (j : ℤ))
      have hm₀_le : m₀ ≤ n := by dsimp only [m₀]; omega
      let ms₀ : Fin 1 → ℕ := fun _ => m₀
      have hms₀_mem : ms₀ ∈ S := Finset.mem_image.mpr ⟨m₀, Finset.mem_range.mpr (Nat.lt_succ_of_le hm₀_le), rfl⟩
      rw [Finset.sum_eq_single ms₀]
      · rw [if_pos rfl]
        congr 1
        conv_lhs => rw [← hcos_eq]
        rw [T_real_cos]
        have hcos_abs : Real.cos ((m₀ : ℤ) * Real.arccos (xs 0 / a)) =
            Real.cos ((((n : ℤ) - 2 * (j : ℤ)) : ℝ) * Real.arccos (xs 0 / a)) := by
          rcases le_or_gt (2 * (j : ℤ)) (n : ℤ) with hle | hgt
          · have h1 : (m₀ : ℤ) = (n : ℤ) - 2 * (j : ℤ) := Int.natAbs_of_nonneg (sub_nonneg.mpr hle)
            have h2 : ((m₀ : ℤ) : ℝ) = (((n : ℤ) - 2 * (j : ℤ)) : ℝ) := by exact_mod_cast h1
            rw [h2]
          · have h1 : (m₀ : ℤ) = 2 * (j : ℤ) - (n : ℤ) := by
              dsimp only [m₀]
              rw [show (n : ℤ) - 2 * (j : ℤ) = -(2 * (j : ℤ) - (n : ℤ)) by ring, Int.natAbs_neg]
              exact Int.natAbs_of_nonneg (sub_nonneg.mpr hgt.le)
            have h2 : ((m₀ : ℤ) : ℝ) = -(((n : ℤ) - 2 * (j : ℤ)) : ℝ) := by
              have : ((m₀ : ℤ) : ℝ) = (2 * (j : ℤ) - (n : ℤ) : ℤ) := by exact_mod_cast h1
              push_cast at this ⊢; linarith
            rw [h2, neg_mul, Real.cos_neg]
        simpa [ms₀] using hcos_abs
      · intro ms _ hne
        rw [if_neg]; intro heq
        apply hne; ext i; fin_cases i; exact heq.symm
      · intro hnot; exact absurd hms₀_mem hnot
    rw [Finset.sum_congr rfl hinner, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [s, q, a]; ring
  · have hgt : n < ms 0 := by
      by_contra hle; push_neg at hle; apply hms
      exact Finset.mem_image.mpr ⟨ms 0, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), by ext i; fin_cases i; rfl⟩
    have hz : orthoQHermiteChebCoeff lam n ms = 0 := by
      unfold orthoQHermiteChebCoeff
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [if_neg]; omega
    simp [hz]

def orthoQHermite_chebRep {lam : ℝ} (hl : 0 < lam) (R : ℝ) (n : ℕ) :
    ChebRep lam 1 R (fun xs => orthoQHermite lam n (xs 0)) where
  coeff := orthoQHermiteChebCoeff lam n
  summable_weighted := orthoQHermiteChebCoeff_summable_weighted lam R n
  eq_eval := orthoQHermiteChebCoeff_eq_eval hl n

theorem orthoQHermite_chebRep_norm_le {lam : ℝ} (hl : 0 < lam) {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    (orthoQHermite_chebRep hl R n).norm ≤
      (canonicalHeatPochhammer lam ^ 3)⁻¹ * ((n : ℝ) + 1) * R ^ n := by
  let q := canonicalHeatQ lam
  let B := canonicalHeatPochhammer lam
  have hB : 0 < B := (canonical_heat_pochhammer_range lam hl).1
  have hP := canonical_q_pochhammer_prefix_bounds lam hl n
  have hPpos : 0 < canonicalQPochhammerPrefix q n := hB.trans_le hP.1
  have hR0 : 0 ≤ R := by linarith
  let s := Real.sqrt (canonicalQPochhammerPrefix q n) * (canonicalQPochhammerPrefix q n)⁻¹
  have hs_nn : 0 ≤ s := mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr hPpos.le)
  have hs_le : s ≤ B⁻¹ := by
    have hsq1 : Real.sqrt (canonicalQPochhammerPrefix q n) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (qPochPrefix_le_one hl n)
    calc s ≤ 1 * (canonicalQPochhammerPrefix q n)⁻¹ := mul_le_mul_of_nonneg_right hsq1 (inv_nonneg.mpr hPpos.le)
      _ = (canonicalQPochhammerPrefix q n)⁻¹ := one_mul _
      _ ≤ B⁻¹ := inv_anti₀ hB hP.1
  let S : Finset (Fin 1 → ℕ) := (Finset.range (n + 1)).image (fun m : ℕ => fun _ : Fin 1 => m)
  change (∑' ms : Fin 1 → ℕ, |orthoQHermiteChebCoeff lam n ms| * R ^ (∑ i : Fin 1, ms i)) ≤ _
  rw [tsum_eq_sum (s := S) (fun ms hms => ?_)]
  · have hsum_le : (∑ ms ∈ S, |orthoQHermiteChebCoeff lam n ms| * R ^ (∑ i : Fin 1, ms i)) ≤
        ∑ ms ∈ S, (∑ j ∈ Finset.range (n + 1),
            if Int.natAbs ((n : ℤ) - 2 * (j : ℤ)) = ms 0 then s * canonicalQChoose q n j else 0) *
          R ^ n := by
      refine Finset.sum_le_sum fun ms hms => ?_
      have hms_le : ms 0 ≤ n := by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hms
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hterm_nn : 0 ≤ orthoQHermiteChebCoeff lam n ms := by
        unfold orthoQHermiteChebCoeff
        exact Finset.sum_nonneg fun j _ => by
          split_ifs
          · exact mul_nonneg hs_nn (canonical_q_choose_bounds lam hl n j).1
          · exact le_rfl
      rw [abs_of_nonneg hterm_nn, Fin.sum_univ_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hms_le) hterm_nn
    refine hsum_le.trans ?_
    rw [← Finset.sum_mul, Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.range (n + 1),
        (∑ ms ∈ S, if Int.natAbs ((n : ℤ) - 2 * (j : ℤ)) = ms 0 then s * canonicalQChoose q n j else 0) =
        s * canonicalQChoose q n j := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      let m₀ := Int.natAbs ((n : ℤ) - 2 * (j : ℤ))
      let ms₀ : Fin 1 → ℕ := fun _ => m₀
      have hmem : ms₀ ∈ S := Finset.mem_image.mpr ⟨m₀, Finset.mem_range.mpr (by dsimp only [m₀]; omega), rfl⟩
      rw [Finset.sum_eq_single ms₀]
      · simp [ms₀, m₀]
      · intro ms _ hne; rw [if_neg]; intro heq; apply hne; ext i; fin_cases i; exact heq.symm
      · intro hnot; exact absurd hmem hnot
    rw [Finset.sum_congr rfl hinner]
    have htot : (∑ j ∈ Finset.range (n + 1), s * canonicalQChoose q n j) ≤
        (B ^ 3)⁻¹ * ((n : ℝ) + 1) := by
      calc ∑ j ∈ Finset.range (n + 1), s * canonicalQChoose q n j
          ≤ ∑ _j ∈ Finset.range (n + 1), (B⁻¹ * (B ^ 2)⁻¹) := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul hs_le (canonical_q_choose_bounds lam hl n j).2
                (canonical_q_choose_bounds lam hl n j).1 (inv_nonneg.mpr hB.le)
        _ = ((n : ℝ) + 1) * (B⁻¹ * (B ^ 2)⁻¹) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = (B ^ 3)⁻¹ * ((n : ℝ) + 1) := by field_simp [hB.ne']
    exact mul_le_mul_of_nonneg_right htot (pow_nonneg hR0 n)
  · have hgt : n < ms 0 := by
      by_contra hle; push_neg at hle; apply hms
      exact Finset.mem_image.mpr ⟨ms 0, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), by ext i; fin_cases i; rfl⟩
    have hz : orthoQHermiteChebCoeff lam n ms = 0 := by
      unfold orthoQHermiteChebCoeff
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [if_neg]; omega
    simp [hz]

/-- Weighted `ℓ¹` Chebyshev representation of `nativeBCumulantDensity hl` at radius `chebR lam`. -/
private def nativeBCumulantChebCoeff {lam : ℝ} (hl : 0 < lam) {k : ℕ} (ms : Fin k → ℕ) : ℝ :=
  ∑' ns : Fin k → ℕ, connectedBNormCoeff hl ns *
    ∏ i : Fin k, orthoQHermiteChebCoeff lam (ns i) (fun _ => ms i)

private theorem nativeBCumulant_cProd_sum {lam : ℝ} (hl : 0 < lam) {k : ℕ} (ns : Fin k → ℕ) :
    Summable (fun ms : Fin k → ℕ =>
      |∏ i : Fin k, orthoQHermiteChebCoeff lam (ns i) (fun _ => ms i)| * (chebR lam) ^ (∑ i : Fin k, ms i)) ∧
    (∑' ms : Fin k → ℕ,
      |∏ i : Fin k, orthoQHermiteChebCoeff lam (ns i) (fun _ => ms i)| * (chebR lam) ^ (∑ i : Fin k, ms i)) ≤
      ((canonicalHeatPochhammer lam ^ 3)⁻¹) ^ k * (chebR lam) ^ (∑ i : Fin k, ns i) *
        ∏ i : Fin k, ((ns i : ℝ) + 1) := by
  let R := chebR lam
  let B := canonicalHeatPochhammer lam
  have hR1 : 1 < R := chebR_gt_one hl
  have hB : 0 < B := (canonical_heat_pochhammer_range lam hl).1
  let c1 (n m : ℕ) : ℝ := orthoQHermiteChebCoeff lam n (fun _ => m)
  have hc1_norm : ∀ n : ℕ, (∑' m : ℕ, |c1 n m| * R ^ m) ≤ (B ^ 3)⁻¹ * ((n : ℝ) + 1) * R ^ n := by
    intro n
    let e1 : ℕ ≃ (Fin 1 → ℕ) :=
      { toFun := fun m _ => m, invFun := fun f => f 0, left_inv := fun _ => rfl,
        right_inv := fun f => by ext i; fin_cases i; rfl }
    have hnorm := orthoQHermite_chebRep_norm_le hl hR1.le n
    unfold ChebRep.norm orthoQHermite_chebRep at hnorm
    rw [← e1.tsum_eq] at hnorm
    simpa [c1, e1] using hnorm
  have hc1_sum : ∀ n : ℕ, Summable (fun m : ℕ => |c1 n m| * R ^ m) := fun n => by
    let e1 : ℕ ≃ (Fin 1 → ℕ) :=
      { toFun := fun m _ => m, invFun := fun f => f 0, left_inv := fun _ => rfl,
        right_inv := fun f => by ext i; fin_cases i; rfl }
    have hs := (orthoQHermite_chebRep hl R n).summable_weighted
    rw [← e1.summable_iff] at hs
    exact hs.congr fun m => by simp [c1, e1, orthoQHermite_chebRep]
  have hrew : (fun ms : Fin k → ℕ =>
      |∏ i : Fin k, c1 (ns i) (ms i)| * R ^ (∑ i : Fin k, ms i)) =
      fun ms => ∏ i : Fin k, (|c1 (ns i) (ms i)| * R ^ (ms i)) := by
    funext ms
    rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  change Summable (fun ms : Fin k → ℕ => |∏ i : Fin k, c1 (ns i) (ms i)| * R ^ (∑ i : Fin k, ms i)) ∧ _
  rw [hrew]
  have hgen : ∀ (r : ℕ) (f : Fin r → ℕ → ℝ), (∀ i m, 0 ≤ f i m) → (∀ i, Summable (f i)) →
      Summable (fun ms : Fin r → ℕ => ∏ i : Fin r, f i (ms i)) ∧
      (∑' ms : Fin r → ℕ, ∏ i : Fin r, f i (ms i)) = ∏ i : Fin r, ∑' m : ℕ, f i m := by
    intro r
    induction r with
    | zero => intro f _ _; exact ⟨(hasSum_fintype _).summable, by simp⟩
    | succ r' ih =>
      intro f hfnn hfs
      obtain ⟨hs_tail, ht_tail⟩ := ih (fun i => f i.succ) (fun i => hfnn i.succ) (fun i => hfs i.succ)
      have hprod := (hfs 0).mul_of_nonneg hs_tail (hfnn 0)
        (fun _ => Finset.prod_nonneg fun _ _ => hfnn _ _)
      have hsum_eq : Summable (fun ms : Fin (r' + 1) → ℕ => ∏ i : Fin (r' + 1), f i (ms i)) := by
        rw [← (Fin.consEquiv (fun _ : Fin (r' + 1) => ℕ)).summable_iff]
        exact hprod.congr fun p => by simp [Fin.prod_univ_succ]
      refine ⟨hsum_eq, ?_⟩
      rw [← (Fin.consEquiv (fun _ : Fin (r' + 1) => ℕ)).tsum_eq]
      have hc : (∑' p : ℕ × (Fin r' → ℕ),
          ∏ i : Fin (r' + 1), f i ((Fin.consEquiv (fun _ : Fin (r' + 1) => ℕ) p) i)) =
          ∑' p : ℕ × (Fin r' → ℕ), f 0 p.1 * ∏ i : Fin r', f i.succ (p.2 i) :=
        tsum_congr fun p => by simp [Fin.prod_univ_succ]
      rw [hc]
      rw [Fin.prod_univ_succ, ← ht_tail]
      exact (tsum_mul_tsum_of_summable_norm (hfs 0).norm hs_tail.norm).symm
  obtain ⟨hs, ht⟩ := hgen k (fun i m => |c1 (ns i) m| * R ^ m)
    (fun _ _ => by positivity) (fun i => hc1_sum (ns i))
  refine ⟨hs, ?_⟩
  rw [ht]
  calc ∏ i : Fin k, (∑' m : ℕ, |c1 (ns i) m| * R ^ m)
      ≤ ∏ i : Fin k, ((B ^ 3)⁻¹ * ((ns i : ℝ) + 1) * R ^ (ns i)) :=
        Finset.prod_le_prod (fun _ _ => tsum_nonneg fun _ => by positivity) fun i _ => hc1_norm (ns i)
    _ = ((B ^ 3)⁻¹) ^ k * R ^ (∑ i : Fin k, ns i) * ∏ i : Fin k, ((ns i : ℝ) + 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
          Finset.prod_pow_eq_pow_sum]; ring

private theorem nativeBCumulant_double_summable {lam : ℝ} (hl : 0 < lam) (k : ℕ) :
    Summable (fun p : (Fin k → ℕ) × (Fin k → ℕ) =>
      |connectedBNormCoeff hl p.1| *
        |∏ i : Fin k, orthoQHermiteChebCoeff lam (p.1 i) (fun _ => p.2 i)| *
        (chebR lam) ^ (∑ i : Fin k, p.2 i)) := by
  let q := canonicalHeatQ lam
  let R := chebR lam
  let B := canonicalHeatPochhammer lam
  have hq0 : 0 < q := Real.exp_pos _
  have hR1 : 1 < R := chebR_gt_one hl
  have hB : 0 < B := (canonical_heat_pochhammer_range lam hl).1
  have hqR : q * R < 1 := q_mul_chebR_lt_one hl
  have hqC_nn : 0 ≤ qHermiteConst lam := (qHermiteConst_pos hl).le
  rw [summable_prod_of_nonneg (fun _ => by positivity)]
  refine ⟨fun ns => by
    have h := (nativeBCumulant_cProd_sum hl ns).1.mul_left |connectedBNormCoeff hl ns|
    exact h.congr fun ms => by ring, ?_⟩
  have hf2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * (q * R) ^ n) :=
    summable_add_one_pow_mul_geom_nat 2 (by positivity) hqR
  have hmaj : Summable (fun ns : Fin k → ℕ =>
      (doubleFact (k - 1) : ℝ) * (qHermiteConst lam) ^ k * ((B ^ 3)⁻¹) ^ k *
        ∏ i : Fin k, (((ns i : ℝ) + 1) ^ 2 * (q * R) ^ (ns i))) :=
    (summable_pi_prod_nonneg (fun _ => by positivity) hf2).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) (fun ns => ?_) hmaj
  have hrew : (∑' ms : Fin k → ℕ, |connectedBNormCoeff hl ns| *
        |∏ i : Fin k, orthoQHermiteChebCoeff lam (ns i) (fun _ => ms i)| * R ^ (∑ i : Fin k, ms i)) =
      |connectedBNormCoeff hl ns| * ∑' ms : Fin k → ℕ,
        |∏ i : Fin k, orthoQHermiteChebCoeff lam (ns i) (fun _ => ms i)| * R ^ (∑ i : Fin k, ms i) := by
    rw [← tsum_mul_left]; exact tsum_congr fun ms => by ring
  rw [hrew]
  have h1 := connectedBNormCoeff_abs_le hl ns
  have h2 := (nativeBCumulant_cProd_sum hl ns).2
  have hmul := mul_le_mul h1 h2 (tsum_nonneg fun _ => by positivity) (by positivity)
  have hrew2 : ((doubleFact (k - 1) : ℝ) * (qHermiteConst lam) ^ k * q ^ (∑ i : Fin k, ns i) *
        ∏ i : Fin k, ((ns i : ℝ) + 1)) *
      (((B ^ 3)⁻¹) ^ k * R ^ (∑ i : Fin k, ns i) * ∏ i : Fin k, ((ns i : ℝ) + 1)) =
      (doubleFact (k - 1) : ℝ) * (qHermiteConst lam) ^ k * ((B ^ 3)⁻¹) ^ k *
        ∏ i : Fin k, (((ns i : ℝ) + 1) ^ 2 * (q * R) ^ (ns i)) := by
    have hqR_prod : (∏ i : Fin k, (q * R) ^ (ns i)) = q ^ (∑ i : Fin k, ns i) * R ^ (∑ i : Fin k, ns i) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hsq : (∏ i : Fin k, ((ns i : ℝ) + 1) ^ 2) =
        (∏ i : Fin k, ((ns i : ℝ) + 1)) * ∏ i : Fin k, ((ns i : ℝ) + 1) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => sq _
    rw [Finset.prod_mul_distrib, hsq, hqR_prod]; ring
  exact hmul.trans_eq hrew2

private theorem nativeBCumulantChebCoeff_summable_weighted {lam : ℝ} (hl : 0 < lam) (k : ℕ) :
    Summable (fun ms : Fin k → ℕ =>
      |nativeBCumulantChebCoeff hl ms| * (chebR lam) ^ (∑ i : Fin k, ms i)) := by
  have hR1 : 1 < chebR lam := chebR_gt_one hl
  have hswap := (nativeBCumulant_double_summable hl k).prod_symm
  have houter := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hswap).2
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (by positivity))
    (fun ms => ?_) houter
  have hcol := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hswap).1 ms
  have hinner_abs : Summable (fun ns : Fin k → ℕ =>
      |connectedBNormCoeff hl ns * ∏ i : Fin k, orthoQHermiteChebCoeff lam (ns i) (fun _ => ms i)|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun ns => ?_) hcol
    rw [abs_mul]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR1.le)
  have h1 : |nativeBCumulantChebCoeff hl ms| ≤
      ∑' ns : Fin k → ℕ, |connectedBNormCoeff hl ns *
        ∏ i : Fin k, orthoQHermiteChebCoeff lam (ns i) (fun _ => ms i)| :=
    abs_tsum_le_tsum_abs hinner_abs
  calc |nativeBCumulantChebCoeff hl ms| * (chebR lam) ^ (∑ i : Fin k, ms i)
      ≤ (∑' ns : Fin k → ℕ, |connectedBNormCoeff hl ns *
          ∏ i : Fin k, orthoQHermiteChebCoeff lam (ns i) (fun _ => ms i)|) *
          (chebR lam) ^ (∑ i : Fin k, ms i) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ∑' ns : Fin k → ℕ, |connectedBNormCoeff hl ns| *
          |∏ i : Fin k, orthoQHermiteChebCoeff lam (ns i) (fun _ => ms i)| *
          (chebR lam) ^ (∑ i : Fin k, ms i) := by
        rw [← tsum_mul_right]; exact tsum_congr fun ns => by rw [abs_mul]

private theorem nativeBCumulantChebCoeff_eq_eval {lam : ℝ} (hl : 0 < lam) {k : ℕ}
    (xs : Fin k → ℝ) (hxs : ∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    nativeBCumulantDensity hl xs = ∑' ms : Fin k → ℕ, nativeBCumulantChebCoeff hl ms *
      ∏ i : Fin k, (T ℝ (ms i : ℤ)).eval (xs i / bohrRawRadius lam) := by
  let R := chebR lam
  have hR1 : 1 < R := chebR_gt_one hl
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hdouble := nativeBCumulant_double_summable hl k
  let c1 (n m : ℕ) : ℝ := orthoQHermiteChebCoeff lam n (fun _ => m)
  let cProd (ns ms : Fin k → ℕ) : ℝ := ∏ i : Fin k, c1 (ns i) (ms i)
  let Tprod (ms : Fin k → ℕ) : ℝ :=
    ∏ i : Fin k, (T ℝ (ms i : ℤ)).eval (xs i / bohrRawRadius lam)
  have hT_le : ∀ ms, |Tprod ms| ≤ 1 := fun ms => by
    dsimp only [Tprod]; rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
      abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs i)
  have hc1_sum : ∀ n : ℕ, Summable (fun m : ℕ => |c1 n m| * R ^ m) := fun n => by
    let e1 : ℕ ≃ (Fin 1 → ℕ) :=
      { toFun := fun m _ => m, invFun := fun f => f 0, left_inv := fun _ => rfl,
        right_inv := fun f => by ext i; fin_cases i; rfl }
    have hs := (orthoQHermite_chebRep hl R n).summable_weighted
    rw [← e1.summable_iff] at hs
    exact hs.congr fun m => by simp [c1, e1, orthoQHermite_chebRep]
  let G : (Fin k → ℕ) → (Fin k → ℕ) → ℝ := fun ns ms => connectedBNormCoeff hl ns * cProd ns ms * Tprod ms
  have hterm_sum : Summable (Function.uncurry G) := by
    refine Summable.of_norm_bounded hdouble fun p => ?_
    dsimp only [Function.uncurry, G]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |connectedBNormCoeff hl p.1| * |cProd p.1 p.2| * |Tprod p.2|
        ≤ |connectedBNormCoeff hl p.1| * |cProd p.1 p.2| * 1 :=
          mul_le_mul_of_nonneg_left (hT_le _) (by positivity)
      _ ≤ |connectedBNormCoeff hl p.1| * |cProd p.1 p.2| * R ^ (∑ i : Fin k, p.2 i) :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hR1.le) (by positivity)
  have hrow : ∀ ns : Fin k → ℕ,
      connectedBNormCoeff hl ns * (∏ i : Fin k, orthoQHermite lam (ns i) (xs i)) =
        ∑' ms : Fin k → ℕ, G ns ms := by
    intro ns
    have h1d : ∀ i : Fin k, orthoQHermite lam (ns i) (xs i) =
        ∑' m : ℕ, c1 (ns i) m * (T ℝ (m : ℤ)).eval (xs i / bohrRawRadius lam) := fun i => by
      let e1 : ℕ ≃ (Fin 1 → ℕ) :=
        { toFun := fun m _ => m, invFun := fun f => f 0, left_inv := fun _ => rfl,
          right_inv := fun f => by ext j; fin_cases j; rfl }
      have h := (orthoQHermite_chebRep hl R (ns i)).eq_eval (fun _ => xs i) (fun _ => hxs i)
      rw [← e1.tsum_eq] at h
      simpa [c1, e1, orthoQHermite_chebRep] using h
    have h1d_sum : ∀ i : Fin k, Summable (fun m : ℕ =>
        |c1 (ns i) m * (T ℝ (m : ℤ)).eval (xs i / bohrRawRadius lam)|) := fun i => by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_) (hc1_sum (ns i))
      rw [abs_mul]
      have hT1 : |(T ℝ (m : ℤ)).eval (xs i / bohrRawRadius lam)| ≤ 1 :=
        abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs i)
      calc |c1 (ns i) m| * |(T ℝ (m : ℤ)).eval (xs i / bohrRawRadius lam)|
          ≤ |c1 (ns i) m| * 1 := mul_le_mul_of_nonneg_left hT1 (abs_nonneg _)
        _ ≤ |c1 (ns i) m| * R ^ m := mul_le_mul_of_nonneg_left (one_le_pow₀ hR1.le) (abs_nonneg _)
    have hprod_tsum : ∀ (r : ℕ) (f : Fin r → ℕ → ℝ), (∀ i, Summable (fun m => |f i m|)) →
        (∏ i : Fin r, ∑' m : ℕ, f i m) = ∑' ms : Fin r → ℕ, ∏ i : Fin r, f i (ms i) := by
      intro r
      induction r with
      | zero => intro f _; simp
      | succ r' ih =>
        intro f hfs
        rw [Fin.prod_univ_succ, ih (fun i => f i.succ) (fun i => hfs i.succ)]
        have htail_abs : Summable (fun ms : Fin r' → ℕ => |∏ i : Fin r', f i.succ (ms i)|) := by
          have hgen : ∀ (t : ℕ) (g : Fin t → ℕ → ℝ), (∀ i m, 0 ≤ g i m) → (∀ i, Summable (g i)) →
              Summable (fun ms : Fin t → ℕ => ∏ i : Fin t, g i (ms i)) := by
            intro t
            induction t with
            | zero => intro _ _ _; exact (hasSum_fintype _).summable
            | succ t' iht =>
              intro g hgnn hgs
              have hp := (hgs 0).mul_of_nonneg (iht (fun i => g i.succ) (fun i => hgnn i.succ) (fun i => hgs i.succ))
                (hgnn 0) (fun _ => Finset.prod_nonneg fun _ _ => hgnn _ _)
              rw [← (Fin.consEquiv (fun _ : Fin (t' + 1) => ℕ)).summable_iff]
              exact hp.congr fun p => by simp [Fin.prod_univ_succ]
          have h := hgen r' (fun i m => |f i.succ m|) (fun _ _ => abs_nonneg _) (fun i => hfs i.succ)
          exact h.congr fun ms => (Finset.abs_prod _ _).symm
        have htail_norm : Summable (fun ms : Fin r' → ℕ => ‖∏ i : Fin r', f i.succ (ms i)‖) :=
          htail_abs.congr fun _ => (Real.norm_eq_abs _).symm
        have hhead_norm : Summable (fun m : ℕ => ‖f 0 m‖) :=
          (hfs 0).congr fun _ => (Real.norm_eq_abs _).symm
        rw [tsum_mul_tsum_of_summable_norm hhead_norm htail_norm]
        rw [← (Fin.consEquiv (fun _ : Fin (r' + 1) => ℕ)).tsum_eq]
        exact tsum_congr fun p => by simp [Fin.prod_univ_succ]
    simp_rw [h1d]
    rw [hprod_tsum k _ h1d_sum, ← tsum_mul_left]
    refine tsum_congr fun ms => ?_
    dsimp only [G, cProd, Tprod]; rw [Finset.prod_mul_distrib, mul_assoc]
  have hrow_s : ∀ ns : Fin k → ℕ, Summable (G ns) := fun ns => by
    refine Summable.of_norm_bounded ((nativeBCumulant_cProd_sum hl ns).1.mul_left |connectedBNormCoeff hl ns|) fun ms => ?_
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |connectedBNormCoeff hl ns| * |cProd ns ms| * |Tprod ms|
        ≤ |connectedBNormCoeff hl ns| * |cProd ns ms| * 1 := mul_le_mul_of_nonneg_left (hT_le _) (by positivity)
      _ ≤ |connectedBNormCoeff hl ns| * |cProd ns ms| * R ^ (∑ i : Fin k, ms i) :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hR1.le) (by positivity)
      _ = |connectedBNormCoeff hl ns| * (|cProd ns ms| * R ^ (∑ i : Fin k, ms i)) := by ring
  have hcol_s : ∀ ms : Fin k → ℕ, Summable (fun ns => G ns ms) := fun ms => by
    have hcol := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hdouble.prod_symm).1 ms
    refine Summable.of_norm_bounded hcol fun ns => ?_
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |connectedBNormCoeff hl ns| * |cProd ns ms| * |Tprod ms|
        ≤ |connectedBNormCoeff hl ns| * |cProd ns ms| * 1 := mul_le_mul_of_nonneg_left (hT_le _) (by positivity)
      _ ≤ |connectedBNormCoeff hl ns| * |cProd ns ms| * R ^ (∑ i : Fin k, ms i) :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hR1.le) (by positivity)
  have hcomm := Summable.tsum_comm' hterm_sum hrow_s hcol_s
  unfold nativeBCumulantDensity
  simp_rw [hrow]
  rw [← hcomm]
  exact tsum_congr fun ms => by unfold nativeBCumulantChebCoeff; dsimp only [G, cProd, Tprod]; rw [← tsum_mul_right]

def nativeBCumulant_chebRep {lam : ℝ} (hl : 0 < lam) (k : ℕ) :
    ChebRep lam k (chebR lam) (nativeBCumulantDensity hl) where
  coeff := nativeBCumulantChebCoeff hl
  summable_weighted := nativeBCumulantChebCoeff_summable_weighted hl k
  eq_eval := nativeBCumulantChebCoeff_eq_eval hl

/-- Cyclic successor in `Fin k` (for `k ≥ 1`). -/
def finCycNext {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i))⟩

/-- **Analytic native flat-reference connected cumulant density `c_k^Q(x_0, ..., x_{k-1})`:**
for `k = 0`: `1`; for `k ≥ 1`:
`c_k^Q(xs) = c_k^B(xs) · ∏_{i < k} Hker(xs i, xs ((i + 1) mod k))`. -/
def nativeQCumulantDensity {lam : ℝ} (hl : 0 < lam) : {k : ℕ} → (Fin k → ℝ) → ℝ
  | 0, _ => 1
  | _ + 1, xs =>
      nativeBCumulantDensity hl xs *
        ∏ i : Fin _, nativeHkerKernel lam (xs i) (xs (finCycNext i))

/-- Exact pair normalization `c_2^Q(x, y) = 1` on `[-a, a]^2`! -/
theorem nativeQCumulantDensity_two_eq_one {lam : ℝ} (hl : 0 < lam) {x y : ℝ}
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    nativeQCumulantDensity hl ![x, y] = 1 := by
  change nativeBCumulantDensity hl ![x, y] *
      ∏ i : Fin 2, nativeHkerKernel lam (![x, y] i) (![x, y] (finCycNext i)) = 1
  rw [nativeBCumulantDensity_two_eq_mehler hl hx hy, Fin.prod_univ_two]
  have h0 : finCycNext (0 : Fin 2) = 1 := rfl
  have h1 : finCycNext (1 : Fin 2) = 0 := rfl
  rw [h0, h1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, nativeHkerKernel_symm lam y x, ← sq]
  rw [mul_comm]
  exact nativeHkerKernel_sq_mul_bohrMehlerKernel hl hx hy

/-- Odd vanishing of `nativeQCumulantDensity`: `c_k^Q ≡ 0` for every odd `k`. -/
theorem nativeQCumulantDensity_odd_eq_zero {lam : ℝ} (hl : 0 < lam) {k : ℕ} (hk : Odd k)
    (xs : Fin k → ℝ) :
    nativeQCumulantDensity hl xs = 0 := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ m =>
    change nativeBCumulantDensity hl xs *
      ∏ i : Fin (m + 1), nativeHkerKernel lam (xs i) (xs (finCycNext i)) = 0
    rw [nativeBCumulantDensity_odd_eq_zero hl hk xs, zero_mul]

/-- Weighted `ℓ¹` Chebyshev representation of `nativeQCumulantDensity hl` at radius `chebR lam`
for EVERY `k : ℕ` (combining `nativeBCumulant_chebRep` with the cyclic `nativeHker_chebRep` product)! -/
def nativeQCumulant_chebRep {lam : ℝ} (hl : 0 < lam) :
    (k : ℕ) → ChebRep lam k (chebR lam) (nativeQCumulantDensity hl)
  | 0 => ChebRep.const lam 0 (chebR lam) 1
  | 1 =>
      -- Odd `k = 1`: `nativeQCumulantDensity hl = 0` identically!
      (ChebRep.const lam 1 (chebR lam) 0).congr fun xs _ =>
        (nativeQCumulantDensity_odd_eq_zero hl (by decide : Odd 1) xs).symm
  | m + 2 =>
      let k := m + 2
      have hR1 : 1 ≤ chebR lam := (chebR_gt_one hl).le
      have hR0 : 0 ≤ chebR lam := le_trans zero_le_one hR1
      -- For `k = m + 2 ≥ 2`, `i ≠ finCycNext i`, so `![i, finCycNext i]` is an embedding `Fin 2 ↪ Fin k`!
      let edgeEmb (i : Fin k) : Fin 2 ↪ Fin k :=
        ⟨fun r => if r = 0 then i else finCycNext i, fun r₁ r₂ h => by
          have hne : i ≠ finCycNext i := fun heq => by
            have hv : i.val = (i.val + 1) % (m + 2) := congrArg Fin.val heq
            by_cases hlt : i.val + 1 < m + 2
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · have : i.val + 1 = m + 2 := by omega
              rw [this, Nat.mod_self] at hv; omega
          fin_cases r₁ <;> fin_cases r₂
          · rfl
          · exact absurd h hne
          · exact absurd h.symm hne
          · rfl⟩
      let edgeRep (i : Fin k) : ChebRep lam k (chebR lam)
          (fun xs => nativeHkerKernel lam (xs i) (xs (finCycNext i))) :=
        ((nativeHker_chebRep hl).pullbackEmb hR0 (edgeEmb i)).congr fun xs _ => by
          simp [edgeEmb]
      -- Multiply `nativeBCumulant_chebRep` by all `k` edge factors!
      let rec prodEdges : (r : ℕ) → (hr : r ≤ k) →
          ChebRep lam k (chebR lam) (fun xs =>
            ∏ i : Fin r, nativeHkerKernel lam (xs ⟨i.val, lt_of_lt_of_le i.isLt hr⟩)
              (xs (finCycNext ⟨i.val, lt_of_lt_of_le i.isLt hr⟩)))
        | 0, _ => (ChebRep.const lam k (chebR lam) 1).congr fun _ _ => by simp
        | r + 1, hr =>
            ((prodEdges r (Nat.le_of_succ_le hr)).mul hl hR1
              (edgeRep ⟨r, hr⟩)).congr fun xs _ => by
              rw [Fin.prod_univ_castSucc]; rfl
      ((nativeBCumulant_chebRep hl k).mul hl hR1 (prodEdges k le_rfl)).congr fun xs _ => by
        unfold nativeQCumulantDensity; rfl

/-- Uniform sup bound on `nativeQCumulantDensity hl` on `[-a, a]^k`. -/
theorem nativeQCumulantDensity_abs_le {lam : ℝ} (hl : 0 < lam) {k : ℕ}
    {xs : Fin k → ℝ} (hxs : ∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    |nativeQCumulantDensity hl xs| ≤ (nativeQCumulant_chebRep hl k).norm :=
  (nativeQCumulant_chebRep hl k).eval_abs_le hl (chebR_gt_one hl).le hxs

/-- Coordinatewise Lipschitz bound on `nativeQCumulantDensity hl` on `[-a, a]^k`. -/
theorem nativeQCumulantDensity_lipschitz {lam : ℝ} (hl : 0 < lam) {k : ℕ}
    {xs ys : Fin k → ℝ}
    (hxs : ∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hys : ∀ i : Fin k, ys i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    |nativeQCumulantDensity hl xs - nativeQCumulantDensity hl ys| ≤
      ((1 + 4 / (chebR lam - 1) ^ 2) / bohrRawRadius lam) * (nativeQCumulant_chebRep hl k).norm *
        ∑ i : Fin k, |xs i - ys i| :=
  (nativeQCumulant_chebRep hl k).lipschitz hl (chebR_gt_one hl) hxs hys

/-- **Exponential `q`-Hermite decay of `nativeQCumulantDensity hl`:** for EVERY `k : ℕ` and EVERY
multiindex `ms : Fin k → ℕ`,
`|∫ c_k^Q(xs) ∏ e_{m_i}(xs i) dμ^k| ≤ C_Q(lam, k) · (chebR lam)⁻¹ ^ (∑ m_i)`. -/
theorem nativeQCumulantDensity_qHermite_decay {lam : ℝ} (hl : 0 < lam) {k : ℕ} (ms : Fin k → ℕ) :
    |∫ xs : Fin k → ℝ, nativeQCumulantDensity hl xs *
        (∏ i : Fin k, orthoQHermite lam (ms i) (xs i))
      ∂(Measure.pi fun _ : Fin k => (qLaw hl : Measure ℝ))| ≤
      (nativeQCumulant_chebRep hl k).norm * (chebR lam)⁻¹ ^ (∑ i : Fin k, ms i) :=
  (nativeQCumulant_chebRep hl k).orthoQHermite_inner_le hl (chebR_gt_one hl).le ms

end NativeQCumulants

end SixBirdsBH.Replica.Gravitational.WallChart
