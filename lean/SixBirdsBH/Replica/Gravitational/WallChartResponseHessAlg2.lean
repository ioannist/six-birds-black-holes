import SixBirdsBH.Replica.Gravitational.WallChartResponseHessAlg

/-!
# M4B.3 Multi-Variable `H^s` Banach Algebra, Centroid `O(d₀²)` Bridge, and 1D/4D Transport Operators (`WallChartResponseHessAlg2`)

Supplies the general multi-variable dominating-mixed `H^s` (`3 ≤ s`) Banach-algebra calculus,
the centroid `O(d₀²)` reduction from cell-averaged to pointwise-evaluated native cumulants,
and the two 1D→1D / 2D→1D Poisson-Mehler transport operators (`opM`, `opN`) needed for the
zero-`h`-loss, uniform-in-`θ` Hessian bound in `WallChartResponseHess`:

1. **Section 1 (`k`-Variable Dominating-Mixed `H^s` Banach Algebra, `3 ≤ s`):**
   - `hsKWeight`, `hsKNormSq`, `hsKNorm`, `IsHsK`, `hsKEval`,
   - linearity, conjugation, real part, weighted `ℓ¹` embedding, pointwise evaluation bound,
   - `hsKTensor`, `hsKPerm`, `hsKPad`, `hsKEvalAt`, `hsKMerge`, `hsKPullback`, `hsKMul`,
   - convergent `(1 + C)^{-1/2}` binomial series (`hsKInvSqrt`, `hsKInvSqrt3`, `hsKInvSqrt5`)
     and Lipschitz perturbation (`hsKInvSqrt_sub_le`),
   - coordinate-lifting lemmas `liftOp1_hsK_bound` and `liftOp2_hsK_bound`.
2. **Section 2 (`ChebRep → HsK` Embedding & Centroid `O(d₀²)` Reduction):**
   - `chebRep_to_hsK`: exact `HsK s k` representation of any `ChebRep lam k (chebR lam) f`,
   - `coarseCentroid hl hJ₀ α := cellProbAvg hl hJ₀ α id`,
   - `chebT_deriv2_abs_le` (`|T_p''(u)| ≤ 2 p^4`), `cellProbAvg_chebT_sub_centroid_le` (`O(p^4 d₀²)`),
   - `nativeCumulantCellAvg_sub_centroid_le` (`‖κ_avg - κ_pt‖ ≤ C d₀²` for `1 ≤ r ≤ 12`).
3. **Section 3 (1D & 2D→1D Poisson-Mehler Transport Operators `opM`, `opN`):**
   - `opM`: fixed-`α` 1D operator `H^s → H^s` with bound `C_M θ^{-(s+4)} + C_fine (h+1)^{s+3} d_fine^{1/3}`
     (ZERO `h` factor on `θ^{-(s+4)}`),
   - `opN`: `(x_α, y_a)` 2D→1D operator `H^s ⊗ H^s → H^s` with bound
     `hs1AlgConst lam s + C_N θ^{-(s+3)} d₀^{1/2} + C_fine (h+1)^{s+3} d_fine^{1/3}`
     (UNIFORM IN `θ` AND `h` on the main term via `hs1_diag_bound`!).
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real Polynomial Polynomial.Chebyshev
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

/-! ### Section 1: `k`-Variable Dominating-Mixed `H^s` Banach Algebra (`3 ≤ s`) -/

section MultiVarHsAlg

/-- `k`-variable squared dominating-mixed `H^s` weight `∏_j (n j + 1)^{2s}`. -/
def hsKWeight (s : ℕ) {k : ℕ} (n : Fin k → ℕ) : ℝ :=
  ∏ j : Fin k, ((n j : ℝ) + 1) ^ (2 * s)

theorem hsKWeight_pos (s : ℕ) {k : ℕ} (n : Fin k → ℕ) : 0 < hsKWeight s n :=
  Finset.prod_pos fun _ _ => by positivity

theorem hsKWeight_ge_one (s : ℕ) {k : ℕ} (n : Fin k → ℕ) : 1 ≤ hsKWeight s n := by
  unfold hsKWeight
  refine Finset.induction_on Finset.univ (by simp) fun a S ha ih => ?_
  rw [Finset.prod_insert ha]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))) ih

/-- `k`-variable dominating-mixed `H^s` squared norm. -/
def hsKNormSq (s : ℕ) {k : ℕ} (F : (Fin k → ℕ) → ℂ) : ℝ :=
  ∑' n : Fin k → ℕ, hsKWeight s n * ‖F n‖ ^ 2

/-- `k`-variable dominating-mixed `H^s` norm. -/
def hsKNorm (s : ℕ) {k : ℕ} (F : (Fin k → ℕ) → ℂ) : ℝ :=
  Real.sqrt (hsKNormSq s F)

/-- `k`-variable dominating-mixed `H^s` membership predicate. -/
def IsHsK (s : ℕ) {k : ℕ} (F : (Fin k → ℕ) → ℂ) : Prop :=
  Summable (fun n : Fin k → ℕ => hsKWeight s n * ‖F n‖ ^ 2)

/-- Pointwise evaluation of a `k`-variable `q`-Hermite series at `xs : Fin k → ℝ`. -/
def hsKEval (lam : ℝ) {k : ℕ} (F : (Fin k → ℕ) → ℂ) (xs : Fin k → ℝ) : ℂ :=
  ∑' n : Fin k → ℕ, F n * ∏ j : Fin k, ((orthoQHermite lam (n j) (xs j) : ℝ) : ℂ)

theorem hsKNormSq_nonneg (s : ℕ) {k : ℕ} (F : (Fin k → ℕ) → ℂ) : 0 ≤ hsKNormSq s F :=
  tsum_nonneg fun n => mul_nonneg (hsKWeight_pos s n).le (sq_nonneg _)

theorem hsKNorm_nonneg (s : ℕ) {k : ℕ} (F : (Fin k → ℕ) → ℂ) : 0 ≤ hsKNorm s F :=
  Real.sqrt_nonneg _

theorem hsKNorm_zero (s k : ℕ) : IsHsK s (0 : (Fin k → ℕ) → ℂ) ∧ hsKNorm s (0 : (Fin k → ℕ) → ℂ) = 0 := by
  refine ⟨by simp [IsHsK], ?_⟩
  unfold hsKNorm hsKNormSq; simp

theorem hsK_smul (s : ℕ) {k : ℕ} (c : ℂ) {F : (Fin k → ℕ) → ℂ} (hF : IsHsK s F) :
    IsHsK s (fun n => c * F n) ∧ hsKNorm s (fun n => c * F n) = ‖c‖ * hsKNorm s F := by
  have hrew : (fun n : Fin k → ℕ => hsKWeight s n * ‖c * F n‖ ^ 2) =
      fun n => ‖c‖ ^ 2 * (hsKWeight s n * ‖F n‖ ^ 2) := funext fun n => by
    rw [norm_mul, mul_pow]; ring
  refine ⟨by unfold IsHsK; rw [hrew]; exact hF.mul_left _, ?_⟩
  unfold hsKNorm hsKNormSq
  rw [hrew, tsum_mul_left, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem hsK_neg (s : ℕ) {k : ℕ} {F : (Fin k → ℕ) → ℂ} (hF : IsHsK s F) :
    IsHsK s (fun n => -F n) ∧ hsKNorm s (fun n => -F n) = hsKNorm s F := by
  have h1 := hsK_smul s (-1 : ℂ) hF
  simpa using h1

theorem hsK_conj (s : ℕ) {k : ℕ} {F : (Fin k → ℕ) → ℂ} (hF : IsHsK s F) :
    IsHsK s (fun n => star (F n)) ∧ hsKNorm s (fun n => star (F n)) = hsKNorm s F := by
  have hrew : (fun n : Fin k → ℕ => hsKWeight s n * ‖star (F n)‖ ^ 2) =
      fun n => hsKWeight s n * ‖F n‖ ^ 2 := funext fun n => by rw [norm_star]
  exact ⟨by unfold IsHsK; rw [hrew]; exact hF, by unfold hsKNorm hsKNormSq; rw [hrew]⟩

/-- General countable Cauchy-Schwarz for nonnegative functions on any type `ι`. -/
theorem tsum_mul_le_sqrt_mul_sqrt_any {ι : Type*} {a b : ι → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha : Summable (fun i => a i ^ 2)) (hb : Summable (fun i => b i ^ 2)) :
    Summable (fun i => a i * b i) ∧
    (∑' i, a i * b i) ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
  have hsum : Summable (fun i => a i * b i) :=
    ((ha.add hb).div_const 2).of_nonneg_of_le (fun i => mul_nonneg (ha0 i) (hb0 i))
      fun i => by nlinarith [sq_nonneg (a i - b i)]
  refine ⟨hsum, hsum.tsum_le_of_sum_le fun S => ?_⟩
  have hcs : ∑ i ∈ S, a i * b i ≤ Real.sqrt (∑ i ∈ S, a i ^ 2) * Real.sqrt (∑ i ∈ S, b i ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq S a b
    have hnn : 0 ≤ ∑ i ∈ S, a i * b i := Finset.sum_nonneg fun i _ => mul_nonneg (ha0 i) (hb0 i)
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hnn, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
    exact h1
  exact hcs.trans (mul_le_mul
    (Real.sqrt_le_sqrt (ha.sum_le_tsum S fun _ _ => sq_nonneg _))
    (Real.sqrt_le_sqrt (hb.sum_le_tsum S fun _ _ => sq_nonneg _))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Triangle inequality for `hsKNorm s`. -/
theorem hsK_add (s : ℕ) {k : ℕ} {F G : (Fin k → ℕ) → ℂ} (hF : IsHsK s F) (hG : IsHsK s G) :
    IsHsK s (fun n => F n + G n) ∧ hsKNorm s (fun n => F n + G n) ≤ hsKNorm s F + hsKNorm s G := by
  have hpt : ∀ n : Fin k → ℕ, hsKWeight s n * ‖F n + G n‖ ^ 2 ≤
      2 * (hsKWeight s n * ‖F n‖ ^ 2) + 2 * (hsKWeight s n * ‖G n‖ ^ 2) := fun n => by
    have h1 : ‖F n + G n‖ ^ 2 ≤ (‖F n‖ + ‖G n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    have h2 : (‖F n‖ + ‖G n‖) ^ 2 ≤ 2 * ‖F n‖ ^ 2 + 2 * ‖G n‖ ^ 2 := by nlinarith [sq_nonneg (‖F n‖ - ‖G n‖)]
    have hw := (hsKWeight_pos s n).le
    nlinarith
  have hsum : IsHsK s (fun n => F n + G n) :=
    ((hF.mul_left 2).add (hG.mul_left 2)).of_nonneg_of_le
      (fun n => mul_nonneg (hsKWeight_pos s n).le (sq_nonneg _)) hpt
  refine ⟨hsum, ?_⟩
  let a (n : Fin k → ℕ) : ℝ := Real.sqrt (hsKWeight s n) * ‖F n‖
  let b (n : Fin k → ℕ) : ℝ := Real.sqrt (hsKWeight s n) * ‖G n‖
  have ha_sq : Summable (fun n => a n ^ 2) := hF.congr fun n => by
    dsimp only [a]; rw [mul_pow, Real.sq_sqrt (hsKWeight_pos s n).le]
  have hb_sq : Summable (fun n => b n ^ 2) := hG.congr fun n => by
    dsimp only [b]; rw [mul_pow, Real.sq_sqrt (hsKWeight_pos s n).le]
  have hcs := tsum_mul_le_sqrt_mul_sqrt_any (fun _ => by dsimp only [a]; positivity)
    (fun _ => by dsimp only [b]; positivity) ha_sq hb_sq
  have hle : ∀ n : Fin k → ℕ, hsKWeight s n * ‖F n + G n‖ ^ 2 ≤ a n ^ 2 + 2 * (a n * b n) + b n ^ 2 := fun n => by
    have h1 : ‖F n + G n‖ ^ 2 ≤ (‖F n‖ + ‖G n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    have hw := (hsKWeight_pos s n).le
    have hsqw : Real.sqrt (hsKWeight s n) ^ 2 = hsKWeight s n := Real.sq_sqrt hw
    dsimp only [a, b]
    have h2 : hsKWeight s n * ‖F n + G n‖ ^ 2 ≤ hsKWeight s n * (‖F n‖ + ‖G n‖) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 hw
    have heq : (Real.sqrt (hsKWeight s n) * ‖F n‖) ^ 2 +
        2 * (Real.sqrt (hsKWeight s n) * ‖F n‖ * (Real.sqrt (hsKWeight s n) * ‖G n‖)) +
        (Real.sqrt (hsKWeight s n) * ‖G n‖) ^ 2 = hsKWeight s n * (‖F n‖ + ‖G n‖) ^ 2 := by
      calc _ = Real.sqrt (hsKWeight s n) ^ 2 * (‖F n‖ + ‖G n‖) ^ 2 := by ring
        _ = hsKWeight s n * (‖F n‖ + ‖G n‖) ^ 2 := by rw [hsqw]
    linarith
  have hrhs : Summable (fun n => a n ^ 2 + 2 * (a n * b n) + b n ^ 2) :=
    (ha_sq.add (hcs.1.mul_left 2)).add hb_sq
  have hsq : hsKNormSq s (fun n => F n + G n) ≤ (hsKNorm s F + hsKNorm s G) ^ 2 := by
    calc hsKNormSq s (fun n => F n + G n)
        ≤ ∑' n, (a n ^ 2 + 2 * (a n * b n) + b n ^ 2) := Summable.tsum_le_tsum hle hsum hrhs
      _ = (∑' n, a n ^ 2) + 2 * (∑' n, a n * b n) + (∑' n, b n ^ 2) := by
          rw [Summable.tsum_add (ha_sq.add (hcs.1.mul_left 2)) hb_sq,
            Summable.tsum_add ha_sq (hcs.1.mul_left 2), tsum_mul_left]
      _ ≤ (∑' n, a n ^ 2) + 2 * (Real.sqrt (∑' n, a n ^ 2) * Real.sqrt (∑' n, b n ^ 2)) + (∑' n, b n ^ 2) := by
          linarith [hcs.2]
      _ = (Real.sqrt (∑' n, a n ^ 2) + Real.sqrt (∑' n, b n ^ 2)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _),
            Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]; ring
      _ = (hsKNorm s F + hsKNorm s G) ^ 2 := by
          have ha_eq : (∑' n, a n ^ 2) = hsKNormSq s F := tsum_congr fun n => by
            dsimp only [a]; rw [mul_pow, Real.sq_sqrt (hsKWeight_pos s n).le]
          have hb_eq : (∑' n, b n ^ 2) = hsKNormSq s G := tsum_congr fun n => by
            dsimp only [b]; rw [mul_pow, Real.sq_sqrt (hsKWeight_pos s n).le]
          rw [ha_eq, hb_eq]; rfl
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg (hsKNorm_nonneg s F) (hsKNorm_nonneg s G)))

theorem hsK_sub (s : ℕ) {k : ℕ} {F G : (Fin k → ℕ) → ℂ} (hF : IsHsK s F) (hG : IsHsK s G) :
    IsHsK s (fun n => F n - G n) ∧ hsKNorm s (fun n => F n - G n) ≤ hsKNorm s F + hsKNorm s G := by
  have h1 := hsK_add s hF (hsK_neg s hG).1
  rw [(hsK_neg s hG).2] at h1
  simpa only [sub_eq_add_neg] using h1

/-- Finite sum triangle inequality for `hsKNorm s`. -/
theorem hsK_finset_sum {ι : Type*} (S : Finset ι) (s : ℕ) {k : ℕ} (f : ι → (Fin k → ℕ) → ℂ)
    (hf : ∀ i ∈ S, IsHsK s (f i)) :
    IsHsK s (fun n => ∑ i ∈ S, f i n) ∧
    hsKNorm s (fun n => ∑ i ∈ S, f i n) ≤ ∑ i ∈ S, hsKNorm s (f i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨(hsKNorm_zero s k).1, (hsKNorm_zero s k).2.le⟩
  | @insert a T ha ih =>
    obtain ⟨hT_sum, hT_le⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ha_sum := hf a (Finset.mem_insert_self a T)
    have hadd := hsK_add s ha_sum hT_sum
    have hfn : (fun n => ∑ i ∈ insert a T, f i n) = fun n => f a n + ∑ i ∈ T, f i n :=
      funext fun n => Finset.sum_insert ha
    rw [hfn, Finset.sum_insert ha]
    exact ⟨hadd.1, hadd.2.trans (add_le_add le_rfl hT_le)⟩

/-- Real-part projection `n ↦ (F n + star (F n)) / 2` in `HsK s k` (valid since `orthoQHermite` is real!). -/
def hsKRe {k : ℕ} (F : (Fin k → ℕ) → ℂ) (n : Fin k → ℕ) : ℂ :=
  (F n + star (F n)) / 2

theorem hsK_re (s : ℕ) {k : ℕ} {F : (Fin k → ℕ) → ℂ} (hF : IsHsK s F) :
    IsHsK s (hsKRe F) ∧ hsKNorm s (hsKRe F) ≤ hsKNorm s F := by
  have hc := hsK_conj s hF
  have ha := hsK_add s hF hc.1
  have hsm := hsK_smul s ((2 : ℂ)⁻¹) ha.1
  have hfn : hsKRe F = fun n => (2 : ℂ)⁻¹ * (F n + star (F n)) := funext fun n => by
    unfold hsKRe; rw [div_eq_inv_mul]
  rw [hfn]
  refine ⟨hsm.1, ?_⟩
  rw [hsm.2, show ‖(2 : ℂ)⁻¹‖ = 2⁻¹ by norm_num]
  linarith [ha.2, hc.2]

/-- Constant function `c` in `HsK s k` (supported on `n = 0`). -/
def hsKConst {k : ℕ} (c : ℂ) (n : Fin k → ℕ) : ℂ :=
  if n = 0 then c else 0

theorem hsK_const (s k : ℕ) (c : ℂ) :
    IsHsK s (hsKConst (k := k) c) ∧ hsKNorm s (hsKConst (k := k) c) = ‖c‖ := by
  have hfin : ∀ n : Fin k → ℕ, n ∉ ({0} : Finset (Fin k → ℕ)) →
      hsKWeight s n * ‖hsKConst c n‖ ^ 2 = 0 := fun n hn => by
    have hne : n ≠ 0 := by simpa using hn
    simp [hsKConst, hne]
  refine ⟨summable_of_ne_finset_zero hfin, ?_⟩
  unfold hsKNorm hsKNormSq
  rw [tsum_eq_sum hfin, Finset.sum_singleton]
  have hw0 : hsKWeight s (0 : Fin k → ℕ) = 1 := by unfold hsKWeight; simp
  rw [hw0, one_mul, hsKConst, if_pos rfl, Real.sqrt_sq (norm_nonneg _)]

theorem hsKEval_const (lam : ℝ) {k : ℕ} (c : ℂ) (xs : Fin k → ℝ) :
    hsKEval lam (hsKConst (k := k) c) xs = c := by
  unfold hsKEval
  rw [tsum_eq_single (0 : Fin k → ℕ) fun n hne => by simp [hsKConst, hne]]
  simp [hsKConst, orthoQHermite_zero]

/-- Product-of-`inv_succ_sq` summability on `Fin k → ℕ` with `tsum ≤ 2^k`. -/
theorem tsum_prod_inv_succ_sq_le (k : ℕ) :
    Summable (fun n : Fin k → ℕ => ∏ j : Fin k, (((n j : ℝ) + 1) ^ 2)⁻¹) ∧
    (∑' n : Fin k → ℕ, ∏ j : Fin k, (((n j : ℝ) + 1) ^ 2)⁻¹) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero =>
    haveI : Unique (Fin 0 → ℕ) := inferInstance
    refine ⟨Summable.of_finite, ?_⟩
    rw [tsum_eq_single (0 : Fin 0 → ℕ) fun x hx => (hx (Subsingleton.elim _ _)).elim]; simp
  | succ m ih =>
    let e : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) := Fin.consEquiv (fun _ => ℕ) |>.symm
    have hprod := tsum_inv_succ_sq_le_two.1.mul_of_nonneg ih.1 (fun _ => by positivity)
      (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
    have hrew : ∀ n : Fin (m + 1) → ℕ, (∏ j : Fin (m + 1), (((n j : ℝ) + 1) ^ 2)⁻¹) =
        ((((e n).1 : ℝ) + 1) ^ 2)⁻¹ * ∏ j : Fin m, ((((e n).2 j : ℝ) + 1) ^ 2)⁻¹ := fun n => by
      dsimp only [e]; rw [Fin.prod_univ_succ]; rfl
    refine ⟨(hprod.comp_injective e.injective).congr fun n => (hrew n).symm, ?_⟩
    simp_rw [hrew]
    rw [Equiv.tsum_eq e (fun p : ℕ × (Fin m → ℕ) => (((p.1 : ℝ) + 1) ^ 2)⁻¹ * ∏ j : Fin m, (((p.2 j : ℝ) + 1) ^ 2)⁻¹),
      ← tsum_mul_tsum_of_summable_norm tsum_inv_succ_sq_le_two.1.norm ih.1.norm, pow_succ']
    exact mul_le_mul tsum_inv_succ_sq_le_two.2 ih.2
      (tsum_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity) (by norm_num)

/-- Weighted `ℓ¹` embedding for `IsHsK s F` (`d + 1 ≤ s`):
`∑' n, (∏ j, (n j + 1)^d) * ‖F n‖ ≤ (√2)^k * hsKNorm s F`. -/
theorem hsK_weighted_l1_le {s d k : ℕ} (hds : d + 1 ≤ s) {F : (Fin k → ℕ) → ℂ} (hF : IsHsK s F) :
    Summable (fun n : Fin k → ℕ => (∏ j : Fin k, ((n j : ℝ) + 1) ^ d) * ‖F n‖) ∧
    (∑' n : Fin k → ℕ, (∏ j : Fin k, ((n j : ℝ) + 1) ^ d) * ‖F n‖) ≤
      (Real.sqrt 2) ^ k * hsKNorm s F := by
  let a (n : Fin k → ℕ) : ℝ := ∏ j : Fin k, (((n j : ℝ) + 1) ^ (s - d))⁻¹
  let b (n : Fin k → ℕ) : ℝ := (∏ j : Fin k, ((n j : ℝ) + 1) ^ s) * ‖F n‖
  have ha_sq_le : ∀ n : Fin k → ℕ, a n ^ 2 ≤ ∏ j : Fin k, (((n j : ℝ) + 1) ^ 2)⁻¹ := fun n => by
    dsimp only [a]; rw [← Finset.prod_pow]
    refine Finset.prod_le_prod (fun _ _ => sq_nonneg _) fun j _ => ?_
    rw [inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (n j)]) (by omega))
  have ha_sq : Summable (fun n => a n ^ 2) :=
    (tsum_prod_inv_succ_sq_le k).1.of_nonneg_of_le (fun _ => sq_nonneg _) ha_sq_le
  have hb_sq_eq : ∀ n : Fin k → ℕ, b n ^ 2 = hsKWeight s n * ‖F n‖ ^ 2 := fun n => by
    dsimp only [b]; unfold hsKWeight
    rw [mul_pow, ← Finset.prod_pow]
    congr 1; refine Finset.prod_congr rfl fun j _ => by rw [← pow_mul, mul_comm s 2]
  have hb_sq : Summable (fun n => b n ^ 2) := hF.congr fun n => (hb_sq_eq n).symm
  have hcs := tsum_mul_le_sqrt_mul_sqrt_any
    (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
    (fun _ => mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (norm_nonneg _)) ha_sq hb_sq
  have hrew : (fun n : Fin k → ℕ => (∏ j : Fin k, ((n j : ℝ) + 1) ^ d) * ‖F n‖) = fun n => a n * b n := by
    funext n; dsimp only [a, b]
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun j _ => ?_
    have hpos : (0 : ℝ) < (n j : ℝ) + 1 := by positivity
    have hpow : ((n j : ℝ) + 1) ^ s = ((n j : ℝ) + 1) ^ (s - d) * ((n j : ℝ) + 1) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow]; field_simp [hpos.ne']
  rw [hrew]
  refine ⟨hcs.1, hcs.2.trans ?_⟩
  have ha_tsum : (∑' n, a n ^ 2) ≤ (2 : ℝ) ^ k :=
    (Summable.tsum_le_tsum ha_sq_le ha_sq (tsum_prod_inv_succ_sq_le k).1).trans (tsum_prod_inv_succ_sq_le k).2
  have hb_tsum : (∑' n, b n ^ 2) = hsKNormSq s F := tsum_congr hb_sq_eq
  rw [hb_tsum]
  have hsq2 : ∀ n : ℕ, Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := fun n => by
    induction n with
    | zero => simp
    | succ m ihm => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ihm]
  exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt ha_tsum).trans_eq (hsq2 k)) (hsKNorm_nonneg s F)

/-- Pointwise evaluation bound for `IsHsK s F` (`2 ≤ s`) on `[-a, a]^k`. -/
theorem hsK_eval_le {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 2 ≤ s) {F : (Fin k → ℕ) → ℂ} (hF : IsHsK s F)
    {xs : Fin k → ℝ} (hxs : ∀ j, xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    Summable (fun n : Fin k → ℕ => F n * ∏ j : Fin k, ((orthoQHermite lam (n j) (xs j) : ℝ) : ℂ)) ∧
    ‖hsKEval lam F xs‖ ≤ (Real.sqrt 2 * qHermiteConst lam) ^ k * hsKNorm s F := by
  have hBq := qHermiteConst_pos hl
  have hl1 := hsK_weighted_l1_le (d := 1) (by omega) hF
  have hpt : ∀ n : Fin k → ℕ,
      ‖F n * ∏ j : Fin k, ((orthoQHermite lam (n j) (xs j) : ℝ) : ℂ)‖ ≤
        (qHermiteConst lam) ^ k * ((∏ j : Fin k, ((n j : ℝ) + 1) ^ 1) * ‖F n‖) := fun n => by
    rw [norm_mul, norm_prod]
    have hp : (∏ j : Fin k, ‖((orthoQHermite lam (n j) (xs j) : ℝ) : ℂ)‖) ≤
        (qHermiteConst lam) ^ k * ∏ j : Fin k, ((n j : ℝ) + 1) ^ 1 := by
      calc ∏ j : Fin k, ‖((orthoQHermite lam (n j) (xs j) : ℝ) : ℂ)‖
          ≤ ∏ j : Fin k, (qHermiteConst lam * ((n j : ℝ) + 1)) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => by
              rw [Complex.norm_real, Real.norm_eq_abs]; exact orthoQHermite_abs_le hl (n j) (hxs j)
        _ = (qHermiteConst lam) ^ k * ∏ j : Fin k, ((n j : ℝ) + 1) ^ 1 := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]; simp [pow_one]
    calc ‖F n‖ * ∏ j : Fin k, ‖((orthoQHermite lam (n j) (xs j) : ℝ) : ℂ)‖
        ≤ ‖F n‖ * ((qHermiteConst lam) ^ k * ∏ j : Fin k, ((n j : ℝ) + 1) ^ 1) :=
          mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = (qHermiteConst lam) ^ k * ((∏ j : Fin k, ((n j : ℝ) + 1) ^ 1) * ‖F n‖) := by ring
  have hdom : Summable (fun n : Fin k → ℕ => (qHermiteConst lam) ^ k * ((∏ j : Fin k, ((n j : ℝ) + 1) ^ 1) * ‖F n‖)) :=
    hl1.1.mul_left _
  have hsum : Summable (fun n : Fin k → ℕ => F n * ∏ j : Fin k, ((orthoQHermite lam (n j) (xs j) : ℝ) : ℂ)) :=
    Summable.of_norm_bounded hdom hpt
  refine ⟨hsum, ?_⟩
  unfold hsKEval
  calc ‖∑' n, F n * ∏ j, ((orthoQHermite lam (n j) (xs j) : ℝ) : ℂ)‖
      ≤ ∑' n, ‖F n * ∏ j, ((orthoQHermite lam (n j) (xs j) : ℝ) : ℂ)‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n, (qHermiteConst lam) ^ k * ((∏ j, ((n j : ℝ) + 1) ^ 1) * ‖F n‖) :=
        Summable.tsum_le_tsum hpt hsum.norm hdom
    _ = (qHermiteConst lam) ^ k * ∑' n, (∏ j, ((n j : ℝ) + 1) ^ 1) * ‖F n‖ := tsum_mul_left
    _ ≤ (qHermiteConst lam) ^ k * ((Real.sqrt 2) ^ k * hsKNorm s F) :=
        mul_le_mul_of_nonneg_left hl1.2 (by positivity)
    _ = (Real.sqrt 2 * qHermiteConst lam) ^ k * hsKNorm s F := by rw [mul_pow]; ring

theorem hsKEval_add {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 2 ≤ s) {F G : (Fin k → ℕ) → ℂ}
    (hF : IsHsK s F) (hG : IsHsK s G)
    {xs : Fin k → ℝ} (hxs : ∀ j, xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    hsKEval lam (fun n => F n + G n) xs = hsKEval lam F xs + hsKEval lam G xs := by
  unfold hsKEval
  have h1 := (hsK_eval_le hl hs hF hxs).1
  have h2 := (hsK_eval_le hl hs hG hxs).1
  simp_rw [add_mul]
  exact Summable.tsum_add h1 h2

theorem hsKEval_sub {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 2 ≤ s) {F G : (Fin k → ℕ) → ℂ}
    (hF : IsHsK s F) (hG : IsHsK s G)
    {xs : Fin k → ℝ} (hxs : ∀ j, xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    hsKEval lam (fun n => F n - G n) xs = hsKEval lam F xs - hsKEval lam G xs := by
  unfold hsKEval
  have h1 := (hsK_eval_le hl hs hF hxs).1
  have h2 := (hsK_eval_le hl hs hG hxs).1
  simp_rw [sub_mul]
  exact Summable.tsum_sub h1 h2

theorem hsKEval_smul (lam : ℝ) {k : ℕ} (c : ℂ) (F : (Fin k → ℕ) → ℂ) (xs : Fin k → ℝ) :
    hsKEval lam (fun n => c * F n) xs = c * hsKEval lam F xs := by
  unfold hsKEval; simp_rw [mul_assoc]; exact tsum_mul_left

theorem hsKEval_conj {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 2 ≤ s) {F : (Fin k → ℕ) → ℂ}
    (hF : IsHsK s F) {xs : Fin k → ℝ} (hxs : ∀ j, xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    hsKEval lam (fun n => star (F n)) xs = star (hsKEval lam F xs) := by
  unfold hsKEval
  have h1 := (hsK_eval_le hl hs hF hxs).1
  have hconj := (Complex.conjCLE.continuous.tendsto _).comp h1.hasSum
  have hrew : (fun n : Fin k → ℕ => star (F n) * ∏ j : Fin k, ((orthoQHermite lam (n j) (xs j) : ℝ) : ℂ)) =
      fun n => Complex.conjCLE (F n * ∏ j : Fin k, ((orthoQHermite lam (n j) (xs j) : ℝ) : ℂ)) := by
    funext n; simp only [Complex.conjCLE_apply, map_mul, map_prod, Complex.conj_ofReal]; rfl
  rw [hrew]
  exact Complex.conjCLE.map_tsum.symm

theorem hsKEval_re {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 2 ≤ s) {F : (Fin k → ℕ) → ℂ}
    (hF : IsHsK s F) {xs : Fin k → ℝ} (hxs : ∀ j, xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    hsKEval lam (hsKRe F) xs = (((hsKEval lam F xs).re : ℝ) : ℂ) := by
  have hfn : hsKRe F = fun n => (2 : ℂ)⁻¹ * (F n + star (F n)) := funext fun n => by
    unfold hsKRe; rw [div_eq_inv_mul]
  rw [hfn, hsKEval_smul, hsKEval_add hl hs hF (hsK_conj s hF).1 hxs, hsKEval_conj hl hs hF hxs]
  rw [Complex.star_def, Complex.add_conj]
  push_cast; ring

theorem hsKEval_finset_sum {ι : Type*} (S : Finset ι) {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 2 ≤ s)
    (f : ι → (Fin k → ℕ) → ℂ) (hf : ∀ i ∈ S, IsHsK s (f i))
    {xs : Fin k → ℝ} (hxs : ∀ j, xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    hsKEval lam (fun n => ∑ i ∈ S, f i n) xs = ∑ i ∈ S, hsKEval lam (f i) xs := by
  induction S using Finset.induction_on with
  | empty => simp [hsKEval]
  | @insert a T ha ih =>
    have ha_sum := hf a (Finset.mem_insert_self a T)
    have hT_sum := (hsK_finset_sum T s f fun i hi => hf i (Finset.mem_insert_of_mem hi)).1
    have hfn : (fun n => ∑ i ∈ insert a T, f i n) = fun n => f a n + ∑ i ∈ T, f i n :=
      funext fun n => Finset.sum_insert ha
    rw [hfn, hsKEval_add hl hs ha_sum hT_sum hxs, ih fun i hi => hf i (Finset.mem_insert_of_mem hi),
      Finset.sum_insert ha]

/-- Reindexing `F : (Fin k → ℕ) → ℂ` by an equivalence `e : Fin k' ≃ Fin k`. -/
def hsKReindex {k k' : ℕ} (e : Fin k' ≃ Fin k) (F : (Fin k → ℕ) → ℂ) (n : Fin k' → ℕ) : ℂ :=
  F (n ∘ e.symm)

theorem hsK_reindex (s : ℕ) {k k' : ℕ} (e : Fin k' ≃ Fin k) {F : (Fin k → ℕ) → ℂ} (hF : IsHsK s F) :
    IsHsK s (hsKReindex e F) ∧ hsKNorm s (hsKReindex e F) = hsKNorm s F := by
  let E : (Fin k' → ℕ) ≃ (Fin k → ℕ) := Equiv.piCongrLeft' (fun _ => ℕ) e
  have hE : ∀ n : Fin k' → ℕ, E n = n ∘ e.symm := fun n => by
    funext j; simp [E, Equiv.piCongrLeft']
  have hwt : ∀ n : Fin k' → ℕ, hsKWeight s n = hsKWeight s (E n) := fun n => by
    unfold hsKWeight; rw [hE]; exact (Equiv.prod_comp e.symm _).symm
  have hrew : ∀ n : Fin k' → ℕ, hsKWeight s n * ‖hsKReindex e F n‖ ^ 2 =
      hsKWeight s (E n) * ‖F (E n)‖ ^ 2 := fun n => by
    dsimp only [hsKReindex]; rw [hwt n, hE n]
  refine ⟨by unfold IsHsK; exact (hF.comp_injective E.injective).congr fun n => (hrew n).symm, ?_⟩
  unfold hsKNorm hsKNormSq; simp_rw [hrew]
  rw [Equiv.tsum_eq E (fun m : Fin k → ℕ => hsKWeight s m * ‖F m‖ ^ 2)]

theorem hsKEval_reindex (lam : ℝ) {k k' : ℕ} (e : Fin k' ≃ Fin k) (F : (Fin k → ℕ) → ℂ)
    (xs : Fin k' → ℝ) :
    hsKEval lam (hsKReindex e F) xs = hsKEval lam F (xs ∘ e.symm) := by
  let E : (Fin k' → ℕ) ≃ (Fin k → ℕ) := Equiv.piCongrLeft' (fun _ => ℕ) e
  have hE : ∀ n : Fin k' → ℕ, E n = n ∘ e.symm := fun n => by
    funext j; simp [E, Equiv.piCongrLeft']
  unfold hsKEval
  have hrew : ∀ n : Fin k' → ℕ, hsKReindex e F n * ∏ j : Fin k', ((orthoQHermite lam (n j) (xs j) : ℝ) : ℂ) =
      F (E n) * ∏ j : Fin k, ((orthoQHermite lam (E n j) ((xs ∘ e.symm) j) : ℝ) : ℂ) := fun n => by
    dsimp only [hsKReindex]; rw [hE n]
    congr 1; exact (Equiv.prod_comp e.symm _).symm
  simp_rw [hrew]
  rw [Equiv.tsum_eq E (fun m : Fin k → ℕ => F m * ∏ j : Fin k, ((orthoQHermite lam (m j) ((xs ∘ e.symm) j) : ℝ) : ℂ))]

/-- Tensor product of `F : (Fin k₁ → ℕ) → ℂ` and `G : (Fin k₂ → ℕ) → ℂ` on `Fin (k₁ + k₂)`. -/
def hsKTensor {k₁ k₂ : ℕ} (F : (Fin k₁ → ℕ) → ℂ) (G : (Fin k₂ → ℕ) → ℂ)
    (n : Fin (k₁ + k₂) → ℕ) : ℂ :=
  F (fun i => n (Fin.castAdd k₂ i)) * G (fun j => n (Fin.natAdd k₁ j))

theorem hsK_tensor (s : ℕ) {k₁ k₂ : ℕ} {F : (Fin k₁ → ℕ) → ℂ} {G : (Fin k₂ → ℕ) → ℂ}
    (hF : IsHsK s F) (hG : IsHsK s G) :
    IsHsK s (hsKTensor F G) ∧ hsKNorm s (hsKTensor F G) = hsKNorm s F * hsKNorm s G := by
  let E : (Fin (k₁ + k₂) → ℕ) ≃ (Fin k₁ → ℕ) × (Fin k₂ → ℕ) :=
    { toFun := fun n => (fun i => n (Fin.castAdd k₂ i), fun j => n (Fin.natAdd k₁ j))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun n => by
        funext r; dsimp only; by_cases hr : r.val < k₁
        · have : r = Fin.castAdd k₂ ⟨r.val, hr⟩ := Fin.ext rfl
          rw [this, Fin.append_left]
        · have : r = Fin.natAdd k₁ ⟨r.val - k₁, by omega⟩ := Fin.ext (by simp; omega)
          rw [this, Fin.append_right]
      right_inv := fun p => by
        ext i
        · simp [Fin.append_left]
        · simp [Fin.append_right] }
  have hwt : ∀ n : Fin (k₁ + k₂) → ℕ, hsKWeight s n = hsKWeight s (E n).1 * hsKWeight s (E n).2 := fun n => by
    unfold hsKWeight; exact Fin.prod_univ_add (fun r => ((n r : ℝ) + 1) ^ (2 * s))
  have hprod := hF.mul_of_nonneg hG
    (fun m => mul_nonneg (hsKWeight_pos s m).le (sq_nonneg _))
    (fun m => mul_nonneg (hsKWeight_pos s m).le (sq_nonneg _))
  have hrew : ∀ n : Fin (k₁ + k₂) → ℕ, hsKWeight s n * ‖hsKTensor F G n‖ ^ 2 =
      (hsKWeight s (E n).1 * ‖F (E n).1‖ ^ 2) * (hsKWeight s (E n).2 * ‖G (E n).2‖ ^ 2) := fun n => by
    have hE1 : (E n).1 = fun i => n (Fin.castAdd k₂ i) := rfl
    have hE2 : (E n).2 = fun j => n (Fin.natAdd k₁ j) := rfl
    rw [hwt n, hE1, hE2]; dsimp only [hsKTensor]; rw [norm_mul, mul_pow]; ring
  refine ⟨by unfold IsHsK; exact (hprod.comp_injective E.injective).congr fun n => (hrew n).symm, ?_⟩
  unfold hsKNorm hsKNormSq
  simp_rw [hrew]
  rw [Equiv.tsum_eq E (fun p : (Fin k₁ → ℕ) × (Fin k₂ → ℕ) => (hsKWeight s p.1 * ‖F p.1‖ ^ 2) * (hsKWeight s p.2 * ‖G p.2‖ ^ 2)),
    ← tsum_mul_tsum_of_summable_norm hF.norm hG.norm,
    Real.sqrt_mul (tsum_nonneg fun m => mul_nonneg (hsKWeight_pos s m).le (sq_nonneg _))]

theorem hsKEval_tensor {lam : ℝ} (hl : 0 < lam) {s k₁ k₂ : ℕ} (hs : 2 ≤ s)
    {F : (Fin k₁ → ℕ) → ℂ} {G : (Fin k₂ → ℕ) → ℂ} (hF : IsHsK s F) (hG : IsHsK s G)
    {xs : Fin (k₁ + k₂) → ℝ} (hxs : ∀ j, xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    hsKEval lam (hsKTensor F G) xs =
      hsKEval lam F (fun i => xs (Fin.castAdd k₂ i)) * hsKEval lam G (fun j => xs (Fin.natAdd k₁ j)) := by
  let E : (Fin (k₁ + k₂) → ℕ) ≃ (Fin k₁ → ℕ) × (Fin k₂ → ℕ) :=
    { toFun := fun n => (fun i => n (Fin.castAdd k₂ i), fun j => n (Fin.natAdd k₁ j))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun n => by
        funext r; dsimp only; by_cases hr : r.val < k₁
        · have : r = Fin.castAdd k₂ ⟨r.val, hr⟩ := Fin.ext rfl
          rw [this, Fin.append_left]
        · have : r = Fin.natAdd k₁ ⟨r.val - k₁, by omega⟩ := Fin.ext (by simp; omega)
          rw [this, Fin.append_right]
      right_inv := fun p => by
        ext i
        · simp [Fin.append_left]
        · simp [Fin.append_right] }
  let xs₁ : Fin k₁ → ℝ := fun i => xs (Fin.castAdd k₂ i)
  let xs₂ : Fin k₂ → ℝ := fun j => xs (Fin.natAdd k₁ j)
  have h1 := (hsK_eval_le hl hs hF fun i => hxs (Fin.castAdd k₂ i)).1
  have h2 := (hsK_eval_le hl hs hG fun j => hxs (Fin.natAdd k₁ j)).1
  unfold hsKEval
  have hrew : ∀ n : Fin (k₁ + k₂) → ℕ, hsKTensor F G n * ∏ r : Fin (k₁ + k₂), ((orthoQHermite lam (n r) (xs r) : ℝ) : ℂ) =
      (F (E n).1 * ∏ i : Fin k₁, ((orthoQHermite lam ((E n).1 i) (xs₁ i) : ℝ) : ℂ)) *
      (G (E n).2 * ∏ j : Fin k₂, ((orthoQHermite lam ((E n).2 j) (xs₂ j) : ℝ) : ℂ)) := fun n => by
    have hE1 : (E n).1 = fun i => n (Fin.castAdd k₂ i) := rfl
    have hE2 : (E n).2 = fun j => n (Fin.natAdd k₁ j) := rfl
    rw [hE1, hE2, Fin.prod_univ_add (fun r : Fin (k₁ + k₂) => ((orthoQHermite lam (n r) (xs r) : ℝ) : ℂ))]
    dsimp only [hsKTensor, xs₁, xs₂]; ring
  simp_rw [hrew]
  rw [Equiv.tsum_eq E (fun p : (Fin k₁ → ℕ) × (Fin k₂ → ℕ) =>
    (F p.1 * ∏ i : Fin k₁, ((orthoQHermite lam (p.1 i) (xs₁ i) : ℝ) : ℂ)) *
    (G p.2 * ∏ j : Fin k₂, ((orthoQHermite lam (p.2 j) (xs₂ j) : ℝ) : ℂ)))]
  exact (tsum_mul_tsum_of_summable_norm h1.norm h2.norm).symm

/-- Splitting `Fin (k + 1) → ℕ` into `(head, tail)`. -/
def finConsNatEquiv (k : ℕ) : (Fin (k + 1) → ℕ) ≃ ℕ × (Fin k → ℕ) :=
  (Fin.consEquiv (fun _ => ℕ)).symm

/-- Splitting `Fin (k + 2) → ℕ` into `(n 0, n 1, tail)`. -/
def finCons2NatEquiv (k : ℕ) : (Fin (k + 2) → ℕ) ≃ (ℕ × ℕ) × (Fin k → ℕ) :=
  (finConsNatEquiv (k + 1)).trans ((Equiv.refl ℕ).prodCongr (finConsNatEquiv k)) |>.trans (Equiv.prodAssoc _ _ _).symm

/-- **Universal 1-Coordinate Operator Lift (`Hs1 → Hs1` lifted to coordinate `0` of `HsK s (k + 1)`):**
if `T : (ℕ → ℂ) → (ℕ → ℂ)` maps `IsHs1 s` into `IsHs1 s` with norm `≤ B`, then applying `T`
on coordinate `0` maps `IsHsK s` into `IsHsK s` with norm `≤ B`! -/
def liftOp1 {k : ℕ} (T : (ℕ → ℂ) → (ℕ → ℂ)) (F : (Fin (k + 1) → ℕ) → ℂ)
    (n : Fin (k + 1) → ℕ) : ℂ :=
  T (fun m => F (Fin.cons m (fun j => n j.succ))) (n 0)

theorem liftOp1_hsK_bound {s k : ℕ} (T : (ℕ → ℂ) → (ℕ → ℂ)) {B : ℝ} (hB : 0 ≤ B)
    (hT : ∀ f : ℕ → ℂ, IsHs1 s f → IsHs1 s (T f) ∧ hs1Norm s (T f) ≤ B * hs1Norm s f)
    {F : (Fin (k + 1) → ℕ) → ℂ} (hF : IsHsK s F) :
    IsHsK s (liftOp1 T F) ∧ hsKNorm s (liftOp1 T F) ≤ B * hsKNorm s F := by
  let E := finConsNatEquiv k
  have hwt : ∀ (m : ℕ) (tail : Fin k → ℕ), hsKWeight s (Fin.cons m tail) = ((m : ℝ) + 1) ^ (2 * s) * hsKWeight s tail := by
    intro m tail; unfold hsKWeight; rw [Fin.prod_univ_succ]; simp
  have hF_prod : Summable (fun p : (Fin k → ℕ) × ℕ =>
      hsKWeight s p.1 * (((p.2 : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons p.2 p.1)‖ ^ 2)) := by
    let E' := E.trans (Equiv.prodComm ℕ (Fin k → ℕ))
    have hrew : (fun p : (Fin k → ℕ) × ℕ => hsKWeight s p.1 * (((p.2 : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons p.2 p.1)‖ ^ 2)) =
        (fun n : Fin (k + 1) → ℕ => hsKWeight s n * ‖F n‖ ^ 2) ∘ E'.symm := by
      funext p; dsimp only [Function.comp_apply, E', E, finConsNatEquiv]
      change hsKWeight s p.1 * (((p.2 : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons p.2 p.1)‖ ^ 2) =
        hsKWeight s (Fin.cons p.2 p.1) * ‖F (Fin.cons p.2 p.1)‖ ^ 2
      rw [hwt]; ring
    rw [hrew]; exact hF.comp_injective E'.symm.injective
  have hF_split := (summable_prod_of_nonneg (fun p => by
    have := hsKWeight_pos s p.1; positivity)).mp hF_prod
  have hslice : ∀ tail : Fin k → ℕ, IsHs1 s (fun m => F (Fin.cons m tail)) := fun tail => by
    have h1 := hF_split.1 tail
    have hw := hsKWeight_pos s tail
    exact (h1.mul_left (hsKWeight s tail)⁻¹).congr fun m => by
      dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
  have hTF_prod : Summable (fun p : (Fin k → ℕ) × ℕ =>
      hsKWeight s p.1 * (((p.2 : ℝ) + 1) ^ (2 * s) * ‖T (fun m => F (Fin.cons m p.1)) p.2‖ ^ 2)) := by
    rw [summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.1; positivity)]
    refine ⟨fun tail => (hT _ (hslice tail)).1.mul_left (hsKWeight s tail), ?_⟩
    refine (hF_split.2.mul_left (B ^ 2)).of_nonneg_of_le (fun tail => tsum_nonneg fun m => by
      have := hsKWeight_pos s tail; positivity) fun tail => ?_
    dsimp only; rw [tsum_mul_left, tsum_mul_left]
    have hsq : hs1NormSq s (T (fun m => F (Fin.cons m tail))) ≤ B ^ 2 * hs1NormSq s (fun m => F (Fin.cons m tail)) := by
      have h1 := (hT _ (hslice tail)).2
      calc hs1NormSq s (T (fun m => F (Fin.cons m tail)))
          = hs1Norm s (T (fun m => F (Fin.cons m tail))) ^ 2 := (Real.sq_sqrt (hs1NormSq_nonneg s _)).symm
        _ ≤ (B * hs1Norm s (fun m => F (Fin.cons m tail))) ^ 2 := pow_le_pow_left₀ (hs1Norm_nonneg s _) h1 2
        _ = B ^ 2 * hs1NormSq s (fun m => F (Fin.cons m tail)) := by
            unfold hs1Norm; rw [mul_pow, Real.sq_sqrt (hs1NormSq_nonneg s _)]
    calc hsKWeight s tail * hs1NormSq s (T (fun m => F (Fin.cons m tail)))
        ≤ hsKWeight s tail * (B ^ 2 * hs1NormSq s (fun m => F (Fin.cons m tail))) :=
          mul_le_mul_of_nonneg_left hsq (hsKWeight_pos s tail).le
      _ = B ^ 2 * (hsKWeight s tail * hs1NormSq s (fun m => F (Fin.cons m tail))) := by ring
  let E' := E.trans (Equiv.prodComm ℕ (Fin k → ℕ))
  have hrew_TF : ∀ n : Fin (k + 1) → ℕ, hsKWeight s n * ‖liftOp1 T F n‖ ^ 2 =
      hsKWeight s (E' n).1 * ((((E' n).2 : ℝ) + 1) ^ (2 * s) * ‖T (fun m => F (Fin.cons m (E' n).1)) (E' n).2‖ ^ 2) := fun n => by
    dsimp only [liftOp1, E', E, finConsNatEquiv]
    have hcons : Fin.cons (n 0) (fun j => n j.succ) = n := Fin.cons_self_tail n
    have hwt_n : hsKWeight s n = ((n 0 : ℝ) + 1) ^ (2 * s) * hsKWeight s (fun j => n j.succ) := by
      conv_lhs => rw [← hcons]; exact hwt (n 0) (fun j => n j.succ)
    rw [hwt_n]; change (((n 0 : ℝ) + 1) ^ (2 * s) * hsKWeight s (fun j => n j.succ)) * _ =
      hsKWeight s (fun j => n j.succ) * (((n 0 : ℝ) + 1) ^ (2 * s) * ‖T (fun m => F (Fin.cons m (fun j => n j.succ))) (n 0)‖ ^ 2)
    ring
  refine ⟨by unfold IsHsK; exact (hTF_prod.comp_injective E'.injective).congr fun n => (hrew_TF n).symm, ?_⟩
  have hsq_tot : hsKNormSq s (liftOp1 T F) ≤ (B * hsKNorm s F) ^ 2 := by
    unfold hsKNormSq; simp_rw [hrew_TF]
    rw [Equiv.tsum_eq E' (fun p : (Fin k → ℕ) × ℕ => hsKWeight s p.1 * (((p.2 : ℝ) + 1) ^ (2 * s) * ‖T (fun m => F (Fin.cons m p.1)) p.2‖ ^ 2)),
      hTF_prod.tsum_prod]
    have hF_eq : hsKNormSq s F = ∑' tail : Fin k → ℕ, ∑' m : ℕ,
        hsKWeight s tail * (((m : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons m tail)‖ ^ 2) := by
      unfold hsKNormSq
      have hrew_F : ∀ n : Fin (k + 1) → ℕ, hsKWeight s n * ‖F n‖ ^ 2 =
          hsKWeight s (E' n).1 * ((((E' n).2 : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons (E' n).2 (E' n).1)‖ ^ 2) := fun n => by
        dsimp only [E', E, finConsNatEquiv]
        have hcons : Fin.cons (n 0) (fun j => n j.succ) = n := Fin.cons_self_tail n
        have hwt_n : hsKWeight s n = ((n 0 : ℝ) + 1) ^ (2 * s) * hsKWeight s (fun j => n j.succ) := by
          conv_lhs => rw [← hcons]; exact hwt (n 0) (fun j => n j.succ)
        rw [hwt_n]; change (((n 0 : ℝ) + 1) ^ (2 * s) * hsKWeight s (fun j => n j.succ)) * _ =
          hsKWeight s (fun j => n j.succ) * (((n 0 : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons (n 0) (fun j => n j.succ))‖ ^ 2)
        rw [hcons]; ring
      simp_rw [hrew_F]
      rw [Equiv.tsum_eq E' (fun p : (Fin k → ℕ) × ℕ => hsKWeight s p.1 * (((p.2 : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons p.2 p.1)‖ ^ 2)),
        hF_prod.tsum_prod]
    calc ∑' tail : Fin k → ℕ, ∑' m : ℕ, hsKWeight s tail * (((m : ℝ) + 1) ^ (2 * s) * ‖T (fun m' => F (Fin.cons m' tail)) m‖ ^ 2)
        ≤ ∑' tail : Fin k → ℕ, B ^ 2 * ∑' m : ℕ, hsKWeight s tail * (((m : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons m tail)‖ ^ 2) := by
          refine Summable.tsum_le_tsum (fun tail => ?_)
            ((summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.1; positivity)).mp hTF_prod).2
            (hF_split.2.mul_left (B ^ 2))
          rw [tsum_mul_left, tsum_mul_left]
          have hsq : hs1NormSq s (T (fun m' => F (Fin.cons m' tail))) ≤ B ^ 2 * hs1NormSq s (fun m' => F (Fin.cons m' tail)) := by
            have h1 := (hT _ (hslice tail)).2
            calc hs1NormSq s (T (fun m' => F (Fin.cons m' tail)))
                = hs1Norm s (T (fun m' => F (Fin.cons m' tail))) ^ 2 := (Real.sq_sqrt (hs1NormSq_nonneg s _)).symm
              _ ≤ (B * hs1Norm s (fun m' => F (Fin.cons m' tail))) ^ 2 := pow_le_pow_left₀ (hs1Norm_nonneg s _) h1 2
              _ = B ^ 2 * hs1NormSq s (fun m' => F (Fin.cons m' tail)) := by unfold hs1Norm; rw [mul_pow, Real.sq_sqrt (hs1NormSq_nonneg s _)]
          calc hsKWeight s tail * hs1NormSq s (T (fun m' => F (Fin.cons m' tail)))
              ≤ hsKWeight s tail * (B ^ 2 * hs1NormSq s (fun m' => F (Fin.cons m' tail))) :=
                mul_le_mul_of_nonneg_left hsq (hsKWeight_pos s tail).le
            _ = B ^ 2 * (hsKWeight s tail * hs1NormSq s (fun m' => F (Fin.cons m' tail))) := by ring
      _ = B ^ 2 * hsKNormSq s F := by rw [tsum_mul_left, ← hF_eq]
      _ = (B * hsKNorm s F) ^ 2 := by unfold hsKNorm; rw [mul_pow, Real.sq_sqrt (hsKNormSq_nonneg s F)]
  exact (Real.sqrt_le_sqrt hsq_tot).trans_eq (Real.sqrt_sq (mul_nonneg hB (hsKNorm_nonneg s F)))

/-- **Universal 2→1 Coordinate Operator Lift (`Hs2 → Hs1` lifted to coordinates `(0, 1)` of `HsK s (k + 2)`):**
maps `Fin (k + 2) → ℕ` to `Fin (k + 1) → ℕ` with norm `≤ B`! -/
def liftOp2 {k : ℕ} (S : (ℕ → ℕ → ℂ) → (ℕ → ℂ)) (F : (Fin (k + 2) → ℕ) → ℂ)
    (n : Fin (k + 1) → ℕ) : ℂ :=
  S (fun a b => F (Fin.cons a (Fin.cons b (fun j => n j.succ)))) (n 0)

theorem liftOp2_hsK_bound {s k : ℕ} (S : (ℕ → ℕ → ℂ) → (ℕ → ℂ)) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ G : ℕ → ℕ → ℂ, IsHs2 s G → IsHs1 s (S G) ∧ hs1Norm s (S G) ≤ B * hs2Norm s G)
    {F : (Fin (k + 2) → ℕ) → ℂ} (hF : IsHsK s F) :
    IsHsK s (liftOp2 S F) ∧ hsKNorm s (liftOp2 S F) ≤ B * hsKNorm s F := by
  let E2 := (finCons2NatEquiv k).trans (Equiv.prodComm (ℕ × ℕ) (Fin k → ℕ))
  let E1 := (finConsNatEquiv k).trans (Equiv.prodComm ℕ (Fin k → ℕ))
  have hwt2 : ∀ (a b : ℕ) (tail : Fin k → ℕ), hsKWeight s (Fin.cons a (Fin.cons b tail)) =
      (((a : ℝ) + 1) ^ (2 * s) * ((b : ℝ) + 1) ^ (2 * s)) * hsKWeight s tail := fun a b tail => by
    unfold hsKWeight; rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; simp [mul_assoc]
  have hwt1 : ∀ (m : ℕ) (tail : Fin k → ℕ), hsKWeight s (Fin.cons m tail) = ((m : ℝ) + 1) ^ (2 * s) * hsKWeight s tail := fun m tail => by
    unfold hsKWeight; rw [Fin.prod_univ_succ]; simp
  have hF_prod : Summable (fun q : (Fin k → ℕ) × (ℕ × ℕ) =>
      hsKWeight s q.1 * (((q.2.1 : ℝ) + 1) ^ (2 * s) * ((q.2.2 : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons q.2.1 (Fin.cons q.2.2 q.1))‖ ^ 2)) := by
    have hrew : (fun q : (Fin k → ℕ) × (ℕ × ℕ) =>
        hsKWeight s q.1 * (((q.2.1 : ℝ) + 1) ^ (2 * s) * ((q.2.2 : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons q.2.1 (Fin.cons q.2.2 q.1))‖ ^ 2)) =
        (fun n : Fin (k + 2) → ℕ => hsKWeight s n * ‖F n‖ ^ 2) ∘ E2.symm := by
      funext q; dsimp only [Function.comp_apply, E2, finCons2NatEquiv, finConsNatEquiv]
      change hsKWeight s q.1 * (((q.2.1 : ℝ) + 1) ^ (2 * s) * ((q.2.2 : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons q.2.1 (Fin.cons q.2.2 q.1))‖ ^ 2) =
        hsKWeight s (Fin.cons q.2.1 (Fin.cons q.2.2 q.1)) * ‖F (Fin.cons q.2.1 (Fin.cons q.2.2 q.1))‖ ^ 2
      rw [hwt2]; ring
    rw [hrew]; exact hF.comp_injective E2.symm.injective
  have hF_split := (summable_prod_of_nonneg (fun q => by have := hsKWeight_pos s q.1; positivity)).mp hF_prod
  have hslice : ∀ tail : Fin k → ℕ, IsHs2 s (fun a b => F (Fin.cons a (Fin.cons b tail))) := fun tail => by
    have h1 := hF_split.1 tail
    have hw := hsKWeight_pos s tail
    exact (h1.mul_left (hsKWeight s tail)⁻¹).congr fun p => by
      dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
  have hSF_prod : Summable (fun q : (Fin k → ℕ) × ℕ =>
      hsKWeight s q.1 * (((q.2 : ℝ) + 1) ^ (2 * s) * ‖S (fun a b => F (Fin.cons a (Fin.cons b q.1))) q.2‖ ^ 2)) := by
    rw [summable_prod_of_nonneg (fun q => by have := hsKWeight_pos s q.1; positivity)]
    refine ⟨fun tail => (hS _ (hslice tail)).1.mul_left (hsKWeight s tail), ?_⟩
    refine (hF_split.2.mul_left (B ^ 2)).of_nonneg_of_le (fun tail => tsum_nonneg fun m => by
      have := hsKWeight_pos s tail; positivity) fun tail => ?_
    dsimp only; rw [tsum_mul_left, tsum_mul_left]
    have hsq : hs1NormSq s (S (fun a b => F (Fin.cons a (Fin.cons b tail)))) ≤
        B ^ 2 * hs2NormSq s (fun a b => F (Fin.cons a (Fin.cons b tail))) := by
      have h1 := (hS _ (hslice tail)).2
      calc hs1NormSq s (S (fun a b => F (Fin.cons a (Fin.cons b tail))))
          = hs1Norm s (S (fun a b => F (Fin.cons a (Fin.cons b tail)))) ^ 2 := (Real.sq_sqrt (hs1NormSq_nonneg s _)).symm
        _ ≤ (B * hs2Norm s (fun a b => F (Fin.cons a (Fin.cons b tail)))) ^ 2 := pow_le_pow_left₀ (hs1Norm_nonneg s _) h1 2
        _ = B ^ 2 * hs2NormSq s (fun a b => F (Fin.cons a (Fin.cons b tail))) := by
            unfold hs2Norm; rw [mul_pow, Real.sq_sqrt (hs2NormSq_nonneg s _)]
    calc hsKWeight s tail * hs1NormSq s (S (fun a b => F (Fin.cons a (Fin.cons b tail))))
        ≤ hsKWeight s tail * (B ^ 2 * hs2NormSq s (fun a b => F (Fin.cons a (Fin.cons b tail)))) :=
          mul_le_mul_of_nonneg_left hsq (hsKWeight_pos s tail).le
      _ = B ^ 2 * (hsKWeight s tail * hs2NormSq s (fun a b => F (Fin.cons a (Fin.cons b tail)))) := by ring
  have hrew_SF : ∀ n : Fin (k + 1) → ℕ, hsKWeight s n * ‖liftOp2 S F n‖ ^ 2 =
      hsKWeight s (E1 n).1 * ((((E1 n).2 : ℝ) + 1) ^ (2 * s) * ‖S (fun a b => F (Fin.cons a (Fin.cons b (E1 n).1))) (E1 n).2‖ ^ 2) := fun n => by
    dsimp only [liftOp2, E1, finConsNatEquiv]
    have hcons : Fin.cons (n 0) (fun j => n j.succ) = n := Fin.cons_self_tail n
    have hwt_n : hsKWeight s n = ((n 0 : ℝ) + 1) ^ (2 * s) * hsKWeight s (fun j => n j.succ) := by
      conv_lhs => rw [← hcons]; exact hwt1 (n 0) (fun j => n j.succ)
    rw [hwt_n]; change (((n 0 : ℝ) + 1) ^ (2 * s) * hsKWeight s (fun j => n j.succ)) * _ =
      hsKWeight s (fun j => n j.succ) * (((n 0 : ℝ) + 1) ^ (2 * s) * ‖S (fun a b => F (Fin.cons a (Fin.cons b (fun j => n j.succ)))) (n 0)‖ ^ 2)
    ring
  refine ⟨by unfold IsHsK; exact (hSF_prod.comp_injective E1.injective).congr fun n => (hrew_SF n).symm, ?_⟩
  have hsq_tot : hsKNormSq s (liftOp2 S F) ≤ (B * hsKNorm s F) ^ 2 := by
    unfold hsKNormSq; simp_rw [hrew_SF]
    rw [Equiv.tsum_eq E1 (fun q : (Fin k → ℕ) × ℕ => hsKWeight s q.1 * (((q.2 : ℝ) + 1) ^ (2 * s) * ‖S (fun a b => F (Fin.cons a (Fin.cons b q.1))) q.2‖ ^ 2)),
      hSF_prod.tsum_prod]
    have hF_eq : hsKNormSq s F = ∑' tail : Fin k → ℕ, ∑' p : ℕ × ℕ,
        hsKWeight s tail * (((p.1 : ℝ) + 1) ^ (2 * s) * ((p.2 : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons p.1 (Fin.cons p.2 tail))‖ ^ 2) := by
      unfold hsKNormSq
      rw [← Equiv.tsum_eq E2.symm]
      have hrew_F : (fun q : (Fin k → ℕ) × (ℕ × ℕ) => hsKWeight s (E2.symm q) * ‖F (E2.symm q)‖ ^ 2) =
          fun q => hsKWeight s q.1 * (((q.2.1 : ℝ) + 1) ^ (2 * s) * ((q.2.2 : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons q.2.1 (Fin.cons q.2.2 q.1))‖ ^ 2) := by
        funext q; dsimp only [E2, finCons2NatEquiv, finConsNatEquiv]
        change hsKWeight s (Fin.cons q.2.1 (Fin.cons q.2.2 q.1)) * ‖F (Fin.cons q.2.1 (Fin.cons q.2.2 q.1))‖ ^ 2 = _
        rw [hwt2]; ring
      rw [hrew_F, hF_prod.tsum_prod]
    calc _ ≤ ∑' tail : Fin k → ℕ, B ^ 2 * ∑' p : ℕ × ℕ,
              hsKWeight s tail * (((p.1 : ℝ) + 1) ^ (2 * s) * ((p.2 : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons p.1 (Fin.cons p.2 tail))‖ ^ 2) := by
            refine Summable.tsum_le_tsum (fun tail => ?_)
              ((summable_prod_of_nonneg (fun q => by have := hsKWeight_pos s q.1; positivity)).mp hSF_prod).2
              (hF_split.2.mul_left (B ^ 2))
            dsimp only; rw [tsum_mul_left, tsum_mul_left]
            have hsq : hs1NormSq s (S (fun a b => F (Fin.cons a (Fin.cons b tail)))) ≤
                B ^ 2 * hs2NormSq s (fun a b => F (Fin.cons a (Fin.cons b tail))) := by
              have h1 := (hS _ (hslice tail)).2
              calc hs1NormSq s (S (fun a b => F (Fin.cons a (Fin.cons b tail))))
                  = hs1Norm s (S (fun a b => F (Fin.cons a (Fin.cons b tail)))) ^ 2 := (Real.sq_sqrt (hs1NormSq_nonneg s _)).symm
                _ ≤ (B * hs2Norm s (fun a b => F (Fin.cons a (Fin.cons b tail)))) ^ 2 := pow_le_pow_left₀ (hs1Norm_nonneg s _) h1 2
                _ = B ^ 2 * hs2NormSq s (fun a b => F (Fin.cons a (Fin.cons b tail))) := by
                    unfold hs2Norm; rw [mul_pow, Real.sq_sqrt (hs2NormSq_nonneg s _)]
            calc hsKWeight s tail * hs1NormSq s (S (fun a b => F (Fin.cons a (Fin.cons b tail))))
                ≤ hsKWeight s tail * (B ^ 2 * hs2NormSq s (fun a b => F (Fin.cons a (Fin.cons b tail)))) :=
                  mul_le_mul_of_nonneg_left hsq (hsKWeight_pos s tail).le
              _ = B ^ 2 * (hsKWeight s tail * hs2NormSq s (fun a b => F (Fin.cons a (Fin.cons b tail)))) := by ring
      _ = B ^ 2 * hsKNormSq s F := by rw [tsum_mul_left, ← hF_eq]
      _ = (B * hsKNorm s F) ^ 2 := by unfold hsKNorm; rw [mul_pow, Real.sq_sqrt (hsKNormSq_nonneg s F)]
  exact (Real.sqrt_le_sqrt hsq_tot).trans_eq (Real.sqrt_sq (mul_nonneg hB (hsKNorm_nonneg s F)))

/-- Pointwise evaluation identity for `qHermDiag hl G` on `[-bohrRawRadius lam, bohrRawRadius lam]`. -/
theorem qHermDiag_eval_eq {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 3 ≤ s)
    {G : ℕ → ℕ → ℂ} (hG : IsHs2 s G)
    {x : ℝ} (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    (∑' r : ℕ, qHermDiag hl G r * ((orthoQHermite lam r x : ℝ) : ℂ)) =
      ∑' p : ℕ × ℕ, G p.1 p.2 * ((orthoQHermite lam p.1 x : ℝ) : ℂ) * ((orthoQHermite lam p.2 x : ℝ) : ℂ) := by
  have hBq := qHermiteConst_pos hl
  have hG2 : Summable (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 * ‖G p.1 p.2‖) := by
    let F2 : (Fin 2 → ℕ) → ℂ := fun n => G (n 0) (n 1)
    let e2 : (Fin 2 → ℕ) ≃ ℕ × ℕ :=
      { toFun := fun n => (n 0, n 1), invFun := fun p => ![p.1, p.2]
        left_inv := fun n => by funext i; fin_cases i <;> rfl
        right_inv := fun p => by ext <;> rfl }
    have hF2 : IsHsK s F2 := by
      have hrew : (fun n : Fin 2 → ℕ => hsKWeight s n * ‖F2 n‖ ^ 2) =
          (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ (2 * s) * ((p.2 : ℝ) + 1) ^ (2 * s) * ‖G p.1 p.2‖ ^ 2) ∘ e2 := by
        funext n; unfold hsKWeight F2; rw [Fin.prod_univ_two]; rfl
      unfold IsHsK; rw [hrew]; exact hG.comp_injective e2.injective
    have hl1 := (hsK_weighted_l1_le (d := 2) (by omega) hF2).1
    have hrew2 : (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 * ‖G p.1 p.2‖) =
        (fun n : Fin 2 → ℕ => (∏ j : Fin 2, ((n j : ℝ) + 1) ^ 2) * ‖F2 n‖) ∘ e2.symm := by
      funext p; dsimp only [Function.comp_apply, F2, e2]; rw [Fin.prod_univ_two]; rfl
    rw [hrew2]; exact hl1.comp_injective e2.symm.injective
  let H (p : ℕ × ℕ) (r : ℕ) : ℂ :=
    G p.1 p.2 * ((tripleQH hl p.1 p.2 r : ℝ) : ℂ) * ((orthoQHermite lam r x : ℝ) : ℂ)
  have hH_sum : Summable (Function.uncurry H) := by
    rw [← summable_norm_iff, summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    have hsym : ∀ a b : ℕ, a ≤ b →
        Summable (fun r => ‖((tripleQH hl a b r : ℝ) : ℂ) * ((orthoQHermite lam r x : ℝ) : ℂ)‖) ∧
        (∑' r, ‖((tripleQH hl a b r : ℝ) : ℂ) * ((orthoQHermite lam r x : ℝ) : ℂ)‖) ≤
          4 * qHermiteConst lam ^ 2 * ((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2 := by
      intro a b hab
      let S := Finset.Icc (b - a) (b + a)
      have hfin : ∀ r, r ∉ S → ‖((tripleQH hl a b r : ℝ) : ℂ) * ((orthoQHermite lam r x : ℝ) : ℂ)‖ = 0 := by
        intro r hr; rw [tripleQH_zero_of_gt hl (by dsimp only [S] at hr; rw [Finset.mem_Icc] at hr; omega)]; simp
      refine ⟨summable_of_ne_finset_zero hfin, ?_⟩
      rw [tsum_eq_sum hfin]
      have hcard : (S.card : ℝ) ≤ 2 * ((a : ℝ) + 1) := by
        have hc : S.card ≤ 2 * a + 1 := by dsimp only [S]; rw [Nat.card_Icc]; omega
        have : (S.card : ℝ) ≤ 2 * (a : ℝ) + 1 := by exact_mod_cast hc
        linarith
      calc ∑ r ∈ S, ‖((tripleQH hl a b r : ℝ) : ℂ) * ((orthoQHermite lam r x : ℝ) : ℂ)‖
          ≤ ∑ _r ∈ S, (qHermiteConst lam * ((a : ℝ) + 1)) * (qHermiteConst lam * (2 * ((b : ℝ) + 1))) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr2 : r ≤ b + a := (Finset.mem_Icc.mp hr).2
            have hrle : ((r : ℝ) + 1) ≤ 2 * ((b : ℝ) + 1) := by exact_mod_cast (show r + 1 ≤ 2 * (b + 1) by omega)
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul (tripleQH_abs_le hl a b r)
              ((orthoQHermite_abs_le hl r hx).trans (mul_le_mul_of_nonneg_left hrle hBq.le)) (abs_nonneg _) (by positivity)
        _ = (S.card : ℝ) * ((qHermiteConst lam * ((a : ℝ) + 1)) * (qHermiteConst lam * (2 * ((b : ℝ) + 1)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * ((a : ℝ) + 1)) * ((qHermiteConst lam * ((a : ℝ) + 1)) * (qHermiteConst lam * (2 * ((b : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 4 * qHermiteConst lam ^ 2 * ((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) := by ring
        _ ≤ 4 * qHermiteConst lam ^ 2 * ((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2 := by
            have h1b : (1 : ℝ) ≤ (b : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg b)
            have hsq : (b : ℝ) + 1 ≤ ((b : ℝ) + 1) ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hrow : ∀ p : ℕ × ℕ, Summable (fun r => ‖H p r‖) ∧
        (∑' r, ‖H p r‖) ≤ (4 * qHermiteConst lam ^ 2) * (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 * ‖G p.1 p.2‖) := by
      intro p
      have hH_eq : ∀ r, ‖H p r‖ = ‖G p.1 p.2‖ * ‖((tripleQH hl p.1 p.2 r : ℝ) : ℂ) * ((orthoQHermite lam r x : ℝ) : ℂ)‖ :=
        fun r => by dsimp only [H]; rw [mul_assoc (G p.1 p.2), norm_mul]
      simp_rw [hH_eq]
      rcases le_total p.1 p.2 with hle | hle
      · obtain ⟨hs1, hb1⟩ := hsym p.1 p.2 hle
        exact ⟨hs1.mul_left _, by rw [tsum_mul_left]; exact (mul_le_mul_of_nonneg_left hb1 (norm_nonneg _)).trans_eq (by ring)⟩
      · obtain ⟨hs1, hb1⟩ := hsym p.2 p.1 hle
        simp_rw [tripleQH_comm12 hl p.1 p.2]
        exact ⟨hs1.mul_left _, by rw [tsum_mul_left]; exact (mul_le_mul_of_nonneg_left hb1 (norm_nonneg _)).trans_eq (by ring)⟩
    exact ⟨fun p => (hrow p).1,
      (hG2.mul_left (4 * qHermiteConst lam ^ 2)).of_nonneg_of_le
        (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun p => (hrow p).2⟩
  have h1 : (∑' r : ℕ, qHermDiag hl G r * ((orthoQHermite lam r x : ℝ) : ℂ)) = ∑' r : ℕ, ∑' p : ℕ × ℕ, H p r :=
    tsum_congr fun r => by unfold qHermDiag; rw [← tsum_mul_right]
  have hcomm_H : (∑' r : ℕ, ∑' p : ℕ × ℕ, H p r) = ∑' p : ℕ × ℕ, ∑' r : ℕ, H p r :=
    hH_sum.prod_symm.tsum_prod.symm.trans
      ((Equiv.tsum_eq (Equiv.prodComm ℕ (ℕ × ℕ)) (fun q => H q.1 q.2)).trans hH_sum.tsum_prod)
  rw [h1, hcomm_H]
  refine tsum_congr fun p => ?_
  have hfin : ∀ r, r ∉ Finset.range (p.1 + p.2 + 1) → H p r = 0 := fun r hr => by
    dsimp only [H]; rw [tripleQH_zero_of_gt hl (by rw [Finset.mem_range] at hr; omega)]; simp
  rw [tsum_eq_sum hfin]
  have hmulC : ((orthoQHermite lam p.1 x : ℝ) : ℂ) * ((orthoQHermite lam p.2 x : ℝ) : ℂ) =
      ∑ r ∈ Finset.range (p.1 + p.2 + 1), ((tripleQH hl p.1 p.2 r : ℝ) : ℂ) * ((orthoQHermite lam r x : ℝ) : ℂ) := by
    exact_mod_cast orthoQHermite_mul_eq_sum hl p.1 p.2 hx
  calc ∑ r ∈ Finset.range (p.1 + p.2 + 1), H p r
      = G p.1 p.2 * ∑ r ∈ Finset.range (p.1 + p.2 + 1), ((tripleQH hl p.1 p.2 r : ℝ) : ℂ) * ((orthoQHermite lam r x : ℝ) : ℂ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by dsimp only [H]; ring
    _ = G p.1 p.2 * (((orthoQHermite lam p.1 x : ℝ) : ℂ) * ((orthoQHermite lam p.2 x : ℝ) : ℂ)) := by rw [← hmulC]
    _ = _ := by ring

/-- Merge coordinates `0` and `1` of `F : (Fin (k + 2) → ℕ) → ℂ` via `qHermDiag hl`. -/
def hsKMerge01 {lam : ℝ} (hl : 0 < lam) {k : ℕ} (F : (Fin (k + 2) → ℕ) → ℂ) :
    (Fin (k + 1) → ℕ) → ℂ :=
  liftOp2 (qHermDiag hl) F

theorem hsK_merge01 {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 3 ≤ s)
    {F : (Fin (k + 2) → ℕ) → ℂ} (hF : IsHsK s F) :
    IsHsK s (hsKMerge01 hl F) ∧
    hsKNorm s (hsKMerge01 hl F) ≤ hs1AlgConst lam s * hsKNorm s F :=
  liftOp2_hsK_bound (qHermDiag hl) (hs1AlgConst_pos hl s).le (fun _ hG => hs1_diag_bound hl hs hG) hF

theorem hsKEval_merge01 {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 3 ≤ s)
    {F : (Fin (k + 2) → ℕ) → ℂ} (hF : IsHsK s F)
    {xs : Fin (k + 1) → ℝ} (hxs : ∀ j, xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    hsKEval lam (hsKMerge01 hl F) xs = hsKEval lam F (Fin.cons (xs 0) xs) := by
  let e1 : (Fin k → ℕ) × ℕ ≃ (Fin (k + 1) → ℕ) :=
    { toFun := fun q => Fin.cons q.2 q.1
      invFun := fun n => (fun j => n j.succ, n 0)
      left_inv := fun q => Prod.ext (funext fun _ => rfl) rfl
      right_inv := fun n => Fin.cons_self_tail n }
  let e2 : (Fin k → ℕ) × (ℕ × ℕ) ≃ (Fin (k + 2) → ℕ) :=
    { toFun := fun q => Fin.cons q.2.1 (Fin.cons q.2.2 q.1)
      invFun := fun n => (fun j => n j.succ.succ, (n 0, n 1))
      left_inv := fun q => Prod.ext (funext fun _ => rfl) (Prod.ext rfl rfl)
      right_inv := fun n => by
        funext j; refine Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i) j }
  have hm := (hsK_merge01 hl hs hF).1
  have hsumL := (hsK_eval_le hl (by omega) hm hxs).1
  have hxs2 : ∀ j : Fin (k + 2), (Fin.cons (xs 0) xs : Fin (k + 2) → ℝ) j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j =>
    Fin.cases (hxs 0) (fun i => hxs i) j
  have hsumR := (hsK_eval_le hl (by omega) hF hxs2).1
  have hwt2 : ∀ (a b : ℕ) (tail : Fin k → ℕ), hsKWeight s (Fin.cons a (Fin.cons b tail)) =
      (((a : ℝ) + 1) ^ (2 * s) * ((b : ℝ) + 1) ^ (2 * s)) * hsKWeight s tail := fun a b tail => by
    unfold hsKWeight; rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; simp [mul_assoc]
  have hslice : ∀ tail : Fin k → ℕ, IsHs2 s (fun a b => F (Fin.cons a (Fin.cons b tail))) := fun tail => by
    have hF_prod : Summable (fun q : (Fin k → ℕ) × (ℕ × ℕ) =>
        hsKWeight s q.1 * (((q.2.1 : ℝ) + 1) ^ (2 * s) * ((q.2.2 : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons q.2.1 (Fin.cons q.2.2 q.1))‖ ^ 2)) := by
      have hrew : ∀ q : (Fin k → ℕ) × (ℕ × ℕ),
          hsKWeight s q.1 * (((q.2.1 : ℝ) + 1) ^ (2 * s) * ((q.2.2 : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons q.2.1 (Fin.cons q.2.2 q.1))‖ ^ 2) =
          hsKWeight s (e2 q) * ‖F (e2 q)‖ ^ 2 := fun q => by
        have he : e2 q = Fin.cons q.2.1 (Fin.cons q.2.2 q.1) := rfl
        rw [he, hwt2]; ring
      exact (hF.comp_injective e2.injective).congr fun q => (hrew q).symm
    have h1 := ((summable_prod_of_nonneg (fun q => by have := hsKWeight_pos s q.1; positivity)).mp hF_prod).1 tail
    have hw := hsKWeight_pos s tail
    exact (h1.mul_left (hsKWeight s tail)⁻¹).congr fun p => by
      dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
  unfold hsKEval
  rw [← Equiv.tsum_eq e1, ← Equiv.tsum_eq e2]
  have hL_sum : Summable (fun q : (Fin k → ℕ) × ℕ =>
      hsKMerge01 hl F (e1 q) * ∏ j : Fin (k + 1), ((orthoQHermite lam (e1 q j) (xs j) : ℝ) : ℂ)) :=
    hsumL.comp_injective e1.injective
  have hR_sum : Summable (fun q : (Fin k → ℕ) × (ℕ × ℕ) =>
      F (e2 q) * ∏ j : Fin (k + 2), ((orthoQHermite lam (e2 q j) ((Fin.cons (xs 0) xs : Fin (k + 2) → ℝ) j) : ℝ) : ℂ)) :=
    hsumR.comp_injective e2.injective
  rw [hL_sum.tsum_prod, hR_sum.tsum_prod]
  refine tsum_congr fun tail => ?_
  have hL_rew : ∀ m : ℕ, hsKMerge01 hl F (e1 (tail, m)) *
      ∏ j : Fin (k + 1), ((orthoQHermite lam (e1 (tail, m) j) (xs j) : ℝ) : ℂ) =
      (qHermDiag hl (fun a b => F (Fin.cons a (Fin.cons b tail))) m * ((orthoQHermite lam m (xs 0) : ℝ) : ℂ)) *
        ∏ j : Fin k, ((orthoQHermite lam (tail j) (xs j.succ) : ℝ) : ℂ) := fun m => by
    have he : e1 (tail, m) = Fin.cons m tail := rfl
    rw [he]; unfold hsKMerge01 liftOp2
    have h0 : (Fin.cons m tail : Fin (k + 1) → ℕ) 0 = m := rfl
    have ht : (fun j : Fin k => (Fin.cons m tail : Fin (k + 1) → ℕ) j.succ) = tail := funext fun _ => rfl
    rw [h0, ht, Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
  have hR_rew : ∀ p : ℕ × ℕ, F (e2 (tail, p)) *
      ∏ j : Fin (k + 2), ((orthoQHermite lam (e2 (tail, p) j) ((Fin.cons (xs 0) xs : Fin (k + 2) → ℝ) j) : ℝ) : ℂ) =
      (F (Fin.cons p.1 (Fin.cons p.2 tail)) * ((orthoQHermite lam p.1 (xs 0) : ℝ) : ℂ) *
        ((orthoQHermite lam p.2 (xs 0) : ℝ) : ℂ)) *
        ∏ j : Fin k, ((orthoQHermite lam (tail j) (xs j.succ) : ℝ) : ℂ) := fun p => by
    have he : e2 (tail, p) = Fin.cons p.1 (Fin.cons p.2 tail) := rfl
    rw [he, Fin.prod_univ_succ, Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
  simp_rw [hL_rew, hR_rew]
  rw [tsum_mul_right, tsum_mul_right, qHermDiag_eval_eq hl hs (hslice tail) (hxs 0)]

/-- Pad `F : (Fin k → ℕ) → ℂ` with one dummy variable at coordinate `0` (`n 0 = 0`, `e_0(x) = 1`). -/
def hsKPad0 {k : ℕ} (F : (Fin k → ℕ) → ℂ) (n : Fin (k + 1) → ℕ) : ℂ :=
  if n 0 = 0 then F (fun j => n j.succ) else 0

theorem hsK_pad0 (s : ℕ) {k : ℕ} {F : (Fin k → ℕ) → ℂ} (hF : IsHsK s F) :
    IsHsK s (hsKPad0 F) ∧ hsKNorm s (hsKPad0 F) = hsKNorm s F := by
  let E1 := (finConsNatEquiv k).trans (Equiv.prodComm ℕ (Fin k → ℕ))
  have hwt1 : ∀ (m : ℕ) (tail : Fin k → ℕ), hsKWeight s (Fin.cons m tail) = ((m : ℝ) + 1) ^ (2 * s) * hsKWeight s tail := fun m tail => by
    unfold hsKWeight; rw [Fin.prod_univ_succ]; simp
  have hE1_symm : ∀ (tail : Fin k → ℕ) (m : ℕ), E1.symm (tail, m) = Fin.cons m tail := fun _ _ => rfl
  have hprod : Summable (fun q : (Fin k → ℕ) × ℕ =>
      hsKWeight s (E1.symm q) * ‖hsKPad0 F (E1.symm q)‖ ^ 2) := by
    rw [summable_prod_of_nonneg (fun q => by have := hsKWeight_pos s (E1.symm q); positivity)]
    have hinner : ∀ tail : Fin k → ℕ, ∀ m : ℕ, m ≠ 0 →
        hsKWeight s (E1.symm (tail, m)) * ‖hsKPad0 F (E1.symm (tail, m))‖ ^ 2 = 0 := fun tail m hm => by
      rw [hE1_symm]; unfold hsKPad0; simp [hm]
    refine ⟨fun tail => summable_of_ne_finset_zero (s := {0}) fun m hm => hinner tail m (by simpa using hm), ?_⟩
    refine hF.congr fun tail => ?_
    rw [tsum_eq_single (0 : ℕ) fun m hm => hinner tail m hm, hE1_symm, hwt1]
    unfold hsKPad0; simp
  refine ⟨by
    unfold IsHsK
    have hrew : (fun n : Fin (k + 1) → ℕ => hsKWeight s n * ‖hsKPad0 F n‖ ^ 2) =
        (fun q => hsKWeight s (E1.symm q) * ‖hsKPad0 F (E1.symm q)‖ ^ 2) ∘ E1 := by
      funext n; simp
    rw [hrew]; exact hprod.comp_injective E1.injective, ?_⟩
  unfold hsKNorm hsKNormSq
  rw [← Equiv.tsum_eq E1.symm, hprod.tsum_prod]
  congr 1; refine tsum_congr fun tail => ?_
  rw [tsum_eq_single (0 : ℕ)]
  · rw [hE1_symm, hwt1]; unfold hsKPad0; simp
  · intro m hm; rw [hE1_symm]; unfold hsKPad0; simp [hm]

theorem hsKEval_pad0 (lam : ℝ) {k : ℕ} (F : (Fin k → ℕ) → ℂ) (x₀ : ℝ) (xs : Fin k → ℝ) :
    hsKEval lam (hsKPad0 F) (Fin.cons x₀ xs) = hsKEval lam F xs := by
  let E1 := (finConsNatEquiv k).trans (Equiv.prodComm ℕ (Fin k → ℕ))
  unfold hsKEval
  have hzero : ∀ n : Fin (k + 1) → ℕ, n 0 ≠ 0 →
      hsKPad0 F n * ∏ j : Fin (k + 1), ((orthoQHermite lam (n j) ((Fin.cons x₀ xs : Fin (k + 1) → ℝ) j) : ℝ) : ℂ) = 0 := fun n hn => by
    simp [hsKPad0, hn]
  have h1 : (∑' n : Fin (k + 1) → ℕ, hsKPad0 F n * ∏ j : Fin (k + 1), ((orthoQHermite lam (n j) ((Fin.cons x₀ xs : Fin (k + 1) → ℝ) j) : ℝ) : ℂ)) =
      ∑' tail : Fin k → ℕ, hsKPad0 F (Fin.cons (0 : ℕ) tail) * ∏ j : Fin (k + 1), ((orthoQHermite lam ((Fin.cons (0 : ℕ) tail : Fin (k + 1) → ℕ) j) ((Fin.cons x₀ xs : Fin (k + 1) → ℝ) j) : ℝ) : ℂ) := by
    refine tsum_eq_tsum_of_ne_zero_bij
      (fun ⟨tail, _⟩ => Fin.cons (0 : ℕ) tail)
      (fun ⟨a, _⟩ ⟨b, _⟩ hab => Subtype.ext (funext fun j => by have := congrFun hab j.succ; simpa using this))
      ?_ (fun _ => rfl)
    intro n hn
    have hn0 : n 0 = 0 := by by_contra hne; exact hn (hzero n hne)
    have hcons : Fin.cons (0 : ℕ) (fun j => n j.succ) = n := by
      rw [← hn0]; funext j; exact Fin.cases rfl (fun _ => rfl) j
    exact ⟨⟨fun j => n j.succ, by simpa [hcons] using hn⟩, hcons⟩
  rw [h1]
  refine tsum_congr fun tail => ?_
  simp only [hsKPad0, Fin.cons_zero, ↓reduceIte, Fin.cons_succ, Fin.prod_univ_succ, orthoQHermite_zero,
    Complex.ofReal_one, one_mul]

/-- Freeze coordinate `0` of `F : (Fin (k + 1) → ℕ) → ℂ` at `y ∈ [-bohrRawRadius lam, bohrRawRadius lam]`. -/
def hsKEval0 (lam : ℝ) {k : ℕ} (F : (Fin (k + 1) → ℕ) → ℂ) (y : ℝ) (tail : Fin k → ℕ) : ℂ :=
  ∑' m : ℕ, F (Fin.cons m tail) * ((orthoQHermite lam m y : ℝ) : ℂ)

theorem hsK_eval0 {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 2 ≤ s)
    {F : (Fin (k + 1) → ℕ) → ℂ} (hF : IsHsK s F)
    {y : ℝ} (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    IsHsK s (hsKEval0 lam F y) ∧
    hsKNorm s (hsKEval0 lam F y) ≤ Real.sqrt 2 * qHermiteConst lam * hsKNorm s F := by
  let E1 := (finConsNatEquiv k).trans (Equiv.prodComm ℕ (Fin k → ℕ))
  have hwt1 : ∀ (m : ℕ) (tail : Fin k → ℕ), hsKWeight s (Fin.cons m tail) = ((m : ℝ) + 1) ^ (2 * s) * hsKWeight s tail := fun m tail => by
    unfold hsKWeight; rw [Fin.prod_univ_succ]; simp
  have hF_prod : Summable (fun q : (Fin k → ℕ) × ℕ =>
      hsKWeight s q.1 * (((q.2 : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons q.2 q.1)‖ ^ 2)) := by
    have hrew : (fun q : (Fin k → ℕ) × ℕ => hsKWeight s q.1 * (((q.2 : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons q.2 q.1)‖ ^ 2)) =
        (fun n : Fin (k + 1) → ℕ => hsKWeight s n * ‖F n‖ ^ 2) ∘ E1.symm := by
      funext q; dsimp only [Function.comp_apply, E1, finConsNatEquiv]
      change hsKWeight s q.1 * (((q.2 : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons q.2 q.1)‖ ^ 2) =
        hsKWeight s (Fin.cons q.2 q.1) * ‖F (Fin.cons q.2 q.1)‖ ^ 2
      rw [hwt1]; ring
    rw [hrew]; exact hF.comp_injective E1.symm.injective
  have hF_split := (summable_prod_of_nonneg (fun q => by have := hsKWeight_pos s q.1; positivity)).mp hF_prod
  have hslice : ∀ tail : Fin k → ℕ, IsHs1 s (fun m => F (Fin.cons m tail)) := fun tail => by
    have h1 := hF_split.1 tail
    have hw := hsKWeight_pos s tail
    exact (h1.mul_left (hsKWeight s tail)⁻¹).congr fun m => by
      dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
  have hpt : ∀ tail : Fin k → ℕ, hsKWeight s tail * ‖hsKEval0 lam F y tail‖ ^ 2 ≤
      (Real.sqrt 2 * qHermiteConst lam) ^ 2 *
        ∑' m : ℕ, hsKWeight s tail * (((m : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons m tail)‖ ^ 2) := fun tail => by
    have he := (hs1_eval_abs_le hl hs (hslice tail) hy).2
    have hBq := qHermiteConst_pos hl
    rw [tsum_mul_left]
    have hsq : ‖hsKEval0 lam F y tail‖ ^ 2 ≤ (Real.sqrt 2 * qHermiteConst lam) ^ 2 * hs1NormSq s (fun m => F (Fin.cons m tail)) := by
      calc ‖hsKEval0 lam F y tail‖ ^ 2 ≤ (Real.sqrt 2 * qHermiteConst lam * hs1Norm s (fun m => F (Fin.cons m tail))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) he 2
        _ = (Real.sqrt 2 * qHermiteConst lam) ^ 2 * hs1NormSq s (fun m => F (Fin.cons m tail)) := by
            unfold hs1Norm; rw [mul_pow, Real.sq_sqrt (hs1NormSq_nonneg s _)]
    calc hsKWeight s tail * ‖hsKEval0 lam F y tail‖ ^ 2
        ≤ hsKWeight s tail * ((Real.sqrt 2 * qHermiteConst lam) ^ 2 * hs1NormSq s (fun m => F (Fin.cons m tail))) :=
          mul_le_mul_of_nonneg_left hsq (hsKWeight_pos s tail).le
      _ = (Real.sqrt 2 * qHermiteConst lam) ^ 2 * (hsKWeight s tail * hs1NormSq s (fun m => F (Fin.cons m tail))) := by ring
  have hsum : IsHsK s (hsKEval0 lam F y) :=
    (hF_split.2.mul_left _).of_nonneg_of_le (fun tail => by have := hsKWeight_pos s tail; positivity) hpt
  refine ⟨hsum, ?_⟩
  have hF_eq : hsKNormSq s F = ∑' tail : Fin k → ℕ, ∑' m : ℕ,
      hsKWeight s tail * (((m : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons m tail)‖ ^ 2) := by
    unfold hsKNormSq; rw [← Equiv.tsum_eq E1.symm]
    have hrew : (fun q : (Fin k → ℕ) × ℕ => hsKWeight s (E1.symm q) * ‖F (E1.symm q)‖ ^ 2) =
        fun q => hsKWeight s q.1 * (((q.2 : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons q.2 q.1)‖ ^ 2) := by
      funext q; dsimp only [E1, finConsNatEquiv]
      change hsKWeight s (Fin.cons q.2 q.1) * ‖F (Fin.cons q.2 q.1)‖ ^ 2 = _
      rw [hwt1]; ring
    rw [hrew, hF_prod.tsum_prod]
  have hsq : hsKNormSq s (hsKEval0 lam F y) ≤ (Real.sqrt 2 * qHermiteConst lam * hsKNorm s F) ^ 2 := by
    calc hsKNormSq s (hsKEval0 lam F y)
        ≤ ∑' tail : Fin k → ℕ, (Real.sqrt 2 * qHermiteConst lam) ^ 2 *
            ∑' m : ℕ, hsKWeight s tail * (((m : ℝ) + 1) ^ (2 * s) * ‖F (Fin.cons m tail)‖ ^ 2) :=
          Summable.tsum_le_tsum hpt hsum (hF_split.2.mul_left _)
      _ = (Real.sqrt 2 * qHermiteConst lam) ^ 2 * hsKNormSq s F := by rw [tsum_mul_left, ← hF_eq]
      _ = (Real.sqrt 2 * qHermiteConst lam * hsKNorm s F) ^ 2 := by
          unfold hsKNorm; conv_rhs => rw [mul_pow, Real.sq_sqrt (hsKNormSq_nonneg s F)]
  have hBq := qHermiteConst_pos hl
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hBq.le) (hsKNorm_nonneg s F)))

theorem hsKEval_eval0 {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 2 ≤ s)
    {F : (Fin (k + 1) → ℕ) → ℂ} (hF : IsHsK s F)
    {y : ℝ} (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    {xs : Fin k → ℝ} (hxs : ∀ j, xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    hsKEval lam (hsKEval0 lam F y) xs = hsKEval lam F (Fin.cons y xs) := by
  let e1 : (Fin k → ℕ) × ℕ ≃ (Fin (k + 1) → ℕ) :=
    { toFun := fun q => Fin.cons q.2 q.1
      invFun := fun n => (fun j => n j.succ, n 0)
      left_inv := fun q => Prod.ext (funext fun _ => rfl) rfl
      right_inv := fun n => Fin.cons_self_tail n }
  have hxs' : ∀ j : Fin (k + 1), (Fin.cons y xs : Fin (k + 1) → ℝ) j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j =>
    Fin.cases hy hxs j
  have hsumR := (hsK_eval_le hl hs hF hxs').1
  unfold hsKEval
  rw [← Equiv.tsum_eq e1]
  have hR_prod : Summable (fun q : (Fin k → ℕ) × ℕ =>
      F (e1 q) * ∏ j : Fin (k + 1), ((orthoQHermite lam (e1 q j) ((Fin.cons y xs : Fin (k + 1) → ℝ) j) : ℝ) : ℂ)) :=
    hsumR.comp_injective e1.injective
  rw [hR_prod.tsum_prod]
  refine tsum_congr fun tail => ?_
  unfold hsKEval0; rw [← tsum_mul_right]
  refine tsum_congr fun m => ?_
  have he : e1 (tail, m) = Fin.cons m tail := rfl
  rw [he, Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring

/-- **Pointwise Multiplication in `HsK s k` (`3 ≤ s`):**
`hsKMul hl F G` multiplies two `k`-variable `H^s` functions with algebra constant `(hs1AlgConst lam s)^k`! -/
def hsKMul {lam : ℝ} (hl : 0 < lam) : {k : ℕ} → ((Fin k → ℕ) → ℂ) → ((Fin k → ℕ) → ℂ) → ((Fin k → ℕ) → ℂ)
  | 0, F, G => fun _ => F 0 * G 0
  | k + 1, F, G =>
      -- Apply `hsKMul` in the `k` tail variables (holding `(a, b)` fixed), then `qHermDiag` in `(a, b)`!
      fun n => qHermDiag hl (fun a b => hsKMul hl (fun t => F (Fin.cons a t)) (fun t => G (Fin.cons b t)) (fun j => n j.succ)) (n 0)

/-- `k`-variable `H^s` Banach-algebra constant `(hs1AlgConst lam s)^k`. -/
def hsKAlgConst (lam : ℝ) (s k : ℕ) : ℝ :=
  (hs1AlgConst lam s) ^ k

theorem hsKAlgConst_pos {lam : ℝ} (hl : 0 < lam) (s k : ℕ) : 0 < hsKAlgConst lam s k :=
  pow_pos (hs1AlgConst_pos hl s) k

theorem hsK_mul {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 3 ≤ s) :
    ∀ {k : ℕ} {F G : (Fin k → ℕ) → ℂ}, IsHsK s F → IsHsK s G →
      IsHsK s (hsKMul hl F G) ∧
      hsKNorm s (hsKMul hl F G) ≤ hsKAlgConst lam s k * hsKNorm s F * hsKNorm s G := by
  intro k
  induction k with
  | zero =>
    intro F G _ _
    haveI : Unique (Fin 0 → ℕ) := inferInstance
    refine ⟨Summable.of_finite, ?_⟩
    have hts0 : ∀ f : (Fin 0 → ℕ) → ℝ, (∑' n : Fin 0 → ℕ, f n) = f 0 := fun f =>
      tsum_eq_single (0 : Fin 0 → ℕ) fun x hx => (hx (Subsingleton.elim _ _)).elim
    have hw0 : hsKWeight s (0 : Fin 0 → ℕ) = 1 := by unfold hsKWeight; simp
    have h1 : hsKNorm s (hsKMul hl F G) = ‖F 0 * G 0‖ := by
      unfold hsKNorm hsKNormSq hsKMul; rw [hts0, hw0, one_mul]; exact Real.sqrt_sq (norm_nonneg (F 0 * G 0))
    have h2 : hsKNorm s F = ‖F 0‖ := by
      unfold hsKNorm hsKNormSq; rw [hts0, hw0, one_mul]; exact Real.sqrt_sq (norm_nonneg (F 0))
    have h3 : hsKNorm s G = ‖G 0‖ := by
      unfold hsKNorm hsKNormSq; rw [hts0, hw0, one_mul]; exact Real.sqrt_sq (norm_nonneg (G 0))
    rw [h1, h2, h3]; unfold hsKAlgConst; rw [pow_zero, one_mul, norm_mul]
  | succ m ih =>
    intro F G hF hG
    let E := finConsNatEquiv m
    have hwt : ∀ (a : ℕ) (t : Fin m → ℕ), hsKWeight s (Fin.cons a t) = ((a : ℝ) + 1) ^ (2 * s) * hsKWeight s t := fun a t => by
      unfold hsKWeight; rw [Fin.prod_univ_succ]; simp
    have hslice_F : ∀ a : ℕ, IsHsK s (fun t => F (Fin.cons a t)) := fun a => by
      have hFp : Summable (fun p : ℕ × (Fin m → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2)) := by
        have hrew : (fun p : ℕ × (Fin m → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2)) =
            (fun n : Fin (m + 1) → ℕ => hsKWeight s n * ‖F n‖ ^ 2) ∘ E.symm := by
          funext p; dsimp only [Function.comp_apply, E, finConsNatEquiv]
          change ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2) =
            hsKWeight s (Fin.cons p.1 p.2) * ‖F (Fin.cons p.1 p.2)‖ ^ 2
          rw [hwt]; ring
        rw [hrew]; exact hF.comp_injective E.symm.injective
      have h1 := ((summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.2; positivity)).mp hFp).1 a
      have ha_pos : (0 : ℝ) < ((a : ℝ) + 1) ^ (2 * s) := by positivity
      exact (h1.mul_left (((a : ℝ) + 1) ^ (2 * s))⁻¹).congr fun t => by
        dsimp only; rw [← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul]
    have hslice_G : ∀ b : ℕ, IsHsK s (fun t => G (Fin.cons b t)) := fun b => by
      have hGp : Summable (fun p : ℕ × (Fin m → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖G (Fin.cons p.1 p.2)‖ ^ 2)) := by
        have hrew : (fun p : ℕ × (Fin m → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖G (Fin.cons p.1 p.2)‖ ^ 2)) =
            (fun n : Fin (m + 1) → ℕ => hsKWeight s n * ‖G n‖ ^ 2) ∘ E.symm := by
          funext p; dsimp only [Function.comp_apply, E, finConsNatEquiv]
          change ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖G (Fin.cons p.1 p.2)‖ ^ 2) =
            hsKWeight s (Fin.cons p.1 p.2) * ‖G (Fin.cons p.1 p.2)‖ ^ 2
          rw [hwt]; ring
        rw [hrew]; exact hG.comp_injective E.symm.injective
      have h1 := ((summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.2; positivity)).mp hGp).1 b
      have hb_pos : (0 : ℝ) < ((b : ℝ) + 1) ^ (2 * s) := by positivity
      exact (h1.mul_left (((b : ℝ) + 1) ^ (2 * s))⁻¹).congr fun t => by
        dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hb_pos.ne', one_mul]
    -- Build intermediate `(Fin (m + 2) → ℕ) → ℂ` function `H` and apply `hsK_merge01`!
    let H (n : Fin (m + 2) → ℕ) : ℂ :=
      hsKMul hl (fun t => F (Fin.cons (n 0) t)) (fun t => G (Fin.cons (n 1) t)) (fun j => n j.succ.succ)
    have hH_hs : IsHsK s H ∧ hsKNorm s H ≤ hsKAlgConst lam s m * hsKNorm s F * hsKNorm s G := by
      let E2 := finCons2NatEquiv m
      have hF_sumA : Summable (fun a : ℕ => ((a : ℝ) + 1) ^ (2 * s) * hsKNormSq s (fun t => F (Fin.cons a t))) ∧
          (∑' a : ℕ, ((a : ℝ) + 1) ^ (2 * s) * hsKNormSq s (fun t => F (Fin.cons a t))) = hsKNormSq s F := by
        have hFp : Summable (fun p : ℕ × (Fin m → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2)) := by
          have hrew : (fun p : ℕ × (Fin m → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2)) =
              (fun n : Fin (m + 1) → ℕ => hsKWeight s n * ‖F n‖ ^ 2) ∘ E.symm := by
            funext p; dsimp only [Function.comp_apply, E, finConsNatEquiv]
            change ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2) =
              hsKWeight s (Fin.cons p.1 p.2) * ‖F (Fin.cons p.1 p.2)‖ ^ 2
            rw [hwt]; ring
          rw [hrew]; exact hF.comp_injective E.symm.injective
        refine ⟨((summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.2; positivity)).mp hFp).2.congr
          fun a => by dsimp only; rw [tsum_mul_left]; rfl, ?_⟩
        have hts := hFp.tsum_prod
        have hrew2 : ∀ a : ℕ, (∑' b : Fin m → ℕ, ((a : ℝ) + 1) ^ (2 * s) * (hsKWeight s b * ‖F (Fin.cons a b)‖ ^ 2)) =
            ((a : ℝ) + 1) ^ (2 * s) * hsKNormSq s (fun t => F (Fin.cons a t)) := fun a => by
          rw [tsum_mul_left]; rfl
        simp_rw [hrew2] at hts
        rw [← hts]; unfold hsKNormSq; rw [← Equiv.tsum_eq E.symm]
        refine tsum_congr fun p => by
          dsimp only [E, finConsNatEquiv]
          change ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2) =
            hsKWeight s (Fin.cons p.1 p.2) * ‖F (Fin.cons p.1 p.2)‖ ^ 2
          rw [hwt]; ring
      have hG_sumB : Summable (fun b : ℕ => ((b : ℝ) + 1) ^ (2 * s) * hsKNormSq s (fun t => G (Fin.cons b t))) ∧
          (∑' b : ℕ, ((b : ℝ) + 1) ^ (2 * s) * hsKNormSq s (fun t => G (Fin.cons b t))) = hsKNormSq s G := by
        have hGp : Summable (fun p : ℕ × (Fin m → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖G (Fin.cons p.1 p.2)‖ ^ 2)) := by
          have hrew : (fun p : ℕ × (Fin m → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖G (Fin.cons p.1 p.2)‖ ^ 2)) =
              (fun n : Fin (m + 1) → ℕ => hsKWeight s n * ‖G n‖ ^ 2) ∘ E.symm := by
            funext p; dsimp only [Function.comp_apply, E, finConsNatEquiv]
            change ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖G (Fin.cons p.1 p.2)‖ ^ 2) =
              hsKWeight s (Fin.cons p.1 p.2) * ‖G (Fin.cons p.1 p.2)‖ ^ 2
            rw [hwt]; ring
          rw [hrew]; exact hG.comp_injective E.symm.injective
        refine ⟨((summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.2; positivity)).mp hGp).2.congr
          fun b => by dsimp only; rw [tsum_mul_left]; rfl, ?_⟩
        have hts := hGp.tsum_prod
        have hrew2 : ∀ b : ℕ, (∑' t : Fin m → ℕ, ((b : ℝ) + 1) ^ (2 * s) * (hsKWeight s t * ‖G (Fin.cons b t)‖ ^ 2)) =
            ((b : ℝ) + 1) ^ (2 * s) * hsKNormSq s (fun t => G (Fin.cons b t)) := fun b => by
          rw [tsum_mul_left]; rfl
        simp_rw [hrew2] at hts
        rw [← hts]; unfold hsKNormSq; rw [← Equiv.tsum_eq E.symm]
        refine tsum_congr fun p => by
          dsimp only [E, finConsNatEquiv]
          change ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖G (Fin.cons p.1 p.2)‖ ^ 2) =
            hsKWeight s (Fin.cons p.1 p.2) * ‖G (Fin.cons p.1 p.2)‖ ^ 2
          rw [hwt]; ring
      have hH_prod : Summable (fun q : (ℕ × ℕ) × (Fin m → ℕ) =>
          (((q.1.1 : ℝ) + 1) ^ (2 * s) * ((q.1.2 : ℝ) + 1) ^ (2 * s)) *
            (hsKWeight s q.2 * ‖hsKMul hl (fun t => F (Fin.cons q.1.1 t)) (fun t => G (Fin.cons q.1.2 t)) q.2‖ ^ 2)) := by
        rw [summable_prod_of_nonneg (fun q => by have := hsKWeight_pos s q.2; positivity)]
        refine ⟨fun p => (ih (hslice_F p.1) (hslice_G p.2)).1.mul_left ((((p.1 : ℝ) + 1) ^ (2 * s) * ((p.2 : ℝ) + 1) ^ (2 * s))), ?_⟩
        have hmaj := (hF_sumA.1.mul_of_nonneg hG_sumB.1
          (fun a => mul_nonneg (by positivity) (hsKNormSq_nonneg s _))
          (fun b => mul_nonneg (by positivity) (hsKNormSq_nonneg s _))).mul_left (hsKAlgConst lam s m ^ 2)
        refine hmaj.of_nonneg_of_le (fun _ => tsum_nonneg fun t => by have := hsKWeight_pos s t; positivity) fun p => ?_
        dsimp only; rw [tsum_mul_left]
        have hsq : hsKNormSq s (hsKMul hl (fun t => F (Fin.cons p.1 t)) (fun t => G (Fin.cons p.2 t))) ≤
            hsKAlgConst lam s m ^ 2 * hsKNormSq s (fun t => F (Fin.cons p.1 t)) * hsKNormSq s (fun t => G (Fin.cons p.2 t)) := by
          have h1 := (ih (hslice_F p.1) (hslice_G p.2)).2
          calc hsKNormSq s _ = hsKNorm s _ ^ 2 := (Real.sq_sqrt (hsKNormSq_nonneg s _)).symm
            _ ≤ (hsKAlgConst lam s m * hsKNorm s _ * hsKNorm s _) ^ 2 := pow_le_pow_left₀ (hsKNorm_nonneg s _) h1 2
            _ = _ := by unfold hsKNorm; rw [mul_pow, mul_pow, Real.sq_sqrt (hsKNormSq_nonneg s _), Real.sq_sqrt (hsKNormSq_nonneg s _)]
        calc (((p.1 : ℝ) + 1) ^ (2 * s) * ((p.2 : ℝ) + 1) ^ (2 * s)) * hsKNormSq s _
            ≤ (((p.1 : ℝ) + 1) ^ (2 * s) * ((p.2 : ℝ) + 1) ^ (2 * s)) *
                (hsKAlgConst lam s m ^ 2 * hsKNormSq s (fun t => F (Fin.cons p.1 t)) * hsKNormSq s (fun t => G (Fin.cons p.2 t))) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = _ := by ring
      have hrew_H : ∀ n : Fin (m + 2) → ℕ, hsKWeight s n * ‖H n‖ ^ 2 =
          ((((E2 n).1.1 : ℝ) + 1) ^ (2 * s) * (((E2 n).1.2 : ℝ) + 1) ^ (2 * s)) *
            (hsKWeight s (E2 n).2 * ‖hsKMul hl (fun t => F (Fin.cons (E2 n).1.1 t)) (fun t => G (Fin.cons (E2 n).1.2 t)) (E2 n).2‖ ^ 2) := fun n => by
        dsimp only [H, E2, finCons2NatEquiv, finConsNatEquiv]
        have hw : hsKWeight s n = ((n 0 : ℝ) + 1) ^ (2 * s) * ((n 1 : ℝ) + 1) ^ (2 * s) * hsKWeight s (fun j => n j.succ.succ) := by
          unfold hsKWeight; rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; simp [mul_assoc]
        rw [hw]; change (((n 0 : ℝ) + 1) ^ (2 * s) * ((n 1 : ℝ) + 1) ^ (2 * s) * hsKWeight s (fun j => n j.succ.succ)) * _ =
          (((n 0 : ℝ) + 1) ^ (2 * s) * ((n 1 : ℝ) + 1) ^ (2 * s)) *
          (hsKWeight s (fun j => n j.succ.succ) * ‖hsKMul hl (fun t => F (Fin.cons (n 0) t)) (fun t => G (Fin.cons (n 1) t)) (fun j => n j.succ.succ)‖ ^ 2)
        ring
      refine ⟨by unfold IsHsK; exact (hH_prod.comp_injective E2.injective).congr fun n => (hrew_H n).symm, ?_⟩
      have hsq : hsKNormSq s H ≤ (hsKAlgConst lam s m * hsKNorm s F * hsKNorm s G) ^ 2 := by
        unfold hsKNormSq; simp_rw [hrew_H]
        rw [Equiv.tsum_eq E2 (fun q : (ℕ × ℕ) × (Fin m → ℕ) => (((q.1.1 : ℝ) + 1) ^ (2 * s) * ((q.1.2 : ℝ) + 1) ^ (2 * s)) *
            (hsKWeight s q.2 * ‖hsKMul hl (fun t => F (Fin.cons q.1.1 t)) (fun t => G (Fin.cons q.1.2 t)) q.2‖ ^ 2)),
          hH_prod.tsum_prod]
        have hmaj_sum := (hF_sumA.1.mul_of_nonneg hG_sumB.1
          (fun a => mul_nonneg (by positivity) (hsKNormSq_nonneg s _))
          (fun b => mul_nonneg (by positivity) (hsKNormSq_nonneg s _))).mul_left (hsKAlgConst lam s m ^ 2)
        calc _ ≤ ∑' p : ℕ × ℕ, hsKAlgConst lam s m ^ 2 *
                  ((((p.1 : ℝ) + 1) ^ (2 * s) * hsKNormSq s (fun t => F (Fin.cons p.1 t))) *
                   (((p.2 : ℝ) + 1) ^ (2 * s) * hsKNormSq s (fun t => G (Fin.cons p.2 t)))) := by
              refine Summable.tsum_le_tsum (fun p => ?_)
                ((summable_prod_of_nonneg (fun q => by have := hsKWeight_pos s q.2; positivity)).mp hH_prod).2 hmaj_sum
              dsimp only; rw [tsum_mul_left]
              have h1 := (ih (hslice_F p.1) (hslice_G p.2)).2
              have hsq1 : hsKNormSq s (hsKMul hl (fun t => F (Fin.cons p.1 t)) (fun t => G (Fin.cons p.2 t))) ≤
                  hsKAlgConst lam s m ^ 2 * hsKNormSq s (fun t => F (Fin.cons p.1 t)) * hsKNormSq s (fun t => G (Fin.cons p.2 t)) := by
                calc hsKNormSq s (hsKMul hl (fun t => F (Fin.cons p.1 t)) (fun t => G (Fin.cons p.2 t)))
                    = hsKNorm s (hsKMul hl (fun t => F (Fin.cons p.1 t)) (fun t => G (Fin.cons p.2 t))) ^ 2 := (Real.sq_sqrt (hsKNormSq_nonneg s _)).symm
                  _ ≤ (hsKAlgConst lam s m * hsKNorm s (fun t => F (Fin.cons p.1 t)) * hsKNorm s (fun t => G (Fin.cons p.2 t))) ^ 2 := pow_le_pow_left₀ (hsKNorm_nonneg s _) h1 2
                  _ = hsKAlgConst lam s m ^ 2 * hsKNormSq s (fun t => F (Fin.cons p.1 t)) * hsKNormSq s (fun t => G (Fin.cons p.2 t)) := by
                      unfold hsKNorm; rw [mul_pow, mul_pow, Real.sq_sqrt (hsKNormSq_nonneg s _), Real.sq_sqrt (hsKNormSq_nonneg s _)]
              calc (((p.1 : ℝ) + 1) ^ (2 * s) * ((p.2 : ℝ) + 1) ^ (2 * s)) * hsKNormSq s (hsKMul hl (fun t => F (Fin.cons p.1 t)) (fun t => G (Fin.cons p.2 t)))
                  ≤ (((p.1 : ℝ) + 1) ^ (2 * s) * ((p.2 : ℝ) + 1) ^ (2 * s)) *
                      (hsKAlgConst lam s m ^ 2 * hsKNormSq s (fun t => F (Fin.cons p.1 t)) * hsKNormSq s (fun t => G (Fin.cons p.2 t))) :=
                    mul_le_mul_of_nonneg_left hsq1 (by positivity)
                _ = _ := by ring
          _ = hsKAlgConst lam s m ^ 2 * (hsKNormSq s F * hsKNormSq s G) := by
              rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hF_sumA.1.norm hG_sumB.1.norm,
                hF_sumA.2, hG_sumB.2]
          _ = (hsKAlgConst lam s m * hsKNorm s F * hsKNorm s G) ^ 2 := by
              unfold hsKNorm; rw [mul_pow, mul_pow, Real.sq_sqrt (hsKNormSq_nonneg s F), Real.sq_sqrt (hsKNormSq_nonneg s G)]; ring
      have hKnn := (hsKAlgConst_pos hl s m).le
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (mul_nonneg hKnn (hsKNorm_nonneg s F)) (hsKNorm_nonneg s G)))
    have hm_eq : hsKMul hl F G = hsKMerge01 hl H := by
      funext n; simp [hsKMul, hsKMerge01, liftOp2, H]
    rw [hm_eq]
    have hmg := hsK_merge01 hl hs hH_hs.1
    refine ⟨hmg.1, hmg.2.trans ?_⟩
    calc hs1AlgConst lam s * hsKNorm s H
        ≤ hs1AlgConst lam s * (hsKAlgConst lam s m * hsKNorm s F * hsKNorm s G) :=
          mul_le_mul_of_nonneg_left hH_hs.2 (hs1AlgConst_pos hl s).le
      _ = hsKAlgConst lam s (m + 1) * hsKNorm s F * hsKNorm s G := by
          unfold hsKAlgConst; rw [pow_succ']; ring

theorem hsKEval_mul {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 3 ≤ s) :
    ∀ {k : ℕ} {F G : (Fin k → ℕ) → ℂ}, IsHsK s F → IsHsK s G →
      ∀ {xs : Fin k → ℝ}, (∀ j, xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
        hsKEval lam (hsKMul hl F G) xs = hsKEval lam F xs * hsKEval lam G xs := by
  intro k
  induction k with
  | zero =>
    intro F G _ _ xs _
    haveI : Unique (Fin 0 → ℕ) := inferInstance
    have hts0 : ∀ f : (Fin 0 → ℕ) → ℂ, (∑' n : Fin 0 → ℕ, f n) = f 0 := fun f =>
      tsum_eq_single (0 : Fin 0 → ℕ) fun x hx => (hx (Subsingleton.elim _ _)).elim
    unfold hsKEval hsKMul; rw [hts0, hts0, hts0]; simp
  | succ m ih =>
    intro F G hF hG xs hxs
    let E := finConsNatEquiv m
    let E2 := finCons2NatEquiv m
    have hwt : ∀ (a : ℕ) (t : Fin m → ℕ), hsKWeight s (Fin.cons a t) = ((a : ℝ) + 1) ^ (2 * s) * hsKWeight s t := fun a t => by
      unfold hsKWeight; rw [Fin.prod_univ_succ]; simp
    have hslice_F : ∀ a : ℕ, IsHsK s (fun t => F (Fin.cons a t)) := fun a => by
      have hFp : Summable (fun p : ℕ × (Fin m → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2)) := by
        have hrew : (fun p : ℕ × (Fin m → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2)) =
            (fun n : Fin (m + 1) → ℕ => hsKWeight s n * ‖F n‖ ^ 2) ∘ E.symm := by
          funext p; dsimp only [Function.comp_apply, E, finConsNatEquiv]
          change ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2) =
            hsKWeight s (Fin.cons p.1 p.2) * ‖F (Fin.cons p.1 p.2)‖ ^ 2
          rw [hwt]; ring
        rw [hrew]; exact hF.comp_injective E.symm.injective
      have h1 := ((summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.2; positivity)).mp hFp).1 a
      exact (h1.mul_left (((a : ℝ) + 1) ^ (2 * s))⁻¹).congr fun t => by
        dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have hslice_G : ∀ b : ℕ, IsHsK s (fun t => G (Fin.cons b t)) := fun b => by
      have hGp : Summable (fun p : ℕ × (Fin m → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖G (Fin.cons p.1 p.2)‖ ^ 2)) := by
        have hrew : (fun p : ℕ × (Fin m → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖G (Fin.cons p.1 p.2)‖ ^ 2)) =
            (fun n : Fin (m + 1) → ℕ => hsKWeight s n * ‖G n‖ ^ 2) ∘ E.symm := by
          funext p; dsimp only [Function.comp_apply, E, finConsNatEquiv]
          change ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖G (Fin.cons p.1 p.2)‖ ^ 2) =
            hsKWeight s (Fin.cons p.1 p.2) * ‖G (Fin.cons p.1 p.2)‖ ^ 2
          rw [hwt]; ring
        rw [hrew]; exact hG.comp_injective E.symm.injective
      have h1 := ((summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.2; positivity)).mp hGp).1 b
      exact (h1.mul_left (((b : ℝ) + 1) ^ (2 * s))⁻¹).congr fun t => by
        dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    let H (n : Fin (m + 2) → ℕ) : ℂ :=
      hsKMul hl (fun t => F (Fin.cons (n 0) t)) (fun t => G (Fin.cons (n 1) t)) (fun j => n j.succ.succ)
    have hH_hs : IsHsK s H := by
      -- Reuse exact same proof as in `hsK_mul` via `hsK_tensor`? Even faster: direct `summable_prod_of_nonneg`!
      have hF_sumA : Summable (fun a : ℕ => ((a : ℝ) + 1) ^ (2 * s) * hsKNormSq s (fun t => F (Fin.cons a t))) := by
        have hFp : Summable (fun p : ℕ × (Fin m → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2)) := by
          have hrew : (fun p : ℕ × (Fin m → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2)) =
              (fun n : Fin (m + 1) → ℕ => hsKWeight s n * ‖F n‖ ^ 2) ∘ E.symm := by
            funext p; dsimp only [Function.comp_apply, E, finConsNatEquiv]
            change ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2) =
              hsKWeight s (Fin.cons p.1 p.2) * ‖F (Fin.cons p.1 p.2)‖ ^ 2
            rw [hwt]; ring
          rw [hrew]; exact hF.comp_injective E.symm.injective
        exact ((summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.2; positivity)).mp hFp).2.congr
          fun a => by dsimp only; rw [tsum_mul_left]; rfl
      have hG_sumB : Summable (fun b : ℕ => ((b : ℝ) + 1) ^ (2 * s) * hsKNormSq s (fun t => G (Fin.cons b t))) := by
        have hGp : Summable (fun p : ℕ × (Fin m → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖G (Fin.cons p.1 p.2)‖ ^ 2)) := by
          have hrew : (fun p : ℕ × (Fin m → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖G (Fin.cons p.1 p.2)‖ ^ 2)) =
              (fun n : Fin (m + 1) → ℕ => hsKWeight s n * ‖G n‖ ^ 2) ∘ E.symm := by
            funext p; dsimp only [Function.comp_apply, E, finConsNatEquiv]
            change ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖G (Fin.cons p.1 p.2)‖ ^ 2) =
              hsKWeight s (Fin.cons p.1 p.2) * ‖G (Fin.cons p.1 p.2)‖ ^ 2
            rw [hwt]; ring
          rw [hrew]; exact hG.comp_injective E.symm.injective
        exact ((summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.2; positivity)).mp hGp).2.congr
          fun b => by dsimp only; rw [tsum_mul_left]; rfl
      have hH_prod : Summable (fun q : (ℕ × ℕ) × (Fin m → ℕ) =>
          (((q.1.1 : ℝ) + 1) ^ (2 * s) * ((q.1.2 : ℝ) + 1) ^ (2 * s)) *
            (hsKWeight s q.2 * ‖hsKMul hl (fun t => F (Fin.cons q.1.1 t)) (fun t => G (Fin.cons q.1.2 t)) q.2‖ ^ 2)) := by
        rw [summable_prod_of_nonneg (fun q => by have := hsKWeight_pos s q.2; positivity)]
        refine ⟨fun p => (hsK_mul hl hs (hslice_F p.1) (hslice_G p.2)).1.mul_left ((((p.1 : ℝ) + 1) ^ (2 * s) * ((p.2 : ℝ) + 1) ^ (2 * s))), ?_⟩
        refine ((hF_sumA.mul_of_nonneg hG_sumB (fun _ => mul_nonneg (by positivity) (hsKNormSq_nonneg s _))
          (fun _ => mul_nonneg (by positivity) (hsKNormSq_nonneg s _))).mul_left (hsKAlgConst lam s m ^ 2)).of_nonneg_of_le
          (fun _ => tsum_nonneg fun t => by have := hsKWeight_pos s t; positivity) fun p => ?_
        dsimp only; rw [tsum_mul_left]
        have h1 := (hsK_mul hl hs (hslice_F p.1) (hslice_G p.2)).2
        have hsq : hsKNormSq s (hsKMul hl (fun t => F (Fin.cons p.1 t)) (fun t => G (Fin.cons p.2 t))) ≤
            hsKAlgConst lam s m ^ 2 * hsKNormSq s (fun t => F (Fin.cons p.1 t)) * hsKNormSq s (fun t => G (Fin.cons p.2 t)) := by
          calc hsKNormSq s (hsKMul hl (fun t => F (Fin.cons p.1 t)) (fun t => G (Fin.cons p.2 t)))
              = hsKNorm s (hsKMul hl (fun t => F (Fin.cons p.1 t)) (fun t => G (Fin.cons p.2 t))) ^ 2 := (Real.sq_sqrt (hsKNormSq_nonneg s _)).symm
            _ ≤ (hsKAlgConst lam s m * hsKNorm s (fun t => F (Fin.cons p.1 t)) * hsKNorm s (fun t => G (Fin.cons p.2 t))) ^ 2 := pow_le_pow_left₀ (hsKNorm_nonneg s _) h1 2
            _ = hsKAlgConst lam s m ^ 2 * hsKNormSq s (fun t => F (Fin.cons p.1 t)) * hsKNormSq s (fun t => G (Fin.cons p.2 t)) := by
                unfold hsKNorm; rw [mul_pow, mul_pow, Real.sq_sqrt (hsKNormSq_nonneg s _), Real.sq_sqrt (hsKNormSq_nonneg s _)]
        calc (((p.1 : ℝ) + 1) ^ (2 * s) * ((p.2 : ℝ) + 1) ^ (2 * s)) * hsKNormSq s (hsKMul hl (fun t => F (Fin.cons p.1 t)) (fun t => G (Fin.cons p.2 t)))
            ≤ (((p.1 : ℝ) + 1) ^ (2 * s) * ((p.2 : ℝ) + 1) ^ (2 * s)) *
                (hsKAlgConst lam s m ^ 2 * hsKNormSq s (fun t => F (Fin.cons p.1 t)) * hsKNormSq s (fun t => G (Fin.cons p.2 t))) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = _ := by ring
      have hrew_H : (fun n : Fin (m + 2) → ℕ => hsKWeight s n * ‖H n‖ ^ 2) =
          (fun q : (ℕ × ℕ) × (Fin m → ℕ) => (((q.1.1 : ℝ) + 1) ^ (2 * s) * ((q.1.2 : ℝ) + 1) ^ (2 * s)) *
            (hsKWeight s q.2 * ‖hsKMul hl (fun t => F (Fin.cons q.1.1 t)) (fun t => G (Fin.cons q.1.2 t)) q.2‖ ^ 2)) ∘ E2 := by
        funext n; dsimp only [Function.comp_apply, H, E2, finCons2NatEquiv, finConsNatEquiv]
        have hw : hsKWeight s n = ((n 0 : ℝ) + 1) ^ (2 * s) * ((n 1 : ℝ) + 1) ^ (2 * s) * hsKWeight s (fun j => n j.succ.succ) := by
          unfold hsKWeight; rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; simp [mul_assoc]
        rw [hw]; change _ = (((n 0 : ℝ) + 1) ^ (2 * s) * ((n 1 : ℝ) + 1) ^ (2 * s)) *
          (hsKWeight s (fun j => n j.succ.succ) * ‖hsKMul hl (fun t => F (Fin.cons (n 0) t)) (fun t => G (Fin.cons (n 1) t)) (fun j => n j.succ.succ)‖ ^ 2)
        ring
      unfold IsHsK; rw [hrew_H]; exact hH_prod.comp_injective E2.injective
    have hm_eq : hsKMul hl F G = hsKMerge01 hl H := by funext n; simp [hsKMul, hsKMerge01, liftOp2, H]
    rw [hm_eq, hsKEval_merge01 hl hs hH_hs hxs]
    have hxs2 : ∀ j : Fin (m + 2), (Fin.cons (xs 0) xs : Fin (m + 2) → ℝ) j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j =>
      Fin.cases (hxs 0) (fun i => hxs i) j
    have hH_ev : Summable (fun q : (ℕ × ℕ) × (Fin m → ℕ) =>
        H (E2.symm q) * ∏ j : Fin (m + 2), ((orthoQHermite lam (E2.symm q j) ((Fin.cons (xs 0) xs : Fin (m + 2) → ℝ) j) : ℝ) : ℂ)) :=
      (hsK_eval_le hl (by omega) hH_hs hxs2).1.comp_injective E2.symm.injective
    have hF_ev : Summable (fun q : ℕ × (Fin m → ℕ) =>
        F (E.symm q) * ∏ j : Fin (m + 1), ((orthoQHermite lam (E.symm q j) (xs j) : ℝ) : ℂ)) :=
      (hsK_eval_le hl (by omega) hF hxs).1.comp_injective E.symm.injective
    have hG_ev : Summable (fun q : ℕ × (Fin m → ℕ) =>
        G (E.symm q) * ∏ j : Fin (m + 1), ((orthoQHermite lam (E.symm q j) (xs j) : ℝ) : ℂ)) :=
      (hsK_eval_le hl (by omega) hG hxs).1.comp_injective E.symm.injective
    unfold hsKEval
    rw [← Equiv.tsum_eq E2.symm, ← Equiv.tsum_eq E.symm, ← Equiv.tsum_eq E.symm,
      hH_ev.tsum_prod, hF_ev.tsum_prod, hG_ev.tsum_prod]
    have hL_p : ∀ p : ℕ × ℕ,
        (∑' tail : Fin m → ℕ, H (E2.symm (p, tail)) *
          ∏ j : Fin (m + 2), ((orthoQHermite lam (E2.symm (p, tail) j) ((Fin.cons (xs 0) xs : Fin (m + 2) → ℝ) j) : ℝ) : ℂ)) =
        (∑' tail : Fin m → ℕ, F (E.symm (p.1, tail)) * ∏ j : Fin (m + 1), ((orthoQHermite lam (E.symm (p.1, tail) j) (xs j) : ℝ) : ℂ)) *
        (∑' tail : Fin m → ℕ, G (E.symm (p.2, tail)) * ∏ j : Fin (m + 1), ((orthoQHermite lam (E.symm (p.2, tail) j) (xs j) : ℝ) : ℂ)) := by
      intro p
      have h1 : (∑' tail : Fin m → ℕ, H (E2.symm (p, tail)) *
          ∏ j : Fin (m + 2), ((orthoQHermite lam (E2.symm (p, tail) j) ((Fin.cons (xs 0) xs : Fin (m + 2) → ℝ) j) : ℝ) : ℂ)) =
          ((orthoQHermite lam p.1 (xs 0) : ℝ) : ℂ) * ((orthoQHermite lam p.2 (xs 0) : ℝ) : ℂ) *
            hsKEval lam (hsKMul hl (fun t => F (Fin.cons p.1 t)) (fun t => G (Fin.cons p.2 t))) (fun j => xs j.succ) := by
        unfold hsKEval; rw [← tsum_mul_left]; refine tsum_congr fun tail => ?_
        have he2 : E2.symm (p, tail) = Fin.cons p.1 (Fin.cons p.2 tail) := rfl
        have h11 : (Fin.cons p.1 (Fin.cons p.2 tail) : Fin (m + 2) → ℕ) 1 = p.2 := rfl
        rw [he2]; unfold H
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, h11]; ring
      have h2 : (∑' tail : Fin m → ℕ, F (E.symm (p.1, tail)) * ∏ j : Fin (m + 1), ((orthoQHermite lam (E.symm (p.1, tail) j) (xs j) : ℝ) : ℂ)) =
          ((orthoQHermite lam p.1 (xs 0) : ℝ) : ℂ) * hsKEval lam (fun t => F (Fin.cons p.1 t)) (fun j => xs j.succ) := by
        unfold hsKEval; rw [← tsum_mul_left]; refine tsum_congr fun tail => ?_
        have he1 : E.symm (p.1, tail) = Fin.cons p.1 tail := rfl
        rw [he1, Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
      have h3 : (∑' tail : Fin m → ℕ, G (E.symm (p.2, tail)) * ∏ j : Fin (m + 1), ((orthoQHermite lam (E.symm (p.2, tail) j) (xs j) : ℝ) : ℂ)) =
          ((orthoQHermite lam p.2 (xs 0) : ℝ) : ℂ) * hsKEval lam (fun t => G (Fin.cons p.2 t)) (fun j => xs j.succ) := by
        unfold hsKEval; rw [← tsum_mul_left]; refine tsum_congr fun tail => ?_
        have he1 : E.symm (p.2, tail) = Fin.cons p.2 tail := rfl
        rw [he1, Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
      rw [h1, h2, h3, ih (hslice_F p.1) (hslice_G p.2) (fun j => hxs j.succ)]; ring
    simp_rw [hL_p]
    have hF1n : Summable (fun a : ℕ => ‖∑' tail : Fin m → ℕ, F (E.symm (a, tail)) *
        ∏ j : Fin (m + 1), ((orthoQHermite lam (E.symm (a, tail) j) (xs j) : ℝ) : ℂ)‖) := by
      have hFn := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hF_ev.norm
      exact hFn.2.of_nonneg_of_le (fun _ => norm_nonneg _) fun a => norm_tsum_le_tsum_norm (hFn.1 a)
    have hG1n : Summable (fun b : ℕ => ‖∑' tail : Fin m → ℕ, G (E.symm (b, tail)) *
        ∏ j : Fin (m + 1), ((orthoQHermite lam (E.symm (b, tail) j) (xs j) : ℝ) : ℂ)‖) := by
      have hGn := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hG_ev.norm
      exact hGn.2.of_nonneg_of_le (fun _ => norm_nonneg _) fun b => norm_tsum_le_tsum_norm (hGn.1 b)
    exact (tsum_mul_tsum_of_summable_norm hF1n hG1n).symm

/-- Powers of `C` in the `HsK s k` Banach algebra (`hsKPow hl C 0 = 1`, `hsKPow hl C (n+1) = hsKMul hl C (hsKPow hl C n)`). -/
def hsKPow {lam : ℝ} (hl : 0 < lam) {k : ℕ} (C : (Fin k → ℕ) → ℂ) : ℕ → ((Fin k → ℕ) → ℂ)
  | 0 => hsKConst 1
  | n + 1 => hsKMul hl C (hsKPow hl C n)

theorem hsKPow_bound {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 3 ≤ s)
    {C : (Fin k → ℕ) → ℂ} (hC : IsHsK s C) (n : ℕ) :
    IsHsK s (hsKPow hl C n) ∧
    hsKNorm s (hsKPow hl C n) ≤ (hsKAlgConst lam s k * hsKNorm s C) ^ n := by
  induction n with
  | zero =>
    have h0 := hsK_const s k (1 : ℂ)
    exact ⟨h0.1, by rw [hsKPow, h0.2]; simp⟩
  | succ m ih =>
    have hm := hsK_mul hl hs hC ih.1
    refine ⟨hm.1, hm.2.trans ?_⟩
    rw [pow_succ']
    have hK := (hsKAlgConst_pos hl s k).le
    have hCn := hsKNorm_nonneg s C
    calc hsKAlgConst lam s k * hsKNorm s C * hsKNorm s (hsKPow hl C m)
        ≤ hsKAlgConst lam s k * hsKNorm s C * (hsKAlgConst lam s k * hsKNorm s C) ^ m :=
          mul_le_mul_of_nonneg_left ih.2 (mul_nonneg hK hCn)

theorem hsKEval_pow {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 3 ≤ s)
    {C : (Fin k → ℕ) → ℂ} (hC : IsHsK s C) (n : ℕ)
    {xs : Fin k → ℝ} (hxs : ∀ j, xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    hsKEval lam (hsKPow hl C n) xs = (hsKEval lam C xs) ^ n := by
  induction n with
  | zero => simp [hsKPow, hsKEval_const]
  | succ m ih =>
    rw [hsKPow, hsKEval_mul hl hs hC (hsKPow_bound hl hs hC m).1 hxs, ih, pow_succ']

theorem hsKPow_sub_bound {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 3 ≤ s)
    {C₁ C₂ : (Fin k → ℕ) → ℂ} (hC₁ : IsHsK s C₁) (hC₂ : IsHsK s C₂)
    {ρ : ℝ} (hρ₁ : hsKAlgConst lam s k * hsKNorm s C₁ ≤ ρ)
    (hρ₂ : hsKAlgConst lam s k * hsKNorm s C₂ ≤ ρ) (n : ℕ) :
    hsKNorm s (fun j => hsKPow hl C₁ n j - hsKPow hl C₂ n j) ≤
      (n : ℝ) * ρ ^ (n - 1) * (hsKAlgConst lam s k * hsKNorm s (fun j => C₁ j - C₂ j)) := by
  have hK := (hsKAlgConst_pos hl s k).le
  have hρ_nn : 0 ≤ ρ := (mul_nonneg hK (hsKNorm_nonneg s C₁)).trans hρ₁
  induction n with
  | zero =>
    have h0 : (fun j => hsKPow hl C₁ 0 j - hsKPow hl C₂ 0 j) = 0 := funext fun _ => sub_self _
    rw [h0, (hsKNorm_zero s k).2]; simp
  | succ m ih =>
    have hsplit : (fun j => hsKPow hl C₁ (m + 1) j - hsKPow hl C₂ (m + 1) j) =
        fun j => hsKMul hl (fun t => C₁ t - C₂ t) (hsKPow hl C₁ m) j +
                 hsKMul hl C₂ (fun t => hsKPow hl C₁ m t - hsKPow hl C₂ m t) j := by
      -- Prove pointwise linearity of `hsKMul` by noting `hsKMul` is bilinear!
      have hbil : ∀ {d : ℕ} (A₁ A₂ B₁ B₂ : (Fin d → ℕ) → ℂ) (j : Fin d → ℕ),
          IsHsK s A₁ → IsHsK s A₂ → IsHsK s B₁ → IsHsK s B₂ →
          hsKMul hl A₁ B₁ j - hsKMul hl A₂ B₂ j =
            hsKMul hl (fun t => A₁ t - A₂ t) B₁ j + hsKMul hl A₂ (fun t => B₁ t - B₂ t) j := by
        intro d
        induction d with
        | zero => intro A₁ A₂ B₁ B₂ j _ _ _ _; simp only [hsKMul]; ring
        | succ r ihr =>
          intro A₁ A₂ B₁ B₂ j hA₁ hA₂ hB₁ hB₂
          -- For fixed `j`, `qHermDiag` is a `tsum` over `ℕ × ℕ` of summable terms!
          let E := finConsNatEquiv r
          have hwt : ∀ (a : ℕ) (t : Fin r → ℕ), hsKWeight s (Fin.cons a t) = ((a : ℝ) + 1) ^ (2 * s) * hsKWeight s t := fun a t => by
            unfold hsKWeight; rw [Fin.prod_univ_succ]; simp
          have hslice : ∀ {X : (Fin (r + 1) → ℕ) → ℂ}, IsHsK s X → ∀ a, IsHsK s (fun t => X (Fin.cons a t)) := fun {X} hX a => by
            have hXp : Summable (fun p : ℕ × (Fin r → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖X (Fin.cons p.1 p.2)‖ ^ 2)) := by
              have hrew : (fun p : ℕ × (Fin r → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖X (Fin.cons p.1 p.2)‖ ^ 2)) =
                  (fun n : Fin (r + 1) → ℕ => hsKWeight s n * ‖X n‖ ^ 2) ∘ E.symm := by
                funext p; dsimp only [Function.comp_apply, E, finConsNatEquiv]
                change ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖X (Fin.cons p.1 p.2)‖ ^ 2) =
                  hsKWeight s (Fin.cons p.1 p.2) * ‖X (Fin.cons p.1 p.2)‖ ^ 2
                rw [hwt]; ring
              rw [hrew]; exact hX.comp_injective E.symm.injective
            have h1 := ((summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.2; positivity)).mp hXp).1 a
            exact (h1.mul_left (((a : ℝ) + 1) ^ (2 * s))⁻¹).congr fun t => by
              dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
          have hterm_sum : ∀ {X Y : (Fin (r + 1) → ℕ) → ℂ}, IsHsK s X → IsHsK s Y →
              Summable (fun p : ℕ × ℕ => hsKMul hl (fun t => X (Fin.cons p.1 t)) (fun t => Y (Fin.cons p.2 t))
                (fun i => j i.succ) * ((tripleQH hl p.1 p.2 (j 0) : ℝ) : ℂ)) := fun {X Y} hX hY => by
            -- Bound by `qHermiteConst lam * (j 0 + 1) * ‖hsKMul ...‖` and use `hsK_mul`!
            have hBq := qHermiteConst_pos hl
            have hX1 : Summable (fun a : ℕ => hsKNorm s (fun t => X (Fin.cons a t))) := by
              have hXsq : Summable (fun a : ℕ => ((a : ℝ) + 1) ^ (2 * s) * hsKNormSq s (fun t => X (Fin.cons a t))) := by
                have hXp : Summable (fun p : ℕ × (Fin r → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖X (Fin.cons p.1 p.2)‖ ^ 2)) := by
                  have hrew : (fun p : ℕ × (Fin r → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖X (Fin.cons p.1 p.2)‖ ^ 2)) =
                      (fun n : Fin (r + 1) → ℕ => hsKWeight s n * ‖X n‖ ^ 2) ∘ E.symm := by
                    funext p; dsimp only [Function.comp_apply, E, finConsNatEquiv]
                    change ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖X (Fin.cons p.1 p.2)‖ ^ 2) =
                      hsKWeight s (Fin.cons p.1 p.2) * ‖X (Fin.cons p.1 p.2)‖ ^ 2
                    rw [hwt]; ring
                  rw [hrew]; exact hX.comp_injective E.symm.injective
                exact ((summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.2; positivity)).mp hXp).2.congr
                  fun a => by dsimp only; rw [tsum_mul_left]; rfl
              have hcs := tsum_mul_le_sqrt_mul_sqrt
                (a := fun a : ℕ => (((a : ℝ) + 1) ^ s)⁻¹) (b := fun a : ℕ => ((a : ℝ) + 1) ^ s * hsKNorm s (fun t => X (Fin.cons a t)))
                (fun _ => by positivity) (fun _ => mul_nonneg (by positivity) (hsKNorm_nonneg s _))
                (tsum_inv_succ_sq_le_two.1.of_nonneg_of_le (fun _ => sq_nonneg _) fun a => by
                  rw [inv_pow, ← pow_mul]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) (by omega)))
                (hXsq.congr fun a => by unfold hsKNorm; rw [mul_pow, ← pow_mul, mul_comm s 2, Real.sq_sqrt (hsKNormSq_nonneg s _)])
              exact hcs.1.congr fun a => by field_simp [(by positivity : (0 : ℝ) < ((a : ℝ) + 1) ^ s).ne']
            have hY1 : Summable (fun b : ℕ => hsKNorm s (fun t => Y (Fin.cons b t))) := by
              have hYsq : Summable (fun b : ℕ => ((b : ℝ) + 1) ^ (2 * s) * hsKNormSq s (fun t => Y (Fin.cons b t))) := by
                have hYp : Summable (fun p : ℕ × (Fin r → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖Y (Fin.cons p.1 p.2)‖ ^ 2)) := by
                  have hrew : (fun p : ℕ × (Fin r → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖Y (Fin.cons p.1 p.2)‖ ^ 2)) =
                      (fun n : Fin (r + 1) → ℕ => hsKWeight s n * ‖Y n‖ ^ 2) ∘ E.symm := by
                    funext p; dsimp only [Function.comp_apply, E, finConsNatEquiv]
                    change ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖Y (Fin.cons p.1 p.2)‖ ^ 2) =
                      hsKWeight s (Fin.cons p.1 p.2) * ‖Y (Fin.cons p.1 p.2)‖ ^ 2
                    rw [hwt]; ring
                  rw [hrew]; exact hY.comp_injective E.symm.injective
                exact ((summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.2; positivity)).mp hYp).2.congr
                  fun b => by dsimp only; rw [tsum_mul_left]; rfl
              have hcs := tsum_mul_le_sqrt_mul_sqrt
                (a := fun b : ℕ => (((b : ℝ) + 1) ^ s)⁻¹) (b := fun b : ℕ => ((b : ℝ) + 1) ^ s * hsKNorm s (fun t => Y (Fin.cons b t)))
                (fun _ => by positivity) (fun _ => mul_nonneg (by positivity) (hsKNorm_nonneg s _))
                (tsum_inv_succ_sq_le_two.1.of_nonneg_of_le (fun _ => sq_nonneg _) fun b => by
                  rw [inv_pow, ← pow_mul]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) b]) (by omega)))
                (hYsq.congr fun b => by unfold hsKNorm; rw [mul_pow, ← pow_mul, mul_comm s 2, Real.sq_sqrt (hsKNormSq_nonneg s _)])
              exact hcs.1.congr fun b => by field_simp [(by positivity : (0 : ℝ) < ((b : ℝ) + 1) ^ s).ne']
            refine Summable.of_norm_bounded ((hX1.mul_of_nonneg hY1 (fun _ => hsKNorm_nonneg s _) (fun _ => hsKNorm_nonneg s _)).mul_left
              (qHermiteConst lam * ((j 0 : ℝ) + 1) * hsKAlgConst lam s r)) fun p => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have htq : |tripleQH hl p.1 p.2 (j 0)| ≤ qHermiteConst lam * ((j 0 : ℝ) + 1) := by
              rw [tripleQH_comm23, tripleQH_comm12]; exact tripleQH_abs_le hl (j 0) p.1 p.2
            have hm_le : ‖hsKMul hl (fun t => X (Fin.cons p.1 t)) (fun t => Y (Fin.cons p.2 t)) (fun i => j i.succ)‖ ≤
                hsKAlgConst lam s r * hsKNorm s (fun t => X (Fin.cons p.1 t)) * hsKNorm s (fun t => Y (Fin.cons p.2 t)) := by
              have h1 := hsK_mul hl hs (hslice hX p.1) (hslice hY p.2)
              have hpt : ‖hsKMul hl (fun t => X (Fin.cons p.1 t)) (fun t => Y (Fin.cons p.2 t)) (fun i => j i.succ)‖ ≤
                  hsKNorm s (hsKMul hl (fun t => X (Fin.cons p.1 t)) (fun t => Y (Fin.cons p.2 t))) := by
                have hsq : ‖hsKMul hl (fun t => X (Fin.cons p.1 t)) (fun t => Y (Fin.cons p.2 t)) (fun i => j i.succ)‖ ^ 2 ≤
                    hsKNormSq s (hsKMul hl (fun t => X (Fin.cons p.1 t)) (fun t => Y (Fin.cons p.2 t))) :=
                  (le_mul_of_one_le_left (sq_nonneg _) (hsKWeight_ge_one s _)).trans
                    (h1.1.le_tsum (fun i => j i.succ) fun n _ => mul_nonneg (hsKWeight_pos s n).le (sq_nonneg _))
                exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
              exact hpt.trans h1.2
            calc _ ≤ (hsKAlgConst lam s r * hsKNorm s (fun t => X (Fin.cons p.1 t)) * hsKNorm s (fun t => Y (Fin.cons p.2 t))) *
                    (qHermiteConst lam * ((j 0 : ℝ) + 1)) :=
                  mul_le_mul hm_le htq (abs_nonneg _)
                    (mul_nonneg (mul_nonneg (hsKAlgConst_pos hl s r).le (hsKNorm_nonneg s _)) (hsKNorm_nonneg s _))
              _ = _ := by ring
          simp only [hsKMul, qHermDiag]
          rw [← Summable.tsum_sub (hterm_sum hA₁ hB₁) (hterm_sum hA₂ hB₂),
            ← Summable.tsum_add (hterm_sum (hsK_sub s hA₁ hA₂).1 hB₁) (hterm_sum hA₂ (hsK_sub s hB₁ hB₂).1)]
          refine tsum_congr fun p => ?_
          rw [← sub_mul, ← add_mul, ihr _ _ _ _ _ (hslice hA₁ p.1) (hslice hA₂ p.1) (hslice hB₁ p.2) (hslice hB₂ p.2)]
      funext j
      exact hbil C₁ C₂ (hsKPow hl C₁ m) (hsKPow hl C₂ m) j hC₁ hC₂ (hsKPow_bound hl hs hC₁ m).1 (hsKPow_bound hl hs hC₂ m).1
    rw [hsplit]
    have h1 := hsK_mul hl hs (hsK_sub s hC₁ hC₂).1 (hsKPow_bound hl hs hC₁ m).1
    have h2 := hsK_mul hl hs hC₂ (hsK_sub s (hsKPow_bound hl hs hC₁ m).1 (hsKPow_bound hl hs hC₂ m).1).1
    have hadd := (hsK_add s h1.1 h2.1).2
    refine hadd.trans ?_
    have hb1 : hsKNorm s (hsKMul hl (fun t => C₁ t - C₂ t) (hsKPow hl C₁ m)) ≤
        ρ ^ m * (hsKAlgConst lam s k * hsKNorm s (fun t => C₁ t - C₂ t)) := by
      refine h1.2.trans ?_
      have hpm := (hsKPow_bound hl hs hC₁ m).2.trans
        (pow_le_pow_left₀ (mul_nonneg (hsKAlgConst_pos hl s k).le (hsKNorm_nonneg s C₁)) hρ₁ m)
      calc hsKAlgConst lam s k * hsKNorm s (fun t => C₁ t - C₂ t) * hsKNorm s (hsKPow hl C₁ m)
          ≤ hsKAlgConst lam s k * hsKNorm s (fun t => C₁ t - C₂ t) * ρ ^ m :=
            mul_le_mul_of_nonneg_left hpm (mul_nonneg (hsKAlgConst_pos hl s k).le (hsKNorm_nonneg s _))
        _ = _ := by ring
    have hb2 : hsKNorm s (hsKMul hl C₂ (fun t => hsKPow hl C₁ m t - hsKPow hl C₂ m t)) ≤
        (m : ℝ) * ρ ^ m * (hsKAlgConst lam s k * hsKNorm s (fun t => C₁ t - C₂ t)) := by
      refine h2.2.trans ?_
      rcases m with _ | m'
      · have h0 : (fun t => hsKPow hl C₁ 0 t - hsKPow hl C₂ 0 t) = 0 := funext fun _ => sub_self _
        rw [h0, (hsKNorm_zero s k).2]; simp
      · have hm_eq : ρ * ρ ^ m' = ρ ^ (m' + 1) := by rw [pow_succ']
        calc hsKAlgConst lam s k * hsKNorm s C₂ * hsKNorm s (fun t => hsKPow hl C₁ (m' + 1) t - hsKPow hl C₂ (m' + 1) t)
            ≤ ρ * (((m' + 1 : ℕ) : ℝ) * ρ ^ m' * (hsKAlgConst lam s k * hsKNorm s (fun t => C₁ t - C₂ t))) :=
              mul_le_mul hρ₂ ih (hsKNorm_nonneg s _) hρ_nn
          _ = ((m' + 1 : ℕ) : ℝ) * (ρ * ρ ^ m') * (hsKAlgConst lam s k * hsKNorm s (fun t => C₁ t - C₂ t)) := by ring
          _ = _ := by rw [hm_eq]
    calc _ ≤ ρ ^ m * (hsKAlgConst lam s k * hsKNorm s (fun t => C₁ t - C₂ t)) +
            (m : ℝ) * ρ ^ m * (hsKAlgConst lam s k * hsKNorm s (fun t => C₁ t - C₂ t)) := add_le_add hb1 hb2
      _ = ((m + 1 : ℕ) : ℝ) * ρ ^ m * (hsKAlgConst lam s k * hsKNorm s (fun t => C₁ t - C₂ t)) := by
          push_cast; ring

/-- Binomial coefficients `a_0 = 1`, `a_{n+1} = -((2n+1)/(2n+2)) * a_n` for `(1 + t)^{-1/2}`. -/
def invSqrtBinomCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => -(((2 * n + 1 : ℕ) : ℝ) / ((2 * n + 2 : ℕ) : ℝ)) * invSqrtBinomCoeff n

theorem invSqrtBinomCoeff_abs_le_one (n : ℕ) : |invSqrtBinomCoeff n| ≤ 1 := by
  induction n with
  | zero => simp [invSqrtBinomCoeff]
  | succ m ih =>
    simp only [invSqrtBinomCoeff, abs_mul, abs_neg]
    have hfrac : |((2 * m + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      exact_mod_cast (by omega : 2 * m + 1 ≤ 2 * m + 2)
    calc _ ≤ 1 * 1 := mul_le_mul hfrac ih (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Exact identity `∑' n, invSqrtBinomCoeff n * t^n = (Real.sqrt (1 + t))⁻¹` for `|t| < 1/2` (proved via ODE!). -/
theorem tsum_invSqrtBinomCoeff_eq {t : ℝ} (ht : |t| < 1 / 2) :
    Summable (fun n : ℕ => invSqrtBinomCoeff n * t ^ n) ∧
    (∑' n : ℕ, invSqrtBinomCoeff n * t ^ n) = (Real.sqrt (1 + t))⁻¹ := by
  let f (x : ℝ) : ℝ := ∑' n : ℕ, invSqrtBinomCoeff n * x ^ n
  let fp (x : ℝ) : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invSqrtBinomCoeff (n + 1) * x ^ n
  have hsum_f : ∀ {x : ℝ}, |x| < 1 / 2 → Summable (fun n : ℕ => invSqrtBinomCoeff n * x ^ n) := fun {x} hx => by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |invSqrtBinomCoeff n| * |x| ^ n ≤ 1 * (1 / 2 : ℝ) ^ n :=
          mul_le_mul (invSqrtBinomCoeff_abs_le_one n) (pow_le_pow_left₀ (abs_nonneg _) hx.le n) (by positivity) zero_le_one
      _ = (1 / 2 : ℝ) ^ n := one_mul _
  have hbound_n : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n ≤ 2 * (3 / 4 : ℝ) ^ n := fun n => by
    induction n with
    | zero => norm_num
    | succ m ih =>
      rcases m with _ | r
      · norm_num
      · have h1 : ((r + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) * (3 / 4 : ℝ) := by
          push_cast; linarith
        calc ((r + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (r + 2)
            = (((r + 3 : ℕ) : ℝ) * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (r + 1) := by rw [pow_succ']; ring
          _ ≤ (((r + 2 : ℕ) : ℝ) * (3 / 4 : ℝ)) * (1 / 2 : ℝ) ^ (r + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (3 / 4 : ℝ) * (((r + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (r + 1)) := by ring
          _ ≤ (3 / 4 : ℝ) * (2 * (3 / 4 : ℝ) ^ (r + 1)) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = 2 * (3 / 4 : ℝ) ^ (r + 2) := by rw [pow_succ']; ring
  have hsum_maj : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) :=
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).mul_left 2).of_nonneg_of_le
      (fun _ => by positivity) hbound_n
  have hderiv_f : ∀ x ∈ Set.Ioo (-(1 / 2) : ℝ) (1 / 2), HasDerivAt f (fp x) x := fun x hx => by
    have hterm : ∀ n : ℕ, ∀ y ∈ Set.Ioo (-(1 / 2) : ℝ) (1 / 2),
        HasDerivAt (fun z => invSqrtBinomCoeff n * z ^ n)
          (if n = 0 then 0 else ((n : ℕ) : ℝ) * invSqrtBinomCoeff n * y ^ (n - 1)) y := fun n y _ => by
      cases n with
      | zero => simpa using hasDerivAt_const y (invSqrtBinomCoeff 0)
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact ((hasDerivAt_pow (m + 1) y).const_mul (invSqrtBinomCoeff (m + 1))).congr_deriv (by
          simp only [Nat.add_sub_cancel]; push_cast; ring)
    have hnorm : ∀ n : ℕ, ∀ y ∈ Set.Ioo (-(1 / 2) : ℝ) (1 / 2),
        ‖if n = 0 then (0 : ℝ) else ((n : ℕ) : ℝ) * invSqrtBinomCoeff n * y ^ (n - 1)‖ ≤
          if n = 0 then 0 else ((n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n - 1) := fun n y hy => by
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_pow,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m + 1))]
        have hy_abs : |y| ≤ 1 / 2 := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
        calc ((m + 1 : ℕ) : ℝ) * |invSqrtBinomCoeff (m + 1)| * |y| ^ m
            ≤ ((m + 1 : ℕ) : ℝ) * 1 * (1 / 2 : ℝ) ^ m :=
              mul_le_mul (mul_le_mul_of_nonneg_left (invSqrtBinomCoeff_abs_le_one _) (by positivity))
                (pow_le_pow_left₀ (abs_nonneg _) hy_abs m) (by positivity) (by positivity)
          _ = ((m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m := by ring
    have hsum_u : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n - 1)) :=
      (summable_nat_add_iff 1).mp (by simpa using hsum_maj)
    have hd := hasDerivAt_tsum_of_isPreconnected hsum_u isOpen_Ioo isPreconnected_Ioo hterm hnorm
      hx (hsum_f (abs_lt.mpr hx)) hx
    refine hd.congr_deriv ?_
    have hsum_d : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℕ) : ℝ) * invSqrtBinomCoeff n * x ^ (n - 1)) :=
      Summable.of_norm_bounded hsum_u fun n => hnorm n x hx
    rw [hsum_d.tsum_eq_zero_add]; simp [fp]
  -- Check `2 * (1 + x) * fp x + f x = 0` on `(-1/2, 1/2)`!
  have hode : ∀ x ∈ Set.Ioo (-(1 / 2) : ℝ) (1 / 2), 2 * (1 + x) * fp x + f x = 0 := fun x hx => by
    have hx_abs : |x| < 1 / 2 := abs_lt.mpr hx
    have hsf := hsum_f hx_abs
    have hsfp : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * invSqrtBinomCoeff (n + 1) * x ^ n) :=
      Summable.of_norm_bounded hsum_maj fun n => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
        calc ((n + 1 : ℕ) : ℝ) * |invSqrtBinomCoeff (n + 1)| * |x| ^ n
            ≤ ((n + 1 : ℕ) : ℝ) * 1 * (1 / 2 : ℝ) ^ n :=
              mul_le_mul (mul_le_mul_of_nonneg_left (invSqrtBinomCoeff_abs_le_one _) (by positivity))
                (pow_le_pow_left₀ (abs_nonneg _) hx_abs.le n) (by positivity) (by positivity)
          _ = ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n := by ring
    have hxfp : x * fp x = ∑' n : ℕ, ((n : ℕ) : ℝ) * invSqrtBinomCoeff n * x ^ n := by
      dsimp only [fp]; rw [← tsum_mul_left]
      have hsh : Summable (fun n : ℕ => ((n : ℕ) : ℝ) * invSqrtBinomCoeff n * x ^ n) :=
        (summable_nat_add_iff 1).mp (by
          refine (hsfp.mul_left x).congr fun n => ?_; rw [pow_succ']; ring)
      rw [hsh.tsum_eq_zero_add]; simp only [Nat.cast_zero, zero_mul, zero_add]
      refine tsum_congr fun n => by rw [pow_succ']; ring
    have hsh : Summable (fun n : ℕ => ((n : ℕ) : ℝ) * invSqrtBinomCoeff n * x ^ n) :=
      (summable_nat_add_iff 1).mp ((hsfp.mul_left x).congr fun n => by rw [pow_succ']; ring)
    calc 2 * (1 + x) * fp x + f x
        = 2 * fp x + 2 * (x * fp x) + f x := by ring
      _ = (∑' n : ℕ, 2 * (((n + 1 : ℕ) : ℝ) * invSqrtBinomCoeff (n + 1) * x ^ n)) +
          (∑' n : ℕ, 2 * (((n : ℕ) : ℝ) * invSqrtBinomCoeff n * x ^ n)) +
          (∑' n : ℕ, invSqrtBinomCoeff n * x ^ n) := by
            rw [hxfp, tsum_mul_left, tsum_mul_left]
      _ = ∑' n : ℕ, (2 * (((n + 1 : ℕ) : ℝ) * invSqrtBinomCoeff (n + 1) * x ^ n) +
            2 * (((n : ℕ) : ℝ) * invSqrtBinomCoeff n * x ^ n) + invSqrtBinomCoeff n * x ^ n) := by
            rw [← Summable.tsum_add (hsfp.mul_left 2) (hsh.mul_left 2),
              ← Summable.tsum_add ((hsfp.mul_left 2).add (hsh.mul_left 2)) hsf]
      _ = ∑' n : ℕ, (0 : ℝ) := tsum_congr fun n => by
            simp only [invSqrtBinomCoeff]
            have hne : ((2 * n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            push_cast at hne ⊢; field_simp [hne]; ring
      _ = 0 := tsum_zero
  -- Hence `g(x) = Real.sqrt (1 + x) * f x` has derivative `0` on `(-1/2, 1/2)`, so `g t = g 0 = 1`!
  let g (x : ℝ) : ℝ := Real.sqrt (1 + x) * f x
  have hg_deriv : ∀ x ∈ Set.Ioo (-(1 / 2) : ℝ) (1 / 2), HasDerivAt g 0 x := fun x hx => by
    have hpos : 0 < 1 + x := by linarith [hx.1]
    have hsq := (Real.hasDerivAt_sqrt hpos.ne').comp x ((hasDerivAt_id x).const_add 1)
    have hmul := hsq.mul (hderiv_f x hx)
    refine hmul.congr_deriv ?_
    have hsq_pos : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr hpos
    have h0 := hode x hx
    dsimp only [Function.comp_apply]
    field_simp [hsq_pos.ne']
    ring_nf
    rw [Real.sq_sqrt hpos.le]
    linarith [h0]
  have hg_const : g t = g 0 := by
    refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hg_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hg_deriv x hx).deriv) (abs_lt.mp ht) (by norm_num)
  have hg0 : g 0 = 1 := by
    dsimp only [g, f]
    rw [add_zero, Real.sqrt_one, one_mul, tsum_eq_single (0 : ℕ)]
    · simp [invSqrtBinomCoeff]
    · intro n hn; simp [zero_pow hn]
  refine ⟨hsum_f ht, ?_⟩
  have h1 : Real.sqrt (1 + t) * f t = 1 := hg_const.trans hg0
  have hpos : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr (by linarith [(abs_lt.mp ht).1])
  exact eq_inv_of_mul_eq_one_right h1

/-- **`HsK s k` Binomial Series for `(1 + C)^{-1/2}`:**
for any `C` with `IsHsK s C` and `hsKAlgConst lam s k * hsKNorm s C ≤ 1 / 4`,
defines `hsKInvSqrt hl C` via `∑' n, invSqrtBinomCoeff n * hsKPow hl C n`,
proving `hsKNorm s ≤ 2` and exact evaluation `= (Real.sqrt (1 + (hsKEval C xs).re))⁻¹`! -/
def hsKInvSqrt {lam : ℝ} (hl : 0 < lam) {k : ℕ} (C : (Fin k → ℕ) → ℂ) (j : Fin k → ℕ) : ℂ :=
  ∑' n : ℕ, ((invSqrtBinomCoeff n : ℝ) : ℂ) * hsKPow hl C n j

/-- Countable Minkowski inequality in `HsK s k` for an absolutely norm-summable sequence `f : ℕ → (Fin k → ℕ) → ℂ`. -/
theorem hsK_tsum_le {s k : ℕ} (f : ℕ → (Fin k → ℕ) → ℂ) (B : ℕ → ℝ)
    (hf : ∀ n, IsHsK s (f n)) (hB_nn : ∀ n, 0 ≤ B n) (hB_sum : Summable B)
    (hle : ∀ n, hsKNorm s (f n) ≤ B n) :
    (∀ j : Fin k → ℕ, Summable (fun n => f n j)) ∧
    IsHsK s (fun j => ∑' n, f n j) ∧
    hsKNorm s (fun j => ∑' n, f n j) ≤ ∑' n, B n := by
  have hpt_f : ∀ (j : Fin k → ℕ) (n : ℕ), ‖f n j‖ ≤ B n := fun j n => by
    have h1 : ‖f n j‖ ^ 2 ≤ hsKNormSq s (f n) :=
      (le_mul_of_one_le_left (sq_nonneg _) (hsKWeight_ge_one s j)).trans
        ((hf n).le_tsum j fun m _ => mul_nonneg (hsKWeight_pos s m).le (sq_nonneg _))
    exact ((Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt h1)).trans (hle n)
  have hsum_j : ∀ j, Summable (fun n => f n j) := fun j =>
    Summable.of_norm_bounded hB_sum fun n => hpt_f j n
  -- Use `hsKNormSq` finite-Finset bound `∑ j ∈ S, hsKWeight s j * ‖∑' n, f n j‖^2 ≤ (∑' n, B n)^2`!
  have hfin : ∀ S : Finset (Fin k → ℕ),
      (∑ j ∈ S, hsKWeight s j * ‖∑' n, f n j‖ ^ 2) ≤ (∑' n, B n) ^ 2 := by
    intro S
    -- For each `N`, partial sum `P_N j = ∑ n ∈ Finset.range N, f n j` has `hsKNorm ≤ ∑ n ∈ range N, B n ≤ ∑' n, B n`!
    have hlim : Tendsto (fun N : ℕ => ∑ j ∈ S, hsKWeight s j * ‖∑ n ∈ Finset.range N, f n j‖ ^ 2)
        atTop (𝓝 (∑ j ∈ S, hsKWeight s j * ‖∑' n, f n j‖ ^ 2)) := by
      refine tendsto_finset_sum S fun j _ => ?_
      have ht := ((hsum_j j).hasSum.tendsto_sum_nat.norm.pow 2).const_mul (hsKWeight s j)
      exact ht
    refine le_of_tendsto hlim (Eventually.of_forall fun N => ?_)
    have hP := hsK_finset_sum (Finset.range N) s f fun n _ => hf n
    have hP_le : hsKNorm s (fun j => ∑ n ∈ Finset.range N, f n j) ≤ ∑' n, B n :=
      hP.2.trans ((Finset.sum_le_sum fun n _ => hle n).trans (hB_sum.sum_le_tsum _ fun _ _ => hB_nn _))
    calc ∑ j ∈ S, hsKWeight s j * ‖∑ n ∈ Finset.range N, f n j‖ ^ 2
        ≤ hsKNormSq s (fun j => ∑ n ∈ Finset.range N, f n j) :=
          hP.1.sum_le_tsum S fun m _ => mul_nonneg (hsKWeight_pos s m).le (sq_nonneg _)
      _ = hsKNorm s (fun j => ∑ n ∈ Finset.range N, f n j) ^ 2 := (Real.sq_sqrt (hsKNormSq_nonneg s _)).symm
      _ ≤ (∑' n, B n) ^ 2 := pow_le_pow_left₀ (hsKNorm_nonneg s _) hP_le 2
  have hsum : IsHsK s (fun j => ∑' n, f n j) :=
    summable_of_sum_le (fun j => mul_nonneg (hsKWeight_pos s j).le (sq_nonneg _)) hfin
  refine ⟨hsum_j, hsum, ?_⟩
  have hsq : hsKNormSq s (fun j => ∑' n, f n j) ≤ (∑' n, B n) ^ 2 := hsum.tsum_le_of_sum_le hfin
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (tsum_nonneg hB_nn))

theorem hsK_invSqrt_bound {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 3 ≤ s)
    {C : (Fin k → ℕ) → ℂ} (hC : IsHsK s C)
    (hsmall : hsKAlgConst lam s k * hsKNorm s C ≤ 1 / 4) :
    IsHsK s (hsKInvSqrt hl C) ∧ hsKNorm s (hsKInvSqrt hl C) ≤ 2 := by
  have hgeom : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hts := hsK_tsum_le (s := s) (k := k)
    (fun n j => ((invSqrtBinomCoeff n : ℝ) : ℂ) * hsKPow hl C n j)
    (fun n => (1 / 4 : ℝ) ^ n)
    (fun n => (hsK_smul s _ (hsKPow_bound hl hs hC n).1).1)
    (fun _ => by positivity) hgeom fun n => by
      rw [(hsK_smul s _ (hsKPow_bound hl hs hC n).1).2, Complex.norm_real, Real.norm_eq_abs]
      calc |invSqrtBinomCoeff n| * hsKNorm s (hsKPow hl C n)
          ≤ 1 * (1 / 4 : ℝ) ^ n := mul_le_mul (invSqrtBinomCoeff_abs_le_one n)
            ((hsKPow_bound hl hs hC n).2.trans
              (pow_le_pow_left₀ (mul_nonneg (hsKAlgConst_pos hl s k).le (hsKNorm_nonneg s C)) hsmall n))
            (hsKNorm_nonneg s _) zero_le_one
        _ = (1 / 4 : ℝ) ^ n := one_mul _
  refine ⟨hts.2.1, hts.2.2.trans ?_⟩
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

theorem hsKEval_invSqrt {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 3 ≤ s)
    {C : (Fin k → ℕ) → ℂ} (hC : IsHsK s C)
    (hsmall : hsKAlgConst lam s k * hsKNorm s C ≤ 1 / 4)
    {xs : Fin k → ℝ} (hxs : ∀ j, xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hreal : (hsKEval lam C xs).im = 0) :
    hsKEval lam (hsKInvSqrt hl C) xs = (((Real.sqrt (1 + (hsKEval lam C xs).re))⁻¹ : ℝ) : ℂ) := by
  -- Note `√2 * B_q ≤ 2^{s+3} * B_q = hs1AlgConst lam s`, so `‖hsKEval lam C xs‖ ≤ 1/4 < 1/2`!
  have hBq := qHermiteConst_pos hl
  have hsq2_le : Real.sqrt 2 * qHermiteConst lam ≤ hs1AlgConst lam s := by
    unfold hs1AlgConst
    have h1 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (s + 3) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (s + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  have hev_le : ‖hsKEval lam C xs‖ ≤ 1 / 4 := by
    calc ‖hsKEval lam C xs‖ ≤ (Real.sqrt 2 * qHermiteConst lam) ^ k * hsKNorm s C := (hsK_eval_le hl (by omega) hC hxs).2
      _ ≤ hsKAlgConst lam s k * hsKNorm s C := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsq2_le k) (hsKNorm_nonneg s C)
      _ ≤ 1 / 4 := hsmall
  -- Swap `∑'_j` and `∑'_n` by absolute double summability!
  let H (n : ℕ) (j : Fin k → ℕ) : ℂ :=
    ((invSqrtBinomCoeff n : ℝ) : ℂ) * hsKPow hl C n j * ∏ i : Fin k, ((orthoQHermite lam (j i) (xs i) : ℝ) : ℂ)
  have hH_sum : Summable (Function.uncurry H) := by
    rw [← summable_norm_iff, summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    have hrow : ∀ n : ℕ, Summable (fun j => ‖H n j‖) ∧
        (∑' j, ‖H n j‖) ≤ (Real.sqrt 2 * qHermiteConst lam) ^ k * (1 / 4 : ℝ) ^ n := by
      intro n
      have hsm := (hsK_smul s ((invSqrtBinomCoeff n : ℝ) : ℂ) (hsKPow_bound hl hs hC n).1)
      have hev := (hsK_eval_le hl (by omega) hsm.1 hxs).1
      have hnorm_sum : Summable (fun j => ‖H n j‖) := hev.norm
      refine ⟨hnorm_sum, ?_⟩
      -- Bound `∑'_j ‖H n j‖` via `hsK_weighted_l1_le`:
      have hl1 := hsK_weighted_l1_le (d := 1) (by omega) hsm.1
      have hpt : ∀ j, ‖H n j‖ ≤ (qHermiteConst lam) ^ k * ((∏ i, ((j i : ℝ) + 1) ^ 1) * ‖((invSqrtBinomCoeff n : ℝ) : ℂ) * hsKPow hl C n j‖) := fun j => by
        dsimp only [H]; rw [norm_mul, norm_prod]
        have hp : (∏ i : Fin k, ‖((orthoQHermite lam (j i) (xs i) : ℝ) : ℂ)‖) ≤ (qHermiteConst lam) ^ k * ∏ i, ((j i : ℝ) + 1) ^ 1 := by
          calc _ ≤ ∏ i : Fin k, (qHermiteConst lam * ((j i : ℝ) + 1)) :=
                Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => by
                  rw [Complex.norm_real, Real.norm_eq_abs]; exact orthoQHermite_abs_le hl (j i) (hxs i)
            _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]; simp [pow_one]
        calc _ ≤ ‖_‖ * ((qHermiteConst lam) ^ k * ∏ i, ((j i : ℝ) + 1) ^ 1) := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
          _ = _ := by ring
      have hn_le : hsKNorm s (fun j => ((invSqrtBinomCoeff n : ℝ) : ℂ) * hsKPow hl C n j) ≤ (1 / 4 : ℝ) ^ n := by
        rw [hsm.2, Complex.norm_real, Real.norm_eq_abs]
        calc |invSqrtBinomCoeff n| * hsKNorm s (hsKPow hl C n)
            ≤ 1 * (1 / 4 : ℝ) ^ n := mul_le_mul (invSqrtBinomCoeff_abs_le_one n)
              ((hsKPow_bound hl hs hC n).2.trans
                (pow_le_pow_left₀ (mul_nonneg (hsKAlgConst_pos hl s k).le (hsKNorm_nonneg s C)) hsmall n))
              (hsKNorm_nonneg s _) zero_le_one
          _ = (1 / 4 : ℝ) ^ n := one_mul _
      calc ∑' j, ‖H n j‖ ≤ ∑' j, (qHermiteConst lam) ^ k * ((∏ i, ((j i : ℝ) + 1) ^ 1) * ‖((invSqrtBinomCoeff n : ℝ) : ℂ) * hsKPow hl C n j‖) :=
            Summable.tsum_le_tsum hpt hnorm_sum (hl1.1.mul_left ((qHermiteConst lam) ^ k))
        _ = (qHermiteConst lam) ^ k * ∑' j, (∏ i, ((j i : ℝ) + 1) ^ 1) * ‖((invSqrtBinomCoeff n : ℝ) : ℂ) * hsKPow hl C n j‖ := tsum_mul_left
        _ ≤ (qHermiteConst lam) ^ k * ((Real.sqrt 2) ^ k * (1 / 4 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left (hl1.2.trans (mul_le_mul_of_nonneg_left hn_le (by positivity))) (by positivity)
        _ = (Real.sqrt 2 * qHermiteConst lam) ^ k * (1 / 4 : ℝ) ^ n := by rw [mul_pow]; ring
    exact ⟨fun n => (hrow n).1,
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left _).of_nonneg_of_le
        (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun n => (hrow n).2⟩
  have hL : hsKEval lam (hsKInvSqrt hl C) xs = ∑' j : Fin k → ℕ, ∑' n : ℕ, H n j := by
    unfold hsKEval hsKInvSqrt
    exact tsum_congr fun j => (tsum_mul_right).symm
  have hcomm_H : (∑' j : Fin k → ℕ, ∑' n : ℕ, H n j) = ∑' n : ℕ, ∑' j : Fin k → ℕ, H n j :=
    hH_sum.prod_symm.tsum_prod.symm.trans
      ((Equiv.tsum_eq (Equiv.prodComm (Fin k → ℕ) ℕ) (fun q => H q.1 q.2)).trans hH_sum.tsum_prod)
  rw [hL, hcomm_H]
  have hinner : ∀ n : ℕ, (∑' j : Fin k → ℕ, H n j) =
      ((invSqrtBinomCoeff n * (hsKEval lam C xs).re ^ n : ℝ) : ℂ) := fun n => by
    have h1 : (∑' j : Fin k → ℕ, H n j) = ((invSqrtBinomCoeff n : ℝ) : ℂ) * hsKEval lam (hsKPow hl C n) xs := by
      unfold hsKEval; rw [← tsum_mul_left]; exact tsum_congr fun j => by dsimp only [H]; ring
    rw [h1, hsKEval_pow hl hs hC n hxs]
    have hceq : hsKEval lam C xs = (((hsKEval lam C xs).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hreal)
    rw [hceq]; push_cast; rfl
  simp_rw [hinner]
  have hre_lt : |(hsKEval lam C xs).re| < 1 / 2 :=
    (Complex.abs_re_le_norm _).trans_lt (hev_le.trans_lt (by norm_num))
  have hts := tsum_invSqrtBinomCoeff_eq hre_lt
  rw [← Complex.ofReal_tsum, hts.2]

/-- Lipschitz perturbation of `hsKInvSqrt` in `HsK s k`:
for `K * hsKNorm C₁ ≤ 1/4` and `K * hsKNorm C₂ ≤ 1/4`,
`hsKNorm (hsKInvSqrt C₁ - hsKInvSqrt C₂) ≤ 2 * K * hsKNorm (C₁ - C₂)`! -/
theorem hsK_invSqrt_sub_le {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 3 ≤ s)
    {C₁ C₂ : (Fin k → ℕ) → ℂ} (hC₁ : IsHsK s C₁) (hC₂ : IsHsK s C₂)
    (h1 : hsKAlgConst lam s k * hsKNorm s C₁ ≤ 1 / 4)
    (h2 : hsKAlgConst lam s k * hsKNorm s C₂ ≤ 1 / 4) :
    hsKNorm s (fun j => hsKInvSqrt hl C₁ j - hsKInvSqrt hl C₂ j) ≤
      2 * hsKAlgConst lam s k * hsKNorm s (fun j => C₁ j - C₂ j) := by
  have hK := (hsKAlgConst_pos hl s k).le
  have hC12 := hsK_sub s hC₁ hC₂
  have hgeom : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum_n_geom : Summable (fun n : ℕ => (n : ℝ) * (1 / 4 : ℝ) ^ (n - 1)) ∧
      (∑' n : ℕ, (n : ℝ) * (1 / 4 : ℝ) ^ (n - 1)) ≤ 2 := by
    have hbd : ∀ n : ℕ, (n : ℝ) * (1 / 4 : ℝ) ^ (n - 1) ≤ (1 / 2 : ℝ) ^ (n - 1) := fun n => by
      rcases n with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]
        induction m with
        | zero => norm_num
        | succ r ihr =>
          have h1 : ((r + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) := by push_cast; linarith
          calc ((r + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (r + 1)
              = (((r + 2 : ℕ) : ℝ) * (1 / 4 : ℝ)) * (1 / 4 : ℝ) ^ r := by rw [pow_succ']; ring
            _ ≤ (((r + 1 : ℕ) : ℝ) * (1 / 2 : ℝ)) * (1 / 4 : ℝ) ^ r := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (1 / 2 : ℝ) * (((r + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ r) := by ring
            _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := mul_le_mul_of_nonneg_left ihr (by norm_num)
            _ = (1 / 2 : ℝ) ^ (r + 1) := by rw [pow_succ']
    have hsh : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).of_nonneg_of_le
        (fun _ => by positivity) fun m => by simpa using hbd (m + 1)
    have hs0 : Summable (fun n : ℕ => (n : ℝ) * (1 / 4 : ℝ) ^ (n - 1)) :=
      (summable_nat_add_iff 1).mp (by simpa using hsh)
    refine ⟨hs0, ?_⟩
    rw [hs0.tsum_eq_zero_add]; simp only [Nat.cast_zero, zero_mul, zero_add, Nat.add_sub_cancel]
    calc ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ m
        ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ m := Summable.tsum_le_tsum (fun m => by simpa using hbd (m + 1)) hsh
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hts1 := hsK_tsum_le (s := s) (k := k)
    (fun n j => ((invSqrtBinomCoeff n : ℝ) : ℂ) * hsKPow hl C₁ n j) (fun n => (1 / 4 : ℝ) ^ n)
    (fun n => (hsK_smul s _ (hsKPow_bound hl hs hC₁ n).1).1) (fun _ => by positivity) hgeom fun n => by
      rw [(hsK_smul s _ (hsKPow_bound hl hs hC₁ n).1).2, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (invSqrtBinomCoeff_abs_le_one n)
        ((hsKPow_bound hl hs hC₁ n).2.trans (pow_le_pow_left₀ (mul_nonneg hK (hsKNorm_nonneg s C₁)) h1 n)) (hsKNorm_nonneg s _) zero_le_one).trans_eq (one_mul _)
  have hts2 := hsK_tsum_le (s := s) (k := k)
    (fun n j => ((invSqrtBinomCoeff n : ℝ) : ℂ) * hsKPow hl C₂ n j) (fun n => (1 / 4 : ℝ) ^ n)
    (fun n => (hsK_smul s _ (hsKPow_bound hl hs hC₂ n).1).1) (fun _ => by positivity) hgeom fun n => by
      rw [(hsK_smul s _ (hsKPow_bound hl hs hC₂ n).1).2, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (invSqrtBinomCoeff_abs_le_one n)
        ((hsKPow_bound hl hs hC₂ n).2.trans (pow_le_pow_left₀ (mul_nonneg hK (hsKNorm_nonneg s C₂)) h2 n)) (hsKNorm_nonneg s _) zero_le_one).trans_eq (one_mul _)
  have hdiff_eq : (fun j => hsKInvSqrt hl C₁ j - hsKInvSqrt hl C₂ j) =
      fun j => ∑' n : ℕ, ((invSqrtBinomCoeff n : ℝ) : ℂ) * (hsKPow hl C₁ n j - hsKPow hl C₂ n j) := funext fun j => by
    unfold hsKInvSqrt
    rw [← Summable.tsum_sub (hts1.1 j) (hts2.1 j)]
    exact tsum_congr fun n => by ring
  rw [hdiff_eq]
  let D := hsKAlgConst lam s k * hsKNorm s (fun j => C₁ j - C₂ j)
  have hD_nn : 0 ≤ D := mul_nonneg hK (hsKNorm_nonneg s _)
  have hts := hsK_tsum_le (s := s) (k := k)
    (fun n j => ((invSqrtBinomCoeff n : ℝ) : ℂ) * (hsKPow hl C₁ n j - hsKPow hl C₂ n j))
    (fun n => (n : ℝ) * (1 / 4 : ℝ) ^ (n - 1) * D)
    (fun n => (hsK_smul s _ (hsK_sub s (hsKPow_bound hl hs hC₁ n).1 (hsKPow_bound hl hs hC₂ n).1).1).1)
    (fun _ => mul_nonneg (by positivity) hD_nn) (hsum_n_geom.1.mul_right D) fun n => by
      rw [(hsK_smul s _ (hsK_sub s (hsKPow_bound hl hs hC₁ n).1 (hsKPow_bound hl hs hC₂ n).1).1).2,
        Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (invSqrtBinomCoeff_abs_le_one n)
        (hsKPow_sub_bound hl hs hC₁ hC₂ h1 h2 n) (hsKNorm_nonneg s _) zero_le_one).trans_eq (one_mul _)
  refine hts.2.2.trans ?_
  rw [tsum_mul_right]
  calc (∑' n : ℕ, (n : ℝ) * (1 / 4 : ℝ) ^ (n - 1)) * D ≤ 2 * D :=
        mul_le_mul_of_nonneg_right hsum_n_geom.2 hD_nn
    _ = 2 * hsKAlgConst lam s k * hsKNorm s (fun j => C₁ j - C₂ j) := by dsimp only [D]; ring

end MultiVarHsAlg

/-! ### Section 2: `ChebRep → HsK` Embedding, Chebyshev 2nd Derivative, and Centroid `O(d₀²)` Reduction -/

section ChebToHsKAndCentroid

/-- `1D` `H^s` bound for a single Chebyshev polynomial `T_p(x / a)` expanded in `orthoQHermite`:
`∑_{m ≤ p} (m + 1)^{2s} |chebToQHCoeff p m|^2 ≤ (p + 1)^{2s + 1}`. -/
theorem chebT_eval_eq_sum_orthoQHermite {lam : ℝ} (hl : 0 < lam) (p : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    (T ℝ (p : ℤ)).eval (x / bohrRawRadius lam) =
      ∑ m ∈ Finset.range (p + 1), chebToQHCoeff hl p m * orthoQHermite lam m x := by
  let q : ℝ := canonicalHeatQ lam
  let a : ℝ := bohrRawRadius lam
  have hq0 : 0 < q := Real.exp_pos _
  let P : Polynomial ℝ := (T ℝ (p : ℤ)).comp (Polynomial.C a⁻¹ * Polynomial.X)
  have hP_deg : P.natDegree ≤ p := by
    refine le_trans Polynomial.natDegree_comp_le ?_
    have hlin : (Polynomial.C a⁻¹ * Polynomial.X).natDegree ≤ 1 := by
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
    exact le_trans (Nat.mul_le_mul_left _ hlin) (by rw [mul_one, Polynomial.Chebyshev.natDegree_T]; simp)
  have hrec := qHermiteCoeffs_reconstruct q p P hP_deg
  let coeff (m : Fin (p + 1)) : ℝ :=
    (qHermiteCoeffs q p P).get (m.cast (qHermiteCoeffs_length q p P).symm) * Real.sqrt (qFact q m.val)
  have hPeval : ∀ y ∈ Set.Icc (-a) a,
      (T ℝ (p : ℤ)).eval (y / a) = ∑ m : Fin (p + 1), coeff m * orthoQHermite lam m.val y := fun y hy => by
    have hL : P.eval y = (T ℝ (p : ℤ)).eval (y / a) := by
      dsimp only [P]; rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, div_eq_inv_mul]
    rw [← hL, hrec, Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [coeff, q]
    have hfm : 0 < Real.sqrt (qFact (canonicalHeatQ lam) m.val) := Real.sqrt_pos.mpr (qFact_pos hq0.le m.val)
    rw [Polynomial.eval_mul, Polynomial.eval_C, qHermitePoly_eval_eq_ortho hl m.val hy]; ring
  have hcoeff_eq : ∀ m : Fin (p + 1), coeff m = chebToQHCoeff hl p m.val := fun m => by
    unfold chebToQHCoeff
    have h1 : (∫ y, (T ℝ (p : ℤ)).eval (y / a) * orthoQHermite lam m.val y ∂(qLaw hl : Measure ℝ)) =
        ∫ y, (∑ r : Fin (p + 1), coeff r * (orthoQHermite lam r.val y * orthoQHermite lam m.val y)) ∂(qLaw hl : Measure ℝ) := by
      refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun y hy => ?_)
      dsimp only; rw [hPeval y hy, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring
    rw [h1, MeasureTheory.integral_finset_sum]
    · simp_rw [integral_const_mul, orthoQHermite_orthog hl _ m.val]
      rw [Finset.sum_eq_single m]
      · simp
      · intro r _ hne; have : r.val ≠ m.val := fun h => hne (Fin.ext h); simp [this]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    · intro r _
      exact qLaw_integrable_of_continuousOn hl
        (continuousOn_const.mul ((orthoQHermite_continuous lam r.val).continuousOn.mul
          (orthoQHermite_continuous lam m.val).continuousOn))
  rw [hPeval x hx, ← Fin.sum_univ_eq_sum_range (fun m => chebToQHCoeff hl p m * orthoQHermite lam m x) (p + 1)]
  exact Finset.sum_congr rfl fun m _ => by rw [hcoeff_eq m]

/-- Exact `HsK s k` coefficient array of a `ChebRep lam k (chebR lam) f`. -/
def chebRepToHsK {lam : ℝ} (hl : 0 < lam) {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (c : ChebRep lam k (chebR lam) f) (m : Fin k → ℕ) : ℂ :=
  ((∑' ps : Fin k → ℕ, c.coeff ps * ∏ i : Fin k, chebToQHCoeff hl (ps i) (m i) : ℝ) : ℂ)

/-- Fixed `ChebRep → HsK` embedding constant depending ONLY on `(lam, s, k)`. -/
def chebToHsKConst {lam : ℝ} (hl : 0 < lam) (s k : ℕ) : ℝ :=
  Real.sqrt ((∑' m : ℕ, ((m : ℝ) + 1) ^ (2 * s) * ((chebR lam) ^ 2)⁻¹ ^ m) ^ k)

theorem summable_poly_mul_inv_chebR_sq {lam : ℝ} (hl : 0 < lam) (p : ℕ) :
    Summable (fun m : ℕ => ((m : ℝ) + 1) ^ p * ((chebR lam) ^ 2)⁻¹ ^ m) := by
  have hR : 1 < chebR lam := chebR_gt_one hl
  have hR2 : 1 < (chebR lam) ^ 2 := by nlinarith
  have hα : 0 < Real.log ((chebR lam) ^ 2) := Real.log_pos hR2
  have hrew : (fun m : ℕ => ((m : ℝ) + 1) ^ p * ((chebR lam) ^ 2)⁻¹ ^ m) =
      fun m : ℕ => ((m : ℝ) + 1) ^ p * Real.exp (-Real.log ((chebR lam) ^ 2) * (m : ℝ)) := funext fun m => by
    have hpos : 0 < (chebR lam) ^ 2 := by positivity
    rw [neg_mul, mul_comm (Real.log ((chebR lam) ^ 2)) (m : ℝ), Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos, inv_pow]
  rw [hrew]
  -- Compare with `tsum_poly_mul_exp_neg_le` using `min α 1`:
  let α := min (Real.log ((chebR lam) ^ 2)) 1
  have hα0 : 0 < α := lt_min hα zero_lt_one
  have hα1 : α ≤ 1 := min_le_right _ _
  refine (tsum_poly_mul_exp_neg_le p hα0 hα1).1.of_nonneg_of_le (fun _ => by positivity) fun m => ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hle : α ≤ Real.log ((chebR lam) ^ 2) := min_le_left _ _
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem chebToHsKConst_pos {lam : ℝ} (hl : 0 < lam) (s k : ℕ) : 0 < chebToHsKConst hl s k := by
  unfold chebToHsKConst
  refine Real.sqrt_pos.mpr (pow_pos ?_ k)
  have hsum := summable_poly_mul_inv_chebR_sq hl (2 * s)
  have h0 : (1 : ℝ) ≤ ∑' m : ℕ, ((m : ℝ) + 1) ^ (2 * s) * ((chebR lam) ^ 2)⁻¹ ^ m := by
    have := hsum.le_tsum (0 : ℕ) fun _ _ => by have := chebR_pos hl; positivity
    simpa using this
  linarith

/-- **`ChebRep → HsK` Exact Representation Theorem:**
every `c : ChebRep lam k (chebR lam) f` yields `IsHsK s (chebRepToHsK hl c)` with
`hsKNorm s (chebRepToHsK hl c) ≤ chebToHsKConst hl s k * c.norm` and
`hsKEval lam (chebRepToHsK hl c) xs = (f xs : ℂ)` on `[-a, a]^k`! -/
theorem chebRep_to_hsK {lam : ℝ} (hl : 0 < lam) (s : ℕ) {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (c : ChebRep lam k (chebR lam) f) :
    IsHsK s (chebRepToHsK hl c) ∧
    hsKNorm s (chebRepToHsK hl c) ≤ chebToHsKConst hl s k * c.norm ∧
    ∀ xs : Fin k → ℝ, (∀ j, xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
      hsKEval lam (chebRepToHsK hl c) xs = (f xs : ℂ) := by
  have hR : 1 < chebR lam := chebR_gt_one hl
  have hR0 : 0 < chebR lam := lt_trans zero_lt_one hR
  have hcn_nn : 0 ≤ c.norm := c.norm_nonneg hR0.le
  -- Step 1: Exponential decay `‖chebRepToHsK hl c m‖ ≤ c.norm * (chebR lam)⁻¹ ^ (∑ m i)`.
  have hdecay : ∀ m : Fin k → ℕ,
      ‖chebRepToHsK hl c m‖ ≤ c.norm * (chebR lam)⁻¹ ^ (∑ i : Fin k, m i) := fun m => by
    unfold chebRepToHsK
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hpt : ∀ ps : Fin k → ℕ,
        |c.coeff ps * ∏ i : Fin k, chebToQHCoeff hl (ps i) (m i)| ≤
          (chebR lam)⁻¹ ^ (∑ i : Fin k, m i) * (|c.coeff ps| * (chebR lam) ^ (∑ i : Fin k, ps i)) := fun ps => by
      by_cases hge : ∀ i : Fin k, m i ≤ ps i
      · rw [abs_mul, Finset.abs_prod]
        have hp1 : (∏ i : Fin k, |chebToQHCoeff hl (ps i) (m i)|) ≤ 1 :=
          Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (ps i) (m i)
        have hsum_le : ∑ i : Fin k, m i ≤ ∑ i : Fin k, ps i := Finset.sum_le_sum fun i _ => hge i
        have hRpow : (1 : ℝ) ≤ (chebR lam)⁻¹ ^ (∑ i : Fin k, m i) * (chebR lam) ^ (∑ i : Fin k, ps i) := by
          rw [inv_pow, inv_mul_eq_div, one_le_div (by positivity)]
          exact pow_le_pow_right₀ hR.le hsum_le
        calc |c.coeff ps| * ∏ i, |chebToQHCoeff hl (ps i) (m i)|
            ≤ |c.coeff ps| * 1 := mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)
          _ = |c.coeff ps| := mul_one _
          _ ≤ |c.coeff ps| * ((chebR lam)⁻¹ ^ (∑ i, m i) * (chebR lam) ^ (∑ i, ps i)) :=
              le_mul_of_one_le_right (abs_nonneg _) hRpow
          _ = _ := by ring
      · push_neg at hge; obtain ⟨i₀, hi₀⟩ := hge
        have hz : (∏ i : Fin k, chebToQHCoeff hl (ps i) (m i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (chebToQHCoeff_eq_zero_of_lt hl hi₀)
        rw [hz, mul_zero, abs_zero]; positivity
    have hsum_ps : Summable (fun ps : Fin k → ℕ => |c.coeff ps * ∏ i : Fin k, chebToQHCoeff hl (ps i) (m i)|) :=
      (c.summable_weighted.mul_left _).of_nonneg_of_le (fun _ => abs_nonneg _) hpt
    calc |∑' ps, c.coeff ps * ∏ i, chebToQHCoeff hl (ps i) (m i)|
        ≤ ∑' ps, |c.coeff ps * ∏ i, chebToQHCoeff hl (ps i) (m i)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hsum_ps.congr fun _ => (Real.norm_eq_abs _).symm)
      _ ≤ ∑' ps, (chebR lam)⁻¹ ^ (∑ i, m i) * (|c.coeff ps| * (chebR lam) ^ (∑ i, ps i)) :=
          Summable.tsum_le_tsum hpt hsum_ps (c.summable_weighted.mul_left _)
      _ = (chebR lam)⁻¹ ^ (∑ i, m i) * c.norm := by rw [tsum_mul_left]; rfl
      _ = c.norm * (chebR lam)⁻¹ ^ (∑ i, m i) := mul_comm _ _
  -- Step 2: Summability of `∏ i, (m i + 1)^{2s} * ((chebR lam)^2)⁻¹^{m i}` over `Fin k → ℕ`.
  have hprod_sum : ∀ d : ℕ,
      Summable (fun m : Fin d → ℕ => ∏ i : Fin d, (((m i : ℝ) + 1) ^ (2 * s) * ((chebR lam) ^ 2)⁻¹ ^ (m i))) ∧
      (∑' m : Fin d → ℕ, ∏ i : Fin d, (((m i : ℝ) + 1) ^ (2 * s) * ((chebR lam) ^ 2)⁻¹ ^ (m i))) =
        (∑' m : ℕ, ((m : ℝ) + 1) ^ (2 * s) * ((chebR lam) ^ 2)⁻¹ ^ m) ^ d := by
    intro d
    induction d with
    | zero =>
      haveI : Unique (Fin 0 → ℕ) := inferInstance
      refine ⟨Summable.of_finite, ?_⟩
      rw [tsum_eq_single (0 : Fin 0 → ℕ) fun x hx => (hx (Subsingleton.elim _ _)).elim]; simp
    | succ r ihr =>
      let e := finConsNatEquiv r
      have h1 := summable_poly_mul_inv_chebR_sq hl (2 * s)
      have hp := h1.mul_of_nonneg ihr.1 (fun _ => by positivity) (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
      have hrew : ∀ m : Fin (r + 1) → ℕ, (∏ i : Fin (r + 1), (((m i : ℝ) + 1) ^ (2 * s) * ((chebR lam) ^ 2)⁻¹ ^ (m i))) =
          ((((e m).1 : ℝ) + 1) ^ (2 * s) * ((chebR lam) ^ 2)⁻¹ ^ (e m).1) *
            ∏ i : Fin r, ((((e m).2 i : ℝ) + 1) ^ (2 * s) * ((chebR lam) ^ 2)⁻¹ ^ ((e m).2 i)) := fun m => by
        dsimp only [e, finConsNatEquiv]; rw [Fin.prod_univ_succ]; rfl
      refine ⟨(hp.comp_injective e.injective).congr fun m => (hrew m).symm, ?_⟩
      simp_rw [hrew]
      rw [Equiv.tsum_eq e (fun p : ℕ × (Fin r → ℕ) => (((p.1 : ℝ) + 1) ^ (2 * s) * ((chebR lam) ^ 2)⁻¹ ^ p.1) *
            ∏ i : Fin r, (((p.2 i : ℝ) + 1) ^ (2 * s) * ((chebR lam) ^ 2)⁻¹ ^ (p.2 i))),
        ← tsum_mul_tsum_of_summable_norm h1.norm ihr.1.norm, ihr.2, ← pow_succ']
  obtain ⟨hS_sum, hS_eq⟩ := hprod_sum k
  have hpt_sq : ∀ m : Fin k → ℕ, hsKWeight s m * ‖chebRepToHsK hl c m‖ ^ 2 ≤
      c.norm ^ 2 * ∏ i : Fin k, (((m i : ℝ) + 1) ^ (2 * s) * ((chebR lam) ^ 2)⁻¹ ^ (m i)) := fun m => by
    have h1 : ‖chebRepToHsK hl c m‖ ^ 2 ≤ c.norm ^ 2 * ((chebR lam) ^ 2)⁻¹ ^ (∑ i : Fin k, m i) := by
      calc ‖chebRepToHsK hl c m‖ ^ 2 ≤ (c.norm * (chebR lam)⁻¹ ^ (∑ i, m i)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hdecay m) 2
        _ = c.norm ^ 2 * (((chebR lam)⁻¹ ^ 2) ^ (∑ i, m i)) := by rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
        _ = c.norm ^ 2 * ((chebR lam) ^ 2)⁻¹ ^ (∑ i, m i) := by rw [inv_pow]
    calc hsKWeight s m * ‖chebRepToHsK hl c m‖ ^ 2
        ≤ hsKWeight s m * (c.norm ^ 2 * ((chebR lam) ^ 2)⁻¹ ^ (∑ i, m i)) :=
          mul_le_mul_of_nonneg_left h1 (hsKWeight_pos s m).le
      _ = c.norm ^ 2 * (hsKWeight s m * ∏ i : Fin k, ((chebR lam) ^ 2)⁻¹ ^ (m i)) := by
          rw [Finset.prod_pow_eq_pow_sum]; ring
      _ = c.norm ^ 2 * ∏ i : Fin k, (((m i : ℝ) + 1) ^ (2 * s) * ((chebR lam) ^ 2)⁻¹ ^ (m i)) := by
          unfold hsKWeight; rw [Finset.prod_mul_distrib]
  have hhs : IsHsK s (chebRepToHsK hl c) :=
    (hS_sum.mul_left (c.norm ^ 2)).of_nonneg_of_le (fun m => mul_nonneg (hsKWeight_pos s m).le (sq_nonneg _)) hpt_sq
  have hnorm_le : hsKNorm s (chebRepToHsK hl c) ≤ chebToHsKConst hl s k * c.norm := by
    have hsq : hsKNormSq s (chebRepToHsK hl c) ≤ (chebToHsKConst hl s k * c.norm) ^ 2 := by
      calc hsKNormSq s (chebRepToHsK hl c)
          ≤ ∑' m, c.norm ^ 2 * ∏ i, (((m i : ℝ) + 1) ^ (2 * s) * ((chebR lam) ^ 2)⁻¹ ^ (m i)) :=
            Summable.tsum_le_tsum hpt_sq hhs (hS_sum.mul_left (c.norm ^ 2))
        _ = c.norm ^ 2 * (∑' m : ℕ, ((m : ℝ) + 1) ^ (2 * s) * ((chebR lam) ^ 2)⁻¹ ^ m) ^ k := by
            rw [tsum_mul_left, hS_eq]
        _ = (chebToHsKConst hl s k * c.norm) ^ 2 := by
            unfold chebToHsKConst
            rw [mul_pow, Real.sq_sqrt (pow_nonneg (tsum_nonneg fun _ => by positivity) k)]; ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (chebToHsKConst_pos hl s k).le hcn_nn))
  refine ⟨hhs, hnorm_le, fun xs hxs => ?_⟩
  -- Step 3: Exact pointwise evaluation `hsKEval lam (chebRepToHsK hl c) xs = f xs` via Fubini!
  have hBq := qHermiteConst_pos hl
  let H (ps m : Fin k → ℕ) : ℂ :=
    ((c.coeff ps * ∏ i : Fin k, chebToQHCoeff hl (ps i) (m i) : ℝ) : ℂ) *
      ∏ i : Fin k, ((orthoQHermite lam (m i) (xs i) : ℝ) : ℂ)
  have hH_sum : Summable (Function.uncurry H) := by
    rw [← summable_norm_iff, summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    have hrow : ∀ ps : Fin k → ℕ, Summable (fun m => ‖H ps m‖) ∧
        (∑' m, ‖H ps m‖) ≤ |c.coeff ps| * ∏ i : Fin k, (qHermiteConst lam * ((ps i : ℝ) + 1) ^ 2) := by
      intro ps
      let box := Fintype.piFinset fun i : Fin k => Finset.range (ps i + 1)
      have hfin : ∀ m, m ∉ box → ‖H ps m‖ = 0 := fun m hm => by
        dsimp only [box] at hm; rw [Fintype.mem_piFinset] at hm; push_neg at hm
        obtain ⟨i₀, hi₀⟩ := hm
        have hlt : ps i₀ < m i₀ := by rw [Finset.mem_range] at hi₀; omega
        dsimp only [H]
        have hz : (∏ i : Fin k, chebToQHCoeff hl (ps i) (m i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (chebToQHCoeff_eq_zero_of_lt hl hlt)
        rw [hz, mul_zero, Complex.ofReal_zero, zero_mul, norm_zero]
      refine ⟨summable_of_ne_finset_zero hfin, ?_⟩
      rw [tsum_eq_sum hfin]
      calc ∑ m ∈ box, ‖H ps m‖
          ≤ ∑ _m ∈ box, (|c.coeff ps| * ∏ i : Fin k, (qHermiteConst lam * ((ps i : ℝ) + 1))) := by
            refine Finset.sum_le_sum fun m hm => ?_
            dsimp only [H]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, Finset.abs_prod, norm_prod]
            have hp1 : (∏ i, |chebToQHCoeff hl (ps i) (m i)|) ≤ 1 :=
              Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (ps i) (m i)
            have hp2 : (∏ i, ‖((orthoQHermite lam (m i) (xs i) : ℝ) : ℂ)‖) ≤ ∏ i, (qHermiteConst lam * ((ps i : ℝ) + 1)) := by
              refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
              rw [Complex.norm_real, Real.norm_eq_abs]
              have hmi : m i ≤ ps i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hm) i))
              exact (orthoQHermite_abs_le hl (m i) (hxs i)).trans
                (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hmi 1) hBq.le)
            calc |c.coeff ps| * (∏ i, |chebToQHCoeff hl (ps i) (m i)|) * ∏ i, ‖((orthoQHermite lam (m i) (xs i) : ℝ) : ℂ)‖
                ≤ (|c.coeff ps| * 1) * ∏ i, (qHermiteConst lam * ((ps i : ℝ) + 1)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)) hp2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
              _ = _ := by rw [mul_one]
        _ = (box.card : ℝ) * (|c.coeff ps| * ∏ i, (qHermiteConst lam * ((ps i : ℝ) + 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = |c.coeff ps| * ∏ i, (qHermiteConst lam * ((ps i : ℝ) + 1) ^ 2) := by
            have hbc : (box.card : ℝ) = ∏ i : Fin k, ((ps i : ℝ) + 1) := by
              dsimp only [box]; rw [Fintype.card_piFinset]; push_cast
              exact Finset.prod_congr rfl fun i _ => by simp
            rw [hbc, mul_left_comm, ← Finset.prod_mul_distrib]
            congr 1; refine Finset.prod_congr rfl fun i _ => by ring
    -- Note `qHermiteConst lam * (n + 1)^2 ≤ C_1 * (chebR lam)^n` for a fixed `C_1`!
    obtain ⟨C_r, hCr_pos, hCr⟩ : ∃ C_r : ℝ, 0 < C_r ∧ ∀ n : ℕ, qHermiteConst lam * ((n : ℝ) + 1) ^ 2 ≤ C_r * (chebR lam) ^ n := by
      have hα : 0 < Real.log (chebR lam) := Real.log_pos hR
      have h2 : ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 ≤ (2 / (Real.log (chebR lam)) ^ 2 + 2 / Real.log (chebR lam) + 1) * (chebR lam) ^ n := fun n => by
        have hx : 0 ≤ (n : ℝ) * Real.log (chebR lam) := mul_nonneg (Nat.cast_nonneg _) hα.le
        have hexp : 1 + ((n : ℝ) * Real.log (chebR lam)) + ((n : ℝ) * Real.log (chebR lam)) ^ 2 / 2 ≤
            Real.exp ((n : ℝ) * Real.log (chebR lam)) := by
          have h1 := Real.sum_le_exp_of_nonneg hx 3
          simp [Finset.sum_range_succ, Nat.factorial] at h1; linarith
        have heq : Real.exp ((n : ℝ) * Real.log (chebR lam)) = (chebR lam) ^ n := by
          rw [Real.exp_nat_mul, Real.exp_log hR0]
        rw [heq] at hexp
        have h1 : (n : ℝ) ≤ (Real.log (chebR lam))⁻¹ * (chebR lam) ^ n := by
          rw [inv_mul_eq_div, le_div_iff₀ hα]; nlinarith [sq_nonneg ((n : ℝ) * Real.log (chebR lam))]
        have h2' : (n : ℝ) ^ 2 ≤ (2 / (Real.log (chebR lam)) ^ 2) * (chebR lam) ^ n := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hα)]
          have : (n : ℝ) ^ 2 * (Real.log (chebR lam)) ^ 2 = ((n : ℝ) * Real.log (chebR lam)) ^ 2 := by ring
          nlinarith
        have h3 : (1 : ℝ) ≤ (chebR lam) ^ n := one_le_pow₀ hR.le
        have : ((n : ℝ) + 1) ^ 2 = (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1 := by ring
        rw [this, show (2 / Real.log (chebR lam) ^ 2 + 2 / Real.log (chebR lam) + 1) * (chebR lam) ^ n =
          (2 / Real.log (chebR lam) ^ 2) * (chebR lam) ^ n + 2 * ((Real.log (chebR lam))⁻¹ * (chebR lam) ^ n) + (chebR lam) ^ n by
          rw [div_eq_mul_inv]; ring]
        linarith
      refine ⟨qHermiteConst lam * (2 / (Real.log (chebR lam)) ^ 2 + 2 / Real.log (chebR lam) + 1), by positivity, fun n => ?_⟩
      exact (mul_le_mul_of_nonneg_left (h2 n) hBq.le).trans_eq (by ring)
    refine ⟨fun ps => (hrow ps).1,
      (c.summable_weighted.mul_left (C_r ^ k)).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun ps => ?_⟩
    refine (hrow ps).2.trans ?_
    have hp : (∏ i : Fin k, (qHermiteConst lam * ((ps i : ℝ) + 1) ^ 2)) ≤ C_r ^ k * (chebR lam) ^ (∑ i : Fin k, ps i) := by
      calc _ ≤ ∏ i : Fin k, (C_r * (chebR lam) ^ (ps i)) := Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => hCr (ps i)
        _ = C_r ^ k * (chebR lam) ^ (∑ i, ps i) := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_pow_eq_pow_sum]
    exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans_eq (by ring)
  have hL : hsKEval lam (chebRepToHsK hl c) xs = ∑' m : Fin k → ℕ, ∑' ps : Fin k → ℕ, H ps m := by
    unfold hsKEval chebRepToHsK
    refine tsum_congr fun m => ?_
    rw [Complex.ofReal_tsum, ← tsum_mul_right]
  have hcomm : (∑' m : Fin k → ℕ, ∑' ps : Fin k → ℕ, H ps m) = ∑' ps : Fin k → ℕ, ∑' m : Fin k → ℕ, H ps m :=
    hH_sum.prod_symm.tsum_prod.symm.trans ((Equiv.tsum_eq (Equiv.prodComm _ _) (fun q => H q.1 q.2)).trans hH_sum.tsum_prod)
  rw [hL, hcomm]
  have hinner : ∀ ps : Fin k → ℕ, (∑' m : Fin k → ℕ, H ps m) =
      ((c.coeff ps * ∏ i : Fin k, (T ℝ (ps i : ℤ)).eval (xs i / bohrRawRadius lam) : ℝ) : ℂ) := fun ps => by
    let box := Fintype.piFinset fun i : Fin k => Finset.range (ps i + 1)
    have hfin : ∀ m, m ∉ box → H ps m = 0 := fun m hm => by
      dsimp only [box] at hm; rw [Fintype.mem_piFinset] at hm; push_neg at hm
      obtain ⟨i₀, hi₀⟩ := hm
      have hz : (∏ i : Fin k, chebToQHCoeff hl (ps i) (m i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (chebToQHCoeff_eq_zero_of_lt hl (by rw [Finset.mem_range] at hi₀; omega))
      dsimp only [H]; rw [hz, mul_zero, Complex.ofReal_zero, zero_mul]
    rw [tsum_eq_sum hfin]
    have hfac : (∑ m ∈ box, H ps m) = ((c.coeff ps : ℝ) : ℂ) *
        ∏ i : Fin k, ∑ r ∈ Finset.range (ps i + 1), ((chebToQHCoeff hl (ps i) r : ℝ) : ℂ) * ((orthoQHermite lam r (xs i) : ℝ) : ℂ) := by
      rw [Finset.prod_univ_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [H]; rw [Complex.ofReal_mul, Complex.ofReal_prod, mul_assoc, ← Finset.prod_mul_distrib]
    rw [hfac, Complex.ofReal_mul, Complex.ofReal_prod]
    congr 1; refine Finset.prod_congr rfl fun i _ => ?_
    rw [chebT_eval_eq_sum_orthoQHermite hl (ps i) (hxs i)]; push_cast; rfl
  simp_rw [hinner]
  rw [← Complex.ofReal_tsum, ← c.eq_eval xs hxs]

/-- Chebyshev polynomials of the second kind `U_0 = 1`, `U_1 = 2X`, `U_{m+2} = 2X U_{m+1} - U_m`. -/
def chebU : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => 2 * Polynomial.X
  | m + 2 => 2 * Polynomial.X * chebU (m + 1) - chebU m

theorem chebU_add_two_eq (m : ℕ) :
    chebU (m + 2) = 2 * T ℝ ((m + 2 : ℕ) : ℤ) + chebU m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 =>
      simp only [chebU, T_zero, T_one]
      have hT2 : T ℝ (2 : ℤ) = 2 * Polynomial.X * Polynomial.X - 1 := by
        have h := T_add_two ℝ (0 : ℤ); simp at h; rw [h]
      rw [show ((0 + 2 : ℕ) : ℤ) = 2 by norm_num, hT2]; ring
    | 1 =>
      simp only [chebU]
      have hT2 : T ℝ (2 : ℤ) = 2 * Polynomial.X * Polynomial.X - 1 := by
        have h := T_add_two ℝ (0 : ℤ); simp at h; rw [h]
      have hT3 : T ℝ (3 : ℤ) = 2 * Polynomial.X * T ℝ (2 : ℤ) - T ℝ (1 : ℤ) := by
        have h := T_add_two ℝ (1 : ℤ); rw [show (3 : ℤ) = 1 + 2 by norm_num, h]; ring
      rw [show ((1 + 2 : ℕ) : ℤ) = 3 by norm_num, hT3, hT2, T_one]; ring
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h2 := ih k (by omega)
      have hT : T ℝ (((k + 4 : ℕ) : ℤ)) = 2 * Polynomial.X * T ℝ (((k + 3 : ℕ) : ℤ)) - T ℝ (((k + 2 : ℕ) : ℤ)) := by
        have h := T_add_two ℝ (((k + 2 : ℕ) : ℤ)); push_cast at h ⊢
        simpa [add_assoc] using h
      have hU1 : chebU (k + 4) = 2 * Polynomial.X * chebU (k + 3) - chebU (k + 2) := rfl
      have hU2 : chebU (k + 3) = 2 * Polynomial.X * chebU (k + 2) - chebU (k + 1) := rfl
      have hU2' : chebU (k + 2) = 2 * Polynomial.X * chebU (k + 1) - chebU k := rfl
      rw [hU1, h1]
      have hsub : 2 * Polynomial.X * chebU (k + 1) - chebU (k + 2) = chebU k := by rw [hU2']; ring
      calc 2 * Polynomial.X * (2 * T ℝ (((k + 3 : ℕ) : ℤ)) + chebU (k + 1)) - chebU (k + 2)
          = 2 * (2 * Polynomial.X * T ℝ (((k + 3 : ℕ) : ℤ))) + (2 * Polynomial.X * chebU (k + 1) - chebU (k + 2)) := by ring
        _ = 2 * (T ℝ (((k + 4 : ℕ) : ℤ)) + T ℝ (((k + 2 : ℕ) : ℤ))) + chebU k := by rw [hT, hsub]; ring
        _ = 2 * T ℝ (((k + 4 : ℕ) : ℤ)) + (2 * T ℝ (((k + 2 : ℕ) : ℤ)) + chebU k) := by ring
        _ = 2 * T ℝ (((k + 4 : ℕ) : ℤ)) + chebU (k + 2) := by rw [← h2]

theorem chebT_derivative_eq (m : ℕ) :
    (T ℝ ((m + 1 : ℕ) : ℤ)).derivative = Polynomial.C ((m + 1 : ℕ) : ℝ) * chebU m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [chebU, T_one]
    | 1 =>
      have hT2 : T ℝ (2 : ℤ) = 2 * Polynomial.X * Polynomial.X - 1 := by
        have h := T_add_two ℝ (0 : ℤ); simp at h; rw [h]
      rw [show ((1 + 1 : ℕ) : ℤ) = 2 by norm_num, hT2]
      simp only [chebU, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_one,
        Polynomial.derivative_X, Polynomial.derivative_ofNat, zero_mul, zero_add, mul_one, sub_zero,
        Nat.cast_add, Nat.cast_one, map_add, map_one]; norm_num; ring
    | k + 2 =>
      have hT : T ℝ (((k + 3 : ℕ) : ℤ)) = 2 * Polynomial.X * T ℝ (((k + 2 : ℕ) : ℤ)) - T ℝ (((k + 1 : ℕ) : ℤ)) := by
        have h := T_add_two ℝ (((k + 1 : ℕ) : ℤ)); push_cast at h ⊢
        simpa [add_assoc] using h
      have h1 := ih (k + 1) (by omega)
      have h2 := ih k (by omega)
      have hU_rec : chebU (k + 2) = 2 * Polynomial.X * chebU (k + 1) - chebU k := rfl
      have hU_add := chebU_add_two_eq k
      rw [hT, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul,
        Polynomial.derivative_ofNat, Polynomial.derivative_X, zero_mul, zero_add, mul_one, h1, h2]
      have hC : Polynomial.C ((k + 3 : ℕ) : ℝ) = Polynomial.C ((k + 2 : ℕ) : ℝ) + 1 := by
        rw [← map_one (Polynomial.C (R := ℝ)), ← map_add]; congr 1; push_cast; ring
      have hC2 : Polynomial.C ((k + 2 : ℕ) : ℝ) = Polynomial.C ((k + 1 : ℕ) : ℝ) + 1 := by
        rw [← map_one (Polynomial.C (R := ℝ)), ← map_add]; congr 1; push_cast; ring
      have h2X : 2 * Polynomial.X * chebU (k + 1) = chebU (k + 2) + chebU k := by rw [hU_rec]; ring
      calc 2 * T ℝ (((k + 2 : ℕ) : ℤ)) + 2 * Polynomial.X * (Polynomial.C ((k + 2 : ℕ) : ℝ) * chebU (k + 1)) -
              Polynomial.C ((k + 1 : ℕ) : ℝ) * chebU k
          = 2 * T ℝ (((k + 2 : ℕ) : ℤ)) + Polynomial.C ((k + 2 : ℕ) : ℝ) * (2 * Polynomial.X * chebU (k + 1)) -
              Polynomial.C ((k + 1 : ℕ) : ℝ) * chebU k := by ring
        _ = 2 * T ℝ (((k + 2 : ℕ) : ℤ)) + Polynomial.C ((k + 2 : ℕ) : ℝ) * (chebU (k + 2) + chebU k) -
              Polynomial.C ((k + 1 : ℕ) : ℝ) * chebU k := by rw [h2X]
        _ = Polynomial.C ((k + 2 : ℕ) : ℝ) * chebU (k + 2) + (2 * T ℝ (((k + 2 : ℕ) : ℤ)) + chebU k) := by rw [hC2]; ring
        _ = Polynomial.C ((k + 2 : ℕ) : ℝ) * chebU (k + 2) + chebU (k + 2) := by rw [← hU_add]
        _ = Polynomial.C ((k + 3 : ℕ) : ℝ) * chebU (k + 2) := by rw [hC]; ring

theorem chebU_eval_abs_le (m : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    |(chebU m).eval u| ≤ (m : ℝ) + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [chebU]
    | 1 => simp [chebU, abs_mul]; linarith
    | k + 2 =>
      rw [chebU_add_two_eq k, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
      have hT := abs_eval_T_real_le_one ((k + 2 : ℕ) : ℤ) hu
      have hU := ih k (by omega)
      calc |2 * (T ℝ ((k + 2 : ℕ) : ℤ)).eval u + (chebU k).eval u|
          ≤ |2 * (T ℝ ((k + 2 : ℕ) : ℤ)).eval u| + |(chebU k).eval u| := abs_add_le _ _
        _ = 2 * |(T ℝ ((k + 2 : ℕ) : ℤ)).eval u| + |(chebU k).eval u| := by rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * 1 + ((k : ℝ) + 1) := by linarith
        _ = ((k + 2 : ℕ) : ℝ) + 1 := by push_cast; ring

theorem chebU_deriv_eval_abs_le (m : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    |(chebU m).derivative.eval u| ≤ ((m : ℝ) + 1) ^ 3 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [chebU]
    | 1 =>
      have h1 : (chebU 1).derivative = 2 := by simp [chebU]
      rw [h1]; norm_num
    | k + 2 =>
      rw [chebU_add_two_eq k, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_ofNat, zero_mul, zero_add, chebT_derivative_eq (k + 1),
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_C]
      have hU1 := chebU_eval_abs_le (k + 1) hu
      have hUk := ih k (by omega)
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      calc |2 * (((k + 2 : ℕ) : ℝ) * (chebU (k + 1)).eval u) + (chebU k).derivative.eval u|
          ≤ 2 * ((k + 2 : ℕ) : ℝ) * |(chebU (k + 1)).eval u| + |(chebU k).derivative.eval u| := by
            refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
            rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
        _ ≤ 2 * ((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) + ((k : ℝ) + 1) ^ 3 := by
            gcongr
        _ ≤ (((k + 2 : ℕ) : ℝ) + 1) ^ 3 := by push_cast; nlinarith

/-- Uniform second-derivative bound `|(T_p)''(u)| ≤ p^4` on `[-1, 1]`. -/
theorem chebT_deriv2_abs_le (p : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    |(T ℝ (p : ℤ)).derivative.derivative.eval u| ≤ (p : ℝ) ^ 4 := by
  cases p with
  | zero => simp [T_zero]
  | succ m =>
    rw [chebT_derivative_eq m, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h1 := chebU_deriv_eval_abs_le m hu
    have h2 : ((m + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ 3 = ((m + 1 : ℕ) : ℝ) ^ 4 := by push_cast; ring
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans_eq h2

/-- Exact coarse-cell centroid `E_μ[X | X ∈ coarseCellSet hl hJ₀ α]`. -/
def coarseCentroid {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀) : ℝ :=
  cellProbAvg hl hJ₀ α id

private lemma integrable_coarseCellInd {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀) :
    Integrable (coarseCellInd hl hJ₀ α) (qLaw hl : Measure ℝ) :=
  (qLaw_integrable_of_continuousOn hl (continuousOn_const (c := (1 : ℝ)))).norm.mono'
    (coarseCellInd_measurable hl hJ₀ α).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      have hb := coarseCellInd_bounds hl hJ₀ α x
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; simpa using hb.2)

theorem coarseCentroid_mem_Icc {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀) :
    coarseEndpoint hl hJ₀ α.val α.isLt.le ≤ coarseCentroid hl hJ₀ α ∧
    coarseCentroid hl hJ₀ α ≤ coarseEndpoint hl hJ₀ (α.val + 1) α.isLt := by
  let μ : Measure ℝ := qLaw hl
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have hind : (∫ x, coarseCellInd hl hJ₀ α x ∂μ) = (J₀ : ℝ)⁻¹ := integral_coarseCellInd hl hJ₀ α
  have hint_id : Integrable (fun x => coarseCellInd hl hJ₀ α x * x) μ := by
    refine qLaw_integrable_of_continuousOn hl continuousOn_id |>.norm.mono'
      ((coarseCellInd_measurable hl hJ₀ α).mul measurable_id).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hb := coarseCellInd_bounds hl hJ₀ α x
    have hc : |coarseCellInd hl hJ₀ α x| ≤ 1 := by rw [abs_of_nonneg hb.1]; exact hb.2
    simpa [Real.norm_eq_abs] using mul_le_of_le_one_left (abs_nonneg x) hc
  have hint_c : ∀ c : ℝ, Integrable (fun x => coarseCellInd hl hJ₀ α x * c) μ := fun c =>
    (integrable_coarseCellInd hl hJ₀ α).mul_const c
  constructor
  · unfold coarseCentroid cellProbAvg
    have h1 : coarseEndpoint hl hJ₀ α.val α.isLt.le = (J₀ : ℝ) * ∫ x, coarseCellInd hl hJ₀ α x * coarseEndpoint hl hJ₀ α.val α.isLt.le ∂μ := by
      rw [integral_mul_const, hind]; field_simp [hJ₀p.ne']
    rw [h1]; refine mul_le_mul_of_nonneg_left (integral_mono (hint_c _) hint_id fun x => ?_) hJ₀p.le
    unfold coarseCellInd Set.indicator; split_ifs with hx
    · exact mul_le_mul_of_nonneg_left hx.1.le zero_le_one
    · simp
  · unfold coarseCentroid cellProbAvg
    have h1 : coarseEndpoint hl hJ₀ (α.val + 1) α.isLt = (J₀ : ℝ) * ∫ x, coarseCellInd hl hJ₀ α x * coarseEndpoint hl hJ₀ (α.val + 1) α.isLt ∂μ := by
      rw [integral_mul_const, hind]; field_simp [hJ₀p.ne']
    rw [h1]; refine mul_le_mul_of_nonneg_left (integral_mono hint_id (hint_c _) fun x => ?_) hJ₀p.le
    unfold coarseCellInd Set.indicator; split_ifs with hx
    · exact mul_le_mul_of_nonneg_left hx.2 zero_le_one
    · simp

theorem coarseCentroid_mem {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀) :
    coarseCentroid hl hJ₀ α ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
  have hm := coarseCentroid_mem_Icc hl hJ₀ α
  exact ⟨(coarseEndpoint_mem hl hJ₀ α.val α.isLt.le).1.trans hm.1,
    hm.2.trans (coarseEndpoint_mem hl hJ₀ (α.val + 1) α.isLt).2⟩

theorem abs_sub_coarseCentroid_le {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀)
    {x : ℝ} (hx : x ∈ coarseCellSet hl hJ₀ α) :
    |x - coarseCentroid hl hJ₀ α| ≤ coarseMeshDiam hl hJ₀ := by
  have hm := coarseCentroid_mem_Icc hl hJ₀ α
  have hw : coarseEndpoint hl hJ₀ (α.val + 1) α.isLt - coarseEndpoint hl hJ₀ α.val α.isLt.le ≤
      coarseMeshDiam hl hJ₀ := by
    rw [← width_eq_coarseEndpoint_sub hl hJ₀ α]; exact width_le_coarseMeshDiam hl hJ₀ α
  rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hm.1, hm.2]

/-- **1D Polynomial Taylor-at-Centroid `O(d₀²)` Bound:**
for ANY polynomial `P : Polynomial ℝ` and any `M₂ ≥ 0` bounding `|P.derivative.derivative.eval y| ≤ M₂`
on `[-a, a]`, `|cellProbAvg α (P.eval) - P.eval (coarseCentroid α)| ≤ (M₂ / 2) * d₀²`! -/
theorem cellProbAvg_poly_sub_centroid_le {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀)
    (P : Polynomial ℝ) {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hP2 : ∀ y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam), |P.derivative.derivative.eval y| ≤ M₂) :
    |cellProbAvg hl hJ₀ α (fun x => P.eval x) - P.eval (coarseCentroid hl hJ₀ α)| ≤
      (M₂ / 2) * (coarseMeshDiam hl hJ₀) ^ 2 := by
  let x₀ := coarseCentroid hl hJ₀ α
  have hx₀_mem : x₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := coarseCentroid_mem hl hJ₀ α
  -- Exact 2nd-order Taylor remainder for polynomials: `|P(x) - P(x₀) - P'(x₀)(x - x₀)| ≤ (M₂/2) (x - x₀)^2`!
  have htaylor : ∀ x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      |P.eval x - P.eval x₀ - P.derivative.eval x₀ * (x - x₀)| ≤ (M₂ / 2) * (x - x₀) ^ 2 := by
    intro x hx
    -- Define `g(t) = P(x₀ + t(x - x₀)) - P(x₀) - t P'(x₀)(x - x₀)` on `[0, 1]`, integrate `g'(t)`!
    let g (t : ℝ) : ℝ := P.eval (x₀ + t * (x - x₀)) - P.eval x₀ - t * (P.derivative.eval x₀ * (x - x₀))
    let gp (t : ℝ) : ℝ := (P.derivative.eval (x₀ + t * (x - x₀)) - P.derivative.eval x₀) * (x - x₀)
    have hdg : ∀ t : ℝ, HasDerivAt g (gp t) t := fun t => by
      have hlin : HasDerivAt (fun s => x₀ + s * (x - x₀)) (x - x₀) t := by
        simpa using ((hasDerivAt_id t).mul_const (x - x₀)).const_add x₀
      have h1 := (P.hasDerivAt (x₀ + t * (x - x₀))).comp t hlin
      have h2 := ((hasDerivAt_id t).mul_const (P.derivative.eval x₀ * (x - x₀)))
      refine ((h1.sub (hasDerivAt_const t (P.eval x₀))).sub h2).congr_deriv ?_
      dsimp only [gp]; ring
    have hgp_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, |gp t| ≤ M₂ * (x - x₀) ^ 2 * t := fun t ht => by
      dsimp only [gp]; rw [abs_mul]
      -- MVT on `P.derivative.eval` between `x₀` and `x₀ + t * (x - x₀)`!
      let x₁ := x₀ + t * (x - x₀)
      have hseg : ∀ u ∈ Set.uIcc x₀ x₁, u ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun u hu => by
        rw [Set.mem_uIcc] at hu
        have hx₁_mem : x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
          dsimp only [x₁]; constructor <;> nlinarith [hx.1, hx.2, hx₀_mem.1, hx₀_mem.2, ht.1, ht.2]
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hx₀_mem.1, hx₀_mem.2, hx₁_mem.1, hx₁_mem.2]
      have hmvt : |P.derivative.eval x₁ - P.derivative.eval x₀| ≤ M₂ * |x₁ - x₀| := by
        have hcd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => P.derivative.eval u)
          (f' := fun u => P.derivative.derivative.eval u) (s := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
          (fun u _ => (P.derivative.hasDerivAt u).hasDerivWithinAt)
          (fun u hu => by simpa [Real.norm_eq_abs] using hP2 u hu)
          (convex_Icc _ _) hx₀_mem (hseg x₁ Set.right_mem_uIcc)
        simpa [Real.norm_eq_abs] using hcd
      have hdiff : x₁ - x₀ = t * (x - x₀) := by dsimp only [x₁]; ring
      rw [hdiff, abs_mul, abs_of_nonneg ht.1] at hmvt
      calc |P.derivative.eval x₁ - P.derivative.eval x₀| * |x - x₀|
          ≤ (M₂ * (t * |x - x₀|)) * |x - x₀| := mul_le_mul_of_nonneg_right hmvt (abs_nonneg _)
        _ = M₂ * (|x - x₀| ^ 2) * t := by ring
        _ = M₂ * (x - x₀) ^ 2 * t := by rw [sq_abs]
    have hftc : ∫ t in (0 : ℝ)..1, gp t = g 1 - g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdg t)
        ((((P.derivative.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))).sub continuous_const).mul
          continuous_const).intervalIntegrable 0 1)
    have hg1 : g 1 = P.eval x - P.eval x₀ - P.derivative.eval x₀ * (x - x₀) := by dsimp only [g]; ring
    have hg0 : g 0 = 0 := by dsimp only [g]; simp
    rw [← hg1, show g 1 = g 1 - g 0 by rw [hg0, sub_zero], ← hftc]
    have hcont_gp : Continuous gp :=
      ((P.derivative.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))).sub continuous_const).mul continuous_const
    calc |∫ t in (0 : ℝ)..1, gp t|
        ≤ ∫ t in (0 : ℝ)..1, |gp t| := intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ t in (0 : ℝ)..1, (M₂ * (x - x₀) ^ 2 * t) :=
          intervalIntegral.integral_mono_on (by norm_num) (hcont_gp.abs.intervalIntegrable 0 1)
            ((continuous_const.mul continuous_id).intervalIntegrable 0 1) hgp_le
      _ = (M₂ / 2) * (x - x₀) ^ 2 := by
          rw [intervalIntegral.integral_const_mul, integral_id]; ring
  -- Now average over `coarseCellSet hl hJ₀ α` — the linear term vanishes by definition of `coarseCentroid`!
  let μ : Measure ℝ := qLaw hl
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have hind : (∫ x, coarseCellInd hl hJ₀ α x ∂μ) = (J₀ : ℝ)⁻¹ := integral_coarseCellInd hl hJ₀ α
  have hint_P : Integrable (fun x => coarseCellInd hl hJ₀ α x * P.eval x) μ :=
    (qLaw_integrable_of_continuousOn hl P.continuous.continuousOn).norm.mono'
      ((coarseCellInd_measurable hl hJ₀ α).mul P.continuous.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs]
        have hb := coarseCellInd_bounds hl hJ₀ α x
        have hc : |coarseCellInd hl hJ₀ α x| ≤ 1 := by rw [abs_of_nonneg hb.1]; exact hb.2
        exact mul_le_of_le_one_left (norm_nonneg _) hc)
  have hint_c : ∀ c : ℝ, Integrable (fun x => coarseCellInd hl hJ₀ α x * c) μ := fun c =>
    (integrable_coarseCellInd hl hJ₀ α).mul_const c
  have hint_x : Integrable (fun x => coarseCellInd hl hJ₀ α x * x) μ :=
    (qLaw_integrable_of_continuousOn hl continuousOn_id).norm.mono'
      ((coarseCellInd_measurable hl hJ₀ α).mul measurable_id).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs]
        have hb := coarseCellInd_bounds hl hJ₀ α x
        have hc : |coarseCellInd hl hJ₀ α x| ≤ 1 := by rw [abs_of_nonneg hb.1]; exact hb.2
        exact mul_le_of_le_one_left (norm_nonneg _) hc)
  have hlin0 : cellProbAvg hl hJ₀ α (fun x => P.derivative.eval x₀ * (x - x₀)) = 0 := by
    unfold cellProbAvg
    have hrew : (fun x => coarseCellInd hl hJ₀ α x * (P.derivative.eval x₀ * (x - x₀))) =
        fun x => P.derivative.eval x₀ * (coarseCellInd hl hJ₀ α x * x - coarseCellInd hl hJ₀ α x * x₀) :=
      funext fun x => by ring
    rw [hrew, integral_const_mul, integral_sub hint_x (hint_c x₀), integral_mul_const, hind]
    have hx₀_eq : (J₀ : ℝ) * ∫ x, coarseCellInd hl hJ₀ α x * x ∂μ = x₀ := rfl
    have hI : ∫ x, coarseCellInd hl hJ₀ α x * x ∂μ = (J₀ : ℝ)⁻¹ * x₀ := by
      rw [← hx₀_eq]; field_simp [hJ₀p.ne']
    rw [hI]; ring
  have hdiff_eq : cellProbAvg hl hJ₀ α (fun x => P.eval x) - P.eval x₀ =
      cellProbAvg hl hJ₀ α (fun x => P.eval x - P.eval x₀ - P.derivative.eval x₀ * (x - x₀)) := by
    have h1 : cellProbAvg hl hJ₀ α (fun x => P.eval x) - P.eval x₀ -
        cellProbAvg hl hJ₀ α (fun x => P.derivative.eval x₀ * (x - x₀)) =
        cellProbAvg hl hJ₀ α (fun x => P.eval x - P.eval x₀ - P.derivative.eval x₀ * (x - x₀)) := by
      unfold cellProbAvg
      have hP0 : P.eval x₀ = (J₀ : ℝ) * ∫ x, coarseCellInd hl hJ₀ α x * P.eval x₀ ∂μ := by
        rw [integral_mul_const, hind]; field_simp [hJ₀p.ne']
      conv_lhs => rw [hP0]
      rw [← mul_sub, ← mul_sub, ← integral_sub hint_P (hint_c (P.eval x₀))]
      have hint_sub : Integrable (fun x => coarseCellInd hl hJ₀ α x * P.eval x - coarseCellInd hl hJ₀ α x * P.eval x₀) μ :=
        hint_P.sub (hint_c (P.eval x₀))
      have hint_lin : Integrable (fun x => coarseCellInd hl hJ₀ α x * (P.derivative.eval x₀ * (x - x₀))) μ := by
        have hrew : (fun x => coarseCellInd hl hJ₀ α x * (P.derivative.eval x₀ * (x - x₀))) =
            fun x => P.derivative.eval x₀ * (coarseCellInd hl hJ₀ α x * x - coarseCellInd hl hJ₀ α x * x₀) :=
          funext fun x => by ring
        rw [hrew]; exact (hint_x.sub (hint_c x₀)).const_mul _
      change (J₀ : ℝ) * ((∫ x, (coarseCellInd hl hJ₀ α x * P.eval x - coarseCellInd hl hJ₀ α x * P.eval x₀) ∂μ) -
          ∫ x, coarseCellInd hl hJ₀ α x * (P.derivative.eval x₀ * (x - x₀)) ∂μ) =
        (J₀ : ℝ) * ∫ x, coarseCellInd hl hJ₀ α x * (P.eval x - P.eval x₀ - P.derivative.eval x₀ * (x - x₀)) ∂μ
      rw [← integral_sub hint_sub hint_lin]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [hlin0, sub_zero] at h1; exact h1
  rw [hdiff_eq]
  refine cellProbAvg_abs_le hl hJ₀ α (by positivity)
    (((P.continuous.sub continuous_const).sub (continuous_const.mul (continuous_id.sub continuous_const))).aestronglyMeasurable)
    fun x hx => (htaylor x (coarseCellSet_subset_Icc hl hJ₀ α hx)).trans ?_
  have hd := abs_sub_coarseCentroid_le hl hJ₀ α hx
  have hsq : (x - x₀) ^ 2 ≤ (coarseMeshDiam hl hJ₀) ^ 2 := by
    rw [← sq_abs (x - x₀)]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-- **1D Chebyshev-at-Centroid `O(p^4 d₀²)` Bound.** -/
theorem cellProbAvg_chebT_sub_centroid_le {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (α : Fin J₀) (p : ℕ) :
    |cellProbAvg hl hJ₀ α (fun x => (T ℝ (p : ℤ)).eval (x / bohrRawRadius lam)) -
      (T ℝ (p : ℤ)).eval (coarseCentroid hl hJ₀ α / bohrRawRadius lam)| ≤
      ((p : ℝ) ^ 4 / (2 * (bohrRawRadius lam) ^ 2)) * (coarseMeshDiam hl hJ₀) ^ 2 := by
  let a := bohrRawRadius lam
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  let P : Polynomial ℝ := (T ℝ (p : ℤ)).comp (Polynomial.C a⁻¹ * Polynomial.X)
  have hPeval : ∀ x : ℝ, P.eval x = (T ℝ (p : ℤ)).eval (x / a) := fun x => by
    dsimp only [P]; rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, div_eq_inv_mul]
  have hP2 : ∀ y ∈ Set.Icc (-a) a, |P.derivative.derivative.eval y| ≤ (p : ℝ) ^ 4 / a ^ 2 := fun y hy => by
    have hd1 : P.derivative = Polynomial.C a⁻¹ * ((T ℝ (p : ℤ)).derivative.comp (Polynomial.C a⁻¹ * Polynomial.X)) := by
      dsimp only [P]; rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one, mul_comm]
    have hd2 : P.derivative.derivative =
        Polynomial.C (a⁻¹ ^ 2) * ((T ℝ (p : ℤ)).derivative.derivative.comp (Polynomial.C a⁻¹ * Polynomial.X)) := by
      rw [hd1, Polynomial.derivative_C_mul, Polynomial.derivative_comp, Polynomial.derivative_C_mul,
        Polynomial.derivative_X, mul_one, ← mul_assoc, ← Polynomial.C_mul, sq]
    rw [hd2, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, ← div_eq_inv_mul, abs_mul, abs_of_pos (by positivity)]
    have hyu : |y / a| ≤ 1 := by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hy
    exact (mul_le_mul_of_nonneg_left (chebT_deriv2_abs_le p hyu) (by positivity)).trans_eq (by rw [inv_pow, div_eq_inv_mul])
  have hbd := cellProbAvg_poly_sub_centroid_le hl hJ₀ α P (by positivity) hP2
  simp_rw [hPeval] at hbd
  exact hbd.trans_eq (by ring)

/-- Pointwise-evaluated native cumulant array at coarse-cell centroids (`κ_pt`). -/
def nativeCumulantCentroid {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (r : ℕ) (αs : Fin r → Fin J₀) : ℂ :=
  if r = 0 then 0 else ((nativeQCumulantDensity hl (fun j => coarseCentroid hl hJ₀ (αs j)) : ℝ) : ℂ)

theorem nativeCumulantCentroid_odd_eq_zero {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {r : ℕ} (hodd : Odd r) (αs : Fin r → Fin J₀) :
    nativeCumulantCentroid hl hJ₀ r αs = 0 := by
  unfold nativeCumulantCentroid
  split_ifs
  · rfl
  · rw [nativeQCumulantDensity_odd_eq_zero hl hodd]; simp

/-- **Universal Centroid `O(d₀²)` Comparison for `ChebRep` Cell Averages (`1 ≤ k ≤ 12`):**
`‖nativeCumulantCellAvg hl hJ₀ r αs - nativeCumulantCentroid hl hJ₀ r αs‖ ≤ C_cent * d₀²`
uniformly over `1 ≤ r ≤ 12`, `J₀ > 0`, and `αs : Fin r → Fin J₀`! -/
theorem nativeCumulantCellAvg_sub_centroid_le {lam : ℝ} (hl : 0 < lam) :
    ∃ C_cent : ℝ, 0 ≤ C_cent ∧ ∀ r : ℕ, 1 ≤ r → r ≤ 12 → ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) (αs : Fin r → Fin J₀),
      ‖nativeCumulantCellAvg hl hJ₀ r αs - nativeCumulantCentroid hl hJ₀ r αs‖ ≤
        C_cent * (coarseMeshDiam hl hJ₀) ^ 2 := by
  have hR : 1 < chebR lam := chebR_gt_one hl
  have hR0 : 0 < chebR lam := lt_trans zero_lt_one hR
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  -- Step 1: fixed `K4 > 0` with `n^4 ≤ K4 * (chebR lam)^n` for all `n : ℕ`!
  obtain ⟨K4, hK4_pos, hK4⟩ : ∃ K4 : ℝ, 0 < K4 ∧ ∀ n : ℕ, (n : ℝ) ^ 4 ≤ K4 * (chebR lam) ^ n := by
    have hα : 0 < Real.log (chebR lam) := Real.log_pos hR
    refine ⟨24 / (Real.log (chebR lam)) ^ 4, by positivity, fun n => ?_⟩
    have hx : 0 ≤ (n : ℝ) * Real.log (chebR lam) := mul_nonneg (Nat.cast_nonneg _) hα.le
    have hexp : ((n : ℝ) * Real.log (chebR lam)) ^ 4 / 24 ≤ Real.exp ((n : ℝ) * Real.log (chebR lam)) := by
      have h1 := Real.sum_le_exp_of_nonneg hx 5
      simp [Finset.sum_range_succ, Nat.factorial] at h1
      have h0 : 0 ≤ 1 + (n : ℝ) * Real.log (chebR lam) + ((n : ℝ) * Real.log (chebR lam)) ^ 2 / 2 +
          ((n : ℝ) * Real.log (chebR lam)) ^ 3 / 6 := by positivity
      linarith
    have heq : Real.exp ((n : ℝ) * Real.log (chebR lam)) = (chebR lam) ^ n := by
      rw [Real.exp_nat_mul, Real.exp_log hR0]
    rw [heq] at hexp
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hα 4)]
    have : (n : ℝ) ^ 4 * Real.log (chebR lam) ^ 4 = ((n : ℝ) * Real.log (chebR lam)) ^ 4 := by ring
    linarith
  -- Step 2: Per-degree bound for `r ≥ 1`:
  have hper : ∀ r : ℕ, 1 ≤ r → ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) (αs : Fin r → Fin J₀),
      ‖nativeCumulantCellAvg hl hJ₀ r αs - nativeCumulantCentroid hl hJ₀ r αs‖ ≤
        ((r : ℝ) * K4 / (2 * (bohrRawRadius lam) ^ 2) * (nativeQCumulant_chebRep hl r).norm) *
          (coarseMeshDiam hl hJ₀) ^ 2 := by
    intro r hr1 J₀ hJ₀ αs
    let cQ := nativeQCumulant_chebRep hl r
    have hcn_nn : 0 ≤ cQ.norm := cQ.norm_nonneg hR0.le
    have hr0 : r ≠ 0 := by omega
    unfold nativeCumulantCellAvg nativeCumulantCentroid
    simp only [if_neg hr0]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    -- Expand `nativeCumulantCellAvg` via `nativeCumulantCellAvg_eq_tsum_cheb` and `nativeQCumulantDensity` via `cQ.eq_eval`!
    have havg_eq : ((J₀ : ℝ) ^ r * ∫ xs : Fin r → ℝ, nativeQCumulantDensity hl xs *
          ∏ i : Fin r, coarseCellInd hl hJ₀ (αs i) (xs i) ∂(Measure.pi fun _ : Fin r => (qLaw hl : Measure ℝ))) =
        ∑' ps : Fin r → ℕ, cQ.coeff ps * ∏ i : Fin r, cellProbAvg hl hJ₀ (αs i) (fun x => (T ℝ (ps i : ℤ)).eval (x / bohrRawRadius lam)) := by
      have h1 := nativeCumulantCellAvg_eq_tsum_cheb hl hJ₀ (by omega : 0 < r) αs
      unfold nativeCumulantCellAvg at h1; rw [if_neg hr0, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at h1
      exact Complex.ofReal_inj.mp h1
    have hpt_eq : nativeQCumulantDensity hl (fun j => coarseCentroid hl hJ₀ (αs j)) =
        ∑' ps : Fin r → ℕ, cQ.coeff ps * ∏ i : Fin r, (T ℝ (ps i : ℤ)).eval (coarseCentroid hl hJ₀ (αs i) / bohrRawRadius lam) :=
      cQ.eq_eval (fun j => coarseCentroid hl hJ₀ (αs j)) (fun j => coarseCentroid_mem hl hJ₀ (αs j))
    rw [havg_eq, hpt_eq]
    have hsum1 : Summable (fun ps : Fin r → ℕ => cQ.coeff ps * ∏ i : Fin r, cellProbAvg hl hJ₀ (αs i) (fun x => (T ℝ (ps i : ℤ)).eval (x / bohrRawRadius lam))) := by
      refine Summable.of_norm_bounded cQ.summable_weighted fun ps => ?_
      rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
      have hp1 : (∏ i, |cellProbAvg hl hJ₀ (αs i) (fun x => (T ℝ (ps i : ℤ)).eval (x / bohrRawRadius lam))|) ≤ 1 :=
        Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
          cellProbAvg_abs_le hl hJ₀ (αs i) zero_le_one
            ((T ℝ (ps i : ℤ)).continuous.comp (continuous_id.div_const _)).aestronglyMeasurable fun x hx => by
              have hxu := coarseCellSet_subset_Icc hl hJ₀ (αs i) hx
              exact abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxu)
      exact (mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)).trans
        (by rw [mul_one]; exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR.le))
    have hsum2 : Summable (fun ps : Fin r → ℕ => cQ.coeff ps * ∏ i : Fin r, (T ℝ (ps i : ℤ)).eval (coarseCentroid hl hJ₀ (αs i) / bohrRawRadius lam)) :=
      cQ.summable_eval hl hR.le (fun j => coarseCentroid_mem hl hJ₀ (αs j))
    rw [← Summable.tsum_sub hsum1 hsum2]
    -- Telescope `∏_i A_i - ∏_i B_i` where `|A_i| ≤ 1`, `|B_i| ≤ 1`, `|A_i - B_i| ≤ (ps i)^4 / (2a^2) * d₀²`!
    have htele : ∀ ps : Fin r → ℕ,
        |cQ.coeff ps * (∏ i, cellProbAvg hl hJ₀ (αs i) (fun x => (T ℝ (ps i : ℤ)).eval (x / bohrRawRadius lam))) -
         cQ.coeff ps * (∏ i, (T ℝ (ps i : ℤ)).eval (coarseCentroid hl hJ₀ (αs i) / bohrRawRadius lam))| ≤
          ((r : ℝ) * K4 / (2 * (bohrRawRadius lam) ^ 2) * (coarseMeshDiam hl hJ₀) ^ 2) *
            (|cQ.coeff ps| * (chebR lam) ^ (∑ i : Fin r, ps i)) := fun ps => by
      rw [← mul_sub, abs_mul]
      let A (i : Fin r) : ℝ := cellProbAvg hl hJ₀ (αs i) (fun x => (T ℝ (ps i : ℤ)).eval (x / bohrRawRadius lam))
      let B (i : Fin r) : ℝ := (T ℝ (ps i : ℤ)).eval (coarseCentroid hl hJ₀ (αs i) / bohrRawRadius lam)
      have hA1 : ∀ i, |A i| ≤ 1 := fun i =>
        cellProbAvg_abs_le hl hJ₀ (αs i) zero_le_one
          ((T ℝ (ps i : ℤ)).continuous.comp (continuous_id.div_const _)).aestronglyMeasurable fun x hx =>
            abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact coarseCellSet_subset_Icc hl hJ₀ (αs i) hx)
      have hB1 : ∀ i, |B i| ≤ 1 := fun i =>
        abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact coarseCentroid_mem hl hJ₀ (αs i))
      have hdiff_prod : ∀ S : Finset (Fin r), |∏ i ∈ S, A i - ∏ i ∈ S, B i| ≤ ∑ i ∈ S, |A i - B i| := fun S => by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert x T hx ih =>
          rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
          have hsp : A x * ∏ i ∈ T, A i - B x * ∏ i ∈ T, B i =
              (A x - B x) * ∏ i ∈ T, A i + B x * (∏ i ∈ T, A i - ∏ i ∈ T, B i) := by ring
          rw [hsp]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, Finset.abs_prod]
            exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => hA1 i)
          · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hB1 x)).trans ih
      have hsum_d : (∑ i : Fin r, |A i - B i|) ≤ ((r : ℝ) * K4 / (2 * (bohrRawRadius lam) ^ 2) * (coarseMeshDiam hl hJ₀) ^ 2) *
          (chebR lam) ^ (∑ i : Fin r, ps i) := by
        calc ∑ i : Fin r, |A i - B i|
            ≤ ∑ i : Fin r, (((ps i : ℝ) ^ 4 / (2 * (bohrRawRadius lam) ^ 2)) * (coarseMeshDiam hl hJ₀) ^ 2) :=
              Finset.sum_le_sum fun i _ => cellProbAvg_chebT_sub_centroid_le hl hJ₀ (αs i) (ps i)
          _ ≤ ∑ _i : Fin r, ((K4 * (chebR lam) ^ (∑ j : Fin r, ps j) / (2 * (bohrRawRadius lam) ^ 2)) * (coarseMeshDiam hl hJ₀) ^ 2) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 : (ps i : ℝ) ^ 4 ≤ K4 * (chebR lam) ^ (∑ j : Fin r, ps j) :=
                (hK4 (ps i)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR.le
                  (Finset.single_le_sum (f := ps) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) hK4_pos.le)
              gcongr
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      exact (mul_le_mul_of_nonneg_left ((hdiff_prod Finset.univ).trans hsum_d) (abs_nonneg _)).trans_eq (by ring)
    have hsum_d : Summable (fun ps : Fin r → ℕ =>
        |cQ.coeff ps * (∏ i, cellProbAvg hl hJ₀ (αs i) (fun x => (T ℝ (ps i : ℤ)).eval (x / bohrRawRadius lam))) -
         cQ.coeff ps * (∏ i, (T ℝ (ps i : ℤ)).eval (coarseCentroid hl hJ₀ (αs i) / bohrRawRadius lam))|) :=
      (cQ.summable_weighted.mul_left _).of_nonneg_of_le (fun _ => abs_nonneg _) htele
    calc |∑' ps, _| ≤ ∑' ps, |_| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hsum_d.congr fun _ => (Real.norm_eq_abs _).symm)
      _ ≤ ∑' ps, (((r : ℝ) * K4 / (2 * (bohrRawRadius lam) ^ 2) * (coarseMeshDiam hl hJ₀) ^ 2) *
            (|cQ.coeff ps| * (chebR lam) ^ (∑ i : Fin r, ps i))) :=
          Summable.tsum_le_tsum htele hsum_d (cQ.summable_weighted.mul_left _)
      _ = ((r : ℝ) * K4 / (2 * (bohrRawRadius lam) ^ 2) * (coarseMeshDiam hl hJ₀) ^ 2) * cQ.norm := tsum_mul_left
      _ = _ := by ring
  refine ⟨∑ r ∈ Finset.Icc (1 : ℕ) 12, (r : ℝ) * K4 / (2 * (bohrRawRadius lam) ^ 2) * (nativeQCumulant_chebRep hl r).norm,
    Finset.sum_nonneg fun r _ => by have := (nativeQCumulant_chebRep hl r).norm_nonneg hR0.le; positivity,
    fun r hr1 hr12 {J₀} hJ₀ αs => (hper r hr1 hJ₀ αs).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
  exact Finset.single_le_sum (f := fun k : ℕ => (k : ℝ) * K4 / (2 * (bohrRawRadius lam) ^ 2) * (nativeQCumulant_chebRep hl k).norm)
    (fun k _ => by have := (nativeQCumulant_chebRep hl k).norm_nonneg hR0.le; positivity)
    (Finset.mem_Icc.mpr ⟨hr1, hr12⟩)

end ChebToHsKAndCentroid

/-! ### Section 3: 1D & 2D→1D Poisson-Mehler Transport Operators `opM` and `opN` -/

section TransportOperatorsMN

/-- Elementary interpolation inequality: if `0 ≤ x`, `x ≤ A`, `x ≤ B`, `0 < A`, `0 < B`,
and `0 ≤ α ≤ 1`, then `x ≤ A ^ (1 - α) * B ^ α`. -/
theorem le_rpow_interp {x A B α : ℝ} (hx : 0 ≤ x) (hA : x ≤ A) (hB : x ≤ B)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    x ≤ A ^ (1 - α) * B ^ α := by
  have hA0 : 0 ≤ A := hx.trans hA
  have hB0 : 0 ≤ B := hx.trans hB
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact mul_nonneg (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hB0 _)
  · calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ = x ^ ((1 - α) + α) := by ring_nf
      _ = x ^ (1 - α) * x ^ α := Real.rpow_add hx_pos (1 - α) α
      _ ≤ A ^ (1 - α) * B ^ α :=
          mul_le_mul (Real.rpow_le_rpow hx hA (by linarith)) (Real.rpow_le_rpow hx hB hα0)
            (Real.rpow_nonneg hx _) (Real.rpow_nonneg hA0 _)

/-- Interpolated fine quadrature bound (`A^{2/3} B^{1/3}`): exponent on `(n + 1)` is EXACTLY `2` (`≤ s - 1` for `3 ≤ s`!)! -/
theorem sum_wtPM_pos_mul_e_mul_e_sub_pmCellCoeff_interp {lam : ℝ} (hl : 0 < lam)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ} (hτ : 0 ≤ τ) (hb : 0 < b)
    (α : Fin J₀) (m n : ℕ) :
    |(J₀ : ℝ) * (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
        orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam n (newCellRep hl hJ a)) -
      (J₀ : ℝ) * pmCellCoeff hl hJ₀ τ b α m n| ≤
      (2 * qHermiteConst lam ^ 2) ^ (2 / 3 : ℝ) *
        (qHermiteConst lam * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹) ^ (1 / 3 : ℝ) *
        ((m : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) ^ 2 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have hd : 0 ≤ coarseMeshDiam hl hJ := coarseMeshDiam_nonneg hl hJ
  let x := |(J₀ : ℝ) * (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
        orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam n (newCellRep hl hJ a)) -
      (J₀ : ℝ) * pmCellCoeff hl hJ₀ τ b α m n|
  -- Trivial bound `x ≤ 2 * B_q^2 * (m + 1) * (n + 1)`:
  have hA : x ≤ 2 * qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1) := by
    have h1 : |(J₀ : ℝ) * ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
          orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam n (newCellRep hl hJ a)| ≤
        qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1) := by
      rw [abs_mul, abs_of_pos hJ₀p]
      calc (J₀ : ℝ) * |∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
              orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam n (newCellRep hl hJ a)|
          ≤ (J₀ : ℝ) * ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
              (qHermiteConst lam * ((m : ℝ) + 1)) * (qHermiteConst lam * ((n : ℝ) + 1)) := by
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)) hJ₀p.le
            rw [abs_mul, abs_mul, abs_of_nonneg (wtPM_pos_nonneg hl hJ₀ hJ hτ hb (α, a))]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (orthoQHermite_abs_le hl m (newCellRep_mem hl hJ a))
              (wtPM_pos_nonneg hl hJ₀ hJ hτ hb (α, a)))
              (orthoQHermite_abs_le hl n (newCellRep_mem hl hJ a)) (abs_nonneg _)
              (mul_nonneg (wtPM_pos_nonneg hl hJ₀ hJ hτ hb (α, a)) (by positivity))
        _ = (J₀ : ℝ) * ((∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a)) * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1))) := by
            congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (J₀ : ℝ) * ((J₀ : ℝ)⁻¹ * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (wtPM_pos_sum_new_le hl hJ₀ hJ hτ hb α) (by positivity)) hJ₀p.le
        _ = qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1) := by field_simp [hJ₀p.ne']
    have h2 : |(J₀ : ℝ) * pmCellCoeff hl hJ₀ τ b α m n| ≤ qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1) := by
      -- Express `pmCellCoeff` via integral or `wtPM_pos_sum` limit? Even simpler:
      -- `pmCellCoeff α m n = ∑' j, poissonWeight τ (j + 1) * ∫ x in I_α, ∫ y, mehlerKernel (r j) x y * e_m(y) * e_n(y)`!
      -- Use `sum_wtPM_pos_mul_e_mul_e_sub_pmCellCoeff_le`? No, prove `|pmCellCoeff| ≤ J₀⁻¹ * B_q^2 (m+1)(n+1)` directly via `pmCellCoeff_eq_tsum_integral` or `tsum`!
      -- Actually, `pmCellCoeff α m n` is literally `∑ k ≤ m+n, tripleQH m n k * (pmEigen k - e^{-τ}) * J₀⁻¹ * cellProbAvg α e_k`!
      -- Wait: `pmCellCoeff` equals `∫ x in I_α, ∫ y, (P_τ^+ f)(x) ∂μ` where `f(y) = e_m(y) * e_n(y)` has `|f(y)| ≤ B_q^2 (m+1)(n+1)`!
      -- Check: `pmCellCoeff α m n = ∑ k ≤ m+n, tripleQH m n k * (∑' j, poissonWeight τ (j+1) * e^{-(j+1)b k}) * J₀⁻¹ * cellProbAvg α e_k`
      -- `= ∑' j, poissonWeight τ (j+1) * J₀⁻¹ * cellProbAvg α (fun x => ∫ y, mehlerKernel (r j) x y * e_m(y) * e_n(y) ∂μ)`!
      let μ : Measure ℝ := qLaw hl
      let r (j : ℕ) : ℝ := Real.exp (-(((j + 1 : ℕ) : ℝ) * b))
      have hr0 : ∀ j, 0 ≤ r j := fun j => (Real.exp_pos _).le
      have hr1 : ∀ j, r j < 1 := fun j => Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (by positivity) hb))
      have hint_j : ∀ j : ℕ, ∀ x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
          (∫ y, mehlerKernel lam (r j) x y * (orthoQHermite lam m y * orthoQHermite lam n y) ∂μ) =
          ∑ k ∈ Finset.range (m + n + 1), tripleQH hl m n k * (r j) ^ k * orthoQHermite lam k x := fun j x hx => by
        have h1 : (∫ y, mehlerKernel lam (r j) x y * (orthoQHermite lam m y * orthoQHermite lam n y) ∂μ) =
            ∫ y, ∑ k ∈ Finset.range (m + n + 1), tripleQH hl m n k * (orthoQHermite lam k y * mehlerKernel lam (r j) x y) ∂μ := by
          refine integral_congr_ae ((qLaw_ae_mem_Icc hl).mono fun y hy => ?_)
          dsimp only; rw [orthoQHermite_mul_eq_sum hl m n hy, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [h1, MeasureTheory.integral_finset_sum]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_const_mul, orthoQHermite_mehler_eigen hl (hr0 j) (hr1 j) k hx]; ring
        · intro k _
          exact qLaw_integrable_of_continuousOn hl
            (continuousOn_const.mul ((orthoQHermite_continuous lam k).continuousOn.mul
              ((mehlerKernel_continuousOn hl (hr0 j) (hr1 j)).comp
                (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hx, hy⟩)))
      have hpm_eq : (J₀ : ℝ) * pmCellCoeff hl hJ₀ τ b α m n =
          ∑' j : ℕ, poissonWeight τ (j + 1) * cellProbAvg hl hJ₀ α
            (fun x => ∫ y, mehlerKernel lam (r j) x y * (orthoQHermite lam m y * orthoQHermite lam n y) ∂μ) := by
        have havg_j : ∀ j : ℕ, cellProbAvg hl hJ₀ α
              (fun x => ∫ y, mehlerKernel lam (r j) x y * (orthoQHermite lam m y * orthoQHermite lam n y) ∂μ) =
            ∑ k ∈ Finset.range (m + n + 1), tripleQH hl m n k * (r j) ^ k * cellProbAvg hl hJ₀ α (orthoQHermite lam k) := fun j => by
          unfold cellProbAvg
          have h1 : (∫ x, coarseCellInd hl hJ₀ α x * (∫ y, mehlerKernel lam (r j) x y * (orthoQHermite lam m y * orthoQHermite lam n y) ∂μ) ∂μ) =
              ∫ x, ∑ k ∈ Finset.range (m + n + 1), tripleQH hl m n k * (r j) ^ k * (coarseCellInd hl hJ₀ α x * orthoQHermite lam k x) ∂μ := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            dsimp only; unfold coarseCellInd Set.indicator; split_ifs with hx
            · rw [one_mul, hint_j j x (coarseCellSet_subset_Icc hl hJ₀ α hx)]
              refine Finset.sum_congr rfl fun k _ => by ring
            · simp
          rw [h1, MeasureTheory.integral_finset_sum, Finset.mul_sum]
          · refine Finset.sum_congr rfl fun k _ => by rw [integral_const_mul]; ring
          · intro k _
            exact ((qLaw_integrable_of_continuousOn hl (orthoQHermite_continuous lam k).continuousOn).norm.mono'
              ((coarseCellInd_measurable hl hJ₀ α).mul (orthoQHermite_continuous lam k).measurable).aestronglyMeasurable
              (Eventually.of_forall fun x => by
                rw [norm_mul, Real.norm_eq_abs]
                have hb := coarseCellInd_bounds hl hJ₀ α x
                have hc : |coarseCellInd hl hJ₀ α x| ≤ 1 := by rw [abs_of_nonneg hb.1]; exact hb.2
                exact mul_le_of_le_one_left (norm_nonneg _) hc)).const_mul _
        simp_rw [havg_j, Finset.mul_sum]
        rw [Summable.tsum_finsetSum]
        · unfold pmCellCoeff; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hpm_k : poissonMehlerEigen τ b k - Real.exp (-τ) = ∑' j : ℕ, poissonWeight τ (j + 1) * (r j) ^ k := by
            unfold poissonMehlerEigen
            have hsum_k : Summable (fun j : ℕ => poissonWeight τ j * Real.exp (-(j : ℝ) * b * (k : ℝ))) :=
              (poissonWeight_summable τ).of_nonneg_of_le
                (fun j => mul_nonneg (poissonWeight_nonneg hτ j) (Real.exp_pos _).le) fun j =>
                mul_le_of_le_one_right (poissonWeight_nonneg hτ j)
                  (Real.exp_le_one_iff.mpr (by
                    have h0 : 0 ≤ (j : ℝ) * b * (k : ℝ) :=
                      mul_nonneg (mul_nonneg (Nat.cast_nonneg j) hb.le) (Nat.cast_nonneg k)
                    linarith))
            rw [hsum_k.tsum_eq_zero_add]
            simp only [poissonWeight, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
              Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, add_sub_cancel_left]
            refine tsum_congr fun j => ?_
            dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          have hpull : (fun j : ℕ => poissonWeight τ (j + 1) * (tripleQH hl m n k * (r j) ^ k * cellProbAvg hl hJ₀ α (orthoQHermite lam k))) =
              fun j => (tripleQH hl m n k * cellProbAvg hl hJ₀ α (orthoQHermite lam k)) * (poissonWeight τ (j + 1) * (r j) ^ k) :=
            funext fun j => by ring
          rw [hpull, tsum_mul_left, ← hpm_k]; field_simp [hJ₀p.ne']
        · intro k _
          refine (((poissonWeight_summable τ).comp_injective Nat.succ_injective).mul_right
            (|tripleQH hl m n k| * |cellProbAvg hl hJ₀ α (orthoQHermite lam k)|)).of_norm_bounded fun j => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (poissonWeight_nonneg hτ _), abs_pow,
            abs_of_nonneg (hr0 j)]
          have hrk : (r j) ^ k ≤ 1 := pow_le_one₀ (hr0 j) (hr1 j).le
          calc poissonWeight τ (j + 1) * (|tripleQH hl m n k| * (r j) ^ k * |cellProbAvg hl hJ₀ α (orthoQHermite lam k)|)
              ≤ poissonWeight τ (j + 1) * (|tripleQH hl m n k| * 1 * |cellProbAvg hl hJ₀ α (orthoQHermite lam k)|) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrk (abs_nonneg _)) (abs_nonneg _))
                  (poissonWeight_nonneg hτ _)
            _ = _ := by simp only [Function.comp_apply]; ring
      rw [hpm_eq]
      have hterm_j : ∀ j : ℕ,
          |poissonWeight τ (j + 1) * cellProbAvg hl hJ₀ α
              (fun x => ∫ y, mehlerKernel lam (r j) x y * (orthoQHermite lam m y * orthoQHermite lam n y) ∂μ)| ≤
            poissonWeight τ (j + 1) * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1)) := fun j => by
        rw [abs_mul, abs_of_nonneg (poissonWeight_nonneg hτ _)]
        refine mul_le_mul_of_nonneg_left ?_ (poissonWeight_nonneg hτ _)
        let g (x : ℝ) : ℝ := ∑ k ∈ Finset.range (m + n + 1), tripleQH hl m n k * (r j) ^ k * orthoQHermite lam k x
        have hg_eq : cellProbAvg hl hJ₀ α
              (fun x => ∫ y, mehlerKernel lam (r j) x y * (orthoQHermite lam m y * orthoQHermite lam n y) ∂μ) =
            cellProbAvg hl hJ₀ α g := by
          unfold cellProbAvg; congr 1
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only; unfold coarseCellInd Set.indicator; split_ifs with hx
          · rw [one_mul, one_mul]; exact hint_j j x (coarseCellSet_subset_Icc hl hJ₀ α hx)
          · simp
        rw [hg_eq]
        have hg_cont : Continuous g := continuous_finset_sum _ fun k _ =>
          continuous_const.mul (orthoQHermite_continuous lam k)
        refine cellProbAvg_abs_le hl hJ₀ α (by positivity) hg_cont.aestronglyMeasurable fun x hx => ?_
        have hxI : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := coarseCellSet_subset_Icc hl hJ₀ α hx
        dsimp only [g]; rw [← hint_j j x hxI]
        have h1 : |∫ y, mehlerKernel lam (r j) x y * (orthoQHermite lam m y * orthoQHermite lam n y) ∂μ| ≤
            ∫ y, |mehlerKernel lam (r j) x y * (orthoQHermite lam m y * orthoQHermite lam n y)| ∂μ :=
          MeasureTheory.abs_integral_le_integral_abs
        refine h1.trans ?_
        have hdom_int : Integrable (fun y => mehlerKernel lam (r j) x y * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1))) μ :=
          (qLaw_integrable_of_continuousOn hl ((mehlerKernel_continuousOn hl (hr0 j) (hr1 j)).comp
            (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hxI, hy⟩)).mul_const _
        have hf_int : Integrable (fun y => |mehlerKernel lam (r j) x y * (orthoQHermite lam m y * orthoQHermite lam n y)|) μ :=
          (qLaw_integrable_of_continuousOn hl (((mehlerKernel_continuousOn hl (hr0 j) (hr1 j)).comp
            (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hxI, hy⟩).mul
            ((orthoQHermite_continuous lam m).continuousOn.mul (orthoQHermite_continuous lam n).continuousOn))).norm
        calc ∫ y, |mehlerKernel lam (r j) x y * (orthoQHermite lam m y * orthoQHermite lam n y)| ∂μ
            ≤ ∫ y, mehlerKernel lam (r j) x y * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1)) ∂μ := by
              refine integral_mono_ae hf_int hdom_int ((qLaw_ae_mem_Icc hl).mono fun y hy => ?_)
              dsimp only; rw [abs_mul, abs_mul, abs_of_pos (mehlerKernel_pos_Icc hl (hr0 j) (hr1 j) hxI hy)]
              refine mul_le_mul_of_nonneg_left ?_ (mehlerKernel_pos_Icc hl (hr0 j) (hr1 j) hxI hy).le
              calc |orthoQHermite lam m y| * |orthoQHermite lam n y|
                  ≤ (qHermiteConst lam * ((m : ℝ) + 1)) * (qHermiteConst lam * ((n : ℝ) + 1)) :=
                    mul_le_mul (orthoQHermite_abs_le hl m hy) (orthoQHermite_abs_le hl n hy) (abs_nonneg _) (by positivity)
                _ = qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1) := by ring
          _ = (∫ y, mehlerKernel lam (r j) x y ∂μ) * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1)) :=
              integral_mul_const _ _
          _ = qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1) := by
              have hunit : (∫ y, mehlerKernel lam (r j) x y ∂μ) = 1 := by
                simpa [orthoQHermite_zero] using orthoQHermite_mehler_eigen hl (hr0 j) (hr1 j) 0 hxI
              rw [hunit, one_mul]
      have hsum_maj : Summable (fun j : ℕ => poissonWeight τ (j + 1) * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1))) :=
        ((poissonWeight_summable τ).comp_injective Nat.succ_injective).mul_right _
      have hsum_abs : Summable (fun j : ℕ => |poissonWeight τ (j + 1) * cellProbAvg hl hJ₀ α
          (fun x => ∫ y, mehlerKernel lam (r j) x y * (orthoQHermite lam m y * orthoQHermite lam n y) ∂μ)|) :=
        hsum_maj.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_j
      have hsum_p : (∑' j : ℕ, poissonWeight τ (j + 1)) ≤ 1 := by
        have h0 := (poissonWeight_summable τ).tsum_eq_zero_add
        rw [poissonWeight_tsum] at h0
        have hp0 : 0 ≤ poissonWeight τ 0 := poissonWeight_nonneg hτ 0
        linarith
      calc |∑' j, _| ≤ ∑' j, |_| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hsum_abs.congr fun _ => (Real.norm_eq_abs _).symm)
        _ ≤ ∑' j, poissonWeight τ (j + 1) * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1)) :=
            Summable.tsum_le_tsum hterm_j hsum_abs hsum_maj
        _ = (∑' j, poissonWeight τ (j + 1)) * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1)) := tsum_mul_right
        _ ≤ 1 * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hsum_p (by positivity)
        _ = qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1) := one_mul _
    exact (abs_sub _ _).trans (by linarith)
  -- Fine quadrature bound `B` from `sum_wtPM_pos_mul_e_mul_e_sub_pmCellCoeff_le`:
  have hB_le : x ≤ qHermiteConst lam * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ *
      ((m : ℝ) + 1) ^ 5 * ((n : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ := by
    dsimp only [x]
    rw [← mul_sub, abs_mul, abs_of_pos hJ₀p]
    have h1 := sum_wtPM_pos_mul_e_mul_e_sub_pmCellCoeff_le hl hJ₀ hJ hτ hb α m n
    calc (J₀ : ℝ) * |_|
        ≤ (J₀ : ℝ) * (qHermiteConst lam * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ *
            ((m : ℝ) + 1) ^ 5 * ((n : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left h1 hJ₀p.le
      _ = _ := by field_simp [hJ₀p.ne']
  -- Interpolate `x ≤ A^(2/3) * B^(1/3)`!
  have hint := le_rpow_interp (abs_nonneg _) hA hB_le (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have h1m : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  rw [h1m] at hint
  let cA : ℝ := 2 * qHermiteConst lam ^ 2
  let cB : ℝ := qHermiteConst lam * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹
  have hcA : 0 ≤ cA := by dsimp only [cA]; positivity
  have hcB : 0 ≤ cB := by dsimp only [cB]; positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hA_eq : (cA * ((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (2 / 3 : ℝ) =
      cA ^ (2 / 3 : ℝ) * ((m : ℝ) + 1) ^ (2 / 3 : ℝ) * ((n : ℝ) + 1) ^ (2 / 3 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hcA (by positivity)]
  have hB_eq : (cB * ((m : ℝ) + 1) ^ 5 * ((n : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) =
      cB ^ (1 / 3 : ℝ) * ((m : ℝ) + 1) ^ (5 / 3 : ℝ) * ((n : ℝ) + 1) ^ (4 / 3 : ℝ) *
        (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hd, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hcB (by positivity), ← Real.rpow_natCast ((m : ℝ) + 1) 5,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((n : ℝ) + 1) 4,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hm_exp : ((m : ℝ) + 1) ^ (2 / 3 : ℝ) * ((m : ℝ) + 1) ^ (5 / 3 : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < (m : ℝ) + 1), ← Real.rpow_natCast ((m : ℝ) + 1) 3]
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  have hn_exp : ((n : ℝ) + 1) ^ (2 / 3 : ℝ) * ((n : ℝ) + 1) ^ (4 / 3 : ℝ) = ((n : ℝ) + 1) ^ 2 := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ) + 1), ← Real.rpow_natCast ((n : ℝ) + 1) 2]
    norm_num
  refine hint.trans ?_
  change (cA * ((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (2 / 3 : ℝ) *
      (cB * ((m : ℝ) + 1) ^ 5 * ((n : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) ≤
    cA ^ (2 / 3 : ℝ) * cB ^ (1 / 3 : ℝ) * ((m : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) ^ 2 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ)
  rw [hA_eq, hB_eq]
  calc cA ^ (2 / 3 : ℝ) * ((m : ℝ) + 1) ^ (2 / 3 : ℝ) * ((n : ℝ) + 1) ^ (2 / 3 : ℝ) *
        (cB ^ (1 / 3 : ℝ) * ((m : ℝ) + 1) ^ (5 / 3 : ℝ) * ((n : ℝ) + 1) ^ (4 / 3 : ℝ) *
          (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ))
      = (cA ^ (2 / 3 : ℝ) * cB ^ (1 / 3 : ℝ)) *
          (((m : ℝ) + 1) ^ (2 / 3 : ℝ) * ((m : ℝ) + 1) ^ (5 / 3 : ℝ)) *
          (((n : ℝ) + 1) ^ (2 / 3 : ℝ) * ((n : ℝ) + 1) ^ (4 / 3 : ℝ)) *
          (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) := by ring
    _ ≤ (cA ^ (2 / 3 : ℝ) * cB ^ (1 / 3 : ℝ)) * ((m : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) ^ 2 *
          (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) := by
        rw [hn_exp]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm_exp (by positivity)) (by positivity)) (by positivity)
    _ = _ := by ring

/-- 1D evaluation of `f : ℕ → ℂ` at `x ∈ [-a, a]` in the `q`-Hermite basis. -/
def hs1Eval (lam : ℝ) (f : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, f n * ((orthoQHermite lam n x : ℝ) : ℂ)

/-- 2D evaluation of `F : ℕ → ℕ → ℂ` at `(x, y) ∈ [-a, a]²` in the `q`-Hermite basis. -/
def hs2Eval (lam : ℝ) (F : ℕ → ℕ → ℂ) (x y : ℝ) : ℂ :=
  ∑' p : ℕ × ℕ, F p.1 p.2 * ((orthoQHermite lam p.1 x : ℝ) : ℂ) * ((orthoQHermite lam p.2 y : ℝ) : ℂ)

theorem hs2_weighted_l1_le {s d₁ d₂ : ℕ} (hd₁ : d₁ + 1 ≤ s) (hd₂ : d₂ + 1 ≤ s)
    {F : ℕ → ℕ → ℂ} (hF : IsHs2 s F) :
    Summable (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ d₁ * ((p.2 : ℝ) + 1) ^ d₂ * ‖F p.1 p.2‖) ∧
    (∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ d₁ * ((p.2 : ℝ) + 1) ^ d₂ * ‖F p.1 p.2‖) ≤ 2 * hs2Norm s F := by
  let a (p : ℕ × ℕ) : ℝ := (((p.1 : ℝ) + 1) ^ (s - d₁))⁻¹ * (((p.2 : ℝ) + 1) ^ (s - d₂))⁻¹
  let b (p : ℕ × ℕ) : ℝ := ((p.1 : ℝ) + 1) ^ s * ((p.2 : ℝ) + 1) ^ s * ‖F p.1 p.2‖
  have ha_sq : Summable (fun p : ℕ × ℕ => a p ^ 2) ∧ (∑' p : ℕ × ℕ, a p ^ 2) ≤ 4 := by
    have h1 : ∀ k : ℕ, 1 ≤ k → Summable (fun n : ℕ => ((((n : ℝ) + 1) ^ k)⁻¹) ^ 2) ∧
        (∑' n : ℕ, ((((n : ℝ) + 1) ^ k)⁻¹) ^ 2) ≤ 2 := fun k hk => by
      have hle : ∀ n : ℕ, ((((n : ℝ) + 1) ^ k)⁻¹) ^ 2 ≤ (((n : ℝ) + 1) ^ 2)⁻¹ := fun n => by
        rw [inv_pow, ← pow_mul]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega))
      have hs1 := tsum_inv_succ_sq_le_two.1.of_nonneg_of_le (fun _ => sq_nonneg _) hle
      exact ⟨hs1, (hs1.tsum_le_tsum hle tsum_inv_succ_sq_le_two.1).trans tsum_inv_succ_sq_le_two.2⟩
    have hA := h1 (s - d₁) (by omega)
    have hB := h1 (s - d₂) (by omega)
    have hprod := hA.1.mul_of_nonneg hB.1 (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    refine ⟨hprod.congr fun p => by dsimp only [a]; rw [mul_pow], ?_⟩
    have heq : (∑' p : ℕ × ℕ, a p ^ 2) =
        (∑' m : ℕ, ((((m : ℝ) + 1) ^ (s - d₁))⁻¹) ^ 2) * (∑' n : ℕ, ((((n : ℝ) + 1) ^ (s - d₂))⁻¹) ^ 2) := by
      rw [tsum_mul_tsum_of_summable_norm hA.1.norm hB.1.norm]
      exact tsum_congr fun p => by dsimp only [a]; rw [mul_pow]
    rw [heq]
    have hnnA : 0 ≤ ∑' m : ℕ, ((((m : ℝ) + 1) ^ (s - d₁))⁻¹) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
    have hnnB : 0 ≤ ∑' n : ℕ, ((((n : ℝ) + 1) ^ (s - d₂))⁻¹) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
    nlinarith [hA.2, hB.2, hnnA, hnnB]
  have hb_sq : Summable (fun p : ℕ × ℕ => b p ^ 2) ∧ (∑' p : ℕ × ℕ, b p ^ 2) = hs2NormSq s F := by
    have hrew : (fun p : ℕ × ℕ => b p ^ 2) =
        fun p => ((p.1 : ℝ) + 1) ^ (2 * s) * ((p.2 : ℝ) + 1) ^ (2 * s) * ‖F p.1 p.2‖ ^ 2 := by
      funext p; dsimp only [b]; rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm s 2]
    rw [hrew]; exact ⟨hF, rfl⟩
  have hcs := tsum_mul_le_sqrt_mul_sqrt_any (fun _ => by dsimp only [a]; positivity) (fun _ => by dsimp only [b]; positivity)
    ha_sq.1 hb_sq.1
  have hrew : (fun p : ℕ × ℕ => a p * b p) =
      fun p => ((p.1 : ℝ) + 1) ^ d₁ * ((p.2 : ℝ) + 1) ^ d₂ * ‖F p.1 p.2‖ := by
    funext p; dsimp only [a, b]
    have h1 : (((p.1 : ℝ) + 1) ^ (s - d₁))⁻¹ * ((p.1 : ℝ) + 1) ^ s = ((p.1 : ℝ) + 1) ^ d₁ := by
      have hp : ((p.1 : ℝ) + 1) ^ s = ((p.1 : ℝ) + 1) ^ (s - d₁) * ((p.1 : ℝ) + 1) ^ d₁ := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hp, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have h2 : (((p.2 : ℝ) + 1) ^ (s - d₂))⁻¹ * ((p.2 : ℝ) + 1) ^ s = ((p.2 : ℝ) + 1) ^ d₂ := by
      have hp : ((p.2 : ℝ) + 1) ^ s = ((p.2 : ℝ) + 1) ^ (s - d₂) * ((p.2 : ℝ) + 1) ^ d₂ := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hp, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    calc _ = ((((p.1 : ℝ) + 1) ^ (s - d₁))⁻¹ * ((p.1 : ℝ) + 1) ^ s) *
              ((((p.2 : ℝ) + 1) ^ (s - d₂))⁻¹ * ((p.2 : ℝ) + 1) ^ s) * ‖F p.1 p.2‖ := by ring
      _ = _ := by rw [h1, h2]
  rw [hrew, hb_sq.2] at hcs
  refine ⟨hcs.1, hcs.2.trans ?_⟩
  have hsq4 : Real.sqrt (∑' p, a p ^ 2) ≤ 2 := by
    calc Real.sqrt (∑' p, a p ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt ha_sq.2
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact mul_le_mul_of_nonneg_right hsq4 (hs2Norm_nonneg s F)

/-- Fixed-`α` 1D weighted Poisson-Mehler transport operator (truncated to `m ≤ h`):
`(opM α f)(m) = ∑_a (J₀ * wtPM_pos(α, a)) * hs1Eval f (y_a) * e_m(y_a)` for `m ≤ h`, `0` otherwise. -/
def opM {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (τ b : ℝ) (h : ℕ)
    (α : Fin J₀) (f : ℕ → ℂ) (m : ℕ) : ℂ :=
  if m ≤ h then
    ∑ a : Fin J, (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) *
      hs1Eval lam f (newCellRep hl hJ a) * ((orthoQHermite lam m (newCellRep hl hJ a) : ℝ) : ℂ)
  else 0

/-- **Zero-`h`-Loss `Hs1 → Hs1` Bound on `opM` (for Part I `κ_coarse → κ_pt`):**
`hs1Norm s (opM α f) ≤ (C_M * (τ*b)^{-(s+2)} + C_Mf * (h+1)^{s+4} * d_fine^{1/3}) * hs1Norm s f`! -/
theorem opM_hs1_bound {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 3 ≤ s) :
    ∃ C_M C_Mf : ℝ, 0 < C_M ∧ 0 < C_Mf ∧
      ∀ {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
        1 ≤ τ → 0 < b → τ * b ≤ 1 → ∀ (h : ℕ) (α : Fin J₀) {f : ℕ → ℂ}, IsHs1 s f →
          IsHs1 s (opM hl hJ₀ hJ τ b h α f) ∧
          hs1Norm s (opM hl hJ₀ hJ τ b h α f) ≤
            (C_M * (τ * b) ^ (-(s + 2 : ℤ)) +
              C_Mf * ((h : ℝ) + 1) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ)) * hs1Norm s f := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  obtain ⟨Cp, hCp_pos, hpm⟩ := poissonMehler_pos_spectral_tsum_le (2 * s + 2)
  let C_int : ℝ := (2 * qHermiteConst lam ^ 2) ^ (2 / 3 : ℝ) *
    (qHermiteConst lam * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹) ^ (1 / 3 : ℝ)
  have hCint_pos : 0 < C_int := by dsimp only [C_int]; positivity
  refine ⟨hs1AlgConst lam s * qHermiteConst lam * Real.sqrt Cp, Real.sqrt 2 * C_int,
    by have := hs1AlgConst_pos hl s; positivity, by positivity,
    fun {J₀ J} hJ₀ hJ {τ b} hτ hb hθ1 h α {f} hf => ?_⟩
  have hτ0 : 0 ≤ τ := by linarith
  have hθ_pos : 0 < τ * b := mul_pos (by linarith) hb
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  obtain ⟨hpm_sum, hpm_le, _, _⟩ := hpm hτ hb hθ1
  -- Support of `opM` is finite (`≤ h`), so `IsHs1 s (opM ...)` is automatic!
  have hfin_supp : ∀ m : ℕ, m ∉ Finset.range (h + 1) → opM hl hJ₀ hJ τ b h α f m = 0 := fun m hm => by
    unfold opM; rw [if_neg (by simp [Finset.mem_range] at hm; omega)]
  have hop_is : IsHs1 s (opM hl hJ₀ hJ τ b h α f) :=
    summable_of_ne_finset_zero (s := Finset.range (h + 1)) fun m hm => by rw [hfin_supp m hm]; simp
  refine ⟨hop_is, ?_⟩
  -- Split `opM f = opM_pm f + opM_err f` on `m ≤ h`!
  let c (k : ℕ) : ℂ := (((poissonMehlerEigen τ b k - Real.exp (-τ)) * cellProbAvg hl hJ₀ α (orthoQHermite lam k) : ℝ) : ℂ)
  have hc_hs1 : IsHs1 s c ∧ hs1Norm s c ≤ qHermiteConst lam * Real.sqrt Cp * (τ * b) ^ (-(s + 2 : ℤ)) := by
    have hpm_abs_le1 : ∀ k : ℕ, |poissonMehlerEigen τ b k - Real.exp (-τ)| ≤ 1 := fun k => by
      have hexp_le : ∀ j : ℕ, Real.exp (-(j : ℝ) * b * (k : ℝ)) ≤ 1 := fun j =>
        Real.exp_le_one_iff.mpr (by
          have h0 : 0 ≤ (j : ℝ) * b * (k : ℝ) :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg j) hb.le) (Nat.cast_nonneg k)
          linarith)
      have hsk : Summable (fun j : ℕ => poissonWeight τ j * Real.exp (-(j : ℝ) * b * (k : ℝ))) :=
        (poissonWeight_summable τ).of_nonneg_of_le
          (fun j => mul_nonneg (poissonWeight_nonneg hτ0 j) (Real.exp_pos _).le)
          (fun j => mul_le_of_le_one_right (poissonWeight_nonneg hτ0 j) (hexp_le j))
      have h0 : Real.exp (-τ) ≤ poissonMehlerEigen τ b k := by
        unfold poissonMehlerEigen
        have hle := hsk.le_tsum 0 fun j _ => mul_nonneg (poissonWeight_nonneg hτ0 j) (Real.exp_pos _).le
        simpa [poissonWeight] using hle
      have h1 : poissonMehlerEigen τ b k ≤ 1 := by
        unfold poissonMehlerEigen
        calc _ ≤ ∑' j : ℕ, poissonWeight τ j :=
              hsk.tsum_le_tsum (fun j => mul_le_of_le_one_right (poissonWeight_nonneg hτ0 j) (hexp_le j))
                (poissonWeight_summable τ)
          _ = 1 := poissonWeight_tsum τ
      rw [abs_of_nonneg (by linarith)]; linarith [Real.exp_pos (-τ)]
    have hpt : ∀ k : ℕ, ((k : ℝ) + 1) ^ (2 * s) * ‖c k‖ ^ 2 ≤
        qHermiteConst lam ^ 2 * (((k : ℝ) + 1) ^ (2 * s + 2) * |poissonMehlerEigen τ b k - Real.exp (-τ)|) := fun k => by
      dsimp only [c]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow]
      have havg : |cellProbAvg hl hJ₀ α (orthoQHermite lam k)| ≤ qHermiteConst lam * ((k : ℝ) + 1) :=
        cellProbAvg_abs_le hl hJ₀ α (by positivity) (orthoQHermite_continuous lam k).aestronglyMeasurable
          fun x hx => orthoQHermite_abs_le hl k (coarseCellSet_subset_Icc hl hJ₀ α hx)
      have hsq1 : |poissonMehlerEigen τ b k - Real.exp (-τ)| ^ 2 ≤ |poissonMehlerEigen τ b k - Real.exp (-τ)| := by
        nlinarith [abs_nonneg (poissonMehlerEigen τ b k - Real.exp (-τ)), hpm_abs_le1 k]
      calc ((k : ℝ) + 1) ^ (2 * s) * (|poissonMehlerEigen τ b k - Real.exp (-τ)| ^ 2 * |cellProbAvg hl hJ₀ α (orthoQHermite lam k)| ^ 2)
          ≤ ((k : ℝ) + 1) ^ (2 * s) * (|poissonMehlerEigen τ b k - Real.exp (-τ)| * (qHermiteConst lam * ((k : ℝ) + 1)) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hsq1 (pow_le_pow_left₀ (abs_nonneg _) havg 2) (sq_nonneg _) (abs_nonneg _)) (by positivity)
        _ = qHermiteConst lam ^ 2 * (((k : ℝ) + 1) ^ (2 * s + 2) * |poissonMehlerEigen τ b k - Real.exp (-τ)|) := by
            rw [mul_pow, pow_add]; ring
    have hsc : IsHs1 s c := (hpm_sum.mul_left (qHermiteConst lam ^ 2)).of_nonneg_of_le (fun _ => by positivity) hpt
    refine ⟨hsc, ?_⟩
    have hsq : hs1NormSq s c ≤ (qHermiteConst lam * Real.sqrt Cp * (τ * b) ^ (-(s + 2 : ℤ))) ^ 2 := by
      have h1 := (hsc.tsum_le_tsum hpt (hpm_sum.mul_left (qHermiteConst lam ^ 2))).trans_eq tsum_mul_left
      have hθ_mono : (τ * b) ^ (-(((2 * s + 2 : ℕ) : ℤ) + 1)) ≤ (τ * b) ^ (-(2 * (s + 2) : ℤ)) := by
        rw [show -(((2 * s + 2 : ℕ) : ℤ) + 1) = -((2 * s + 3 : ℕ) : ℤ) by omega,
          show -(2 * (s + 2) : ℤ) = -((2 * s + 4 : ℕ) : ℤ) by omega,
          _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
        exact pow_le_pow_right₀ ((one_le_inv₀ hθ_pos).mpr hθ1) (by omega)
      calc hs1NormSq s c ≤ qHermiteConst lam ^ 2 * (Cp * (τ * b) ^ (-(((2 * s + 2 : ℕ) : ℤ) + 1))) :=
            h1.trans (mul_le_mul_of_nonneg_left hpm_le (by positivity))
        _ ≤ qHermiteConst lam ^ 2 * (Cp * (τ * b) ^ (-(2 * (s + 2) : ℤ))) := by gcongr
        _ = (qHermiteConst lam * Real.sqrt Cp * (τ * b) ^ (-(s + 2 : ℤ))) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hCp_pos.le, ← zpow_natCast ((τ * b) ^ (-(s + 2 : ℤ))) 2,
              ← _root_.zpow_mul, mul_assoc]
            congr 2; congr 1; push_cast; ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (by positivity) (zpow_nonneg hθ_pos.le _)))
  -- Tensor `G(k, n) = c k * f n` lies in `IsHs2 s`, so `qHermDiag hl G` lies in `IsHs1 s`!
  let G (k n : ℕ) : ℂ := c k * f n
  have hG_hs2 : IsHs2 s G ∧ hs2Norm s G = hs1Norm s c * hs1Norm s f := by
    have hprod := hc_hs1.1.mul_of_nonneg hf (fun _ => by positivity) (fun _ => by positivity)
    refine ⟨hprod.congr fun p => by dsimp only [G]; rw [norm_mul, mul_pow]; ring, ?_⟩
    unfold hs2Norm hs2NormSq hs1Norm hs1NormSq
    rw [← Real.sqrt_mul (tsum_nonneg fun _ => by positivity),
      tsum_mul_tsum_of_summable_norm hc_hs1.1.norm hf.norm]
    congr 1; exact tsum_congr fun p => by dsimp only [G]; rw [norm_mul, mul_pow]; ring
  have hdiag := hs1_diag_bound hl hs hG_hs2.1
  let v₁ (m : ℕ) : ℂ := if m ≤ h then qHermDiag hl G m else 0
  let v₂ (m : ℕ) : ℂ := opM hl hJ₀ hJ τ b h α f m - v₁ m
  have hv₁_hs1 : IsHs1 s v₁ ∧ hs1Norm s v₁ ≤ hs1AlgConst lam s * qHermiteConst lam * Real.sqrt Cp * (τ * b) ^ (-(s + 2 : ℤ)) * hs1Norm s f := by
    have his : IsHs1 s v₁ := hdiag.1.of_nonneg_of_le (fun _ => by positivity) fun m => by
      dsimp only [v₁]; split_ifs
      · exact le_rfl
      · simp; positivity
    have hle : hs1Norm s v₁ ≤ hs1Norm s (qHermDiag hl G) := Real.sqrt_le_sqrt (his.tsum_le_tsum (fun m => by
      dsimp only [v₁]; split_ifs
      · exact le_rfl
      · simp; positivity) hdiag.1)
    refine ⟨his, hle.trans (hdiag.2.trans ?_)⟩
    rw [hG_hs2.2]
    calc hs1AlgConst lam s * (hs1Norm s c * hs1Norm s f)
        ≤ hs1AlgConst lam s * ((qHermiteConst lam * Real.sqrt Cp * (τ * b) ^ (-(s + 2 : ℤ))) * hs1Norm s f) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_hs1.2 (hs1Norm_nonneg s f)) (hs1AlgConst_pos hl s).le
      _ = _ := by ring
  -- Identify `v₁ m = ∑'_n f n * (J₀ * pmCellCoeff α m n)` for `m ≤ h`!
  have hv₁_eq : ∀ m : ℕ, m ≤ h → v₁ m = ∑' n : ℕ, f n * (((J₀ : ℝ) * pmCellCoeff hl hJ₀ τ b α m n : ℝ) : ℂ) := fun m hm => by
    dsimp only [v₁]; rw [if_pos hm]; unfold qHermDiag
    have hsum_G : Summable (fun p : ℕ × ℕ => G p.1 p.2 * ((tripleQH hl p.1 p.2 m : ℝ) : ℂ)) := by
      have h1 := hs2_weighted_l1_le (d₁ := 0) (d₂ := 0) (by omega) (by omega) hG_hs2.1
      refine Summable.of_norm_bounded (h1.1.mul_left (qHermiteConst lam * ((m : ℝ) + 1))) fun p => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have htq : |tripleQH hl p.1 p.2 m| ≤ qHermiteConst lam * ((m : ℝ) + 1) := by
        rw [tripleQH_comm23, tripleQH_comm12]; exact tripleQH_abs_le hl m p.1 p.2
      calc ‖G p.1 p.2‖ * |tripleQH hl p.1 p.2 m| ≤ ‖G p.1 p.2‖ * (qHermiteConst lam * ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left htq (norm_nonneg _)
        _ = (qHermiteConst lam * ((m : ℝ) + 1)) * (((p.1 : ℝ) + 1) ^ 0 * ((p.2 : ℝ) + 1) ^ 0 * ‖G p.1 p.2‖) := by simp; ring
    let sw2 : ℕ × ℕ ≃ ℕ × ℕ :=
      { toFun := fun q => (q.2, q.1), invFun := fun q => (q.2, q.1),
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl }
    have hsum_G' : Summable (fun q : ℕ × ℕ => G q.2 q.1 * ((tripleQH hl q.2 q.1 m : ℝ) : ℂ)) := by
      simpa only [Function.comp_apply] using
        hsum_G.comp_injective (i := fun q : ℕ × ℕ => (q.2, q.1))
          (fun a b h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    rw [← Equiv.tsum_eq sw2 (fun p : ℕ × ℕ => G p.1 p.2 * ((tripleQH hl p.1 p.2 m : ℝ) : ℂ))]
    change (∑' q : ℕ × ℕ, G q.2 q.1 * ((tripleQH hl q.2 q.1 m : ℝ) : ℂ)) = _
    rw [hsum_G'.tsum_prod]
    refine tsum_congr fun n => ?_
    have hfin_k : (∑' k : ℕ, G k n * ((tripleQH hl k n m : ℝ) : ℂ)) =
        ∑ k ∈ Finset.range (m + n + 1), G k n * ((tripleQH hl k n m : ℝ) : ℂ) := by
      refine tsum_eq_sum fun k hk => ?_
      have hlt : m + n < k := by simpa [Finset.mem_range] using hk
      have hz : tripleQH hl k n m = 0 := by
        rw [tripleQH_comm12, tripleQH_comm23, tripleQH_comm12]
        exact tripleQH_zero_of_gt hl (by omega)
      rw [hz, Complex.ofReal_zero, mul_zero]
    rw [hfin_k]; unfold pmCellCoeff; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [G, c]; rw [tripleQH_comm12 hl k n m, tripleQH_comm23 hl n k m, tripleQH_comm12 hl n m k]
    have hJ₀c : ((J₀ : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr hJ₀.ne'
    push_cast; field_simp [hJ₀c]
  -- Bound `‖v₂ m‖` for `m ≤ h` using `sum_wtPM_pos_mul_e_mul_e_sub_pmCellCoeff_interp` + `hs1_weighted_l1_le`!
  have hv₂_pt : ∀ m : ℕ, m ≤ h →
      ‖v₂ m‖ ≤ Real.sqrt 2 * C_int * ((m : ℝ) + 1) ^ 3 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) * hs1Norm s f := fun m hm => by
    dsimp only [v₂]; rw [hv₁_eq m hm]; unfold opM; rw [if_pos hm]
    have hlhs : (∑ a : Fin J, (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) *
          hs1Eval lam f (newCellRep hl hJ a) * ((orthoQHermite lam m (newCellRep hl hJ a) : ℝ) : ℂ)) =
        ∑' n : ℕ, f n * (((J₀ : ℝ) * ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
          orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam n (newCellRep hl hJ a) : ℝ) : ℂ) := by
      have hsum_a : ∀ a : Fin J, Summable (fun n : ℕ => (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) *
          (f n * ((orthoQHermite lam n (newCellRep hl hJ a) : ℝ) : ℂ)) *
          ((orthoQHermite lam m (newCellRep hl hJ a) : ℝ) : ℂ)) := fun a =>
        ((hs1_eval_abs_le hl (by omega) hf (newCellRep_mem hl hJ a)).1.mul_left
          ((((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ))).mul_right
          ((orthoQHermite lam m (newCellRep hl hJ a) : ℝ) : ℂ)
      have h1 : ∀ a : Fin J, (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) *
            hs1Eval lam f (newCellRep hl hJ a) * ((orthoQHermite lam m (newCellRep hl hJ a) : ℝ) : ℂ) =
          ∑' n : ℕ, (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) *
            (f n * ((orthoQHermite lam n (newCellRep hl hJ a) : ℝ) : ℂ)) *
            ((orthoQHermite lam m (newCellRep hl hJ a) : ℝ) : ℂ) := fun a => by
        unfold hs1Eval; rw [← tsum_mul_left, ← tsum_mul_right]
      simp_rw [h1]; rw [← Summable.tsum_finsetSum fun a _ => hsum_a a]
      refine tsum_congr fun n => ?_; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hlhs]
    have hfl1 := hs1_weighted_l1_le (k := 2) (by omega) hf
    have hsum1 : Summable (fun n : ℕ => f n * (((J₀ : ℝ) * ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
        orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam n (newCellRep hl hJ a) : ℝ) : ℂ)) := by
      refine Summable.of_norm_bounded (hfl1.1.mul_left (qHermiteConst lam ^ 2 * ((m : ℝ) + 1))) fun n => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hJ₀p]
      have hsum_a : |∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) * orthoQHermite lam m (newCellRep hl hJ a) *
            orthoQHermite lam n (newCellRep hl hJ a)| ≤ (J₀ : ℝ)⁻¹ * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1)) := by
        calc |∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) * orthoQHermite lam m (newCellRep hl hJ a) *
              orthoQHermite lam n (newCellRep hl hJ a)|
            ≤ ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
                (qHermiteConst lam * ((m : ℝ) + 1)) * (qHermiteConst lam * ((n : ℝ) + 1)) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
              rw [abs_mul, abs_mul, abs_of_nonneg (wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb (α, a))]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (orthoQHermite_abs_le hl m (newCellRep_mem hl hJ a))
                (wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb (α, a)))
                (orthoQHermite_abs_le hl n (newCellRep_mem hl hJ a)) (abs_nonneg _)
                (mul_nonneg (wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb (α, a)) (by positivity))
          _ = (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a)) * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1)) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ (J₀ : ℝ)⁻¹ * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (wtPM_pos_sum_new_le hl hJ₀ hJ hτ0 hb α) (by positivity)
      have hn1 : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc ‖f n‖ * ((J₀ : ℝ) * |∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
              orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam n (newCellRep hl hJ a)|)
          ≤ ‖f n‖ * ((J₀ : ℝ) * ((J₀ : ℝ)⁻¹ * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_a hJ₀p.le) (norm_nonneg _)
        _ = qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * (((n : ℝ) + 1) * ‖f n‖) := by field_simp [hJ₀p.ne']
        _ ≤ qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 * ‖f n‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn1 (norm_nonneg _)) (by positivity)
    have hsum2 : Summable (fun n : ℕ => f n * (((J₀ : ℝ) * pmCellCoeff hl hJ₀ τ b α m n : ℝ) : ℂ)) := by
      have hdiff_sum : Summable (fun n : ℕ => f n * ((((J₀ : ℝ) * ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
          orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam n (newCellRep hl hJ a) -
          (J₀ : ℝ) * pmCellCoeff hl hJ₀ τ b α m n : ℝ) : ℂ))) := by
        refine Summable.of_norm_bounded (hfl1.1.mul_left (C_int * ((m : ℝ) + 1) ^ 3 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ))) fun n => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hi := sum_wtPM_pos_mul_e_mul_e_sub_pmCellCoeff_interp hl hJ₀ hJ hτ0 hb α m n
        calc ‖f n‖ * |(J₀ : ℝ) * ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
                orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam n (newCellRep hl hJ a) -
                (J₀ : ℝ) * pmCellCoeff hl hJ₀ τ b α m n|
            ≤ ‖f n‖ * (C_int * ((m : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) ^ 2 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_left hi (norm_nonneg _)
          _ = _ := by ring
      exact (hsum1.sub hdiff_sum).congr fun n => by push_cast; ring
    rw [← hsum1.tsum_sub hsum2]
    have hmaj : Summable (fun n : ℕ => (C_int * ((m : ℝ) + 1) ^ 3 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ)) *
        (((n : ℝ) + 1) ^ 2 * ‖f n‖)) := hfl1.1.mul_left (C_int * ((m : ℝ) + 1) ^ 3 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ))
    have hbd : ∀ n : ℕ, ‖f n * (((J₀ : ℝ) * ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
        orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam n (newCellRep hl hJ a) : ℝ) : ℂ) -
        f n * (((J₀ : ℝ) * pmCellCoeff hl hJ₀ τ b α m n : ℝ) : ℂ)‖ ≤
        (C_int * ((m : ℝ) + 1) ^ 3 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ)) * (((n : ℝ) + 1) ^ 2 * ‖f n‖) := fun n => by
      rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hi := sum_wtPM_pos_mul_e_mul_e_sub_pmCellCoeff_interp hl hJ₀ hJ hτ0 hb α m n
      calc ‖f n‖ * |(J₀ : ℝ) * ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
              orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam n (newCellRep hl hJ a) -
              (J₀ : ℝ) * pmCellCoeff hl hJ₀ τ b α m n|
          ≤ ‖f n‖ * (C_int * ((m : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) ^ 2 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hi (norm_nonneg _)
        _ = _ := by ring
    have hts_norm : Summable (fun n : ℕ => ‖f n * (((J₀ : ℝ) * ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
        orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam n (newCellRep hl hJ a) : ℝ) : ℂ) -
        f n * (((J₀ : ℝ) * pmCellCoeff hl hJ₀ τ b α m n : ℝ) : ℂ)‖) :=
      hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hbd
    calc ‖∑' n : ℕ, (f n * (((J₀ : ℝ) * ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
            orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam n (newCellRep hl hJ a) : ℝ) : ℂ) -
            f n * (((J₀ : ℝ) * pmCellCoeff hl hJ₀ τ b α m n : ℝ) : ℂ))‖
        ≤ ∑' n : ℕ, ‖f n * (((J₀ : ℝ) * ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
            orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam n (newCellRep hl hJ a) : ℝ) : ℂ) -
            f n * (((J₀ : ℝ) * pmCellCoeff hl hJ₀ τ b α m n : ℝ) : ℂ)‖ := norm_tsum_le_tsum_norm hts_norm
      _ ≤ ∑' n : ℕ, (C_int * ((m : ℝ) + 1) ^ 3 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ)) * (((n : ℝ) + 1) ^ 2 * ‖f n‖) :=
          Summable.tsum_le_tsum hbd hts_norm hmaj
      _ = (C_int * ((m : ℝ) + 1) ^ 3 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ)) * ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * ‖f n‖ := tsum_mul_left
      _ ≤ (C_int * ((m : ℝ) + 1) ^ 3 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ)) * (Real.sqrt 2 * hs1Norm s f) :=
          mul_le_mul_of_nonneg_left hfl1.2 (by have := coarseMeshDiam_nonneg hl hJ; positivity)
      _ = _ := by ring
  have hv₂_hs1 : IsHs1 s v₂ ∧ hs1Norm s v₂ ≤ Real.sqrt 2 * C_int * ((h : ℝ) + 1) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) * hs1Norm s f := by
    have hv₂_zero : ∀ m : ℕ, m ∉ Finset.range (h + 1) → v₂ m = 0 := fun m hm => by
      dsimp only [v₂, v₁]; rw [hfin_supp m hm, if_neg (by simp [Finset.mem_range] at hm; omega), sub_zero]
    have his : IsHs1 s v₂ := summable_of_ne_finset_zero (s := Finset.range (h + 1)) fun m hm => by rw [hv₂_zero m hm]; simp
    refine ⟨his, ?_⟩
    have hsq : hs1NormSq s v₂ ≤ (Real.sqrt 2 * C_int * ((h : ℝ) + 1) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) * hs1Norm s f) ^ 2 := by
      unfold hs1NormSq
      rw [tsum_eq_sum (s := Finset.range (h + 1)) fun m hm => by rw [hv₂_zero m hm]; simp]
      calc ∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ (2 * s) * ‖v₂ m‖ ^ 2
          ≤ ∑ m ∈ Finset.range (h + 1), ((h : ℝ) + 1) ^ (2 * s) *
              (Real.sqrt 2 * C_int * ((h : ℝ) + 1) ^ 3 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) * hs1Norm s f) ^ 2 := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmh : m ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            have hmle : ((m : ℝ) + 1) ≤ (h : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmh
            have hpt := (hv₂_pt m hmh).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmle 3) (by positivity))
                (Real.rpow_nonneg (coarseMeshDiam_nonneg hl hJ) _)) (hs1Norm_nonneg s f))
            exact mul_le_mul (pow_le_pow_left₀ (by positivity) hmle (2 * s))
              (pow_le_pow_left₀ (norm_nonneg _) hpt 2) (sq_nonneg _) (by positivity)
        _ = ((h : ℝ) + 1) * (((h : ℝ) + 1) ^ (2 * s) *
              (Real.sqrt 2 * C_int * ((h : ℝ) + 1) ^ 3 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) * hs1Norm s f) ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
        _ ≤ ((h : ℝ) + 1) ^ 2 * (((h : ℝ) + 1) ^ (2 * s) *
              (Real.sqrt 2 * C_int * ((h : ℝ) + 1) ^ 3 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) * hs1Norm s f) ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith [Nat.cast_nonneg (α := ℝ) h]
        _ = (Real.sqrt 2 * C_int * ((h : ℝ) + 1) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) * hs1Norm s f) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
              ← pow_mul, ← pow_mul, show (s + 4) * 2 = 2 + 2 * s + 6 by omega, pow_add, pow_add]; ring
    have hnn_v2 : 0 ≤ Real.sqrt 2 * C_int * ((h : ℝ) + 1) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) * hs1Norm s f :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hCint_pos.le)
        (pow_nonneg (by positivity) _)) (Real.rpow_nonneg (coarseMeshDiam_nonneg hl hJ) _)) (hs1Norm_nonneg s f)
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hnn_v2)
  -- Combine `opM = v₁ + v₂` via 1D triangle inequality!
  have htri : hs1Norm s (opM hl hJ₀ hJ τ b h α f) ≤ hs1Norm s v₁ + hs1Norm s v₂ := by
    have hsq : hs1NormSq s (opM hl hJ₀ hJ τ b h α f) ≤ (hs1Norm s v₁ + hs1Norm s v₂) ^ 2 := by
      have hcs := tsum_mul_le_sqrt_mul_sqrt_any
        (a := fun m : ℕ => ((m : ℝ) + 1) ^ s * ‖v₁ m‖) (b := fun m : ℕ => ((m : ℝ) + 1) ^ s * ‖v₂ m‖)
        (fun _ => by positivity) (fun _ => by positivity)
        (hv₁_hs1.1.congr fun m => by rw [mul_pow, ← pow_mul, mul_comm s 2])
        (hv₂_hs1.1.congr fun m => by rw [mul_pow, ← pow_mul, mul_comm s 2])
      have hpt : ∀ m : ℕ, ((m : ℝ) + 1) ^ (2 * s) * ‖opM hl hJ₀ hJ τ b h α f m‖ ^ 2 ≤
          ((m : ℝ) + 1) ^ (2 * s) * ‖v₁ m‖ ^ 2 +
          2 * ((((m : ℝ) + 1) ^ s * ‖v₁ m‖) * (((m : ℝ) + 1) ^ s * ‖v₂ m‖)) +
          ((m : ℝ) + 1) ^ (2 * s) * ‖v₂ m‖ ^ 2 := fun m => by
        have heq : opM hl hJ₀ hJ τ b h α f m = v₁ m + v₂ m := by dsimp only [v₂]; ring
        rw [heq]
        have hn := norm_add_le (v₁ m) (v₂ m)
        have hsqn := pow_le_pow_left₀ (norm_nonneg _) hn 2
        calc ((m : ℝ) + 1) ^ (2 * s) * ‖v₁ m + v₂ m‖ ^ 2
            ≤ ((m : ℝ) + 1) ^ (2 * s) * (‖v₁ m‖ + ‖v₂ m‖) ^ 2 := mul_le_mul_of_nonneg_left hsqn (by positivity)
          _ = _ := by rw [show 2 * s = s + s by omega, pow_add]; ring
      have hmaj := (hv₁_hs1.1.add (hcs.1.mul_left 2)).add hv₂_hs1.1
      have h1 := hop_is.tsum_le_tsum hpt hmaj
      rw [Summable.tsum_add (hv₁_hs1.1.add (hcs.1.mul_left 2)) hv₂_hs1.1,
        Summable.tsum_add hv₁_hs1.1 (hcs.1.mul_left 2), tsum_mul_left] at h1
      have hcs1 : Real.sqrt (∑' m : ℕ, (((m : ℝ) + 1) ^ s * ‖v₁ m‖) ^ 2) = hs1Norm s v₁ := by
        unfold hs1Norm hs1NormSq; congr 1; exact tsum_congr fun m => by rw [mul_pow, ← pow_mul, mul_comm s 2]
      have hcs2 : Real.sqrt (∑' m : ℕ, (((m : ℝ) + 1) ^ s * ‖v₂ m‖) ^ 2) = hs1Norm s v₂ := by
        unfold hs1Norm hs1NormSq; congr 1; exact tsum_congr fun m => by rw [mul_pow, ← pow_mul, mul_comm s 2]
      rw [hcs1, hcs2] at hcs
      have hsq1 : hs1NormSq s v₁ = hs1Norm s v₁ ^ 2 := (Real.sq_sqrt (hs1NormSq_nonneg s v₁)).symm
      have hsq2 : hs1NormSq s v₂ = hs1Norm s v₂ ^ 2 := (Real.sq_sqrt (hs1NormSq_nonneg s v₂)).symm
      calc hs1NormSq s (opM hl hJ₀ hJ τ b h α f)
          ≤ hs1NormSq s v₁ + 2 * (∑' m : ℕ, (((m : ℝ) + 1) ^ s * ‖v₁ m‖) * (((m : ℝ) + 1) ^ s * ‖v₂ m‖)) + hs1NormSq s v₂ := h1
        _ ≤ hs1NormSq s v₁ + 2 * (hs1Norm s v₁ * hs1Norm s v₂) + hs1NormSq s v₂ := by
            linarith [hcs.2]
        _ = (hs1Norm s v₁ + hs1Norm s v₂) ^ 2 := by rw [hsq1, hsq2]; ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg (hs1Norm_nonneg s v₁) (hs1Norm_nonneg s v₂)))
  calc hs1Norm s (opM hl hJ₀ hJ τ b h α f)
      ≤ hs1Norm s v₁ + hs1Norm s v₂ := htri
    _ ≤ hs1AlgConst lam s * qHermiteConst lam * Real.sqrt Cp * (τ * b) ^ (-(s + 2 : ℤ)) * hs1Norm s f +
        Real.sqrt 2 * C_int * ((h : ℝ) + 1) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) * hs1Norm s f :=
        add_le_add hv₁_hs1.2 hv₂_hs1.2
    _ = _ := by ring

/-- 2D→1D weighted Poisson-Mehler transport operator (truncated to `m ≤ h`):
`(opN F)(m) = ∑_α ∑_a wtPM_pos(α, a) * hs2Eval F (coarseCentroid α, newCellRep a) * e_m(newCellRep a)`. -/
def opN {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (τ b : ℝ) (h : ℕ)
    (F : ℕ → ℕ → ℂ) (m : ℕ) : ℂ :=
  if m ≤ h then
    ∑ α : Fin J₀, ∑ a : Fin J, ((wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) *
      hs2Eval lam F (coarseCentroid hl hJ₀ α) (newCellRep hl hJ a) *
      ((orthoQHermite lam m (newCellRep hl hJ a) : ℝ) : ℂ)
  else 0

/-- Interpolated centroid-vs-cell-average bound for `orthoQHermite` (`A^{1/2} B^{1/2}`):
exponent on `(p + 1)` is EXACTLY `2` (`≤ s - 1` for `3 ≤ s`!)! -/
theorem orthoQHermite_centroid_sub_cellProbAvg_interp {lam : ℝ} (hl : 0 < lam)
    {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀) (p : ℕ) :
    |orthoQHermite lam p (coarseCentroid hl hJ₀ α) - cellProbAvg hl hJ₀ α (orthoQHermite lam p)| ≤
      Real.sqrt (2 * qHermiteConst lam * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹) *
        ((p : ℝ) + 1) ^ 2 * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ) := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hd : 0 ≤ coarseMeshDiam hl hJ₀ := coarseMeshDiam_nonneg hl hJ₀
  let C_lip : ℝ := (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹
  have hClip : 0 < C_lip := by dsimp only [C_lip]; positivity
  -- Bound A: `≤ 2 * B_q * (p + 1)`
  have hA : |orthoQHermite lam p (coarseCentroid hl hJ₀ α) - cellProbAvg hl hJ₀ α (orthoQHermite lam p)| ≤
      2 * qHermiteConst lam * ((p : ℝ) + 1) := by
    have h1 := orthoQHermite_abs_le hl p (coarseCentroid_mem hl hJ₀ α)
    have h2 : |cellProbAvg hl hJ₀ α (orthoQHermite lam p)| ≤ qHermiteConst lam * ((p : ℝ) + 1) :=
      cellProbAvg_abs_le hl hJ₀ α (by positivity) (orthoQHermite_continuous lam p).aestronglyMeasurable
        fun x hx => orthoQHermite_abs_le hl p (coarseCellSet_subset_Icc hl hJ₀ α hx)
    exact (abs_sub _ _).trans (by linarith)
  -- Bound B: `≤ C_lip * (p + 1)^3 * d₀` via `orthoQHermite_lipschitz` + `abs_sub_coarseCentroid_le`!
  have hB_le : |orthoQHermite lam p (coarseCentroid hl hJ₀ α) - cellProbAvg hl hJ₀ α (orthoQHermite lam p)| ≤
      C_lip * ((p : ℝ) + 1) ^ 3 * coarseMeshDiam hl hJ₀ := by
    have hconst : orthoQHermite lam p (coarseCentroid hl hJ₀ α) =
        cellProbAvg hl hJ₀ α (fun _ => orthoQHermite lam p (coarseCentroid hl hJ₀ α)) := by
      unfold cellProbAvg
      rw [integral_mul_const, integral_coarseCellInd hl hJ₀ α]
      have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
      field_simp [hJ₀p.ne']
    have hsub : orthoQHermite lam p (coarseCentroid hl hJ₀ α) - cellProbAvg hl hJ₀ α (orthoQHermite lam p) =
        cellProbAvg hl hJ₀ α (fun x => orthoQHermite lam p (coarseCentroid hl hJ₀ α) - orthoQHermite lam p x) := by
      conv_lhs => rw [hconst]
      unfold cellProbAvg; rw [← mul_sub, ← integral_sub]
      · congr 1; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      · exact ((qLaw_integrable_of_continuousOn hl continuousOn_const).norm.mono'
          ((coarseCellInd_measurable hl hJ₀ α).mul measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [norm_mul, Real.norm_eq_abs]
            have hb := coarseCellInd_bounds hl hJ₀ α x
            have hc : |coarseCellInd hl hJ₀ α x| ≤ 1 := by rw [abs_of_nonneg hb.1]; exact hb.2
            exact mul_le_of_le_one_left (norm_nonneg _) hc)).congr (Eventually.of_forall fun x => rfl)
      · exact (qLaw_integrable_of_continuousOn hl (orthoQHermite_continuous lam p).continuousOn).norm.mono'
          ((coarseCellInd_measurable hl hJ₀ α).mul (orthoQHermite_continuous lam p).measurable).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [norm_mul, Real.norm_eq_abs]
            have hb := coarseCellInd_bounds hl hJ₀ α x
            have hc : |coarseCellInd hl hJ₀ α x| ≤ 1 := by rw [abs_of_nonneg hb.1]; exact hb.2
            exact mul_le_of_le_one_left (norm_nonneg _) hc)
    rw [hsub]
    refine cellProbAvg_abs_le hl hJ₀ α (by positivity)
      (continuous_const.sub (orthoQHermite_continuous lam p)).aestronglyMeasurable fun x hx => ?_
    have h1 := orthoQHermite_lipschitz hl p (coarseCentroid_mem hl hJ₀ α) (coarseCellSet_subset_Icc hl hJ₀ α hx)
    have h2 : |coarseCentroid hl hJ₀ α - x| ≤ coarseMeshDiam hl hJ₀ := by
      rw [abs_sub_comm]; exact abs_sub_coarseCentroid_le hl hJ₀ α hx
    calc |orthoQHermite lam p (coarseCentroid hl hJ₀ α) - orthoQHermite lam p x|
        ≤ ((p : ℝ) + 1) ^ 3 * C_lip * |coarseCentroid hl hJ₀ α - x| := h1
      _ ≤ ((p : ℝ) + 1) ^ 3 * C_lip * coarseMeshDiam hl hJ₀ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hint := le_rpow_interp (abs_nonneg _) hA hB_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have h1m : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1m] at hint
  refine hint.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hd,
    Real.mul_rpow hClip.le (by positivity), ← Real.rpow_natCast ((p : ℝ) + 1) 3,
    ← Real.rpow_mul (by positivity)]
  rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) hClip.le]
  calc (2 * qHermiteConst lam) ^ (1 / 2 : ℝ) * ((p : ℝ) + 1) ^ (1 / 2 : ℝ) *
        (C_lip ^ (1 / 2 : ℝ) * ((p : ℝ) + 1) ^ ((3 : ℝ) * (1 / 2 : ℝ)) * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ))
      = ((2 * qHermiteConst lam) ^ (1 / 2 : ℝ) * C_lip ^ (1 / 2 : ℝ)) *
          (((p : ℝ) + 1) ^ (1 / 2 : ℝ) * ((p : ℝ) + 1) ^ ((3 : ℝ) * (1 / 2 : ℝ))) *
          (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ) := by ring
    _ = _ := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < (p : ℝ) + 1), ← Real.rpow_natCast ((p : ℝ) + 1) 2]
        norm_num

/-- Interpolated coarse-cell inner-product error (`A^{1/2} B^{1/2}`):
exponent on `(p + 1)` is EXACTLY `2` (`≤ s - 1` for `3 ≤ s`!) and power of `d₀` is `d₀^1`! -/
theorem cellProbAvg_inner_sub_delta_interp {lam : ℝ} (hl : 0 < lam)
    {J₀ : ℕ} (hJ₀ : 0 < J₀) (k p : ℕ) :
    |(J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
        cellProbAvg hl hJ₀ α (orthoQHermite lam p)) - (if k = p then 1 else 0)| ≤
      Real.sqrt ((qHermiteConst lam ^ 2 + 1) * (1 / 2 : ℝ)) *
        (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ *
        ((k : ℝ) + 1) ^ 2 * ((p : ℝ) + 1) ^ 2 * coarseMeshDiam hl hJ₀ := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hd : 0 ≤ coarseMeshDiam hl hJ₀ := coarseMeshDiam_nonneg hl hJ₀
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  let C_lip : ℝ := (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹
  have hClip : 0 < C_lip := by dsimp only [C_lip]; positivity
  -- Bound A: `≤ (B_q^2 + 1) * (k + 1) * (p + 1)`
  have hA : |(J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
      cellProbAvg hl hJ₀ α (orthoQHermite lam p)) - (if k = p then 1 else 0)| ≤
      (qHermiteConst lam ^ 2 + 1) * ((k : ℝ) + 1) * ((p : ℝ) + 1) := by
    have hsum : |(J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
        cellProbAvg hl hJ₀ α (orthoQHermite lam p))| ≤ qHermiteConst lam ^ 2 * ((k : ℝ) + 1) * ((p : ℝ) + 1) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hJ₀p)]
      calc (J₀ : ℝ)⁻¹ * |∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
              cellProbAvg hl hJ₀ α (orthoQHermite lam p)|
          ≤ (J₀ : ℝ)⁻¹ * ∑ _α : Fin J₀, (qHermiteConst lam * ((k : ℝ) + 1)) * (qHermiteConst lam * ((p : ℝ) + 1)) := by
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)) (by positivity)
            rw [abs_mul]
            have hk := cellProbAvg_abs_le hl hJ₀ α (by positivity) (orthoQHermite_continuous lam k).aestronglyMeasurable
              fun x hx => orthoQHermite_abs_le hl k (coarseCellSet_subset_Icc hl hJ₀ α hx)
            have hp := cellProbAvg_abs_le hl hJ₀ α (by positivity) (orthoQHermite_continuous lam p).aestronglyMeasurable
              fun x hx => orthoQHermite_abs_le hl p (coarseCellSet_subset_Icc hl hJ₀ α hx)
            exact mul_le_mul hk hp (abs_nonneg _) (by positivity)
        _ = qHermiteConst lam ^ 2 * ((k : ℝ) + 1) * ((p : ℝ) + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hJ₀p.ne']
    have hdel : |(if k = p then (1 : ℝ) else 0)| ≤ ((k : ℝ) + 1) * ((p : ℝ) + 1) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hp1 : (1 : ℝ) ≤ (p : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p]
      split_ifs <;> [rw [abs_one]; rw [abs_zero]] <;> nlinarith
    exact (abs_sub _ _).trans (by nlinarith)
  -- Bound B: `cellProbAvg_inner_sub_delta_le`!
  have hB_le := cellProbAvg_inner_sub_delta_le hl hJ₀ k p
  have hint := le_rpow_interp (abs_nonneg _) hA hB_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have h1m : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1m] at hint
  refine hint.trans_eq ?_
  change ((qHermiteConst lam ^ 2 + 1) * ((k : ℝ) + 1) * ((p : ℝ) + 1)) ^ (1 / 2 : ℝ) *
      ((1 / 2 : ℝ) * (((k : ℝ) + 1) ^ 3 * ((p : ℝ) + 1) ^ 3) * C_lip ^ 2 * coarseMeshDiam hl hJ₀ ^ 2) ^ (1 / 2 : ℝ) =
    Real.sqrt ((qHermiteConst lam ^ 2 + 1) * (1 / 2 : ℝ)) * C_lip * ((k : ℝ) + 1) ^ 2 * ((p : ℝ) + 1) ^ 2 * coarseMeshDiam hl hJ₀
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (sq_nonneg _), Real.mul_rpow (by positivity) (sq_nonneg _),
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast ((k : ℝ) + 1) 3, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast ((p : ℝ) + 1) 3, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast C_lip 2, ← Real.rpow_mul hClip.le,
    ← Real.rpow_natCast (coarseMeshDiam hl hJ₀) 2, ← Real.rpow_mul hd,
    Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by norm_num)]
  have hc2 : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  rw [hc2, Real.rpow_one, Real.rpow_one]
  calc ((qHermiteConst lam ^ 2 + 1) ^ (1 / 2 : ℝ) * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) * ((p : ℝ) + 1) ^ (1 / 2 : ℝ)) *
        ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (((k : ℝ) + 1) ^ ((3 : ℝ) * (1 / 2 : ℝ)) * ((p : ℝ) + 1) ^ ((3 : ℝ) * (1 / 2 : ℝ))) *
          C_lip * coarseMeshDiam hl hJ₀)
      = ((qHermiteConst lam ^ 2 + 1) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) * C_lip *
          (((k : ℝ) + 1) ^ (1 / 2 : ℝ) * ((k : ℝ) + 1) ^ ((3 : ℝ) * (1 / 2 : ℝ))) *
          (((p : ℝ) + 1) ^ (1 / 2 : ℝ) * ((p : ℝ) + 1) ^ ((3 : ℝ) * (1 / 2 : ℝ))) *
          coarseMeshDiam hl hJ₀ := by ring
    _ = _ := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < (k : ℝ) + 1), ← Real.rpow_natCast ((k : ℝ) + 1) 2,
          ← Real.rpow_add (by positivity : (0 : ℝ) < (p : ℝ) + 1), ← Real.rpow_natCast ((p : ℝ) + 1) 2]
        norm_num

set_option maxHeartbeats 2000000 in
/-- **Uniform-in-`(θ, h, J₀, J)` `Hs2 → Hs1` Bound on `opN` (for Part II `κ_pt` Main Term):**
`hs1Norm s (opN F) ≤ (hs1AlgConst lam s + C_N1 * θ^{-(s+2)} * d₀^{1/2} + C_N2 * θ^{-(s+3)} * d₀ + C_Nf * (h+1)^{s+4} * d_fine^{1/3}) * hs2Norm s F`!
Notice the leading constant `hs1AlgConst lam s` has **ZERO `θ⁻¹` and ZERO `h`**! -/
theorem opN_hs2_bound {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 3 ≤ s) :
    ∃ C_N1 C_N2 C_Nf : ℝ, 0 < C_N1 ∧ 0 < C_N2 ∧ 0 < C_Nf ∧
      ∀ {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
        1 ≤ τ → 0 < b → τ * b ≤ 1 → ∀ (h : ℕ) {F : ℕ → ℕ → ℂ}, IsHs2 s F →
          IsHs1 s (opN hl hJ₀ hJ τ b h F) ∧
          hs1Norm s (opN hl hJ₀ hJ τ b h F) ≤
            (hs1AlgConst lam s +
              C_N1 * (τ * b) ^ (-(s + 2 : ℤ)) * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ) +
              C_N2 * (τ * b) ^ (-(s + 3 : ℤ)) * coarseMeshDiam hl hJ₀ +
              C_Nf * ((h : ℝ) + 1) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ)) * hs2Norm s F := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let C_lip : ℝ := (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹
  have hClip : 0 < C_lip := by dsimp only [C_lip]; positivity
  obtain ⟨Cp2, hCp2_pos, hpm2⟩ := poissonMehler_pos_spectral_tsum_le (2 * s + 2)
  obtain ⟨Cp4, hCp4_pos, hpm4⟩ := poissonMehler_pos_spectral_tsum_le (2 * s + 4)
  let C_c1 : ℝ := Real.sqrt (2 * qHermiteConst lam * C_lip) * qHermiteConst lam
  let C_c2 : ℝ := Real.sqrt ((qHermiteConst lam ^ 2 + 1) * (1 / 2 : ℝ)) * C_lip
  let C_int : ℝ := (2 * qHermiteConst lam ^ 2) ^ (2 / 3 : ℝ) * (qHermiteConst lam * C_lip) ^ (1 / 3 : ℝ)
  have hCc1 : 0 < C_c1 := by dsimp only [C_c1]; positivity
  have hCc2 : 0 < C_c2 := by dsimp only [C_c2]; positivity
  have hCint : 0 < C_int := by dsimp only [C_int]; positivity
  refine ⟨hs1AlgConst lam s * Real.sqrt 2 * C_c1 * Real.sqrt Cp2,
    hs1AlgConst lam s * Real.sqrt 2 * C_c2 * Real.sqrt Cp4,
    2 * qHermiteConst lam * C_int,
    by have := hs1AlgConst_pos hl s; positivity,
    by have := hs1AlgConst_pos hl s; positivity,
    by positivity,
    fun {J₀ J} hJ₀ hJ {τ b} hτ hb hθ1 h {F} hF => ?_⟩
  have hτ0 : 0 ≤ τ := by linarith
  have hθ_pos : 0 < τ * b := mul_pos (by linarith) hb
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  obtain ⟨hpm2_sum, hpm2_le, _, _⟩ := hpm2 hτ hb hθ1
  obtain ⟨hpm4_sum, hpm4_le, _, _⟩ := hpm4 hτ hb hθ1
  have hpm_abs_le1 : ∀ k : ℕ, |poissonMehlerEigen τ b k - Real.exp (-τ)| ≤ 1 := fun k => by
    have hexp_le : ∀ j : ℕ, Real.exp (-(j : ℝ) * b * (k : ℝ)) ≤ 1 := fun j =>
      Real.exp_le_one_iff.mpr (by
        have h0 : 0 ≤ (j : ℝ) * b * (k : ℝ) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg j) hb.le) (Nat.cast_nonneg k)
        linarith)
    have hsk : Summable (fun j : ℕ => poissonWeight τ j * Real.exp (-(j : ℝ) * b * (k : ℝ))) :=
      (poissonWeight_summable τ).of_nonneg_of_le
        (fun j => mul_nonneg (poissonWeight_nonneg hτ0 j) (Real.exp_pos _).le)
        (fun j => mul_le_of_le_one_right (poissonWeight_nonneg hτ0 j) (hexp_le j))
    have h0 : Real.exp (-τ) ≤ poissonMehlerEigen τ b k := by
      unfold poissonMehlerEigen
      simpa [poissonWeight] using hsk.le_tsum 0 fun j _ => mul_nonneg (poissonWeight_nonneg hτ0 j) (Real.exp_pos _).le
    have h1 : poissonMehlerEigen τ b k ≤ 1 := by
      unfold poissonMehlerEigen
      calc _ ≤ ∑' j : ℕ, poissonWeight τ j :=
            hsk.tsum_le_tsum (fun j => mul_le_of_le_one_right (poissonWeight_nonneg hτ0 j) (hexp_le j))
              (poissonWeight_summable τ)
        _ = 1 := poissonWeight_tsum τ
    rw [abs_of_nonneg (by linarith)]; linarith [Real.exp_pos (-τ)]
  have hfin_supp : ∀ m : ℕ, m ∉ Finset.range (h + 1) → opN hl hJ₀ hJ τ b h F m = 0 := fun m hm => by
    unfold opN; rw [if_neg (by simp [Finset.mem_range] at hm; omega)]
  have hop_is : IsHs1 s (opN hl hJ₀ hJ τ b h F) :=
    summable_of_ne_finset_zero (s := Finset.range (h + 1)) fun m hm => by rw [hfin_supp m hm]; simp
  refine ⟨hop_is, ?_⟩
  -- Helper: 1D `Hs1` triangle inequality for 2 summands
  have hs1_tri : ∀ {u v : ℕ → ℂ}, IsHs1 s u → IsHs1 s v →
      IsHs1 s (fun m => u m + v m) ∧ hs1Norm s (fun m => u m + v m) ≤ hs1Norm s u + hs1Norm s v := fun {u v} hu hv => by
    have hcs := tsum_mul_le_sqrt_mul_sqrt_any
      (a := fun m : ℕ => ((m : ℝ) + 1) ^ s * ‖u m‖) (b := fun m : ℕ => ((m : ℝ) + 1) ^ s * ‖v m‖)
      (fun _ => by positivity) (fun _ => by positivity)
      (hu.congr fun m => by rw [mul_pow, ← pow_mul, mul_comm s 2])
      (hv.congr fun m => by rw [mul_pow, ← pow_mul, mul_comm s 2])
    have hpt : ∀ m : ℕ, ((m : ℝ) + 1) ^ (2 * s) * ‖u m + v m‖ ^ 2 ≤
        ((m : ℝ) + 1) ^ (2 * s) * ‖u m‖ ^ 2 +
        2 * ((((m : ℝ) + 1) ^ s * ‖u m‖) * (((m : ℝ) + 1) ^ s * ‖v m‖)) +
        ((m : ℝ) + 1) ^ (2 * s) * ‖v m‖ ^ 2 := fun m => by
      have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u m) (v m)) 2
      calc ((m : ℝ) + 1) ^ (2 * s) * ‖u m + v m‖ ^ 2
          ≤ ((m : ℝ) + 1) ^ (2 * s) * (‖u m‖ + ‖v m‖) ^ 2 := mul_le_mul_of_nonneg_left hn (by positivity)
        _ = _ := by rw [show 2 * s = s + s by omega, pow_add]; ring
    have hmaj := (hu.add (hcs.1.mul_left 2)).add hv
    have huv : IsHs1 s (fun m => u m + v m) := hmaj.of_nonneg_of_le (fun _ => by positivity) hpt
    refine ⟨huv, ?_⟩
    have h1 := huv.tsum_le_tsum hpt hmaj
    rw [Summable.tsum_add (hu.add (hcs.1.mul_left 2)) hv, Summable.tsum_add hu (hcs.1.mul_left 2), tsum_mul_left] at h1
    have hcs1 : Real.sqrt (∑' m : ℕ, (((m : ℝ) + 1) ^ s * ‖u m‖) ^ 2) = hs1Norm s u := by
      unfold hs1Norm hs1NormSq; congr 1; exact tsum_congr fun m => by rw [mul_pow, ← pow_mul, mul_comm s 2]
    have hcs2 : Real.sqrt (∑' m : ℕ, (((m : ℝ) + 1) ^ s * ‖v m‖) ^ 2) = hs1Norm s v := by
      unfold hs1Norm hs1NormSq; congr 1; exact tsum_congr fun m => by rw [mul_pow, ← pow_mul, mul_comm s 2]
    rw [hcs1, hcs2] at hcs
    have hsq : hs1NormSq s (fun m => u m + v m) ≤ (hs1Norm s u + hs1Norm s v) ^ 2 := by
      have hsqu : hs1NormSq s u = hs1Norm s u ^ 2 := (Real.sq_sqrt (hs1NormSq_nonneg s u)).symm
      have hsqv : hs1NormSq s v = hs1Norm s v ^ 2 := (Real.sq_sqrt (hs1NormSq_nonneg s v)).symm
      change hs1NormSq s (fun m => u m + v m) ≤ hs1NormSq s u +
        2 * (∑' m : ℕ, (((m : ℝ) + 1) ^ s * ‖u m‖) * (((m : ℝ) + 1) ^ s * ‖v m‖)) + hs1NormSq s v at h1
      nlinarith [h1, hcs.2, hsqu, hsqv]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg (hs1Norm_nonneg s u) (hs1Norm_nonneg s v)))
  -- Helper: column-wise `Hs1` norm of `F`!
  have hF_col : (∀ n : ℕ, IsHs1 s (fun p => F p n)) ∧
      Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (2 * s) * hs1NormSq s (fun p => F p n)) ∧
      (∑' n : ℕ, ((n : ℝ) + 1) ^ (2 * s) * hs1NormSq s (fun p => F p n)) = hs2NormSq s F := by
    have hFp : Summable (fun q : ℕ × ℕ => ((q.1 : ℝ) + 1) ^ (2 * s) * (((q.2 : ℝ) + 1) ^ (2 * s) * ‖F q.2 q.1‖ ^ 2)) :=
      (hF.comp_injective (Equiv.prodComm ℕ ℕ).symm.injective).congr fun q => by dsimp; ring
    have hsp := (summable_prod_of_nonneg (fun _ => by positivity)).mp hFp
    refine ⟨fun n => ((hsp.1 n).mul_left (((n : ℝ) + 1) ^ (2 * s))⁻¹).congr fun p => by
        dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul],
      hsp.2.congr fun n => by dsimp only; rw [tsum_mul_left]; rfl, ?_⟩
    have hts := hFp.tsum_prod
    have hrew2 : ∀ n : ℕ, (∑' p : ℕ, ((n : ℝ) + 1) ^ (2 * s) * (((p : ℝ) + 1) ^ (2 * s) * ‖F p n‖ ^ 2)) =
        ((n : ℝ) + 1) ^ (2 * s) * hs1NormSq s (fun p => F p n) := fun n => by
      rw [tsum_mul_left]; rfl
    simp_rw [hrew2] at hts
    rw [← hts]; unfold hs2NormSq; rw [← Equiv.tsum_eq (Equiv.prodComm ℕ ℕ).symm]
    exact tsum_congr fun q => by dsimp; ring
  -- Helper: general kernel-contraction bound in `Hs2`:
  -- given `d : ℕ → ℕ → ℝ` with `|d k p| ≤ a k * (p + 1)^2`, `∑'_k (k+1)^{2s} (a k)^2 ≤ M²`,
  -- `G_d k n := ∑'_p F p n * d k p` has `hs2Norm s G_d ≤ √2 * M * hs2Norm s F`!
  have hkern_hs2 : ∀ (d : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (M : ℝ), 0 ≤ M →
      (∀ k, 0 ≤ a k) → (∀ k p, |d k p| ≤ a k * ((p : ℝ) + 1) ^ 2) →
      Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (2 * s) * (a k) ^ 2) →
      (∑' k : ℕ, ((k : ℝ) + 1) ^ (2 * s) * (a k) ^ 2) ≤ M ^ 2 →
      IsHs2 s (fun k n => ∑' p : ℕ, F p n * ((d k p : ℝ) : ℂ)) ∧
      hs2Norm s (fun k n => ∑' p : ℕ, F p n * ((d k p : ℝ) : ℂ)) ≤ Real.sqrt 2 * M * hs2Norm s F :=
    fun d a M hM ha_nn hd ha_sum ha_le => by
      have hpt : ∀ k n : ℕ, ‖∑' p : ℕ, F p n * ((d k p : ℝ) : ℂ)‖ ≤ Real.sqrt 2 * a k * hs1Norm s (fun p => F p n) := fun k n => by
        have hl1 := hs1_weighted_l1_le (k := 2) (by omega) (hF_col.1 n)
        have hmaj := hl1.1.mul_left (a k)
        have hbd : ∀ p : ℕ, ‖F p n * ((d k p : ℝ) : ℂ)‖ ≤ a k * (((p : ℝ) + 1) ^ 2 * ‖F p n‖) := fun p => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left (hd k p) (norm_nonneg _)).trans_eq (by ring)
        have hts_n : Summable (fun p : ℕ => ‖F p n * ((d k p : ℝ) : ℂ)‖) :=
          hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hbd
        calc ‖∑' p : ℕ, F p n * ((d k p : ℝ) : ℂ)‖
            ≤ ∑' p : ℕ, ‖F p n * ((d k p : ℝ) : ℂ)‖ := norm_tsum_le_tsum_norm hts_n
          _ ≤ ∑' p : ℕ, a k * (((p : ℝ) + 1) ^ 2 * ‖F p n‖) := Summable.tsum_le_tsum hbd hts_n hmaj
          _ = a k * ∑' p : ℕ, ((p : ℝ) + 1) ^ 2 * ‖F p n‖ := tsum_mul_left
          _ ≤ a k * (Real.sqrt 2 * hs1Norm s (fun p => F p n)) := mul_le_mul_of_nonneg_left hl1.2 (ha_nn k)
          _ = _ := by ring
      have hmaj_p := (ha_sum.mul_of_nonneg hF_col.2.1 (fun _ => by positivity) (fun _ => mul_nonneg (by positivity) (hs1NormSq_nonneg s _))).mul_left 2
      have hpt2 : ∀ q : ℕ × ℕ, ((q.1 : ℝ) + 1) ^ (2 * s) * ((q.2 : ℝ) + 1) ^ (2 * s) *
            ‖∑' p : ℕ, F p q.2 * ((d q.1 p : ℝ) : ℂ)‖ ^ 2 ≤
          2 * ((((q.1 : ℝ) + 1) ^ (2 * s) * (a q.1) ^ 2) * (((q.2 : ℝ) + 1) ^ (2 * s) * hs1NormSq s (fun p => F p q.2))) := fun q => by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) (hpt q.1 q.2) 2
        calc ((q.1 : ℝ) + 1) ^ (2 * s) * ((q.2 : ℝ) + 1) ^ (2 * s) * ‖∑' p : ℕ, F p q.2 * ((d q.1 p : ℝ) : ℂ)‖ ^ 2
            ≤ ((q.1 : ℝ) + 1) ^ (2 * s) * ((q.2 : ℝ) + 1) ^ (2 * s) *
                (Real.sqrt 2 * a q.1 * hs1Norm s (fun p => F p q.2)) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 2 * ((((q.1 : ℝ) + 1) ^ (2 * s) * (a q.1) ^ 2) * (((q.2 : ℝ) + 1) ^ (2 * s) * hs1NormSq s (fun p => F p q.2))) := by
              unfold hs1Norm; rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (hs1NormSq_nonneg s _)]; ring
      have his : IsHs2 s (fun k n => ∑' p : ℕ, F p n * ((d k p : ℝ) : ℂ)) :=
        hmaj_p.of_nonneg_of_le (fun _ => by positivity) hpt2
      refine ⟨his, ?_⟩
      have hsq : hs2NormSq s (fun k n => ∑' p : ℕ, F p n * ((d k p : ℝ) : ℂ)) ≤ (Real.sqrt 2 * M * hs2Norm s F) ^ 2 := by
        calc hs2NormSq s (fun k n => ∑' p : ℕ, F p n * ((d k p : ℝ) : ℂ))
            ≤ ∑' q : ℕ × ℕ, 2 * ((((q.1 : ℝ) + 1) ^ (2 * s) * (a q.1) ^ 2) *
                (((q.2 : ℝ) + 1) ^ (2 * s) * hs1NormSq s (fun p => F p q.2))) := his.tsum_le_tsum hpt2 hmaj_p
          _ = 2 * ((∑' k : ℕ, ((k : ℝ) + 1) ^ (2 * s) * (a k) ^ 2) * hs2NormSq s F) := by
              rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm ha_sum.norm hF_col.2.1.norm, hF_col.2.2]
          _ ≤ 2 * (M ^ 2 * hs2NormSq s F) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha_le (hs2NormSq_nonneg s F)) (by norm_num)
          _ = (Real.sqrt 2 * M * hs2Norm s F) ^ 2 := by
              unfold hs2Norm; rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (hs2NormSq_nonneg s F)]; ring
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (by positivity) (hs2Norm_nonneg s F)))
  -- Define the 4 pieces: `G_nat`, `G_c1`, `G_c2`, and `v_fine`:
  let d1 (k p : ℕ) : ℝ := (poissonMehlerEigen τ b k - Real.exp (-τ)) *
    ((J₀ : ℝ)⁻¹ * ∑ α : Fin J₀, (orthoQHermite lam p (coarseCentroid hl hJ₀ α) - cellProbAvg hl hJ₀ α (orthoQHermite lam p)) *
      cellProbAvg hl hJ₀ α (orthoQHermite lam k))
  let d2 (k p : ℕ) : ℝ := (poissonMehlerEigen τ b k - Real.exp (-τ)) *
    ((J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
      cellProbAvg hl hJ₀ α (orthoQHermite lam p)) - if k = p then 1 else 0)
  let G_nat (k n : ℕ) : ℂ := ((poissonMehlerEigen τ b k - Real.exp (-τ) : ℝ) : ℂ) * F k n
  let G_c1 (k n : ℕ) : ℂ := ∑' p : ℕ, F p n * ((d1 k p : ℝ) : ℂ)
  let G_c2 (k n : ℕ) : ℂ := ∑' p : ℕ, F p n * ((d2 k p : ℝ) : ℂ)
  -- Piece 0 (`G_nat`): `hs2Norm s G_nat ≤ hs2Norm s F` (ZERO `θ⁻¹`, ZERO `h`!)
  have hGnat : IsHs2 s G_nat ∧ hs2Norm s G_nat ≤ hs2Norm s F := by
    have hpt : ∀ q : ℕ × ℕ, ((q.1 : ℝ) + 1) ^ (2 * s) * ((q.2 : ℝ) + 1) ^ (2 * s) * ‖G_nat q.1 q.2‖ ^ 2 ≤
        ((q.1 : ℝ) + 1) ^ (2 * s) * ((q.2 : ℝ) + 1) ^ (2 * s) * ‖F q.1 q.2‖ ^ 2 := fun q => by
      dsimp only [G_nat]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : |poissonMehlerEigen τ b q.1 - Real.exp (-τ)| ^ 2 ≤ 1 := by
        nlinarith [abs_nonneg (poissonMehlerEigen τ b q.1 - Real.exp (-τ)), hpm_abs_le1 q.1]
      exact mul_le_of_le_one_left (sq_nonneg _) h1
    have his : IsHs2 s G_nat := hF.of_nonneg_of_le (fun _ => by positivity) hpt
    exact ⟨his, Real.sqrt_le_sqrt (his.tsum_le_tsum hpt hF)⟩
  -- Piece 1 (`G_c1`):
  have hGc1 : IsHs2 s G_c1 ∧ hs2Norm s G_c1 ≤
      Real.sqrt 2 * C_c1 * Real.sqrt Cp2 * (τ * b) ^ (-(s + 2 : ℤ)) * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ) * hs2Norm s F := by
    let a1 (k : ℕ) : ℝ := C_c1 * |poissonMehlerEigen τ b k - Real.exp (-τ)| * ((k : ℝ) + 1) * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ)
    have hd1_le : ∀ k p : ℕ, |d1 k p| ≤ a1 k * ((p : ℝ) + 1) ^ 2 := fun k p => by
      dsimp only [d1, a1]; rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hJ₀p)]
      have hsum : |∑ α : Fin J₀, (orthoQHermite lam p (coarseCentroid hl hJ₀ α) - cellProbAvg hl hJ₀ α (orthoQHermite lam p)) *
          cellProbAvg hl hJ₀ α (orthoQHermite lam k)| ≤
          (J₀ : ℝ) * (C_c1 * ((k : ℝ) + 1) * ((p : ℝ) + 1) ^ 2 * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ)) := by
        calc |∑ α : Fin J₀, (orthoQHermite lam p (coarseCentroid hl hJ₀ α) - cellProbAvg hl hJ₀ α (orthoQHermite lam p)) *
              cellProbAvg hl hJ₀ α (orthoQHermite lam k)|
            ≤ ∑ _α : Fin J₀, (C_c1 * ((k : ℝ) + 1) * ((p : ℝ) + 1) ^ 2 * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ)) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
              rw [abs_mul]
              have h1 := orthoQHermite_centroid_sub_cellProbAvg_interp hl hJ₀ α p
              have h2 := cellProbAvg_abs_le hl hJ₀ α (by positivity) (orthoQHermite_continuous lam k).aestronglyMeasurable
                fun x hx => orthoQHermite_abs_le hl k (coarseCellSet_subset_Icc hl hJ₀ α hx)
              exact (mul_le_mul h1 h2 (abs_nonneg _) (by have := coarseMeshDiam_nonneg hl hJ₀; positivity)).trans_eq
                (by dsimp only [C_c1, C_lip]; ring)
          _ = (J₀ : ℝ) * (C_c1 * ((k : ℝ) + 1) * ((p : ℝ) + 1) ^ 2 * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc _ ≤ |poissonMehlerEigen τ b k - Real.exp (-τ)| *
              ((J₀ : ℝ)⁻¹ * ((J₀ : ℝ) * (C_c1 * ((k : ℝ) + 1) * ((p : ℝ) + 1) ^ 2 * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (abs_nonneg _)
        _ = _ := by field_simp [hJ₀p.ne']
    have ha1_pt : ∀ k : ℕ, ((k : ℝ) + 1) ^ (2 * s) * (a1 k) ^ 2 ≤
        (C_c1 ^ 2 * coarseMeshDiam hl hJ₀) * (((k : ℝ) + 1) ^ (2 * s + 2) * |poissonMehlerEigen τ b k - Real.exp (-τ)|) := fun k => by
      dsimp only [a1]
      have hsq1 : |poissonMehlerEigen τ b k - Real.exp (-τ)| ^ 2 ≤ |poissonMehlerEigen τ b k - Real.exp (-τ)| := by
        nlinarith [abs_nonneg (poissonMehlerEigen τ b k - Real.exp (-τ)), hpm_abs_le1 k]
      have hd2 : ((coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ)) ^ 2 = coarseMeshDiam hl hJ₀ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (coarseMeshDiam_nonneg hl hJ₀)]; norm_num
      have hd_nn : 0 ≤ coarseMeshDiam hl hJ₀ := coarseMeshDiam_nonneg hl hJ₀
      rw [mul_pow, mul_pow, mul_pow, hd2]
      calc ((k : ℝ) + 1) ^ (2 * s) * (C_c1 ^ 2 * |poissonMehlerEigen τ b k - Real.exp (-τ)| ^ 2 * ((k : ℝ) + 1) ^ 2 * coarseMeshDiam hl hJ₀)
          ≤ ((k : ℝ) + 1) ^ (2 * s) * (C_c1 ^ 2 * |poissonMehlerEigen τ b k - Real.exp (-τ)| * ((k : ℝ) + 1) ^ 2 * coarseMeshDiam hl hJ₀) := by gcongr
        _ = _ := by rw [pow_add]; ring
    have ha1_sum : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (2 * s) * (a1 k) ^ 2) :=
      (hpm2_sum.mul_left (C_c1 ^ 2 * coarseMeshDiam hl hJ₀)).of_nonneg_of_le (fun _ => by positivity) ha1_pt
    have ha1_le : (∑' k : ℕ, ((k : ℝ) + 1) ^ (2 * s) * (a1 k) ^ 2) ≤
        (C_c1 * Real.sqrt Cp2 * (τ * b) ^ (-(s + 2 : ℤ)) * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ)) ^ 2 := by
      have h1 := (ha1_sum.tsum_le_tsum ha1_pt (hpm2_sum.mul_left (C_c1 ^ 2 * coarseMeshDiam hl hJ₀))).trans_eq tsum_mul_left
      have hθ_mono : (τ * b) ^ (-(((2 * s + 2 : ℕ) : ℤ) + 1)) ≤ (τ * b) ^ (-(2 * (s + 2) : ℤ)) := by
        rw [show -(((2 * s + 2 : ℕ) : ℤ) + 1) = -((2 * s + 3 : ℕ) : ℤ) by omega,
          show -(2 * (s + 2) : ℤ) = -((2 * s + 4 : ℕ) : ℤ) by omega,
          _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
        exact pow_le_pow_right₀ ((one_le_inv₀ hθ_pos).mpr hθ1) (by omega)
      have hd2 : ((coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ)) ^ 2 = coarseMeshDiam hl hJ₀ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (coarseMeshDiam_nonneg hl hJ₀)]; norm_num
      calc _ ≤ (C_c1 ^ 2 * coarseMeshDiam hl hJ₀) * (Cp2 * (τ * b) ^ (-(((2 * s + 2 : ℕ) : ℤ) + 1))) :=
            h1.trans (mul_le_mul_of_nonneg_left hpm2_le (mul_nonneg (sq_nonneg _) (coarseMeshDiam_nonneg hl hJ₀)))
        _ ≤ (C_c1 ^ 2 * coarseMeshDiam hl hJ₀) * (Cp2 * (τ * b) ^ (-(2 * (s + 2) : ℤ))) := by
            have := coarseMeshDiam_nonneg hl hJ₀; gcongr
        _ = (C_c1 * Real.sqrt Cp2 * (τ * b) ^ (-(s + 2 : ℤ)) * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ)) ^ 2 := by
            conv_rhs => rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCp2_pos.le, hd2,
              ← zpow_natCast ((τ * b) ^ (-(s + 2 : ℤ))) 2, ← _root_.zpow_mul,
              show -(s + 2 : ℤ) * ((2 : ℕ) : ℤ) = -(2 * (s + 2) : ℤ) by omega]
            ring
    have hk1 := hkern_hs2 d1 a1 (C_c1 * Real.sqrt Cp2 * (τ * b) ^ (-(s + 2 : ℤ)) * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ))
      (mul_nonneg (mul_nonneg (by positivity) (zpow_nonneg hθ_pos.le _)) (Real.rpow_nonneg (coarseMeshDiam_nonneg hl hJ₀) _))
      (fun k => by dsimp only [a1]; have := coarseMeshDiam_nonneg hl hJ₀; positivity) hd1_le ha1_sum ha1_le
    exact ⟨hk1.1, hk1.2.trans_eq (by ring)⟩
  -- Piece 2 (`G_c2`):
  have hGc2 : IsHs2 s G_c2 ∧ hs2Norm s G_c2 ≤
      Real.sqrt 2 * C_c2 * Real.sqrt Cp4 * (τ * b) ^ (-(s + 3 : ℤ)) * coarseMeshDiam hl hJ₀ * hs2Norm s F := by
    let a2 (k : ℕ) : ℝ := C_c2 * |poissonMehlerEigen τ b k - Real.exp (-τ)| * ((k : ℝ) + 1) ^ 2 * coarseMeshDiam hl hJ₀
    have hd2_le : ∀ k p : ℕ, |d2 k p| ≤ a2 k * ((p : ℝ) + 1) ^ 2 := fun k p => by
      dsimp only [d2, a2]; rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (cellProbAvg_inner_sub_delta_interp hl hJ₀ k p) (abs_nonneg _)).trans_eq
        (by dsimp only [C_c2, C_lip]; ring)
    have ha2_pt : ∀ k : ℕ, ((k : ℝ) + 1) ^ (2 * s) * (a2 k) ^ 2 ≤
        (C_c2 ^ 2 * (coarseMeshDiam hl hJ₀) ^ 2) * (((k : ℝ) + 1) ^ (2 * s + 4) * |poissonMehlerEigen τ b k - Real.exp (-τ)|) := fun k => by
      dsimp only [a2]
      have hsq1 : |poissonMehlerEigen τ b k - Real.exp (-τ)| ^ 2 ≤ |poissonMehlerEigen τ b k - Real.exp (-τ)| := by
        nlinarith [abs_nonneg (poissonMehlerEigen τ b k - Real.exp (-τ)), hpm_abs_le1 k]
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul]
      calc ((k : ℝ) + 1) ^ (2 * s) * (C_c2 ^ 2 * |poissonMehlerEigen τ b k - Real.exp (-τ)| ^ 2 * ((k : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ₀ ^ 2)
          ≤ ((k : ℝ) + 1) ^ (2 * s) * (C_c2 ^ 2 * |poissonMehlerEigen τ b k - Real.exp (-τ)| * ((k : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ₀ ^ 2) := by gcongr
        _ = _ := by rw [pow_add]; ring
    have ha2_sum : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (2 * s) * (a2 k) ^ 2) :=
      (hpm4_sum.mul_left (C_c2 ^ 2 * (coarseMeshDiam hl hJ₀) ^ 2)).of_nonneg_of_le (fun _ => by positivity) ha2_pt
    have ha2_le : (∑' k : ℕ, ((k : ℝ) + 1) ^ (2 * s) * (a2 k) ^ 2) ≤
        (C_c2 * Real.sqrt Cp4 * (τ * b) ^ (-(s + 3 : ℤ)) * coarseMeshDiam hl hJ₀) ^ 2 := by
      have h1 := (ha2_sum.tsum_le_tsum ha2_pt (hpm4_sum.mul_left (C_c2 ^ 2 * (coarseMeshDiam hl hJ₀) ^ 2))).trans_eq tsum_mul_left
      have hθ_mono : (τ * b) ^ (-(((2 * s + 4 : ℕ) : ℤ) + 1)) ≤ (τ * b) ^ (-(2 * (s + 3) : ℤ)) := by
        rw [show -(((2 * s + 4 : ℕ) : ℤ) + 1) = -((2 * s + 5 : ℕ) : ℤ) by omega,
          show -(2 * (s + 3) : ℤ) = -((2 * s + 6 : ℕ) : ℤ) by omega,
          _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
        exact pow_le_pow_right₀ ((one_le_inv₀ hθ_pos).mpr hθ1) (by omega)
      calc _ ≤ (C_c2 ^ 2 * (coarseMeshDiam hl hJ₀) ^ 2) * (Cp4 * (τ * b) ^ (-(((2 * s + 4 : ℕ) : ℤ) + 1))) :=
            h1.trans (mul_le_mul_of_nonneg_left hpm4_le (by positivity))
        _ ≤ (C_c2 ^ 2 * (coarseMeshDiam hl hJ₀) ^ 2) * (Cp4 * (τ * b) ^ (-(2 * (s + 3) : ℤ))) := by gcongr
        _ = (C_c2 * Real.sqrt Cp4 * (τ * b) ^ (-(s + 3 : ℤ)) * coarseMeshDiam hl hJ₀) ^ 2 := by
            conv_rhs => rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCp4_pos.le,
              ← zpow_natCast ((τ * b) ^ (-(s + 3 : ℤ))) 2, ← _root_.zpow_mul,
              show -(s + 3 : ℤ) * ((2 : ℕ) : ℤ) = -(2 * (s + 3) : ℤ) by omega]
            ring
    have hk2 := hkern_hs2 d2 a2 (C_c2 * Real.sqrt Cp4 * (τ * b) ^ (-(s + 3 : ℤ)) * coarseMeshDiam hl hJ₀)
      (mul_nonneg (mul_nonneg (by positivity) (zpow_nonneg hθ_pos.le _)) (coarseMeshDiam_nonneg hl hJ₀))
      (fun k => by dsimp only [a2]; have := coarseMeshDiam_nonneg hl hJ₀; positivity) hd2_le ha2_sum ha2_le
    exact ⟨hk2.1, hk2.2.trans_eq (by ring)⟩
  -- Apply `hs1_diag_bound` to each of `G_nat`, `G_c1`, `G_c2`!
  have hd_nat := hs1_diag_bound hl hs hGnat.1
  have hd_c1 := hs1_diag_bound hl hs hGc1.1
  have hd_c2 := hs1_diag_bound hl hs hGc2.1
  let v_nat (m : ℕ) : ℂ := if m ≤ h then qHermDiag hl G_nat m else 0
  let v_c1 (m : ℕ) : ℂ := if m ≤ h then qHermDiag hl G_c1 m else 0
  let v_c2 (m : ℕ) : ℂ := if m ≤ h then qHermDiag hl G_c2 m else 0
  let v_fine (m : ℕ) : ℂ := opN hl hJ₀ hJ τ b h F m - (v_nat m + v_c1 m + v_c2 m)
  have htrunc_le : ∀ {u : ℕ → ℂ}, IsHs1 s u →
      IsHs1 s (fun m => if m ≤ h then u m else 0) ∧ hs1Norm s (fun m => if m ≤ h then u m else 0) ≤ hs1Norm s u :=
    fun {u} hu => by
      have his : IsHs1 s (fun m => if m ≤ h then u m else 0) := hu.of_nonneg_of_le (fun _ => by positivity) fun m => by
        dsimp only; split_ifs
        · exact le_rfl
        · simp; positivity
      exact ⟨his, Real.sqrt_le_sqrt (his.tsum_le_tsum (fun m => by
        dsimp only; split_ifs
        · exact le_rfl
        · simp; positivity) hu)⟩
  have hvn := htrunc_le hd_nat.1
  have hvc1 := htrunc_le hd_c1.1
  have hvc2 := htrunc_le hd_c2.1
  -- Identify `v_nat m + v_c1 m + v_c2 m = ∑'_{p, n} F p n * ∑_α e_p(x_α) * pmCellCoeff α m n` for `m ≤ h`!
  have hsum_v : ∀ m : ℕ, m ≤ h →
      v_nat m + v_c1 m + v_c2 m =
        ∑' q : ℕ × ℕ, F q.1 q.2 *
          ((∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) * pmCellCoeff hl hJ₀ τ b α m q.2 : ℝ) : ℂ) := fun m hm => by
    dsimp only [v_nat, v_c1, v_c2]; rw [if_pos hm, if_pos hm, if_pos hm]
    unfold qHermDiag
    have hsum_q : ∀ {G : ℕ → ℕ → ℂ}, IsHs2 s G → Summable (fun q : ℕ × ℕ => G q.1 q.2 * ((tripleQH hl q.1 q.2 m : ℝ) : ℂ)) :=
      fun {G} hG => by
        have h1 := hs2_weighted_l1_le (d₁ := 0) (d₂ := 0) (by omega) (by omega) hG
        refine Summable.of_norm_bounded (h1.1.mul_left (qHermiteConst lam * ((m : ℝ) + 1))) fun q => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have htq : |tripleQH hl q.1 q.2 m| ≤ qHermiteConst lam * ((m : ℝ) + 1) := by
          rw [tripleQH_comm23, tripleQH_comm12]; exact tripleQH_abs_le hl m q.1 q.2
        exact (mul_le_mul_of_nonneg_left htq (norm_nonneg _)).trans_eq (by simp; ring)
    rw [← Summable.tsum_add (hsum_q hGnat.1) (hsum_q hGc1.1),
      ← Summable.tsum_add ((hsum_q hGnat.1).add (hsum_q hGc1.1)) (hsum_q hGc2.1)]
    -- Rewrite the sum of `(G_nat + G_c1 + G_c2)` at `(k, n)`:
    have hcomb_kn : ∀ k n : ℕ,
        G_nat k n + G_c1 k n + G_c2 k n =
          ∑' p : ℕ, F p n * (((poissonMehlerEigen τ b k - Real.exp (-τ)) *
            ((J₀ : ℝ)⁻¹ * ∑ α : Fin J₀, orthoQHermite lam p (coarseCentroid hl hJ₀ α) *
              cellProbAvg hl hJ₀ α (orthoQHermite lam k)) : ℝ) : ℂ) := fun k n => by
      have hl1 := hs1_weighted_l1_le (k := 2) (by omega) (hF_col.1 n)
      have hs0 : Summable (fun p : ℕ => if p = k then G_nat k n else 0) :=
        summable_of_ne_finset_zero (s := {k}) fun p hp => if_neg (by simpa using hp)
      have hGnat_eq : G_nat k n = ∑' p : ℕ, if p = k then G_nat k n else 0 := by
        rw [tsum_eq_single k (fun p hp => if_neg hp), if_pos rfl]
      have hs1 : Summable (fun p : ℕ => F p n * ((d1 k p : ℝ) : ℂ)) := by
        refine Summable.of_norm_bounded (hl1.1.mul_left (C_c1 * |poissonMehlerEigen τ b k - Real.exp (-τ)| * ((k : ℝ) + 1) * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ))) fun p => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hd1 : |d1 k p| ≤ C_c1 * |poissonMehlerEigen τ b k - Real.exp (-τ)| * ((k : ℝ) + 1) * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ) * ((p : ℝ) + 1) ^ 2 := by
          dsimp only [d1]; rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hJ₀p)]
          have hsum : |∑ α : Fin J₀, (orthoQHermite lam p (coarseCentroid hl hJ₀ α) - cellProbAvg hl hJ₀ α (orthoQHermite lam p)) *
              cellProbAvg hl hJ₀ α (orthoQHermite lam k)| ≤
              (J₀ : ℝ) * (C_c1 * ((k : ℝ) + 1) * ((p : ℝ) + 1) ^ 2 * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ)) := by
            calc |∑ α : Fin J₀, (orthoQHermite lam p (coarseCentroid hl hJ₀ α) - cellProbAvg hl hJ₀ α (orthoQHermite lam p)) *
                  cellProbAvg hl hJ₀ α (orthoQHermite lam k)|
                ≤ ∑ _α : Fin J₀, (C_c1 * ((k : ℝ) + 1) * ((p : ℝ) + 1) ^ 2 * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ)) := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
                  rw [abs_mul]
                  exact (mul_le_mul (orthoQHermite_centroid_sub_cellProbAvg_interp hl hJ₀ α p)
                    (cellProbAvg_abs_le hl hJ₀ α (by positivity) (orthoQHermite_continuous lam k).aestronglyMeasurable
                      fun x hx => orthoQHermite_abs_le hl k (coarseCellSet_subset_Icc hl hJ₀ α hx))
                    (abs_nonneg _) (by have := coarseMeshDiam_nonneg hl hJ₀; positivity)).trans_eq (by dsimp only [C_c1, C_lip]; ring)
              _ = (J₀ : ℝ) * (C_c1 * ((k : ℝ) + 1) * ((p : ℝ) + 1) ^ 2 * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ)) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          calc _ ≤ |poissonMehlerEigen τ b k - Real.exp (-τ)| * ((J₀ : ℝ)⁻¹ * ((J₀ : ℝ) * (C_c1 * ((k : ℝ) + 1) * ((p : ℝ) + 1) ^ 2 * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (abs_nonneg _)
            _ = _ := by field_simp [hJ₀p.ne']
        exact (mul_le_mul_of_nonneg_left hd1 (norm_nonneg _)).trans_eq (by ring)
      have hs2 : Summable (fun p : ℕ => F p n * ((d2 k p : ℝ) : ℂ)) := by
        refine Summable.of_norm_bounded (hl1.1.mul_left (C_c2 * |poissonMehlerEigen τ b k - Real.exp (-τ)| * ((k : ℝ) + 1) ^ 2 * coarseMeshDiam hl hJ₀)) fun p => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hd2 : |d2 k p| ≤ C_c2 * |poissonMehlerEigen τ b k - Real.exp (-τ)| * ((k : ℝ) + 1) ^ 2 * coarseMeshDiam hl hJ₀ * ((p : ℝ) + 1) ^ 2 := by
          dsimp only [d2]; rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (cellProbAvg_inner_sub_delta_interp hl hJ₀ k p) (abs_nonneg _)).trans_eq
            (by dsimp only [C_c2, C_lip]; ring)
        exact (mul_le_mul_of_nonneg_left hd2 (norm_nonneg _)).trans_eq (by ring)
      conv_lhs => rw [hGnat_eq]
      dsimp only [G_c1, G_c2]
      rw [← Summable.tsum_add hs0 hs1, ← Summable.tsum_add (hs0.add hs1) hs2]
      refine tsum_congr fun p => ?_
      dsimp only [G_nat, d1, d2]
      have hreal : (if p = k then (poissonMehlerEigen τ b k - Real.exp (-τ)) else 0) +
          (poissonMehlerEigen τ b k - Real.exp (-τ)) *
            ((J₀ : ℝ)⁻¹ * ∑ α : Fin J₀, (orthoQHermite lam p (coarseCentroid hl hJ₀ α) - cellProbAvg hl hJ₀ α (orthoQHermite lam p)) *
              cellProbAvg hl hJ₀ α (orthoQHermite lam k)) +
          (poissonMehlerEigen τ b k - Real.exp (-τ)) *
            ((J₀ : ℝ)⁻¹ * (∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) *
              cellProbAvg hl hJ₀ α (orthoQHermite lam p)) - if k = p then 1 else 0) =
          (poissonMehlerEigen τ b k - Real.exp (-τ)) *
            ((J₀ : ℝ)⁻¹ * ∑ α : Fin J₀, orthoQHermite lam p (coarseCentroid hl hJ₀ α) *
              cellProbAvg hl hJ₀ α (orthoQHermite lam k)) := by
        have hsum_add : (∑ α : Fin J₀, (orthoQHermite lam p (coarseCentroid hl hJ₀ α) - cellProbAvg hl hJ₀ α (orthoQHermite lam p)) *
            cellProbAvg hl hJ₀ α (orthoQHermite lam k)) +
            (∑ α : Fin J₀, cellProbAvg hl hJ₀ α (orthoQHermite lam k) * cellProbAvg hl hJ₀ α (orthoQHermite lam p)) =
            ∑ α : Fin J₀, orthoQHermite lam p (coarseCentroid hl hJ₀ α) * cellProbAvg hl hJ₀ α (orthoQHermite lam k) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun α _ => by ring
        by_cases hpk : p = k
        · subst hpk; simp only [↓reduceIte]; rw [← hsum_add]; ring
        · have hkp : k ≠ p := Ne.symm hpk
          simp only [hpk, hkp, ↓reduceIte, sub_zero, zero_add]
          rw [← hsum_add]; ring
      by_cases hpk : p = k
      · subst hpk; simp only [↓reduceIte] at hreal ⊢; rw [← hreal]; push_cast; ring
      · simp only [hpk, ↓reduceIte] at hreal ⊢; rw [← hreal]; push_cast; ring
    -- Swap `k` and `n`, then swap `p` and `k` (note for fixed `m, n`, `tripleQH k n m = 0` for `k > m + n`!)
    let sw2 : ℕ × ℕ ≃ ℕ × ℕ :=
      { toFun := fun q => (q.2, q.1), invFun := fun q => (q.2, q.1),
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl }
    have hsum_all := ((hsum_q hGnat.1).add (hsum_q hGc1.1)).add (hsum_q hGc2.1)
    have hsum_all' : Summable (fun q : ℕ × ℕ =>
        G_nat q.2 q.1 * ((tripleQH hl q.2 q.1 m : ℝ) : ℂ) +
        G_c1 q.2 q.1 * ((tripleQH hl q.2 q.1 m : ℝ) : ℂ) +
        G_c2 q.2 q.1 * ((tripleQH hl q.2 q.1 m : ℝ) : ℂ)) := by
      simpa only [Function.comp_apply] using
        hsum_all.comp_injective (i := fun q : ℕ × ℕ => (q.2, q.1))
          (fun a b h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    rw [← Equiv.tsum_eq sw2 (fun q : ℕ × ℕ =>
      G_nat q.1 q.2 * ((tripleQH hl q.1 q.2 m : ℝ) : ℂ) +
      G_c1 q.1 q.2 * ((tripleQH hl q.1 q.2 m : ℝ) : ℂ) +
      G_c2 q.1 q.2 * ((tripleQH hl q.1 q.2 m : ℝ) : ℂ))]
    change (∑' q : ℕ × ℕ, (G_nat q.2 q.1 * ((tripleQH hl q.2 q.1 m : ℝ) : ℂ) +
      G_c1 q.2 q.1 * ((tripleQH hl q.2 q.1 m : ℝ) : ℂ) +
      G_c2 q.2 q.1 * ((tripleQH hl q.2 q.1 m : ℝ) : ℂ))) = _
    rw [hsum_all'.tsum_prod]
    have hswap_rhs : (∑' q : ℕ × ℕ, F q.1 q.2 *
        ((∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) * pmCellCoeff hl hJ₀ τ b α m q.2 : ℝ) : ℂ)) =
        ∑' n : ℕ, ∑' p : ℕ, F p n *
          ((∑ α : Fin J₀, orthoQHermite lam p (coarseCentroid hl hJ₀ α) * pmCellCoeff hl hJ₀ τ b α m n : ℝ) : ℂ) := by
      have hsr : Summable (fun q : ℕ × ℕ => F q.1 q.2 *
          ((∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) * pmCellCoeff hl hJ₀ τ b α m q.2 : ℝ) : ℂ)) := by
        have hfl2 := hs2_weighted_l1_le (d₁ := 1) (d₂ := 2) (by omega) (by omega) hF
        refine Summable.of_norm_bounded (hfl2.1.mul_left (qHermiteConst lam ^ 3 * ((m : ℝ) + 1) ^ 3)) fun q => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hpm_bd : ∀ α : Fin J₀, |pmCellCoeff hl hJ₀ τ b α m q.2| ≤
            (J₀ : ℝ)⁻¹ * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) ^ 3 * ((q.2 : ℝ) + 1) ^ 2) := fun α => by
          unfold pmCellCoeff
          calc |∑ k ∈ Finset.range (m + q.2 + 1), tripleQH hl m q.2 k * (poissonMehlerEigen τ b k - Real.exp (-τ)) *
                (J₀ : ℝ)⁻¹ * cellProbAvg hl hJ₀ α (orthoQHermite lam k)|
              ≤ ∑ _k ∈ Finset.range (m + q.2 + 1), ((J₀ : ℝ)⁻¹ * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) ^ 2 * ((q.2 : ℝ) + 1))) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hJ₀p)]
                have hk_le : k ≤ m + q.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                have hk_prod : ((k : ℝ) + 1) ≤ ((m : ℝ) + 1) * ((q.2 : ℝ) + 1) := by
                  have h1 : (k : ℝ) ≤ (m : ℝ) + (q.2 : ℝ) := by exact_mod_cast hk_le
                  nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) q.2]
                have h1 := tripleQH_abs_le hl m q.2 k
                have h2 := hpm_abs_le1 k
                have h3 : |cellProbAvg hl hJ₀ α (orthoQHermite lam k)| ≤ qHermiteConst lam * ((k : ℝ) + 1) :=
                  cellProbAvg_abs_le hl hJ₀ α (by positivity) (orthoQHermite_continuous lam k).aestronglyMeasurable
                    fun x hx => orthoQHermite_abs_le hl k (coarseCellSet_subset_Icc hl hJ₀ α hx)
                calc |tripleQH hl m q.2 k| * |poissonMehlerEigen τ b k - Real.exp (-τ)| * (J₀ : ℝ)⁻¹ * |cellProbAvg hl hJ₀ α _|
                    ≤ (qHermiteConst lam * ((m : ℝ) + 1)) * 1 * (J₀ : ℝ)⁻¹ * (qHermiteConst lam * (((m : ℝ) + 1) * ((q.2 : ℝ) + 1))) := by
                      have h3' := h3.trans (mul_le_mul_of_nonneg_left hk_prod hBq.le)
                      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) (by positivity))
                        h3' (abs_nonneg _) (by positivity)
                  _ = (J₀ : ℝ)⁻¹ * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) ^ 2 * ((q.2 : ℝ) + 1)) := by ring
            _ = ((m + q.2 + 1 : ℕ) : ℝ) * ((J₀ : ℝ)⁻¹ * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) ^ 2 * ((q.2 : ℝ) + 1))) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ (((m : ℝ) + 1) * ((q.2 : ℝ) + 1)) * ((J₀ : ℝ)⁻¹ * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) ^ 2 * ((q.2 : ℝ) + 1))) := by
                have hmn : ((m + q.2 + 1 : ℕ) : ℝ) ≤ ((m : ℝ) + 1) * ((q.2 : ℝ) + 1) := by
                  push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) q.2]
                exact mul_le_mul_of_nonneg_right hmn (by positivity)
            _ = _ := by ring
        have hsum_α : |∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) * pmCellCoeff hl hJ₀ τ b α m q.2| ≤
            qHermiteConst lam ^ 3 * ((m : ℝ) + 1) ^ 3 * ((q.1 : ℝ) + 1) * ((q.2 : ℝ) + 1) ^ 2 := by
          calc |∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) * pmCellCoeff hl hJ₀ τ b α m q.2|
              ≤ ∑ _α : Fin J₀, (qHermiteConst lam * ((q.1 : ℝ) + 1)) *
                  ((J₀ : ℝ)⁻¹ * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) ^ 3 * ((q.2 : ℝ) + 1) ^ 2)) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
                rw [abs_mul]
                exact mul_le_mul (orthoQHermite_abs_le hl q.1 (coarseCentroid_mem hl hJ₀ α)) (hpm_bd α) (abs_nonneg _) (by positivity)
            _ = qHermiteConst lam ^ 3 * ((m : ℝ) + 1) ^ 3 * ((q.1 : ℝ) + 1) * ((q.2 : ℝ) + 1) ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [hJ₀p.ne']
        calc ‖F q.1 q.2‖ * |∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) * pmCellCoeff hl hJ₀ τ b α m q.2|
            ≤ ‖F q.1 q.2‖ * (qHermiteConst lam ^ 3 * ((m : ℝ) + 1) ^ 3 * ((q.1 : ℝ) + 1) * ((q.2 : ℝ) + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_α (norm_nonneg _)
          _ = qHermiteConst lam ^ 3 * ((m : ℝ) + 1) ^ 3 * (((q.1 : ℝ) + 1) ^ 1 * ((q.2 : ℝ) + 1) ^ 2 * ‖F q.1 q.2‖) := by ring
      have hsr' : Summable (fun q : ℕ × ℕ => F q.2 q.1 *
          ((∑ α : Fin J₀, orthoQHermite lam q.2 (coarseCentroid hl hJ₀ α) * pmCellCoeff hl hJ₀ τ b α m q.1 : ℝ) : ℂ)) := by
        simpa only [Function.comp_apply] using
          hsr.comp_injective (i := fun q : ℕ × ℕ => (q.2, q.1))
            (fun a b h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      rw [← Equiv.tsum_eq sw2 (fun q : ℕ × ℕ => F q.1 q.2 *
        ((∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) * pmCellCoeff hl hJ₀ τ b α m q.2 : ℝ) : ℂ))]
      change (∑' q : ℕ × ℕ, F q.2 q.1 *
        ((∑ α : Fin J₀, orthoQHermite lam q.2 (coarseCentroid hl hJ₀ α) * pmCellCoeff hl hJ₀ τ b α m q.1 : ℝ) : ℂ)) = _
      exact hsr'.tsum_prod
    rw [hswap_rhs]
    refine tsum_congr fun n => ?_
    have hfin_k : (∑' k : ℕ, (G_nat k n * ((tripleQH hl k n m : ℝ) : ℂ) + G_c1 k n * ((tripleQH hl k n m : ℝ) : ℂ) +
        G_c2 k n * ((tripleQH hl k n m : ℝ) : ℂ))) =
        ∑ k ∈ Finset.range (m + n + 1), (G_nat k n + G_c1 k n + G_c2 k n) * ((tripleQH hl k n m : ℝ) : ℂ) := by
      rw [tsum_eq_sum (s := Finset.range (m + n + 1))]
      · exact Finset.sum_congr rfl fun k _ => by ring
      · intro k hk
        have hlt : m + n < k := by simpa [Finset.mem_range] using hk
        have hz : tripleQH hl k n m = 0 := by
          rw [tripleQH_comm12, tripleQH_comm23, tripleQH_comm12]; exact tripleQH_zero_of_gt hl (by omega)
        rw [hz, Complex.ofReal_zero]; ring
    rw [hfin_k]
    simp_rw [hcomb_kn]
    have hsum_p : ∀ k ∈ Finset.range (m + n + 1), Summable (fun p : ℕ =>
        F p n * (((poissonMehlerEigen τ b k - Real.exp (-τ)) *
          ((J₀ : ℝ)⁻¹ * ∑ α : Fin J₀, orthoQHermite lam p (coarseCentroid hl hJ₀ α) *
            cellProbAvg hl hJ₀ α (orthoQHermite lam k)) : ℝ) : ℂ) * ((tripleQH hl k n m : ℝ) : ℂ)) := fun k _ => by
      have hl1 := hs1_weighted_l1_le (k := 1) (by omega) (hF_col.1 n)
      refine Summable.of_norm_bounded (hl1.1.mul_left (qHermiteConst lam ^ 2 * ((k : ℝ) + 1) * |tripleQH hl k n m|)) fun p => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |(poissonMehlerEigen τ b k - Real.exp (-τ)) * ((J₀ : ℝ)⁻¹ * ∑ α : Fin J₀,
          orthoQHermite lam p (coarseCentroid hl hJ₀ α) * cellProbAvg hl hJ₀ α (orthoQHermite lam k))| ≤
          qHermiteConst lam ^ 2 * ((k : ℝ) + 1) * ((p : ℝ) + 1) := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hJ₀p)]
        have hs : |∑ α : Fin J₀, orthoQHermite lam p (coarseCentroid hl hJ₀ α) * cellProbAvg hl hJ₀ α (orthoQHermite lam k)| ≤
            (J₀ : ℝ) * (qHermiteConst lam ^ 2 * ((k : ℝ) + 1) * ((p : ℝ) + 1)) := by
          calc |∑ α : Fin J₀, orthoQHermite lam p (coarseCentroid hl hJ₀ α) * cellProbAvg hl hJ₀ α (orthoQHermite lam k)|
              ≤ ∑ _α : Fin J₀, (qHermiteConst lam ^ 2 * ((k : ℝ) + 1) * ((p : ℝ) + 1)) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
                rw [abs_mul]
                exact (mul_le_mul (orthoQHermite_abs_le hl p (coarseCentroid_mem hl hJ₀ α))
                  (cellProbAvg_abs_le hl hJ₀ α (by positivity) (orthoQHermite_continuous lam k).aestronglyMeasurable
                    fun x hx => orthoQHermite_abs_le hl k (coarseCellSet_subset_Icc hl hJ₀ α hx))
                  (abs_nonneg _) (by positivity)).trans_eq (by ring)
            _ = (J₀ : ℝ) * (qHermiteConst lam ^ 2 * ((k : ℝ) + 1) * ((p : ℝ) + 1)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc _ ≤ 1 * ((J₀ : ℝ)⁻¹ * ((J₀ : ℝ) * (qHermiteConst lam ^ 2 * ((k : ℝ) + 1) * ((p : ℝ) + 1)))) :=
              mul_le_mul (hpm_abs_le1 k) (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity) zero_le_one
          _ = _ := by field_simp [hJ₀p.ne']
      calc ‖F p n‖ * |(poissonMehlerEigen τ b k - Real.exp (-τ)) * ((J₀ : ℝ)⁻¹ * ∑ α : Fin J₀,
              orthoQHermite lam p (coarseCentroid hl hJ₀ α) * cellProbAvg hl hJ₀ α (orthoQHermite lam k))| * |tripleQH hl k n m|
          ≤ ‖F p n‖ * (qHermiteConst lam ^ 2 * ((k : ℝ) + 1) * ((p : ℝ) + 1)) * |tripleQH hl k n m| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (abs_nonneg _)
        _ = _ := by ring
    simp_rw [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum hsum_p]
    refine tsum_congr fun p => ?_
    unfold pmCellCoeff
    have hreal : ∑ k ∈ Finset.range (m + n + 1),
        (poissonMehlerEigen τ b k - Real.exp (-τ)) *
          ((J₀ : ℝ)⁻¹ * ∑ α : Fin J₀, orthoQHermite lam p (coarseCentroid hl hJ₀ α) *
            cellProbAvg hl hJ₀ α (orthoQHermite lam k)) * tripleQH hl k n m =
        ∑ α : Fin J₀, orthoQHermite lam p (coarseCentroid hl hJ₀ α) *
          ∑ k ∈ Finset.range (m + n + 1), tripleQH hl m n k * (poissonMehlerEigen τ b k - Real.exp (-τ)) *
            (J₀ : ℝ)⁻¹ * cellProbAvg hl hJ₀ α (orthoQHermite lam k) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun k _ => ?_
      rw [tripleQH_comm12 hl k n m, tripleQH_comm23 hl n k m, tripleQH_comm12 hl n m k]; ring
    have : (∑ k ∈ Finset.range (m + n + 1), (((poissonMehlerEigen τ b k - Real.exp (-τ)) *
        ((J₀ : ℝ)⁻¹ * ∑ α : Fin J₀, orthoQHermite lam p (coarseCentroid hl hJ₀ α) *
          cellProbAvg hl hJ₀ α (orthoQHermite lam k)) : ℝ) : ℂ) * ((tripleQH hl k n m : ℝ) : ℂ)) =
        ((∑ k ∈ Finset.range (m + n + 1), (poissonMehlerEigen τ b k - Real.exp (-τ)) *
          ((J₀ : ℝ)⁻¹ * ∑ α : Fin J₀, orthoQHermite lam p (coarseCentroid hl hJ₀ α) *
            cellProbAvg hl hJ₀ α (orthoQHermite lam k)) * tripleQH hl k n m : ℝ) : ℂ) := by
      push_cast; rfl
    rw [show (∑ k ∈ Finset.range (m + n + 1), F p n * (((poissonMehlerEigen τ b k - Real.exp (-τ)) *
        ((J₀ : ℝ)⁻¹ * ∑ α : Fin J₀, orthoQHermite lam p (coarseCentroid hl hJ₀ α) *
          cellProbAvg hl hJ₀ α (orthoQHermite lam k)) : ℝ) : ℂ) * ((tripleQH hl k n m : ℝ) : ℂ)) =
        F p n * ∑ k ∈ Finset.range (m + n + 1), (((poissonMehlerEigen τ b k - Real.exp (-τ)) *
          ((J₀ : ℝ)⁻¹ * ∑ α : Fin J₀, orthoQHermite lam p (coarseCentroid hl hJ₀ α) *
            cellProbAvg hl hJ₀ α (orthoQHermite lam k)) : ℝ) : ℂ) * ((tripleQH hl k n m : ℝ) : ℂ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
    rw [this, hreal]
  -- Bound `v_fine` using `sum_wtPM_pos_mul_e_mul_e_sub_pmCellCoeff_interp` + `hs2_weighted_l1_le`!
  have hvf_pt : ∀ m : ℕ, m ≤ h →
      ‖v_fine m‖ ≤ 2 * qHermiteConst lam * C_int * ((m : ℝ) + 1) ^ 3 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) * hs2Norm s F := fun m hm => by
    dsimp only [v_fine]; rw [hsum_v m hm]; unfold opN; rw [if_pos hm]
    have hfl2 := hs2_weighted_l1_le (d₁ := 2) (d₂ := 2) (by omega) (by omega) hF
    have hlhs : (∑ α : Fin J₀, ∑ a : Fin J, ((wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) *
          hs2Eval lam F (coarseCentroid hl hJ₀ α) (newCellRep hl hJ a) *
          ((orthoQHermite lam m (newCellRep hl hJ a) : ℝ) : ℂ)) =
        ∑' q : ℕ × ℕ, F q.1 q.2 *
          ((∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) *
            ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
              orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam q.2 (newCellRep hl hJ a) : ℝ) : ℂ) := by
      have hsum_ev : ∀ α : Fin J₀, ∀ a : Fin J, Summable (fun q : ℕ × ℕ =>
          ((wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) *
            (F q.1 q.2 * ((orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) : ℝ) : ℂ) *
              ((orthoQHermite lam q.2 (newCellRep hl hJ a) : ℝ) : ℂ)) *
            ((orthoQHermite lam m (newCellRep hl hJ a) : ℝ) : ℂ)) := fun α a => by
        have hbase : Summable (fun q : ℕ × ℕ =>
            F q.1 q.2 * ((orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) : ℝ) : ℂ) *
              ((orthoQHermite lam q.2 (newCellRep hl hJ a) : ℝ) : ℂ)) := by
          refine Summable.of_norm_bounded (hfl2.1.mul_left (qHermiteConst lam ^ 2)) fun q => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          have h1 := orthoQHermite_abs_le hl q.1 (coarseCentroid_mem hl hJ₀ α)
          have h2 := orthoQHermite_abs_le hl q.2 (newCellRep_mem hl hJ a)
          have hq1 : ((q.1 : ℝ) + 1) ≤ ((q.1 : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) q.1]
          have hq2 : ((q.2 : ℝ) + 1) ≤ ((q.2 : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) q.2]
          calc ‖F q.1 q.2‖ * |orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α)| * |orthoQHermite lam q.2 (newCellRep hl hJ a)|
              ≤ ‖F q.1 q.2‖ * (qHermiteConst lam * ((q.1 : ℝ) + 1)) * (qHermiteConst lam * ((q.2 : ℝ) + 1)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2 (abs_nonneg _) (by positivity)
            _ = qHermiteConst lam ^ 2 * (((q.1 : ℝ) + 1) * ((q.2 : ℝ) + 1) * ‖F q.1 q.2‖) := by ring
            _ ≤ qHermiteConst lam ^ 2 * (((q.1 : ℝ) + 1) ^ 2 * ((q.2 : ℝ) + 1) ^ 2 * ‖F q.1 q.2‖) := by gcongr
        exact (hbase.mul_left ((wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ)).mul_right
          ((orthoQHermite lam m (newCellRep hl hJ a) : ℝ) : ℂ)
      have h1 : ∀ α : Fin J₀, ∀ a : Fin J, ((wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) *
            hs2Eval lam F (coarseCentroid hl hJ₀ α) (newCellRep hl hJ a) *
            ((orthoQHermite lam m (newCellRep hl hJ a) : ℝ) : ℂ) =
          ∑' q : ℕ × ℕ, ((wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) *
            (F q.1 q.2 * ((orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) : ℝ) : ℂ) *
              ((orthoQHermite lam q.2 (newCellRep hl hJ a) : ℝ) : ℂ)) *
            ((orthoQHermite lam m (newCellRep hl hJ a) : ℝ) : ℂ) := fun α a => by
        unfold hs2Eval; rw [← tsum_mul_left, ← tsum_mul_right]
      simp_rw [h1]
      have h2 : ∀ α : Fin J₀, (∑ a : Fin J, ∑' q : ℕ × ℕ, ((wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) *
            (F q.1 q.2 * ((orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) : ℝ) : ℂ) *
              ((orthoQHermite lam q.2 (newCellRep hl hJ a) : ℝ) : ℂ)) *
            ((orthoQHermite lam m (newCellRep hl hJ a) : ℝ) : ℂ)) =
          ∑' q : ℕ × ℕ, ∑ a : Fin J, ((wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) *
            (F q.1 q.2 * ((orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) : ℝ) : ℂ) *
              ((orthoQHermite lam q.2 (newCellRep hl hJ a) : ℝ) : ℂ)) *
            ((orthoQHermite lam m (newCellRep hl hJ a) : ℝ) : ℂ) := fun α =>
        (Summable.tsum_finsetSum fun a _ => hsum_ev α a).symm
      simp_rw [h2]
      rw [← Summable.tsum_finsetSum fun α _ => summable_sum fun a _ => hsum_ev α a]
      refine tsum_congr fun q => ?_; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hlhs]
    have hsum1 : Summable (fun q : ℕ × ℕ => F q.1 q.2 *
        ((∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) *
          ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
            orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam q.2 (newCellRep hl hJ a) : ℝ) : ℂ)) := by
      refine Summable.of_norm_bounded (hfl2.1.mul_left (qHermiteConst lam ^ 3 * ((m : ℝ) + 1))) fun q => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hα_bd : |∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) *
          ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
            orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam q.2 (newCellRep hl hJ a)| ≤
          qHermiteConst lam ^ 3 * ((m : ℝ) + 1) * ((q.1 : ℝ) + 1) * ((q.2 : ℝ) + 1) := by
        calc |∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) *
              ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
                orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam q.2 (newCellRep hl hJ a)|
            ≤ ∑ _α : Fin J₀, (qHermiteConst lam * ((q.1 : ℝ) + 1)) *
                ((J₀ : ℝ)⁻¹ * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((q.2 : ℝ) + 1))) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
              rw [abs_mul]
              have h1 := orthoQHermite_abs_le hl q.1 (coarseCentroid_mem hl hJ₀ α)
              have h2 : |∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) * orthoQHermite lam m (newCellRep hl hJ a) *
                  orthoQHermite lam q.2 (newCellRep hl hJ a)| ≤ (J₀ : ℝ)⁻¹ * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((q.2 : ℝ) + 1)) := by
                calc |∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) * orthoQHermite lam m (newCellRep hl hJ a) *
                      orthoQHermite lam q.2 (newCellRep hl hJ a)|
                    ≤ ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
                        (qHermiteConst lam * ((m : ℝ) + 1)) * (qHermiteConst lam * ((q.2 : ℝ) + 1)) := by
                      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
                      rw [abs_mul, abs_mul, abs_of_nonneg (wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb (α, a))]
                      exact mul_le_mul (mul_le_mul_of_nonneg_left (orthoQHermite_abs_le hl m (newCellRep_mem hl hJ a))
                        (wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb (α, a)))
                        (orthoQHermite_abs_le hl q.2 (newCellRep_mem hl hJ a)) (abs_nonneg _)
                        (mul_nonneg (wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb (α, a)) (by positivity))
                  _ = (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a)) * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((q.2 : ℝ) + 1)) := by
                      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
                  _ ≤ (J₀ : ℝ)⁻¹ * (qHermiteConst lam ^ 2 * ((m : ℝ) + 1) * ((q.2 : ℝ) + 1)) :=
                      mul_le_mul_of_nonneg_right (wtPM_pos_sum_new_le hl hJ₀ hJ hτ0 hb α) (by positivity)
              exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = qHermiteConst lam ^ 3 * ((m : ℝ) + 1) * ((q.1 : ℝ) + 1) * ((q.2 : ℝ) + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hJ₀p.ne']
      have hq1 : ((q.1 : ℝ) + 1) ≤ ((q.1 : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) q.1]
      have hq2 : ((q.2 : ℝ) + 1) ≤ ((q.2 : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) q.2]
      calc ‖F q.1 q.2‖ * |∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) *
              ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
                orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam q.2 (newCellRep hl hJ a)|
          ≤ ‖F q.1 q.2‖ * (qHermiteConst lam ^ 3 * ((m : ℝ) + 1) * ((q.1 : ℝ) + 1) * ((q.2 : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hα_bd (norm_nonneg _)
        _ = qHermiteConst lam ^ 3 * ((m : ℝ) + 1) * (((q.1 : ℝ) + 1) * ((q.2 : ℝ) + 1) * ‖F q.1 q.2‖) := by ring
        _ ≤ qHermiteConst lam ^ 3 * ((m : ℝ) + 1) * (((q.1 : ℝ) + 1) ^ 2 * ((q.2 : ℝ) + 1) ^ 2 * ‖F q.1 q.2‖) := by gcongr
    have hdiff_pt : ∀ q : ℕ × ℕ,
        ‖F q.1 q.2 * ((∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) *
            ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
              orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam q.2 (newCellRep hl hJ a) : ℝ) : ℂ) -
         F q.1 q.2 * ((∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) *
            pmCellCoeff hl hJ₀ τ b α m q.2 : ℝ) : ℂ)‖ ≤
          (qHermiteConst lam * C_int * ((m : ℝ) + 1) ^ 3 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ)) *
            (((q.1 : ℝ) + 1) ^ 2 * ((q.2 : ℝ) + 1) ^ 2 * ‖F q.1 q.2‖) := fun q => by
      rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Finset.sum_sub_distrib]
      have hα_d : |∑ α : Fin J₀, (orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) *
            ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
              orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam q.2 (newCellRep hl hJ a) -
            orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) * pmCellCoeff hl hJ₀ τ b α m q.2)| ≤
          qHermiteConst lam * C_int * ((m : ℝ) + 1) ^ 3 * ((q.1 : ℝ) + 1) * ((q.2 : ℝ) + 1) ^ 2 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) := by
        calc |∑ α : Fin J₀, (orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) *
              ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
                orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam q.2 (newCellRep hl hJ a) -
              orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) * pmCellCoeff hl hJ₀ τ b α m q.2)|
            ≤ ∑ _α : Fin J₀, (qHermiteConst lam * ((q.1 : ℝ) + 1)) *
                ((J₀ : ℝ)⁻¹ * (C_int * ((m : ℝ) + 1) ^ 3 * ((q.2 : ℝ) + 1) ^ 2 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ))) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
              rw [← mul_sub, abs_mul]
              have h1 := orthoQHermite_abs_le hl q.1 (coarseCentroid_mem hl hJ₀ α)
              have h2 : |∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) * orthoQHermite lam m (newCellRep hl hJ a) *
                  orthoQHermite lam q.2 (newCellRep hl hJ a) - pmCellCoeff hl hJ₀ τ b α m q.2| ≤
                  (J₀ : ℝ)⁻¹ * (C_int * ((m : ℝ) + 1) ^ 3 * ((q.2 : ℝ) + 1) ^ 2 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ)) := by
                have hi := sum_wtPM_pos_mul_e_mul_e_sub_pmCellCoeff_interp hl hJ₀ hJ hτ0 hb α m q.2
                rw [← mul_sub, abs_mul, abs_of_pos hJ₀p] at hi
                have heq : |∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) * orthoQHermite lam m (newCellRep hl hJ a) *
                    orthoQHermite lam q.2 (newCellRep hl hJ a) - pmCellCoeff hl hJ₀ τ b α m q.2| =
                    (J₀ : ℝ)⁻¹ * ((J₀ : ℝ) * |∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) * orthoQHermite lam m (newCellRep hl hJ a) *
                    orthoQHermite lam q.2 (newCellRep hl hJ a) - pmCellCoeff hl hJ₀ τ b α m q.2|) := by field_simp [hJ₀p.ne']
                rw [heq]
                exact mul_le_mul_of_nonneg_left hi (by positivity)
              exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = qHermiteConst lam * C_int * ((m : ℝ) + 1) ^ 3 * ((q.1 : ℝ) + 1) * ((q.2 : ℝ) + 1) ^ 2 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hJ₀p.ne']
      have hq1 : ((q.1 : ℝ) + 1) ≤ ((q.1 : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) q.1]
      calc ‖F q.1 q.2‖ * |∑ α : Fin J₀, (orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) *
              ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
                orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam q.2 (newCellRep hl hJ a) -
              orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) * pmCellCoeff hl hJ₀ τ b α m q.2)|
          ≤ ‖F q.1 q.2‖ * (qHermiteConst lam * C_int * ((m : ℝ) + 1) ^ 3 * ((q.1 : ℝ) + 1) * ((q.2 : ℝ) + 1) ^ 2 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hα_d (norm_nonneg _)
        _ ≤ ‖F q.1 q.2‖ * (qHermiteConst lam * C_int * ((m : ℝ) + 1) ^ 3 * ((q.1 : ℝ) + 1) ^ 2 * ((q.2 : ℝ) + 1) ^ 2 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ)) := by
            have := coarseMeshDiam_nonneg hl hJ; gcongr
        _ = _ := by ring
    have hmaj := hfl2.1.mul_left (qHermiteConst lam * C_int * ((m : ℝ) + 1) ^ 3 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ))
    have hsum_d : Summable (fun q : ℕ × ℕ => F q.1 q.2 * ((∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) *
          ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
            orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam q.2 (newCellRep hl hJ a) : ℝ) : ℂ) -
        F q.1 q.2 * ((∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) *
          pmCellCoeff hl hJ₀ τ b α m q.2 : ℝ) : ℂ)) :=
      Summable.of_norm_bounded hmaj hdiff_pt
    have hsum2 : Summable (fun q : ℕ × ℕ => F q.1 q.2 *
        ((∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) * pmCellCoeff hl hJ₀ τ b α m q.2 : ℝ) : ℂ)) :=
      (hsum1.sub hsum_d).congr fun q => by ring
    rw [← hsum1.tsum_sub hsum2]
    have hts_norm : Summable (fun q : ℕ × ℕ => ‖F q.1 q.2 * ((∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) *
          ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
            orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam q.2 (newCellRep hl hJ a) : ℝ) : ℂ) -
        F q.1 q.2 * ((∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) *
          pmCellCoeff hl hJ₀ τ b α m q.2 : ℝ) : ℂ)‖) :=
      hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hdiff_pt
    calc ‖∑' q : ℕ × ℕ, (F q.1 q.2 * ((∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) *
            ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
              orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam q.2 (newCellRep hl hJ a) : ℝ) : ℂ) -
          F q.1 q.2 * ((∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) *
            pmCellCoeff hl hJ₀ τ b α m q.2 : ℝ) : ℂ))‖
        ≤ ∑' q : ℕ × ℕ, ‖F q.1 q.2 * ((∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) *
            ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) *
              orthoQHermite lam m (newCellRep hl hJ a) * orthoQHermite lam q.2 (newCellRep hl hJ a) : ℝ) : ℂ) -
          F q.1 q.2 * ((∑ α : Fin J₀, orthoQHermite lam q.1 (coarseCentroid hl hJ₀ α) *
            pmCellCoeff hl hJ₀ τ b α m q.2 : ℝ) : ℂ)‖ := norm_tsum_le_tsum_norm hts_norm
      _ ≤ ∑' q : ℕ × ℕ, (qHermiteConst lam * C_int * ((m : ℝ) + 1) ^ 3 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ)) *
            (((q.1 : ℝ) + 1) ^ 2 * ((q.2 : ℝ) + 1) ^ 2 * ‖F q.1 q.2‖) :=
          Summable.tsum_le_tsum hdiff_pt hts_norm hmaj
      _ = (qHermiteConst lam * C_int * ((m : ℝ) + 1) ^ 3 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ)) *
            ∑' q : ℕ × ℕ, ((q.1 : ℝ) + 1) ^ 2 * ((q.2 : ℝ) + 1) ^ 2 * ‖F q.1 q.2‖ := tsum_mul_left
      _ ≤ (qHermiteConst lam * C_int * ((m : ℝ) + 1) ^ 3 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ)) * (2 * hs2Norm s F) :=
          mul_le_mul_of_nonneg_left hfl2.2 (by have := coarseMeshDiam_nonneg hl hJ; positivity)
      _ = _ := by ring
  have hvf_hs1 : IsHs1 s v_fine ∧
      hs1Norm s v_fine ≤ 2 * qHermiteConst lam * C_int * ((h : ℝ) + 1) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) * hs2Norm s F := by
    have hvf_zero : ∀ m : ℕ, m ∉ Finset.range (h + 1) → v_fine m = 0 := fun m hm => by
      dsimp only [v_fine, v_nat, v_c1, v_c2]
      rw [hfin_supp m hm, if_neg (by simp [Finset.mem_range] at hm; omega),
        if_neg (by simp [Finset.mem_range] at hm; omega), if_neg (by simp [Finset.mem_range] at hm; omega)]
      simp
    have his : IsHs1 s v_fine := summable_of_ne_finset_zero (s := Finset.range (h + 1)) fun m hm => by rw [hvf_zero m hm]; simp
    refine ⟨his, ?_⟩
    have hsq : hs1NormSq s v_fine ≤
        (2 * qHermiteConst lam * C_int * ((h : ℝ) + 1) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) * hs2Norm s F) ^ 2 := by
      unfold hs1NormSq
      rw [tsum_eq_sum (s := Finset.range (h + 1)) fun m hm => by rw [hvf_zero m hm]; simp]
      calc ∑ m ∈ Finset.range (h + 1), ((m : ℝ) + 1) ^ (2 * s) * ‖v_fine m‖ ^ 2
          ≤ ∑ m ∈ Finset.range (h + 1), ((h : ℝ) + 1) ^ (2 * s) *
              (2 * qHermiteConst lam * C_int * ((h : ℝ) + 1) ^ 3 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) * hs2Norm s F) ^ 2 := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmh : m ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            have hmle : ((m : ℝ) + 1) ≤ (h : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmh
            have hpt := (hvf_pt m hmh).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmle 3) (by positivity))
                (Real.rpow_nonneg (coarseMeshDiam_nonneg hl hJ) _)) (hs2Norm_nonneg s F))
            exact mul_le_mul (pow_le_pow_left₀ (by positivity) hmle (2 * s))
              (pow_le_pow_left₀ (norm_nonneg _) hpt 2) (sq_nonneg _) (by positivity)
        _ = ((h : ℝ) + 1) * (((h : ℝ) + 1) ^ (2 * s) *
              (2 * qHermiteConst lam * C_int * ((h : ℝ) + 1) ^ 3 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) * hs2Norm s F) ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
        _ ≤ ((h : ℝ) + 1) ^ 2 * (((h : ℝ) + 1) ^ (2 * s) *
              (2 * qHermiteConst lam * C_int * ((h : ℝ) + 1) ^ 3 * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) * hs2Norm s F) ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith [Nat.cast_nonneg (α := ℝ) h]
        _ = _ := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
              ← pow_mul, ← pow_mul, show (s + 4) * 2 = 2 + 2 * s + 6 by omega, pow_add, pow_add]; ring
    have hnn_vf : 0 ≤ 2 * qHermiteConst lam * C_int * ((h : ℝ) + 1) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) * hs2Norm s F :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hBq.le) hCint.le)
        (pow_nonneg (by positivity) _)) (Real.rpow_nonneg (coarseMeshDiam_nonneg hl hJ) _)) (hs2Norm_nonneg s F)
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hnn_vf)
  -- Combine all 4 pieces via `hs1_tri`!
  have ht1 := hs1_tri hvn.1 hvc1.1
  have ht2 := hs1_tri ht1.1 hvc2.1
  have ht3 := hs1_tri ht2.1 hvf_hs1.1
  have heq_op : opN hl hJ₀ hJ τ b h F = fun m => ((v_nat m + v_c1 m) + v_c2 m) + v_fine m :=
    funext fun m => by dsimp only [v_fine]; ring
  rw [heq_op]
  have hb_nat : hs1Norm s v_nat ≤ hs1AlgConst lam s * hs2Norm s F :=
    hvn.2.trans (hd_nat.2.trans (mul_le_mul_of_nonneg_left hGnat.2 (hs1AlgConst_pos hl s).le))
  have hb_c1 : hs1Norm s v_c1 ≤
      (hs1AlgConst lam s * Real.sqrt 2 * C_c1 * Real.sqrt Cp2) * (τ * b) ^ (-(s + 2 : ℤ)) *
        (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ) * hs2Norm s F :=
    hvc1.2.trans (hd_c1.2.trans ((mul_le_mul_of_nonneg_left hGc1.2 (hs1AlgConst_pos hl s).le).trans_eq (by ring)))
  have hb_c2 : hs1Norm s v_c2 ≤
      (hs1AlgConst lam s * Real.sqrt 2 * C_c2 * Real.sqrt Cp4) * (τ * b) ^ (-(s + 3 : ℤ)) *
        coarseMeshDiam hl hJ₀ * hs2Norm s F :=
    hvc2.2.trans (hd_c2.2.trans ((mul_le_mul_of_nonneg_left hGc2.2 (hs1AlgConst_pos hl s).le).trans_eq (by ring)))
  calc hs1Norm s (fun m => v_nat m + v_c1 m + v_c2 m + v_fine m)
      ≤ hs1Norm s (fun m => v_nat m + v_c1 m + v_c2 m) + hs1Norm s v_fine := ht3.2
    _ ≤ (hs1Norm s (fun m => v_nat m + v_c1 m) + hs1Norm s v_c2) + hs1Norm s v_fine :=
        add_le_add ht2.2 le_rfl
    _ ≤ ((hs1Norm s v_nat + hs1Norm s v_c1) + hs1Norm s v_c2) + hs1Norm s v_fine :=
        add_le_add (add_le_add ht1.2 le_rfl) le_rfl
    _ ≤ ((hs1AlgConst lam s * hs2Norm s F +
          (hs1AlgConst lam s * Real.sqrt 2 * C_c1 * Real.sqrt Cp2) * (τ * b) ^ (-(s + 2 : ℤ)) *
            (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ) * hs2Norm s F) +
          (hs1AlgConst lam s * Real.sqrt 2 * C_c2 * Real.sqrt Cp4) * (τ * b) ^ (-(s + 3 : ℤ)) *
            coarseMeshDiam hl hJ₀ * hs2Norm s F) +
          2 * qHermiteConst lam * C_int * ((h : ℝ) + 1) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) * hs2Norm s F :=
        add_le_add (add_le_add (add_le_add hb_nat hb_c1) hb_c2) hvf_hs1.2
    _ = _ := by ring

end TransportOperatorsMN

/-! ### Section 4: Universal `HsK` Pullback, Freeze, and `HeadIdx4` Embeddings -/

section HsKPullbackAndHead4

/-- Pullback of an `m`-variable `HsK` function `F : (Fin m → ℕ) → ℂ` along ANY map
`φ : Fin m → Fin k` (arbitrary permutations, diagonal restrictions, projections, and cactus assignments!). -/
def hsKPullback {lam : ℝ} (hl : 0 < lam) {k : ℕ} :
    {m : ℕ} → (Fin m → Fin k) → ((Fin m → ℕ) → ℂ) → ((Fin k → ℕ) → ℂ)
  | 0, _, F => hsKConst (F Fin.elim0)
  | m + 1, φ, F =>
    let G (a : ℕ) (n : Fin k → ℕ) : ℂ := hsKPullback hl (fun i : Fin m => φ i.succ) (fun t => F (Fin.cons a t)) n
    let H (n : Fin (k + 1) → ℕ) : ℂ := G (n 0) (fun j => n j.succ)
    -- Swap coord `1` with `(φ 0).succ`, merge `(0, 1)` into `0`, then swap `0` back to `φ 0`!
    let e1 : Fin (k + 1) ≃ Fin (k + 1) := Equiv.swap (1 : Fin (k + 1)) (φ 0).succ
    -- Wait: we need `k ≥ 1` for `φ 0 : Fin k` to exist! Extract `k = k' + 1` via `Fin.cases` or `match k`!
    fun n =>
      match k, φ, n with
      | 0, φ, _ => (Fin.elim0 (φ 0))
      | k' + 1, φ, n =>
        let e_in : Fin (k' + 2) ≃ Fin (k' + 2) := Equiv.swap (1 : Fin (k' + 2)) (φ 0).succ
        let e_out : Fin (k' + 1) ≃ Fin (k' + 1) := Equiv.swap (0 : Fin (k' + 1)) (φ 0)
        hsKReindex e_out (hsKMerge01 hl (hsKReindex e_in (fun n' =>
          hsKPullback hl (fun i : Fin m => φ i.succ) (fun t => F (Fin.cons (n' 0) t)) (fun j => n' j.succ)))) n

theorem hsK_pullback_bound {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 3 ≤ s) :
    ∀ {m : ℕ} (φ : Fin m → Fin k) {F : (Fin m → ℕ) → ℂ}, IsHsK s F →
      IsHsK s (hsKPullback hl φ F) ∧
      hsKNorm s (hsKPullback hl φ F) ≤ (hs1AlgConst lam s) ^ m * hsKNorm s F := by
  intro m
  induction m with
  | zero =>
    intro φ F _
    have hc := hsK_const s k (F Fin.elim0)
    have hF0 : hsKNorm s F = ‖F Fin.elim0‖ := by
      haveI : Unique (Fin 0 → ℕ) := inferInstance
      unfold hsKNorm hsKNormSq
      rw [tsum_eq_single (default : Fin 0 → ℕ) fun x hx => (hx (Subsingleton.elim _ _)).elim]
      have hw : hsKWeight s (default : Fin 0 → ℕ) = 1 := by unfold hsKWeight; simp
      have hd : (default : Fin 0 → ℕ) = Fin.elim0 := Subsingleton.elim _ _
      rw [hw, hd, one_mul, Real.sqrt_sq (norm_nonneg _)]
    refine ⟨hc.1, ?_⟩
    simp [hsKPullback, hF0, hc.2]
  | succ m ih =>
    intro φ F hF
    cases k with
    | zero => exact Fin.elim0 (φ 0)
    | succ k' =>
      let E := finConsNatEquiv m
      have hwt : ∀ (a : ℕ) (t : Fin m → ℕ), hsKWeight s (Fin.cons a t) = ((a : ℝ) + 1) ^ (2 * s) * hsKWeight s t := fun a t => by
        unfold hsKWeight; rw [Fin.prod_univ_succ]; simp
      have hFp : Summable (fun p : ℕ × (Fin m → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2)) := by
        have hrew : (fun p : ℕ × (Fin m → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2)) =
            (fun n : Fin (m + 1) → ℕ => hsKWeight s n * ‖F n‖ ^ 2) ∘ E.symm := by
          funext p; dsimp only [Function.comp_apply, E, finConsNatEquiv]
          change ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2) =
            hsKWeight s (Fin.cons p.1 p.2) * ‖F (Fin.cons p.1 p.2)‖ ^ 2
          rw [hwt]; ring
        rw [hrew]; exact hF.comp_injective E.symm.injective
      have hsp := (summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.2; positivity)).mp hFp
      have hslice : ∀ a : ℕ, IsHsK s (fun t => F (Fin.cons a t)) := fun a =>
        ((hsp.1 a).mul_left (((a : ℝ) + 1) ^ (2 * s))⁻¹).congr fun t => by
          dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      let H (n' : Fin (k' + 2) → ℕ) : ℂ :=
        hsKPullback hl (fun i : Fin m => φ i.succ) (fun t => F (Fin.cons (n' 0) t)) (fun j => n' j.succ)
      let Ek := finConsNatEquiv (k' + 1)
      have hH_prod : Summable (fun p : ℕ × (Fin (k' + 1) → ℕ) =>
          ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖hsKPullback hl (fun i : Fin m => φ i.succ) (fun t => F (Fin.cons p.1 t)) p.2‖ ^ 2)) := by
        rw [summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.2; positivity)]
        refine ⟨fun a => (ih (fun i => φ i.succ) (hslice a)).1.mul_left (((a : ℝ) + 1) ^ (2 * s)), ?_⟩
        refine (hsp.2.mul_left (((hs1AlgConst lam s) ^ m) ^ 2)).of_nonneg_of_le (fun _ => tsum_nonneg fun p => by
          have := hsKWeight_pos s p; positivity) fun a => ?_
        dsimp only; rw [tsum_mul_left, tsum_mul_left]
        let Pa := hsKPullback hl (fun i : Fin m => φ i.succ) (fun t => F (Fin.cons a t))
        have h1 : hsKNorm s Pa ≤ (hs1AlgConst lam s) ^ m * hsKNorm s (fun t => F (Fin.cons a t)) :=
          (ih (fun i => φ i.succ) (hslice a)).2
        have hsq : hsKNormSq s Pa ≤ ((hs1AlgConst lam s) ^ m) ^ 2 * hsKNormSq s (fun t => F (Fin.cons a t)) := by
          calc hsKNormSq s Pa = hsKNorm s Pa ^ 2 := (Real.sq_sqrt (hsKNormSq_nonneg s Pa)).symm
            _ ≤ ((hs1AlgConst lam s) ^ m * hsKNorm s (fun t => F (Fin.cons a t))) ^ 2 :=
                pow_le_pow_left₀ (hsKNorm_nonneg s Pa) h1 2
            _ = ((hs1AlgConst lam s) ^ m) ^ 2 * hsKNormSq s (fun t => F (Fin.cons a t)) := by
                unfold hsKNorm; rw [mul_pow, Real.sq_sqrt (hsKNormSq_nonneg s (fun t => F (Fin.cons a t)))]
        calc ((a : ℝ) + 1) ^ (2 * s) * hsKNormSq s Pa
            ≤ ((a : ℝ) + 1) ^ (2 * s) * (((hs1AlgConst lam s) ^ m) ^ 2 * hsKNormSq s (fun t => F (Fin.cons a t))) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = ((hs1AlgConst lam s) ^ m) ^ 2 * (((a : ℝ) + 1) ^ (2 * s) * ∑' t : Fin m → ℕ, hsKWeight s t * ‖F (Fin.cons a t)‖ ^ 2) := by
              unfold hsKNormSq; ring
      have hrew_H : (fun n' : Fin (k' + 2) → ℕ => hsKWeight s n' * ‖H n'‖ ^ 2) =
          (fun p : ℕ × (Fin (k' + 1) → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) *
            (hsKWeight s p.2 * ‖hsKPullback hl (fun i : Fin m => φ i.succ) (fun t => F (Fin.cons p.1 t)) p.2‖ ^ 2)) ∘ Ek := by
        funext n'
        have hEk : Ek n' = (n' 0, fun j => n' j.succ) := rfl
        have hw : hsKWeight s n' = ((n' 0 : ℝ) + 1) ^ (2 * s) * hsKWeight s (fun j => n' j.succ) := by
          unfold hsKWeight; rw [Fin.prod_univ_succ]
        simp only [Function.comp_apply, hEk, H]; rw [hw]; ring
      have hH_hs : IsHsK s H ∧ hsKNorm s H ≤ (hs1AlgConst lam s) ^ m * hsKNorm s F := by
        refine ⟨by unfold IsHsK; rw [hrew_H]; exact hH_prod.comp_injective Ek.injective, ?_⟩
        have hsq : hsKNormSq s H ≤ ((hs1AlgConst lam s) ^ m * hsKNorm s F) ^ 2 := by
          unfold hsKNormSq
          rw [hrew_H]
          change (∑' n' : Fin (k' + 2) → ℕ, (((Ek n').1 : ℝ) + 1) ^ (2 * s) *
            (hsKWeight s (Ek n').2 * ‖hsKPullback hl (fun i : Fin m => φ i.succ) (fun t => F (Fin.cons (Ek n').1 t)) (Ek n').2‖ ^ 2)) ≤ _
          rw [Equiv.tsum_eq Ek (fun p => ((p.1 : ℝ) + 1) ^ (2 * s) *
            (hsKWeight s p.2 * ‖hsKPullback hl (fun i : Fin m => φ i.succ) (fun t => F (Fin.cons p.1 t)) p.2‖ ^ 2)),
            hH_prod.tsum_prod]
          have hF_eq : hsKNormSq s F = ∑' a : ℕ, ∑' t : Fin m → ℕ, ((a : ℝ) + 1) ^ (2 * s) * (hsKWeight s t * ‖F (Fin.cons a t)‖ ^ 2) := by
            unfold hsKNormSq; rw [← Equiv.tsum_eq E.symm]
            have hcon : (∑' p : ℕ × (Fin m → ℕ), hsKWeight s (E.symm p) * ‖F (E.symm p)‖ ^ 2) =
                ∑' p : ℕ × (Fin m → ℕ), ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2) :=
              tsum_congr fun p => by
                have he : E.symm p = Fin.cons p.1 p.2 := rfl
                rw [he, hwt]; ring
            rw [hcon, hFp.tsum_prod]
          calc _ ≤ ∑' a : ℕ, ((hs1AlgConst lam s) ^ m) ^ 2 * ∑' t : Fin m → ℕ, ((a : ℝ) + 1) ^ (2 * s) * (hsKWeight s t * ‖F (Fin.cons a t)‖ ^ 2) := by
                refine Summable.tsum_le_tsum (fun a => ?_)
                  ((summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.2; positivity)).mp hH_prod).2
                  (hsp.2.mul_left (((hs1AlgConst lam s) ^ m) ^ 2))
                dsimp only; rw [tsum_mul_left, tsum_mul_left]
                let Pa := hsKPullback hl (fun i : Fin m => φ i.succ) (fun t => F (Fin.cons a t))
                have h1 : hsKNorm s Pa ≤ (hs1AlgConst lam s) ^ m * hsKNorm s (fun t => F (Fin.cons a t)) :=
                  (ih (fun i => φ i.succ) (hslice a)).2
                have hsq1 : hsKNormSq s Pa ≤ ((hs1AlgConst lam s) ^ m) ^ 2 * hsKNormSq s (fun t => F (Fin.cons a t)) := by
                  calc hsKNormSq s Pa = hsKNorm s Pa ^ 2 := (Real.sq_sqrt (hsKNormSq_nonneg s Pa)).symm
                    _ ≤ ((hs1AlgConst lam s) ^ m * hsKNorm s (fun t => F (Fin.cons a t))) ^ 2 :=
                        pow_le_pow_left₀ (hsKNorm_nonneg s Pa) h1 2
                    _ = ((hs1AlgConst lam s) ^ m) ^ 2 * hsKNormSq s (fun t => F (Fin.cons a t)) := by
                        unfold hsKNorm; rw [mul_pow, Real.sq_sqrt (hsKNormSq_nonneg s (fun t => F (Fin.cons a t)))]
                calc ((a : ℝ) + 1) ^ (2 * s) * hsKNormSq s Pa
                    ≤ ((a : ℝ) + 1) ^ (2 * s) * (((hs1AlgConst lam s) ^ m) ^ 2 * hsKNormSq s (fun t => F (Fin.cons a t))) :=
                      mul_le_mul_of_nonneg_left hsq1 (by positivity)
                  _ = ((hs1AlgConst lam s) ^ m) ^ 2 * (((a : ℝ) + 1) ^ (2 * s) * ∑' t : Fin m → ℕ, hsKWeight s t * ‖F (Fin.cons a t)‖ ^ 2) := by
                      unfold hsKNormSq; ring
            _ = ((hs1AlgConst lam s) ^ m) ^ 2 * hsKNormSq s F := by rw [tsum_mul_left, ← hF_eq]
            _ = ((hs1AlgConst lam s) ^ m * hsKNorm s F) ^ 2 := by
                unfold hsKNorm; rw [mul_pow, Real.sq_sqrt (hsKNormSq_nonneg s F)]
        have hKn : 0 ≤ (hs1AlgConst lam s) ^ m := pow_nonneg (hs1AlgConst_pos hl s).le m
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg hKn (hsKNorm_nonneg s F)))
      let e_in : Fin (k' + 2) ≃ Fin (k' + 2) := Equiv.swap (1 : Fin (k' + 2)) (φ 0).succ
      let e_out : Fin (k' + 1) ≃ Fin (k' + 1) := Equiv.swap (0 : Fin (k' + 1)) (φ 0)
      have hr1 := hsK_reindex s e_in hH_hs.1
      have hmg := hsK_merge01 hl hs hr1.1
      have hr2 := hsK_reindex s e_out hmg.1
      change IsHsK s (hsKReindex e_out (hsKMerge01 hl (hsKReindex e_in H))) ∧
        hsKNorm s (hsKReindex e_out (hsKMerge01 hl (hsKReindex e_in H))) ≤ (hs1AlgConst lam s) ^ (m + 1) * hsKNorm s F
      refine ⟨hr2.1, ?_⟩
      rw [hr2.2]
      calc hsKNorm s (hsKMerge01 hl (hsKReindex e_in H))
          ≤ hs1AlgConst lam s * hsKNorm s (hsKReindex e_in H) := hmg.2
        _ = hs1AlgConst lam s * hsKNorm s H := by rw [hr1.2]
        _ ≤ hs1AlgConst lam s * ((hs1AlgConst lam s) ^ m * hsKNorm s F) :=
            mul_le_mul_of_nonneg_left hH_hs.2 (hs1AlgConst_pos hl s).le
        _ = (hs1AlgConst lam s) ^ (m + 1) * hsKNorm s F := by rw [pow_succ']; ring

theorem hsKEval_pullback {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 3 ≤ s) :
    ∀ {m : ℕ} (φ : Fin m → Fin k) {F : (Fin m → ℕ) → ℂ}, IsHsK s F →
      ∀ {xs : Fin k → ℝ}, (∀ j, xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
        hsKEval lam (hsKPullback hl φ F) xs = hsKEval lam F (fun i => xs (φ i)) := by
  intro m
  induction m with
  | zero =>
    intro φ F _ xs _
    haveI : Unique (Fin 0 → ℕ) := inferInstance
    unfold hsKPullback; rw [hsKEval_const]; unfold hsKEval
    rw [tsum_eq_single (default : Fin 0 → ℕ) fun x hx => (hx (Subsingleton.elim _ _)).elim]
    have hd : (default : Fin 0 → ℕ) = Fin.elim0 := Subsingleton.elim _ _
    rw [hd]; simp
  | succ m ih =>
    intro φ F hF xs hxs
    cases k with
    | zero => exact Fin.elim0 (φ 0)
    | succ k' =>
      let E := finConsNatEquiv m
      have hwt : ∀ (a : ℕ) (t : Fin m → ℕ), hsKWeight s (Fin.cons a t) = ((a : ℝ) + 1) ^ (2 * s) * hsKWeight s t := fun a t => by
        unfold hsKWeight; rw [Fin.prod_univ_succ]; simp
      have hFp : Summable (fun p : ℕ × (Fin m → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2)) := by
        have hrew : (fun p : ℕ × (Fin m → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2)) =
            (fun n : Fin (m + 1) → ℕ => hsKWeight s n * ‖F n‖ ^ 2) ∘ E.symm := by
          funext p; dsimp only [Function.comp_apply, E, finConsNatEquiv]
          change ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2) =
            hsKWeight s (Fin.cons p.1 p.2) * ‖F (Fin.cons p.1 p.2)‖ ^ 2
          rw [hwt]; ring
        rw [hrew]; exact hF.comp_injective E.symm.injective
      have hsp := (summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.2; positivity)).mp hFp
      have hslice : ∀ a : ℕ, IsHsK s (fun t => F (Fin.cons a t)) := fun a =>
        ((hsp.1 a).mul_left (((a : ℝ) + 1) ^ (2 * s))⁻¹).congr fun t => by
          dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      let H (n' : Fin (k' + 2) → ℕ) : ℂ :=
        hsKPullback hl (fun i : Fin m => φ i.succ) (fun t => F (Fin.cons (n' 0) t)) (fun j => n' j.succ)
      let e_in : Fin (k' + 2) ≃ Fin (k' + 2) := Equiv.swap (1 : Fin (k' + 2)) (φ 0).succ
      let e_out : Fin (k' + 1) ≃ Fin (k' + 1) := Equiv.swap (0 : Fin (k' + 1)) (φ 0)
      have hH_hs : IsHsK s H := by
        let Ek := finConsNatEquiv (k' + 1)
        have hH_prod : Summable (fun p : ℕ × (Fin (k' + 1) → ℕ) =>
            ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖hsKPullback hl (fun i : Fin m => φ i.succ) (fun t => F (Fin.cons p.1 t)) p.2‖ ^ 2)) := by
          rw [summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.2; positivity)]
          refine ⟨fun a => (hsK_pullback_bound hl hs (fun i => φ i.succ) (hslice a)).1.mul_left (((a : ℝ) + 1) ^ (2 * s)), ?_⟩
          refine (hsp.2.mul_left (((hs1AlgConst lam s) ^ m) ^ 2)).of_nonneg_of_le (fun _ => tsum_nonneg fun p => by
            have := hsKWeight_pos s p; positivity) fun a => ?_
          dsimp only; rw [tsum_mul_left, tsum_mul_left]
          let Pa := hsKPullback hl (fun i : Fin m => φ i.succ) (fun t => F (Fin.cons a t))
          have h1 : hsKNorm s Pa ≤ (hs1AlgConst lam s) ^ m * hsKNorm s (fun t => F (Fin.cons a t)) :=
            (hsK_pullback_bound hl hs (fun i => φ i.succ) (hslice a)).2
          have hsq : hsKNormSq s Pa ≤ ((hs1AlgConst lam s) ^ m) ^ 2 * hsKNormSq s (fun t => F (Fin.cons a t)) := by
            calc hsKNormSq s Pa = hsKNorm s Pa ^ 2 := (Real.sq_sqrt (hsKNormSq_nonneg s Pa)).symm
              _ ≤ ((hs1AlgConst lam s) ^ m * hsKNorm s (fun t => F (Fin.cons a t))) ^ 2 :=
                  pow_le_pow_left₀ (hsKNorm_nonneg s Pa) h1 2
              _ = ((hs1AlgConst lam s) ^ m) ^ 2 * hsKNormSq s (fun t => F (Fin.cons a t)) := by
                  unfold hsKNorm; rw [mul_pow, Real.sq_sqrt (hsKNormSq_nonneg s (fun t => F (Fin.cons a t)))]
          calc ((a : ℝ) + 1) ^ (2 * s) * hsKNormSq s Pa
              ≤ ((a : ℝ) + 1) ^ (2 * s) * (((hs1AlgConst lam s) ^ m) ^ 2 * hsKNormSq s (fun t => F (Fin.cons a t))) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = ((hs1AlgConst lam s) ^ m) ^ 2 * (((a : ℝ) + 1) ^ (2 * s) * ∑' t : Fin m → ℕ, hsKWeight s t * ‖F (Fin.cons a t)‖ ^ 2) := by
                unfold hsKNormSq; ring
        have hrew_H : (fun n' : Fin (k' + 2) → ℕ => hsKWeight s n' * ‖H n'‖ ^ 2) =
            (fun p : ℕ × (Fin (k' + 1) → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) *
              (hsKWeight s p.2 * ‖hsKPullback hl (fun i : Fin m => φ i.succ) (fun t => F (Fin.cons p.1 t)) p.2‖ ^ 2)) ∘ Ek := by
          funext n'
          have hEk : Ek n' = (n' 0, fun j => n' j.succ) := rfl
          have hw : hsKWeight s n' = ((n' 0 : ℝ) + 1) ^ (2 * s) * hsKWeight s (fun j => n' j.succ) := by
            unfold hsKWeight; rw [Fin.prod_univ_succ]
          simp only [Function.comp_apply, hEk, H]; rw [hw]; ring
        unfold IsHsK; rw [hrew_H]; exact hH_prod.comp_injective Ek.injective
      change hsKEval lam (hsKReindex e_out (hsKMerge01 hl (hsKReindex e_in H))) xs = hsKEval lam F (fun i => xs (φ i))
      rw [hsKEval_reindex]
      change hsKEval lam (hsKMerge01 hl (hsKReindex e_in H)) (fun j => xs (e_out.symm j)) = _
      rw [hsKEval_merge01 hl hs (hsK_reindex s e_in hH_hs).1 (fun j => hxs (e_out.symm j)), hsKEval_reindex]
      -- Simplify the input point `fun j => (Fin.cons (xs (e_out.symm 0)) (fun i => xs (e_out.symm i))) (e_in.symm j)` to `Fin.cons (xs (φ 0)) xs`!
      have hpt_eq : (Fin.cons (xs (e_out.symm 0)) (fun i => xs (e_out.symm i)) : Fin (k' + 2) → ℝ) ∘ e_in.symm =
          (Fin.cons (xs (φ 0)) xs : Fin (k' + 2) → ℝ) := by
        funext j; dsimp only [Function.comp_apply]
        have he0 : e_out.symm 0 = φ 0 := by dsimp only [e_out]; simp
        have h0 : e_in.symm 0 = 0 := by
          dsimp only [e_in]; rw [Equiv.symm_swap]
          exact Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one (Fin.succ_ne_zero _).symm
        refine Fin.cases ?_ (fun i => ?_) j
        · rw [h0, Fin.cons_zero, Fin.cons_zero, he0]
        · rw [Fin.cons_succ]
          by_cases hi0 : i = 0
          · subst hi0
            have h1 : e_in.symm (0 : Fin (k' + 1)).succ = (φ 0).succ := by
              dsimp only [e_in]; rw [Equiv.symm_swap]
              exact Equiv.swap_apply_left (1 : Fin (k' + 2)) (φ 0).succ
            rw [h1, Fin.cons_succ]
            have : e_out.symm (φ 0) = 0 := by dsimp only [e_out]; rw [Equiv.symm_swap, Equiv.swap_apply_right]
            rw [this]
          · by_cases hiφ : i = φ 0
            · subst hiφ
              have h2 : e_in.symm (φ 0).succ = (0 : Fin (k' + 1)).succ := by
                dsimp only [e_in]; rw [Equiv.symm_swap]
                exact Equiv.swap_apply_right (1 : Fin (k' + 2)) (φ 0).succ
              rw [h2, Fin.cons_succ, he0]
            · have h3 : e_in.symm i.succ = i.succ := by
                dsimp only [e_in]; rw [Equiv.symm_swap]
                refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
                · intro heq; exact hi0 (Fin.succ_injective _ heq)
                · intro heq; exact hiφ (Fin.succ_injective _ heq)
              rw [h3, Fin.cons_succ]
              have h4 : e_out.symm i = i := by
                dsimp only [e_out]; rw [Equiv.symm_swap]
                exact Equiv.swap_apply_of_ne_of_ne hi0 hiφ
              rw [h4]
      rw [hpt_eq]
      -- Expand `hsKEval lam H (Fin.cons (xs (φ 0)) xs)` by `finConsNatEquiv (k' + 1)` and apply `ih`!
      let Ek := finConsNatEquiv (k' + 1)
      have hxs2 : ∀ j : Fin (k' + 2), (Fin.cons (xs (φ 0)) xs : Fin (k' + 2) → ℝ) j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j =>
        Fin.cases (motive := fun j => (Fin.cons (xs (φ 0)) xs : Fin (k' + 2) → ℝ) j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
          (by simpa using hxs (φ 0)) (fun i => by simpa using hxs i) j
      have hH_ev : Summable (fun c : ℕ × (Fin (k' + 1) → ℕ) => H (Ek.symm c) *
          ∏ j : Fin (k' + 2), ((orthoQHermite lam (Ek.symm c j) ((Fin.cons (xs (φ 0)) xs : Fin (k' + 2) → ℝ) j) : ℝ) : ℂ)) := by
        simpa only [Function.comp_apply] using (hsK_eval_le hl (by omega) hH_hs hxs2).1.comp_injective Ek.symm.injective
      have hF_ev : Summable (fun c : ℕ × (Fin m → ℕ) => F (E.symm c) *
          ∏ j : Fin (m + 1), ((orthoQHermite lam (E.symm c j) (xs (φ j)) : ℝ) : ℂ)) := by
        simpa only [Function.comp_apply] using (hsK_eval_le hl (by omega) hF (fun i => hxs (φ i))).1.comp_injective E.symm.injective
      unfold hsKEval
      rw [← Equiv.tsum_eq Ek.symm, ← Equiv.tsum_eq E.symm, hH_ev.tsum_prod, hF_ev.tsum_prod]
      refine tsum_congr fun a => ?_
      have hl1 : (∑' n : Fin (k' + 1) → ℕ, H (Ek.symm (a, n)) *
            ∏ j : Fin (k' + 2), ((orthoQHermite lam (Ek.symm (a, n) j) ((Fin.cons (xs (φ 0)) xs : Fin (k' + 2) → ℝ) j) : ℝ) : ℂ)) =
          ((orthoQHermite lam a (xs (φ 0)) : ℝ) : ℂ) *
            hsKEval lam (hsKPullback hl (fun i : Fin m => φ i.succ) (fun t => F (Fin.cons a t))) xs := by
        unfold hsKEval; rw [← tsum_mul_left]; refine tsum_congr fun n => ?_
        have hek : Ek.symm (a, n) = Fin.cons a n := rfl
        rw [hek]; dsimp only [H]
        rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
      have hr1 : (∑' t : Fin m → ℕ, F (E.symm (a, t)) *
            ∏ j : Fin (m + 1), ((orthoQHermite lam (E.symm (a, t) j) (xs (φ j)) : ℝ) : ℂ)) =
          ((orthoQHermite lam a (xs (φ 0)) : ℝ) : ℂ) *
            hsKEval lam (fun t => F (Fin.cons a t)) (fun i => xs (φ i.succ)) := by
        unfold hsKEval; rw [← tsum_mul_left]; refine tsum_congr fun t => ?_
        have he1 : E.symm (a, t) = Fin.cons a t := rfl
        rw [he1, Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
      rw [hl1, hr1, ih (fun i => φ i.succ) (hslice a) hxs]

/-- Freeze the first `r` coordinates of `F : (Fin (r + k) → ℕ) → ℂ` at `zs : Fin r → ℝ`! -/
def hsKFreeze (lam : ℝ) {k : ℕ} : {r : ℕ} → ((Fin (r + k) → ℕ) → ℂ) → (Fin r → ℝ) → ((Fin k → ℕ) → ℂ)
  | 0, F, _ => fun n => F (fun j => n (j.cast (Nat.zero_add k)))
  | r + 1, F, zs =>
    let F0 (n : Fin (r + k) → ℕ) : ℂ :=
      hsKEval0 lam (fun n' : Fin ((r + k) + 1) → ℕ => F (fun j => n' (j.cast (by omega)))) (zs 0) n
    hsKFreeze lam F0 (fun i => zs i.succ)

theorem hsK_freeze_bound {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 2 ≤ s) :
    ∀ {r : ℕ} {F : (Fin (r + k) → ℕ) → ℂ}, IsHsK s F →
      ∀ {zs : Fin r → ℝ}, (∀ j, zs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
        IsHsK s (hsKFreeze lam F zs) ∧
        hsKNorm s (hsKFreeze lam F zs) ≤ (Real.sqrt 2 * qHermiteConst lam) ^ r * hsKNorm s F := by
  intro r
  induction r with
  | zero =>
    intro F hF zs _
    let e : Fin k ≃ Fin (0 + k) := finCongr (Nat.zero_add k).symm
    have hr := hsK_reindex s e hF
    refine ⟨hr.1, ?_⟩
    rw [show hsKFreeze lam F zs = hsKReindex e F from rfl, hr.2]; simp
  | succ r ih =>
    intro F hF zs hzs
    let e0 : Fin ((r + k) + 1) ≃ Fin ((r + 1) + k) := finCongr (by omega)
    let F' (n' : Fin ((r + k) + 1) → ℕ) : ℂ := F (fun j => n' (j.cast (by omega)))
    have hF'_eq : F' = hsKReindex e0 F := rfl
    have hF' : IsHsK s F' ∧ hsKNorm s F' = hsKNorm s F := by
      rw [hF'_eq]; exact hsK_reindex s e0 hF
    have hev0 := hsK_eval0 hl hs hF'.1 (hzs 0)
    have hrec := ih hev0.1 (fun i => hzs i.succ)
    refine ⟨hrec.1, hrec.2.trans ?_⟩
    calc (Real.sqrt 2 * qHermiteConst lam) ^ r * hsKNorm s (hsKEval0 lam F' (zs 0))
        ≤ (Real.sqrt 2 * qHermiteConst lam) ^ r * (Real.sqrt 2 * qHermiteConst lam * hsKNorm s F') :=
          mul_le_mul_of_nonneg_left hev0.2 (by have := qHermiteConst_pos hl; positivity)
      _ = (Real.sqrt 2 * qHermiteConst lam) ^ (r + 1) * hsKNorm s F := by rw [hF'.2, pow_succ']; ring

theorem hsKEval_freeze {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 2 ≤ s) :
    ∀ {r : ℕ} {F : (Fin (r + k) → ℕ) → ℂ}, IsHsK s F →
      ∀ {zs : Fin r → ℝ}, (∀ j, zs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
      ∀ {xs : Fin k → ℝ}, (∀ j, xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
        hsKEval lam (hsKFreeze lam F zs) xs = hsKEval lam F (Fin.append zs xs) := by
  intro r
  induction r with
  | zero =>
    intro F hF zs _ xs _
    let e : Fin k ≃ Fin (0 + k) := finCongr (Nat.zero_add k).symm
    change hsKEval lam (hsKReindex e F) xs = hsKEval lam F (Fin.append zs xs)
    rw [hsKEval_reindex]
    congr 1; funext j; simp [e, Fin.append, Fin.addCases]
  | succ r ih =>
    intro F hF zs hzs xs hxs
    let e0 : Fin ((r + k) + 1) ≃ Fin ((r + 1) + k) := finCongr (by omega)
    let F' (n' : Fin ((r + k) + 1) → ℕ) : ℂ := F (fun j => n' (j.cast (by omega)))
    have hF'_eq : F' = hsKReindex e0 F := rfl
    have hF' : IsHsK s F' := by rw [hF'_eq]; exact (hsK_reindex s e0 hF).1
    have hev0 := hsK_eval0 hl hs hF' (hzs 0)
    have hzs_xs : ∀ j : Fin (r + k), Fin.append (fun i => zs i.succ) xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j =>
      Fin.addCases (motive := fun j => Fin.append (fun i => zs i.succ) xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
        (fun i => by dsimp only; rw [Fin.append_left]; exact hzs i.succ)
        (fun i => by dsimp only; rw [Fin.append_right]; exact hxs i) j
    change hsKEval lam (hsKFreeze lam (hsKEval0 lam F' (zs 0)) (fun i => zs i.succ)) xs = _
    rw [ih hev0.1 (fun i => hzs i.succ) hxs, hsKEval_eval0 hl hs hF' (hzs 0) hzs_xs]
    rw [hF'_eq, hsKEval_reindex]
    congr 1; funext j
    have hval : ∀ (a : Fin ((r + 1) + k)),
        (Fin.cons (zs 0) (Fin.append (fun i => zs i.succ) xs) : Fin ((r + k) + 1) → ℝ) (e0.symm a) =
          Fin.append zs xs a := fun a =>
      Fin.addCases (motive := fun a => (Fin.cons (zs 0) (Fin.append (fun i => zs i.succ) xs) : Fin ((r + k) + 1) → ℝ) (e0.symm a) = Fin.append zs xs a)
        (fun i => by
          dsimp only; rw [Fin.append_left]
          refine Fin.cases ?_ (fun i' => ?_) i
          · have h0 : e0.symm (Fin.castAdd k (0 : Fin (r + 1))) = 0 := Fin.ext (by simp [e0])
            rw [h0, Fin.cons_zero]
          · have hs' : e0.symm (Fin.castAdd k i'.succ) = (Fin.castAdd k i').succ := Fin.ext (by simp [e0])
            rw [hs', Fin.cons_succ, Fin.append_left])
        (fun i => by
          dsimp only; rw [Fin.append_right]
          have hn' : e0.symm (Fin.natAdd (r + 1) i) = (Fin.natAdd r i).succ := Fin.ext (by simp [e0]; omega)
          rw [hn', Fin.cons_succ, Fin.append_right]) a
    exact hval j

/-- Isometric embedding of a finite-head profile `η : HeadIdx4 h → ℂ` into `HsK s 4`! -/
def head4ToHsK {h : ℕ} (η : HeadIdx4 h → ℂ) (n : Fin 4 → ℕ) : ℂ :=
  if hn : n ∈ headIdx4Finset h then η ⟨n, hn⟩ else 0

theorem head4ToHsK_hsK (s : ℕ) {h : ℕ} (η : HeadIdx4 h → ℂ) :
    IsHsK s (head4ToHsK η) ∧ hsKNorm s (head4ToHsK η) = hsNorm s η := by
  let S : Finset (Fin 4 → ℕ) := (Finset.univ : Finset (HeadIdx4 h)).image Subtype.val
  have hzero : ∀ n : Fin 4 → ℕ, n ∉ S → head4ToHsK η n = 0 := fun n hn => by
    unfold head4ToHsK; rw [dif_neg]
    intro hle; exact hn (Finset.mem_image.mpr ⟨⟨n, hle⟩, Finset.mem_univ _, rfl⟩)
  have his : IsHsK s (head4ToHsK η) :=
    summable_of_ne_finset_zero (s := S) fun n hn => by rw [hzero n hn]; simp
  refine ⟨his, ?_⟩
  unfold hsKNorm hsKNormSq hsNorm hsNormSq
  congr 1
  rw [tsum_eq_sum (s := S) fun n hn => by rw [hzero n hn]; simp]
  rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have hw : hsKWeight s idx.val = stdWeight s idx.val ^ 2 := by
    unfold hsKWeight stdWeight; rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => by rw [← pow_mul, mul_comm s 2]
  rw [hw]; unfold head4ToHsK; rw [dif_pos idx.2]

theorem hsKEval_head4ToHsK (lam : ℝ) {h : ℕ} (η : HeadIdx4 h → ℂ) (xs : Fin 4 → ℝ) :
    hsKEval lam (head4ToHsK η) xs =
      ∑ idx : HeadIdx4 h, η idx * ∏ j : Fin 4, ((orthoQHermite lam (idx.val j) (xs j) : ℝ) : ℂ) := by
  let S : Finset (Fin 4 → ℕ) := (Finset.univ : Finset (HeadIdx4 h)).image Subtype.val
  unfold hsKEval
  rw [tsum_eq_sum (s := S) fun n hn => by
    have h0 : head4ToHsK η n = 0 := by
      unfold head4ToHsK; rw [dif_neg]
      intro hle; exact hn (Finset.mem_image.mpr ⟨⟨n, hle⟩, Finset.mem_univ _, rfl⟩)
    rw [h0, zero_mul]]
  rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
  refine Finset.sum_congr rfl fun idx _ => by unfold head4ToHsK; rw [dif_pos idx.2]

/-- Contractive projection from `HsK s 4` onto `HeadIdx4 h`: `hsNorm s (fun idx => F idx.val) ≤ hsKNorm s F`! -/
theorem hsKToHead4_hsNorm_le (s h : ℕ) {F : (Fin 4 → ℕ) → ℂ} (hF : IsHsK s F) :
    hsNorm s (fun idx : HeadIdx4 h => F idx.val) ≤ hsKNorm s F := by
  unfold hsNorm hsKNorm; apply Real.sqrt_le_sqrt
  unfold hsNormSq hsKNormSq
  let S : Finset (Fin 4 → ℕ) := (Finset.univ : Finset (HeadIdx4 h)).image Subtype.val
  have heq : (∑ idx : HeadIdx4 h, stdWeight s idx.val ^ 2 * ‖F idx.val‖ ^ 2) =
      ∑ n ∈ S, hsKWeight s n * ‖F n‖ ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hw : hsKWeight s idx.val = stdWeight s idx.val ^ 2 := by
      unfold hsKWeight stdWeight; rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ => by rw [← pow_mul, mul_comm s 2]
    rw [hw]
  rw [heq]
  exact hF.sum_le_tsum S fun n _ => mul_nonneg (hsKWeight_pos s n).le (sq_nonneg _)

end HsKPullbackAndHead4

end SixBirdsBH.Replica.Gravitational.WallChart
