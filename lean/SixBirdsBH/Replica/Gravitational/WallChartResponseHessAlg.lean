import SixBirdsBH.Replica.Gravitational.WallChartResponseModel
import SixBirdsBH.Replica.Gravitational.WallChartResponseDeriv

/-!
# M4B.3 Hessian Algebra & Exact Kreweras Cut Engine (`WallChartResponseHessAlg`)

Supplies the two structural engines for the uniform-in-`h`, uniform-in-`θ` `H^s` Hessian bound
(`sup_{‖ξ‖ ≤ r_s} ‖D² F_D(ξ)‖ ≤ 2 * L_s`, M4B.3 §5 Step D):

1. **Section 1 (1D & 2D Dominating-Mixed `H^s` Algebra for `3 ≤ s`, Uniform in `h` and `θ`):**
   proves the `q`-Hermite triple-product 2D→1D diagonal restriction bound
   `‖diag F‖_{H^s} ≤ (2^{s+3} * B_q) * ‖F‖_{H^s ⊗ H^s}` and 1D Banach-algebra multiplication
   bound `‖f * g‖_{H^s} ≤ (2^{s+3} * B_q) * ‖f‖_{H^s} * ‖g‖_{H^s}` (for all `3 ≤ s`), pointwise
   evaluation control, uniform-in-`(τ, b, θ)` Poisson-Mehler contraction, and weighted `ℓ¹`
   `H^s` control of `ChebRep` expansions.
2. **Section 2 (Exact Noncrossing Partition Bijection, Universal Kreweras Cut Factorization,
   and Exact Opposite-Corner Pair-Cactus Cancellation on 4-Edge Cycles):**
   establishes `cactusToNCP : RootedCactus k ≃ NoncrossingPartition k`, proves the exact
   cut criterion `i ~_{K(T)} j ↔ no block of T straddles [i, j)`, derives the exact
   factorization bijection `{T // i ~_{K(T)} j} ≃ RootedCactus (j - i) × RootedCactus (L - (j - i))`
   preserving `cumulantProdFlat` and `krewerasBlockWeight`, and proves that on any 4-edge
   flat-`κ₂` chart cycle with `κ₁ = 0` and frozen diagonal (`chartBeta_{uu} = 0`), adjacent
   outer-corner coincidences vanish identically and both opposite-corner strata (`v₀ ~ v₂` and
   `v₁ ~ v₃`) sum to `ξ`-independent constants, leaving ONLY `P_free` (4 distinct outer
   Kreweras blocks) in every derivative of `F_{model,flat}(ξ)`.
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

/-! ### Section 1: 1D & 2D Dominating-Mixed `H^s` Algebra (`3 ≤ s`, Uniform in `h` and `θ`) -/

section DominatingMixedHsAlg

/-- 1D `H^s` squared norm of a sequence `v : ℕ → ℂ`. -/
def hs1NormSq (s : ℕ) (v : ℕ → ℂ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) ^ (2 * s) * ‖v n‖ ^ 2

/-- 1D `H^s` norm of a sequence `v : ℕ → ℂ`. -/
def hs1Norm (s : ℕ) (v : ℕ → ℂ) : ℝ :=
  Real.sqrt (hs1NormSq s v)

/-- 1D `H^s` membership predicate (`∑' n, (n + 1)^{2s} ‖v n‖^2 < ∞`). -/
def IsHs1 (s : ℕ) (v : ℕ → ℂ) : Prop :=
  Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (2 * s) * ‖v n‖ ^ 2)

/-- 2D dominating-mixed `H^s ⊗ H^s` squared norm of `F : ℕ → ℕ → ℂ`. -/
def hs2NormSq (s : ℕ) (F : ℕ → ℕ → ℂ) : ℝ :=
  ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ (2 * s) * ((p.2 : ℝ) + 1) ^ (2 * s) * ‖F p.1 p.2‖ ^ 2

/-- 2D dominating-mixed `H^s ⊗ H^s` norm of `F : ℕ → ℕ → ℂ`. -/
def hs2Norm (s : ℕ) (F : ℕ → ℕ → ℂ) : ℝ :=
  Real.sqrt (hs2NormSq s F)

/-- 2D dominating-mixed `H^s ⊗ H^s` membership predicate. -/
def IsHs2 (s : ℕ) (F : ℕ → ℕ → ℂ) : Prop :=
  Summable (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ (2 * s) * ((p.2 : ℝ) + 1) ^ (2 * s) * ‖F p.1 p.2‖ ^ 2)

/-- Uniform-in-`h` algebra constant `2^(s + 3) * qHermiteConst lam`. -/
def hs1AlgConst (lam : ℝ) (s : ℕ) : ℝ :=
  (2 : ℝ) ^ (s + 3) * qHermiteConst lam

theorem hs1AlgConst_pos {lam : ℝ} (hl : 0 < lam) (s : ℕ) : 0 < hs1AlgConst lam s := by
  unfold hs1AlgConst; have := qHermiteConst_pos hl; positivity

theorem hs1NormSq_nonneg (s : ℕ) (v : ℕ → ℂ) : 0 ≤ hs1NormSq s v :=
  tsum_nonneg fun _ => by positivity

theorem hs1Norm_nonneg (s : ℕ) (v : ℕ → ℂ) : 0 ≤ hs1Norm s v :=
  Real.sqrt_nonneg _

theorem hs2NormSq_nonneg (s : ℕ) (F : ℕ → ℕ → ℂ) : 0 ≤ hs2NormSq s F :=
  tsum_nonneg fun _ => by positivity

theorem hs2Norm_nonneg (s : ℕ) (F : ℕ → ℕ → ℂ) : 0 ≤ hs2Norm s F :=
  Real.sqrt_nonneg _

/-- Elementary telescoping bound `∑' n, ((n : ℝ) + 1)⁻¹ ^ 2 ≤ 2`. -/
theorem tsum_inv_succ_sq_le_two :
    Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) ∧
    (∑' n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹) ≤ 2 := by
  have hs : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h1 := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
    exact h1.congr fun n => by simp [Nat.cast_succ]
  refine ⟨hs, ?_⟩
  have hpart : ∀ N : ℕ, (∑ n ∈ Finset.range (N + 1), (((n : ℝ) + 1) ^ 2)⁻¹) ≤ 2 - ((N : ℝ) + 1)⁻¹ := by
    intro N
    induction N with
    | zero => simp; norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      have hsq : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
      have hinv : (((k : ℝ) + 2) ^ 2)⁻¹ ≤ (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ :=
        inv_anti₀ (mul_pos hk1 hk2) hsq
      have htele : (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ = ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ := by
        field_simp [hk1.ne', hk2.ne']; ring
      linarith
  have hle2 : ∀ S : Finset ℕ, (∑ n ∈ S, (((n : ℝ) + 1) ^ 2)⁻¹) ≤ 2 := by
    intro S
    let N := S.sup id
    have hsub : S ⊆ Finset.range (N + 1) := fun n hn =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    calc ∑ n ∈ S, (((n : ℝ) + 1) ^ 2)⁻¹
        ≤ ∑ n ∈ Finset.range (N + 1), (((n : ℝ) + 1) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 2 - ((N : ℝ) + 1)⁻¹ := hpart N
      _ ≤ 2 := by have : (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ := by positivity
                  linarith
  exact hs.tsum_le_of_sum_le hle2

/-- Infinite Cauchy-Schwarz for nonnegative sequences `a, b : ℕ → ℝ`. -/
theorem tsum_mul_le_sqrt_mul_sqrt {a b : ℕ → ℝ}
    (ha0 : ∀ n, 0 ≤ a n) (hb0 : ∀ n, 0 ≤ b n)
    (ha : Summable (fun n => a n ^ 2)) (hb : Summable (fun n => b n ^ 2)) :
    Summable (fun n => a n * b n) ∧
    (∑' n, a n * b n) ≤ Real.sqrt (∑' n, a n ^ 2) * Real.sqrt (∑' n, b n ^ 2) := by
  have hab_le : ∀ n, a n * b n ≤ (a n ^ 2 + b n ^ 2) / 2 := fun n => by
    nlinarith [sq_nonneg (a n - b n)]
  have hsum : Summable (fun n => a n * b n) :=
    ((ha.add hb).div_const 2).of_nonneg_of_le (fun n => mul_nonneg (ha0 n) (hb0 n)) hab_le
  refine ⟨hsum, ?_⟩
  refine hsum.tsum_le_of_sum_le fun S => ?_
  have hcs : ∑ n ∈ S, a n * b n ≤ Real.sqrt (∑ n ∈ S, a n ^ 2) * Real.sqrt (∑ n ∈ S, b n ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq S a b
    have hnn : 0 ≤ ∑ n ∈ S, a n * b n := Finset.sum_nonneg fun n _ => mul_nonneg (ha0 n) (hb0 n)
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hnn, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
    exact h1
  have hSa : ∑ n ∈ S, a n ^ 2 ≤ ∑' n, a n ^ 2 := ha.sum_le_tsum S fun _ _ => sq_nonneg _
  have hSb : ∑ n ∈ S, b n ^ 2 ≤ ∑' n, b n ^ 2 := hb.sum_le_tsum S fun _ _ => sq_nonneg _
  exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hSa) (Real.sqrt_le_sqrt hSb)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Weighted `ℓ¹` embedding `H^s ↪ ℓ¹_k` for `k + 1 ≤ s`:
`∑' n, (n + 1)^k * ‖v n‖ ≤ √2 * hs1Norm s v`. -/
theorem hs1_weighted_l1_le {s k : ℕ} (hks : k + 1 ≤ s) {v : ℕ → ℂ} (hv : IsHs1 s v) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ k * ‖v n‖) ∧
    (∑' n : ℕ, ((n : ℝ) + 1) ^ k * ‖v n‖) ≤ Real.sqrt 2 * hs1Norm s v := by
  let a (n : ℕ) : ℝ := (((n : ℝ) + 1) ^ (s - k))⁻¹
  let b (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ s * ‖v n‖
  have ha_sq : Summable (fun n => a n ^ 2) := by
    refine tsum_inv_succ_sq_le_two.1.of_nonneg_of_le (fun _ => sq_nonneg _) fun n => ?_
    dsimp only [a]; rw [inv_pow, ← pow_mul]
    refine inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega))
  have hb_sq : Summable (fun n => b n ^ 2) := by
    refine hv.congr fun n => ?_
    dsimp only [b]; rw [mul_pow, ← pow_mul, mul_comm s 2]
  have hcs := tsum_mul_le_sqrt_mul_sqrt (fun _ => by dsimp only [a]; positivity)
    (fun _ => by dsimp only [b]; positivity) ha_sq hb_sq
  have heq : (fun n : ℕ => ((n : ℝ) + 1) ^ k * ‖v n‖) = fun n => a n * b n := by
    funext n; dsimp only [a, b]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpow : ((n : ℝ) + 1) ^ s = ((n : ℝ) + 1) ^ (s - k) * ((n : ℝ) + 1) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow]; field_simp [hpos.ne']
  rw [heq]
  refine ⟨hcs.1, hcs.2.trans ?_⟩
  have ha_le : (∑' n, a n ^ 2) ≤ 2 := by
    refine (Summable.tsum_le_tsum (fun n => ?_) ha_sq tsum_inv_succ_sq_le_two.1).trans tsum_inv_succ_sq_le_two.2
    dsimp only [a]; rw [inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega))
  have hb_eq : (∑' n, b n ^ 2) = hs1NormSq s v := by
    unfold hs1NormSq; refine tsum_congr fun n => ?_
    dsimp only [b]; rw [mul_pow, ← pow_mul, mul_comm s 2]
  rw [hb_eq]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ha_le) (hs1Norm_nonneg s v)

/-- Pointwise evaluation bound for `H^s` (`2 ≤ s`) on `[-bohrRawRadius lam, bohrRawRadius lam]`. -/
theorem hs1_eval_abs_le {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s) {v : ℕ → ℂ} (hv : IsHs1 s v)
    {x : ℝ} (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    Summable (fun n : ℕ => v n * ((orthoQHermite lam n x : ℝ) : ℂ)) ∧
    ‖∑' n : ℕ, v n * ((orthoQHermite lam n x : ℝ) : ℂ)‖ ≤
      Real.sqrt 2 * qHermiteConst lam * hs1Norm s v := by
  have hBq := qHermiteConst_pos hl
  have hl1 := hs1_weighted_l1_le (k := 1) (by omega) hv
  have hdom : Summable (fun n : ℕ => qHermiteConst lam * (((n : ℝ) + 1) ^ 1 * ‖v n‖)) :=
    hl1.1.mul_left (qHermiteConst lam)
  have hpt : ∀ n : ℕ, ‖v n * ((orthoQHermite lam n x : ℝ) : ℂ)‖ ≤
      qHermiteConst lam * (((n : ℝ) + 1) ^ 1 * ‖v n‖) := fun n => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_one]
    calc ‖v n‖ * |orthoQHermite lam n x|
        ≤ ‖v n‖ * (qHermiteConst lam * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (orthoQHermite_abs_le hl n hx) (norm_nonneg _)
      _ = qHermiteConst lam * (((n : ℝ) + 1) * ‖v n‖) := by ring
  have hsum : Summable (fun n : ℕ => v n * ((orthoQHermite lam n x : ℝ) : ℂ)) :=
    Summable.of_norm_bounded hdom hpt
  refine ⟨hsum, ?_⟩
  calc ‖∑' n : ℕ, v n * ((orthoQHermite lam n x : ℝ) : ℂ)‖
      ≤ ∑' n : ℕ, ‖v n * ((orthoQHermite lam n x : ℝ) : ℂ)‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, qHermiteConst lam * (((n : ℝ) + 1) ^ 1 * ‖v n‖) :=
        Summable.tsum_le_tsum hpt hsum.norm hdom
    _ = qHermiteConst lam * ∑' n : ℕ, ((n : ℝ) + 1) ^ 1 * ‖v n‖ := tsum_mul_left
    _ ≤ qHermiteConst lam * (Real.sqrt 2 * hs1Norm s v) :=
        mul_le_mul_of_nonneg_left hl1.2 hBq.le
    _ = Real.sqrt 2 * qHermiteConst lam * hs1Norm s v := by ring

/-- Uniform-in-`(τ, b, θ)` Poisson-Mehler contraction on 1D `H^s`. -/
theorem hs1_poissonMehler_le {s : ℕ} {τ b : ℝ} (hτ : 0 ≤ τ) (hb : 0 ≤ b)
    {v : ℕ → ℂ} (hv : IsHs1 s v) :
    IsHs1 s (fun n => ((poissonMehlerEigen τ b n : ℝ) : ℂ) * v n) ∧
    hs1Norm s (fun n => ((poissonMehlerEigen τ b n : ℝ) : ℂ) * v n) ≤ hs1Norm s v := by
  have heig : ∀ n : ℕ, |poissonMehlerEigen τ b n| ≤ 1 := fun n => by
    rw [poisson_mehler_eigen_identity, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hτ ?_)
    linarith [Real.exp_le_one_iff.mpr (show -b * (n : ℝ) ≤ 0 by nlinarith [Nat.cast_nonneg (α := ℝ) n])]
  have hpt : ∀ n : ℕ, ((n : ℝ) + 1) ^ (2 * s) * ‖((poissonMehlerEigen τ b n : ℝ) : ℂ) * v n‖ ^ 2 ≤
      ((n : ℝ) + 1) ^ (2 * s) * ‖v n‖ ^ 2 := fun n => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have h1 : |poissonMehlerEigen τ b n| ^ 2 ≤ 1 := by
      have := heig n; nlinarith [abs_nonneg (poissonMehlerEigen τ b n)]
    have h2 : |poissonMehlerEigen τ b n| ^ 2 * ‖v n‖ ^ 2 ≤ ‖v n‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) h1
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hsum : IsHs1 s (fun n => ((poissonMehlerEigen τ b n : ℝ) : ℂ) * v n) :=
    hv.of_nonneg_of_le (fun _ => by positivity) hpt
  refine ⟨hsum, Real.sqrt_le_sqrt (Summable.tsum_le_tsum hpt hsum hv)⟩

/-- Triangle inequality for `hs1Norm s`. -/
theorem hs1Norm_add_le {s : ℕ} {u v : ℕ → ℂ} (hu : IsHs1 s u) (hv : IsHs1 s v) :
    IsHs1 s (fun n => u n + v n) ∧
    hs1Norm s (fun n => u n + v n) ≤ hs1Norm s u + hs1Norm s v := by
  have hpt : ∀ n : ℕ, ((n : ℝ) + 1) ^ (2 * s) * ‖u n + v n‖ ^ 2 ≤
      2 * (((n : ℝ) + 1) ^ (2 * s) * ‖u n‖ ^ 2) + 2 * (((n : ℝ) + 1) ^ (2 * s) * ‖v n‖ ^ 2) := fun n => by
    have h1 : ‖u n + v n‖ ^ 2 ≤ (‖u n‖ + ‖v n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    have h2 : (‖u n‖ + ‖v n‖) ^ 2 ≤ 2 * ‖u n‖ ^ 2 + 2 * ‖v n‖ ^ 2 := by
      nlinarith [sq_nonneg (‖u n‖ - ‖v n‖)]
    have hw : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (2 * s) := by positivity
    nlinarith
  have hsum : IsHs1 s (fun n => u n + v n) :=
    ((hu.mul_left 2).add (hv.mul_left 2)).of_nonneg_of_le (fun _ => by positivity) hpt
  refine ⟨hsum, ?_⟩
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ s * ‖u n‖
  let b (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ s * ‖v n‖
  have ha_sq : Summable (fun n => a n ^ 2) := hu.congr fun n => by dsimp only [a]; rw [mul_pow, ← pow_mul, mul_comm s 2]
  have hb_sq : Summable (fun n => b n ^ 2) := hv.congr fun n => by dsimp only [b]; rw [mul_pow, ← pow_mul, mul_comm s 2]
  have hcs := tsum_mul_le_sqrt_mul_sqrt (fun _ => by dsimp only [a]; positivity)
    (fun _ => by dsimp only [b]; positivity) ha_sq hb_sq
  have hsq : hs1NormSq s (fun n => u n + v n) ≤ (hs1Norm s u + hs1Norm s v) ^ 2 := by
    have hle : ∀ n : ℕ, ((n : ℝ) + 1) ^ (2 * s) * ‖u n + v n‖ ^ 2 ≤ a n ^ 2 + 2 * (a n * b n) + b n ^ 2 := fun n => by
      have h1 : ‖u n + v n‖ ^ 2 ≤ (‖u n‖ + ‖v n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      have hpow : ((n : ℝ) + 1) ^ (2 * s) = (((n : ℝ) + 1) ^ s) ^ 2 := by rw [← pow_mul, mul_comm]
      dsimp only [a, b]; rw [hpow]
      have h2 : (((n : ℝ) + 1) ^ s) ^ 2 * ‖u n + v n‖ ^ 2 ≤ (((n : ℝ) + 1) ^ s) ^ 2 * (‖u n‖ + ‖v n‖) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      linarith [show (((n : ℝ) + 1) ^ s) ^ 2 * (‖u n‖ + ‖v n‖) ^ 2 =
        (((n : ℝ) + 1) ^ s * ‖u n‖) ^ 2 + 2 * ((((n : ℝ) + 1) ^ s * ‖u n‖) * (((n : ℝ) + 1) ^ s * ‖v n‖)) +
        (((n : ℝ) + 1) ^ s * ‖v n‖) ^ 2 by ring]
    have hrhs_sum : Summable (fun n => a n ^ 2 + 2 * (a n * b n) + b n ^ 2) :=
      (ha_sq.add (hcs.1.mul_left 2)).add hb_sq
    calc hs1NormSq s (fun n => u n + v n)
        ≤ ∑' n, (a n ^ 2 + 2 * (a n * b n) + b n ^ 2) := Summable.tsum_le_tsum hle hsum hrhs_sum
      _ = (∑' n, a n ^ 2) + 2 * (∑' n, a n * b n) + (∑' n, b n ^ 2) := by
          rw [Summable.tsum_add (ha_sq.add (hcs.1.mul_left 2)) hb_sq,
            Summable.tsum_add ha_sq (hcs.1.mul_left 2), tsum_mul_left]
      _ ≤ (∑' n, a n ^ 2) + 2 * (Real.sqrt (∑' n, a n ^ 2) * Real.sqrt (∑' n, b n ^ 2)) + (∑' n, b n ^ 2) := by
          linarith [hcs.2]
      _ = (Real.sqrt (∑' n, a n ^ 2) + Real.sqrt (∑' n, b n ^ 2)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _),
            Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]; ring
      _ = (hs1Norm s u + hs1Norm s v) ^ 2 := by
          have ha_eq : (∑' n, a n ^ 2) = hs1NormSq s u := tsum_congr fun n => by
            dsimp only [a]; rw [mul_pow, ← pow_mul, mul_comm s 2]
          have hb_eq : (∑' n, b n ^ 2) = hs1NormSq s v := tsum_congr fun n => by
            dsimp only [b]; rw [mul_pow, ← pow_mul, mul_comm s 2]
          rw [ha_eq, hb_eq]; rfl
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg (hs1Norm_nonneg s u) (hs1Norm_nonneg s v)))

/-- 2D→1D `q`-Hermite diagonal restriction `(qHermDiag hl F) r = ∑' p : ℕ × ℕ, F p.1 p.2 * tripleQH hl p.1 p.2 r`. -/
def qHermDiag {lam : ℝ} (hl : 0 < lam) (F : ℕ → ℕ → ℂ) (r : ℕ) : ℂ :=
  ∑' p : ℕ × ℕ, F p.1 p.2 * ((tripleQH hl p.1 p.2 r : ℝ) : ℂ)

/-- 1D `q`-Hermite pointwise multiplication `(qHermMul hl f g) r = qHermDiag hl (fun a b => f a * g b) r`. -/
def qHermMul {lam : ℝ} (hl : 0 < lam) (f g : ℕ → ℂ) (r : ℕ) : ℂ :=
  qHermDiag hl (fun a b => f a * g b) r

/-- Half-diagonal restriction helper (`a ≤ b` region) for fixed `a : ℕ` and `r : ℕ`. -/
private def qHermDiagHalf {lam : ℝ} (hl : 0 < lam) (F : ℕ → ℕ → ℂ) (r : ℕ) : ℂ :=
  ∑' a : ℕ, ∑ b ∈ Finset.Icc (max a (r - a)) (r + a),
    F a b * ((tripleQH hl a b r : ℝ) : ℂ)

private theorem qHermDiagHalf_bound {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 3 ≤ s)
    {F : ℕ → ℕ → ℂ} (hF : IsHs2 s F) :
    IsHs1 s (qHermDiagHalf hl F) ∧
    hs1Norm s (qHermDiagHalf hl F) ≤ (2 : ℝ) ^ (s + 2) * qHermiteConst lam * hs2Norm s F := by
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hrow_sum : ∀ a : ℕ, Summable (fun b : ℕ => ((b : ℝ) + 1) ^ (2 * s) * ‖F a b‖ ^ 2) := fun a => by
    have h1 := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hF).1 a
    have ha_pos : (0 : ℝ) < ((a : ℝ) + 1) ^ (2 * s) := by positivity
    exact (h1.mul_left (((a : ℝ) + 1) ^ (2 * s))⁻¹).congr fun b => by
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul]
  let rowN (a : ℕ) : ℝ := Real.sqrt (∑' b : ℕ, ((b : ℝ) + 1) ^ (2 * s) * ‖F a b‖ ^ 2)
  have hrowN_sq : Summable (fun a : ℕ => ((a : ℝ) + 1) ^ (2 * s) * rowN a ^ 2) := by
    have h2 := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hF).2
    refine h2.congr fun a => ?_
    dsimp only [rowN]
    rw [Real.sq_sqrt (tsum_nonneg fun _ => by positivity), ← tsum_mul_left]
    exact tsum_congr fun b => by ring
  have hrowN_tsum : (∑' a : ℕ, ((a : ℝ) + 1) ^ (2 * s) * rowN a ^ 2) = hs2NormSq s F := by
    unfold hs2NormSq
    rw [hF.tsum_prod]
    refine tsum_congr fun a => ?_
    dsimp only [rowN]
    rw [Real.sq_sqrt (tsum_nonneg fun _ => by positivity), ← tsum_mul_left]
    exact tsum_congr fun b => by ring
  -- Fixed-`a` slice: `g a r = ∑ b ∈ Icc (max a (r - a)) (r + a), F a b * tripleQH hl a b r`.
  let g (a r : ℕ) : ℂ :=
    ∑ b ∈ Finset.Icc (max a (r - a)) (r + a), F a b * ((tripleQH hl a b r : ℝ) : ℂ)
  -- For fixed `a`, bound `∑' r, (r + 1)^{2s} * ‖g a r‖^2` using at most `2a + 1` terms in `b` AND `r`!
  have hg_slice : ∀ a : ℕ,
      IsHs1 s (g a) ∧
      hs1Norm s (g a) ≤ ((2 : ℝ) ^ (s + 1) * qHermiteConst lam * ((a : ℝ) + 1) ^ 2) * rowN a := by
    intro a
    have hcard_b : ∀ r : ℕ, ((Finset.Icc (max a (r - a)) (r + a)).card : ℝ) ≤ 2 * ((a : ℝ) + 1) := fun r => by
      have hc : (Finset.Icc (max a (r - a)) (r + a)).card ≤ 2 * a + 1 := by
        rw [Nat.card_Icc]; omega
      have hcr : ((Finset.Icc (max a (r - a)) (r + a)).card : ℝ) ≤ 2 * (a : ℝ) + 1 := by exact_mod_cast hc
      linarith
    have hpt_r : ∀ r : ℕ, ((r : ℝ) + 1) ^ (2 * s) * ‖g a r‖ ^ 2 ≤
        ((2 : ℝ) ^ (2 * s) * (2 * ((a : ℝ) + 1)) * (qHermiteConst lam * ((a : ℝ) + 1)) ^ 2) *
          ∑ b ∈ Finset.Icc (max a (r - a)) (r + a), ((b : ℝ) + 1) ^ (2 * s) * ‖F a b‖ ^ 2 := by
      intro r
      let S := Finset.Icc (max a (r - a)) (r + a)
      have hnorm : ‖g a r‖ ^ 2 ≤ (S.card : ℝ) * ∑ b ∈ S, ‖F a b * ((tripleQH hl a b r : ℝ) : ℂ)‖ ^ 2 := by
        have h1 : ‖g a r‖ ≤ ∑ b ∈ S, ‖F a b * ((tripleQH hl a b r : ℝ) : ℂ)‖ := norm_sum_le _ _
        calc ‖g a r‖ ^ 2 ≤ (∑ b ∈ S, ‖F a b * ((tripleQH hl a b r : ℝ) : ℂ)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ ≤ (S.card : ℝ) * ∑ b ∈ S, ‖F a b * ((tripleQH hl a b r : ℝ) : ℂ)‖ ^ 2 := by
              have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ))
                (fun b => ‖F a b * ((tripleQH hl a b r : ℝ) : ℂ)‖)
              simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using hcs
      have hterm : ∀ b ∈ S, ((r : ℝ) + 1) ^ (2 * s) * ‖F a b * ((tripleQH hl a b r : ℝ) : ℂ)‖ ^ 2 ≤
          ((2 : ℝ) ^ (2 * s) * (qHermiteConst lam * ((a : ℝ) + 1)) ^ 2) * (((b : ℝ) + 1) ^ (2 * s) * ‖F a b‖ ^ 2) := by
        intro b hb
        have hbS := Finset.mem_Icc.mp hb
        have hab : a ≤ b := (le_max_left _ _).trans hbS.1
        have hrb : r - a ≤ b := (le_max_right _ _).trans hbS.1
        have hr_le : (r : ℝ) + 1 ≤ 2 * ((b : ℝ) + 1) := by
          have : r + 1 ≤ 2 * (b + 1) := by omega
          exact_mod_cast this
        have hpow_r : ((r : ℝ) + 1) ^ (2 * s) ≤ (2 : ℝ) ^ (2 * s) * ((b : ℝ) + 1) ^ (2 * s) :=
          (pow_le_pow_left₀ (by positivity) hr_le (2 * s)).trans_eq (mul_pow 2 ((b : ℝ) + 1) (2 * s))
        have htq : ‖((tripleQH hl a b r : ℝ) : ℂ)‖ ^ 2 ≤ (qHermiteConst lam * ((a : ℝ) + 1)) ^ 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (tripleQH_abs_le hl a b r) 2
        rw [norm_mul, mul_pow]
        calc ((r : ℝ) + 1) ^ (2 * s) * (‖F a b‖ ^ 2 * ‖((tripleQH hl a b r : ℝ) : ℂ)‖ ^ 2)
            ≤ ((2 : ℝ) ^ (2 * s) * ((b : ℝ) + 1) ^ (2 * s)) *
                (‖F a b‖ ^ 2 * (qHermiteConst lam * ((a : ℝ) + 1)) ^ 2) :=
              mul_le_mul hpow_r (mul_le_mul_of_nonneg_left htq (sq_nonneg _)) (by positivity) (by positivity)
          _ = ((2 : ℝ) ^ (2 * s) * (qHermiteConst lam * ((a : ℝ) + 1)) ^ 2) *
                (((b : ℝ) + 1) ^ (2 * s) * ‖F a b‖ ^ 2) := by ring
      calc ((r : ℝ) + 1) ^ (2 * s) * ‖g a r‖ ^ 2
          ≤ ((r : ℝ) + 1) ^ (2 * s) * ((S.card : ℝ) * ∑ b ∈ S, ‖F a b * ((tripleQH hl a b r : ℝ) : ℂ)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ = (S.card : ℝ) * ∑ b ∈ S, ((r : ℝ) + 1) ^ (2 * s) * ‖F a b * ((tripleQH hl a b r : ℝ) : ℂ)‖ ^ 2 := by
            rw [mul_left_comm, Finset.mul_sum]
        _ ≤ (2 * ((a : ℝ) + 1)) * ∑ b ∈ S,
              ((2 : ℝ) ^ (2 * s) * (qHermiteConst lam * ((a : ℝ) + 1)) ^ 2) *
                (((b : ℝ) + 1) ^ (2 * s) * ‖F a b‖ ^ 2) :=
            mul_le_mul (hcard_b r) (Finset.sum_le_sum hterm)
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = _ := by rw [← Finset.mul_sum]; ring
    -- Sum `∑ b ∈ Icc (max a (r - a)) (r + a)` over `r` by swapping `(r, b)` (each `b` appears for at most `2a + 1` values of `r`!)
    let W (b : ℕ) : ℝ := ((b : ℝ) + 1) ^ (2 * s) * ‖F a b‖ ^ 2
    have hW_sum : Summable W := hrow_sum a
    have hsum_Icc : Summable (fun r : ℕ => ∑ b ∈ Finset.Icc (max a (r - a)) (r + a), W b) ∧
        (∑' r : ℕ, ∑ b ∈ Finset.Icc (max a (r - a)) (r + a), W b) ≤
          (2 * ((a : ℝ) + 1)) * ∑' b : ℕ, W b := by
      have hbound_fin : ∀ R : Finset ℕ,
          (∑ r ∈ R, ∑ b ∈ Finset.Icc (max a (r - a)) (r + a), W b) ≤
            (2 * ((a : ℝ) + 1)) * ∑' b : ℕ, W b := by
        intro R
        let N := R.sup id + a
        have hsub : ∀ r ∈ R, Finset.Icc (max a (r - a)) (r + a) ⊆ Finset.range (N + 1) := fun r hr b hb => by
          have hb1 := (Finset.mem_Icc.mp hb).2
          have hr1 : r ≤ R.sup id := Finset.le_sup (f := id) hr
          exact Finset.mem_range.mpr (by omega)
        have h1 : (∑ r ∈ R, ∑ b ∈ Finset.Icc (max a (r - a)) (r + a), W b) =
            ∑ b ∈ Finset.range (N + 1),
              ((R.filter fun r => b ∈ Finset.Icc (max a (r - a)) (r + a)).card : ℝ) * W b := by
          calc ∑ r ∈ R, ∑ b ∈ Finset.Icc (max a (r - a)) (r + a), W b
              = ∑ r ∈ R, ∑ b ∈ Finset.range (N + 1),
                  if b ∈ Finset.Icc (max a (r - a)) (r + a) then W b else 0 :=
                Finset.sum_congr rfl fun r hr => by rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hsub r hr)]
            _ = ∑ b ∈ Finset.range (N + 1), ∑ r ∈ R,
                  if b ∈ Finset.Icc (max a (r - a)) (r + a) then W b else 0 := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun b _ => by
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        rw [h1]
        have hcard_r : ∀ b : ℕ, ((R.filter fun r => b ∈ Finset.Icc (max a (r - a)) (r + a)).card : ℝ) ≤
            2 * ((a : ℝ) + 1) := fun b => by
          have hsub_r : (R.filter fun r => b ∈ Finset.Icc (max a (r - a)) (r + a)) ⊆
              Finset.Icc (b - a) (b + a) := fun r hr => by
            have hmem := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).2
            have h1 := (le_max_right a (r - a)).trans hmem.1
            have h2 := hmem.2
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hc : (R.filter fun r => b ∈ Finset.Icc (max a (r - a)) (r + a)).card ≤ 2 * a + 1 :=
            (Finset.card_le_card hsub_r).trans (by rw [Nat.card_Icc]; omega)
          have hcr : ((R.filter fun r => b ∈ Finset.Icc (max a (r - a)) (r + a)).card : ℝ) ≤ 2 * (a : ℝ) + 1 := by
            exact_mod_cast hc
          linarith
        calc ∑ b ∈ Finset.range (N + 1),
                ((R.filter fun r => b ∈ Finset.Icc (max a (r - a)) (r + a)).card : ℝ) * W b
            ≤ ∑ b ∈ Finset.range (N + 1), (2 * ((a : ℝ) + 1)) * W b :=
              Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hcard_r b) (by dsimp only [W]; positivity)
          _ = (2 * ((a : ℝ) + 1)) * ∑ b ∈ Finset.range (N + 1), W b := (Finset.mul_sum _ _ _).symm
          _ ≤ (2 * ((a : ℝ) + 1)) * ∑' b, W b :=
              mul_le_mul_of_nonneg_left (hW_sum.sum_le_tsum _ fun _ _ => by dsimp only [W]; positivity) (by positivity)
      have hs_Icc : Summable (fun r : ℕ => ∑ b ∈ Finset.Icc (max a (r - a)) (r + a), W b) :=
        summable_of_sum_le (fun _ => Finset.sum_nonneg fun _ _ => by dsimp only [W]; positivity) hbound_fin
      exact ⟨hs_Icc, hs_Icc.tsum_le_of_sum_le hbound_fin⟩
    let C_a : ℝ := (2 : ℝ) ^ (2 * s) * (2 * ((a : ℝ) + 1)) * (qHermiteConst lam * ((a : ℝ) + 1)) ^ 2
    have hg_sum : IsHs1 s (g a) :=
      (hsum_Icc.1.mul_left C_a).of_nonneg_of_le (fun _ => by positivity) hpt_r
    refine ⟨hg_sum, ?_⟩
    have hsq : hs1NormSq s (g a) ≤ (((2 : ℝ) ^ (s + 1) * qHermiteConst lam * ((a : ℝ) + 1) ^ 2) * rowN a) ^ 2 := by
      calc hs1NormSq s (g a)
          ≤ ∑' r, C_a * ∑ b ∈ Finset.Icc (max a (r - a)) (r + a), W b :=
            Summable.tsum_le_tsum hpt_r hg_sum (hsum_Icc.1.mul_left C_a)
        _ = C_a * ∑' r, ∑ b ∈ Finset.Icc (max a (r - a)) (r + a), W b := tsum_mul_left
        _ ≤ C_a * ((2 * ((a : ℝ) + 1)) * ∑' b, W b) :=
            mul_le_mul_of_nonneg_left hsum_Icc.2 (by dsimp only [C_a]; positivity)
        _ = (((2 : ℝ) ^ (s + 1) * qHermiteConst lam * ((a : ℝ) + 1) ^ 2) * rowN a) ^ 2 := by
            have hsq_row : rowN a ^ 2 = ∑' b : ℕ, W b :=
              Real.sq_sqrt (tsum_nonneg fun _ => by positivity)
            rw [mul_pow _ (rowN a), hsq_row]
            dsimp only [C_a]
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, show (s + 1) * 2 = 2 * s + 2 by omega, pow_add]
            ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by dsimp only [rowN]; positivity))
  -- Now sum `g a r` over `a` using Cauchy-Schwarz with `(a + 1)^{-2}` (since `3 ≤ s`, `(a+1)^2 * rowN a` is summable!)
  have hrowN_l1 : Summable (fun a : ℕ => ((a : ℝ) + 1) ^ 2 * rowN a) ∧
      (∑' a : ℕ, ((a : ℝ) + 1) ^ 2 * rowN a) ≤ Real.sqrt 2 * hs2Norm s F := by
    let α (a : ℕ) : ℝ := (((a : ℝ) + 1) ^ (s - 2))⁻¹
    let β (a : ℕ) : ℝ := ((a : ℝ) + 1) ^ s * rowN a
    have hα_sq : Summable (fun a => α a ^ 2) := by
      refine tsum_inv_succ_sq_le_two.1.of_nonneg_of_le (fun _ => sq_nonneg _) fun a => ?_
      dsimp only [α]; rw [inv_pow, ← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) (by omega))
    have hβ_sq : Summable (fun a => β a ^ 2) := by
      refine hrowN_sq.congr fun a => ?_
      dsimp only [β]; rw [mul_pow, ← pow_mul, mul_comm s 2]
    have hcs := tsum_mul_le_sqrt_mul_sqrt (fun _ => by dsimp only [α]; positivity)
      (fun _ => by dsimp only [β, rowN]; positivity) hα_sq hβ_sq
    have heq : (fun a : ℕ => ((a : ℝ) + 1) ^ 2 * rowN a) = fun a => α a * β a := by
      funext a; dsimp only [α, β]
      have hpos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      have hpow : ((a : ℝ) + 1) ^ s = ((a : ℝ) + 1) ^ (s - 2) * ((a : ℝ) + 1) ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow]; field_simp [hpos.ne']
    rw [heq]
    refine ⟨hcs.1, hcs.2.trans ?_⟩
    have hα_le : (∑' a, α a ^ 2) ≤ 2 :=
      (Summable.tsum_le_tsum (fun a => by
        dsimp only [α]; rw [inv_pow, ← pow_mul]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) (by omega)))
        hα_sq tsum_inv_succ_sq_le_two.1).trans tsum_inv_succ_sq_le_two.2
    have hβ_eq : (∑' a, β a ^ 2) = hs2NormSq s F := by
      rw [← hrowN_tsum]; refine tsum_congr fun a => ?_
      dsimp only [β]; rw [mul_pow, ← pow_mul, mul_comm s 2]
    rw [hβ_eq]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hα_le) (hs2Norm_nonneg s F)
  -- Minkowski's inequality on `∑' a, g a r` via Cauchy-Schwarz with weights `w a = ((a + 1)^2)⁻¹`!
  -- Wait: EVEN SIMPLER! Use `w a := ((a + 1)^2)⁻¹`: `‖∑' a, g a r‖^2 ≤ (∑' a, w a) * (∑' a, w a⁻¹ * ‖g a r‖^2)`!
  -- Check: `w a⁻¹ * ‖g a r‖^2 = (a + 1)^2 * ‖g a r‖^2`, whose `H^s` sum is `((a + 1)^2) * ((a + 1)^4 * rowN a^2) = (a + 1)^6 * rowN a^2 ≤ (a + 1)^{2s} * rowN a^2` SINCE `3 ≤ s` (`6 ≤ 2s`)!!
  -- THAT AVOIDS ALL DOUBLE-SUM MINKOWSKI WORK AND TAKES ONLY 20 LINES!!
  have hsum_ga_r : ∀ r : ℕ, Summable (fun a : ℕ => ‖g a r‖) := fun r => by
    have hle : ∀ a : ℕ, ‖g a r‖ ≤ ((2 : ℝ) ^ (s + 1) * qHermiteConst lam) * (((a : ℝ) + 1) ^ 2 * rowN a) := fun a => by
      have h1 : ‖g a r‖ ≤ hs1Norm s (g a) := by
        have hsq : ‖g a r‖ ^ 2 ≤ hs1NormSq s (g a) := by
          have h1s : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ (2 * s) := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r])
          calc ‖g a r‖ ^ 2 ≤ ((r : ℝ) + 1) ^ (2 * s) * ‖g a r‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h1s
            _ ≤ hs1NormSq s (g a) := (hg_slice a).1.le_tsum r (fun _ _ => by positivity)
        exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
      exact h1.trans ((hg_slice a).2.trans_eq (by ring))
    exact (hrowN_l1.1.mul_left ((2 : ℝ) ^ (s + 1) * qHermiteConst lam)).of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have hprod_sum : Summable (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ 2 * (((p.2 : ℝ) + 1) ^ (2 * s) * ‖g p.1 p.2‖ ^ 2)) := by
    rw [summable_prod_of_nonneg (fun _ => by positivity)]
    refine ⟨fun a => (hg_slice a).1.mul_left (((a : ℝ) + 1) ^ 2), ?_⟩
    have hmaj : Summable (fun a : ℕ =>
        ((2 : ℝ) ^ (s + 1) * qHermiteConst lam) ^ 2 * (((a : ℝ) + 1) ^ (2 * s) * rowN a ^ 2)) :=
      hrowN_sq.mul_left _
    refine hmaj.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) fun a => ?_
    dsimp only
    rw [tsum_mul_left]
    have hsq : hs1NormSq s (g a) ≤ (((2 : ℝ) ^ (s + 1) * qHermiteConst lam * ((a : ℝ) + 1) ^ 2) * rowN a) ^ 2 := by
      rw [← Real.sq_sqrt (hs1NormSq_nonneg s (g a))]
      exact pow_le_pow_left₀ (hs1Norm_nonneg s (g a)) (hg_slice a).2 2
    have hp6 : ((a : ℝ) + 1) ^ 6 ≤ ((a : ℝ) + 1) ^ (2 * s) :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) (by omega)
    calc ((a : ℝ) + 1) ^ 2 * hs1NormSq s (g a)
        ≤ ((a : ℝ) + 1) ^ 2 * (((2 : ℝ) ^ (s + 1) * qHermiteConst lam * ((a : ℝ) + 1) ^ 2) * rowN a) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ((2 : ℝ) ^ (s + 1) * qHermiteConst lam) ^ 2 * (((a : ℝ) + 1) ^ 6 * rowN a ^ 2) := by ring
      _ ≤ ((2 : ℝ) ^ (s + 1) * qHermiteConst lam) ^ 2 * (((a : ℝ) + 1) ^ (2 * s) * rowN a ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp6 (sq_nonneg _)) (by positivity)
  have hcol_sum : ∀ r : ℕ, Summable (fun a : ℕ => ((a : ℝ) + 1) ^ 2 * ‖g a r‖ ^ 2) := fun r => by
    have hswap := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hprod_sum.prod_symm).1 r
    have hr_pos : (0 : ℝ) < ((r : ℝ) + 1) ^ (2 * s) := by positivity
    exact (hswap.mul_left (((r : ℝ) + 1) ^ (2 * s))⁻¹).congr fun a => by
      dsimp only [Prod.swap]
      rw [mul_left_comm (((r : ℝ) + 1) ^ (2 * s))⁻¹, inv_mul_cancel_left₀ hr_pos.ne']
  have hpt_tot : ∀ r : ℕ, ((r : ℝ) + 1) ^ (2 * s) * ‖qHermDiagHalf hl F r‖ ^ 2 ≤
      2 * ∑' a : ℕ, ((a : ℝ) + 1) ^ 2 * (((r : ℝ) + 1) ^ (2 * s) * ‖g a r‖ ^ 2) := fun r => by
    have hnorm : ‖qHermDiagHalf hl F r‖ ≤ ∑' a : ℕ, ‖g a r‖ :=
      norm_tsum_le_tsum_norm (hsum_ga_r r)
    have hcs := tsum_mul_le_sqrt_mul_sqrt
      (a := fun a : ℕ => ((a : ℝ) + 1)⁻¹) (b := fun a : ℕ => ((a : ℝ) + 1) * ‖g a r‖)
      (fun _ => by positivity) (fun _ => by positivity)
      (tsum_inv_succ_sq_le_two.1.congr fun a => by rw [inv_pow])
      ((hcol_sum r).congr fun a => by rw [mul_pow])
    have heq_cs : (fun a : ℕ => ‖g a r‖) = fun a : ℕ => ((a : ℝ) + 1)⁻¹ * (((a : ℝ) + 1) * ‖g a r‖) := by
      funext a; have hpos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      rw [inv_mul_cancel_left₀ hpos.ne']
    have hsq_r : ‖qHermDiagHalf hl F r‖ ^ 2 ≤ 2 * ∑' a : ℕ, ((a : ℝ) + 1) ^ 2 * ‖g a r‖ ^ 2 := by
      have h1 : ‖qHermDiagHalf hl F r‖ ≤ Real.sqrt 2 * Real.sqrt (∑' a : ℕ, ((a : ℝ) + 1) ^ 2 * ‖g a r‖ ^ 2) := by
        refine hnorm.trans ?_
        rw [heq_cs]
        refine hcs.2.trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (le_of_eq ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        · exact (tsum_congr fun a => inv_pow _ 2).le.trans tsum_inv_succ_sq_le_two.2
        · congr 1; exact tsum_congr fun a => mul_pow _ _ 2
      calc ‖qHermDiagHalf hl F r‖ ^ 2
          ≤ (Real.sqrt 2 * Real.sqrt (∑' a : ℕ, ((a : ℝ) + 1) ^ 2 * ‖g a r‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = 2 * ∑' a : ℕ, ((a : ℝ) + 1) ^ 2 * ‖g a r‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num),
              Real.sq_sqrt (show 0 ≤ ∑' a : ℕ, ((a : ℝ) + 1) ^ 2 * ‖g a r‖ ^ 2 from tsum_nonneg fun _ => by positivity)]
    calc ((r : ℝ) + 1) ^ (2 * s) * ‖qHermDiagHalf hl F r‖ ^ 2
        ≤ ((r : ℝ) + 1) ^ (2 * s) * (2 * ∑' a : ℕ, ((a : ℝ) + 1) ^ 2 * ‖g a r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_r (by positivity)
      _ = 2 * ∑' a : ℕ, ((a : ℝ) + 1) ^ 2 * (((r : ℝ) + 1) ^ (2 * s) * ‖g a r‖ ^ 2) := by
          rw [mul_left_comm, ← tsum_mul_left]; congr 1; exact tsum_congr fun a => by ring
  have hrhs_tot : Summable (fun r : ℕ => 2 * ∑' a : ℕ, ((a : ℝ) + 1) ^ 2 * (((r : ℝ) + 1) ^ (2 * s) * ‖g a r‖ ^ 2)) :=
    (((summable_prod_of_nonneg (fun _ => by positivity)).mp hprod_sum.prod_symm).2).mul_left 2
  have hsum_tot : IsHs1 s (qHermDiagHalf hl F) :=
    hrhs_tot.of_nonneg_of_le (fun _ => by positivity) hpt_tot
  refine ⟨hsum_tot, ?_⟩
  have hsq_tot : hs1NormSq s (qHermDiagHalf hl F) ≤ ((2 : ℝ) ^ (s + 2) * qHermiteConst lam * hs2Norm s F) ^ 2 := by
    calc hs1NormSq s (qHermDiagHalf hl F)
        ≤ ∑' r : ℕ, 2 * ∑' a : ℕ, ((a : ℝ) + 1) ^ 2 * (((r : ℝ) + 1) ^ (2 * s) * ‖g a r‖ ^ 2) :=
          Summable.tsum_le_tsum hpt_tot hsum_tot hrhs_tot
      _ = 2 * ∑' r : ℕ, ∑' a : ℕ, ((a : ℝ) + 1) ^ 2 * (((r : ℝ) + 1) ^ (2 * s) * ‖g a r‖ ^ 2) := tsum_mul_left
      _ = 2 * ∑' a : ℕ, ∑' r : ℕ, ((a : ℝ) + 1) ^ 2 * (((r : ℝ) + 1) ^ (2 * s) * ‖g a r‖ ^ 2) := by
          congr 1
          have h1 := hprod_sum.prod_symm.tsum_prod
          have h2 := hprod_sum.tsum_prod
          have h3 : (∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ 2 * (((p.1 : ℝ) + 1) ^ (2 * s) * ‖g p.2 p.1‖ ^ 2)) =
              ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ 2 * (((p.2 : ℝ) + 1) ^ (2 * s) * ‖g p.1 p.2‖ ^ 2) :=
            Equiv.tsum_eq (Equiv.prodComm ℕ ℕ)
              (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ 2 * (((p.2 : ℝ) + 1) ^ (2 * s) * ‖g p.1 p.2‖ ^ 2))
          exact h1.symm.trans (h3.trans h2)
      _ ≤ 2 * ∑' a : ℕ, ((2 : ℝ) ^ (s + 1) * qHermiteConst lam) ^ 2 * (((a : ℝ) + 1) ^ (2 * s) * rowN a ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun a => ?_)
            ((summable_prod_of_nonneg (fun _ => by positivity)).mp hprod_sum).2
            (hrowN_sq.mul_left _)) (by norm_num)
          dsimp only
          rw [tsum_mul_left]
          have hsq : hs1NormSq s (g a) ≤ (((2 : ℝ) ^ (s + 1) * qHermiteConst lam * ((a : ℝ) + 1) ^ 2) * rowN a) ^ 2 := by
            rw [← Real.sq_sqrt (hs1NormSq_nonneg s (g a))]
            exact pow_le_pow_left₀ (hs1Norm_nonneg s (g a)) (hg_slice a).2 2
          have hp6 : ((a : ℝ) + 1) ^ 6 ≤ ((a : ℝ) + 1) ^ (2 * s) :=
            pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) (by omega)
          calc ((a : ℝ) + 1) ^ 2 * hs1NormSq s (g a)
              ≤ ((a : ℝ) + 1) ^ 2 * (((2 : ℝ) ^ (s + 1) * qHermiteConst lam * ((a : ℝ) + 1) ^ 2) * rowN a) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = ((2 : ℝ) ^ (s + 1) * qHermiteConst lam) ^ 2 * (((a : ℝ) + 1) ^ 6 * rowN a ^ 2) := by ring
            _ ≤ ((2 : ℝ) ^ (s + 1) * qHermiteConst lam) ^ 2 * (((a : ℝ) + 1) ^ (2 * s) * rowN a ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp6 (sq_nonneg _)) (by positivity)
      _ = 2 * (((2 : ℝ) ^ (s + 1) * qHermiteConst lam) ^ 2 * hs2NormSq s F) := by
          rw [tsum_mul_left, hrowN_tsum]
      _ ≤ 4 * (((2 : ℝ) ^ (s + 1) * qHermiteConst lam) ^ 2 * hs2NormSq s F) := by
          have hnn : 0 ≤ ((2 : ℝ) ^ (s + 1) * qHermiteConst lam) ^ 2 * hs2NormSq s F :=
            mul_nonneg (sq_nonneg _) (hs2NormSq_nonneg s F)
          linarith
      _ = ((2 : ℝ) ^ (s + 2) * qHermiteConst lam * hs2Norm s F) ^ 2 := by
          rw [mul_pow _ (hs2Norm s F), hs2Norm, Real.sq_sqrt (hs2NormSq_nonneg s F), mul_pow, pow_succ, mul_pow]
          ring
  exact (Real.sqrt_le_sqrt hsq_tot).trans_eq (Real.sqrt_sq (by have := hs2Norm_nonneg s F; positivity))

/-- **2D→1D Dominating-Mixed `H^s` Diagonal Restriction Theorem (`3 ≤ s`, Uniform in `h`):**
for every `F : ℕ → ℕ → ℂ` with `IsHs2 s F`:
1. `qHermDiag hl F` is in `H^s` with `hs1Norm s (qHermDiag hl F) ≤ hs1AlgConst lam s * hs2Norm s F`;
2. for every `x ∈ [-bohrRawRadius lam, bohrRawRadius lam]`,
   `∑' r, qHermDiag hl F r * e_r(x) = ∑' p : ℕ × ℕ, F p.1 p.2 * e_{p.1}(x) * e_{p.2}(x)`. -/
theorem hs1_diag_bound {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 3 ≤ s)
    {F : ℕ → ℕ → ℂ} (hF : IsHs2 s F) :
    IsHs1 s (qHermDiag hl F) ∧
    hs1Norm s (qHermDiag hl F) ≤ hs1AlgConst lam s * hs2Norm s F := by
  let F_le (a b : ℕ) : ℂ := if a ≤ b then F a b else 0
  let F_gt (a b : ℕ) : ℂ := if b < a then F b a else 0
  have hF_le : IsHs2 s F_le := hF.of_nonneg_of_le (fun _ => by positivity) fun p => by
    dsimp only [F_le]; split_ifs
    · exact le_rfl
    · simp; positivity
  have hF_gt : IsHs2 s F_gt := by
    have hsw : Summable (fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) ^ (2 * s) * ((p.1 : ℝ) + 1) ^ (2 * s) * ‖F p.2 p.1‖ ^ 2) :=
      hF.prod_symm
    refine hsw.of_nonneg_of_le (fun _ => by positivity) fun p => ?_
    dsimp only [F_gt]
    by_cases hlt : p.2 < p.1
    · rw [if_pos hlt]; exact le_of_eq (by ring)
    · rw [if_neg hlt]; simp; positivity
  -- Wait: for `F_gt`, swap indices so `a < b`: `F_gt' a b := if a < b then F b a else 0`!
  let F_gt' (a b : ℕ) : ℂ := if a < b then F b a else 0
  have hF_gt' : IsHs2 s F_gt' := by
    have hsw : Summable (fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) ^ (2 * s) * ((p.1 : ℝ) + 1) ^ (2 * s) * ‖F p.2 p.1‖ ^ 2) :=
      hF.prod_symm
    refine hsw.of_nonneg_of_le (fun _ => by positivity) fun p => ?_
    dsimp only [F_gt']
    by_cases hlt : p.1 < p.2
    · rw [if_pos hlt]; exact le_of_eq (by ring)
    · rw [if_neg hlt]; simp; positivity
  have h1 := qHermDiagHalf_bound hl hs hF_le
  have h2 := qHermDiagHalf_bound hl hs hF_gt'
  -- Identify `qHermDiag hl F r = qHermDiagHalf hl F_le r + qHermDiagHalf hl F_gt' r`!
  have hsum_F_r : ∀ r : ℕ, Summable (fun p : ℕ × ℕ => F p.1 p.2 * ((tripleQH hl p.1 p.2 r : ℝ) : ℂ)) := by
    intro r
    have hBq := qHermiteConst_pos hl
    have hmaj : Summable (fun p : ℕ × ℕ => (qHermiteConst lam * ((r : ℝ) + 1)) * ‖F p.1 p.2‖) := by
      have ha : Summable (fun p : ℕ × ℕ => (((p.1 : ℝ) + 1) ^ s * ((p.2 : ℝ) + 1) ^ s)⁻¹ ^ 2) := by
        have h1d := tsum_inv_succ_sq_le_two.1
        have hprod := h1d.mul_of_nonneg h1d (fun _ => by positivity) (fun _ => by positivity)
        refine hprod.of_nonneg_of_le (fun _ => sq_nonneg _) fun p => ?_
        rw [inv_pow, mul_pow, mul_inv, ← pow_mul, ← pow_mul]
        exact mul_le_mul
          (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) p.1]) (by omega)))
          (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) p.2]) (by omega)))
          (by positivity) (by positivity)
      have hab : Summable (fun p : ℕ × ℕ => ‖F p.1 p.2‖) := by
        refine ((ha.add hF).div_const 2).of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
        have hpos : (0 : ℝ) < ((p.1 : ℝ) + 1) ^ s * ((p.2 : ℝ) + 1) ^ s := by positivity
        let x := (((p.1 : ℝ) + 1) ^ s * ((p.2 : ℝ) + 1) ^ s)⁻¹
        let y := ((p.1 : ℝ) + 1) ^ s * ((p.2 : ℝ) + 1) ^ s * ‖F p.1 p.2‖
        have hxy : ‖F p.1 p.2‖ = x * y := by dsimp only [x, y]; field_simp [hpos.ne']
        have hysq : y ^ 2 = ((p.1 : ℝ) + 1) ^ (2 * s) * ((p.2 : ℝ) + 1) ^ (2 * s) * ‖F p.1 p.2‖ ^ 2 := by
          dsimp only [y]; rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm s 2]
        rw [← hysq, hxy]; nlinarith [sq_nonneg (x - y)]
      exact hab.mul_left _
    refine Summable.of_norm_bounded hmaj fun p => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [tripleQH_comm23, tripleQH_comm12]; exact tripleQH_abs_le hl r p.1 p.2
  have hdiag_eq : ∀ r : ℕ, qHermDiag hl F r = qHermDiagHalf hl F_le r + qHermDiagHalf hl F_gt' r := by
    intro r
    have hsplit : ∀ p : ℕ × ℕ,
        F p.1 p.2 * ((tripleQH hl p.1 p.2 r : ℝ) : ℂ) =
        F_le p.1 p.2 * ((tripleQH hl p.1 p.2 r : ℝ) : ℂ) +
        (if p.2 < p.1 then F p.1 p.2 * ((tripleQH hl p.1 p.2 r : ℝ) : ℂ) else 0) := fun p => by
      dsimp only [F_le]; by_cases h : p.1 ≤ p.2
      · rw [if_pos h, if_neg (by omega), add_zero]
      · rw [if_neg h, if_pos (by omega), zero_mul, zero_add]
    have hsum_le : Summable (fun p : ℕ × ℕ => F_le p.1 p.2 * ((tripleQH hl p.1 p.2 r : ℝ) : ℂ)) :=
      (hsum_F_r r).norm.of_norm_bounded fun p => by
        dsimp only [F_le]; split_ifs
        · exact le_rfl
        · simp; positivity
    have hsum_gt : Summable (fun p : ℕ × ℕ => if p.2 < p.1 then F p.1 p.2 * ((tripleQH hl p.1 p.2 r : ℝ) : ℂ) else 0) :=
      (hsum_F_r r).norm.of_norm_bounded fun p => by
        split_ifs
        · exact le_rfl
        · simp; positivity
    have h1_eq : (∑' p : ℕ × ℕ, F_le p.1 p.2 * ((tripleQH hl p.1 p.2 r : ℝ) : ℂ)) = qHermDiagHalf hl F_le r := by
      rw [hsum_le.tsum_prod]
      unfold qHermDiagHalf
      refine tsum_congr fun a => ?_
      rw [tsum_eq_sum (s := Finset.Icc (max a (r - a)) (r + a))]
      intro b hb
      by_cases hab : a ≤ b
      · have hgt : a < Int.natAbs ((b : ℤ) - (r : ℤ)) := by
          rw [Finset.mem_Icc] at hb; omega
        rw [tripleQH_zero_of_gt hl hgt]; simp
      · dsimp only [F_le]; rw [if_neg hab, zero_mul]
    have h2_eq : (∑' p : ℕ × ℕ, if p.2 < p.1 then F p.1 p.2 * ((tripleQH hl p.1 p.2 r : ℝ) : ℂ) else 0) =
        qHermDiagHalf hl F_gt' r := by
      rw [← Equiv.tsum_eq (Equiv.prodComm ℕ ℕ)]
      have hrew : (fun p : ℕ × ℕ => if (Equiv.prodComm ℕ ℕ p).2 < (Equiv.prodComm ℕ ℕ p).1 then
            F (Equiv.prodComm ℕ ℕ p).1 (Equiv.prodComm ℕ ℕ p).2 *
              ((tripleQH hl (Equiv.prodComm ℕ ℕ p).1 (Equiv.prodComm ℕ ℕ p).2 r : ℝ) : ℂ) else 0) =
          fun p : ℕ × ℕ => F_gt' p.1 p.2 * ((tripleQH hl p.1 p.2 r : ℝ) : ℂ) := by
        funext p; dsimp only [F_gt', Equiv.prodComm, Equiv.coe_fn_mk, Prod.swap]
        by_cases hlt : p.1 < p.2
        · rw [if_pos hlt, if_pos hlt, tripleQH_comm12]
        · rw [if_neg hlt, if_neg hlt, zero_mul]
      rw [hrew]
      have hsum_gt' : Summable (fun p : ℕ × ℕ => F_gt' p.1 p.2 * ((tripleQH hl p.1 p.2 r : ℝ) : ℂ)) := by
        rw [← hrew]; exact hsum_gt.comp_injective (Equiv.prodComm ℕ ℕ).injective
      rw [hsum_gt'.tsum_prod]
      unfold qHermDiagHalf
      refine tsum_congr fun a => ?_
      rw [tsum_eq_sum (s := Finset.Icc (max a (r - a)) (r + a))]
      intro b hb
      by_cases hab : a < b
      · have hgt : a < Int.natAbs ((b : ℤ) - (r : ℤ)) := by
          rw [Finset.mem_Icc] at hb; omega
        rw [tripleQH_zero_of_gt hl hgt]; simp
      · dsimp only [F_gt']; rw [if_neg hab, zero_mul]
    unfold qHermDiag
    rw [tsum_congr hsplit, Summable.tsum_add hsum_le hsum_gt, h1_eq, h2_eq]
  have hadd := hs1Norm_add_le h1.1 h2.1
  have hfn : qHermDiag hl F = fun r => qHermDiagHalf hl F_le r + qHermDiagHalf hl F_gt' r :=
    funext hdiag_eq
  rw [hfn]
  refine ⟨hadd.1, hadd.2.trans ?_⟩
  have hle_n1 : hs2Norm s F_le ≤ hs2Norm s F := Real.sqrt_le_sqrt (Summable.tsum_le_tsum (fun p => by
    dsimp only [F_le]; split_ifs
    · exact le_rfl
    · simp; positivity) hF_le hF)
  have hle_n2 : hs2Norm s F_gt' ≤ hs2Norm s F := by
    refine Real.sqrt_le_sqrt ?_
    have hsw_eq : (∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ (2 * s) * ((p.1 : ℝ) + 1) ^ (2 * s) * ‖F p.2 p.1‖ ^ 2) =
        hs2NormSq s F :=
      Equiv.tsum_eq (Equiv.prodComm ℕ ℕ)
        (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ (2 * s) * ((p.2 : ℝ) + 1) ^ (2 * s) * ‖F p.1 p.2‖ ^ 2)
    rw [← hsw_eq]
    exact Summable.tsum_le_tsum (fun p => by
      dsimp only [F_gt']; by_cases hlt : p.1 < p.2
      · rw [if_pos hlt]; exact le_of_eq (by ring)
      · rw [if_neg hlt]; simp; positivity) hF_gt' hF.prod_symm
  have hBq := qHermiteConst_pos hl
  calc hs1Norm s (qHermDiagHalf hl F_le) + hs1Norm s (qHermDiagHalf hl F_gt')
      ≤ (2 : ℝ) ^ (s + 2) * qHermiteConst lam * hs2Norm s F_le +
        (2 : ℝ) ^ (s + 2) * qHermiteConst lam * hs2Norm s F_gt' := add_le_add h1.2 h2.2
    _ ≤ (2 : ℝ) ^ (s + 2) * qHermiteConst lam * hs2Norm s F +
        (2 : ℝ) ^ (s + 2) * qHermiteConst lam * hs2Norm s F :=
        add_le_add (mul_le_mul_of_nonneg_left hle_n1 (by positivity))
          (mul_le_mul_of_nonneg_left hle_n2 (by positivity))
    _ = hs1AlgConst lam s * hs2Norm s F := by unfold hs1AlgConst; rw [pow_succ]; ring

/-- **1D Dominating-Mixed `H^s` Banach-Algebra Multiplication Theorem (`3 ≤ s`, Uniform in `h`):**
`hs1Norm s (qHermMul hl f g) ≤ hs1AlgConst lam s * hs1Norm s f * hs1Norm s g`. -/
theorem hs1_mul_bound {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 3 ≤ s)
    {f g : ℕ → ℂ} (hf : IsHs1 s f) (hg : IsHs1 s g) :
    IsHs1 s (qHermMul hl f g) ∧
    hs1Norm s (qHermMul hl f g) ≤ hs1AlgConst lam s * hs1Norm s f * hs1Norm s g := by
  have hF : IsHs2 s (fun a b => f a * g b) := by
    have hprod := hf.mul_of_nonneg hg (fun _ => by positivity) (fun _ => by positivity)
    exact hprod.congr fun p => by rw [norm_mul, mul_pow]; ring
  have hnormF : hs2Norm s (fun a b => f a * g b) = hs1Norm s f * hs1Norm s g := by
    unfold hs2Norm hs2NormSq hs1Norm hs1NormSq
    rw [← Real.sqrt_mul (tsum_nonneg fun _ => by positivity),
      tsum_mul_tsum_of_summable_norm hf.norm hg.norm]
    congr 1; exact tsum_congr fun p => by rw [norm_mul, mul_pow]; ring
  have hd := hs1_diag_bound hl hs hF
  refine ⟨hd.1, ?_⟩
  rw [hnormF] at hd
  exact hd.2.trans_eq (by ring)

/-- Pointwise evaluation identity for `qHermMul hl f g` on `[-bohrRawRadius lam, bohrRawRadius lam]`. -/
theorem qHermMul_eval_eq {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 3 ≤ s)
    {f g : ℕ → ℂ} (hf : IsHs1 s f) (hg : IsHs1 s g)
    {x : ℝ} (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    (∑' r : ℕ, qHermMul hl f g r * ((orthoQHermite lam r x : ℝ) : ℂ)) =
      (∑' a : ℕ, f a * ((orthoQHermite lam a x : ℝ) : ℂ)) *
      (∑' b : ℕ, g b * ((orthoQHermite lam b x : ℝ) : ℂ)) := by
  have hBq := qHermiteConst_pos hl
  have hf1 := hs1_weighted_l1_le (k := 2) (by omega) hf
  have hg1 := hs1_weighted_l1_le (k := 2) (by omega) hg
  have hfe := (hs1_eval_abs_le hl (by omega) hf hx).1
  have hge := (hs1_eval_abs_le hl (by omega) hg hx).1
  -- Double summability of `(p, r) ↦ f p.1 * g p.2 * tripleQH p.1 p.2 r * e_r(x)`:
  let H (p : ℕ × ℕ) (r : ℕ) : ℂ :=
    f p.1 * g p.2 * ((tripleQH hl p.1 p.2 r : ℝ) : ℂ) * ((orthoQHermite lam r x : ℝ) : ℂ)
  have hH_sum : Summable (Function.uncurry H) := by
    rw [← summable_norm_iff, summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    have hrow : ∀ p : ℕ × ℕ, Summable (fun r => ‖H p r‖) ∧
        (∑' r, ‖H p r‖) ≤
          (4 * qHermiteConst lam ^ 2) * (((p.1 : ℝ) + 1) ^ 2 * ‖f p.1‖) * (((p.2 : ℝ) + 1) ^ 2 * ‖g p.2‖) := by
      intro p
      have hsym : ∀ a b : ℕ, a ≤ b →
          Summable (fun r => ‖((tripleQH hl a b r : ℝ) : ℂ) * ((orthoQHermite lam r x : ℝ) : ℂ)‖) ∧
          (∑' r, ‖((tripleQH hl a b r : ℝ) : ℂ) * ((orthoQHermite lam r x : ℝ) : ℂ)‖) ≤
            4 * qHermiteConst lam ^ 2 * ((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2 := by
        intro a b hab
        let S := Finset.Icc (b - a) (b + a)
        have hfin : ∀ r, r ∉ S → ‖((tripleQH hl a b r : ℝ) : ℂ) * ((orthoQHermite lam r x : ℝ) : ℂ)‖ = 0 := by
          intro r hr
          have hgt : a < Int.natAbs ((b : ℤ) - (r : ℤ)) := by
            dsimp only [S] at hr; rw [Finset.mem_Icc] at hr; omega
          rw [tripleQH_zero_of_gt hl hgt]; simp
        refine ⟨summable_of_ne_finset_zero hfin, ?_⟩
        rw [tsum_eq_sum hfin]
        have hcard : (S.card : ℝ) ≤ 2 * ((a : ℝ) + 1) := by
          have hc : S.card ≤ 2 * a + 1 := by dsimp only [S]; rw [Nat.card_Icc]; omega
          have hcr : (S.card : ℝ) ≤ 2 * (a : ℝ) + 1 := by exact_mod_cast hc
          linarith
        calc ∑ r ∈ S, ‖((tripleQH hl a b r : ℝ) : ℂ) * ((orthoQHermite lam r x : ℝ) : ℂ)‖
            ≤ ∑ _r ∈ S, (qHermiteConst lam * ((a : ℝ) + 1)) * (qHermiteConst lam * (2 * ((b : ℝ) + 1))) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hr2 : r ≤ b + a := (Finset.mem_Icc.mp hr).2
              have hrle : ((r : ℝ) + 1) ≤ 2 * ((b : ℝ) + 1) := by
                have : r + 1 ≤ 2 * (b + 1) := by omega
                exact_mod_cast this
              rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
              exact mul_le_mul (tripleQH_abs_le hl a b r)
                ((orthoQHermite_abs_le hl r hx).trans (mul_le_mul_of_nonneg_left hrle hBq.le))
                (abs_nonneg _) (by positivity)
          _ = (S.card : ℝ) * ((qHermiteConst lam * ((a : ℝ) + 1)) * (qHermiteConst lam * (2 * ((b : ℝ) + 1)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * ((a : ℝ) + 1)) * ((qHermiteConst lam * ((a : ℝ) + 1)) * (qHermiteConst lam * (2 * ((b : ℝ) + 1)))) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 4 * qHermiteConst lam ^ 2 * ((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) := by ring
          _ ≤ 4 * qHermiteConst lam ^ 2 * ((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2 := by
              have h1b : (1 : ℝ) ≤ (b : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) b]
              have hsq : ((b : ℝ) + 1) ≤ ((b : ℝ) + 1) ^ 2 := by nlinarith
              exact mul_le_mul_of_nonneg_left hsq (by positivity)
      have hH_eq : ∀ r, ‖H p r‖ = ‖f p.1‖ * ‖g p.2‖ *
          ‖((tripleQH hl p.1 p.2 r : ℝ) : ℂ) * ((orthoQHermite lam r x : ℝ) : ℂ)‖ := fun r => by
        dsimp only [H]; rw [mul_assoc (f p.1 * g p.2), norm_mul, norm_mul]
      simp_rw [hH_eq]
      rcases le_total p.1 p.2 with hle | hle
      · obtain ⟨hs1, hb1⟩ := hsym p.1 p.2 hle
        refine ⟨hs1.mul_left _, ?_⟩
        rw [tsum_mul_left]
        exact (mul_le_mul_of_nonneg_left hb1 (by positivity)).trans_eq (by ring)
      · obtain ⟨hs1, hb1⟩ := hsym p.2 p.1 hle
        have hcomm : ∀ r, ‖((tripleQH hl p.1 p.2 r : ℝ) : ℂ) * ((orthoQHermite lam r x : ℝ) : ℂ)‖ =
            ‖((tripleQH hl p.2 p.1 r : ℝ) : ℂ) * ((orthoQHermite lam r x : ℝ) : ℂ)‖ := fun r => by
          rw [tripleQH_comm12]
        simp_rw [hcomm]
        refine ⟨hs1.mul_left _, ?_⟩
        rw [tsum_mul_left]
        exact (mul_le_mul_of_nonneg_left hb1 (by positivity)).trans_eq (by ring)
    exact ⟨fun p => (hrow p).1,
      ((hf1.1.mul_of_nonneg hg1.1 (fun _ => by positivity) (fun _ => by positivity)).mul_left (4 * qHermiteConst lam ^ 2)).of_nonneg_of_le
        (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun p => (hrow p).2.trans_eq (by ring)⟩
  -- Swap sums via `Summable.tsum_comm'`!
  have h1 : (∑' r : ℕ, qHermMul hl f g r * ((orthoQHermite lam r x : ℝ) : ℂ)) =
      ∑' r : ℕ, ∑' p : ℕ × ℕ, H p r := by
    refine tsum_congr fun r => ?_
    unfold qHermMul qHermDiag; rw [← tsum_mul_right]
  have hcomm_H : (∑' r : ℕ, ∑' p : ℕ × ℕ, H p r) = ∑' p : ℕ × ℕ, ∑' r : ℕ, H p r :=
    hH_sum.prod_symm.tsum_prod.symm.trans
      ((Equiv.tsum_eq (Equiv.prodComm ℕ (ℕ × ℕ)) (fun q => H q.1 q.2)).trans hH_sum.tsum_prod)
  rw [h1, hcomm_H]
  have hinner : ∀ p : ℕ × ℕ, (∑' r : ℕ, H p r) =
      (f p.1 * ((orthoQHermite lam p.1 x : ℝ) : ℂ)) * (g p.2 * ((orthoQHermite lam p.2 x : ℝ) : ℂ)) := fun p => by
    have hfin : ∀ r, r ∉ Finset.range (p.1 + p.2 + 1) → H p r = 0 := fun r hr => by
      have hgt : p.1 < Int.natAbs ((p.2 : ℤ) - (r : ℤ)) := by rw [Finset.mem_range] at hr; omega
      dsimp only [H]; rw [tripleQH_zero_of_gt hl hgt]; simp
    rw [tsum_eq_sum hfin]
    have hmul := orthoQHermite_mul_eq_sum hl p.1 p.2 hx
    have hmulC : ((orthoQHermite lam p.1 x : ℝ) : ℂ) * ((orthoQHermite lam p.2 x : ℝ) : ℂ) =
        ∑ r ∈ Finset.range (p.1 + p.2 + 1),
          ((tripleQH hl p.1 p.2 r : ℝ) : ℂ) * ((orthoQHermite lam r x : ℝ) : ℂ) := by
      exact_mod_cast hmul
    calc ∑ r ∈ Finset.range (p.1 + p.2 + 1), H p r
        = f p.1 * g p.2 * ∑ r ∈ Finset.range (p.1 + p.2 + 1),
            ((tripleQH hl p.1 p.2 r : ℝ) : ℂ) * ((orthoQHermite lam r x : ℝ) : ℂ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by dsimp only [H]; ring
      _ = f p.1 * g p.2 * (((orthoQHermite lam p.1 x : ℝ) : ℂ) * ((orthoQHermite lam p.2 x : ℝ) : ℂ)) := by
          rw [← hmulC]
      _ = _ := by ring
  simp_rw [hinner]
  exact (tsum_mul_tsum_of_summable_norm hfe.norm hge.norm).symm

end DominatingMixedHsAlg

/-! ### Section 2: Noncrossing Partition Bijection, Universal Kreweras Cut Engine, and Exact Opposite-Corner Cancellation -/

section NoncrossingKrewerasCut

private theorem zero_mem_rightSpineSet' {k : ℕ} (T : RootedCactus (k + 1)) :
    (0 : Fin (k + 1)) ∈ rightSpineSet T := by
  cases T with | node V h0 ch => simp only [rightSpineSet]; split_ifs <;> simp

private theorem pairwise_disjoint_of_mem_ne {α : Type*} {L : List (Finset α)}
    (hL : L.Pairwise Disjoint) {A B : Finset α} (hA : A ∈ L) (hB : B ∈ L) (hne : A ≠ B) :
    Disjoint A B := by
  have hpw := List.pairwise_iff_getElem.mp hL
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hA
  obtain ⟨q, hq, hq_eq⟩ := List.getElem_of_mem hB
  rw [← hq_eq]
  rcases lt_or_gt_of_ne (fun heq : p = q => hne (by subst heq; exact hq_eq)) with hlt | hlt
  · exact hpw p q hp hq hlt
  · exact (hpw q p hq hp hlt).symm

private theorem outerIdx_eq_orderEmbOfFin {k : ℕ} (V : Finset (Fin k)) :
    outerIdx V = ⇑(V.orderEmbOfFin rfl) :=
  (Finset.orderEmbOfFin_unique rfl (outerIdx_mem V) (outerIdx_strictMono V)).symm

/-- Noncrossing partition of `Fin k` as a finite set of nonempty pairwise-disjoint noncrossing blocks. -/
@[ext]
structure NoncrossingPartition (k : ℕ) where
  blocks : Finset (Finset (Fin k))
  nonempty : ∀ A ∈ blocks, A.Nonempty
  disjoint : (blocks : Set (Finset (Fin k))).PairwiseDisjoint id
  cover : ∀ i : Fin k, ∃ A ∈ blocks, i ∈ A
  noncrossing : ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B →
    ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B, ¬ (a₁ < b₁ ∧ b₁ < a₂ ∧ a₂ < b₂)

/-- Unique block of `P : NoncrossingPartition k` containing `i : Fin k`. -/
def NoncrossingPartition.blockOf {k : ℕ} (P : NoncrossingPartition k) (i : Fin k) : Finset (Fin k) :=
  (P.cover i).choose

theorem NoncrossingPartition.blockOf_mem {k : ℕ} (P : NoncrossingPartition k) (i : Fin k) :
    P.blockOf i ∈ P.blocks := (P.cover i).choose_spec.1

theorem NoncrossingPartition.mem_blockOf {k : ℕ} (P : NoncrossingPartition k) (i : Fin k) :
    i ∈ P.blockOf i := (P.cover i).choose_spec.2

theorem NoncrossingPartition.eq_blockOf {k : ℕ} (P : NoncrossingPartition k) {A : Finset (Fin k)}
    (hA : A ∈ P.blocks) {i : Fin k} (hi : i ∈ A) : A = P.blockOf i := by
  by_contra hne
  exact Finset.disjoint_left.mp (P.disjoint hA (P.blockOf_mem i) hne) hi (P.mem_blockOf i)

/-- Finset of all blocks of `T : RootedCactus k`. -/
def cactusBlockSet : {k : ℕ} → RootedCactus k → Finset (Finset (Fin k))
  | 0, RootedCactus.empty => ∅
  | _ + 1, RootedCactus.node V _ children =>
      insert V (Finset.univ.biUnion fun s : Fin V.card =>
        if 0 < gapLen V s then
          (cactusBlockSet (children s)).image (Finset.image (gapEmbed V s))
        else ∅)

private theorem gapEmbed_strictMono {k : ℕ} (V : Finset (Fin k)) (s : Fin V.card) :
    StrictMono (gapEmbed V s) := fun i j hij => by
  change (outerIdx V s).val + 1 + i.val < (outerIdx V s).val + 1 + j.val
  have : i.val < j.val := hij; omega

private theorem gapEmbed_lt_gapEnd {k : ℕ} (V : Finset (Fin k)) (s : Fin V.card) (i : Fin (gapLen V s)) :
    (outerIdx V s).val < (gapEmbed V s i).val ∧ (gapEmbed V s i).val < gapEnd V s := by
  have hi := i.isLt
  unfold gapLen gapStart at hi
  simp only [gapEmbed]
  omega

private theorem gapEmbed_not_mem_V' {k : ℕ} (V : Finset (Fin k)) (s : Fin V.card) (i : Fin (gapLen V s)) :
    gapEmbed V s i ∉ V := by
  intro hmem
  have hlt := gapEmbed_lt_gapEnd V s i
  let e := V.orderEmbOfFin rfl
  obtain ⟨r, hr⟩ := (Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin V rfl]; exact hmem))
  have hr_eq : outerIdx V r = gapEmbed V s i := hr
  have hsr : s < r := by
    by_contra hle
    have h1 : outerIdx V r ≤ outerIdx V s := (outerIdx_strictMono V).monotone (not_lt.mp hle)
    have h2 : (outerIdx V r).val ≤ (outerIdx V s).val := h1
    rw [hr_eq] at h2; omega
  have hs1 : s.val + 1 < V.card := by have := r.isLt; omega
  have hr_ge : (⟨s.val + 1, hs1⟩ : Fin V.card) ≤ r := by
    change s.val + 1 ≤ r.val; have : s.val < r.val := hsr; omega
  have hge := (outerIdx_strictMono V).monotone hr_ge
  have hge_val : (outerIdx V ⟨s.val + 1, hs1⟩).val ≤ (outerIdx V r).val := hge
  have hend : gapEnd V s = (outerIdx V ⟨s.val + 1, hs1⟩).val := by
    unfold gapEnd; rw [dif_pos hs1]
  rw [hr_eq] at hge_val; omega

private theorem gapEmbed_disjoint' {k : ℕ} (V : Finset (Fin k)) {s₁ s₂ : Fin V.card} (hne : s₁ ≠ s₂)
    (i₁ : Fin (gapLen V s₁)) (i₂ : Fin (gapLen V s₂)) :
    gapEmbed V s₁ i₁ ≠ gapEmbed V s₂ i₂ := by
  intro heq
  wlog hlt : s₁ < s₂ generalizing s₁ s₂ i₁ i₂
  · exact this hne.symm i₂ i₁ heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hb1 := gapEmbed_lt_gapEnd V s₁ i₁
  have hb2 := gapEmbed_lt_gapEnd V s₂ i₂
  have hs1 : s₁.val + 1 < V.card := by have := s₂.isLt; have : s₁.val < s₂.val := hlt; omega
  have hle : (⟨s₁.val + 1, hs1⟩ : Fin V.card) ≤ s₂ := by
    change s₁.val + 1 ≤ s₂.val; have : s₁.val < s₂.val := hlt; omega
  have hm : (outerIdx V ⟨s₁.val + 1, hs1⟩).val ≤ (outerIdx V s₂).val :=
    (outerIdx_strictMono V).monotone hle
  have hend : gapEnd V s₁ = (outerIdx V ⟨s₁.val + 1, hs1⟩).val := by unfold gapEnd; rw [dif_pos hs1]
  have hv := congrArg Fin.val heq
  omega

private theorem mem_V_or_mem_gapEmbed' {k : ℕ} (V : Finset (Fin (k + 1))) (h0 : (0 : Fin (k + 1)) ∈ V)
    (x : Fin (k + 1)) :
    x ∈ V ∨ ∃ (s : Fin V.card) (i : Fin (gapLen V s)), gapEmbed V s i = x := by
  by_cases hx : x ∈ V
  · exact Or.inl hx
  · right
    let S := (Finset.univ : Finset (Fin V.card)).filter fun s => (outerIdx V s).val < x.val
    have h0_mem : outerIdx V ⟨0, Finset.card_pos.mpr ⟨_, h0⟩⟩ = 0 := by
      have hle : outerIdx V ⟨0, Finset.card_pos.mpr ⟨_, h0⟩⟩ ≤ 0 := by
        obtain ⟨r, hr⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin V rfl]; exact h0)
        exact ((outerIdx_strictMono V).monotone (Nat.zero_le r.val)).trans_eq hr
      exact le_antisymm hle (Fin.zero_le _)
    have hx_pos : 0 < x.val := by
      by_contra hle; exact hx (by convert h0; exact Fin.ext (by show x.val = 0; omega))
    have hSne : S.Nonempty := ⟨⟨0, Finset.card_pos.mpr ⟨_, h0⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h0_mem]; exact hx_pos⟩⟩
    let s := S.max' hSne
    have hs_lt : (outerIdx V s).val < x.val := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have hx_lt_end : x.val < gapEnd V s := by
      unfold gapEnd
      split_ifs with hs1
      · by_contra hge
        have hle : (outerIdx V ⟨s.val + 1, hs1⟩).val ≤ x.val := not_lt.mp hge
        rcases lt_or_eq_of_le hle with hlt | heq
        · have hmem : (⟨s.val + 1, hs1⟩ : Fin V.card) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          have hmax : (⟨s.val + 1, hs1⟩ : Fin V.card) ≤ s := Finset.le_max' S _ hmem
          have : s.val + 1 ≤ s.val := hmax; omega
        · exact hx (by convert outerIdx_mem V ⟨s.val + 1, hs1⟩; exact Fin.ext heq.symm)
      · exact x.isLt
    refine ⟨s, ⟨x.val - (outerIdx V s).val - 1, by unfold gapLen gapStart; omega⟩, Fin.ext ?_⟩
    simp only [gapEmbed]; omega

private theorem cactusBlockSet_valid : ∀ {k : ℕ} (T : RootedCactus k),
    (∀ A ∈ cactusBlockSet T, A.Nonempty) ∧
    ((cactusBlockSet T : Set (Finset (Fin k))).PairwiseDisjoint id) ∧
    (∀ i : Fin k, ∃ A ∈ cactusBlockSet T, i ∈ A) ∧
    (∀ A ∈ cactusBlockSet T, ∀ B ∈ cactusBlockSet T, A ≠ B →
      ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B, ¬ (a₁ < b₁ ∧ b₁ < a₂ ∧ a₂ < b₂)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro T
    cases T with
    | empty =>
      refine ⟨fun _ h => by simp [cactusBlockSet] at h, fun _ h => by simp [cactusBlockSet] at h,
        fun i => Fin.elim0 i, fun _ h => by simp [cactusBlockSet] at h⟩
    | @node k' V h0 children =>
      have hih : ∀ s : Fin V.card, 0 < gapLen V s →
          (∀ A ∈ cactusBlockSet (children s), A.Nonempty) ∧
          ((cactusBlockSet (children s) : Set (Finset (Fin (gapLen V s)))).PairwiseDisjoint id) ∧
          (∀ i : Fin (gapLen V s), ∃ A ∈ cactusBlockSet (children s), i ∈ A) ∧
          (∀ A ∈ cactusBlockSet (children s), ∀ B ∈ cactusBlockSet (children s), A ≠ B →
            ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B, ¬ (a₁ < b₁ ∧ b₁ < a₂ ∧ a₂ < b₂)) :=
        fun s _ => ih (gapLen V s) (gapLen_lt V s) (children s)
      have hmem_iff : ∀ A : Finset (Fin (k' + 1)), A ∈ cactusBlockSet (.node V h0 children) ↔
          A = V ∨ ∃ (s : Fin V.card) (_ : 0 < gapLen V s) (A' : Finset (Fin (gapLen V s)))
            (_ : A' ∈ cactusBlockSet (children s)), A'.image (gapEmbed V s) = A := by
        intro A; simp only [cactusBlockSet, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨s, h⟩)
          · exact Or.inl rfl
          · split_ifs at h with hpos
            · obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp h
              exact Or.inr ⟨s, hpos, A', hA', rfl⟩
            · simp at h
        · rintro (rfl | ⟨s, hpos, A', hA', rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨s, by rw [if_pos hpos]; exact Finset.mem_image.mpr ⟨A', hA', rfl⟩⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro A hA
        rcases (hmem_iff A).mp hA with rfl | ⟨s, hpos, A', hA', rfl⟩
        · exact ⟨0, h0⟩
        · exact ((hih s hpos).1 A' hA').image _
      · intro A hA B hB hne
        rw [Finset.mem_coe] at hA hB
        rcases (hmem_iff A).mp hA with hAV | ⟨s₁, hp₁, A', hA', rfl⟩ <;>
        rcases (hmem_iff B).mp hB with hBV | ⟨s₂, hp₂, B', hB', rfl⟩
        · exact (hne (hAV.trans hBV.symm)).elim
        · rw [hAV]
          exact Finset.disjoint_right.mpr fun x hx => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact gapEmbed_not_mem_V' V s₂ i
        · rw [hBV]
          exact Finset.disjoint_left.mpr fun x hx => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact gapEmbed_not_mem_V' V s₁ i
        · by_cases hs : s₁ = s₂
          · subst hs
            have hne' : A' ≠ B' := fun h => hne (by rw [h])
            exact Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
              obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hx₁
              obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_image.mp hx₂
              exact Finset.disjoint_left.mp ((hih s₁ hp₁).2.1 hA' hB' hne') hi₁ (gapEmbed_injective V s₁ heq.symm ▸ hi₂)
          · exact Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
              obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hx₁
              obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hx₂
              exact gapEmbed_disjoint' V hs i₁ i₂ heq.symm
      · intro i
        rcases mem_V_or_mem_gapEmbed' V h0 i with hi | ⟨s, idx, rfl⟩
        · exact ⟨V, (hmem_iff V).mpr (Or.inl rfl), hi⟩
        · have hpos : 0 < gapLen V s := Nat.pos_of_ne_zero fun h0' => (h0' ▸ idx).elim0
          obtain ⟨A', hA', hmem'⟩ := (hih s hpos).2.2.1 idx
          exact ⟨A'.image (gapEmbed V s), (hmem_iff _).mpr (Or.inr ⟨s, hpos, A', hA', rfl⟩),
            Finset.mem_image.mpr ⟨idx, hmem', rfl⟩⟩
      · intro A hA B hB hne a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ ⟨h1, h2, h3⟩
        -- Helper: no element of `V` can lie strictly between two elements of gap `s`!
        have hgap_no_V : ∀ (s : Fin V.card) (i j : Fin (gapLen V s)) (v : Fin (k' + 1)),
            v ∈ V → ¬ (gapEmbed V s i < v ∧ v < gapEmbed V s j) := by
          intro s i j v hv ⟨hv1, hv2⟩
          obtain ⟨r, hr⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin V rfl]; exact hv)
          rw [← outerIdx_eq_orderEmbOfFin V] at hr
          have hbi := gapEmbed_lt_gapEnd V s i
          have hbj := gapEmbed_lt_gapEnd V s j
          have hsr : s < r := by
            by_contra hle
            have : (outerIdx V r).val ≤ (outerIdx V s).val := (outerIdx_strictMono V).monotone (not_lt.mp hle)
            have : (gapEmbed V s i).val < v.val := hv1
            rw [← hr] at this; omega
          have hs1 : s.val + 1 < V.card := by have := r.isLt; omega
          have hge : (outerIdx V ⟨s.val + 1, hs1⟩).val ≤ (outerIdx V r).val :=
            (outerIdx_strictMono V).monotone (show (⟨s.val + 1, hs1⟩ : Fin V.card) ≤ r by change s.val + 1 ≤ r.val; have : s.val < r.val := hsr; omega)
          have hend : gapEnd V s = (outerIdx V ⟨s.val + 1, hs1⟩).val := by unfold gapEnd; rw [dif_pos hs1]
          have : v.val < (gapEmbed V s j).val := hv2
          rw [← hr] at this; omega
        -- Helper: two different gaps `s₁ ≠ s₂` are completely ordered (`all of s₁ < all of s₂` or vice versa)!
        have hgap_ord : ∀ {s₁ s₂ : Fin V.card}, s₁ < s₂ →
            ∀ (i₁ : Fin (gapLen V s₁)) (i₂ : Fin (gapLen V s₂)), gapEmbed V s₁ i₁ < gapEmbed V s₂ i₂ := by
          intro s₁ s₂ hlt i₁ i₂
          have hb1 := gapEmbed_lt_gapEnd V s₁ i₁
          have hb2 := gapEmbed_lt_gapEnd V s₂ i₂
          have hs1 : s₁.val + 1 < V.card := by have := s₂.isLt; have : s₁.val < s₂.val := hlt; omega
          have hm : (outerIdx V ⟨s₁.val + 1, hs1⟩).val ≤ (outerIdx V s₂).val :=
            (outerIdx_strictMono V).monotone (show (⟨s₁.val + 1, hs1⟩ : Fin V.card) ≤ s₂ by change s₁.val + 1 ≤ s₂.val; have : s₁.val < s₂.val := hlt; omega)
          have hend : gapEnd V s₁ = (outerIdx V ⟨s₁.val + 1, hs1⟩).val := by unfold gapEnd; rw [dif_pos hs1]
          change (gapEmbed V s₁ i₁).val < (gapEmbed V s₂ i₂).val; omega
        rcases (hmem_iff A).mp hA with rfl | ⟨s₁, hp₁, A', hA', rfl⟩ <;>
        rcases (hmem_iff B).mp hB with rfl | ⟨s₂, hp₂, B', hB', rfl⟩
        · exact hne rfl
        · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hb₁
          obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hb₂
          exact hgap_no_V s₂ i₁ i₂ a₂ ha₂ ⟨h2, h3⟩
        · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp ha₁
          obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp ha₂
          exact hgap_no_V s₁ i₁ i₂ b₁ hb₁ ⟨h1, h2⟩
        · obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp ha₁
          obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp ha₂
          obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hb₁
          obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hb₂
          rcases lt_trichotomy s₁ s₂ with hs | rfl | hs
          · exact not_lt_of_gt (hgap_ord hs i₂ j₁) h2
          · have hne' : A' ≠ B' := fun h => hne (by rw [h])
            exact (hih s₁ hp₁).2.2.2 A' hA' B' hB' hne' i₁ hi₁ i₂ hi₂ j₁ hj₁ j₂ hj₂
              ⟨(gapEmbed_strictMono V s₁).lt_iff_lt.mp h1,
               (gapEmbed_strictMono V s₁).lt_iff_lt.mp h2,
               (gapEmbed_strictMono V s₁).lt_iff_lt.mp h3⟩
          · exact not_lt_of_gt (hgap_ord hs j₂ i₁) (lt_trans h1 (lt_trans h2 h3))

/-- Map `RootedCactus k` into `NoncrossingPartition k`. -/
def cactusToNCPFun {k : ℕ} (T : RootedCactus k) : NoncrossingPartition k where
  blocks := cactusBlockSet T
  nonempty := (cactusBlockSet_valid T).1
  disjoint := (cactusBlockSet_valid T).2.1
  cover := (cactusBlockSet_valid T).2.2.1
  noncrossing := (cactusBlockSet_valid T).2.2.2

/-- Restrict a `NoncrossingPartition (k + 1)` to gap `s` of its root block `V = P.blockOf 0`. -/
private def restrictNCPGap {k : ℕ} (P : NoncrossingPartition (k + 1)) (s : Fin (P.blockOf 0).card) :
    NoncrossingPartition (gapLen (P.blockOf 0) s) := by
  let V := P.blockOf 0
  have hV_mem : V ∈ P.blocks := P.blockOf_mem 0
  have hgap_closed : ∀ A ∈ P.blocks, A ≠ V →
      (∃ i : Fin (gapLen V s), gapEmbed V s i ∈ A) →
      ∀ x ∈ A, ∃ i : Fin (gapLen V s), gapEmbed V s i = x := by
    intro A hA hne ⟨i₀, hi₀⟩ x hx
    have hxV : x ∉ V := fun hxV => Finset.disjoint_left.mp (P.disjoint hA hV_mem hne) hx hxV
    rcases mem_V_or_mem_gapEmbed' V (P.mem_blockOf 0) x with h1 | ⟨s', j, rfl⟩
    · exact (hxV h1).elim
    · by_cases hs : s' = s
      · subst hs; exact ⟨j, rfl⟩
      · exfalso
        have hbi := gapEmbed_lt_gapEnd V s i₀
        have hbj := gapEmbed_lt_gapEnd V s' j
        rcases lt_or_gt_of_ne hs with hlt | hlt
        · -- `s' < s`: `0 ≤ outerIdx V s' < gapEmbed V s' j < outerIdx V s < gapEmbed V s i₀`
          have h0_le : (0 : Fin (k + 1)) < gapEmbed V s' j := by
            change 0 < (gapEmbed V s' j).val; omega
          have hlt1 : gapEmbed V s' j < outerIdx V s := by
            have hs1 : s'.val + 1 < V.card := by have := s.isLt; have : s'.val < s.val := hlt; omega
            have hm : (outerIdx V ⟨s'.val + 1, hs1⟩).val ≤ (outerIdx V s).val :=
              (outerIdx_strictMono V).monotone (show (⟨s'.val + 1, hs1⟩ : Fin V.card) ≤ s by change s'.val + 1 ≤ s.val; have : s'.val < s.val := hlt; omega)
            have hend : gapEnd V s' = (outerIdx V ⟨s'.val + 1, hs1⟩).val := by unfold gapEnd; rw [dif_pos hs1]
            change (gapEmbed V s' j).val < (outerIdx V s).val; omega
          have hlt2 : outerIdx V s < gapEmbed V s i₀ := hbi.1
          exact P.noncrossing V hV_mem A hA hne.symm 0 (P.mem_blockOf 0) (outerIdx V s) (outerIdx_mem V s)
            (gapEmbed V s' j) hx (gapEmbed V s i₀) hi₀ ⟨h0_le, hlt1, hlt2⟩
        · -- `s < s'`: `0 < gapEmbed V s i₀ < outerIdx V s' < gapEmbed V s' j`
          have h0_le : (0 : Fin (k + 1)) < gapEmbed V s i₀ := by
            change 0 < (gapEmbed V s i₀).val; omega
          have hlt1 : gapEmbed V s i₀ < outerIdx V s' := by
            have hs1 : s.val + 1 < V.card := by have := s'.isLt; have : s.val < s'.val := hlt; omega
            have hm : (outerIdx V ⟨s.val + 1, hs1⟩).val ≤ (outerIdx V s').val :=
              (outerIdx_strictMono V).monotone (show (⟨s.val + 1, hs1⟩ : Fin V.card) ≤ s' by change s.val + 1 ≤ s'.val; have : s.val < s'.val := hlt; omega)
            have hend : gapEnd V s = (outerIdx V ⟨s.val + 1, hs1⟩).val := by unfold gapEnd; rw [dif_pos hs1]
            change (gapEmbed V s i₀).val < (outerIdx V s').val; omega
          have hlt2 : outerIdx V s' < gapEmbed V s' j := hbj.1
          exact P.noncrossing V hV_mem A hA hne.symm 0 (P.mem_blockOf 0) (outerIdx V s') (outerIdx_mem V s')
            (gapEmbed V s i₀) hi₀ (gapEmbed V s' j) hx ⟨h0_le, hlt1, hlt2⟩
  let pull (A : Finset (Fin (k + 1))) : Finset (Fin (gapLen V s)) :=
    Finset.univ.filter fun i => gapEmbed V s i ∈ A
  let filt := P.blocks.filter fun A => A ≠ V ∧ ∃ i : Fin (gapLen V s), gapEmbed V s i ∈ A
  have hpull_img : ∀ A ∈ filt, (pull A).image (gapEmbed V s) = A := fun A hA => by
    obtain ⟨hAb, hne, hex⟩ := Finset.mem_filter.mp hA
    ext x; simp only [Finset.mem_image, pull, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun hx => by obtain ⟨i, rfl⟩ := hgap_closed A hAb hne hex x hx; exact ⟨i, hx, rfl⟩⟩
  refine ⟨filt.image pull, ?_, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨_, _, i, hi⟩ := Finset.mem_filter.mp hA
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  · intro B₁ hB₁ B₂ hB₂ hne
    rw [Finset.mem_coe] at hB₁ hB₂
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hB₂
    have hneA : A₁ ≠ A₂ := fun h => hne (by rw [h])
    exact Finset.disjoint_left.mpr fun i hi₁ hi₂ =>
      Finset.disjoint_left.mp (P.disjoint (Finset.mem_filter.mp hA₁).1 (Finset.mem_filter.mp hA₂).1 hneA)
        (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
  · intro i
    let A := P.blockOf (gapEmbed V s i)
    have hAb : A ∈ P.blocks := P.blockOf_mem _
    have hiA : gapEmbed V s i ∈ A := P.mem_blockOf _
    have hneV : A ≠ V := fun h => by
      have hm : gapEmbed V s i ∈ V := Finset.mem_of_subset h.le hiA
      exact gapEmbed_not_mem_V' V s i hm
    have hAf : A ∈ filt := Finset.mem_filter.mpr ⟨hAb, hneV, i, hiA⟩
    exact ⟨pull A, Finset.mem_image.mpr ⟨A, hAf, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiA⟩⟩
  · intro B₁ hB₁ B₂ hB₂ hne a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ ⟨h1, h2, h3⟩
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hB₂
    have hneA : A₁ ≠ A₂ := fun h => hne (by rw [h])
    exact P.noncrossing A₁ (Finset.mem_filter.mp hA₁).1 A₂ (Finset.mem_filter.mp hA₂).1 hneA
      (gapEmbed V s a₁) (Finset.mem_filter.mp ha₁).2 (gapEmbed V s a₂) (Finset.mem_filter.mp ha₂).2
      (gapEmbed V s b₁) (Finset.mem_filter.mp hb₁).2 (gapEmbed V s b₂) (Finset.mem_filter.mp hb₂).2
      ⟨gapEmbed_strictMono V s h1, gapEmbed_strictMono V s h2, gapEmbed_strictMono V s h3⟩

/-- Inverse map `NoncrossingPartition k → RootedCactus k` by strong recursion on `k`. -/
def ncpToCactus : {k : ℕ} → NoncrossingPartition k → RootedCactus k
  | 0, _ => RootedCactus.empty
  | _ + 1, P =>
      RootedCactus.node (P.blockOf 0) (P.mem_blockOf 0) fun s =>
        ncpToCactus (restrictNCPGap P s)
termination_by k => k
decreasing_by exact gapLen_lt (P.blockOf 0) s

private theorem cactusBlockSet_ncpToCactus : ∀ {k : ℕ} (P : NoncrossingPartition k),
    cactusBlockSet (ncpToCactus P) = P.blocks := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro P
    cases k with
    | zero =>
      ext A; simp only [ncpToCactus, cactusBlockSet, Finset.notMem_empty, false_iff]
      intro hA; obtain ⟨i, _⟩ := P.nonempty A hA; exact Fin.elim0 i
    | succ k' =>
      have hrec : ncpToCactus P =
          RootedCactus.node (P.blockOf 0) (P.mem_blockOf 0) fun s =>
            ncpToCactus (restrictNCPGap P s) := by
        rw [ncpToCactus]
      rw [hrec]
      let V := P.blockOf 0
      ext A
      simp only [cactusBlockSet, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨s, h⟩)
        · exact P.blockOf_mem 0
        · split_ifs at h with hpos
          · rw [ih (gapLen V s) (gapLen_lt V s) (restrictNCPGap P s)] at h
            obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp h
            dsimp only [restrictNCPGap] at hB
            obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp hB
            obtain ⟨hA₀b, hne, hex⟩ := Finset.mem_filter.mp hA₀
            have heq : (Finset.univ.filter fun i : Fin (gapLen V s) => gapEmbed V s i ∈ A₀).image (gapEmbed V s) = A₀ := by
              ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, hi, rfl⟩; exact hi
              · intro hx
                have hxV : x ∉ V := fun hxV => Finset.disjoint_left.mp (P.disjoint hA₀b (P.blockOf_mem 0) hne) hx hxV
                rcases mem_V_or_mem_gapEmbed' V (P.mem_blockOf 0) x with h1 | ⟨s', j, rfl⟩
                · exact (hxV h1).elim
                · by_cases hs : s' = s
                  · subst hs; exact ⟨j, hx, rfl⟩
                  · exfalso
                    obtain ⟨i₀, hi₀⟩ := hex
                    have hbi := gapEmbed_lt_gapEnd V s i₀
                    have hbj := gapEmbed_lt_gapEnd V s' j
                    rcases lt_or_gt_of_ne hs with hlt | hlt
                    · have h0_le : (0 : Fin (k' + 1)) < gapEmbed V s' j := by change 0 < (gapEmbed V s' j).val; omega
                      have hlt1 : gapEmbed V s' j < outerIdx V s := by
                        have hs1 : s'.val + 1 < V.card := by have := s.isLt; have : s'.val < s.val := hlt; omega
                        have hm : (outerIdx V ⟨s'.val + 1, hs1⟩).val ≤ (outerIdx V s).val :=
                          (outerIdx_strictMono V).monotone (show (⟨s'.val + 1, hs1⟩ : Fin V.card) ≤ s by change s'.val + 1 ≤ s.val; have : s'.val < s.val := hlt; omega)
                        have hend : gapEnd V s' = (outerIdx V ⟨s'.val + 1, hs1⟩).val := by unfold gapEnd; rw [dif_pos hs1]
                        change (gapEmbed V s' j).val < (outerIdx V s).val; omega
                      exact P.noncrossing V (P.blockOf_mem 0) A₀ hA₀b hne.symm 0 (P.mem_blockOf 0)
                        (outerIdx V s) (outerIdx_mem V s) (gapEmbed V s' j) hx (gapEmbed V s i₀) hi₀ ⟨h0_le, hlt1, hbi.1⟩
                    · have h0_le : (0 : Fin (k' + 1)) < gapEmbed V s i₀ := by change 0 < (gapEmbed V s i₀).val; omega
                      have hlt1 : gapEmbed V s i₀ < outerIdx V s' := by
                        have hs1 : s.val + 1 < V.card := by have := s'.isLt; have : s.val < s'.val := hlt; omega
                        have hm : (outerIdx V ⟨s.val + 1, hs1⟩).val ≤ (outerIdx V s').val :=
                          (outerIdx_strictMono V).monotone (show (⟨s.val + 1, hs1⟩ : Fin V.card) ≤ s' by change s.val + 1 ≤ s'.val; have : s.val < s'.val := hlt; omega)
                        have hend : gapEnd V s = (outerIdx V ⟨s.val + 1, hs1⟩).val := by unfold gapEnd; rw [dif_pos hs1]
                        change (gapEmbed V s i₀).val < (outerIdx V s').val; omega
                      exact P.noncrossing V (P.blockOf_mem 0) A₀ hA₀b hne.symm 0 (P.mem_blockOf 0)
                        (outerIdx V s') (outerIdx_mem V s') (gapEmbed V s i₀) hi₀ (gapEmbed V s' j) hx ⟨h0_le, hlt1, hbj.1⟩
            rw [heq]; exact hA₀b
          · simp at h
      · intro hA
        by_cases hAV : A = V
        · exact Or.inl hAV
        · right
          obtain ⟨x₀, hx₀⟩ := P.nonempty A hA
          have hx₀V : x₀ ∉ V := fun hxV => Finset.disjoint_left.mp (P.disjoint hA (P.blockOf_mem 0) hAV) hx₀ hxV
          rcases mem_V_or_mem_gapEmbed' V (P.mem_blockOf 0) x₀ with h1 | ⟨s, i₀, rfl⟩
          · exact (hx₀V h1).elim
          · have hpos : 0 < gapLen V s := Nat.pos_of_ne_zero fun h0' => (h0' ▸ i₀).elim0
            refine ⟨s, ?_⟩
            rw [if_pos hpos, ih (gapLen V s) (gapLen_lt V s) (restrictNCPGap P s)]
            refine Finset.mem_image.mpr ⟨Finset.univ.filter fun i => gapEmbed V s i ∈ A, ?_, ?_⟩
            · dsimp only [restrictNCPGap]
              exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hAV, i₀, hx₀⟩, rfl⟩
            · ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, hi, rfl⟩; exact hi
              · intro hx
                have hxV : x ∉ V := fun hxV => Finset.disjoint_left.mp (P.disjoint hA (P.blockOf_mem 0) hAV) hx hxV
                rcases mem_V_or_mem_gapEmbed' V (P.mem_blockOf 0) x with h1 | ⟨s', j, rfl⟩
                · exact (hxV h1).elim
                · by_cases hs : s' = s
                  · subst hs; exact ⟨j, hx, rfl⟩
                  · exfalso
                    have hbi := gapEmbed_lt_gapEnd V s i₀
                    have hbj := gapEmbed_lt_gapEnd V s' j
                    rcases lt_or_gt_of_ne hs with hlt | hlt
                    · have h0_le : (0 : Fin (k' + 1)) < gapEmbed V s' j := by change 0 < (gapEmbed V s' j).val; omega
                      have hlt1 : gapEmbed V s' j < outerIdx V s := by
                        have hs1 : s'.val + 1 < V.card := by have := s.isLt; have : s'.val < s.val := hlt; omega
                        have hm : (outerIdx V ⟨s'.val + 1, hs1⟩).val ≤ (outerIdx V s).val :=
                          (outerIdx_strictMono V).monotone (show (⟨s'.val + 1, hs1⟩ : Fin V.card) ≤ s by change s'.val + 1 ≤ s.val; have : s'.val < s.val := hlt; omega)
                        have hend : gapEnd V s' = (outerIdx V ⟨s'.val + 1, hs1⟩).val := by unfold gapEnd; rw [dif_pos hs1]
                        change (gapEmbed V s' j).val < (outerIdx V s).val; omega
                      exact P.noncrossing V (P.blockOf_mem 0) A hA (Ne.symm hAV) 0 (P.mem_blockOf 0)
                        (outerIdx V s) (outerIdx_mem V s) (gapEmbed V s' j) hx (gapEmbed V s i₀) hx₀ ⟨h0_le, hlt1, hbi.1⟩
                    · have h0_le : (0 : Fin (k' + 1)) < gapEmbed V s i₀ := by change 0 < (gapEmbed V s i₀).val; omega
                      have hlt1 : gapEmbed V s i₀ < outerIdx V s' := by
                        have hs1 : s.val + 1 < V.card := by have := s'.isLt; have : s.val < s'.val := hlt; omega
                        have hm : (outerIdx V ⟨s.val + 1, hs1⟩).val ≤ (outerIdx V s').val :=
                          (outerIdx_strictMono V).monotone (show (⟨s.val + 1, hs1⟩ : Fin V.card) ≤ s' by change s.val + 1 ≤ s'.val; have : s.val < s'.val := hlt; omega)
                        have hend : gapEnd V s = (outerIdx V ⟨s.val + 1, hs1⟩).val := by unfold gapEnd; rw [dif_pos hs1]
                        change (gapEmbed V s i₀).val < (outerIdx V s').val; omega
                      exact P.noncrossing V (P.blockOf_mem 0) A hA (Ne.symm hAV) 0 (P.mem_blockOf 0)
                        (outerIdx V s') (outerIdx_mem V s') (gapEmbed V s i₀) hx₀ (gapEmbed V s' j) hx ⟨h0_le, hlt1, hbj.1⟩

private theorem cactusToNCPFun_injective : ∀ {k : ℕ}, Function.Injective (cactusToNCPFun (k := k)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro T₁ T₂ heq
    cases T₁ with
    | empty => cases T₂; rfl
    | @node k' V₁ h0₁ ch₁ =>
      cases T₂ with
      | @node _ V₂ h0₂ ch₂ =>
        have hblk : cactusBlockSet (.node V₁ h0₁ ch₁) = cactusBlockSet (.node V₂ h0₂ ch₂) :=
          congrArg NoncrossingPartition.blocks heq
        have hVeq : V₁ = V₂ := by
          have h1 : V₁ ∈ cactusBlockSet (.node V₂ h0₂ ch₂) := hblk ▸ Finset.mem_insert_self V₁ _
          exact (cactusToNCPFun (.node V₂ h0₂ ch₂)).eq_blockOf h1 h0₁ |>.trans
            ((cactusToNCPFun (.node V₂ h0₂ ch₂)).eq_blockOf (Finset.mem_insert_self V₂ _) h0₂).symm
        subst hVeq
        congr 1
        funext s
        by_cases hpos : 0 < gapLen V₁ s
        · refine ih (gapLen V₁ s) (gapLen_lt V₁ s) ?_
          ext A
          change A ∈ cactusBlockSet (ch₁ s) ↔ A ∈ cactusBlockSet (ch₂ s)
          have himg : ∀ (ch : ∀ s : Fin V₁.card, RootedCactus (gapLen V₁ s)),
              A ∈ cactusBlockSet (ch s) ↔ A.Nonempty ∧ A.image (gapEmbed V₁ s) ∈ cactusBlockSet (.node V₁ h0₁ ch) := by
            intro ch
            constructor
            · intro hA
              refine ⟨(cactusBlockSet_valid (ch s)).1 A hA,
                Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, by
                  rw [if_pos hpos]; exact Finset.mem_image.mpr ⟨A, hA, rfl⟩⟩)⟩
            · rintro ⟨⟨i₀, hi₀⟩, hmem⟩
              rcases Finset.mem_insert.mp hmem with hV | hbi
              · have hm : gapEmbed V₁ s i₀ ∈ V₁ := Finset.mem_of_subset hV.le (Finset.mem_image.mpr ⟨i₀, hi₀, rfl⟩)
                exact (gapEmbed_not_mem_V' V₁ s i₀ hm).elim
              · obtain ⟨s', _, hs'⟩ := Finset.mem_biUnion.mp hbi
                split_ifs at hs' with hpos'
                · obtain ⟨A', hA', heqA⟩ := Finset.mem_image.mp hs'
                  obtain ⟨i', hi'⟩ := (cactusBlockSet_valid (ch s')).1 A' hA'
                  have hmem_in : gapEmbed V₁ s' i' ∈ A.image (gapEmbed V₁ s) := heqA ▸ Finset.mem_image.mpr ⟨i', hi', rfl⟩
                  obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hmem_in
                  have hss : s' = s := by
                    by_contra hne; exact gapEmbed_disjoint' V₁ hne i' i hi_eq.symm
                  subst s'
                  have hAA' : A' = A := Finset.image_injective (gapEmbed_injective V₁ s) heqA
                  exact hAA' ▸ hA'
                · simp at hs'
          rw [himg ch₁, himg ch₂, hblk]
        · have h0 : gapLen V₁ s = 0 := by omega
          have hzero : ∀ {m : ℕ} (hm : m = 0) (T1 T2 : RootedCactus m), T1 = T2 := by
            intro m hm T1 T2; subst hm; cases T1; cases T2; rfl
          exact hzero h0 (ch₁ s) (ch₂ s)

/-- **Exact Bijection `RootedCactus k ≃ NoncrossingPartition k`:**
every `RootedCactus k` corresponds bijectively to its set of blocks `cactusBlockSet T`. -/
def cactusToNCP (k : ℕ) : RootedCactus k ≃ NoncrossingPartition k where
  toFun := cactusToNCPFun
  invFun := ncpToCactus
  left_inv T := cactusToNCPFun_injective (NoncrossingPartition.ext (cactusBlockSet_ncpToCactus (cactusToNCPFun T)))
  right_inv P := NoncrossingPartition.ext (cactusBlockSet_ncpToCactus P)

/-- Flat-`κ₂` cumulant factor of a single block `A : Finset (Fin k)`. -/
def blockCumulantFlat (J₀ : ℕ) (m : List (Fin J₀) → ℂ) {k : ℕ}
    (A : Finset (Fin k)) (αs : Fin k → Fin J₀) : ℂ :=
  if A.card = 2 then 1 else normCumulantArray J₀ m A.card (outerBlockLabels A αs)

private theorem outerBlockLabels_image_strictMono {a b J₀ : ℕ} {m : List (Fin J₀) → ℂ}
    (f : Fin a → Fin b) (hf : StrictMono f)
    (A : Finset (Fin a)) (αs : Fin b → Fin J₀) :
    normCumulantArray J₀ m (A.image f).card (outerBlockLabels (A.image f) αs) =
      normCumulantArray J₀ m A.card (outerBlockLabels A (fun i => αs (f i))) := by
  have hcard : (A.image f).card = A.card := Finset.card_image_of_injective A hf.injective
  have heq_emb : ∀ i : Fin (A.image f).card,
      outerIdx (A.image f) i = f (outerIdx A (i.cast hcard)) := by
    have hemb : ⇑((A.image f).orderEmbOfFin hcard) = fun j => f (outerIdx A j) :=
      (Finset.orderEmbOfFin_unique hcard
        (fun j => Finset.mem_image.mpr ⟨outerIdx A j, outerIdx_mem A j, rfl⟩)
        (hf.comp (outerIdx_strictMono A))).symm
    intro i
    have h2 : (A.image f).orderEmbOfFin rfl i = (A.image f).orderEmbOfFin hcard (i.cast hcard) := by
      have hgen : ∀ {m n : ℕ} (hm : (A.image f).card = m) (hn : (A.image f).card = n) (hmn : m = n) (x : Fin m),
          (A.image f).orderEmbOfFin hm x = (A.image f).orderEmbOfFin hn (x.cast hmn) := by
        intro m n hm hn hmn x; subst hmn; rfl
      exact hgen rfl hcard hcard i
    rw [outerIdx_eq_orderEmbOfFin, h2]
    exact congrFun hemb (i.cast hcard)
  -- Transport along `hcard : (A.image f).card = A.card`:
  have hgen : ∀ {p q : ℕ} (hpq : p = q) (u : Fin p → Fin J₀) (v : Fin q → Fin J₀),
      (∀ i : Fin p, u i = v (i.cast hpq)) → normCumulantArray J₀ m p u = normCumulantArray J₀ m q v := by
    intro p q hpq u v huv; subst hpq; congr 1; funext i; exact huv i
  exact hgen hcard _ _ fun i => by unfold outerBlockLabels; rw [heq_emb i]

/-- Exact block-set product identity for `cumulantProdFlat`. -/
theorem cumulantProdFlat_eq_prod_blockSet (J₀ : ℕ) (m : List (Fin J₀) → ℂ) :
    ∀ {k : ℕ} (T : RootedCactus k) (αs : Fin k → Fin J₀),
      cumulantProdFlat J₀ m T αs = ∏ A ∈ cactusBlockSet T, blockCumulantFlat J₀ m A αs := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro T αs
    cases T with
    | empty => simp [cumulantProdFlat, cactusBlockSet]
    | @node k' V h0 ch =>
      simp only [cumulantProdFlat, cactusBlockSet]
      have hV_not_mem : V ∉ Finset.univ.biUnion (fun s : Fin V.card =>
          if 0 < gapLen V s then (cactusBlockSet (ch s)).image (Finset.image (gapEmbed V s)) else ∅) := by
        intro hmem
        obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hmem
        split_ifs at hs with hpos
        · obtain ⟨A', hA', heq⟩ := Finset.mem_image.mp hs
          obtain ⟨i, hi⟩ := (cactusBlockSet_valid (ch s)).1 A' hA'
          have hm : gapEmbed V s i ∈ V := Finset.mem_of_subset heq.le (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
          exact gapEmbed_not_mem_V' V s i hm
        · simp at hs
      rw [Finset.prod_insert hV_not_mem]
      congr 1
      have hdisj : ((Finset.univ : Finset (Fin V.card)) : Set (Fin V.card)).PairwiseDisjoint (fun s =>
          if 0 < gapLen V s then (cactusBlockSet (ch s)).image (Finset.image (gapEmbed V s)) else ∅) := by
        intro s₁ _ s₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro A h1 h2
        split_ifs at h1 with hp1
        · split_ifs at h2 with hp2
          · obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨A₂, hA₂, heq⟩ := Finset.mem_image.mp h2
            obtain ⟨i₁, hi₁⟩ := (cactusBlockSet_valid (ch s₁)).1 A₁ hA₁
            have hmem2 : gapEmbed V s₁ i₁ ∈ A₂.image (gapEmbed V s₂) := heq ▸ Finset.mem_image.mpr ⟨i₁, hi₁, rfl⟩
            obtain ⟨i₂, _, hi_eq⟩ := Finset.mem_image.mp hmem2
            exact gapEmbed_disjoint' V hne i₁ i₂ hi_eq.symm
          · simp at h2
        · simp at h1
      rw [Finset.prod_biUnion (by simpa using hdisj)]
      refine Finset.prod_congr rfl fun s _ => ?_
      split_ifs with hpos
      · rw [Finset.prod_image (fun A₁ _ A₂ _ h => Finset.image_injective (gapEmbed_injective V s) h),
          ih (gapLen V s) (gapLen_lt V s) (ch s)]
        refine Finset.prod_congr rfl fun A _ => ?_
        unfold blockCumulantFlat
        have hcardA : (A.image (gapEmbed V s)).card = A.card := Finset.card_image_of_injective A (gapEmbed_injective V s)
        by_cases h2 : A.card = 2
        · rw [if_pos h2, if_pos (hcardA.trans h2)]
        · rw [if_neg h2, if_neg (fun h => h2 (hcardA.symm.trans h))]
          exact (outerBlockLabels_image_strictMono (gapEmbed V s) (gapEmbed_strictMono V s) A αs).symm
      · simp

private theorem mem_rightSpineSet_cast_iff {a b : ℕ} (hab : a = b + 1)
    (h : ∀ (T : RootedCactus (b + 1)) (x : Fin (b + 1)),
      x ∈ rightSpineSet T ↔ ∀ A ∈ cactusBlockSet T, (∀ y ∈ A, y < x) ∨ (∀ y ∈ A, x ≤ y))
    (T : RootedCactus a) (x : Fin a) :
    x ∈ rightSpineSet T ↔ ∀ A ∈ cactusBlockSet T, (∀ y ∈ A, y < x) ∨ (∀ y ∈ A, x ≤ y) := by
  subst hab; exact h T x

/-- Exact characterization of `rightSpineSet T`:
`x ∈ rightSpineSet T` iff no block of `T` straddles the cut `[0, x)`! -/
theorem mem_rightSpineSet_iff : ∀ {k : ℕ} (T : RootedCactus (k + 1)) (x : Fin (k + 1)),
    x ∈ rightSpineSet T ↔ ∀ A ∈ cactusBlockSet T, (∀ y ∈ A, y < x) ∨ (∀ y ∈ A, x ≤ y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro T x
    cases T with | node V h0 ch =>
    let hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
    let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
    have hV_max : ∀ y ∈ V, y ≤ outerIdx V sLast := fun y hy => by
      obtain ⟨r, hr'⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin V rfl]; exact hy)
      rw [← outerIdx_eq_orderEmbOfFin V] at hr'
      have hle : r ≤ sLast := by change r.val ≤ V.card - 1; have := r.isLt; omega
      rw [← hr']; exact (outerIdx_strictMono V).monotone hle
    have hgap_lt_last : ∀ (s : Fin V.card), s ≠ sLast → ∀ (i : Fin (gapLen V s)),
        gapEmbed V s i < outerIdx V sLast := fun s hne i => by
      have hs1 : s.val + 1 < V.card := by have := s.isLt; have : s.val ≠ V.card - 1 := fun h => hne (Fin.ext h); omega
      have hb := gapEmbed_lt_gapEnd V s i
      have hend : gapEnd V s = (outerIdx V ⟨s.val + 1, hs1⟩).val := by unfold gapEnd; rw [dif_pos hs1]
      have hle : (outerIdx V ⟨s.val + 1, hs1⟩).val ≤ (outerIdx V sLast).val :=
        (outerIdx_strictMono V).monotone (show (⟨s.val + 1, hs1⟩ : Fin V.card) ≤ sLast by change s.val + 1 ≤ V.card - 1; omega)
      change (gapEmbed V s i).val < (outerIdx V sLast).val; omega
    by_cases hx0 : x = 0
    · subst hx0
      constructor
      · intro _ A _ ; exact Or.inr fun y _ => Fin.zero_le y
      · intro _; exact zero_mem_rightSpineSet' _
    · have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h => hx0 (Fin.ext h)
      constructor
      · intro hx_rs
        simp only [rightSpineSet] at hx_rs
        split_ifs at hx_rs with hpos
        · rcases Finset.mem_insert.mp hx_rs with rfl | himg
          · exact (hx0 rfl).elim
          · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp himg
            have hlast_lt : outerIdx V sLast < gapEmbed V sLast x' := (gapEmbed_lt_gapEnd V sLast x').1
            have hih_x' : ∀ A' ∈ cactusBlockSet (ch sLast), (∀ y ∈ A', y < x') ∨ (∀ y ∈ A', x' ≤ y) := by
              obtain ⟨g', hgl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
              have hgl_lt := gapLen_lt V sLast; rw [hgl] at hgl_lt
              exact (mem_rightSpineSet_cast_iff hgl (ih g' (by omega)) (ch sLast) x').mp hx'
            intro A hA
            rcases Finset.mem_insert.mp hA with rfl | hbi
            · exact Or.inl fun y hy => lt_of_le_of_lt (hV_max y hy) hlast_lt
            · obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hbi
              split_ifs at hs with hps
              · obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hs
                by_cases hss : s = sLast
                · subst hss
                  rcases hih_x' A' hA' with hltA | hgeA
                  · exact Or.inl fun y hy => by
                      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
                      exact gapEmbed_strictMono V sLast (hltA j hj)
                  · exact Or.inr fun y hy => by
                      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
                      exact (gapEmbed_strictMono V sLast).monotone (hgeA j hj)
                · exact Or.inl fun y hy => by
                    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
                    exact lt_trans (hgap_lt_last s hss j) hlast_lt
              · simp at hs
        · rcases Finset.mem_singleton.mp hx_rs with rfl
          exact (hx0 rfl).elim
      · intro hnostr
        have hV_lt : ∀ y ∈ V, y < x := by
          rcases hnostr V (Finset.mem_insert_self V _) with h1 | h2
          · exact h1
          · exfalso; have h0x := h2 0 h0; have : x.val ≤ 0 := h0x; omega
        have hlast_lt : (outerIdx V sLast).val < x.val := hV_lt (outerIdx V sLast) (outerIdx_mem V sLast)
        have hpos : 0 < gapLen V sLast := by
          unfold gapLen gapStart gapEnd
          have hnot : ¬ sLast.val + 1 < V.card := by dsimp only [sLast]; omega
          rw [dif_neg hnot]; have := x.isLt; omega
        let x' : Fin (gapLen V sLast) := ⟨x.val - (outerIdx V sLast).val - 1, by
          unfold gapLen gapStart gapEnd
          have hnot : ¬ sLast.val + 1 < V.card := by dsimp only [sLast]; omega
          rw [dif_neg hnot]; have := x.isLt; omega⟩
        have hx'_eq : gapEmbed V sLast x' = x := Fin.ext (by simp only [gapEmbed, x']; omega)
        simp only [rightSpineSet]; rw [if_pos hpos]
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x', ?_, hx'_eq⟩)
        have hch_nostr : ∀ A' ∈ cactusBlockSet (ch sLast), (∀ y ∈ A', y < x') ∨ (∀ y ∈ A', x' ≤ y) := by
          intro A' hA'
          have hmem : A'.image (gapEmbed V sLast) ∈ cactusBlockSet (.node V h0 ch) :=
            Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨sLast, Finset.mem_univ _, by
              rw [if_pos hpos]; exact Finset.mem_image.mpr ⟨A', hA', rfl⟩⟩)
          rcases hnostr _ hmem with h1 | h2
          · exact Or.inl fun y hy => (gapEmbed_strictMono V sLast).lt_iff_lt.mp
              (hx'_eq ▸ h1 _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
          · exact Or.inr fun y hy => (gapEmbed_strictMono V sLast).le_iff_le.mp
              (hx'_eq ▸ h2 _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
        obtain ⟨g', hgl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have hgl_lt := gapLen_lt V sLast; rw [hgl] at hgl_lt
        exact (mem_rightSpineSet_cast_iff hgl (ih g' (by omega)) (ch sLast) x').mpr hch_nostr

/-- **Universal Kreweras Cut Criterion (`kreweras_same_iff_no_straddle`):**
for any `T : RootedCactus (k + 1)` and any `i < j : Fin (k + 1)`,
`i` and `j` belong to the same Kreweras block `B ∈ krewerasBlocks T` IF AND ONLY IF
no block `A ∈ cactusBlockSet T` straddles the half-open arc `[i, j)`! -/
theorem kreweras_same_iff_no_straddle : ∀ {k : ℕ} (T : RootedCactus (k + 1)) (i j : Fin (k + 1)),
    i < j →
    ((∃ B ∈ krewerasBlocks T, i ∈ B ∧ j ∈ B) ↔
      ∀ A ∈ cactusBlockSet T, (∀ y ∈ A, i ≤ y ∧ y < j) ∨ (∀ y ∈ A, y < i ∨ j ≤ y)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro T i j hij
    cases T with | node V h0 ch =>
    let hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
    let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
    have hspec := krewerasBlocksCore_spec (.node V h0 ch)
    have hdisj_krew : (krewerasBlocks (.node V h0 ch)).Pairwise Disjoint := hspec.2.2.1
    have h0_rs : (0 : Fin (k + 1)) ∈ rightSpineSet (.node V h0 ch) := zero_mem_rightSpineSet' _
    have hunique_rs : ∀ B ∈ krewerasBlocks (.node V h0 ch), (0 : Fin (k + 1)) ∈ B → B = rightSpineSet (.node V h0 ch) := by
      intro B hB h0B
      by_contra hne
      have hBcore : B ∈ krewerasBlocksCore (.node V h0 ch) := by
        simpa [krewerasBlocks, hne] using hB
      have hdj : Disjoint B (rightSpineSet (.node V h0 ch)) :=
        (List.pairwise_append.mp hdisj_krew).2.2 B hBcore _ (List.mem_singleton.mpr rfl)
      exact Finset.disjoint_left.mp hdj h0B h0_rs
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : (∃ B ∈ krewerasBlocks (.node V h0 ch), (0 : Fin (k + 1)) ∈ B ∧ j ∈ B) ↔
          j ∈ rightSpineSet (.node V h0 ch) := by
        constructor
        · rintro ⟨B, hB, h0B, hjB⟩; rw [← hunique_rs B hB h0B]; exact hjB
        · intro hj; exact ⟨rightSpineSet (.node V h0 ch), by simp [krewerasBlocks], h0_rs, hj⟩
      rw [h1, mem_rightSpineSet_iff]
      refine forall₂_congr fun A _ => ?_
      constructor
      · rintro (h | h)
        · exact Or.inl fun y hy => ⟨Fin.zero_le y, h y hy⟩
        · exact Or.inr fun y hy => Or.inr (h y hy)
      · rintro (h | h)
        · exact Or.inl fun y hy => (h y hy).2
        · exact Or.inr fun y hy => by
            rcases h y hy with hlt | hge
            · exact (Nat.not_lt_zero y.val hlt).elim
            · exact hge
    · -- Case `0 < i < j`:
      have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun h => hi0 (Fin.ext h)
      -- Helper: classify all blocks of `krewerasBlocks (.node V h0 ch)` by which region they belong to!
      have hmem_krew_iff : ∀ B : Finset (Fin (k + 1)), B ∈ krewerasBlocks (.node V h0 ch) ↔
          (∃ (s : Fin V.card) (hs : s.val + 1 < V.card),
            (0 < gapLen V s ∧ ∃ B' ∈ krewerasBlocksCore (ch s), B'.image (gapEmbed V s) = B) ∨
            (0 < gapLen V s ∧ (rightSpineSet (ch s)).image (gapEmbed V s) ∪ {outerIdx V ⟨s.val + 1, hs⟩} = B) ∨
            (gapLen V s = 0 ∧ {outerIdx V ⟨s.val + 1, hs⟩} = B)) ∨
          (0 < gapLen V sLast ∧ ∃ B' ∈ krewerasBlocksCore (ch sLast), B'.image (gapEmbed V sLast) = B) ∨
          B = rightSpineSet (.node V h0 ch) := by
        intro B
        simp only [krewerasBlocks, krewerasBlocksCore, List.mem_append, List.mem_singleton,
          List.mem_flatMap, List.mem_map]
        have her : ∀ s : Fin V.card, s ∈ (List.finRange V.card).erase sLast ↔ s.val + 1 < V.card := fun s => by
          rw [(List.nodup_finRange V.card).mem_erase_iff]; simp only [List.mem_finRange, and_true]
          constructor
          · intro hne; have : s.val ≠ V.card - 1 := fun h => hne (Fin.ext h); have := s.isLt; omega
          · intro hlt h; subst h; dsimp only [sLast] at hlt; omega
        constructor
        · rintro ((⟨s, hs_er, hsB⟩ | hlast) | hrs)
          · left; have hs1 := (her s).mp hs_er
            refine ⟨s, hs1, ?_⟩
            rw [dif_pos hs1] at hsB
            split_ifs at hsB with hpos
            · rcases List.mem_append.mp hsB with h1 | h2
              · obtain ⟨B', hB', rfl⟩ := List.mem_map.mp h1; exact Or.inl ⟨hpos, B', hB', rfl⟩
              · exact Or.inr (Or.inl ⟨hpos, (List.mem_singleton.mp h2).symm⟩)
            · exact Or.inr (Or.inr ⟨by omega, (List.mem_singleton.mp hsB).symm⟩)
          · right; left
            split_ifs at hlast with hpos
            · obtain ⟨B', hB', rfl⟩ := List.mem_map.mp hlast; exact ⟨hpos, B', hB', rfl⟩
            · simp at hlast
          · exact Or.inr (Or.inr hrs)
        · rintro (⟨s, hs1, hcases⟩ | ⟨hpos, B', hB', rfl⟩ | rfl)
          · left; left; refine ⟨s, (her s).mpr hs1, ?_⟩; rw [dif_pos hs1]
            rcases hcases with ⟨hpos, B', hB', rfl⟩ | ⟨hpos, rfl⟩ | ⟨h0g, rfl⟩
            · rw [if_pos hpos]; exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨B', hB', rfl⟩))
            · rw [if_pos hpos]; exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
            · rw [if_neg (by omega)]; exact List.mem_singleton.mpr rfl
          · left; right; rw [if_pos hpos]; exact List.mem_map.mpr ⟨B', hB', rfl⟩
          · exact Or.inr rfl
      -- Helper: region ownership of elements in each Kreweras block!
      have hV_nostr_iff : ((∀ y ∈ V, i ≤ y ∧ y < j) ∨ (∀ y ∈ V, y < i ∨ j ≤ y)) ↔
          ∀ y ∈ V, y < i ∨ j ≤ y := by
        constructor
        · rintro (h | h)
          · exfalso; have := (h 0 h0).1; have : i.val ≤ 0 := this; omega
          · exact h
        · exact Or.inr
      -- Helper: if `x ∈ V` with `0 < x`, every element of the Kreweras block containing `x` is `≤ x`!
      have hV_block_le : ∀ (s : Fin V.card) (hs : s.val + 1 < V.card) (B : Finset (Fin (k + 1))),
          B ∈ krewerasBlocks (.node V h0 ch) → outerIdx V ⟨s.val + 1, hs⟩ ∈ B →
          ∀ y ∈ B, y ≤ outerIdx V ⟨s.val + 1, hs⟩ := by
        intro s hs B hB hmem
        have hB_eq : B = if 0 < gapLen V s then
            (rightSpineSet (ch s)).image (gapEmbed V s) ∪ {outerIdx V ⟨s.val + 1, hs⟩}
            else {outerIdx V ⟨s.val + 1, hs⟩} := by
          let B₀ : Finset (Fin (k + 1)) := if 0 < gapLen V s then
            (rightSpineSet (ch s)).image (gapEmbed V s) ∪ {outerIdx V ⟨s.val + 1, hs⟩}
            else {outerIdx V ⟨s.val + 1, hs⟩}
          have hB₀_mem : B₀ ∈ krewerasBlocks (.node V h0 ch) := by
            rw [hmem_krew_iff]; left; refine ⟨s, hs, ?_⟩
            by_cases hpos : 0 < gapLen V s
            · exact Or.inr (Or.inl ⟨hpos, by simp [B₀, hpos]⟩)
            · exact Or.inr (Or.inr ⟨by omega, by simp [B₀, hpos]⟩)
          have hin₀ : outerIdx V ⟨s.val + 1, hs⟩ ∈ B₀ := by dsimp only [B₀]; split_ifs <;> simp
          by_contra hne
          have hdj : Disjoint B B₀ := pairwise_disjoint_of_mem_ne hdisj_krew hB hB₀_mem hne
          exact Finset.disjoint_left.mp hdj hmem hin₀
        rw [hB_eq]; intro y hy; split_ifs at hy with hpos
        · rcases Finset.mem_union.mp hy with himg | hsing
          · obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp himg
            have hb := gapEmbed_lt_gapEnd V s idx
            have hend : gapEnd V s = (outerIdx V ⟨s.val + 1, hs⟩).val := by unfold gapEnd; rw [dif_pos hs]
            change (gapEmbed V s idx).val ≤ (outerIdx V ⟨s.val + 1, hs⟩).val; omega
          · exact le_of_eq (Finset.mem_singleton.mp hsing)
        · exact le_of_eq (Finset.mem_singleton.mp hy)
      -- Split on whether `i ∈ V` or `i = gapEmbed V s i'`!
      rcases mem_V_or_mem_gapEmbed' V h0 i with hiV | ⟨s, i', rfl⟩
      · -- `i ∈ V` and `0 < i`: BOTH sides are FALSE!
        obtain ⟨r, hr_eq⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin V rfl]; exact hiV)
        rw [← outerIdx_eq_orderEmbOfFin V] at hr_eq
        have hr_pos : 0 < r.val := by
          by_contra h0r
          have hr0 : r = ⟨0, hr⟩ := Fin.ext (by change r.val = 0; omega)
          have h0_outer : outerIdx V ⟨0, hr⟩ = 0 := by
            have hle : outerIdx V ⟨0, hr⟩ ≤ 0 := by
              obtain ⟨r₀, hr₀⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin V rfl]; exact h0)
              rw [← outerIdx_eq_orderEmbOfFin V] at hr₀
              exact ((outerIdx_strictMono V).monotone (Nat.zero_le r₀.val)).trans_eq hr₀
            exact le_antisymm hle (Fin.zero_le _)
          rw [hr0, h0_outer] at hr_eq; exact hi0 hr_eq.symm
        let s' : Fin V.card := ⟨r.val - 1, by have := r.isLt; omega⟩
        have hs'1 : s'.val + 1 < V.card := by dsimp only [s']; have := r.isLt; omega
        have hi_eq : outerIdx V ⟨s'.val + 1, hs'1⟩ = i := by
          convert hr_eq using 2; exact Fin.ext (by dsimp only [s']; omega)
        constructor
        · rintro ⟨B, hB, hiB, hjB⟩
          have hle := hV_block_le s' hs'1 B hB (hi_eq ▸ hiB) j hjB
          rw [hi_eq] at hle; exact (not_lt_of_ge hle hij).elim
        · intro hnostr
          have h1 := (hV_nostr_iff.mp (hnostr V (Finset.mem_insert_self V _))) i hiV
          rcases h1 with hlt | hge
          · exact (lt_irrefl i hlt).elim
          · exact (not_lt_of_ge hge hij).elim
      · -- `i = gapEmbed V s i'`! Notice `0 < gapLen V s`!
        have hpos_s : 0 < gapLen V s := Nat.pos_of_ne_zero fun h0' => (h0' ▸ i').elim0
        have hbi' := gapEmbed_lt_gapEnd V s i'
        -- Check `j` relative to `gapEnd V s`:
        by_cases hj_lt : j.val < gapEnd V s
        · -- Subcase A: `j` ALSO lies in gap `s` (`j = gapEmbed V s j'` with `i' < j'`)!
          let j' : Fin (gapLen V s) := ⟨j.val - (outerIdx V s).val - 1, by unfold gapLen gapStart; omega⟩
          have hj'_eq : gapEmbed V s j' = j := Fin.ext (by simp only [gapEmbed, j']; omega)
          have hij' : i' < j' := (gapEmbed_strictMono V s).lt_iff_lt.mp (hj'_eq.symm ▸ hij)
          -- Compare Kreweras equivalence in `T` vs in `ch s`:
          have hlhs_iff : (∃ B ∈ krewerasBlocks (.node V h0 ch), gapEmbed V s i' ∈ B ∧ gapEmbed V s j' ∈ B) ↔
              ∃ B' ∈ krewerasBlocks (ch s), i' ∈ B' ∧ j' ∈ B' := by
            constructor
            · rintro ⟨B, hB, hiB, hjB⟩
              rcases (hmem_krew_iff B).mp hB with ⟨s₁, hs₁, hcases⟩ | ⟨hpL, B', hB', rfl⟩ | rfl
              · rcases hcases with ⟨hp₁, B', hB', rfl⟩ | ⟨hp₁, rfl⟩ | ⟨_, rfl⟩
                · obtain ⟨x₁, hx₁, heq₁⟩ := Finset.mem_image.mp hiB
                  have hss : s₁ = s := by by_contra hne; exact gapEmbed_disjoint' V hne x₁ i' heq₁
                  subst s₁
                  have hx₁' : x₁ = i' := gapEmbed_injective V s heq₁
                  obtain ⟨x₂, hx₂, heq₂⟩ := Finset.mem_image.mp hjB
                  have hx₂' : x₂ = j' := gapEmbed_injective V s heq₂
                  refine ⟨B', ?_, hx₁' ▸ hx₁, hx₂' ▸ hx₂⟩
                  have hmk : ∀ {m : ℕ} (hm : 0 < m) (S : RootedCactus m) (C : Finset (Fin m)),
                      C ∈ krewerasBlocksCore S → C ∈ krewerasBlocks S := by
                    intro m hm S C hC; cases m with | zero => omega | succ m' => exact List.mem_append.mpr (Or.inl hC)
                  exact hmk hpos_s (ch s) B' hB'
                · rcases Finset.mem_union.mp hiB with himg | hsing
                  · obtain ⟨x₁, hx₁, heq₁⟩ := Finset.mem_image.mp himg
                    have hss : s₁ = s := by by_contra hne; exact gapEmbed_disjoint' V hne x₁ i' heq₁
                    subst s₁
                    have hx₁' : x₁ = i' := gapEmbed_injective V s heq₁
                    rcases Finset.mem_union.mp hjB with himg₂ | hsing₂
                    · obtain ⟨x₂, hx₂, heq₂⟩ := Finset.mem_image.mp himg₂
                      have hx₂' : x₂ = j' := gapEmbed_injective V s heq₂
                      refine ⟨rightSpineSet (ch s), ?_, hx₁' ▸ hx₁, hx₂' ▸ hx₂⟩
                      have hmk : ∀ {m : ℕ} (hm : 0 < m) (S : RootedCactus m), rightSpineSet S ∈ krewerasBlocks S := by
                        intro m hm S; cases m with | zero => omega | succ m' => simp [krewerasBlocks]
                      exact hmk hpos_s (ch s)
                    · exfalso; exact gapEmbed_not_mem_V' V s j' (Finset.mem_singleton.mp hsing₂ ▸ outerIdx_mem V _)
                  · exfalso; exact gapEmbed_not_mem_V' V s i' (Finset.mem_singleton.mp hsing ▸ outerIdx_mem V _)
                · exfalso; exact gapEmbed_not_mem_V' V s i' (Finset.mem_singleton.mp hiB ▸ outerIdx_mem V _)
              · obtain ⟨x₁, hx₁, heq₁⟩ := Finset.mem_image.mp hiB
                have hss : s = sLast := by by_contra hne; exact gapEmbed_disjoint' V (Ne.symm hne) x₁ i' heq₁
                subst s
                have hx₁' : x₁ = i' := gapEmbed_injective V sLast heq₁
                obtain ⟨x₂, hx₂, heq₂⟩ := Finset.mem_image.mp hjB
                have hx₂' : x₂ = j' := gapEmbed_injective V sLast heq₂
                refine ⟨B', ?_, hx₁' ▸ hx₁, hx₂' ▸ hx₂⟩
                have hmk : ∀ {m : ℕ} (hm : 0 < m) (S : RootedCactus m) (C : Finset (Fin m)),
                    C ∈ krewerasBlocksCore S → C ∈ krewerasBlocks S := by
                  intro m hm S C hC; cases m with | zero => omega | succ m' => exact List.mem_append.mpr (Or.inl hC)
                exact hmk hpL (ch sLast) B' hB'
              · change gapEmbed V s i' ∈ (if 0 < gapLen V sLast then insert 0 ((rightSpineSet (ch sLast)).image (gapEmbed V sLast)) else {0}) at hiB
                change gapEmbed V s j' ∈ (if 0 < gapLen V sLast then insert 0 ((rightSpineSet (ch sLast)).image (gapEmbed V sLast)) else {0}) at hjB
                split_ifs at hiB hjB with hpL
                · rcases Finset.mem_insert.mp hiB with h0eq | himg₁
                  · exfalso; exact gapEmbed_not_mem_V' V s i' (h0eq ▸ h0)
                  · obtain ⟨x₁, hx₁, heq₁⟩ := Finset.mem_image.mp himg₁
                    have hss : s = sLast := by by_contra hne; exact gapEmbed_disjoint' V (Ne.symm hne) x₁ i' heq₁
                    subst s
                    have hx₁' : x₁ = i' := gapEmbed_injective V sLast heq₁
                    rcases Finset.mem_insert.mp hjB with h0eq₂ | himg₂
                    · exfalso; exact gapEmbed_not_mem_V' V sLast j' (h0eq₂ ▸ h0)
                    · obtain ⟨x₂, hx₂, heq₂⟩ := Finset.mem_image.mp himg₂
                      have hx₂' : x₂ = j' := gapEmbed_injective V sLast heq₂
                      refine ⟨rightSpineSet (ch sLast), ?_, hx₁' ▸ hx₁, hx₂' ▸ hx₂⟩
                      have hmk : ∀ {m : ℕ} (hm : 0 < m) (S : RootedCactus m), rightSpineSet S ∈ krewerasBlocks S := by
                        intro m hm S; cases m with | zero => omega | succ m' => simp [krewerasBlocks]
                      exact hmk hpL (ch sLast)
                · exfalso; exact gapEmbed_not_mem_V' V s i' (Finset.mem_singleton.mp hiB ▸ h0)
            · rintro ⟨B', hB', hiB', hjB'⟩
              have hcases : B' ∈ krewerasBlocksCore (ch s) ∨ B' = rightSpineSet (ch s) := by
                have hmk : ∀ {m : ℕ} (hm : 0 < m) (S : RootedCactus m) (C : Finset (Fin m)),
                    C ∈ krewerasBlocks S → C ∈ krewerasBlocksCore S ∨ C = rightSpineSet S := by
                  intro m hm S C hC; cases m with | zero => omega | succ m' => simpa [krewerasBlocks] using hC
                exact hmk hpos_s (ch s) B' hB'
              by_cases hs1 : s.val + 1 < V.card
              · rcases hcases with hcore | rfl
                · exact ⟨B'.image (gapEmbed V s), (hmem_krew_iff _).mpr (Or.inl ⟨s, hs1, Or.inl ⟨hpos_s, B', hcore, rfl⟩⟩),
                    Finset.mem_image.mpr ⟨i', hiB', rfl⟩, Finset.mem_image.mpr ⟨j', hjB', rfl⟩⟩
                · exact ⟨(rightSpineSet (ch s)).image (gapEmbed V s) ∪ {outerIdx V ⟨s.val + 1, hs1⟩},
                    (hmem_krew_iff _).mpr (Or.inl ⟨s, hs1, Or.inr (Or.inl ⟨hpos_s, rfl⟩)⟩),
                    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i', hiB', rfl⟩),
                    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j', hjB', rfl⟩)⟩
              · have hss : s = sLast := Fin.ext (by dsimp only [sLast]; have := s.isLt; omega)
                subst hss
                rcases hcases with hcore | rfl
                · exact ⟨B'.image (gapEmbed V sLast), (hmem_krew_iff _).mpr (Or.inr (Or.inl ⟨hpos_s, B', hcore, rfl⟩)),
                    Finset.mem_image.mpr ⟨i', hiB', rfl⟩, Finset.mem_image.mpr ⟨j', hjB', rfl⟩⟩
                · refine ⟨rightSpineSet (.node V h0 ch), (hmem_krew_iff _).mpr (Or.inr (Or.inr rfl)), ?_, ?_⟩
                  · simp only [rightSpineSet]; rw [if_pos hpos_s]
                    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i', hiB', rfl⟩)
                  · simp only [rightSpineSet]; rw [if_pos hpos_s]
                    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j', hjB', rfl⟩)
          -- Compare no-straddle in `T` vs in `ch s`!
          have hrhs_iff : (∀ A ∈ cactusBlockSet (.node V h0 ch),
              (∀ y ∈ A, gapEmbed V s i' ≤ y ∧ y < gapEmbed V s j') ∨
              (∀ y ∈ A, y < gapEmbed V s i' ∨ gapEmbed V s j' ≤ y)) ↔
              ∀ A' ∈ cactusBlockSet (ch s),
                (∀ y ∈ A', i' ≤ y ∧ y < j') ∨ (∀ y ∈ A', y < i' ∨ j' ≤ y) := by
            constructor
            · intro h A' hA'
              have hmem : A'.image (gapEmbed V s) ∈ cactusBlockSet (.node V h0 ch) :=
                Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, by
                  rw [if_pos hpos_s]; exact Finset.mem_image.mpr ⟨A', hA', rfl⟩⟩)
              rcases h _ hmem with h1 | h2
              · exact Or.inl fun y hy => ⟨(gapEmbed_strictMono V s).le_iff_le.mp (h1 _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)).1,
                  (gapEmbed_strictMono V s).lt_iff_lt.mp (h1 _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)).2⟩
              · exact Or.inr fun y hy => by
                  rcases h2 _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩) with hlt | hge
                  · exact Or.inl ((gapEmbed_strictMono V s).lt_iff_lt.mp hlt)
                  · exact Or.inr ((gapEmbed_strictMono V s).le_iff_le.mp hge)
            · intro h A hA
              rcases Finset.mem_insert.mp hA with hAV | hbi
              · rw [hAV]; refine Or.inr fun y hy => ?_
                obtain ⟨r, rfl⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin V rfl]; exact hy)
                rcases le_or_gt r s with hrs | hrs
                · left; exact lt_of_le_of_lt ((outerIdx_strictMono V).monotone hrs) hbi'.1
                · right
                  have hs1 : s.val + 1 < V.card := by have := r.isLt; have : s.val < r.val := hrs; omega
                  have hm : (outerIdx V ⟨s.val + 1, hs1⟩).val ≤ (outerIdx V r).val :=
                    (outerIdx_strictMono V).monotone (show (⟨s.val + 1, hs1⟩ : Fin V.card) ≤ r by change s.val + 1 ≤ r.val; have : s.val < r.val := hrs; omega)
                  have hend : gapEnd V s = (outerIdx V ⟨s.val + 1, hs1⟩).val := by unfold gapEnd; rw [dif_pos hs1]
                  have hbj' := gapEmbed_lt_gapEnd V s j'
                  change (gapEmbed V s j').val ≤ (outerIdx V r).val; omega
              · obtain ⟨s', _, hs'⟩ := Finset.mem_biUnion.mp hbi
                split_ifs at hs' with hps'
                · obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hs'
                  rcases lt_trichotomy s' s with hlt | hss | hgt
                  · refine Or.inr fun y hy => Or.inl ?_
                    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hy
                    have hb1 := gapEmbed_lt_gapEnd V s' idx
                    have hs1 : s'.val + 1 < V.card := by have := s.isLt; have : s'.val < s.val := hlt; omega
                    have hm : (outerIdx V ⟨s'.val + 1, hs1⟩).val ≤ (outerIdx V s).val :=
                      (outerIdx_strictMono V).monotone (show (⟨s'.val + 1, hs1⟩ : Fin V.card) ≤ s by change s'.val + 1 ≤ s.val; have : s'.val < s.val := hlt; omega)
                    have hend : gapEnd V s' = (outerIdx V ⟨s'.val + 1, hs1⟩).val := by unfold gapEnd; rw [dif_pos hs1]
                    change (gapEmbed V s' idx).val < (gapEmbed V s i').val; omega
                  · subst s'
                    rcases h A' hA' with h1 | h2
                    · exact Or.inl fun y hy => by
                        obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hy
                        exact ⟨(gapEmbed_strictMono V s).monotone (h1 idx hidx).1,
                          gapEmbed_strictMono V s (h1 idx hidx).2⟩
                    · exact Or.inr fun y hy => by
                        obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hy
                        rcases h2 idx hidx with hlt | hge
                        · exact Or.inl (gapEmbed_strictMono V s hlt)
                        · exact Or.inr ((gapEmbed_strictMono V s).monotone hge)
                  · refine Or.inr fun y hy => Or.inr ?_
                    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hy
                    have hb1 := gapEmbed_lt_gapEnd V s j'
                    have hb2 := gapEmbed_lt_gapEnd V s' idx
                    have hs1 : s.val + 1 < V.card := by have := s'.isLt; have : s.val < s'.val := hgt; omega
                    have hm : (outerIdx V ⟨s.val + 1, hs1⟩).val ≤ (outerIdx V s').val :=
                      (outerIdx_strictMono V).monotone (show (⟨s.val + 1, hs1⟩ : Fin V.card) ≤ s' by change s.val + 1 ≤ s'.val; have : s.val < s'.val := hgt; omega)
                    have hend : gapEnd V s = (outerIdx V ⟨s.val + 1, hs1⟩).val := by unfold gapEnd; rw [dif_pos hs1]
                    change (gapEmbed V s j').val ≤ (gapEmbed V s' idx).val; omega
                · simp at hs'
          rw [← hj'_eq, hlhs_iff, hrhs_iff]
          have hih_step : ∀ {m : ℕ} (hm : 0 < m) (hlt : m < k + 1) (S : RootedCactus m) (a b : Fin m),
              a < b → ((∃ B ∈ krewerasBlocks S, a ∈ B ∧ b ∈ B) ↔
                ∀ A ∈ cactusBlockSet S, (∀ y ∈ A, a ≤ y ∧ y < b) ∨ (∀ y ∈ A, y < a ∨ b ≤ y)) := by
            intro m hm hlt S a b hab
            cases m with
            | zero => omega
            | succ g' => exact ih g' (by omega) S a b hab
          exact hih_step hpos_s (gapLen_lt V s) (ch s) i' j' hij'
        · -- `gapEnd V s ≤ j.val`! Since `j.val < k + 1`, we MUST have `s.val + 1 < V.card`!
          have hs1 : s.val + 1 < V.card := by
            by_contra hnot
            have hend : gapEnd V s = k + 1 := by unfold gapEnd; rw [dif_neg hnot]
            have := j.isLt; omega
          have hend : gapEnd V s = (outerIdx V ⟨s.val + 1, hs1⟩).val := by unfold gapEnd; rw [dif_pos hs1]
          have hge_outer : (outerIdx V ⟨s.val + 1, hs1⟩).val ≤ j.val := by omega
          rcases eq_or_lt_of_le hge_outer with heq_j | hlt_j
          · -- Subcase B: `j = outerIdx V ⟨s.val + 1, hs1⟩`!
            have hj_eq : j = outerIdx V ⟨s.val + 1, hs1⟩ := Fin.ext heq_j.symm
            rw [hj_eq]
            -- LHS `↔ i' ∈ rightSpineSet (ch s)`!
            have hlhs_iff : (∃ B ∈ krewerasBlocks (.node V h0 ch),
                gapEmbed V s i' ∈ B ∧ outerIdx V ⟨s.val + 1, hs1⟩ ∈ B) ↔
                i' ∈ rightSpineSet (ch s) := by
              let B₀ : Finset (Fin (k + 1)) := (rightSpineSet (ch s)).image (gapEmbed V s) ∪ {outerIdx V ⟨s.val + 1, hs1⟩}
              have hB₀_mem : B₀ ∈ krewerasBlocks (.node V h0 ch) :=
                (hmem_krew_iff B₀).mpr (Or.inl ⟨s, hs1, Or.inr (Or.inl ⟨hpos_s, rfl⟩)⟩)
              have hj₀ : outerIdx V ⟨s.val + 1, hs1⟩ ∈ B₀ := Finset.mem_union_right _ (Finset.mem_singleton_self _)
              constructor
              · rintro ⟨B, hB, hiB, hjB⟩
                have hBeq : B = B₀ := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (pairwise_disjoint_of_mem_ne hdisj_krew hB hB₀_mem hne) hjB hj₀
                rw [hBeq] at hiB
                rcases Finset.mem_union.mp hiB with himg | hsing
                · obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp himg
                  exact (gapEmbed_injective V s heq) ▸ hx
                · exfalso; exact gapEmbed_not_mem_V' V s i' (Finset.mem_singleton.mp hsing ▸ outerIdx_mem V _)
              · intro hi'rs
                exact ⟨B₀, hB₀_mem, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i', hi'rs, rfl⟩), hj₀⟩
            -- RHS `↔ ∀ A' ∈ cactusBlockSet (ch s), (∀ y ∈ A', y < i') ∨ (∀ y ∈ A', i' ≤ y)`!
            have hrhs_iff : (∀ A ∈ cactusBlockSet (.node V h0 ch),
                (∀ y ∈ A, gapEmbed V s i' ≤ y ∧ y < outerIdx V ⟨s.val + 1, hs1⟩) ∨
                (∀ y ∈ A, y < gapEmbed V s i' ∨ outerIdx V ⟨s.val + 1, hs1⟩ ≤ y)) ↔
                ∀ A' ∈ cactusBlockSet (ch s), (∀ y ∈ A', y < i') ∨ (∀ y ∈ A', i' ≤ y) := by
              constructor
              · intro h A' hA'
                have hmem : A'.image (gapEmbed V s) ∈ cactusBlockSet (.node V h0 ch) :=
                  Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, by
                    rw [if_pos hpos_s]; exact Finset.mem_image.mpr ⟨A', hA', rfl⟩⟩)
                rcases h _ hmem with h1 | h2
                · exact Or.inr fun y hy => (gapEmbed_strictMono V s).le_iff_le.mp (h1 _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)).1
                · refine Or.inl fun y hy => ?_
                  rcases h2 _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩) with hlt | hge
                  · exact (gapEmbed_strictMono V s).lt_iff_lt.mp hlt
                  · exfalso; have hby := gapEmbed_lt_gapEnd V s y
                    have : (outerIdx V ⟨s.val + 1, hs1⟩).val ≤ (gapEmbed V s y).val := hge; omega
              · intro h A hA
                rcases Finset.mem_insert.mp hA with hAV | hbi
                · rw [hAV]; refine Or.inr fun y hy => ?_
                  obtain ⟨r, rfl⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin V rfl]; exact hy)
                  rcases le_or_gt r s with hrs | hrs
                  · exact Or.inl (lt_of_le_of_lt ((outerIdx_strictMono V).monotone hrs) hbi'.1)
                  · right
                    exact (outerIdx_strictMono V).monotone (show (⟨s.val + 1, hs1⟩ : Fin V.card) ≤ r by
                      change s.val + 1 ≤ r.val; have : s.val < r.val := hrs; omega)
                · obtain ⟨s', _, hs'⟩ := Finset.mem_biUnion.mp hbi
                  split_ifs at hs' with hps'
                  · obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hs'
                    rcases lt_trichotomy s' s with hlt | hss | hgt
                    · refine Or.inr fun y hy => Or.inl ?_
                      obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hy
                      have hb1 := gapEmbed_lt_gapEnd V s' idx
                      have hs1' : s'.val + 1 < V.card := by have := s.isLt; have : s'.val < s.val := hlt; omega
                      have hm : (outerIdx V ⟨s'.val + 1, hs1'⟩).val ≤ (outerIdx V s).val :=
                        (outerIdx_strictMono V).monotone (show (⟨s'.val + 1, hs1'⟩ : Fin V.card) ≤ s by change s'.val + 1 ≤ s.val; have : s'.val < s.val := hlt; omega)
                      have hend' : gapEnd V s' = (outerIdx V ⟨s'.val + 1, hs1'⟩).val := by unfold gapEnd; rw [dif_pos hs1']
                      change (gapEmbed V s' idx).val < (gapEmbed V s i').val; omega
                    · subst s'
                      rcases h A' hA' with h1 | h2
                      · exact Or.inr fun y hy => Or.inl (by
                          obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hy; exact gapEmbed_strictMono V s (h1 idx hidx))
                      · exact Or.inl fun y hy => by
                          obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hy
                          have hbi2 := gapEmbed_lt_gapEnd V s idx
                          exact ⟨(gapEmbed_strictMono V s).monotone (h2 idx hidx),
                            show (gapEmbed V s idx).val < (outerIdx V ⟨s.val + 1, hs1⟩).val by omega⟩
                    · refine Or.inr fun y hy => Or.inr ?_
                      obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hy
                      have hb2 := gapEmbed_lt_gapEnd V s' idx
                      have hm : (outerIdx V ⟨s.val + 1, hs1⟩).val ≤ (outerIdx V s').val :=
                        (outerIdx_strictMono V).monotone (show (⟨s.val + 1, hs1⟩ : Fin V.card) ≤ s' by change s.val + 1 ≤ s'.val; have : s.val < s'.val := hgt; omega)
                      change (outerIdx V ⟨s.val + 1, hs1⟩).val ≤ (gapEmbed V s' idx).val; omega
                  · simp at hs'
            rw [hlhs_iff, hrhs_iff]
            have hstep : ∀ {m : ℕ} (hm : 0 < m) (S : RootedCactus m) (a : Fin m),
                a ∈ rightSpineSet S ↔ ∀ A ∈ cactusBlockSet S, (∀ y ∈ A, y < a) ∨ (∀ y ∈ A, a ≤ y) := by
              intro m hm S a; cases m with | zero => omega | succ g' => exact mem_rightSpineSet_iff S a
            exact hstep hpos_s (ch s) i'
          · -- Subcase C: `outerIdx V ⟨s.val + 1, hs1⟩ < j`! BOTH sides are FALSE!
            constructor
            · rintro ⟨B, hB, hiB, hjB⟩
              -- Every element of any Kreweras block containing `gapEmbed V s i'` is `≤ outerIdx V ⟨s.val + 1, hs1⟩ < j`!
              rcases (hmem_krew_iff B).mp hB with ⟨s₁, hs₁, hcases⟩ | ⟨hpL, B', hB', rfl⟩ | rfl
              · rcases hcases with ⟨hp₁, B', hB', rfl⟩ | ⟨hp₁, rfl⟩ | ⟨_, rfl⟩
                · obtain ⟨x₁, _, heq₁⟩ := Finset.mem_image.mp hiB
                  have hss : s₁ = s := by by_contra hne; exact gapEmbed_disjoint' V hne x₁ i' heq₁
                  subst s₁
                  obtain ⟨x₂, _, heq₂⟩ := Finset.mem_image.mp hjB
                  have hb2 := gapEmbed_lt_gapEnd V s x₂
                  have : j.val = (gapEmbed V s x₂).val := congrArg Fin.val heq₂.symm; omega
                · rcases Finset.mem_union.mp hiB with himg | hsing
                  · obtain ⟨x₁, _, heq₁⟩ := Finset.mem_image.mp himg
                    have hss : s₁ = s := by by_contra hne; exact gapEmbed_disjoint' V hne x₁ i' heq₁
                    subst s₁
                    rcases Finset.mem_union.mp hjB with himg₂ | hsing₂
                    · obtain ⟨x₂, _, heq₂⟩ := Finset.mem_image.mp himg₂
                      have hb2 := gapEmbed_lt_gapEnd V s x₂
                      have : j.val = (gapEmbed V s x₂).val := congrArg Fin.val heq₂.symm; omega
                    · have : j.val = (outerIdx V ⟨s.val + 1, hs1⟩).val := congrArg Fin.val (Finset.mem_singleton.mp hsing₂)
                      omega
                  · exact (gapEmbed_not_mem_V' V s i' (Finset.mem_singleton.mp hsing ▸ outerIdx_mem V _)).elim
                · exact (gapEmbed_not_mem_V' V s i' (Finset.mem_singleton.mp hiB ▸ outerIdx_mem V _)).elim
              · obtain ⟨x₁, _, heq₁⟩ := Finset.mem_image.mp hiB
                have hss : sLast = s := by by_contra hne; exact gapEmbed_disjoint' V hne x₁ i' heq₁
                have hlv : sLast.val = V.card - 1 := rfl
                have := congrArg Fin.val hss; omega
              · change gapEmbed V s i' ∈ (if 0 < gapLen V sLast then insert 0 ((rightSpineSet (ch sLast)).image (gapEmbed V sLast)) else {0}) at hiB
                split_ifs at hiB with hpL
                · rcases Finset.mem_insert.mp hiB with h0eq | himg
                  · exact (gapEmbed_not_mem_V' V s i' (h0eq ▸ h0)).elim
                  · obtain ⟨x₁, _, heq₁⟩ := Finset.mem_image.mp himg
                    have hss : sLast = s := by by_contra hne; exact gapEmbed_disjoint' V hne x₁ i' heq₁
                    have hlv : sLast.val = V.card - 1 := rfl
                    have := congrArg Fin.val hss; omega
                · exact (gapEmbed_not_mem_V' V s i' (Finset.mem_singleton.mp hiB ▸ h0)).elim
            · intro hnostr
              have h1 := (hV_nostr_iff.mp (hnostr V (Finset.mem_insert_self V _)))
                (outerIdx V ⟨s.val + 1, hs1⟩) (outerIdx_mem V ⟨s.val + 1, hs1⟩)
              rcases h1 with hlt | hge
              · have : (outerIdx V ⟨s.val + 1, hs1⟩).val < (gapEmbed V s i').val := hlt; omega
              · have : j.val ≤ (outerIdx V ⟨s.val + 1, hs1⟩).val := hge; omega

/-- **Adjacent Singleton Corollary (`v_r ~_{K(T)} v_r + 1` forces `{v_r} ∈ cactusBlockSet T`):**
whenever an edge has length `1` (so `j = i + 1`) and `κ₁ ≡ 0`, any `T` with `i ~_{K(T)} i + 1`
has `cumulantProdFlat J₀ m T αs = 0`! -/
theorem cumulantProdFlat_eq_zero_of_adj_kreweras {k J₀ : ℕ} (m : List (Fin J₀) → ℂ)
    (hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
    (T : RootedCactus (k + 1)) (i j : Fin (k + 1)) (hij : j.val = i.val + 1)
    (hsame : ∃ B ∈ krewerasBlocks T, i ∈ B ∧ j ∈ B) (αs : Fin (k + 1) → Fin J₀) :
    cumulantProdFlat J₀ m T αs = 0 := by
  have hlt : i < j := by change i.val < j.val; omega
  have hnostr := (kreweras_same_iff_no_straddle T i j hlt).mp hsame
  obtain ⟨A, hA, hiA⟩ := (cactusBlockSet_valid T).2.2.1 i
  have hA_sing : A = {i} := by
    ext y; simp only [Finset.mem_singleton]
    constructor
    · intro hy
      rcases hnostr A hA with h1 | h2
      · have hy1 := h1 y hy
        exact Fin.ext (by have : i.val ≤ y.val := hy1.1; have : y.val < j.val := hy1.2; omega)
      · exfalso; rcases h2 i hiA with hlt1 | hge1
        · exact lt_irrefl i hlt1
        · have : j.val ≤ i.val := hge1; omega
    · rintro rfl; exact hiA
  rw [cumulantProdFlat_eq_prod_blockSet]
  refine Finset.prod_eq_zero hA ?_
  rw [hA_sing]; unfold blockCumulantFlat
  simp only [Finset.card_singleton, OfNat.one_ne_ofNat, ↓reduceIte]
  exact hm1 _

/-- **Noncrossing Exclusion of Simultaneous Opposite-Corner Coincidences:**
if `v₀ < v₁ < v₂ < v₃` and BOTH `v₀ ~_{K(T)} v₂` AND `v₁ ~_{K(T)} v₃`, then ALL FOUR corners
lie in the SAME Kreweras block (in particular `v₀ ~_{K(T)} v₁`)! -/
theorem kreweras_opp_both_implies_adj {k : ℕ} (T : RootedCactus (k + 1))
    (v₀ v₁ v₂ v₃ : Fin (k + 1)) (h01 : v₀ < v₁) (h12 : v₁ < v₂) (h23 : v₂ < v₃)
    (h02 : ∃ B ∈ krewerasBlocks T, v₀ ∈ B ∧ v₂ ∈ B)
    (h13 : ∃ B ∈ krewerasBlocks T, v₁ ∈ B ∧ v₃ ∈ B) :
    ∃ B ∈ krewerasBlocks T, v₀ ∈ B ∧ v₁ ∈ B := by
  have hn02 := (kreweras_same_iff_no_straddle T v₀ v₂ (lt_trans h01 h12)).mp h02
  have hn13 := (kreweras_same_iff_no_straddle T v₁ v₃ (lt_trans h12 h23)).mp h13
  rw [kreweras_same_iff_no_straddle T v₀ v₁ h01]
  intro A hA
  rcases hn02 A hA with hA02 | hAout02
  · rcases hn13 A hA with hA13 | hAout13
    · -- `A ⊆ [v₀, v₂) ∩ [v₁, v₃) = [v₁, v₂)` → all `y ∈ A` have `v₁ ≤ y`!
      exact Or.inr fun y hy => Or.inr (hA13 y hy).1
    · -- `A ⊆ [v₀, v₂)` and every `y ∈ A` has `y < v₁ ∨ v₃ ≤ y` → since `y < v₂ < v₃`, all `y < v₁`!
      exact Or.inl fun y hy => ⟨(hA02 y hy).1, by
        rcases hAout13 y hy with hlt | hge
        · exact hlt
        · exfalso; exact not_lt_of_ge hge (lt_trans (hA02 y hy).2 h23)⟩
  · -- `A` is outside `[v₀, v₂)`, so every `y ∈ A` has `y < v₀ ∨ v₂ ≤ y` → in particular `y < v₀ ∨ v₁ ≤ y`!
    exact Or.inr fun y hy => by
      rcases hAout02 y hy with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr (le_of_lt (lt_of_lt_of_le h12 hge))

/-- Cyclic shift `+1 mod (k + 1)` on `Fin (k + 1)`. -/
def finRot1 (k : ℕ) : Equiv.Perm (Fin (k + 1)) :=
  Equiv.addRight (1 : Fin (k + 1))

private theorem finRot1_val {k : ℕ} (x : Fin (k + 1)) :
    (finRot1 k x).val = if x.val = k then 0 else x.val + 1 := by
  change (x + (1 : Fin (k + 1))).val = _
  by_cases hk0 : k = 0
  · subst hk0; have hx : x.val = 0 := Nat.lt_one_iff.mp x.isLt; simp [hx]
  · have h1 : (1 : Fin (k + 1)).val = 1 := by
      have : (1 : Fin (k + 1)).val = 1 % (k + 1) := rfl
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, h1]
    split_ifs with hxk
    · rw [hxk, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by have := x.isLt; omega)

/-- Cyclic rotation bijection `rotNCP : NoncrossingPartition (k + 1) ≃ NoncrossingPartition (k + 1)`. -/
def rotNCPFun {k : ℕ} (P : NoncrossingPartition (k + 1)) : NoncrossingPartition (k + 1) where
  blocks := P.blocks.image (Finset.image (finRot1 k))
  nonempty := by
    intro A hA; obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp hA
    exact (P.nonempty A₀ hA₀).image _
  disjoint := by
    intro A hA B hB hne
    rw [Finset.mem_coe] at hA hB
    obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hB
    have hne0 : A₀ ≠ B₀ := fun h => hne (by rw [h])
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
      obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_image.mp hx₂
      exact Finset.disjoint_left.mp (P.disjoint hA₀ hB₀ hne0) hi₁ ((finRot1 k).injective heq.symm ▸ hi₂)
  cover := by
    intro i
    obtain ⟨A₀, hA₀, hi₀⟩ := P.cover ((finRot1 k).symm i)
    exact ⟨A₀.image (finRot1 k), Finset.mem_image.mpr ⟨A₀, hA₀, rfl⟩,
      Finset.mem_image.mpr ⟨(finRot1 k).symm i, hi₀, (finRot1 k).apply_symm_apply i⟩⟩
  noncrossing := by
    intro A hA B hB hne a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ ⟨h1, h2, h3⟩
    obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hB
    have hne0 : A₀ ≠ B₀ := fun h => hne (by rw [h])
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp ha₂
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hb₂
    have hv1 : (finRot1 k x₁).val < (finRot1 k y₁).val := h1
    have hv2 : (finRot1 k y₁).val < (finRot1 k x₂).val := h2
    have hv3 : (finRot1 k x₂).val < (finRot1 k y₂).val := h3
    rw [finRot1_val, finRot1_val] at hv1 hv2 hv3
    have hx₁l := x₁.isLt; have hx₂l := x₂.isLt; have hy₁l := y₁.isLt; have hy₂l := y₂.isLt
    by_cases hx₁k : x₁.val = k
    · have hy₁k : y₁.val ≠ k := by split_ifs at hv1 <;> omega
      have hx₂k : x₂.val ≠ k := by split_ifs at hv2 <;> omega
      have hy₂k : y₂.val ≠ k := by split_ifs at hv3 <;> omega
      simp only [if_pos hx₁k, if_neg hy₁k, if_neg hx₂k, if_neg hy₂k] at hv1 hv2 hv3
      exact P.noncrossing B₀ hB₀ A₀ hA₀ hne0.symm y₁ hy₁ y₂ hy₂ x₂ hx₂ x₁ hx₁
        ⟨show y₁.val < x₂.val by omega, show x₂.val < y₂.val by omega, show y₂.val < x₁.val by omega⟩
    · have hy₁k : y₁.val ≠ k := by split_ifs at hv1 <;> omega
      have hx₂k : x₂.val ≠ k := by split_ifs at hv2 <;> omega
      have hy₂k : y₂.val ≠ k := by split_ifs at hv3 <;> omega
      simp only [if_neg hx₁k, if_neg hy₁k, if_neg hx₂k, if_neg hy₂k] at hv1 hv2 hv3
      exact P.noncrossing A₀ hA₀ B₀ hB₀ hne0 x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂
        ⟨show x₁.val < y₁.val by omega, show y₁.val < x₂.val by omega, show x₂.val < y₂.val by omega⟩

/-- Exact 1-step cyclic rotation equivalence `rotCactus : RootedCactus (k + 1) ≃ RootedCactus (k + 1)`. -/
def rotCactusFun {k : ℕ} (T : RootedCactus (k + 1)) : RootedCactus (k + 1) :=
  (cactusToNCP (k + 1)).symm (rotNCPFun (cactusToNCP (k + 1) T))

private theorem cactusBlockSet_rotCactusFun {k : ℕ} (T : RootedCactus (k + 1)) :
    cactusBlockSet (rotCactusFun T) = (cactusBlockSet T).image (Finset.image (finRot1 k)) := by
  unfold rotCactusFun
  have h1 := (cactusToNCP (k + 1)).apply_symm_apply (rotNCPFun (cactusToNCP (k + 1) T))
  exact congrArg NoncrossingPartition.blocks h1

theorem rotCactusFun_bijective (k : ℕ) : Function.Bijective (rotCactusFun (k := k)) := by
  -- `rotNCPFun` is injective (since `Finset.image (finRot1 k)` is injective) on a finite type!
  have hinj_ncp : Function.Injective (rotNCPFun (k := k)) := by
    intro P₁ P₂ heq
    have hblk := congrArg NoncrossingPartition.blocks heq
    ext A
    have himg : ∀ P : NoncrossingPartition (k + 1),
        A ∈ P.blocks ↔ A.image (finRot1 k) ∈ (rotNCPFun P).blocks := fun P => by
      dsimp only [rotNCPFun]
      constructor
      · intro h; exact Finset.mem_image.mpr ⟨A, h, rfl⟩
      · intro h; obtain ⟨A', hA', heq'⟩ := Finset.mem_image.mp h
        exact (Finset.image_injective (finRot1 k).injective heq') ▸ hA'
    rw [himg P₁, himg P₂, hblk]
  have hinj : Function.Injective (rotCactusFun (k := k)) :=
    (cactusToNCP (k + 1)).symm.injective.comp (hinj_ncp.comp (cactusToNCP (k + 1)).injective)
  exact Finite.injective_iff_bijective.mp hinj

/-- Exact 1-step cyclic rotation bijection on `RootedCactus (k + 1)`. -/
def rotCactus (k : ℕ) : RootedCactus (k + 1) ≃ RootedCactus (k + 1) :=
  Equiv.ofBijective (rotCactusFun (k := k)) (rotCactusFun_bijective k)

/-- Exact Kreweras-block equivariance of `rotCactus`:
`i` and `j` share a Kreweras block in `T` iff `finRot1 k i` and `finRot1 k j` share one in `rotCactus k T`! -/
theorem kreweras_same_rotCactus_iff {k : ℕ} (T : RootedCactus (k + 1)) (i j : Fin (k + 1)) :
    (∃ B ∈ krewerasBlocks (rotCactus k T), finRot1 k i ∈ B ∧ finRot1 k j ∈ B) ↔
      (∃ B ∈ krewerasBlocks T, i ∈ B ∧ j ∈ B) := by
  have hval : ∀ x : Fin (k + 1), (finRot1 k x).val = if x.val = k then 0 else x.val + 1 := finRot1_val
  by_cases hij : i = j
  · subst hij
    have hcov1 := (krewerasBlocksCore_spec (rotCactus k T)).2.2.2.1 (finRot1 k i)
    have hcov2 := (krewerasBlocksCore_spec T).2.2.2.1 i
    constructor
    · intro _; obtain ⟨B, hB, hiB⟩ := hcov2; exact ⟨B, hB, hiB, hiB⟩
    · intro _; obtain ⟨B, hB, hiB⟩ := hcov1; exact ⟨B, hB, hiB, hiB⟩
  · wlog hlt : i < j generalizing i j
    · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
      simpa only [and_comm] using this j i (Ne.symm hij) hgt
    have hlt_v : i.val < j.val := hlt
    have hi_ne : i.val ≠ k := by have := j.isLt; omega
    have hri : (finRot1 k i).val = i.val + 1 := by rw [hval, if_neg hi_ne]
    rw [kreweras_same_iff_no_straddle T i j hlt]
    by_cases hjk : j.val = k
    · -- `finRot1 k j = 0 < finRot1 k i = i + 1`!
      have hrj : (finRot1 k j).val = 0 := by rw [hval, if_pos hjk]
      have hlt_rot : finRot1 k j < finRot1 k i := by change (finRot1 k j).val < (finRot1 k i).val; omega
      have hcomm : (∃ B ∈ krewerasBlocks (rotCactus k T), finRot1 k i ∈ B ∧ finRot1 k j ∈ B) ↔
          (∃ B ∈ krewerasBlocks (rotCactus k T), finRot1 k j ∈ B ∧ finRot1 k i ∈ B) := by
        simp only [and_comm]
      rw [hcomm, kreweras_same_iff_no_straddle (rotCactus k T) (finRot1 k j) (finRot1 k i) hlt_rot]
      change (∀ A ∈ cactusBlockSet (rotCactusFun T), _) ↔ _
      rw [cactusBlockSet_rotCactusFun]
      simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine forall₂_congr fun A _ => ?_
      -- Notice: `[0, i + 1)` under `finRot1` corresponds to `{k} ∪ [0, i)` = complementary arc of `[i, k)`!
      constructor
      · intro h
        rcases h with h1 | h2
        · right; intro y hy
          have hy' := h1 y hy
          have h1v : (finRot1 k y).val < i.val + 1 := by rw [← hri]; exact hy'.2
          rw [hval] at h1v; split_ifs at h1v with hyk
          · right; exact le_of_eq (by omega)
          · left; change y.val < i.val; omega
        · left; intro y hy
          have hy' := h2 y hy
          rcases hy' with hlt0 | hge1
          · exfalso; have : (finRot1 k y).val < 0 := by rw [← hrj]; exact hlt0
            exact Nat.not_lt_zero _ this
          · have hgv : i.val + 1 ≤ (finRot1 k y).val := by rw [← hri]; exact hge1
            rw [hval] at hgv; split_ifs at hgv with hyk
            · omega
            · exact ⟨by change i.val ≤ y.val; omega, by change y.val < j.val; have := y.isLt; omega⟩
      · intro h
        rcases h with h1 | h2
        · right; intro y hy
          right; have hy1 := h1 y hy
          have hyk : y.val ≠ k := by have : y.val < j.val := hy1.2; omega
          change (finRot1 k i).val ≤ (finRot1 k y).val; rw [hri, hval, if_neg hyk]
          have : i.val ≤ y.val := hy1.1; omega
        · left; intro y hy
          refine ⟨by change (finRot1 k j).val ≤ _; omega, ?_⟩
          change (finRot1 k y).val < (finRot1 k i).val; rw [hri, hval]
          rcases h2 y hy with hlt1 | hge1
          · have hyk : y.val ≠ k := by have : y.val < i.val := hlt1; omega
            rw [if_neg hyk]; have : y.val < i.val := hlt1; omega
          · have hyk : y.val = k := by have := y.isLt; have : j.val ≤ y.val := hge1; omega
            rw [if_pos hyk]; omega
    · -- `j.val < k`, so `finRot1 k i = i + 1 < finRot1 k j = j + 1`!
      have hrj : (finRot1 k j).val = j.val + 1 := by rw [hval, if_neg hjk]
      have hlt_rot : finRot1 k i < finRot1 k j := by change (finRot1 k i).val < (finRot1 k j).val; omega
      rw [kreweras_same_iff_no_straddle (rotCactus k T) (finRot1 k i) (finRot1 k j) hlt_rot]
      change (∀ A ∈ cactusBlockSet (rotCactusFun T), _) ↔ _
      rw [cactusBlockSet_rotCactusFun]
      simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine forall₂_congr fun A _ => ?_
      constructor
      · intro h
        rcases h with h1 | h2
        · left; intro y hy
          have hy' := h1 y hy
          have hv1 : i.val + 1 ≤ (finRot1 k y).val := by rw [← hri]; exact hy'.1
          have hv2 : (finRot1 k y).val < j.val + 1 := by rw [← hrj]; exact hy'.2
          rw [hval] at hv1 hv2; split_ifs at hv1 hv2 with hyk
          · omega
          · exact ⟨by change i.val ≤ y.val; omega, by change y.val < j.val; omega⟩
        · right; intro y hy
          have hy' := h2 y hy
          rcases hy' with hlt1 | hge1
          · have hv : (finRot1 k y).val < i.val + 1 := by rw [← hri]; exact hlt1
            rw [hval] at hv; split_ifs at hv with hyk
            · right; change j.val ≤ y.val; have := j.isLt; omega
            · left; change y.val < i.val; omega
          · have hv : j.val + 1 ≤ (finRot1 k y).val := by rw [← hrj]; exact hge1
            rw [hval] at hv; split_ifs at hv with hyk
            · omega
            · right; change j.val ≤ y.val; omega
      · intro h
        rcases h with h1 | h2
        · left; intro y hy
          have hy1 := h1 y hy
          have hyk : y.val ≠ k := by have : y.val < j.val := hy1.2; omega
          refine ⟨by change (finRot1 k i).val ≤ (finRot1 k y).val; rw [hri, hval, if_neg hyk]; have : i.val ≤ y.val := hy1.1; omega,
            by change (finRot1 k y).val < (finRot1 k j).val; rw [hrj, hval, if_neg hyk]; have : y.val < j.val := hy1.2; omega⟩
        · right; intro y hy
          rcases h2 y hy with hlt1 | hge1
          · left; have hyk : y.val ≠ k := by have : y.val < i.val := hlt1; omega
            change (finRot1 k y).val < (finRot1 k i).val; rw [hri, hval, if_neg hyk]; have : y.val < i.val := hlt1; omega
          · by_cases hyk : y.val = k
            · left; change (finRot1 k y).val < (finRot1 k i).val; rw [hri, hval, if_pos hyk]; omega
            · right; change (finRot1 k j).val ≤ (finRot1 k y).val; rw [hrj, hval, if_neg hyk]; have : j.val ≤ y.val := hge1; omega

/-- **Exact Kreweras-Block Product Equivariance Under `rotCactus`:**
for ANY weight table `p : C → ℝ` and tuple `xs : Fin (k + 1) → C`,
`((krewerasBlocks (rotCactus k T)).map (krewerasBlockWeight p xs)).prod = ((krewerasBlocks T).map (krewerasBlockWeight p (xs ∘ finRot1 k))).prod`! -/
theorem krewerasWeight_prod_rotCactus {k : ℕ} {C : Type*} [DecidableEq C] (p : C → ℝ)
    (T : RootedCactus (k + 1)) (xs : Fin (k + 1) → C) :
    ((krewerasBlocks (rotCactus k T)).map fun B => krewerasBlockWeight p xs B).prod =
      ((krewerasBlocks T).map fun B => krewerasBlockWeight p (fun i => xs (finRot1 k i)) B).prod := by
  -- Show `(krewerasBlocks (rotCactus k T)).toFinset = (krewerasBlocks T).toFinset.image (Finset.image (finRot1 k))`!
  have hspec1 := krewerasBlocksCore_spec (rotCactus k T)
  have hspec2 := krewerasBlocksCore_spec T
  have hne1 : ∀ B ∈ krewerasBlocks (rotCactus k T), B.Nonempty := fun B hB => by
    rcases List.mem_append.mp hB with hc | hr
    · exact hspec1.1 B hc
    · rw [List.mem_singleton.mp hr]; exact ⟨0, zero_mem_rightSpineSet' _⟩
  have hne2 : ∀ B ∈ krewerasBlocks T, B.Nonempty := fun B hB => by
    rcases List.mem_append.mp hB with hc | hr
    · exact hspec2.1 B hc
    · rw [List.mem_singleton.mp hr]; exact ⟨0, zero_mem_rightSpineSet' _⟩
  have hnd1 : (krewerasBlocks (rotCactus k T)).Nodup :=
    hspec1.2.2.1.imp_of_mem fun {A B} hA _ hdj hEq => by
      subst hEq; obtain ⟨x, hx⟩ := hne1 A hA; exact Finset.disjoint_left.mp hdj hx hx
  have hnd2 : (krewerasBlocks T).Nodup :=
    hspec2.2.2.1.imp_of_mem fun {A B} hA _ hdj hEq => by
      subst hEq; obtain ⟨x, hx⟩ := hne2 A hA; exact Finset.disjoint_left.mp hdj hx hx
  have hfin_eq : (krewerasBlocks (rotCactus k T)).toFinset =
      (krewerasBlocks T).toFinset.image (Finset.image (finRot1 k)) := by
    ext B
    simp only [List.mem_toFinset, Finset.mem_image]
    constructor
    · intro hB
      obtain ⟨y, hy⟩ := hne1 B hB
      let x := (finRot1 k).symm y
      obtain ⟨B₀, hB₀, hxB₀⟩ := hspec2.2.2.2.1 x
      refine ⟨B₀, hB₀, ?_⟩
      ext z
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hsame := (kreweras_same_rotCactus_iff T x w).mpr ⟨B₀, hB₀, hxB₀, hw⟩
        obtain ⟨B', hB', h1, h2⟩ := hsame
        have hy' : y ∈ B' := by simpa [x] using h1
        have hBeq : B' = B := by
          by_contra hne
          exact Finset.disjoint_left.mp (pairwise_disjoint_of_mem_ne hspec1.2.2.1 hB' hB hne) hy' hy
        exact hBeq ▸ h2
      · intro hz
        let w := (finRot1 k).symm z
        have hsame := (kreweras_same_rotCactus_iff T x w).mp ⟨B, hB, by simpa [x] using hy, by simpa [w] using hz⟩
        obtain ⟨B', hB', h1, h2⟩ := hsame
        have hBeq : B' = B₀ := by
          by_contra hne
          exact Finset.disjoint_left.mp (pairwise_disjoint_of_mem_ne hspec2.2.2.1 hB' hB₀ hne) h1 hxB₀
        exact ⟨w, hBeq ▸ h2, (finRot1 k).apply_symm_apply z⟩
    · rintro ⟨B₀, hB₀, rfl⟩
      obtain ⟨x, hx⟩ := hne2 B₀ hB₀
      obtain ⟨B, hB, hyB⟩ := hspec1.2.2.2.1 (finRot1 k x)
      have hBeq : B = B₀.image (finRot1 k) := by
        ext z
        simp only [Finset.mem_image]
        constructor
        · intro hz
          let w := (finRot1 k).symm z
          have hsame := (kreweras_same_rotCactus_iff T x w).mp ⟨B, hB, hyB, by simpa [w] using hz⟩
          obtain ⟨B', hB', h1, h2⟩ := hsame
          have hB'eq : B' = B₀ := by
            by_contra hne
            exact Finset.disjoint_left.mp (pairwise_disjoint_of_mem_ne hspec2.2.2.1 hB' hB₀ hne) h1 hx
          exact ⟨w, hB'eq ▸ h2, (finRot1 k).apply_symm_apply z⟩
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨B', hB', h1, h2⟩ := (kreweras_same_rotCactus_iff T x w).mpr ⟨B₀, hB₀, hx, hw⟩
          have hB'eq : B' = B := by
            by_contra hne
            exact Finset.disjoint_left.mp (pairwise_disjoint_of_mem_ne hspec1.2.2.1 hB' hB hne) h1 hyB
          exact hB'eq ▸ h2
      exact hBeq ▸ hB
  rw [← List.prod_toFinset _ hnd1, ← List.prod_toFinset _ hnd2, hfin_eq,
    Finset.prod_image (fun A _ B _ h => Finset.image_injective (finRot1 k).injective h)]
  refine Finset.prod_congr rfl fun B hB => ?_
  obtain ⟨x, hx⟩ := hne2 B (List.mem_toFinset.mp hB)
  rw [krewerasBlockWeight_const_eq p xs (finRot1 k x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩),
    krewerasBlockWeight_const_eq p (fun i => xs (finRot1 k i)) x hx]
  have hiff : (∀ z ∈ B.image (finRot1 k), xs z = xs (finRot1 k x)) ↔
      ∀ i ∈ B, xs (finRot1 k i) = xs (finRot1 k x) := by
    simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  simp [hiff]

private theorem normCumulantArray_finRot_of_cyclic_step {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a])) :
    ∀ (k : ℕ) (αs : Fin (k + 1) → Fin J₀),
      normCumulantArray J₀ m (k + 1) (fun i => αs (finRot1 k i)) =
        normCumulantArray J₀ m (k + 1) αs := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro αs
    -- Use `rescaledGeodesicMean_eq_condNCMoment` on pure-old word `w = List.ofFn (fun i => WordFactor.old (αs i))` (`J = 1`, `n₀ = 1`)!
    have hword_sum : ∀ (βs : Fin (k + 1) → Fin J₀),
        coarseCondMoment J₀ m (List.ofFn βs) =
          ∑ T : RootedCactus (k + 1),
            ((J₀ : ℂ) ^ (cumulantDegSum T))⁻¹ *
            cumulantProd J₀ m T βs *
            ((krewerasBlocks T).map fun B =>
              if ∀ i ∈ B, ∀ j ∈ B, βs i = βs j then (1 : ℂ) else 0).prod := by
      intro βs
      let nCell : Fin J₀ × Fin 1 → ℝ := fun _ => 1
      let w : List (WordFactor J₀ 1) := List.ofFn fun i => WordFactor.old (βs i)
      have hlen : w.length = k + 1 := List.length_ofFn
      have hne : w ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      have hsplit : splitFirstJoint w = none := by
        have hno : ∀ x ∈ w, ∀ u, x ≠ WordFactor.joint u := fun x hx u => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; simp
        cases hsp : splitFirstJoint w with
        | none => rfl
        | some p =>
          obtain ⟨a, u, b⟩ := p
          have hmem : WordFactor.joint u ∈ w := by
            have := splitFirstJoint_some hsp; rw [this]; simp
          exact (hno _ hmem u rfl).elim
      have hres_eq : condNCMoment J₀ 1 nCell m w = coarseCondMoment J₀ m (List.ofFn βs) := by
        rw [condNCMoment_allOld hJ₀ 1 nCell m hne hsplit]
        congr 1; simp only [w, List.map_ofFn]; congr 1
      rw [← hres_eq]
      unfold condNCMoment
      let e : RootedCactus (k + 1) ≃ RootedCactus w.length := Equiv.cast (congrArg RootedCactus hlen.symm)
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hcast_val : condNCCactusVal J₀ 1 nCell m (e T) (fun i => w.get i) =
          condNCCactusVal J₀ 1 nCell m T (fun i => WordFactor.old (βs i)) := by
        have hgen : ∀ {a b : ℕ} (hab : a = b) (S : RootedCactus a)
            (f : Fin b → WordFactor J₀ 1) (g : Fin a → WordFactor J₀ 1),
            (∀ i : Fin a, g i = f (i.cast hab)) →
            condNCCactusVal J₀ 1 nCell m (Equiv.cast (congrArg RootedCactus hab) S) f =
            condNCCactusVal J₀ 1 nCell m S g := by
          intro a b hab S f g hfg; subst hab; congr 1; funext i; exact (hfg i).symm
        exact hgen hlen.symm T _ _ fun i => by
          dsimp only [w]; simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast]
      rw [hcast_val]
      unfold condNCCactusVal
      rw [condNCCactusValAux_eq_core_mul_weight, FactorProd.one_mul,
        (krewerasBlocksCore_spec T).2.2.2.2 J₀ 1 hJ₀ 1 nCell m (fun i => WordFactor.old (βs i))]
      have hprod_old : ∀ (B : Finset (Fin (k + 1))), B.Nonempty →
          FactorProd.weight 1 nCell (blockFactorProd (fun i => WordFactor.old (βs i)) B) =
          if ∀ i ∈ B, ∀ j ∈ B, βs i = βs j then (1 : ℂ) else 0 := by
        intro B hB
        unfold blockFactorProd
        have hfold : ∀ (L : List (Fin (k + 1))) (acc : FactorProd J₀ 1),
            FactorProd.weight 1 nCell (L.foldl (fun a i => FactorProd.mul a (.elem (.old (βs i)))) acc) =
            match acc with
            | .zero => 0
            | .one => match L with
              | [] => 1
              | i₀ :: rest => if ∀ j ∈ rest, βs j = βs i₀ then 1 else 0
            | .elem (.old α) => if ∀ j ∈ L, βs j = α then 1 else 0
            | .elem (.joint u) => if ∀ j ∈ L, βs j = u.1 then ((nCell u / (1 : ℝ) : ℝ) : ℂ) else 0 := by
          intro L
          induction L with
          | nil => intro acc; cases acc with
            | zero => rfl
            | one => rfl
            | elem f => cases f <;> simp [FactorProd.weight]
          | cons i₀ rest ihL =>
            intro acc
            simp only [List.foldl_cons]
            cases acc with
            | zero =>
              change FactorProd.weight 1 nCell (rest.foldl _ .zero) = 0
              rw [ihL]
            | one =>
              simp only [FactorProd.one_mul, ihL]
            | elem f =>
              cases f with
              | old α =>
                change FactorProd.weight 1 nCell (rest.foldl _ (mulWordFactor (.old α) (.old (βs i₀)))) = _
                dsimp only [mulWordFactor]
                by_cases hα : α = βs i₀
                · subst hα; rw [if_pos rfl, ihL]; simp
                · rw [if_neg hα, ihL]; simp [Ne.symm hα]
              | joint u =>
                change FactorProd.weight 1 nCell (rest.foldl _ (mulWordFactor (.joint u) (.old (βs i₀)))) = _
                dsimp only [mulWordFactor]
                by_cases hα : u.1 = βs i₀
                · rw [if_pos hα, ihL]; simp [hα.symm]
                · rw [if_neg hα, ihL]; simp [Ne.symm hα]
        rw [hfold B.toList .one]
        cases hL : B.toList with
        | nil =>
          obtain ⟨i₀, hi₀⟩ := hB
          exact (List.not_mem_nil (hL ▸ Finset.mem_toList.mpr hi₀)).elim
        | cons i₀ rest =>
          have hi₀ : i₀ ∈ B := Finset.mem_toList.mp (hL ▸ List.mem_cons_self)
          have hiff : (∀ j ∈ rest, βs j = βs i₀) ↔ (∀ i ∈ B, ∀ j ∈ B, βs i = βs j) := by
            constructor
            · intro h a ha b hb
              have ha' : a = i₀ ∨ a ∈ rest := List.mem_cons.mp (hL ▸ Finset.mem_toList.mpr ha)
              have hb' : b = i₀ ∨ b ∈ rest := List.mem_cons.mp (hL ▸ Finset.mem_toList.mpr hb)
              rcases ha' with rfl | ha' <;> rcases hb' with rfl | hb'
              · rfl
              · exact (h b hb').symm
              · exact h a ha'
              · exact (h a ha').trans (h b hb').symm
            · intro h j hj; exact h j (Finset.mem_toList.mp (hL ▸ List.mem_cons_of_mem i₀ hj)) i₀ hi₀
          simp [hiff]
      have hrs_eq : rightSpineProd T (fun i => (WordFactor.old (βs i) : WordFactor J₀ 1)) =
          blockFactorProd (fun i => (WordFactor.old (βs i) : WordFactor J₀ 1)) (rightSpineSet T) :=
        (blockFactorProd_rightSpineSet T (fun i => (WordFactor.old (βs i) : WordFactor J₀ 1))).symm
      have hrs_ne : (rightSpineSet T).Nonempty := ⟨0, zero_mem_rightSpineSet' _⟩
      rw [hrs_eq, hprod_old (rightSpineSet T) hrs_ne]
      have hcore_eq : ((krewerasBlocksCore T).map fun B =>
            FactorProd.weight 1 nCell (blockFactorProd (fun i => WordFactor.old (βs i)) B)).prod =
          ((krewerasBlocksCore T).map fun B =>
            if ∀ i ∈ B, ∀ j ∈ B, βs i = βs j then (1 : ℂ) else 0).prod := by
        congr 1; refine List.map_congr_left fun B hB => hprod_old B ((krewerasBlocksCore_spec T).1 B hB)
      rw [hcore_eq]
      simp only [krewerasBlocks, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        WordFactor.oldLabel]
      ring
    -- Also show `cumulantDegSum T = ∑ A ∈ cactusBlockSet T, (A.card - 1)` and `cumulantProd J₀ m T βs` matches `cactusBlockSet`!
    have hdeg_eq : ∀ {r : ℕ} (T : RootedCactus r),
        cumulantDegSum T = ∑ A ∈ cactusBlockSet T, (A.card - 1) := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ihr =>
        intro T
        cases T with
        | empty => simp [cumulantDegSum, cactusBlockSet]
        | @node r' V h0 ch =>
          simp only [cumulantDegSum, cactusBlockSet]
          have hV_not : V ∉ Finset.univ.biUnion (fun s : Fin V.card =>
              if 0 < gapLen V s then (cactusBlockSet (ch s)).image (Finset.image (gapEmbed V s)) else ∅) := by
            intro hmem; obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hmem
            split_ifs at hs with hpos
            · obtain ⟨A', hA', heq⟩ := Finset.mem_image.mp hs
              obtain ⟨i, hi⟩ := (cactusBlockSet_valid (ch s)).1 A' hA'
              exact gapEmbed_not_mem_V' V s i (Finset.mem_of_subset heq.le (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
            · simp at hs
          rw [Finset.sum_insert hV_not]; congr 1
          have hdisj : ((Finset.univ : Finset (Fin V.card)) : Set (Fin V.card)).PairwiseDisjoint (fun s =>
              if 0 < gapLen V s then (cactusBlockSet (ch s)).image (Finset.image (gapEmbed V s)) else ∅) := by
            intro s₁ _ s₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro A h1 h2
            split_ifs at h1 with hp1
            · split_ifs at h2 with hp2
              · obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h1
                obtain ⟨A₂, hA₂, heq⟩ := Finset.mem_image.mp h2
                obtain ⟨i₁, hi₁⟩ := (cactusBlockSet_valid (ch s₁)).1 A₁ hA₁
                obtain ⟨i₂, _, hi_eq⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_image.mpr ⟨i₁, hi₁, rfl⟩)
                exact gapEmbed_disjoint' V hne i₁ i₂ hi_eq.symm
              · simp at h2
            · simp at h1
          rw [Finset.sum_biUnion (by simpa using hdisj)]
          refine Finset.sum_congr rfl fun s _ => ?_
          split_ifs with hpos
          · rw [Finset.sum_image (fun A₁ _ A₂ _ h => Finset.image_injective (gapEmbed_injective V s) h),
              ihr (gapLen V s) (gapLen_lt V s) (ch s)]
            refine Finset.sum_congr rfl fun A _ => by rw [Finset.card_image_of_injective A (gapEmbed_injective V s)]
          · simp
    have hcum_eq : ∀ {r : ℕ} (T : RootedCactus r) (βs : Fin r → Fin J₀),
        cumulantProd J₀ m T βs = ∏ A ∈ cactusBlockSet T, normCumulantArray J₀ m A.card (outerBlockLabels A βs) := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ihr =>
        intro T βs
        cases T with
        | empty => simp [cumulantProd, cactusBlockSet]
        | @node r' V h0 ch =>
          simp only [cumulantProd, cactusBlockSet]
          have hV_not : V ∉ Finset.univ.biUnion (fun s : Fin V.card =>
              if 0 < gapLen V s then (cactusBlockSet (ch s)).image (Finset.image (gapEmbed V s)) else ∅) := by
            intro hmem; obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hmem
            split_ifs at hs with hpos
            · obtain ⟨A', hA', heq⟩ := Finset.mem_image.mp hs
              obtain ⟨i, hi⟩ := (cactusBlockSet_valid (ch s)).1 A' hA'
              exact gapEmbed_not_mem_V' V s i (Finset.mem_of_subset heq.le (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
            · simp at hs
          rw [Finset.prod_insert hV_not]; congr 1
          have hdisj : ((Finset.univ : Finset (Fin V.card)) : Set (Fin V.card)).PairwiseDisjoint (fun s =>
              if 0 < gapLen V s then (cactusBlockSet (ch s)).image (Finset.image (gapEmbed V s)) else ∅) := by
            intro s₁ _ s₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro A h1 h2
            split_ifs at h1 with hp1
            · split_ifs at h2 with hp2
              · obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h1
                obtain ⟨A₂, hA₂, heq⟩ := Finset.mem_image.mp h2
                obtain ⟨i₁, hi₁⟩ := (cactusBlockSet_valid (ch s₁)).1 A₁ hA₁
                obtain ⟨i₂, _, hi_eq⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_image.mpr ⟨i₁, hi₁, rfl⟩)
                exact gapEmbed_disjoint' V hne i₁ i₂ hi_eq.symm
              · simp at h2
            · simp at h1
          rw [Finset.prod_biUnion (by simpa using hdisj)]
          refine Finset.prod_congr rfl fun s _ => ?_
          split_ifs with hpos
          · rw [Finset.prod_image (fun A₁ _ A₂ _ h => Finset.image_injective (gapEmbed_injective V s) h),
              ihr (gapLen V s) (gapLen_lt V s) (ch s)]
            refine Finset.prod_congr rfl fun A _ =>
              (outerBlockLabels_image_strictMono (gapEmbed V s) (gapEmbed_strictMono V s) A βs).symm
          · simp
    -- Step 1: Cyclic invariance of `coarseCondMoment J₀ m (List.ofFn αs)`!
    have hmom_cyc : coarseCondMoment J₀ m (List.ofFn (fun i => αs (finRot1 k i))) =
        coarseCondMoment J₀ m (List.ofFn αs) := by
      unfold coarseCondMoment
      congr 1
      cases k with
      | zero =>
        apply congrArg m; apply congrArg List.ofFn; funext i; exact congrArg αs (Fin.ext (by omega))
      | succ k' =>
        have hlist : List.ofFn (fun i : Fin (k' + 2) => αs (finRot1 (k' + 1) i)) =
            (List.ofFn fun j : Fin (k' + 1) => αs j.succ) ++ [αs 0] := by
          refine List.ext_getElem (by simp) fun n hn1 hn2 => ?_
          rw [List.getElem_ofFn]
          by_cases hlt : n < k' + 1
          · rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
            congr 1; apply Fin.ext
            change ((⟨n, by omega⟩ : Fin (k' + 2)) + 1).val = n + 1
            have h1 : (1 : Fin (k' + 2)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < k' + 2)
            rw [Fin.val_add, h1]; exact Nat.mod_eq_of_lt (by omega : n + 1 < k' + 2)
          · have hneq : n = k' + 1 := by simp at hn1; omega
            subst hneq
            rw [List.getElem_append_right (by simp)]
            simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
            congr 1; apply Fin.ext
            change ((⟨k' + 1, by omega⟩ : Fin (k' + 2)) + 1).val = 0
            have h1 : (1 : Fin (k' + 2)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < k' + 2)
            rw [Fin.val_add, h1, Nat.mod_self]
        rw [hlist, List.ofFn_succ (f := αs), hm_cyc]
    -- Step 2: Distinguish the unique full-block cactus `Tfull` (`cactusBlockSet Tfull = {Finset.univ}`)!
    have hord_univ : ∀ r : Fin (Finset.univ : Finset (Fin (k + 1))).card,
        outerIdx (Finset.univ : Finset (Fin (k + 1))) r = r.cast (Finset.card_fin (k + 1)) := by
      intro r
      have hc := Finset.card_fin (k + 1)
      have hemb : ⇑((Finset.univ : Finset (Fin (k + 1))).orderEmbOfFin hc) = id :=
        (Finset.orderEmbOfFin_unique hc (fun _ => Finset.mem_univ _) strictMono_id).symm
      have hcast_emb : (Finset.univ : Finset (Fin (k + 1))).orderEmbOfFin rfl r =
          (Finset.univ : Finset (Fin (k + 1))).orderEmbOfFin hc (r.cast hc) := by
        have hce : ∀ {m n : ℕ} (hm : (Finset.univ : Finset (Fin (k + 1))).card = m)
            (hn : (Finset.univ : Finset (Fin (k + 1))).card = n) (hmn : m = n) (x : Fin m),
            (Finset.univ : Finset (Fin (k + 1))).orderEmbOfFin hm x =
            (Finset.univ : Finset (Fin (k + 1))).orderEmbOfFin hn (x.cast hmn) := by
          intro m n hm hn hmn x; subst hmn; rfl
        exact hce rfl hc hc r
      rw [outerIdx_eq_orderEmbOfFin, hcast_emb, hemb]; rfl
    have hgap0_univ : ∀ s : Fin (Finset.univ : Finset (Fin (k + 1))).card,
        gapLen (Finset.univ : Finset (Fin (k + 1))) s = 0 := by
      intro s
      unfold gapLen gapStart gapEnd
      split_ifs with hs1
      · rw [hord_univ ⟨s.val + 1, hs1⟩, hord_univ s]; simp
      · rw [hord_univ s]
        have hcard : (Finset.univ : Finset (Fin (k + 1))).card = k + 1 := Finset.card_fin (k + 1)
        have hsc : s.val < k + 1 := lt_of_lt_of_eq s.isLt hcard
        have hs1' : ¬ s.val + 1 < k + 1 := fun h => hs1 (lt_of_lt_of_eq h hcard.symm)
        change (k + 1) - (s.val + 1) = 0; omega
    let Tfull : RootedCactus (k + 1) :=
      RootedCactus.node Finset.univ (Finset.mem_univ _) fun s =>
        RootedCactus.empty.cast (hgap0_univ s).symm
    have hTfull_blk : cactusBlockSet Tfull = {Finset.univ} := by
      ext A; simp only [Tfull, cactusBlockSet, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_biUnion, Finset.mem_univ, true_and, or_iff_left_iff_imp]
      rintro ⟨s, hs⟩
      split_ifs at hs with hpos
      · exact (Nat.ne_of_gt hpos (hgap0_univ s)).elim
      · simp at hs
    have hTfull_rot : rotCactus k Tfull = Tfull := by
      apply (cactusToNCP (k + 1)).injective
      apply NoncrossingPartition.ext
      change cactusBlockSet (rotCactusFun Tfull) = cactusBlockSet Tfull
      rw [cactusBlockSet_rotCactusFun, hTfull_blk, Finset.image_singleton]
      congr 1; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨(finRot1 k).symm x, (finRot1 k).apply_symm_apply x⟩
    have hTfull_val : ∀ (βs : Fin (k + 1) → Fin J₀),
        ((J₀ : ℂ) ^ (cumulantDegSum Tfull))⁻¹ * cumulantProd J₀ m Tfull βs *
          ((krewerasBlocks Tfull).map fun B => if ∀ i ∈ B, ∀ j ∈ B, βs i = βs j then (1 : ℂ) else 0).prod =
        ((J₀ : ℂ) ^ k)⁻¹ * normCumulantArray J₀ m (k + 1) βs := by
      intro βs
      rw [hdeg_eq Tfull, hcum_eq Tfull, hTfull_blk, Finset.sum_singleton, Finset.prod_singleton]
      rw [show (Finset.univ : Finset (Fin (k + 1))).card - 1 = k by rw [Finset.card_fin]; omega]
      have houter : normCumulantArray J₀ m (Finset.univ : Finset (Fin (k + 1))).card
            (outerBlockLabels (Finset.univ : Finset (Fin (k + 1))) βs) =
          normCumulantArray J₀ m (k + 1) βs := by
        have hc := Finset.card_fin (k + 1)
        have hgen : ∀ {a b : ℕ} (hab : a = b) (u : Fin a → Fin J₀) (v : Fin b → Fin J₀),
            (∀ i : Fin a, u i = v (i.cast hab)) → normCumulantArray J₀ m a u = normCumulantArray J₀ m b v := by
          intro a b hab u v huv; subst hab; congr 1; funext i; exact huv i
        refine hgen hc _ _ fun i => ?_
        unfold outerBlockLabels; rw [hord_univ i]
      rw [houter]
      -- Every Kreweras block of `Tfull` is a singleton, so its indicator is `1`!
      have hsing : ∀ B ∈ krewerasBlocks Tfull, ∀ i ∈ B, ∀ j ∈ B, βs i = βs j := by
        intro B hB i hi j hj
        by_contra hne
        have hij : i ≠ j := fun h => hne (congrArg βs h)
        wlog hlt : i < j generalizing i j
        · exact this j hj i hi (Ne.symm hne) (Ne.symm hij) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij))
        have hnostr := (kreweras_same_iff_no_straddle Tfull i j hlt).mp ⟨B, hB, hi, hj⟩
        rcases hnostr Finset.univ (hTfull_blk ▸ Finset.mem_singleton_self _) with h1 | h2
        · exact lt_irrefl j (h1 j (Finset.mem_univ _)).2
        · rcases h2 i (Finset.mem_univ _) with hlt1 | hge1
          · exact lt_irrefl i hlt1
          · exact not_lt_of_ge hge1 hlt
      have hprod1 : ((krewerasBlocks Tfull).map fun B =>
            if ∀ i ∈ B, ∀ j ∈ B, βs i = βs j then (1 : ℂ) else 0).prod = 1 := by
        rw [List.prod_eq_one]
        intro x hx; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx; exact if_pos (hsing B hB)
      rw [hprod1, mul_one]
    -- Step 3: For every `T ≠ Tfull`, every block `A ∈ cactusBlockSet T` has `A.card < k + 1`, so by IH its rotated cumulant matches!
    have hproper_eq : ∀ (T : RootedCactus (k + 1)), T ≠ Tfull →
        ((J₀ : ℂ) ^ (cumulantDegSum (rotCactus k T)))⁻¹ * cumulantProd J₀ m (rotCactus k T) αs *
          ((krewerasBlocks (rotCactus k T)).map fun B =>
            if ∀ i ∈ B, ∀ j ∈ B, αs i = αs j then (1 : ℂ) else 0).prod =
        ((J₀ : ℂ) ^ (cumulantDegSum T))⁻¹ * cumulantProd J₀ m T (fun i => αs (finRot1 k i)) *
          ((krewerasBlocks T).map fun B =>
            if ∀ i ∈ B, ∀ j ∈ B, αs (finRot1 k i) = αs (finRot1 k j) then (1 : ℂ) else 0).prod := by
      intro T hTne
      have hdeg_rot : cumulantDegSum (rotCactus k T) = cumulantDegSum T := by
        rw [hdeg_eq, hdeg_eq]; change ∑ A ∈ cactusBlockSet (rotCactusFun T), _ = _
        rw [cactusBlockSet_rotCactusFun,
          Finset.sum_image (fun A₁ _ A₂ _ h => Finset.image_injective (finRot1 k).injective h)]
        refine Finset.sum_congr rfl fun A _ => by rw [Finset.card_image_of_injective A (finRot1 k).injective]
      have hkrew_rot : ((krewerasBlocks (rotCactus k T)).map fun B =>
            if ∀ i ∈ B, ∀ j ∈ B, αs i = αs j then (1 : ℂ) else 0).prod =
          ((krewerasBlocks T).map fun B =>
            if ∀ i ∈ B, ∀ j ∈ B, αs (finRot1 k i) = αs (finRot1 k j) then (1 : ℂ) else 0).prod := by
        have h1 := krewerasWeight_prod_rotCactus (fun _ : Fin J₀ => (1 : ℝ)) T αs
        have hrew : ∀ (S : RootedCactus (k + 1)) (βs : Fin (k + 1) → Fin J₀),
            ((krewerasBlocks S).map fun B => krewerasBlockWeight (fun _ : Fin J₀ => (1 : ℝ)) βs B).prod =
            ((krewerasBlocks S).map fun B => if ∀ i ∈ B, ∀ j ∈ B, βs i = βs j then (1 : ℂ) else 0).prod := by
          intro S βs; congr 1; refine List.map_congr_left fun B hB => ?_
          have hne : B.Nonempty := by
            rcases List.mem_append.mp hB with hc | hr
            · exact (krewerasBlocksCore_spec S).1 B hc
            · rw [List.mem_singleton.mp hr]; exact ⟨0, zero_mem_rightSpineSet' _⟩
          unfold krewerasBlockWeight; rw [dif_pos hne]; simp
        rw [← hrew (rotCactus k T) αs, ← hrew T (fun i => αs (finRot1 k i))]
        exact h1
      have hcum_rot : cumulantProd J₀ m (rotCactus k T) αs = cumulantProd J₀ m T (fun i => αs (finRot1 k i)) := by
        rw [hcum_eq, hcum_eq]; change ∏ A ∈ cactusBlockSet (rotCactusFun T), _ = _
        rw [cactusBlockSet_rotCactusFun,
          Finset.prod_image (fun A₁ _ A₂ _ h => Finset.image_injective (finRot1 k).injective h)]
        refine Finset.prod_congr rfl fun A hA => ?_
        have hA_ne : A.Nonempty := (cactusBlockSet_valid T).1 A hA
        have hA_lt : A.card < k + 1 := by
          by_contra hge
          have hA_le : A.card ≤ k + 1 := (Finset.card_le_univ A).trans_eq (Finset.card_fin (k + 1))
          have hA_univ : A = Finset.univ := Finset.eq_univ_of_card A (by rw [Fintype.card_fin]; omega)
          have hblk_eq : cactusBlockSet T = {Finset.univ} := by
            ext B; simp only [Finset.mem_singleton]
            constructor
            · intro hB; by_contra hne
              obtain ⟨x, hx⟩ := (cactusBlockSet_valid T).1 B hB
              exact Finset.disjoint_left.mp ((cactusBlockSet_valid T).2.1 hB hA (by rw [hA_univ]; exact hne))
                hx (hA_univ ▸ Finset.mem_univ x)
            · rintro rfl; exact hA_univ ▸ hA
          exact hTne ((cactusToNCP (k + 1)).injective (NoncrossingPartition.ext (hblk_eq.trans hTfull_blk.symm)))
        -- Compare `outerBlockLabels (A.image (finRot1 k)) αs` with `outerBlockLabels A (αs ∘ finRot1 k)`:
        -- Either `k ∉ A` (then `finRot1 k` is strictly monotone on `A`, so they are equal!),
        -- OR `k ∈ A` (then `finRot1 k` maps `k ↦ 0`, putting the last element first = ONE inverse cyclic shift!).
        have hcardA : (A.image (finRot1 k)).card = A.card := Finset.card_image_of_injective A (finRot1 k).injective
        have hval : ∀ x : Fin (k + 1), (finRot1 k x).val = if x.val = k then 0 else x.val + 1 := by
          intro x; change (x + (1 : Fin (k + 1))).val = _
          by_cases hk0 : k = 0
          · subst hk0; have hx : x.val = 0 := Nat.lt_one_iff.mp x.isLt; simp [hx]
          · have h1 : (1 : Fin (k + 1)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < k + 1)
            rw [Fin.val_add, h1]; split_ifs with hxk
            · rw [hxk, Nat.mod_self]
            · exact Nat.mod_eq_of_lt (by have := x.isLt; omega)
        by_cases hkA : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈ A
        · -- `k ∈ A`: let `r + 1 = A.card` (`r < k`), then `outerBlockLabels A (αs ∘ finRot1 k)` is `finRot1 r` of `outerBlockLabels (A.image (finRot1 k)) αs`!
          obtain ⟨r, hcr⟩ : ∃ r, A.card = r + 1 := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hA_ne)
          have hr_lt : r < k := by omega
          have hc_img : (A.image (finRot1 k)).card = r + 1 := hcardA.trans hcr
          have hgen : ∀ {a b : ℕ} (hab : a = b) (u : Fin a → Fin J₀) (v : Fin b → Fin J₀),
              (∀ i : Fin a, u i = v (i.cast hab)) → normCumulantArray J₀ m a u = normCumulantArray J₀ m b v := by
            intro a b hab u v huv; subst hab; congr 1; funext i; exact huv i
          let g : Fin (r + 1) → Fin (k + 1) := fun j =>
            if hj : j.val = 0 then ⟨0, Nat.succ_pos k⟩
            else finRot1 k (outerIdx A ⟨j.val - 1, by omega⟩)
          have hg_mem : ∀ j : Fin (r + 1), g j ∈ A.image (finRot1 k) := fun j => by
            dsimp only [g]; split_ifs with hj
            · refine Finset.mem_image.mpr ⟨⟨k, Nat.lt_succ_self k⟩, hkA, Fin.ext ?_⟩
              rw [hval]; simp
            · exact Finset.mem_image.mpr ⟨outerIdx A ⟨j.val - 1, by omega⟩, outerIdx_mem A _, rfl⟩
          have hg_strict : StrictMono g := by
            intro i j hij
            have hi_lt : i.val < j.val := hij
            have hmaxA : outerIdx A ⟨r, by omega⟩ = ⟨k, Nat.lt_succ_self k⟩ := by
              have hle : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≤ outerIdx A ⟨r, by omega⟩ := by
                obtain ⟨idx, hidx⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin A rfl]; exact hkA)
                rw [← outerIdx_eq_orderEmbOfFin A] at hidx
                have hidx_le : idx ≤ ⟨r, by omega⟩ := by change idx.val ≤ r; have := idx.isLt; omega
                rw [← hidx]; exact (outerIdx_strictMono A).monotone hidx_le
              exact le_antisymm (Fin.le_last _) hle
            dsimp only [g]
            split_ifs with hi0 hj0
            · omega
            · have hj_ne : (outerIdx A ⟨j.val - 1, by omega⟩).val ≠ k := by
                intro heq
                have h1 : outerIdx A ⟨j.val - 1, by omega⟩ = outerIdx A ⟨r, by omega⟩ :=
                  (Fin.ext heq).trans hmaxA.symm
                have h2 := congrArg Fin.val ((outerIdx_strictMono A).injective h1)
                dsimp only at h2; have := j.isLt; omega
              change 0 < (finRot1 k (outerIdx A ⟨j.val - 1, by omega⟩)).val
              rw [hval, if_neg hj_ne]; omega
            · omega
            · have hi_ne : (outerIdx A ⟨i.val - 1, by omega⟩).val ≠ k := by
                intro heq
                have h1 : outerIdx A ⟨i.val - 1, by omega⟩ = outerIdx A ⟨r, by omega⟩ :=
                  (Fin.ext heq).trans hmaxA.symm
                have h2 := congrArg Fin.val ((outerIdx_strictMono A).injective h1)
                dsimp only at h2; have := j.isLt; omega
              have hj_ne : (outerIdx A ⟨j.val - 1, by omega⟩).val ≠ k := by
                intro heq
                have h1 : outerIdx A ⟨j.val - 1, by omega⟩ = outerIdx A ⟨r, by omega⟩ :=
                  (Fin.ext heq).trans hmaxA.symm
                have h2 := congrArg Fin.val ((outerIdx_strictMono A).injective h1)
                dsimp only at h2; have := j.isLt; omega
              change (finRot1 k (outerIdx A ⟨i.val - 1, by omega⟩)).val <
                  (finRot1 k (outerIdx A ⟨j.val - 1, by omega⟩)).val
              rw [hval, if_neg hi_ne, hval, if_neg hj_ne]
              have hsm : (outerIdx A ⟨i.val - 1, by omega⟩).val < (outerIdx A ⟨j.val - 1, by omega⟩).val :=
                outerIdx_strictMono A (show (⟨i.val - 1, by omega⟩ : Fin A.card) < ⟨j.val - 1, by omega⟩ by
                  change i.val - 1 < j.val - 1; omega)
              omega
          have hemb : ⇑((A.image (finRot1 k)).orderEmbOfFin hc_img) = g :=
            (Finset.orderEmbOfFin_unique hc_img hg_mem hg_strict).symm
          have hcast_emb : ∀ (j : Fin (A.image (finRot1 k)).card),
              (A.image (finRot1 k)).orderEmbOfFin rfl j = (A.image (finRot1 k)).orderEmbOfFin hc_img (j.cast hc_img) := by
            have hce : ∀ {m n : ℕ} (hm : (A.image (finRot1 k)).card = m) (hn : (A.image (finRot1 k)).card = n)
                (hmn : m = n) (x : Fin m),
                (A.image (finRot1 k)).orderEmbOfFin hm x = (A.image (finRot1 k)).orderEmbOfFin hn (x.cast hmn) := by
              intro m n hm hn hmn x; subst hmn; rfl
            exact fun j => hce rfl hc_img hc_img j
          have h1 : normCumulantArray J₀ m (A.image (finRot1 k)).card (outerBlockLabels (A.image (finRot1 k)) αs) =
              normCumulantArray J₀ m (r + 1) (fun j => αs (g j)) :=
            hgen hc_img _ _ fun j => by
              unfold outerBlockLabels; rw [outerIdx_eq_orderEmbOfFin, hcast_emb j, hemb]
          have h2 : normCumulantArray J₀ m A.card (outerBlockLabels A (fun i => αs (finRot1 k i))) =
              normCumulantArray J₀ m (r + 1) (fun j => αs (g (finRot1 r j))) := by
            refine hgen hcr _ _ fun j => ?_
            dsimp only [outerBlockLabels]; apply congrArg αs
            have hval_r : (finRot1 r (j.cast hcr)).val = if j.val = r then 0 else j.val + 1 := by
              change (j.cast hcr + (1 : Fin (r + 1))).val = _
              by_cases hr0 : r = 0
              · subst hr0; have hj : j.val = 0 := by have := j.isLt; omega
                simp [hj]
              · have h1' : (1 : Fin (r + 1)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < r + 1)
                rw [Fin.val_add, h1']; simp only [Fin.val_cast]
                split_ifs with hjr
                · rw [hjr, Nat.mod_self]
                · exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
            dsimp only [g]
            by_cases hjr : j.val = r
            · rw [dif_pos (by rw [hval_r, if_pos hjr])]
              have hmaxA : outerIdx A j = ⟨k, Nat.lt_succ_self k⟩ := by
                have hle : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≤ outerIdx A j := by
                  obtain ⟨idx, hidx⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin A rfl]; exact hkA)
                  rw [← outerIdx_eq_orderEmbOfFin A] at hidx
                  have hidx_le : idx ≤ j := by change idx.val ≤ j.val; have := idx.isLt; omega
                  rw [← hidx]; exact (outerIdx_strictMono A).monotone hidx_le
                exact le_antisymm (Fin.le_last _) hle
              rw [hmaxA]; exact Fin.ext (by rw [hval]; simp)
            · rw [dif_neg (by rw [hval_r, if_neg hjr]; omega)]
              apply congrArg (finRot1 k); apply congrArg (outerIdx A); apply Fin.ext
              simp only [hval_r, if_neg hjr]; omega
          rw [h1, h2]
          exact (ih r hr_lt (fun j => αs (g j))).symm
        · -- `k ∉ A`: `finRot1 k` is strictly monotone on `A`, so `outerBlockLabels` matches directly!
          have hgen : ∀ {a b : ℕ} (hab : a = b) (u : Fin a → Fin J₀) (v : Fin b → Fin J₀),
              (∀ i : Fin a, u i = v (i.cast hab)) → normCumulantArray J₀ m a u = normCumulantArray J₀ m b v := by
            intro a b hab u v huv; subst hab; congr 1; funext i; exact huv i
          let g : Fin A.card → Fin (k + 1) := fun j => finRot1 k (outerIdx A j)
          have hg_strict : StrictMono g := by
            intro i j hij
            have hi_ne : (outerIdx A i).val ≠ k := fun h =>
              hkA (by rw [show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = outerIdx A i from Fin.ext h.symm]; exact outerIdx_mem A i)
            have hj_ne : (outerIdx A j).val ≠ k := fun h =>
              hkA (by rw [show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = outerIdx A j from Fin.ext h.symm]; exact outerIdx_mem A j)
            change (finRot1 k (outerIdx A i)).val < (finRot1 k (outerIdx A j)).val
            rw [hval, if_neg hi_ne, hval, if_neg hj_ne]
            have : (outerIdx A i).val < (outerIdx A j).val := outerIdx_strictMono A hij; omega
          have hemb : ⇑((A.image (finRot1 k)).orderEmbOfFin hcardA) = g :=
            (Finset.orderEmbOfFin_unique hcardA (fun j => Finset.mem_image.mpr ⟨outerIdx A j, outerIdx_mem A j, rfl⟩) hg_strict).symm
          have hcast_emb : ∀ (j : Fin (A.image (finRot1 k)).card),
              (A.image (finRot1 k)).orderEmbOfFin rfl j = (A.image (finRot1 k)).orderEmbOfFin hcardA (j.cast hcardA) := by
            have hce : ∀ {m n : ℕ} (hm : (A.image (finRot1 k)).card = m) (hn : (A.image (finRot1 k)).card = n)
                (hmn : m = n) (x : Fin m),
                (A.image (finRot1 k)).orderEmbOfFin hm x = (A.image (finRot1 k)).orderEmbOfFin hn (x.cast hmn) := by
              intro m n hm hn hmn x; subst hmn; rfl
            exact fun j => hce rfl hcardA hcardA j
          exact hgen hcardA _ _ fun j => by
            unfold outerBlockLabels; rw [outerIdx_eq_orderEmbOfFin, hcast_emb j, hemb]
      rw [hdeg_rot, hcum_rot, hkrew_rot]
    -- Step 4: Equate the two total sums via `rotCactus k`, cancel all `T ≠ Tfull`, and divide by `(J₀ ^ k)⁻¹ ≠ 0`!
    have hsum_eq : (∑ T : RootedCactus (k + 1),
          ((J₀ : ℂ) ^ (cumulantDegSum T))⁻¹ * cumulantProd J₀ m T αs *
          ((krewerasBlocks T).map fun B => if ∀ i ∈ B, ∀ j ∈ B, αs i = αs j then (1 : ℂ) else 0).prod) =
        ∑ T : RootedCactus (k + 1),
          ((J₀ : ℂ) ^ (cumulantDegSum T))⁻¹ * cumulantProd J₀ m T (fun i => αs (finRot1 k i)) *
          ((krewerasBlocks T).map fun B => if ∀ i ∈ B, ∀ j ∈ B, αs (finRot1 k i) = αs (finRot1 k j) then (1 : ℂ) else 0).prod := by
      rw [← hword_sum αs, ← hword_sum (fun i => αs (finRot1 k i)), hmom_cyc]
    rw [← Equiv.sum_comp (rotCactus k)] at hsum_eq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Tfull),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ Tfull)] at hsum_eq
    have herase_eq : (∑ T ∈ Finset.univ.erase Tfull,
          ((J₀ : ℂ) ^ (cumulantDegSum (rotCactus k T)))⁻¹ * cumulantProd J₀ m (rotCactus k T) αs *
          ((krewerasBlocks (rotCactus k T)).map fun B =>
            if ∀ i ∈ B, ∀ j ∈ B, αs i = αs j then (1 : ℂ) else 0).prod) =
        ∑ T ∈ Finset.univ.erase Tfull,
          ((J₀ : ℂ) ^ (cumulantDegSum T))⁻¹ * cumulantProd J₀ m T (fun i => αs (finRot1 k i)) *
          ((krewerasBlocks T).map fun B =>
            if ∀ i ∈ B, ∀ j ∈ B, αs (finRot1 k i) = αs (finRot1 k j) then (1 : ℂ) else 0).prod :=
      Finset.sum_congr rfl fun T hT => hproper_eq T (Finset.ne_of_mem_erase hT)
    rw [herase_eq, hTfull_rot, hTfull_val αs, hTfull_val (fun i => αs (finRot1 k i))] at hsum_eq
    have hcancel := add_right_cancel hsum_eq
    have hJ₀_ne : ((J₀ : ℂ) ^ k)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero k (Nat.cast_ne_zero.mpr hJ₀.ne'))
    exact (mul_left_cancel₀ hJ₀_ne hcancel).symm

/-- **Cyclic Invariance of `normCumulantArray` at Every Degree `k ≥ 1`.** -/
theorem normCumulantArray_cyclic {J₀ : ℕ} (hJ₀ : 0 < J₀) (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    (k : ℕ) (αs : Fin (k + 1) → Fin J₀) :
    normCumulantArray J₀ m (k + 1) (fun i => αs (finRot1 k i)) =
      normCumulantArray J₀ m (k + 1) αs :=
  normCumulantArray_finRot_of_cyclic_step hJ₀ m hm_cyc k αs

/-- **Exact Cyclic Equivariance of `cumulantProdFlat` Under `rotCactus`.** -/
theorem cumulantProdFlat_rotCactus {J₀ : ℕ} (hJ₀ : 0 < J₀) (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    {k : ℕ} (T : RootedCactus (k + 1)) (αs : Fin (k + 1) → Fin J₀) :
    cumulantProdFlat J₀ m (rotCactus k T) αs =
      cumulantProdFlat J₀ m T (fun i => αs (finRot1 k i)) := by
  rw [cumulantProdFlat_eq_prod_blockSet, cumulantProdFlat_eq_prod_blockSet]
  change ∏ A ∈ cactusBlockSet (rotCactusFun T), _ = _
  rw [cactusBlockSet_rotCactusFun,
    Finset.prod_image (fun A₁ _ A₂ _ h => Finset.image_injective (finRot1 k).injective h)]
  refine Finset.prod_congr rfl fun A hA => ?_
  unfold blockCumulantFlat
  have hcardA : (A.image (finRot1 k)).card = A.card := Finset.card_image_of_injective A (finRot1 k).injective
  by_cases hc2 : A.card = 2
  · rw [if_pos (hcardA.trans hc2), if_pos hc2]
  · rw [if_neg (fun h => hc2 (hcardA.symm.trans h)), if_neg hc2]
    have hA_ne : A.Nonempty := (cactusBlockSet_valid T).1 A hA
    have hval : ∀ x : Fin (k + 1), (finRot1 k x).val = if x.val = k then 0 else x.val + 1 := by
      intro x; change (x + (1 : Fin (k + 1))).val = _
      by_cases hk0 : k = 0
      · subst hk0; have hx : x.val = 0 := Nat.lt_one_iff.mp x.isLt; simp [hx]
      · have h1 : (1 : Fin (k + 1)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < k + 1)
        rw [Fin.val_add, h1]; split_ifs with hxk
        · rw [hxk, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by have := x.isLt; omega)
    have hgen : ∀ {a b : ℕ} (hab : a = b) (u : Fin a → Fin J₀) (v : Fin b → Fin J₀),
        (∀ i : Fin a, u i = v (i.cast hab)) → normCumulantArray J₀ m a u = normCumulantArray J₀ m b v := by
      intro a b hab u v huv; subst hab; congr 1; funext i; exact huv i
    by_cases hkA : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈ A
    · obtain ⟨r, hcr⟩ : ∃ r, A.card = r + 1 := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hA_ne)
      have hc_img : (A.image (finRot1 k)).card = r + 1 := hcardA.trans hcr
      let g : Fin (r + 1) → Fin (k + 1) := fun j =>
        if hj : j.val = 0 then ⟨0, Nat.succ_pos k⟩
        else finRot1 k (outerIdx A ⟨j.val - 1, by omega⟩)
      have hmaxA : outerIdx A ⟨r, by omega⟩ = ⟨k, Nat.lt_succ_self k⟩ := by
        have hle : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≤ outerIdx A ⟨r, by omega⟩ := by
          obtain ⟨idx, hidx⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin A rfl]; exact hkA)
          rw [← outerIdx_eq_orderEmbOfFin A] at hidx
          have hidx_le : idx ≤ ⟨r, by omega⟩ := by change idx.val ≤ r; have := idx.isLt; omega
          rw [← hidx]; exact (outerIdx_strictMono A).monotone hidx_le
        exact le_antisymm (Fin.le_last _) hle
      have hg_mem : ∀ j : Fin (r + 1), g j ∈ A.image (finRot1 k) := fun j => by
        dsimp only [g]; split_ifs with hj
        · exact Finset.mem_image.mpr ⟨⟨k, Nat.lt_succ_self k⟩, hkA, Fin.ext (by rw [hval]; simp)⟩
        · exact Finset.mem_image.mpr ⟨outerIdx A ⟨j.val - 1, by omega⟩, outerIdx_mem A _, rfl⟩
      have hg_strict : StrictMono g := by
        intro i j hij; have hi_lt : i.val < j.val := hij
        dsimp only [g]; split_ifs with hi0 hj0
        · omega
        · have hj_ne : (outerIdx A ⟨j.val - 1, by omega⟩).val ≠ k := by
            intro heq
            have h2 := congrArg Fin.val ((outerIdx_strictMono A).injective ((Fin.ext heq).trans hmaxA.symm))
            dsimp only at h2; have := j.isLt; omega
          change 0 < (finRot1 k (outerIdx A ⟨j.val - 1, by omega⟩)).val; rw [hval, if_neg hj_ne]; omega
        · omega
        · have hi_ne : (outerIdx A ⟨i.val - 1, by omega⟩).val ≠ k := by
            intro heq
            have h2 := congrArg Fin.val ((outerIdx_strictMono A).injective ((Fin.ext heq).trans hmaxA.symm))
            dsimp only at h2; have := j.isLt; omega
          have hj_ne : (outerIdx A ⟨j.val - 1, by omega⟩).val ≠ k := by
            intro heq
            have h2 := congrArg Fin.val ((outerIdx_strictMono A).injective ((Fin.ext heq).trans hmaxA.symm))
            dsimp only at h2; have := j.isLt; omega
          change (finRot1 k (outerIdx A ⟨i.val - 1, by omega⟩)).val <
            (finRot1 k (outerIdx A ⟨j.val - 1, by omega⟩)).val
          rw [hval, if_neg hi_ne, hval, if_neg hj_ne]
          have hsm : (outerIdx A ⟨i.val - 1, by omega⟩).val < (outerIdx A ⟨j.val - 1, by omega⟩).val :=
            outerIdx_strictMono A (show (⟨i.val - 1, by omega⟩ : Fin A.card) < ⟨j.val - 1, by omega⟩ by
              change i.val - 1 < j.val - 1; omega)
          omega
      have hemb : ⇑((A.image (finRot1 k)).orderEmbOfFin hc_img) = g :=
        (Finset.orderEmbOfFin_unique hc_img hg_mem hg_strict).symm
      have hcast_emb : ∀ (j : Fin (A.image (finRot1 k)).card),
          (A.image (finRot1 k)).orderEmbOfFin rfl j = (A.image (finRot1 k)).orderEmbOfFin hc_img (j.cast hc_img) := by
        have hce : ∀ {m n : ℕ} (hm : (A.image (finRot1 k)).card = m) (hn : (A.image (finRot1 k)).card = n)
            (hmn : m = n) (x : Fin m),
            (A.image (finRot1 k)).orderEmbOfFin hm x = (A.image (finRot1 k)).orderEmbOfFin hn (x.cast hmn) := by
          intro m n hm hn hmn x; subst hmn; rfl
        exact fun j => hce rfl hc_img hc_img j
      have h1 : normCumulantArray J₀ m (A.image (finRot1 k)).card (outerBlockLabels (A.image (finRot1 k)) αs) =
          normCumulantArray J₀ m (r + 1) (fun j => αs (g j)) :=
        hgen hc_img _ _ fun j => by
          unfold outerBlockLabels; rw [outerIdx_eq_orderEmbOfFin, hcast_emb j, hemb]
      have h2 : normCumulantArray J₀ m A.card (outerBlockLabels A (fun i => αs (finRot1 k i))) =
          normCumulantArray J₀ m (r + 1) (fun j => αs (g (finRot1 r j))) :=
        hgen hcr _ _ fun j => by
          dsimp only [outerBlockLabels]; apply congrArg αs
          have hval_r : (finRot1 r (j.cast hcr)).val = if j.val = r then 0 else j.val + 1 := by
            change (j.cast hcr + (1 : Fin (r + 1))).val = _
            by_cases hr0 : r = 0
            · subst hr0; have hj : j.val = 0 := by have := j.isLt; omega
              simp [hj]
            · have h1' : (1 : Fin (r + 1)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < r + 1)
              rw [Fin.val_add, h1']; simp only [Fin.val_cast]
              split_ifs with hjr
              · rw [hjr, Nat.mod_self]
              · exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
          dsimp only [g]
          by_cases hjr : j.val = r
          · rw [dif_pos (by rw [hval_r, if_pos hjr])]
            have hjeq : j = ⟨r, by omega⟩ := Fin.ext hjr
            rw [hjeq, hmaxA]; exact Fin.ext (by rw [hval]; simp)
          · rw [dif_neg (by rw [hval_r, if_neg hjr]; omega)]
            apply congrArg (finRot1 k); apply congrArg (outerIdx A); apply Fin.ext
            simp only [hval_r, if_neg hjr]; omega
      rw [h1, h2]
      exact (normCumulantArray_cyclic hJ₀ m hm_cyc r (fun j => αs (g j))).symm
    · let g : Fin A.card → Fin (k + 1) := fun j => finRot1 k (outerIdx A j)
      have hg_strict : StrictMono g := by
        intro i j hij
        have hi_ne : (outerIdx A i).val ≠ k := fun h =>
          hkA (by rw [show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = outerIdx A i from Fin.ext h.symm]; exact outerIdx_mem A i)
        have hj_ne : (outerIdx A j).val ≠ k := fun h =>
          hkA (by rw [show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = outerIdx A j from Fin.ext h.symm]; exact outerIdx_mem A j)
        change (finRot1 k (outerIdx A i)).val < (finRot1 k (outerIdx A j)).val
        rw [hval, if_neg hi_ne, hval, if_neg hj_ne]
        have : (outerIdx A i).val < (outerIdx A j).val := outerIdx_strictMono A hij; omega
      have hemb : ⇑((A.image (finRot1 k)).orderEmbOfFin hcardA) = g :=
        (Finset.orderEmbOfFin_unique hcardA (fun j => Finset.mem_image.mpr ⟨outerIdx A j, outerIdx_mem A j, rfl⟩) hg_strict).symm
      have hcast_emb : ∀ (j : Fin (A.image (finRot1 k)).card),
          (A.image (finRot1 k)).orderEmbOfFin rfl j = (A.image (finRot1 k)).orderEmbOfFin hcardA (j.cast hcardA) := by
        have hce : ∀ {m n : ℕ} (hm : (A.image (finRot1 k)).card = m) (hn : (A.image (finRot1 k)).card = n)
            (hmn : m = n) (x : Fin m),
            (A.image (finRot1 k)).orderEmbOfFin hm x = (A.image (finRot1 k)).orderEmbOfFin hn (x.cast hmn) := by
          intro m n hm hn hmn x; subst hmn; rfl
        exact fun j => hce rfl hcardA hcardA j
      exact hgen hcardA (outerBlockLabels (A.image (finRot1 k)) αs)
        (outerBlockLabels A (fun i => αs (finRot1 k i))) fun j => by
          unfold outerBlockLabels; rw [outerIdx_eq_orderEmbOfFin, hcast_emb j, hemb]

private theorem fin_castAdd_lt_iff {m n : ℕ} {a b : Fin m} :
    Fin.castAdd n a < Fin.castAdd n b ↔ a < b := Iff.rfl

private theorem fin_castAdd_le_iff {m n : ℕ} {a b : Fin m} :
    Fin.castAdd n a ≤ Fin.castAdd n b ↔ a ≤ b := Iff.rfl

private theorem fin_natAdd_lt_iff {m n : ℕ} {a b : Fin n} :
    Fin.natAdd m a < Fin.natAdd m b ↔ a < b := by
  change m + a.val < m + b.val ↔ a.val < b.val; omega

private theorem fin_natAdd_le_iff {m n : ℕ} {a b : Fin n} :
    Fin.natAdd m a ≤ Fin.natAdd m b ↔ a ≤ b := by
  change m + a.val ≤ m + b.val ↔ a.val ≤ b.val; omega

private theorem kreweras_same_iff_no_straddle_pos {L : ℕ} (hL : 0 < L) (T : RootedCactus L)
    (i j : Fin L) (hij : i < j) :
    (∃ B ∈ krewerasBlocks T, i ∈ B ∧ j ∈ B) ↔
      ∀ A ∈ cactusBlockSet T, (∀ y ∈ A, i ≤ y ∧ y < j) ∨ (∀ y ∈ A, y < i ∨ j ≤ y) := by
  cases L with
  | zero => omega
  | succ k' => exact kreweras_same_iff_no_straddle T i j hij

/-- **Exact Zero-Cut Bijection (`0 ~_{K(T)} L₁`):**
for `L₁ ≥ 1, L₂ ≥ 1`, `{T : RootedCactus (L₁ + L₂) // ∃ B ∈ krewerasBlocks T, 0 ∈ B ∧ ⟨L₁, _⟩ ∈ B}`
is in exact bijection with `RootedCactus L₁ × RootedCactus L₂`, factoring BOTH `cumulantProdFlat`
and `krewerasBlockWeight`! -/
def krewerasCutZeroEquiv {L₁ L₂ : ℕ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) :
    {T : RootedCactus (L₁ + L₂) //
      ∃ B ∈ krewerasBlocks T,
        (⟨0, by omega⟩ : Fin (L₁ + L₂)) ∈ B ∧ (⟨L₁, by omega⟩ : Fin (L₁ + L₂)) ∈ B} ≃
    RootedCactus L₁ × RootedCactus L₂ := by
  let L := L₁ + L₂
  have hL : 0 < L := by omega
  -- Build the forward and backward maps on `NoncrossingPartition`:
  let toNCP1 (T : {T : RootedCactus L // ∃ B ∈ krewerasBlocks T, (⟨0, hL⟩ : Fin L) ∈ B ∧ (⟨L₁, by omega⟩ : Fin L) ∈ B}) :
      NoncrossingPartition L₁ := by
    let P := cactusToNCP L T.1
    have hnostr : ∀ A ∈ P.blocks, (∀ y ∈ A, y.val < L₁) ∨ (∀ y ∈ A, L₁ ≤ y.val) := by
      have hlt : (⟨0, hL⟩ : Fin L) < ⟨L₁, by omega⟩ := by change 0 < L₁; exact h₁
      have hns := (kreweras_same_iff_no_straddle_pos hL T.1 ⟨0, hL⟩ ⟨L₁, by omega⟩ hlt).mp T.2
      intro A hA
      rcases hns A hA with h1 | h2
      · exact Or.inl fun y hy => (h1 y hy).2
      · exact Or.inr fun y hy => by
          rcases h2 y hy with h0 | hge
          · exact (Nat.not_lt_zero y.val h0).elim
          · exact hge
    let filt := P.blocks.filter fun A => ∀ y ∈ A, y.val < L₁
    let pull (A : Finset (Fin L)) : Finset (Fin L₁) := Finset.univ.filter fun i => Fin.castAdd L₂ i ∈ A
    refine ⟨filt.image pull, ?_, ?_, ?_, ?_⟩
    · intro B hB; obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨hAb, hltA⟩ := Finset.mem_filter.mp hA
      obtain ⟨y, hy⟩ := P.nonempty A hAb
      exact ⟨⟨y.val, hltA y hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hy⟩⟩
    · intro B₁ hB₁ B₂ hB₂ hne; rw [Finset.mem_coe] at hB₁ hB₂
      obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hB₁
      obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hB₂
      have hneA : A₁ ≠ A₂ := fun h => hne (by rw [h])
      exact Finset.disjoint_left.mpr fun i hi₁ hi₂ =>
        Finset.disjoint_left.mp (P.disjoint (Finset.mem_filter.mp hA₁).1 (Finset.mem_filter.mp hA₂).1 hneA)
          (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
    · intro i
      let A := P.blockOf (Fin.castAdd L₂ i)
      have hAb : A ∈ P.blocks := P.blockOf_mem _
      have hiA : Fin.castAdd L₂ i ∈ A := P.mem_blockOf _
      have hltA : ∀ y ∈ A, y.val < L₁ := by
        rcases hnostr A hAb with h1 | h2
        · exact h1
        · exfalso; have := h2 _ hiA; simp at this; omega
      exact ⟨pull A, Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAb, hltA⟩, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiA⟩⟩
    · intro B₁ hB₁ B₂ hB₂ hne a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ ⟨h1, h2, h3⟩
      obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hB₁
      obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hB₂
      have hneA : A₁ ≠ A₂ := fun h => hne (by rw [h])
      exact P.noncrossing A₁ (Finset.mem_filter.mp hA₁).1 A₂ (Finset.mem_filter.mp hA₂).1 hneA
        (Fin.castAdd L₂ a₁) (Finset.mem_filter.mp ha₁).2 (Fin.castAdd L₂ a₂) (Finset.mem_filter.mp ha₂).2
        (Fin.castAdd L₂ b₁) (Finset.mem_filter.mp hb₁).2 (Fin.castAdd L₂ b₂) (Finset.mem_filter.mp hb₂).2
        ⟨fin_castAdd_lt_iff.mpr h1, fin_castAdd_lt_iff.mpr h2, fin_castAdd_lt_iff.mpr h3⟩
  let toNCP2 (T : {T : RootedCactus L // ∃ B ∈ krewerasBlocks T, (⟨0, hL⟩ : Fin L) ∈ B ∧ (⟨L₁, by omega⟩ : Fin L) ∈ B}) :
      NoncrossingPartition L₂ := by
    let P := cactusToNCP L T.1
    have hnostr : ∀ A ∈ P.blocks, (∀ y ∈ A, y.val < L₁) ∨ (∀ y ∈ A, L₁ ≤ y.val) := by
      have hlt : (⟨0, hL⟩ : Fin L) < ⟨L₁, by omega⟩ := by change 0 < L₁; exact h₁
      have hns := (kreweras_same_iff_no_straddle_pos hL T.1 ⟨0, hL⟩ ⟨L₁, by omega⟩ hlt).mp T.2
      intro A hA
      rcases hns A hA with h1 | h2
      · exact Or.inl fun y hy => (h1 y hy).2
      · exact Or.inr fun y hy => by
          rcases h2 y hy with h0 | hge
          · exact (Nat.not_lt_zero y.val h0).elim
          · exact hge
    let filt := P.blocks.filter fun A => ∀ y ∈ A, L₁ ≤ y.val
    let pull (A : Finset (Fin L)) : Finset (Fin L₂) := Finset.univ.filter fun i => Fin.natAdd L₁ i ∈ A
    refine ⟨filt.image pull, ?_, ?_, ?_, ?_⟩
    · intro B hB; obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨hAb, hgeA⟩ := Finset.mem_filter.mp hA
      obtain ⟨y, hy⟩ := P.nonempty A hAb
      exact ⟨⟨y.val - L₁, by have := y.isLt; have := hgeA y hy; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hy; apply Fin.ext; simp; have := hgeA y hy; omega⟩⟩
    · intro B₁ hB₁ B₂ hB₂ hne; rw [Finset.mem_coe] at hB₁ hB₂
      obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hB₁
      obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hB₂
      have hneA : A₁ ≠ A₂ := fun h => hne (by rw [h])
      exact Finset.disjoint_left.mpr fun i hi₁ hi₂ =>
        Finset.disjoint_left.mp (P.disjoint (Finset.mem_filter.mp hA₁).1 (Finset.mem_filter.mp hA₂).1 hneA)
          (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
    · intro i
      let A := P.blockOf (Fin.natAdd L₁ i)
      have hAb : A ∈ P.blocks := P.blockOf_mem _
      have hiA : Fin.natAdd L₁ i ∈ A := P.mem_blockOf _
      have hgeA : ∀ y ∈ A, L₁ ≤ y.val := by
        rcases hnostr A hAb with h1 | h2
        · exfalso; have := h1 _ hiA; simp at this
        · exact h2
      exact ⟨pull A, Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAb, hgeA⟩, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiA⟩⟩
    · intro B₁ hB₁ B₂ hB₂ hne a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ ⟨h1, h2, h3⟩
      obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hB₁
      obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hB₂
      have hneA : A₁ ≠ A₂ := fun h => hne (by rw [h])
      exact P.noncrossing A₁ (Finset.mem_filter.mp hA₁).1 A₂ (Finset.mem_filter.mp hA₂).1 hneA
        (Fin.natAdd L₁ a₁) (Finset.mem_filter.mp ha₁).2 (Fin.natAdd L₁ a₂) (Finset.mem_filter.mp ha₂).2
        (Fin.natAdd L₁ b₁) (Finset.mem_filter.mp hb₁).2 (Fin.natAdd L₁ b₂) (Finset.mem_filter.mp hb₂).2
        ⟨fin_natAdd_lt_iff.mpr h1, fin_natAdd_lt_iff.mpr h2, fin_natAdd_lt_iff.mpr h3⟩
  let fromNCP (P₁ : NoncrossingPartition L₁) (P₂ : NoncrossingPartition L₂) : NoncrossingPartition L := by
    refine ⟨P₁.blocks.image (Finset.image (Fin.castAdd L₂)) ∪ P₂.blocks.image (Finset.image (Fin.natAdd L₁)),
      ?_, ?_, ?_, ?_⟩
    · intro A hA
      rcases Finset.mem_union.mp hA with h1 | h2
      · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp h1; exact (P₁.nonempty B hB).image _
      · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp h2; exact (P₂.nonempty B hB).image _
    · intro A hA B hB hne; rw [Finset.mem_coe] at hA hB
      rcases Finset.mem_union.mp hA with hA1 | hA2 <;> rcases Finset.mem_union.mp hB with hB1 | hB2
      · obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp hA1
        obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hB1
        exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hx2
          exact Finset.disjoint_left.mp (P₁.disjoint hA₀ hB₀ (fun h => hne (by rw [h]))) hi
            (Fin.castAdd_injective L₁ L₂ heq ▸ hj)
      · obtain ⟨A₀, _, rfl⟩ := Finset.mem_image.mp hA1
        obtain ⟨B₀, _, rfl⟩ := Finset.mem_image.mp hB2
        exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hx2
          have := congrArg Fin.val heq; simp at this; omega
      · obtain ⟨A₀, _, rfl⟩ := Finset.mem_image.mp hA2
        obtain ⟨B₀, _, rfl⟩ := Finset.mem_image.mp hB1
        exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hx2
          have := congrArg Fin.val heq; simp at this; omega
      · obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp hA2
        obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hB2
        exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hx2
          exact Finset.disjoint_left.mp (P₂.disjoint hA₀ hB₀ (fun h => hne (by rw [h]))) hi
            (Fin.natAdd_injective L₂ L₁ heq ▸ hj)
    · intro x
      by_cases hx : x.val < L₁
      · obtain ⟨B, hB, hiB⟩ := P₁.cover ⟨x.val, hx⟩
        exact ⟨B.image (Fin.castAdd L₂), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨B, hB, rfl⟩),
          Finset.mem_image.mpr ⟨⟨x.val, hx⟩, hiB, Fin.ext rfl⟩⟩
      · obtain ⟨B, hB, hiB⟩ := P₂.cover ⟨x.val - L₁, by have := x.isLt; omega⟩
        exact ⟨B.image (Fin.natAdd L₁), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨B, hB, rfl⟩),
          Finset.mem_image.mpr ⟨⟨x.val - L₁, by have := x.isLt; omega⟩, hiB, Fin.ext (by simp; omega)⟩⟩
    · intro A hA B hB hne a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ ⟨h1, h2, h3⟩
      rcases Finset.mem_union.mp hA with hA1 | hA2 <;> rcases Finset.mem_union.mp hB with hB1 | hB2
      · obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp hA1
        obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hB1
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp ha₁; obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp ha₂
        obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hb₁; obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hb₂
        exact P₁.noncrossing A₀ hA₀ B₀ hB₀ (fun h => hne (by rw [h])) x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂
          ⟨fin_castAdd_lt_iff.mp h1, fin_castAdd_lt_iff.mp h2, fin_castAdd_lt_iff.mp h3⟩
      · obtain ⟨A₀, _, rfl⟩ := Finset.mem_image.mp hA1
        obtain ⟨B₀, _, rfl⟩ := Finset.mem_image.mp hB2
        obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp ha₂; obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp hb₁
        have : (Fin.natAdd L₁ y₁).val < (Fin.castAdd L₂ x₂).val := h2; simp at this; omega
      · obtain ⟨A₀, _, rfl⟩ := Finset.mem_image.mp hA2
        obtain ⟨B₀, _, rfl⟩ := Finset.mem_image.mp hB1
        obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp ha₁; obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp hb₁
        have : (Fin.natAdd L₁ x₁).val < (Fin.castAdd L₂ y₁).val := h1; simp at this; omega
      · obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp hA2
        obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hB2
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp ha₁; obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp ha₂
        obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hb₁; obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hb₂
        exact P₂.noncrossing A₀ hA₀ B₀ hB₀ (fun h => hne (by rw [h])) x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂
          ⟨fin_natAdd_lt_iff.mp h1, fin_natAdd_lt_iff.mp h2, fin_natAdd_lt_iff.mp h3⟩
  let toFun (T : {T : RootedCactus L // ∃ B ∈ krewerasBlocks T, (⟨0, hL⟩ : Fin L) ∈ B ∧ (⟨L₁, by omega⟩ : Fin L) ∈ B}) :
      RootedCactus L₁ × RootedCactus L₂ :=
    ((cactusToNCP L₁).symm (toNCP1 T), (cactusToNCP L₂).symm (toNCP2 T))
  let invFun (pair : RootedCactus L₁ × RootedCactus L₂) :
      {T : RootedCactus L // ∃ B ∈ krewerasBlocks T, (⟨0, hL⟩ : Fin L) ∈ B ∧ (⟨L₁, by omega⟩ : Fin L) ∈ B} :=
    ⟨(cactusToNCP L).symm (fromNCP (cactusToNCP L₁ pair.1) (cactusToNCP L₂ pair.2)), by
      have hlt : (⟨0, hL⟩ : Fin L) < ⟨L₁, by omega⟩ := by change 0 < L₁; exact h₁
      rw [kreweras_same_iff_no_straddle_pos hL _ ⟨0, hL⟩ ⟨L₁, by omega⟩ hlt]
      have hblk : cactusBlockSet ((cactusToNCP L).symm
          (fromNCP (cactusToNCP L₁ pair.1) (cactusToNCP L₂ pair.2))) =
          (fromNCP (cactusToNCP L₁ pair.1) (cactusToNCP L₂ pair.2)).blocks :=
        congrArg NoncrossingPartition.blocks ((cactusToNCP L).apply_symm_apply _)
      rw [hblk]
      intro A hA
      rcases Finset.mem_union.mp hA with h1' | h2'
      · obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp h1'
        exact Or.inl fun y hy => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          exact ⟨Nat.zero_le _, by change i.val < L₁; exact i.isLt⟩
      · obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp h2'
        exact Or.inr fun y hy => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          exact Or.inr (by change L₁ ≤ L₁ + i.val; omega)⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro T
    apply Subtype.ext
    apply (cactusToNCP L).injective
    apply NoncrossingPartition.ext
    change (cactusToNCP L (invFun (toFun T)).1).blocks = (cactusToNCP L T.1).blocks
    dsimp only [invFun, toFun]
    rw [(cactusToNCP L).apply_symm_apply, (cactusToNCP L₁).apply_symm_apply, (cactusToNCP L₂).apply_symm_apply]
    dsimp only [fromNCP, toNCP1, toNCP2]
    have hnostr : ∀ A ∈ (cactusToNCP L T.1).blocks, (∀ y ∈ A, y.val < L₁) ∨ (∀ y ∈ A, L₁ ≤ y.val) := by
      have hlt : (⟨0, hL⟩ : Fin L) < ⟨L₁, by omega⟩ := by change 0 < L₁; exact h₁
      have hns := (kreweras_same_iff_no_straddle_pos hL T.1 ⟨0, hL⟩ ⟨L₁, by omega⟩ hlt).mp T.2
      intro A hA; rcases hns A hA with h1' | h2'
      · exact Or.inl fun y hy => (h1' y hy).2
      · exact Or.inr fun y hy => by
          rcases h2' y hy with h0 | hge
          · exact (Nat.not_lt_zero _ h0).elim
          · exact hge
    ext A; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (⟨B, ⟨A₀, ⟨hA₀, hltA⟩, rfl⟩, rfl⟩ | ⟨B, ⟨A₀, ⟨hA₀, hgeA⟩, rfl⟩, rfl⟩)
      · have heq : (Finset.univ.filter fun i : Fin L₁ => Fin.castAdd L₂ i ∈ A₀).image (Fin.castAdd L₂) = A₀ := by
          ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi, he⟩ => he ▸ hi, fun hx => ⟨⟨x.val, hltA x hx⟩, by convert hx, Fin.ext rfl⟩⟩
        rw [heq]; exact hA₀
      · have heq : (Finset.univ.filter fun i : Fin L₂ => Fin.natAdd L₁ i ∈ A₀).image (Fin.natAdd L₁) = A₀ := by
          ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi, he⟩ => he ▸ hi, fun hx => ⟨⟨x.val - L₁, by have := x.isLt; have := hgeA x hx; omega⟩,
            by convert hx; apply Fin.ext; simp; have := hgeA x hx; omega, Fin.ext (by simp; have := hgeA x hx; omega)⟩⟩
        rw [heq]; exact hA₀
    · intro hA
      rcases hnostr A hA with hltA | hgeA
      · left; refine ⟨Finset.univ.filter fun i : Fin L₁ => Fin.castAdd L₂ i ∈ A, ⟨A, ⟨hA, hltA⟩, rfl⟩, ?_⟩
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, he⟩ => he ▸ hi, fun hx => ⟨⟨x.val, hltA x hx⟩, by convert hx, Fin.ext rfl⟩⟩
      · right; refine ⟨Finset.univ.filter fun i : Fin L₂ => Fin.natAdd L₁ i ∈ A, ⟨A, ⟨hA, hgeA⟩, rfl⟩, ?_⟩
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, he⟩ => he ▸ hi, fun hx => ⟨⟨x.val - L₁, by have := x.isLt; have := hgeA x hx; omega⟩,
          by convert hx; apply Fin.ext; simp; have := hgeA x hx; omega, Fin.ext (by simp; have := hgeA x hx; omega)⟩⟩
  · rintro ⟨T₁, T₂⟩
    ext1
    · apply (cactusToNCP L₁).injective; apply NoncrossingPartition.ext
      dsimp only [toFun, invFun]; rw [(cactusToNCP L₁).apply_symm_apply]
      dsimp only [toNCP1]; rw [(cactusToNCP L).apply_symm_apply]; dsimp only [fromNCP]
      ext B; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨A, ⟨⟨B₀, hB₀, rfl⟩ | ⟨B₀, hB₀, rfl⟩, hltA⟩, rfl⟩
        · have heq : (Finset.univ.filter fun i : Fin L₁ => Fin.castAdd L₂ i ∈ B₀.image (Fin.castAdd L₂)) = B₀ := by
            ext i; simp [Fin.castAdd_injective L₁ L₂]
          rw [heq]; exact hB₀
        · obtain ⟨j, hj⟩ := (cactusToNCP L₂ T₂).nonempty B₀ hB₀
          have := hltA (Fin.natAdd L₁ j) (Finset.mem_image.mpr ⟨j, hj, rfl⟩); simp at this
      · intro hB
        refine ⟨B.image (Fin.castAdd L₂), ⟨Or.inl ⟨B, hB, rfl⟩, fun y hy => ?_⟩, ?_⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact i.isLt
        · ext i; simp [Fin.castAdd_injective L₁ L₂]
    · apply (cactusToNCP L₂).injective; apply NoncrossingPartition.ext
      dsimp only [toFun, invFun]; rw [(cactusToNCP L₂).apply_symm_apply]
      dsimp only [toNCP2]; rw [(cactusToNCP L).apply_symm_apply]; dsimp only [fromNCP]
      ext B; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨A, ⟨⟨B₀, hB₀, rfl⟩ | ⟨B₀, hB₀, rfl⟩, hgeA⟩, rfl⟩
        · obtain ⟨j, hj⟩ := (cactusToNCP L₁ T₁).nonempty B₀ hB₀
          have := hgeA (Fin.castAdd L₂ j) (Finset.mem_image.mpr ⟨j, hj, rfl⟩); simp at this; omega
        · have heq : (Finset.univ.filter fun i : Fin L₂ => Fin.natAdd L₁ i ∈ B₀.image (Fin.natAdd L₁)) = B₀ := by
            ext i; simp [Fin.natAdd_injective L₂ L₁]
          rw [heq]; exact hB₀
      · intro hB
        refine ⟨B.image (Fin.natAdd L₁), ⟨Or.inr ⟨B, hB, rfl⟩, fun y hy => ?_⟩, ?_⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; simp
        · ext i; simp [Fin.natAdd_injective L₂ L₁]

/-- **Exact Cumulant and Kreweras-Weight Factorization Under `krewerasCutZeroEquiv`:**
when `T` corresponds to `(T₁, T₂)` under `krewerasCutZeroEquiv h₁ h₂` and `xs ⟨L₁, _⟩ = xs ⟨0, _⟩`,
BOTH `cumulantProdFlat` AND the Kreweras block-weight product factor cleanly! -/
theorem krewerasCutZero_factor {L₁ L₂ J₀ : ℕ} (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    {C : Type*} [DecidableEq C] (p : C → ℝ) (m : List (Fin J₀) → ℂ)
    (T : {T : RootedCactus (L₁ + L₂) //
      ∃ B ∈ krewerasBlocks T,
        (⟨0, by omega⟩ : Fin (L₁ + L₂)) ∈ B ∧ (⟨L₁, by omega⟩ : Fin (L₁ + L₂)) ∈ B})
    (αs : Fin (L₁ + L₂) → Fin J₀) (xs : Fin (L₁ + L₂) → C)
    (hxs_eq : xs ⟨L₁, by omega⟩ = xs ⟨0, by omega⟩) :
    let T₁ := (krewerasCutZeroEquiv h₁ h₂ T).1
    let T₂ := (krewerasCutZeroEquiv h₁ h₂ T).2
    cumulantProdFlat J₀ m T.1 αs =
      cumulantProdFlat J₀ m T₁ (fun i => αs (Fin.castAdd L₂ i)) *
      cumulantProdFlat J₀ m T₂ (fun i => αs (Fin.natAdd L₁ i)) ∧
    ((krewerasBlocks T.1).map fun B => krewerasBlockWeight p xs B).prod * ((p (xs ⟨0, by omega⟩) : ℝ) : ℂ) =
      ((krewerasBlocks T₁).map fun B => krewerasBlockWeight p (fun i => xs (Fin.castAdd L₂ i)) B).prod *
      ((krewerasBlocks T₂).map fun B => krewerasBlockWeight p (fun i => xs (Fin.natAdd L₁ i)) B).prod := by
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₁.ne'
  obtain ⟨k₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₂.ne'
  intro T₁ T₂
  have hT_eq : T = (krewerasCutZeroEquiv h₁ h₂).symm (T₁, T₂) :=
    ((krewerasCutZeroEquiv h₁ h₂).symm_apply_apply T).symm
  have hblk_T : cactusBlockSet T.1 =
      (cactusBlockSet T₁).image (Finset.image (Fin.castAdd (k₂ + 1))) ∪
      (cactusBlockSet T₂).image (Finset.image (Fin.natAdd (k₁ + 1))) := by
    have h1 := congrArg (fun x => cactusBlockSet x.1) hT_eq
    dsimp only at h1; rw [h1]
    exact congrArg NoncrossingPartition.blocks ((cactusToNCP ((k₁ + 1) + (k₂ + 1))).apply_symm_apply _)
  have hdisj_blk : Disjoint ((cactusBlockSet T₁).image (Finset.image (Fin.castAdd (k₂ + 1))))
      ((cactusBlockSet T₂).image (Finset.image (Fin.natAdd (k₁ + 1)))) := by
    rw [Finset.disjoint_left]; intro A hA1 hA2
    obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hA1
    obtain ⟨B₂, _, heq⟩ := Finset.mem_image.mp hA2
    obtain ⟨i, hi⟩ := (cactusBlockSet_valid T₁).1 B₁ hB₁
    have hmem : Fin.castAdd (k₂ + 1) i ∈ B₂.image (Fin.natAdd (k₁ + 1)) :=
      Finset.mem_of_subset heq.symm.le (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    obtain ⟨j, _, hjeq⟩ := Finset.mem_image.mp hmem
    have := congrArg Fin.val hjeq; simp at this; omega
  constructor
  · -- Part 1: `cumulantProdFlat` factorization!
    rw [cumulantProdFlat_eq_prod_blockSet, cumulantProdFlat_eq_prod_blockSet,
      cumulantProdFlat_eq_prod_blockSet, hblk_T, Finset.prod_union hdisj_blk,
      Finset.prod_image (fun A _ B _ h => Finset.image_injective (Fin.castAdd_injective (k₁ + 1) (k₂ + 1)) h),
      Finset.prod_image (fun A _ B _ h => Finset.image_injective (Fin.natAdd_injective (k₂ + 1) (k₁ + 1)) h)]
    congr 1
    · refine Finset.prod_congr rfl fun A _ => ?_
      unfold blockCumulantFlat
      have hcardA : (A.image (Fin.castAdd (k₂ + 1))).card = A.card :=
        Finset.card_image_of_injective A (Fin.castAdd_injective (k₁ + 1) (k₂ + 1))
      by_cases hc2 : A.card = 2
      · rw [if_pos (hcardA.trans hc2), if_pos hc2]
      · rw [if_neg (fun h => hc2 (hcardA.symm.trans h)), if_neg hc2]
        exact outerBlockLabels_image_strictMono (Fin.castAdd (k₂ + 1)) (fun _ _ h => fin_castAdd_lt_iff.mpr h) A αs
    · refine Finset.prod_congr rfl fun A _ => ?_
      unfold blockCumulantFlat
      have hcardA : (A.image (Fin.natAdd (k₁ + 1))).card = A.card :=
        Finset.card_image_of_injective A (Fin.natAdd_injective (k₂ + 1) (k₁ + 1))
      by_cases hc2 : A.card = 2
      · rw [if_pos (hcardA.trans hc2), if_pos hc2]
      · rw [if_neg (fun h => hc2 (hcardA.symm.trans h)), if_neg hc2]
        exact outerBlockLabels_image_strictMono (Fin.natAdd (k₁ + 1)) (fun _ _ h => fin_natAdd_lt_iff.mpr h) A αs
  · -- Part 2: Kreweras block-weight product factorization!
    -- Show `krewerasBlocksCore T` is the disjoint union of `(krewerasBlocksCore T₁).image castAdd`
    -- and `(krewerasBlocksCore T₂).image natAdd`, and `rightSpineSet T = (rightSpineSet T₁).image castAdd ∪ (rightSpineSet T₂).image natAdd`!
    have hspec := krewerasBlocksCore_spec T.1
    have hspec1 := krewerasBlocksCore_spec T₁
    have hspec2 := krewerasBlocksCore_spec T₂
    have hnd : (krewerasBlocks T.1).Nodup :=
      hspec.2.2.1.imp_of_mem fun {A B} hA _ hdj hEq => by
        subst hEq
        have hne : A.Nonempty := by
          rcases List.mem_append.mp hA with hc | hr
          · exact hspec.1 A hc
          · rw [List.mem_singleton.mp hr]; exact ⟨0, zero_mem_rightSpineSet' _⟩
        obtain ⟨x, hx⟩ := hne; exact Finset.disjoint_left.mp hdj hx hx
    have hnd1 : (krewerasBlocks T₁).Nodup :=
      hspec1.2.2.1.imp_of_mem fun {A B} hA _ hdj hEq => by
        subst hEq
        have hne : A.Nonempty := by
          rcases List.mem_append.mp hA with hc | hr
          · exact hspec1.1 A hc
          · rw [List.mem_singleton.mp hr]; exact ⟨0, zero_mem_rightSpineSet' _⟩
        obtain ⟨x, hx⟩ := hne; exact Finset.disjoint_left.mp hdj hx hx
    have hnd2 : (krewerasBlocks T₂).Nodup :=
      hspec2.2.2.1.imp_of_mem fun {A B} hA _ hdj hEq => by
        subst hEq
        have hne : A.Nonempty := by
          rcases List.mem_append.mp hA with hc | hr
          · exact hspec2.1 A hc
          · rw [List.mem_singleton.mp hr]; exact ⟨0, zero_mem_rightSpineSet' _⟩
        obtain ⟨x, hx⟩ := hne; exact Finset.disjoint_left.mp hdj hx hx
    -- Step 2a: Exact characterization of `rightSpineSet T.1` via `mem_rightSpineSet_iff`!
    have hrs_eq : rightSpineSet T.1 =
        (rightSpineSet T₁).image (Fin.castAdd (k₂ + 1)) ∪
        (rightSpineSet T₂).image (Fin.natAdd (k₁ + 1)) := by
      ext x
      rw [mem_rightSpineSet_iff, hblk_T]
      simp only [Finset.mem_union, Finset.mem_image]
      by_cases hx : x.val < k₁ + 1
      · let x₁ : Fin (k₁ + 1) := ⟨x.val, hx⟩
        have hx_eq : x = Fin.castAdd (k₂ + 1) x₁ := Fin.ext rfl
        rw [hx_eq]
        have hnot2 : ¬ ∃ a ∈ rightSpineSet T₂, Fin.natAdd (k₁ + 1) a = Fin.castAdd (k₂ + 1) x₁ := by
          rintro ⟨a, _, heq⟩; have := congrArg Fin.val heq; simp at this; omega
        simp only [hnot2, or_false]
        have h1_iff : (∃ a ∈ rightSpineSet T₁, Fin.castAdd (k₂ + 1) a = Fin.castAdd (k₂ + 1) x₁) ↔
            x₁ ∈ rightSpineSet T₁ := by
          exact ⟨fun ⟨a, ha, heq⟩ => (Fin.castAdd_injective (k₁ + 1) (k₂ + 1) heq) ▸ ha, fun hx₁ => ⟨x₁, hx₁, rfl⟩⟩
        rw [h1_iff, mem_rightSpineSet_iff]
        constructor
        · intro h A hA
          rcases h (A.image (Fin.castAdd (k₂ + 1))) (Or.inl ⟨A, hA, rfl⟩) with hlt | hge
          · exact Or.inl fun y hy => fin_castAdd_lt_iff.mp (hlt _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
          · exact Or.inr fun y hy => fin_castAdd_le_iff.mp (hge _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
        · intro h A hA
          rcases hA with ⟨B, hB, rfl⟩ | ⟨B, _, rfl⟩
          · rcases h B hB with hlt | hge
            · exact Or.inl fun y hy => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy; exact fin_castAdd_lt_iff.mpr (hlt i hi)
            · exact Or.inr fun y hy => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy; exact fin_castAdd_le_iff.mpr (hge i hi)
          · exact Or.inr fun y hy => by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
              change x₁.val ≤ (k₁ + 1) + i.val; omega
      · let x₂ : Fin (k₂ + 1) := ⟨x.val - (k₁ + 1), by have hx_lt : x.val < (k₁ + 1) + (k₂ + 1) := x.isLt; omega⟩
        have hx_eq : x = Fin.natAdd (k₁ + 1) x₂ := Fin.ext (by simp [x₂]; omega)
        rw [hx_eq]
        have hnot1 : ¬ ∃ a ∈ rightSpineSet T₁, Fin.castAdd (k₂ + 1) a = Fin.natAdd (k₁ + 1) x₂ := by
          rintro ⟨a, _, heq⟩; have := congrArg Fin.val heq; simp at this; omega
        simp only [hnot1, false_or]
        have h2_iff : (∃ a ∈ rightSpineSet T₂, Fin.natAdd (k₁ + 1) a = Fin.natAdd (k₁ + 1) x₂) ↔
            x₂ ∈ rightSpineSet T₂ :=
          ⟨fun ⟨a, ha, heq⟩ => (Fin.natAdd_injective (k₂ + 1) (k₁ + 1) heq) ▸ ha, fun hx₂ => ⟨x₂, hx₂, rfl⟩⟩
        rw [h2_iff, mem_rightSpineSet_iff]
        constructor
        · intro h A hA
          rcases h (A.image (Fin.natAdd (k₁ + 1))) (Or.inr ⟨A, hA, rfl⟩) with hlt | hge
          · exact Or.inl fun y hy => fin_natAdd_lt_iff.mp (hlt _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
          · exact Or.inr fun y hy => fin_natAdd_le_iff.mp (hge _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
        · intro h A hA
          rcases hA with ⟨B, _, rfl⟩ | ⟨B, hB, rfl⟩
          · exact Or.inl fun y hy => by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
              change i.val < (k₁ + 1) + x₂.val; omega
          · rcases h B hB with hlt | hge
            · exact Or.inl fun y hy => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy; exact fin_natAdd_lt_iff.mpr (hlt i hi)
            · exact Or.inr fun y hy => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy; exact fin_natAdd_le_iff.mpr (hge i hi)
    -- Step 2b: Same Kreweras block on `castAdd` ↔ same in `T₁`, and on `natAdd` ↔ same in `T₂`!
    have hsame1 : ∀ i j : Fin (k₁ + 1),
        (∃ B ∈ krewerasBlocks T.1, Fin.castAdd (k₂ + 1) i ∈ B ∧ Fin.castAdd (k₂ + 1) j ∈ B) ↔
          ∃ B ∈ krewerasBlocks T₁, i ∈ B ∧ j ∈ B := by
      intro i j
      by_cases hij : i = j
      · subst hij
        exact ⟨fun _ => by obtain ⟨B, hB, hi⟩ := hspec1.2.2.2.1 i; exact ⟨B, hB, hi, hi⟩,
          fun _ => by obtain ⟨B, hB, hi⟩ := hspec.2.2.2.1 (Fin.castAdd (k₂ + 1) i); exact ⟨B, hB, hi, hi⟩⟩
      · wlog hlt : i < j generalizing i j
        · simpa only [and_comm] using this j i (Ne.symm hij) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij))
        rw [kreweras_same_iff_no_straddle_pos (by omega : 0 < (k₁ + 1) + (k₂ + 1)) T.1
              (Fin.castAdd (k₂ + 1) i) (Fin.castAdd (k₂ + 1) j) (fin_castAdd_lt_iff.mpr hlt),
          kreweras_same_iff_no_straddle T₁ i j hlt, hblk_T]
        constructor
        · intro h A hA
          rcases h (A.image (Fin.castAdd (k₂ + 1))) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨A, hA, rfl⟩)) with h1' | h2'
          · exact Or.inl fun y hy => ⟨fin_castAdd_le_iff.mp (h1' _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)).1,
              fin_castAdd_lt_iff.mp (h1' _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)).2⟩
          · exact Or.inr fun y hy => by
              rcases h2' _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩) with ha | hb
              · exact Or.inl (fin_castAdd_lt_iff.mp ha)
              · exact Or.inr (fin_castAdd_le_iff.mp hb)
        · intro h A hA
          rcases Finset.mem_union.mp hA with hA1 | hA2
          · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA1
            rcases h B hB with h1' | h2'
            · exact Or.inl fun y hy => by
                obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
                exact ⟨fin_castAdd_le_iff.mpr (h1' z hz).1, fin_castAdd_lt_iff.mpr (h1' z hz).2⟩
            · exact Or.inr fun y hy => by
                obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
                rcases h2' z hz with ha | hb
                · exact Or.inl (fin_castAdd_lt_iff.mpr ha)
                · exact Or.inr (fin_castAdd_le_iff.mpr hb)
          · obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA2
            exact Or.inr fun y hy => Or.inr (by
              obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy; change j.val ≤ (k₁ + 1) + z.val; omega)
    have hsame2 : ∀ i j : Fin (k₂ + 1),
        (∃ B ∈ krewerasBlocks T.1, Fin.natAdd (k₁ + 1) i ∈ B ∧ Fin.natAdd (k₁ + 1) j ∈ B) ↔
          ∃ B ∈ krewerasBlocks T₂, i ∈ B ∧ j ∈ B := by
      intro i j
      by_cases hij : i = j
      · subst hij
        exact ⟨fun _ => by obtain ⟨B, hB, hi⟩ := hspec2.2.2.2.1 i; exact ⟨B, hB, hi, hi⟩,
          fun _ => by obtain ⟨B, hB, hi⟩ := hspec.2.2.2.1 (Fin.natAdd (k₁ + 1) i); exact ⟨B, hB, hi, hi⟩⟩
      · wlog hlt : i < j generalizing i j
        · simpa only [and_comm] using this j i (Ne.symm hij) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij))
        rw [kreweras_same_iff_no_straddle_pos (by omega : 0 < (k₁ + 1) + (k₂ + 1)) T.1
              (Fin.natAdd (k₁ + 1) i) (Fin.natAdd (k₁ + 1) j) (fin_natAdd_lt_iff.mpr hlt),
          kreweras_same_iff_no_straddle T₂ i j hlt, hblk_T]
        constructor
        · intro h A hA
          rcases h (A.image (Fin.natAdd (k₁ + 1))) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨A, hA, rfl⟩)) with h1' | h2'
          · exact Or.inl fun y hy => ⟨fin_natAdd_le_iff.mp (h1' _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)).1,
              fin_natAdd_lt_iff.mp (h1' _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)).2⟩
          · exact Or.inr fun y hy => by
              rcases h2' _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩) with ha | hb
              · exact Or.inl (fin_natAdd_lt_iff.mp ha)
              · exact Or.inr (fin_natAdd_le_iff.mp hb)
        · intro h A hA
          rcases Finset.mem_union.mp hA with hA1 | hA2
          · obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA1
            exact Or.inr fun y hy => Or.inl (by
              obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy; change z.val < (k₁ + 1) + i.val; omega)
          · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA2
            rcases h B hB with h1' | h2'
            · exact Or.inl fun y hy => by
                obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
                exact ⟨fin_natAdd_le_iff.mpr (h1' z hz).1, fin_natAdd_lt_iff.mpr (h1' z hz).2⟩
            · exact Or.inr fun y hy => by
                obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
                rcases h2' z hz with ha | hb
                · exact Or.inl (fin_natAdd_lt_iff.mpr ha)
                · exact Or.inr (fin_natAdd_le_iff.mpr hb)
    -- Step 2c: Therefore `(krewerasBlocksCore T.1).toFinset` is the EXACT disjoint union of
    -- `(krewerasBlocksCore T₁).toFinset.image (image castAdd)` and `(krewerasBlocksCore T₂).toFinset.image (image natAdd)`!
    have hcore_nd : (krewerasBlocksCore T.1).Nodup := (List.nodup_append.mp hnd).1
    have hcore_nd1 : (krewerasBlocksCore T₁).Nodup := (List.nodup_append.mp hnd1).1
    have hcore_nd2 : (krewerasBlocksCore T₂).Nodup := (List.nodup_append.mp hnd2).1
    have hcore_eq : (krewerasBlocksCore T.1).toFinset =
        (krewerasBlocksCore T₁).toFinset.image (Finset.image (Fin.castAdd (k₂ + 1))) ∪
        (krewerasBlocksCore T₂).toFinset.image (Finset.image (Fin.natAdd (k₁ + 1))) := by
      ext B
      simp only [List.mem_toFinset, Finset.mem_union, Finset.mem_image]
      have hdj_rs : ∀ B' ∈ krewerasBlocksCore T.1, Disjoint B' (rightSpineSet T.1) := fun B' hB' =>
        (List.pairwise_append.mp hspec.2.2.1).2.2 B' hB' _ (List.mem_singleton.mpr rfl)
      have hdj_rs1 : ∀ B' ∈ krewerasBlocksCore T₁, Disjoint B' (rightSpineSet T₁) := fun B' hB' =>
        (List.pairwise_append.mp hspec1.2.2.1).2.2 B' hB' _ (List.mem_singleton.mpr rfl)
      have hdj_rs2 : ∀ B' ∈ krewerasBlocksCore T₂, Disjoint B' (rightSpineSet T₂) := fun B' hB' =>
        (List.pairwise_append.mp hspec2.2.2.1).2.2 B' hB' _ (List.mem_singleton.mpr rfl)
      constructor
      · intro hB
        obtain ⟨x, hx⟩ := hspec.1 B hB
        have hB_mem : B ∈ krewerasBlocks T.1 := List.mem_append.mpr (Or.inl hB)
        have hx_nrs : x ∉ rightSpineSet T.1 := fun hx' => Finset.disjoint_left.mp (hdj_rs B hB) hx hx'
        by_cases hxv : x.val < k₁ + 1
        · left
          let x₁ : Fin (k₁ + 1) := ⟨x.val, hxv⟩
          have hx_eq : x = Fin.castAdd (k₂ + 1) x₁ := Fin.ext rfl
          obtain ⟨B₁, hB₁, hx₁B₁⟩ := hspec1.2.2.2.1 x₁
          have hB₁_core : B₁ ∈ krewerasBlocksCore T₁ := by
            rcases List.mem_append.mp hB₁ with hc | hr
            · exact hc
            · exfalso; rw [List.mem_singleton.mp hr] at hx₁B₁
              exact hx_nrs (hrs_eq ▸ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x₁, hx₁B₁, hx_eq.symm⟩))
          refine ⟨B₁, hB₁_core, ?_⟩
          ext y; simp only [Finset.mem_image]
          constructor
          · rintro ⟨z, hz, rfl⟩
            obtain ⟨B', hB', h1', h2'⟩ := (hsame1 x₁ z).mpr ⟨B₁, hB₁, hx₁B₁, hz⟩
            have hB'eq : B' = B := by
              by_contra hne
              exact Finset.disjoint_left.mp (pairwise_disjoint_of_mem_ne hspec.2.2.1 hB' hB_mem hne) h1' (hx_eq ▸ hx)
            exact hB'eq ▸ h2'
          · intro hy
            have hyv : y.val < k₁ + 1 := by
              by_contra hge
              have hlt_xy : x < y := by change x.val < y.val; omega
              have hnostr := (kreweras_same_iff_no_straddle T.1 x y hlt_xy).mp ⟨B, hB_mem, hx, hy⟩
              have hx_rs : x ∈ rightSpineSet T.1 := by
                rw [mem_rightSpineSet_iff]; intro A hA
                rcases hnostr A hA with h1' | h2'
                · exact Or.inr fun z hz => (h1' z hz).1
                · rw [hblk_T] at hA
                  rcases Finset.mem_union.mp hA with hA1 | hA2
                  · obtain ⟨A₀, _, rfl⟩ := Finset.mem_image.mp hA1
                    exact Or.inl fun z hz => by
                      rcases h2' z hz with hltz | hgez
                      · exact hltz
                      · exfalso; obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
                        have : y.val ≤ w.val := hgez; omega
                  · obtain ⟨A₀, _, rfl⟩ := Finset.mem_image.mp hA2
                    exact Or.inr fun z hz => by
                      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
                      change x.val ≤ (k₁ + 1) + w.val; omega
              exact hx_nrs hx_rs
            let y₁ : Fin (k₁ + 1) := ⟨y.val, hyv⟩
            obtain ⟨B', hB', h1', h2'⟩ := (hsame1 x₁ y₁).mp ⟨B, hB_mem, hx_eq ▸ hx, by convert hy⟩
            have hB'eq : B' = B₁ := by
              by_contra hne
              exact Finset.disjoint_left.mp (pairwise_disjoint_of_mem_ne hspec1.2.2.1 hB' hB₁ hne) h1' hx₁B₁
            exact ⟨y₁, hB'eq ▸ h2', Fin.ext rfl⟩
        · right
          let x₂ : Fin (k₂ + 1) := ⟨x.val - (k₁ + 1), by have hx_lt : x.val < (k₁ + 1) + (k₂ + 1) := x.isLt; omega⟩
          have hx_eq : x = Fin.natAdd (k₁ + 1) x₂ := Fin.ext (by simp [x₂]; omega)
          obtain ⟨B₂, hB₂, hx₂B₂⟩ := hspec2.2.2.2.1 x₂
          have hB₂_core : B₂ ∈ krewerasBlocksCore T₂ := by
            rcases List.mem_append.mp hB₂ with hc | hr
            · exact hc
            · exfalso; rw [List.mem_singleton.mp hr] at hx₂B₂
              exact hx_nrs (hrs_eq ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x₂, hx₂B₂, hx_eq.symm⟩))
          refine ⟨B₂, hB₂_core, ?_⟩
          ext y; simp only [Finset.mem_image]
          constructor
          · rintro ⟨z, hz, rfl⟩
            obtain ⟨B', hB', h1', h2'⟩ := (hsame2 x₂ z).mpr ⟨B₂, hB₂, hx₂B₂, hz⟩
            have hB'eq : B' = B := by
              by_contra hne
              exact Finset.disjoint_left.mp (pairwise_disjoint_of_mem_ne hspec.2.2.1 hB' hB_mem hne) h1' (hx_eq ▸ hx)
            exact hB'eq ▸ h2'
          · intro hy
            have hyv : k₁ + 1 ≤ y.val := by
              by_contra hlt
              have hlt_yx : y < x := by change y.val < x.val; omega
              have hnostr := (kreweras_same_iff_no_straddle T.1 y x hlt_yx).mp ⟨B, hB_mem, hy, hx⟩
              have hx_rs : x ∈ rightSpineSet T.1 := by
                rw [mem_rightSpineSet_iff]; intro A hA
                rcases hnostr A hA with h1' | h2'
                · exact Or.inl fun z hz => (h1' z hz).2
                · rw [hblk_T] at hA
                  rcases Finset.mem_union.mp hA with hA1 | hA2
                  · obtain ⟨A₀, _, rfl⟩ := Finset.mem_image.mp hA1
                    exact Or.inl fun z hz => by
                      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
                      change w.val < x.val; omega
                  · obtain ⟨A₀, _, rfl⟩ := Finset.mem_image.mp hA2
                    exact Or.inr fun z hz => by
                      rcases h2' z hz with hltz | hgez
                      · exfalso; obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
                        have : (k₁ + 1) + w.val < y.val := hltz; omega
                      · exact hgez
              exact hx_nrs hx_rs
            let y₂ : Fin (k₂ + 1) := ⟨y.val - (k₁ + 1), by have hy_lt : y.val < (k₁ + 1) + (k₂ + 1) := y.isLt; omega⟩
            have hy_eq : y = Fin.natAdd (k₁ + 1) y₂ := Fin.ext (by simp [y₂]; omega)
            obtain ⟨B', hB', h1', h2'⟩ := (hsame2 x₂ y₂).mp ⟨B, hB_mem, hx_eq ▸ hx, hy_eq ▸ hy⟩
            have hB'eq : B' = B₂ := by
              by_contra hne
              exact Finset.disjoint_left.mp (pairwise_disjoint_of_mem_ne hspec2.2.2.1 hB' hB₂ hne) h1' hx₂B₂
            exact ⟨y₂, hB'eq ▸ h2', hy_eq.symm⟩
      · rintro (⟨B₁, hB₁, rfl⟩ | ⟨B₂, hB₂, rfl⟩)
        · obtain ⟨x₁, hx₁⟩ := hspec1.1 B₁ hB₁
          obtain ⟨B, hB, hxB⟩ := hspec.2.2.2.1 (Fin.castAdd (k₂ + 1) x₁)
          have hB_core : B ∈ krewerasBlocksCore T.1 := by
            rcases List.mem_append.mp hB with hc | hr
            · exact hc
            · exfalso; rw [List.mem_singleton.mp hr, hrs_eq] at hxB
              rcases Finset.mem_union.mp hxB with h1' | h2'
              · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h1'
                have hz1 : z = x₁ := Fin.castAdd_injective (k₁ + 1) (k₂ + 1) heq
                exact Finset.disjoint_left.mp (hdj_rs1 B₁ hB₁) hx₁ (hz1 ▸ hz)
              · obtain ⟨z, _, heq⟩ := Finset.mem_image.mp h2'
                have := congrArg Fin.val heq; simp at this; omega
          have hBeq : B = B₁.image (Fin.castAdd (k₂ + 1)) := by
            ext y; simp only [Finset.mem_image]
            constructor
            · intro hy
              have hyv : y.val < k₁ + 1 := by
                by_contra hge
                have hlt_xy : Fin.castAdd (k₂ + 1) x₁ < y := by change x₁.val < y.val; omega
                have hnostr := (kreweras_same_iff_no_straddle T.1 _ y hlt_xy).mp ⟨B, hB, hxB, hy⟩
                have hx_rs : Fin.castAdd (k₂ + 1) x₁ ∈ rightSpineSet T.1 := by
                  rw [mem_rightSpineSet_iff]; intro A hA
                  rcases hnostr A hA with h1' | h2'
                  · exact Or.inr fun z hz => (h1' z hz).1
                  · rw [hblk_T] at hA
                    rcases Finset.mem_union.mp hA with hA1 | hA2
                    · obtain ⟨A₀, _, rfl⟩ := Finset.mem_image.mp hA1
                      exact Or.inl fun z hz => by
                        rcases h2' z hz with hltz | hgez
                        · exact hltz
                        · exfalso; obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
                          have : y.val ≤ w.val := hgez; omega
                    · obtain ⟨A₀, _, rfl⟩ := Finset.mem_image.mp hA2
                      exact Or.inr fun z hz => by
                        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz; change x₁.val ≤ (k₁ + 1) + w.val; omega
                exact Finset.disjoint_left.mp (hdj_rs B hB_core) hxB hx_rs
              let y₁ : Fin (k₁ + 1) := ⟨y.val, hyv⟩
              have hy₁_eq : Fin.castAdd (k₂ + 1) y₁ = y := Fin.ext rfl
              obtain ⟨B', hB', h1', h2'⟩ := (hsame1 x₁ y₁).mp ⟨B, hB, hxB, by rw [hy₁_eq]; exact hy⟩
              have hB'eq : B' = B₁ := by
                by_contra hne
                exact Finset.disjoint_left.mp (pairwise_disjoint_of_mem_ne hspec1.2.2.1 hB' (List.mem_append.mpr (Or.inl hB₁)) hne) h1' hx₁
              exact ⟨y₁, hB'eq ▸ h2', Fin.ext rfl⟩
            · rintro ⟨z, hz, rfl⟩
              obtain ⟨B', hB', h1', h2'⟩ := (hsame1 x₁ z).mpr ⟨B₁, List.mem_append.mpr (Or.inl hB₁), hx₁, hz⟩
              have hB'eq : B' = B := by
                by_contra hne
                exact Finset.disjoint_left.mp (pairwise_disjoint_of_mem_ne hspec.2.2.1 hB' hB hne) h1' hxB
              exact hB'eq ▸ h2'
          exact hBeq ▸ hB_core
        · obtain ⟨x₂, hx₂⟩ := hspec2.1 B₂ hB₂
          obtain ⟨B, hB, hxB⟩ := hspec.2.2.2.1 (Fin.natAdd (k₁ + 1) x₂)
          have hB_core : B ∈ krewerasBlocksCore T.1 := by
            rcases List.mem_append.mp hB with hc | hr
            · exact hc
            · exfalso; rw [List.mem_singleton.mp hr, hrs_eq] at hxB
              rcases Finset.mem_union.mp hxB with h1' | h2'
              · obtain ⟨z, _, heq⟩ := Finset.mem_image.mp h1'
                have := congrArg Fin.val heq; simp at this; omega
              · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h2'
                have hz2 : z = x₂ := Fin.natAdd_injective (k₂ + 1) (k₁ + 1) heq
                exact Finset.disjoint_left.mp (hdj_rs2 B₂ hB₂) hx₂ (hz2 ▸ hz)
          have hBeq : B = B₂.image (Fin.natAdd (k₁ + 1)) := by
            ext y; simp only [Finset.mem_image]
            constructor
            · intro hy
              have hyv : k₁ + 1 ≤ y.val := by
                by_contra hlt
                have hlt_yx : y < Fin.natAdd (k₁ + 1) x₂ := by change y.val < (k₁ + 1) + x₂.val; omega
                have hnostr := (kreweras_same_iff_no_straddle T.1 y _ hlt_yx).mp ⟨B, hB, hy, hxB⟩
                have hx_rs : Fin.natAdd (k₁ + 1) x₂ ∈ rightSpineSet T.1 := by
                  rw [mem_rightSpineSet_iff]; intro A hA
                  rcases hnostr A hA with h1' | h2'
                  · exact Or.inl fun z hz => (h1' z hz).2
                  · rw [hblk_T] at hA
                    rcases Finset.mem_union.mp hA with hA1 | hA2
                    · obtain ⟨A₀, _, rfl⟩ := Finset.mem_image.mp hA1
                      exact Or.inl fun z hz => by
                        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz; change w.val < (k₁ + 1) + x₂.val; omega
                    · obtain ⟨A₀, _, rfl⟩ := Finset.mem_image.mp hA2
                      exact Or.inr fun z hz => by
                        rcases h2' z hz with hltz | hgez
                        · exfalso; obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
                          have : (k₁ + 1) + w.val < y.val := hltz; omega
                        · exact hgez
                exact Finset.disjoint_left.mp (hdj_rs B hB_core) hxB hx_rs
              let y₂ : Fin (k₂ + 1) := ⟨y.val - (k₁ + 1), by have hy_lt : y.val < (k₁ + 1) + (k₂ + 1) := y.isLt; omega⟩
              have hy_eq : y = Fin.natAdd (k₁ + 1) y₂ := Fin.ext (by simp [y₂]; omega)
              obtain ⟨B', hB', h1', h2'⟩ := (hsame2 x₂ y₂).mp ⟨B, hB, hxB, hy_eq ▸ hy⟩
              have hB'eq : B' = B₂ := by
                by_contra hne
                exact Finset.disjoint_left.mp (pairwise_disjoint_of_mem_ne hspec2.2.2.1 hB' (List.mem_append.mpr (Or.inl hB₂)) hne) h1' hx₂
              exact ⟨y₂, hB'eq ▸ h2', hy_eq.symm⟩
            · rintro ⟨z, hz, rfl⟩
              obtain ⟨B', hB', h1', h2'⟩ := (hsame2 x₂ z).mpr ⟨B₂, List.mem_append.mpr (Or.inl hB₂), hx₂, hz⟩
              have hB'eq : B' = B := by
                by_contra hne
                exact Finset.disjoint_left.mp (pairwise_disjoint_of_mem_ne hspec.2.2.1 hB' hB hne) h1' hxB
              exact hB'eq ▸ h2'
          exact hBeq ▸ hB_core
    -- Step 2d: Multiply core weights + rightSpineSet weight!
    have hdisj_core : Disjoint ((krewerasBlocksCore T₁).toFinset.image (Finset.image (Fin.castAdd (k₂ + 1))))
        ((krewerasBlocksCore T₂).toFinset.image (Finset.image (Fin.natAdd (k₁ + 1)))) := by
      rw [Finset.disjoint_left]; intro B h1' h2'
      obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp h1'
      obtain ⟨B₂, _, heq⟩ := Finset.mem_image.mp h2'
      obtain ⟨i, hi⟩ := hspec1.1 B₁ (List.mem_toFinset.mp hB₁)
      obtain ⟨j, _, hjeq⟩ := Finset.mem_image.mp (Finset.mem_of_subset heq.symm.le (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
      have := congrArg Fin.val hjeq; simp at this; omega
    have hcore_prod : ((krewerasBlocksCore T.1).map fun B => krewerasBlockWeight p xs B).prod =
        ((krewerasBlocksCore T₁).map fun B => krewerasBlockWeight p (fun i => xs (Fin.castAdd (k₂ + 1) i)) B).prod *
        ((krewerasBlocksCore T₂).map fun B => krewerasBlockWeight p (fun i => xs (Fin.natAdd (k₁ + 1) i)) B).prod := by
      rw [← List.prod_toFinset _ hcore_nd, ← List.prod_toFinset _ hcore_nd1, ← List.prod_toFinset _ hcore_nd2,
        hcore_eq, Finset.prod_union hdisj_core,
        Finset.prod_image (fun A _ B _ h => Finset.image_injective (Fin.castAdd_injective (k₁ + 1) (k₂ + 1)) h),
        Finset.prod_image (fun A _ B _ h => Finset.image_injective (Fin.natAdd_injective (k₂ + 1) (k₁ + 1)) h)]
      congr 1
      · refine Finset.prod_congr rfl fun B hB => ?_
        obtain ⟨i₀, hi₀⟩ := hspec1.1 B (List.mem_toFinset.mp hB)
        rw [krewerasBlockWeight_const_eq p xs (Fin.castAdd (k₂ + 1) i₀) (Finset.mem_image.mpr ⟨i₀, hi₀, rfl⟩),
          krewerasBlockWeight_const_eq p (fun i => xs (Fin.castAdd (k₂ + 1) i)) i₀ hi₀]
        simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      · refine Finset.prod_congr rfl fun B hB => ?_
        obtain ⟨i₀, hi₀⟩ := hspec2.1 B (List.mem_toFinset.mp hB)
        rw [krewerasBlockWeight_const_eq p xs (Fin.natAdd (k₁ + 1) i₀) (Finset.mem_image.mpr ⟨i₀, hi₀, rfl⟩),
          krewerasBlockWeight_const_eq p (fun i => xs (Fin.natAdd (k₁ + 1) i)) i₀ hi₀]
        simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    have h0_mem : (⟨0, by omega⟩ : Fin (k₁ + 1 + (k₂ + 1))) ∈ rightSpineSet T.1 := zero_mem_rightSpineSet' T.1
    have h0_mem1 : (0 : Fin (k₁ + 1)) ∈ rightSpineSet T₁ := zero_mem_rightSpineSet' T₁
    have h0_mem2 : (0 : Fin (k₂ + 1)) ∈ rightSpineSet T₂ := zero_mem_rightSpineSet' T₂
    have hrs_wt : krewerasBlockWeight p xs (rightSpineSet T.1) * ((p (xs ⟨0, by omega⟩) : ℝ) : ℂ) =
        krewerasBlockWeight p (fun i => xs (Fin.castAdd (k₂ + 1) i)) (rightSpineSet T₁) *
        krewerasBlockWeight p (fun i => xs (Fin.natAdd (k₁ + 1) i)) (rightSpineSet T₂) := by
      rw [krewerasBlockWeight_const_eq p xs ⟨0, by omega⟩ h0_mem,
        krewerasBlockWeight_const_eq p (fun i => xs (Fin.castAdd (k₂ + 1) i)) 0 h0_mem1,
        krewerasBlockWeight_const_eq p (fun i => xs (Fin.natAdd (k₁ + 1) i)) 0 h0_mem2]
      have hc1 : xs (Fin.castAdd (k₂ + 1) 0) = xs ⟨0, by omega⟩ := rfl
      have hc2 : xs (Fin.natAdd (k₁ + 1) 0) = xs ⟨0, by omega⟩ :=
        (congrArg xs (Fin.ext (by simp))).trans hxs_eq
      rw [hc1, hc2]
      have hiff : (∀ y ∈ rightSpineSet T.1, xs y = xs ⟨0, by omega⟩) ↔
          (∀ i ∈ rightSpineSet T₁, xs (Fin.castAdd (k₂ + 1) i) = xs ⟨0, by omega⟩) ∧
          (∀ i ∈ rightSpineSet T₂, xs (Fin.natAdd (k₁ + 1) i) = xs ⟨0, by omega⟩) := by
        rw [hrs_eq]
        simp only [Finset.mem_union, Finset.mem_image, or_imp, forall_and, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂]
      by_cases h1' : ∀ i ∈ rightSpineSet T₁, xs (Fin.castAdd (k₂ + 1) i) = xs ⟨0, by omega⟩ <;>
      by_cases h2' : ∀ i ∈ rightSpineSet T₂, xs (Fin.natAdd (k₁ + 1) i) = xs ⟨0, by omega⟩
      · rw [if_pos (hiff.mpr ⟨h1', h2'⟩), if_pos h1', if_pos h2']
      · rw [if_neg (fun h => h2' (hiff.mp h).2), if_pos h1', if_neg h2']; ring
      · rw [if_neg (fun h => h1' (hiff.mp h).1), if_neg h1', if_pos h2']
      · rw [if_neg (fun h => h1' (hiff.mp h).1), if_neg h1', if_neg h2']; ring
    simp only [krewerasBlocks, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
    rw [hcore_prod]
    calc ((krewerasBlocksCore T₁).map _).prod * ((krewerasBlocksCore T₂).map _).prod *
          krewerasBlockWeight p xs (rightSpineSet T.1) * ((p (xs ⟨0, by omega⟩) : ℝ) : ℂ)
        = ((krewerasBlocksCore T₁).map _).prod * ((krewerasBlocksCore T₂).map _).prod *
          (krewerasBlockWeight p xs (rightSpineSet T.1) * ((p (xs ⟨0, by omega⟩) : ℝ) : ℂ)) := by ring
      _ = ((krewerasBlocksCore T₁).map _).prod * ((krewerasBlocksCore T₂).map _).prod *
          (krewerasBlockWeight p (fun i => xs (Fin.castAdd (k₂ + 1) i)) (rightSpineSet T₁) *
           krewerasBlockWeight p (fun i => xs (Fin.natAdd (k₁ + 1) i)) (rightSpineSet T₂)) := by rw [hrs_wt]
      _ = _ := by ring

end NoncrossingKrewerasCut

end SixBirdsBH.Replica.Gravitational.WallChart




