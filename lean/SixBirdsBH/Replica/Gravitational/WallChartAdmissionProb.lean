import SixBirdsBH.Replica.Gravitational.WallChartAdmission
import SixBirdsBH.Replica.Gravitational.WallChartCondNC

/-!
# M4B.3 §4.3 Permanent Admission Probability, Pure-Cell Trace-Word Expansion, and Euler-Counted Schur Bounds

Implements §4.3 of the M4B.3 specification:
1. **Section 1 (Schur-Multiplier & Block Frobenius Inequalities):**
   - Rank-1 Schur bound `‖schurMulCLM (fun u v => f u * g v)‖ ≤ B₁ * B₂`,
   - Diagonal mask and off-diagonal mask bounds,
   - Entry-supremum Schur bound `‖schurMulCLM c‖ ≤ (card C)^2 * B`,
   - Block Frobenius / Hilbert–Schmidt bound `‖hsInner (rows A u v) (rows B u v)‖ ≤ √(n_u n_v) * ‖A‖ * ‖B‖`.
2. **Section 2 (Kreweras Block Partition & Euler-Counted Zero-`J₀`/Zero-`J`/Zero-`h` Cactus Schur Bounds):**
   - Proves the exact Euler formula `krewerasCount T = cumulantDegSum T + 1` for every `RootedCactus k` (`k ≥ 1`),
   - Constructs the exact disjoint partition `krewerasBlocks T` of `Fin k` and proves the `J₀`-free
     factorization of `condNCCactusVal / J₀` into `normCumulantArray` products times `nCell / D` weights,
   - Proves the universal rank-1 off-diagonal Schur norm bound `‖schurMulCLM M_T‖ ≤ 2` (independent
     of `J₀`, `J`, `D`, `h`, `perm`),
   - Derives `J₀, J, D, h`-independent Schur norm ceilings `A_native`, `G_native` for the `k = 4`
     and `k = 6` geodesic model matrices driven by `coarseMoment Q₀` with zero growing-resolution
     factor on `coarseArrayDiscrepancy`.
3. **Section 3 (Pure-Cell `k = 4`/`k = 6` Trace-Word Expansion & Calibration Telescoping):**
   - Expands `measA(Y, Z_Y)` and `measGamma(Z_Y, Z_Y)` into pure-cell `k = 4` and `k = 6`
     `wordTrace` sums weighted by `cellDressedTensor`,
   - Telescopes the calibration perturbation `Q_base - Y` on `goodAdmitted`.
4. **Section 4 (Universal `traceWord_concentration` Union Bound & Superpolynomial Decay on `effFactoryMeasure`):**
   - Proves `∃ A_star G_star > 0` (depending only on `lam, s`) such that for EVERY head schedule
     `hSeq : ℕ → ℕ` and EVERY `r : ℕ`,
     `D_i^r * Pr_{effFactoryMeasure}((goodAdmitted ∩ chartEventE (hSeq i) A_star G_star)^c) → 0`.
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
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open SixBirdsBH.Closure.Approximate.MeckesConcentration
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

set_option maxHeartbeats 1200000

local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
local instance {D : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩

/-! ### Section 1: Elementary Schur-Multiplier and Block Hilbert–Schmidt Inequalities -/

section SchurBounds

private theorem l2_opNorm_le_of_power' {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I J ℂ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : EuclideanSpace ℂ J, Joint.power (A *ᵥ fun j => x j) ≤ M ^ 2 * ‖x‖ ^ 2) :
    ‖A‖ ≤ M := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := I) (n := J)).trans
      LinearMap.toContinuousLinearMap A) x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    have hlhs : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := I) (n := J)).trans
        LinearMap.toContinuousLinearMap A) x‖ ^ 2 = Joint.power (A *ᵥ fun j => x j) := by
      simp only [EuclideanSpace.norm_sq_eq, Joint.power, Complex.normSq_eq_norm_sq]
      rfl
    rw [hlhs, mul_pow]
    exact h x
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg x))).mp hsq

/-- Rank-1 Schur multiplier norm bound: `‖schurMulCLM (fun u v => f u * g v)‖ ≤ B₁ * B₂`. -/
theorem schurMulCLM_rankOne_le {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (f g : C → ℂ) {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hf : ∀ u, ‖f u‖ ≤ B₁) (hg : ∀ v, ‖g v‖ ≤ B₂) :
    ‖schurMulCLM (E := E) (fun u v => f u * g v)‖ ≤ B₁ * B₂ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB₁ hB₂) fun A => ?_
  rw [schurMulCLM_apply]
  have heq : schurMul (E := E) (fun u v => f u * g v) A =
      Matrix.diagonal (fun p : Σ u, E u => f p.1) * A *
        Matrix.diagonal (fun q : Σ u, E u => g q.1) := by
    ext p q
    simp only [schurMul, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
    ring
  rw [heq]
  have hDf : ‖Matrix.diagonal (fun p : Σ u, E u => f p.1)‖ ≤ B₁ := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hB₁]; intro p; exact hf p.1
  have hDg : ‖Matrix.diagonal (fun q : Σ u, E u => g q.1)‖ ≤ B₂ := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hB₂]; intro q; exact hg q.1
  calc ‖Matrix.diagonal (fun p : Σ u, E u => f p.1) * A *
          Matrix.diagonal (fun q : Σ u, E u => g q.1)‖
      ≤ ‖Matrix.diagonal (fun p : Σ u, E u => f p.1) * A‖ *
          ‖Matrix.diagonal (fun q : Σ u, E u => g q.1)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Matrix.diagonal (fun p : Σ u, E u => f p.1)‖ * ‖A‖) *
          ‖Matrix.diagonal (fun q : Σ u, E u => g q.1)‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (B₁ * ‖A‖) * B₂ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hDf (norm_nonneg _)) hDg
          (norm_nonneg _) (mul_nonneg hB₁ (norm_nonneg _))
    _ = B₁ * B₂ * ‖A‖ := by ring

/-- Diagonal Schur multiplier norm bound: `‖schurMulCLM (fun u v => if u = v then d u else 0)‖ ≤ B`. -/
theorem schurMulCLM_diag_le {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (d : C → ℂ) {B : ℝ} (hB : 0 ≤ B) (hd : ∀ u, ‖d u‖ ≤ B) :
    ‖schurMulCLM (E := E) (fun u v => if u = v then d u else 0)‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun A => ?_
  rw [schurMulCLM_apply]
  refine l2_opNorm_le_of_power' _ (mul_nonneg hB (norm_nonneg A)) fun x => ?_
  let xu (u : C) : EuclideanSpace ℂ (Σ a, E a) :=
    WithLp.toLp 2 (fun q => if q.1 = u then x q else 0)
  have hsum_x : ∑ u : C, ‖xu u‖ ^ 2 = ‖x‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single q.1]
    · simp [xu]
    · intro u _ hu; simp [xu, hu.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrow_u : ∀ u : C,
      (∑ i : E u, Complex.normSq ((schurMul (E := E) (fun a b => if a = b then d a else 0) A *ᵥ
          fun q => x q) ⟨u, i⟩)) ≤ B ^ 2 * ‖A‖ ^ 2 * ‖xu u‖ ^ 2 := fun u => by
    have hpt : ∀ i : E u,
        (schurMul (E := E) (fun a b => if a = b then d a else 0) A *ᵥ fun q => x q) ⟨u, i⟩ =
          d u * (A *ᵥ fun q => xu u q) ⟨u, i⟩ := fun i => by
      simp only [Matrix.mulVec, dotProduct, schurMul, Matrix.of_apply, xu, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hqu : q.1 = u
      · simp [hqu, mul_assoc]
      · have huq : u ≠ q.1 := fun h => hqu h.symm
        simp [hqu, huq]
    have h1 : (∑ i : E u, Complex.normSq ((schurMul (E := E) (fun a b => if a = b then d a else 0) A *ᵥ
        fun q => x q) ⟨u, i⟩)) =
        Complex.normSq (d u) * ∑ i : E u, Complex.normSq ((A *ᵥ fun q => xu u q) ⟨u, i⟩) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [hpt i, map_mul]
    rw [h1]
    have hdu : Complex.normSq (d u) ≤ B ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) (hd u) 2
    have hsub : (∑ i : E u, Complex.normSq ((A *ᵥ fun q => xu u q) ⟨u, i⟩)) ≤
        Joint.power (A *ᵥ fun q => xu u q) := by
      unfold Joint.power
      rw [Fintype.sum_sigma]
      exact Finset.single_le_sum
        (f := fun v : C => ∑ i : E v, Complex.normSq ((A *ᵥ fun q => xu u q) ⟨v, i⟩))
        (fun v _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
        (Finset.mem_univ u)
    have hA : Joint.power (A *ᵥ fun q => xu u q) ≤ ‖A‖ ^ 2 * ‖xu u‖ ^ 2 := by
      have hmv := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A (xu u)) 2
      rw [mul_pow, EuclideanSpace.norm_sq_eq] at hmv
      simpa only [Joint.power, Complex.normSq_eq_norm_sq] using hmv
    calc Complex.normSq (d u) * ∑ i : E u, Complex.normSq ((A *ᵥ fun q => xu u q) ⟨u, i⟩)
        ≤ B ^ 2 * (‖A‖ ^ 2 * ‖xu u‖ ^ 2) :=
          mul_le_mul hdu (hsub.trans hA)
            (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (sq_nonneg B)
      _ = B ^ 2 * ‖A‖ ^ 2 * ‖xu u‖ ^ 2 := by ring
  unfold Joint.power
  rw [Fintype.sum_sigma]
  calc ∑ u : C, ∑ i : E u, Complex.normSq ((schurMul (E := E) (fun a b => if a = b then d a else 0) A *ᵥ
          fun q => x q) ⟨u, i⟩)
      ≤ ∑ u : C, B ^ 2 * ‖A‖ ^ 2 * ‖xu u‖ ^ 2 := Finset.sum_le_sum fun u _ => hrow_u u
    _ = B ^ 2 * ‖A‖ ^ 2 * ∑ u : C, ‖xu u‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = (B * ‖A‖) ^ 2 * ‖x‖ ^ 2 := by rw [hsum_x]; ring

/-- Off-diagonal masking Schur bound: `‖schurMulCLM (offDiag c)‖ ≤ ‖schurMulCLM c‖ + sup_u ‖c u u‖`. -/
theorem schurMulCLM_offDiag_bound {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (c : C → C → ℂ) {B : ℝ} (hB : 0 ≤ B) (hd : ∀ u, ‖c u u‖ ≤ B) :
    ‖schurMulCLM (E := E) (fun u v => if u ≠ v then c u v else 0)‖ ≤
      ‖schurMulCLM (E := E) c‖ + B := by
  have hsub : schurMulCLM (E := E) (fun u v => if u ≠ v then c u v else 0) =
      schurMulCLM (E := E) c - schurMulCLM (E := E) (fun u v => if u = v then c u u else 0) := by
    ext1 A; ext p q
    simp only [ContinuousLinearMap.sub_apply, schurMulCLM_apply, Matrix.sub_apply, schurMul,
      Matrix.of_apply]
    by_cases hpq : p.1 = q.1
    · simp [hpq]
    · simp [hpq]
  rw [hsub]
  have htri : ‖schurMulCLM (E := E) c - schurMulCLM (E := E) (fun u v => if u = v then c u u else 0)‖ ≤
      ‖schurMulCLM (E := E) c‖ + ‖schurMulCLM (E := E) (fun u v => if u = v then c u u else 0)‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (ContinuousLinearMap.opNorm_nonneg _)
      (ContinuousLinearMap.opNorm_nonneg _)) fun A => by
      rw [ContinuousLinearMap.sub_apply, add_mul]
      exact (norm_sub_le _ _).trans (add_le_add ((schurMulCLM (E := E) c).le_opNorm A)
        ((schurMulCLM (E := E) (fun u v => if u = v then c u u else 0)).le_opNorm A))
  exact htri.trans (add_le_add le_rfl (schurMulCLM_diag_le (E := E) (fun u => c u u) hB hd))

/-- Linearity of `schurMulCLM` over finite sums. -/
theorem schurMulCLM_finset_sum {ι C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (s : Finset ι) (f : ι → C → C → ℂ) :
    schurMulCLM (E := E) (fun u v => ∑ i ∈ s, f i u v) =
      ∑ i ∈ s, schurMulCLM (E := E) (f i) := by
  ext1 A; ext p q
  simp only [schurMulCLM_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    Matrix.sum_apply, schurMul, Matrix.of_apply, Finset.sum_mul]

/-- Entry-supremum Schur multiplier bound: `‖schurMulCLM c‖ ≤ (card C)^2 * sup ‖c u v‖`. -/
theorem schurMulCLM_entry_le {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (c : C → C → ℂ) {B : ℝ} (hB : 0 ≤ B) (hc : ∀ u v, ‖c u v‖ ≤ B) :
    ‖schurMulCLM (E := E) c‖ ≤ (Fintype.card C : ℝ) ^ 2 * B := by
  have hdecomp : c = fun u v => ∑ a : C, ∑ b : C,
      (if u = a then c a b else 0) * (if v = b then (1 : ℂ) else 0) := by
    funext u v
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha; refine Finset.sum_eq_zero fun b _ => ?_; simp [ha.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hdecomp, schurMulCLM_finset_sum]
  refine (norm_sum_le (Finset.univ : Finset C) (fun a =>
    schurMulCLM (E := E) (fun u v => ∑ b : C,
      (if u = a then c a b else 0) * (if v = b then (1 : ℂ) else 0)))).trans ?_
  calc ∑ a : C, ‖schurMulCLM (E := E) (fun u v => ∑ b : C,
          (if u = a then c a b else 0) * (if v = b then (1 : ℂ) else 0))‖
      ≤ ∑ a : C, ∑ b : C, B := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [schurMulCLM_finset_sum]
        refine (norm_sum_le (Finset.univ : Finset C) (fun b =>
          schurMulCLM (E := E) (fun u v =>
            (if u = a then c a b else 0) * (if v = b then (1 : ℂ) else 0)))).trans
          (Finset.sum_le_sum fun b _ => ?_)
        have h1 := schurMulCLM_rankOne_le (E := E)
          (fun u => if u = a then c a b else 0) (fun v => if v = b then (1 : ℂ) else 0)
          hB zero_le_one
          (fun u => by dsimp only; split_ifs <;> simp [hc a b, hB])
          (fun v => by dsimp only; split_ifs <;> simp)
        simpa using h1
    _ = (Fintype.card C : ℝ) ^ 2 * B := by simp [sq]; ring

/-- Scalar scaling of `schurMulCLM` by a complex constant `z : ℂ`. -/
theorem schurMulCLM_const_mul_le {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (z : ℂ) (c : C → C → ℂ) :
    ‖schurMulCLM (E := E) (fun u v => z * c u v)‖ ≤ ‖z‖ * ‖schurMulCLM (E := E) c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg z) (ContinuousLinearMap.opNorm_nonneg _)) fun A => ?_
  rw [schurMulCLM_apply]
  have heq : schurMul (E := E) (fun u v => z * c u v) A = z • schurMul (E := E) c A := by
    ext p q; simp [schurMul, mul_assoc]
  rw [heq, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((schurMulCLM (E := E) c).le_opNorm A) (norm_nonneg z)

/-- Frobenius norm squared of a block `Joint.rows A u v` is bounded by `min(n_u, n_v) * ‖A‖^2`. -/
theorem mass_rows_le_size_mul_opNorm_sq {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (A : Matrix (Σ a, E a) (Σ a, E a) ℂ) (u v : C) :
    Joint.mass (Joint.rows A u v) ≤ Joint.size (E v) * ‖A‖ ^ 2 ∧
    Joint.mass (Joint.rows A u v) ≤ Joint.size (E u) * ‖A‖ ^ 2 := by
  have hcol : ∀ (M : Matrix (Σ a, E a) (Σ a, E a) ℂ) (a b : C),
      Joint.mass (Joint.rows M a b) ≤ Joint.size (E b) * ‖M‖ ^ 2 := fun M a b => by
    have hmass : Joint.mass (Joint.rows M a b) =
        ∑ j : E b, ∑ i : E a, ‖M ⟨a, i⟩ ⟨b, j⟩‖ ^ 2 := by
      simp only [Joint.mass, Joint.gram, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Joint.rows, Matrix.submatrix_apply, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      change (M ⟨a, i⟩ ⟨b, j⟩ * (starRingEnd ℂ) (M ⟨a, i⟩ ⟨b, j⟩)).re = ‖M ⟨a, i⟩ ⟨b, j⟩‖ ^ 2
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hmass]
    have hcol_j : ∀ j : E b, ∑ i : E a, ‖M ⟨a, i⟩ ⟨b, j⟩‖ ^ 2 ≤ ‖M‖ ^ 2 := fun j => by
      let e : EuclideanSpace ℂ (Σ c, E c) :=
        WithLp.toLp 2 (fun q => if q = ⟨b, j⟩ then (1 : ℂ) else 0)
      have he_norm : ‖e‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (⟨b, j⟩ : Σ c, E c)]
        · simp [e]
        · intro q _ hq; simp [e, hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hmv := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec M e) 2
      rw [mul_pow, he_norm, mul_one, EuclideanSpace.norm_sq_eq] at hmv
      have hmul_eq : ∀ p : Σ c, E c, (M *ᵥ e.ofLp) p = M p ⟨b, j⟩ := fun p => by
        simp only [Matrix.mulVec, dotProduct, e]
        rw [Finset.sum_eq_single (⟨b, j⟩ : Σ c, E c)]
        · simp
        · intro q _ hq; simp [hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hle : (∑ i : E a, ‖M ⟨a, i⟩ ⟨b, j⟩‖ ^ 2) ≤
          ∑ p : Σ c, E c, ‖(M *ᵥ e.ofLp) p‖ ^ 2 := by
        rw [Fintype.sum_sigma]
        refine (Finset.sum_congr rfl fun i _ => by rw [← hmul_eq]).trans_le ?_
        exact Finset.single_le_sum
          (f := fun c : C => ∑ i : E c, ‖(M *ᵥ e.ofLp) ⟨c, i⟩‖ ^ 2)
          (fun c _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ a)
      exact hle.trans hmv
    calc ∑ j : E b, ∑ i : E a, ‖M ⟨a, i⟩ ⟨b, j⟩‖ ^ 2
        ≤ ∑ _j : E b, ‖M‖ ^ 2 := Finset.sum_le_sum fun j _ => hcol_j j
      _ = Joint.size (E b) * ‖M‖ ^ 2 := by simp [Joint.size]
  refine ⟨hcol A u v, ?_⟩
  have h1 := hcol Aᴴ v u
  have hrows : Joint.rows Aᴴ v u = (Joint.rows A u v)ᴴ := by
    ext j i; simp [Joint.rows, Matrix.conjTranspose_apply]
  have hmass_adj : Joint.mass (Joint.rows A u v)ᴴ = Joint.mass (Joint.rows A u v) := by
    have ht := congrArg Complex.re (Matrix.trace_mul_comm (Joint.rows A u v)ᴴ (Joint.rows A u v))
    simpa only [Joint.mass, Joint.gram, Matrix.conjTranspose_conjTranspose] using ht
  rw [hrows, hmass_adj, Matrix.l2_opNorm_conjTranspose] at h1
  exact h1

/-- Block Hilbert–Schmidt Cauchy–Schwarz bound:
`‖hsInner (Joint.rows A u v) (Joint.rows B u v)‖ ≤ √(n_u n_v) * ‖A‖ * ‖B‖`. -/
theorem hsInner_rows_le_sqrt_size {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (A B : Matrix (Σ a, E a) (Σ a, E a) ℂ) (u v : C) :
    ‖hsInner (Joint.rows A u v) (Joint.rows B u v)‖ ≤
      Real.sqrt (Joint.size (E u) * Joint.size (E v)) * ‖A‖ * ‖B‖ := by
  have hcs : ‖hsInner (Joint.rows A u v) (Joint.rows B u v)‖ ≤
      Real.sqrt (Joint.mass (Joint.rows A u v)) * Real.sqrt (Joint.mass (Joint.rows B u v)) := by
    unfold hsInner
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have h1 : ‖∑ j : E v, ∑ i : E u, star (Joint.rows A u v i j) * Joint.rows B u v i j‖ ≤
        ∑ p : E v × E u, ‖Joint.rows A u v p.2 p.1‖ * ‖Joint.rows B u v p.2 p.1‖ := by
      rw [← Fintype.sum_prod_type']
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [norm_mul, norm_star]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (E v × E u))
      (fun p => ‖Joint.rows A u v p.2 p.1‖) (fun p => ‖Joint.rows B u v p.2 p.1‖)
    have hm_eq : ∀ M : Matrix (E u) (E v) ℂ,
        (∑ p : E v × E u, ‖M p.2 p.1‖ ^ 2) = Joint.mass M := fun M => by
      rw [Fintype.sum_prod_type (fun p : E v × E u => ‖M p.2 p.1‖ ^ 2), Finset.sum_comm]
      simp only [Joint.mass, Joint.gram, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change ‖M i j‖ ^ 2 = (M i j * (starRingEnd ℂ) (M i j)).re
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hm_eq, hm_eq] at h2
    have hnn : 0 ≤ ∑ p : E v × E u, ‖Joint.rows A u v p.2 p.1‖ * ‖Joint.rows B u v p.2 p.1‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc ‖∑ j : E v, ∑ i : E u, star (Joint.rows A u v i j) * Joint.rows B u v i j‖
        ≤ Real.sqrt ((∑ p : E v × E u, ‖Joint.rows A u v p.2 p.1‖ * ‖Joint.rows B u v p.2 p.1‖) ^ 2) :=
          h1.trans_eq (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (Joint.mass (Joint.rows A u v) * Joint.mass (Joint.rows B u v)) :=
          Real.sqrt_le_sqrt h2
      _ = Real.sqrt (Joint.mass (Joint.rows A u v)) * Real.sqrt (Joint.mass (Joint.rows B u v)) :=
          Real.sqrt_mul (by rw [← hm_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  have hA := (mass_rows_le_size_mul_opNorm_sq A u v).2
  have hB := (mass_rows_le_size_mul_opNorm_sq B u v).1
  have hA' : Real.sqrt (Joint.mass (Joint.rows A u v)) ≤ Real.sqrt (Joint.size (E u)) * ‖A‖ := by
    calc Real.sqrt (Joint.mass (Joint.rows A u v))
        ≤ Real.sqrt (Joint.size (E u) * ‖A‖ ^ 2) := Real.sqrt_le_sqrt hA
      _ = Real.sqrt (Joint.size (E u)) * ‖A‖ := by
          rw [Real.sqrt_mul (by unfold Joint.size; exact Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg A)]
  have hB' : Real.sqrt (Joint.mass (Joint.rows B u v)) ≤ Real.sqrt (Joint.size (E v)) * ‖B‖ := by
    calc Real.sqrt (Joint.mass (Joint.rows B u v))
        ≤ Real.sqrt (Joint.size (E v) * ‖B‖ ^ 2) := Real.sqrt_le_sqrt hB
      _ = Real.sqrt (Joint.size (E v)) * ‖B‖ := by
          rw [Real.sqrt_mul (by unfold Joint.size; exact Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg B)]
  calc ‖hsInner (Joint.rows A u v) (Joint.rows B u v)‖
      ≤ (Real.sqrt (Joint.size (E u)) * ‖A‖) * (Real.sqrt (Joint.size (E v)) * ‖B‖) :=
        hcs.trans (mul_le_mul hA' hB' (Real.sqrt_nonneg _) (by positivity))
    _ = (Real.sqrt (Joint.size (E u)) * Real.sqrt (Joint.size (E v))) * ‖A‖ * ‖B‖ := by ring
    _ = Real.sqrt (Joint.size (E u) * Joint.size (E v)) * ‖A‖ * ‖B‖ := by
        rw [← Real.sqrt_mul (by unfold Joint.size; exact Nat.cast_nonneg _)]

end SchurBounds

/-! ### Section 2: Kreweras Block Partition & Euler-Counted Zero-`J₀`/Zero-`J`/Zero-`h` Cactus Schur Bounds -/

section EulerCactusSchur

/-- Number of Kreweras blocks of a rooted cactus `T : RootedCactus k`. -/
def krewerasCount : {k : ℕ} → RootedCactus k → ℕ
  | 0, RootedCactus.empty => 0
  | _ + 1, RootedCactus.node V _ children =>
      ∑ s : Fin V.card, if 0 < gapLen V s then krewerasCount (children s) else 1

/-- Sum of `(|B| - 1)` over all noncrossing blocks `B` of a rooted cactus `T : RootedCactus k`. -/
def cumulantDegSum : {k : ℕ} → RootedCactus k → ℕ
  | 0, RootedCactus.empty => 0
  | _ + 1, RootedCactus.node V _ children =>
      (V.card - 1) + ∑ s : Fin V.card, if 0 < gapLen V s then cumulantDegSum (children s) else 0

/-- **Exact Euler Formula for Noncrossing Partitions (`|K(π)| = ∑_{B ∈ π} (|B| - 1) + 1`):**
holds for every `RootedCactus k` with `k ≥ 1`. -/
theorem krewerasCount_eq_cumulantDegSum_add_one :
    ∀ {k : ℕ} (_hk : 0 < k) (T : RootedCactus k),
      krewerasCount T = cumulantDegSum T + 1
  | 0, hk, _ => (Nat.lt_irrefl 0 hk).elim
  | _ + 1, _, RootedCactus.node V h0 children => by
    unfold krewerasCount cumulantDegSum
    have hVpos : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
    have hterm : ∀ s : Fin V.card,
        (if 0 < gapLen V s then krewerasCount (children s) else 1) =
          (if 0 < gapLen V s then cumulantDegSum (children s) else 0) + 1 := fun s => by
      split_ifs with hpos
      · exact krewerasCount_eq_cumulantDegSum_add_one hpos (children s)
      · rfl
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    omega

/-- Embed a gap index `i : Fin (gapLen V s)` back into `Fin k`. -/
def gapEmbed {k : ℕ} (V : Finset (Fin k)) (s : Fin V.card) (i : Fin (gapLen V s)) : Fin k :=
  ⟨(outerIdx V s).val + 1 + i.val, by
    have h1 := i.isLt
    have h2 := gapEnd_le V s
    unfold gapLen gapStart at h1
    omega⟩

theorem gapEmbed_injective {k : ℕ} (V : Finset (Fin k)) (s : Fin V.card) :
    Function.Injective (gapEmbed V s) := fun i j hij => by
  have hv := congrArg Fin.val hij
  simp only [gapEmbed] at hv
  exact Fin.ext (by omega)

theorem gapWord_eq_comp_gapEmbed {k J₀ J : ℕ} (V : Finset (Fin k))
    (w : Fin k → WordFactor J₀ J) (s : Fin V.card) (i : Fin (gapLen V s)) :
    gapWord V w s i = w (gapEmbed V s i) := by
  rfl

/-- Right-spine Kreweras block `C_0(T)` as a `Finset (Fin k)`. -/
def rightSpineSet : {k : ℕ} → RootedCactus k → Finset (Fin k)
  | 0, RootedCactus.empty => ∅
  | k + 1, RootedCactus.node V h0 children =>
      let hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
      let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
      if 0 < gapLen V sLast then
        insert ⟨0, Nat.succ_pos k⟩ ((rightSpineSet (children sLast)).image (gapEmbed V sLast))
      else
        {⟨0, Nat.succ_pos k⟩}

/-- Non-right-spine Kreweras blocks of `T : RootedCactus k` (matching `condNCCactusCore`). -/
def krewerasBlocksCore : {k : ℕ} → RootedCactus k → List (Finset (Fin k))
  | 0, RootedCactus.empty => []
  | k + 1, RootedCactus.node V h0 children =>
      let hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
      let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
      ((List.finRange V.card).erase sLast).flatMap (fun s =>
        if hs : s.val + 1 < V.card then
          let idxR : Fin (k + 1) := outerIdx V ⟨s.val + 1, hs⟩
          if 0 < gapLen V s then
            ((krewerasBlocksCore (children s)).map fun B => B.image (gapEmbed V s)) ++
            [(rightSpineSet (children s)).image (gapEmbed V s) ∪ {idxR}]
          else
            [{idxR}]
        else []) ++
      (if 0 < gapLen V sLast then
        (krewerasBlocksCore (children sLast)).map fun B => B.image (gapEmbed V sLast)
      else [])

/-- Complete Kreweras block partition of `Fin k` for `T : RootedCactus k`. -/
def krewerasBlocks {k : ℕ} (T : RootedCactus k) : List (Finset (Fin k)) :=
  match k, T with
  | 0, RootedCactus.empty => []
  | _ + 1, T => krewerasBlocksCore T ++ [rightSpineSet T]

/-- `FactorProd` product of all indices in a `Finset (Fin k)`. -/
def blockFactorProd {k J₀ J : ℕ} (w : Fin k → WordFactor J₀ J) (B : Finset (Fin k)) :
    FactorProd J₀ J :=
  B.toList.foldl (fun acc i => FactorProd.mul acc (.elem (w i))) .one

/-- Product of `normCumulantArray J₀ m |B| (αs|_B)` over all blocks of `T : RootedCactus k`. -/
def cumulantProd (J₀ : ℕ) (m : List (Fin J₀) → ℂ) :
    {k : ℕ} → RootedCactus k → (Fin k → Fin J₀) → ℂ
  | 0, RootedCactus.empty, _ => 1
  | _ + 1, RootedCactus.node V _ children, αs =>
      normCumulantArray J₀ m V.card (outerBlockLabels V αs) *
      ∏ s : Fin V.card,
        if 0 < gapLen V s then
          cumulantProd J₀ m (children s) (fun i => αs (gapEmbed V s i))
        else 1

/-- Indicator weight `p(xs rep)` if `xs` is constant on nonempty `B`, else `0`. -/
def krewerasBlockWeight {k : ℕ} {C : Type*} [DecidableEq C] (p : C → ℝ)
    (xs : Fin k → C) (B : Finset (Fin k)) : ℂ :=
  if hne : B.Nonempty then
    if ∀ i ∈ B, ∀ j ∈ B, xs i = xs j then
      ((p (xs hne.choose) : ℝ) : ℂ)
    else 0
  else 1

theorem krewerasBlockWeight_const_eq {k : ℕ} {C : Type*} [DecidableEq C] (p : C → ℝ)
    (xs : Fin k → C) {B : Finset (Fin k)} (i₀ : Fin k) (hi₀ : i₀ ∈ B) :
    krewerasBlockWeight p xs B =
      if ∀ i ∈ B, xs i = xs i₀ then ((p (xs i₀) : ℝ) : ℂ) else 0 := by
  have hne : B.Nonempty := ⟨i₀, hi₀⟩
  unfold krewerasBlockWeight
  rw [dif_pos hne]
  by_cases hc : ∀ i ∈ B, xs i = xs i₀
  · have hc2 : ∀ i ∈ B, ∀ j ∈ B, xs i = xs j := fun i hi j hj => (hc i hi).trans (hc j hj).symm
    rw [if_pos hc2, if_pos hc, hc hne.choose hne.choose_spec]
  · have hc2 : ¬ ∀ i ∈ B, ∀ j ∈ B, xs i = xs j := fun h => hc fun i hi => h i hi i₀ hi₀
    rw [if_neg hc2, if_neg hc]

theorem factorProd_foldl_joint {k J₀ J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (xs : Fin k → Fin J₀ × Fin J) :
    ∀ (L : List (Fin k)) (acc : FactorProd J₀ J),
      FactorProd.weight n₀ nCell
        (L.foldl (fun a i => FactorProd.mul a (.elem (.joint (xs i)))) acc) =
      match acc with
      | .zero => 0
      | .one =>
        match L with
        | [] => 1
        | i₀ :: rest =>
          if ∀ j ∈ rest, xs j = xs i₀ then ((nCell (xs i₀) / (n₀ : ℝ) : ℝ) : ℂ) else 0
      | .elem (.joint u) =>
        if ∀ j ∈ L, xs j = u then ((nCell u / (n₀ : ℝ) : ℝ) : ℂ) else 0
      | .elem (.old α) =>
        match L with
        | [] => 1
        | i₀ :: rest =>
          if (xs i₀).1 = α ∧ ∀ j ∈ rest, xs j = xs i₀ then ((nCell (xs i₀) / (n₀ : ℝ) : ℝ) : ℂ) else 0
  | [], acc => by
    cases acc with
    | one => simp [FactorProd.weight]
    | zero => simp [FactorProd.weight]
    | elem f =>
      cases f with
      | old α => simp [FactorProd.weight]
      | joint u => simp [FactorProd.weight]
  | i₀ :: rest, acc => by
    simp only [List.foldl_cons]
    have ih := factorProd_foldl_joint n₀ nCell xs rest (FactorProd.mul acc (.elem (.joint (xs i₀))))
    rw [ih]
    cases acc with
    | zero => simp [FactorProd.mul]
    | one => simp only [FactorProd.mul, FactorProd.one_mul]
    | elem f =>
      cases f with
      | joint u =>
        simp only [FactorProd.mul, mulWordFactor]
        by_cases hiu : u = xs i₀
        · subst hiu
          simp only [↓reduceIte, List.mem_cons, forall_eq_or_imp, true_and]
        · have hui : xs i₀ ≠ u := fun h => hiu h.symm
          simp [hiu, hui]
      | old α =>
        simp only [FactorProd.mul, mulWordFactor]
        by_cases hα : α = (xs i₀).1
        · rw [if_pos hα]; simp [hα.symm]
        · rw [if_neg hα]
          have hα' : (xs i₀).1 ≠ α := fun h => hα h.symm
          simp [hα']

theorem factorProd_weight_of_finset_joint {k J₀ J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (xs : Fin k → Fin J₀ × Fin J) (B : Finset (Fin k)) (hB : B.Nonempty) :
    FactorProd.weight n₀ nCell (blockFactorProd (fun i => .joint (xs i)) B) =
      krewerasBlockWeight (fun u => nCell u / (n₀ : ℝ)) xs B := by
  unfold blockFactorProd
  rw [factorProd_foldl_joint n₀ nCell xs B.toList .one]
  cases hL : B.toList with
  | nil =>
    obtain ⟨i₀, hi₀⟩ := hB
    have hmem : i₀ ∈ B.toList := Finset.mem_toList.mpr hi₀
    rw [hL] at hmem; exact (List.not_mem_nil hmem).elim
  | cons i₀ rest =>
    have hi₀ : i₀ ∈ B := Finset.mem_toList.mp (hL ▸ List.mem_cons_self)
    rw [krewerasBlockWeight_const_eq _ xs i₀ hi₀]
    have hiff : (∀ j ∈ rest, xs j = xs i₀) ↔ (∀ j ∈ B, xs j = xs i₀) := by
      constructor
      · intro h j hj
        have hmem : j ∈ i₀ :: rest := hL ▸ Finset.mem_toList.mpr hj
        rcases List.mem_cons.mp hmem with rfl | hrest
        · rfl
        · exact h j hrest
      · intro h j hj
        exact h j (Finset.mem_toList.mp (hL ▸ List.mem_cons_of_mem i₀ hj))
    simp [hiff]

theorem blockFactorProd_union {k J₀ J : ℕ} (w : Fin k → WordFactor J₀ J)
    (A B : Finset (Fin k)) :
    blockFactorProd w (A ∪ B) = FactorProd.mul (blockFactorProd w A) (blockFactorProd w B) := by
  have hfold_comm : ∀ (L : List (Fin k)) (acc : FactorProd J₀ J),
      L.foldl (fun a i => FactorProd.mul a (.elem (w i))) acc =
        FactorProd.mul acc (L.foldl (fun a i => FactorProd.mul a (.elem (w i))) .one) := by
    intro L
    induction L with
    | nil => intro acc; simp [FactorProd.mul_one]
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, FactorProd.one_mul]
      rw [ih (FactorProd.mul acc (.elem (w x))), ih (.elem (w x)), FactorProd.mul_assoc]
  have hidem : ∀ (f : WordFactor J₀ J), FactorProd.mul (.elem f) (.elem f) = .elem f := fun f => by
    cases f <;> simp [FactorProd.mul, mulWordFactor]
  have hmem_mul : ∀ (S : Finset (Fin k)) (x : Fin k), x ∈ S →
      FactorProd.mul (blockFactorProd w S) (.elem (w x)) = blockFactorProd w S := by
    intro S x hx
    have hL : x ∈ S.toList := Finset.mem_toList.mpr hx
    unfold blockFactorProd
    suffices ∀ (L : List (Fin k)), x ∈ L →
        FactorProd.mul (L.foldl (fun a i => FactorProd.mul a (.elem (w i))) .one) (.elem (w x)) =
          L.foldl (fun a i => FactorProd.mul a (.elem (w i))) .one from this S.toList hL
    intro L
    induction L with
    | nil => intro h; exact (List.not_mem_nil h).elim
    | cons y ys ih =>
      intro hmem
      simp only [List.foldl_cons, FactorProd.one_mul]
      rw [hfold_comm ys (.elem (w y))]
      rcases List.mem_cons.mp hmem with rfl | hys
      · rw [FactorProd.mul_comm (.elem (w x)) _, FactorProd.mul_assoc, hidem, FactorProd.mul_comm]
      · rw [FactorProd.mul_assoc, ih hys]
  have hinsert : ∀ (S : Finset (Fin k)) (x : Fin k),
      blockFactorProd w (insert x S) = FactorProd.mul (blockFactorProd w S) (.elem (w x)) := by
    intro S x
    by_cases hx : x ∈ S
    · rw [Finset.insert_eq_of_mem hx, hmem_mul S x hx]
    · have hperm : (insert x S).toList.Perm (x :: S.toList) := by
        rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
          (List.nodup_cons.mpr ⟨by simp [Finset.mem_toList, hx], Finset.nodup_toList _⟩)]
        intro a; simp [Finset.mem_toList]
      have hfold_perm : ∀ {L₁ L₂ : List (Fin k)}, L₁.Perm L₂ →
          ∀ acc : FactorProd J₀ J,
            L₁.foldl (fun a i => FactorProd.mul a (.elem (w i))) acc =
              L₂.foldl (fun a i => FactorProd.mul a (.elem (w i))) acc := by
        intro L₁ L₂ hp
        induction hp with
        | nil => intro _; rfl
        | cons a _ ih => intro acc; simp only [List.foldl_cons]; exact ih _
        | swap a b l =>
          intro acc
          simp only [List.foldl_cons]
          congr 1
          rw [FactorProd.mul_assoc, FactorProd.mul_comm (.elem (w b)) (.elem (w a)), ← FactorProd.mul_assoc]
        | trans _ _ ih1 ih2 => intro acc; exact (ih1 acc).trans (ih2 acc)
      unfold blockFactorProd
      rw [hfold_perm hperm .one, List.foldl_cons, FactorProd.one_mul, hfold_comm S.toList (.elem (w x)),
        FactorProd.mul_comm]
  induction B using Finset.induction_on with
  | empty => simp [blockFactorProd, FactorProd.mul_one]
  | insert x S hx ih =>
    rw [Finset.union_insert, hinsert, hinsert, ih, FactorProd.mul_assoc]

theorem blockFactorProd_singleton {k J₀ J : ℕ} (w : Fin k → WordFactor J₀ J) (i : Fin k) :
    blockFactorProd w {i} = .elem (w i) := by
  simp [blockFactorProd, FactorProd.one_mul]

theorem blockFactorProd_image_gapEmbed {k J₀ J : ℕ} (V : Finset (Fin k))
    (w : Fin k → WordFactor J₀ J) (s : Fin V.card) (B : Finset (Fin (gapLen V s))) :
    blockFactorProd w (B.image (gapEmbed V s)) = blockFactorProd (gapWord V w s) B := by
  induction B using Finset.induction_on with
  | empty => simp [blockFactorProd]
  | insert x S hx ih =>
    rw [Finset.image_insert]
    have h1 := blockFactorProd_union w {gapEmbed V s x} (S.image (gapEmbed V s))
    have h2 := blockFactorProd_union (gapWord V w s) {x} S
    rw [Finset.singleton_union] at h1 h2
    rw [h1, h2, blockFactorProd_singleton, blockFactorProd_singleton, ih, gapWord_eq_comp_gapEmbed]

theorem blockFactorProd_rightSpineSet {J₀ J : ℕ} :
    ∀ {k : ℕ} (T : RootedCactus k) (w : Fin k → WordFactor J₀ J),
      blockFactorProd w (rightSpineSet T) = rightSpineProd T w
  | 0, RootedCactus.empty, _ => by simp [rightSpineSet, rightSpineProd, blockFactorProd]
  | k + 1, RootedCactus.node V h0 children, w => by
    let hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
    let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
    rw [rightSpineSet, rightSpineProd]
    split_ifs with hpos
    · have h1 := blockFactorProd_union w {⟨0, Nat.succ_pos k⟩}
        ((rightSpineSet (children sLast)).image (gapEmbed V sLast))
      rw [Finset.singleton_union] at h1
      rw [h1, blockFactorProd_singleton, blockFactorProd_image_gapEmbed,
        blockFactorProd_rightSpineSet (children sLast) (gapWord V w sLast)]
    · exact blockFactorProd_singleton w ⟨0, Nat.succ_pos k⟩

theorem rightSpineSet_nonempty {k : ℕ} (T : RootedCactus (k + 1)) :
    (rightSpineSet T).Nonempty := by
  cases T with | node V h0 children =>
  rw [rightSpineSet]
  split_ifs
  · exact ⟨⟨0, Nat.succ_pos k⟩, Finset.mem_insert_self _ _⟩
  · exact Finset.singleton_nonempty _

/-- Helper: every `x ∈ V` is `outerIdx V t` for some `t`. -/
private theorem mem_V_exists_outerIdx {k : ℕ} (V : Finset (Fin k)) {x : Fin k} (hx : x ∈ V) :
    ∃ t : Fin V.card, outerIdx V t = x := by
  have hm : x ∈ outerSorted V := (Finset.mem_sort (· ≤ ·)).mpr hx
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hm
  exact ⟨i.cast (outerSorted_length V), by simp [outerIdx]⟩

private theorem finset_disjoint_image_of_inj {α β : Type*} [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {s t : Finset α} (h : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy1
  obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hy2
  exact Finset.disjoint_left.mp h ha ((hf hab) ▸ hb)

private theorem prod_flatMap_eq {α β : Type*} [CommMonoid β]
    (L : List α) (f : α → List β) :
    (L.flatMap f).prod = (L.map fun a => (f a).prod).prod := by
  induction L with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]

/-- Helper: `Fin (k + 1)` partitions into `V` and the gaps `gapEmbed V s '' univ`. -/
private theorem gapEmbed_mem_bounds {k : ℕ} (V : Finset (Fin (k + 1))) (s : Fin V.card)
    (i : Fin (gapLen V s)) :
    (outerIdx V s).val < (gapEmbed V s i).val ∧
    (∀ hs : s.val + 1 < V.card, (gapEmbed V s i).val < (outerIdx V ⟨s.val + 1, hs⟩).val) := by
  constructor
  · simp only [gapEmbed]; omega
  · intro hs
    have hi : i.val < gapEnd V s - gapStart V s - 1 := i.isLt
    unfold gapEnd gapStart at hi
    rw [dif_pos hs] at hi
    simp only [gapEmbed]; omega

private theorem gapEmbed_not_mem_V {k : ℕ} (V : Finset (Fin (k + 1))) (s : Fin V.card)
    (i : Fin (gapLen V s)) : gapEmbed V s i ∉ V := by
  intro hmem
  obtain ⟨t, ht⟩ := mem_V_exists_outerIdx V hmem
  have h1 := (gapEmbed_mem_bounds V s i).1
  have hgt : s < t := (outerIdx_strictMono V).lt_iff_lt.mp (by rw [← ht] at h1; exact h1)
  by_cases hs : s.val + 1 < V.card
  · have h2 := (gapEmbed_mem_bounds V s i).2 hs
    have hlt : t < ⟨s.val + 1, hs⟩ :=
      (outerIdx_strictMono V).lt_iff_lt.mp (by rw [← ht] at h2; exact h2)
    have : s.val < t.val := hgt
    have : t.val < s.val + 1 := hlt
    omega
  · have := t.isLt; have : s.val < t.val := hgt; omega

private theorem gapEmbed_disjoint {k : ℕ} (V : Finset (Fin (k + 1))) {s₁ s₂ : Fin V.card}
    (hne : s₁ ≠ s₂) (i₁ : Fin (gapLen V s₁)) (i₂ : Fin (gapLen V s₂)) :
    gapEmbed V s₁ i₁ ≠ gapEmbed V s₂ i₂ := by
  wlog hlt : s₁ < s₂ generalizing s₁ s₂ i₁ i₂
  · exact (this hne.symm i₂ i₁ (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  have hs₁ : s₁.val + 1 < V.card := by have := s₂.isLt; have : s₁.val < s₂.val := hlt; omega
  have h1 := (gapEmbed_mem_bounds V s₁ i₁).2 hs₁
  have h2 := (gapEmbed_mem_bounds V s₂ i₂).1
  have h3 : (outerIdx V ⟨s₁.val + 1, hs₁⟩).val ≤ (outerIdx V s₂).val := by
    have hle : (⟨s₁.val + 1, hs₁⟩ : Fin V.card) ≤ s₂ := Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt)
    exact (outerIdx_strictMono V).monotone hle
  intro heq
  have hv := congrArg Fin.val heq
  omega

/-- Every `x : Fin (k + 1)` either lies in `V` or lies in `gapEmbed V s '' univ` for some `s`. -/
private theorem mem_V_or_mem_gapEmbed {k : ℕ} (V : Finset (Fin (k + 1))) (h0 : ⟨0, Nat.succ_pos k⟩ ∈ V)
    (x : Fin (k + 1)) :
    x ∈ V ∨ ∃ (s : Fin V.card) (i : Fin (gapLen V s)), gapEmbed V s i = x := by
  by_cases hx : x ∈ V
  · left; exact hx
  · right
    -- Take the largest `s : Fin V.card` with `outerIdx V s < x`!
    let S : Finset (Fin V.card) := Finset.univ.filter fun s => (outerIdx V s).val < x.val
    have h0S : ⟨0, Finset.card_pos.mpr ⟨_, h0⟩⟩ ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have h0eq : (outerIdx V ⟨0, Finset.card_pos.mpr ⟨_, h0⟩⟩).val = 0 := by
        rw [outerIdx_zero_eq_zero V h0]
      rw [h0eq]
      by_contra hle
      have hx0 : x = ⟨0, Nat.succ_pos k⟩ := Fin.ext (Nat.eq_zero_of_not_pos hle)
      exact hx (hx0 ▸ h0)
    let s := S.max' ⟨_, h0S⟩
    have hs_mem : s ∈ S := Finset.max'_mem S ⟨_, h0S⟩
    have hs_lt : (outerIdx V s).val < x.val := (Finset.mem_filter.mp hs_mem).2
    have hdiff_lt : x.val - (outerIdx V s).val - 1 < gapLen V s := by
      unfold gapLen gapEnd gapStart
      split_ifs with hs1
      · have hnot : ⟨s.val + 1, hs1⟩ ∉ S := fun hm => by
          have hle := Finset.le_max' S _ hm
          have : s.val + 1 ≤ s.val := hle
          omega
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have hne : outerIdx V ⟨s.val + 1, hs1⟩ ≠ x := fun h => hx (h ▸ outerIdx_mem V _)
        have hne_val : (outerIdx V ⟨s.val + 1, hs1⟩).val ≠ x.val := fun h => hne (Fin.ext h)
        omega
      · have := x.isLt; omega
    refine ⟨s, ⟨x.val - (outerIdx V s).val - 1, hdiff_lt⟩, Fin.ext ?_⟩
    simp only [gapEmbed]
    omega

/-- **Complete Structural + Euler Factorization Theorem for `krewerasBlocksCore` and `krewerasBlocks`:**
for every `k ≥ 1` and `T : RootedCactus k`:
1. Every block in `krewerasBlocks T` is nonempty;
2. `krewerasBlocks T` has length `krewerasCount T`;
3. `krewerasBlocks T` is pairwise disjoint with union `Finset.univ`;
4. `condNCCactusCore` and `condNCCactusVal` factor exactly into `cumulantProd` and `blockFactorProd` weights! -/
theorem krewerasBlocksCore_spec :
    ∀ {k : ℕ} (T : RootedCactus (k + 1)),
      (∀ B ∈ krewerasBlocksCore T, B.Nonempty) ∧
      (krewerasBlocksCore T).length + 1 = krewerasCount T ∧
      (krewerasBlocksCore T ++ [rightSpineSet T]).Pairwise Disjoint ∧
      (∀ x : Fin (k + 1), ∃ B ∈ krewerasBlocksCore T ++ [rightSpineSet T], x ∈ B) ∧
      (∀ (J₀ J : ℕ) (hJ₀ : 0 < J₀) (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
          (m : List (Fin J₀) → ℂ) (w : Fin (k + 1) → WordFactor J₀ J),
        condNCCactusCore J₀ n₀ nCell m T w =
          ((J₀ : ℂ) ^ (cumulantDegSum T))⁻¹ *
          cumulantProd J₀ m T (fun i => (w i).oldLabel) *
          ((krewerasBlocksCore T).map fun B => FactorProd.weight n₀ nCell (blockFactorProd w B)).prod) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro T
    cases T with | node V h0 children =>
    let hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
    let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
    let slotList (s : Fin V.card) : List (Finset (Fin (k + 1))) :=
      if hs : s.val + 1 < V.card then
        let idxR : Fin (k + 1) := outerIdx V ⟨s.val + 1, hs⟩
        if 0 < gapLen V s then
          ((krewerasBlocksCore (children s)).map fun B => B.image (gapEmbed V s)) ++
          [(rightSpineSet (children s)).image (gapEmbed V s) ∪ {idxR}]
        else
          [{idxR}]
      else []
    let lastCore : List (Finset (Fin (k + 1))) :=
      if 0 < gapLen V sLast then
        (krewerasBlocksCore (children sLast)).map fun B => B.image (gapEmbed V sLast)
      else []
    have hcore_eq : krewerasBlocksCore (.node V h0 children) =
        ((List.finRange V.card).erase sLast).flatMap slotList ++ lastCore := rfl
    -- Helper: invoke IH on any positive-length child!
    have hih : ∀ (s : Fin V.card) (hpos : 0 < gapLen V s),
        (∀ B ∈ krewerasBlocksCore (children s), B.Nonempty) ∧
        (krewerasBlocksCore (children s)).length + 1 = krewerasCount (children s) ∧
        (krewerasBlocksCore (children s) ++ [rightSpineSet (children s)]).Pairwise Disjoint ∧
        (∀ x : Fin (gapLen V s), ∃ B ∈ krewerasBlocksCore (children s) ++ [rightSpineSet (children s)], x ∈ B) ∧
        (∀ (J₀ J : ℕ) (hJ₀ : 0 < J₀) (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
            (m : List (Fin J₀) → ℂ) (w : Fin (gapLen V s) → WordFactor J₀ J),
          condNCCactusCore J₀ n₀ nCell m (children s) w =
            ((J₀ : ℂ) ^ (cumulantDegSum (children s)))⁻¹ *
            cumulantProd J₀ m (children s) (fun i => (w i).oldLabel) *
            ((krewerasBlocksCore (children s)).map fun B => FactorProd.weight n₀ nCell (blockFactorProd w B)).prod) := by
      intro s hpos
      have hglt : gapLen V s < k + 1 := gapLen_lt V s
      have haux : ∀ (g : ℕ) (hg_lt : g < k + 1) (hg0 : 0 < g) (T' : RootedCactus g),
          (∀ B ∈ krewerasBlocksCore T', B.Nonempty) ∧
          (krewerasBlocksCore T').length + 1 = krewerasCount T' ∧
          (krewerasBlocksCore T' ++ [rightSpineSet T']).Pairwise Disjoint ∧
          (∀ x : Fin g, ∃ B ∈ krewerasBlocksCore T' ++ [rightSpineSet T'], x ∈ B) ∧
          (∀ (J₀ J : ℕ) (hJ₀ : 0 < J₀) (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
              (m : List (Fin J₀) → ℂ) (w : Fin g → WordFactor J₀ J),
            condNCCactusCore J₀ n₀ nCell m T' w =
              ((J₀ : ℂ) ^ (cumulantDegSum T'))⁻¹ *
              cumulantProd J₀ m T' (fun i => (w i).oldLabel) *
              ((krewerasBlocksCore T').map fun B => FactorProd.weight n₀ nCell (blockFactorProd w B)).prod) := by
        intro g hg_lt hg0 T'
        cases g with
        | zero => exact (Nat.lt_irrefl 0 hg0).elim
        | succ g' => exact ih g' (by omega) T'
      exact haux (gapLen V s) hglt hpos (children s)
    -- Helper: `List.finRange V.card` erased of `sLast` has Nodup and contains exactly `s ≠ sLast`
    have hlt_iff : ∀ s : Fin V.card, s ≠ sLast ↔ s.val + 1 < V.card := fun s => by
      constructor
      · intro hne
        have hnv : s.val ≠ V.card - 1 := fun h => hne (Fin.ext h)
        have := s.isLt; omega
      · intro hlt h; subst h; dsimp only [sLast] at hlt; omega
    have hnodup_er : ((List.finRange V.card).erase sLast).Nodup :=
      (List.nodup_finRange V.card).erase sLast
    have hmem_er : ∀ s : Fin V.card, s ∈ (List.finRange V.card).erase sLast ↔ s ≠ sLast := fun s => by
      rw [(List.nodup_finRange V.card).mem_erase_iff]; simp
    -- Helper: region ownership of every block in `slotList s`, `lastCore`, and `rightSpineSet`
    let region (s : Fin V.card) : Finset (Fin (k + 1)) :=
      (Finset.univ.image (gapEmbed V s)) ∪
      (if hs : s.val + 1 < V.card then {outerIdx V ⟨s.val + 1, hs⟩} else {⟨0, Nat.succ_pos k⟩})
    have hreg_disj : ∀ s₁ s₂ : Fin V.card, s₁ ≠ s₂ → Disjoint (region s₁) (region s₂) := fun s₁ s₂ hne => by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [region, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx₁ hx₂
      rcases hx₁ with ⟨i₁, rfl⟩ | hv₁
      · rcases hx₂ with ⟨i₂, h2⟩ | hv₂
        · exact gapEmbed_disjoint V hne i₁ i₂ h2.symm
        · split_ifs at hv₂ with hs₂
          · rw [Finset.mem_singleton] at hv₂
            exact gapEmbed_not_mem_V V s₁ i₁ (hv₂ ▸ outerIdx_mem V _)
          · rw [Finset.mem_singleton] at hv₂
            exact gapEmbed_not_mem_V V s₁ i₁ (hv₂ ▸ h0)
      · rcases hx₂ with ⟨i₂, h2⟩ | hv₂
        · split_ifs at hv₁ with hs₁
          · rw [Finset.mem_singleton] at hv₁
            exact gapEmbed_not_mem_V V s₂ i₂ (h2.trans hv₁ ▸ outerIdx_mem V _)
          · rw [Finset.mem_singleton] at hv₁
            exact gapEmbed_not_mem_V V s₂ i₂ (h2.trans hv₁ ▸ h0)
        · have hidx : ∀ (s : Fin V.card),
              x ∈ (if hs : s.val + 1 < V.card then ({outerIdx V ⟨s.val + 1, hs⟩} : Finset (Fin (k + 1)))
                   else {⟨0, Nat.succ_pos k⟩}) →
              x = outerIdx V (finCycNext s) := fun s hsx => by
            dsimp only [finCycNext]
            split_ifs at hsx with hs
            · rw [Finset.mem_singleton] at hsx
              have heq_f : (⟨(s.val + 1) % V.card, Nat.mod_lt _ hr⟩ : Fin V.card) = ⟨s.val + 1, hs⟩ :=
                Fin.ext (Nat.mod_eq_of_lt hs)
              rw [heq_f]; exact hsx
            · rw [Finset.mem_singleton] at hsx
              have hmod : (s.val + 1) % V.card = 0 := by
                have := s.isLt; rw [show s.val + 1 = V.card by omega, Nat.mod_self]
              have heq_f : (⟨(s.val + 1) % V.card, Nat.mod_lt _ hr⟩ : Fin V.card) = ⟨0, hr⟩ :=
                Fin.ext hmod
              rw [heq_f, outerIdx_zero_eq_zero V h0]; exact hsx
          have heq1 := hidx s₁ hv₁
          have heq2 := hidx s₂ hv₂
          have hfin : finCycNext s₁ = finCycNext s₂ :=
            (outerIdx_strictMono V).injective (heq1.symm.trans heq2)
          have := congrArg finCycPrev hfin
          simp only [finCycPrev_finCycNext] at this
          exact hne this
    have hslot_sub : ∀ s : Fin V.card, ∀ B ∈ slotList s, B ⊆ region s := fun s B hB => by
      dsimp only [slotList] at hB
      split_ifs at hB with hs hpos
      · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hB
        rcases hB with ⟨B₀, _, rfl⟩ | rfl
        · intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        · intro x hx
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hx
          rcases hx with ⟨i, _, rfl⟩ | rfl
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          · exact Finset.mem_union_right _ (by simp [hs])
      · simp only [List.mem_singleton] at hB; subst hB
        intro x hx; rw [Finset.mem_singleton] at hx; subst hx
        exact Finset.mem_union_right _ (by simp [hs])
      · simp at hB
    have hlast_sub : ∀ B ∈ lastCore ++ [rightSpineSet (.node V h0 children)], B ⊆ region sLast := by
      intro B hB
      have hnot : ¬ (sLast.val + 1 < V.card) := by dsimp only [sLast]; omega
      simp only [List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · dsimp only [lastCore] at hB
        split_ifs at hB with hpos
        · obtain ⟨B₀, _, rfl⟩ := List.mem_map.mp hB
          intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        · simp at hB
      · rw [rightSpineSet]
        split_ifs with hpos
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_union_right _ (by simp [hnot])
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx'
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        · intro x hx; rw [Finset.mem_singleton] at hx; subst hx
          exact Finset.mem_union_right _ (by simp [hnot])
    -- 1. Nonemptiness of every block in `krewerasBlocksCore`
    have h1_ne : ∀ B ∈ krewerasBlocksCore (.node V h0 children), B.Nonempty := by
      intro B hB
      rw [hcore_eq, List.mem_append, List.mem_flatMap] at hB
      rcases hB with ⟨s, _, hBs⟩ | hBl
      · dsimp only [slotList] at hBs
        split_ifs at hBs with hs hpos
        · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hBs
          rcases hBs with ⟨B₀, hB₀, rfl⟩ | rfl
          · exact ((hih s hpos).1 B₀ hB₀).image _
          · exact ⟨outerIdx V ⟨s.val + 1, hs⟩, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
        · simp only [List.mem_singleton] at hBs; subst hBs; exact Finset.singleton_nonempty _
        · simp at hBs
      · dsimp only [lastCore] at hBl
        split_ifs at hBl with hpos
        · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hBl
          exact ((hih sLast hpos).1 B₀ hB₀).image _
        · simp at hBl
    -- 2. Length = `krewerasCount - 1`
    have h2_len : (krewerasBlocksCore (.node V h0 children)).length + 1 =
        krewerasCount (.node V h0 children) := by
      rw [hcore_eq, List.length_append, List.length_flatMap]
      have hslot_l : ∀ s ∈ (List.finRange V.card).erase sLast,
          (slotList s).length = if 0 < gapLen V s then krewerasCount (children s) else 1 := fun s hs => by
        have hlt : s.val + 1 < V.card := (hlt_iff s).mp ((hmem_er s).mp hs)
        dsimp only [slotList]
        rw [dif_pos hlt]
        split_ifs with hpos
        · simp only [List.length_append, List.length_map, List.length_singleton]
          exact (hih s hpos).2.1
        · rfl
      have hlast_l : lastCore.length + 1 =
          if 0 < gapLen V sLast then krewerasCount (children sLast) else 1 := by
        dsimp only [lastCore]
        split_ifs with hpos
        · simp only [List.length_map]; exact (hih sLast hpos).2.1
        · rfl
      have hsum_er : (((List.finRange V.card).erase sLast).map (fun s => (slotList s).length)).sum =
          ∑ s ∈ Finset.univ.erase sLast,
            if 0 < gapLen V s then krewerasCount (children s) else 1 := by
        have h1 : (((List.finRange V.card).erase sLast).map (fun s => (slotList s).length)).sum =
            (((List.finRange V.card).erase sLast).map
              (fun s => if 0 < gapLen V s then krewerasCount (children s) else 1)).sum := by
          congr 1; exact List.map_congr_left hslot_l
        rw [h1]
        have hto : ((List.finRange V.card).erase sLast).toFinset = Finset.univ.erase sLast := by
          ext s; simp [hmem_er]
        rw [← hto, List.sum_toFinset _ hnodup_er]
      rw [hsum_er, add_assoc, hlast_l]
      rw [krewerasCount]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ sLast), add_comm]
    -- 3. Pairwise disjointness of `krewerasBlocksCore ++ [rightSpineSet]`
    have h3_pw : (krewerasBlocksCore (.node V h0 children) ++
        [rightSpineSet (.node V h0 children)]).Pairwise Disjoint := by
      rw [hcore_eq, List.append_assoc]
      have hslot_pw : ∀ s : Fin V.card, (slotList s).Pairwise Disjoint := fun s => by
        dsimp only [slotList]
        split_ifs with hs hpos
        · have hpwc := (hih s hpos).2.2.1
          rw [List.pairwise_append] at hpwc ⊢
          refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
          · rw [List.pairwise_map]
            exact hpwc.1.imp fun {A B} hAB => finset_disjoint_image_of_inj (gapEmbed_injective V s) hAB
          · intro A hA B hB
            obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
            simp only [List.mem_singleton] at hB; subst hB
            rw [Finset.disjoint_union_right]
            refine ⟨finset_disjoint_image_of_inj (gapEmbed_injective V s)
              (hpwc.2.2 A₀ hA₀ _ (List.mem_singleton_self _)), ?_⟩
            rw [Finset.disjoint_singleton_right]
            intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
            exact gapEmbed_not_mem_V V s i (hi.symm ▸ outerIdx_mem V _)
        · exact List.pairwise_singleton _ _
        · exact List.Pairwise.nil
      have hlast_pw : (lastCore ++ [rightSpineSet (.node V h0 children)]).Pairwise Disjoint := by
        dsimp only [lastCore]
        rw [rightSpineSet]
        split_ifs with hpos
        · have hpwc := (hih sLast hpos).2.2.1
          rw [List.pairwise_append] at hpwc ⊢
          refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
          · rw [List.pairwise_map]
            exact hpwc.1.imp fun {A B} hAB => finset_disjoint_image_of_inj (gapEmbed_injective V sLast) hAB
          · intro A hA B hB
            obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
            simp only [List.mem_singleton] at hB; subst hB
            rw [Finset.disjoint_insert_right]
            refine ⟨fun hm => by
              obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
              exact gapEmbed_not_mem_V V sLast i (hi.symm ▸ h0),
              finset_disjoint_image_of_inj (gapEmbed_injective V sLast)
                (hpwc.2.2 A₀ hA₀ _ (List.mem_singleton_self _))⟩
        · exact List.pairwise_singleton _ _
      have hflat_pw : (((List.finRange V.card).erase sLast).flatMap slotList).Pairwise Disjoint := by
        rw [List.pairwise_flatMap]
        refine ⟨fun s _ => hslot_pw s, ?_⟩
        exact hnodup_er.imp_of_mem fun {s₁ s₂} _ _ hne A hA B hB =>
          (hreg_disj s₁ s₂ hne).mono (hslot_sub s₁ A hA) (hslot_sub s₂ B hB)
      rw [List.pairwise_append]
      refine ⟨hflat_pw, hlast_pw, fun A hA B hB => ?_⟩
      obtain ⟨s, hs, hAs⟩ := List.mem_flatMap.mp hA
      exact (hreg_disj s sLast ((hmem_er s).mp hs)).mono (hslot_sub s A hAs) (hlast_sub B hB)
    -- 4. Coverage of `Fin (k + 1)`
    have h4_cov : ∀ x : Fin (k + 1),
        ∃ B ∈ krewerasBlocksCore (.node V h0 children) ++ [rightSpineSet (.node V h0 children)], x ∈ B := by
      intro x
      rcases mem_V_or_mem_gapEmbed V h0 x with hxV | ⟨s, i, rfl⟩
      · -- `x ∈ V`: write `x = outerIdx V t`!
        obtain ⟨t, rfl⟩ := mem_V_exists_outerIdx V hxV
        by_cases ht0 : t.val = 0
        · refine ⟨rightSpineSet (.node V h0 children), List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
          have ht_eq : t = ⟨0, hr⟩ := Fin.ext ht0
          have h0eq : outerIdx V t = ⟨0, Nat.succ_pos k⟩ := by
            rw [ht_eq]; exact outerIdx_zero_eq_zero V h0
          rw [h0eq, rightSpineSet]
          split_ifs
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_singleton_self _
        · -- `t = s + 1` for `s < V.card - 1`!
          let s : Fin V.card := ⟨t.val - 1, by have := t.isLt; omega⟩
          have hs_lt : s.val + 1 < V.card := by dsimp only [s]; have := t.isLt; omega
          have hs_er : s ∈ (List.finRange V.card).erase sLast := (hmem_er s).mpr ((hlt_iff s).mpr hs_lt)
          have ht_eq : (⟨s.val + 1, hs_lt⟩ : Fin V.card) = t := Fin.ext (by dsimp only [s]; omega)
          have hmem_slot : ∃ B ∈ slotList s, outerIdx V t ∈ B := by
            dsimp only [slotList]
            rw [dif_pos hs_lt]
            split_ifs with hpos
            · refine ⟨(rightSpineSet (children s)).image (gapEmbed V s) ∪ {outerIdx V ⟨s.val + 1, hs_lt⟩},
                List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
              rw [Finset.mem_union, Finset.mem_singleton, ht_eq]; right; rfl
            · refine ⟨{outerIdx V ⟨s.val + 1, hs_lt⟩}, List.mem_singleton_self _, ?_⟩
              rw [Finset.mem_singleton, ht_eq]
          obtain ⟨B, hBs, hBx⟩ := hmem_slot
          exact ⟨B, List.mem_append_left _ (by rw [hcore_eq]; exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hs_er, hBs⟩)), hBx⟩
      · -- `x = gapEmbed V s i` (so `0 < gapLen V s`)!
        have hpos : 0 < gapLen V s := Nat.pos_of_ne_zero (Fin.pos i).ne'
        obtain ⟨B₀, hB₀, hiB₀⟩ := (hih s hpos).2.2.2.1 i
        rw [List.mem_append, List.mem_singleton] at hB₀
        by_cases hs : s = sLast
        · subst hs
          rcases hB₀ with hcore | rfl
          · refine ⟨B₀.image (gapEmbed V sLast), ?_, Finset.mem_image_of_mem _ hiB₀⟩
            rw [hcore_eq]
            exact List.mem_append_left _ (List.mem_append_right _ (by dsimp only [lastCore]; rw [if_pos hpos]; exact List.mem_map_of_mem hcore))
          · refine ⟨rightSpineSet (.node V h0 children), List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
            rw [rightSpineSet, if_pos hpos]
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiB₀)
        · have hs_lt : s.val + 1 < V.card := (hlt_iff s).mp hs
          have hs_er : s ∈ (List.finRange V.card).erase sLast := (hmem_er s).mpr hs
          rcases hB₀ with hcore | rfl
          · refine ⟨B₀.image (gapEmbed V s), ?_, Finset.mem_image_of_mem _ hiB₀⟩
            rw [hcore_eq]
            refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hs_er, ?_⟩))
            dsimp only [slotList]; rw [dif_pos hs_lt, if_pos hpos]
            exact List.mem_append_left _ (List.mem_map_of_mem hcore)
          · refine ⟨(rightSpineSet (children s)).image (gapEmbed V s) ∪ {outerIdx V ⟨s.val + 1, hs_lt⟩}, ?_,
              Finset.mem_union_left _ (Finset.mem_image_of_mem _ hiB₀)⟩
            rw [hcore_eq]
            refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hs_er, ?_⟩))
            dsimp only [slotList]; rw [dif_pos hs_lt, if_pos hpos]
            exact List.mem_append_right _ (List.mem_singleton_self _)
    -- 5. Exact `condNCCactusCore` Euler factorization!
    refine ⟨h1_ne, h2_len, h3_pw, h4_cov, ?_⟩
    intro J₀ J hJ₀ n₀ nCell m w
    have hJ₀_ne : (J₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hJ₀.ne'
    rw [condNCCactusCore, cumulantDegSum, cumulantProd]
    dsimp only
    rw [hcore_eq, List.map_append, List.prod_append, List.map_flatMap, prod_flatMap_eq]
    have hcoarse : coarseCumulant J₀ m V.card (outerBlockLabels V fun i => (w i).oldLabel) =
        ((J₀ : ℂ) ^ (V.card - 1))⁻¹ * normCumulantArray J₀ m V.card (outerBlockLabels V fun i => (w i).oldLabel) := by
      unfold normCumulantArray
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hJ₀_ne), one_mul]
    rw [hcoarse]
    -- Per-slot identity for `s ∈ erase sLast`
    have hslot_val : ∀ s ∈ (List.finRange V.card).erase sLast,
        (if hs : s.val + 1 < V.card then
          let fR : FactorProd J₀ J := .elem (w (outerIdx V ⟨s.val + 1, hs⟩))
          if _hpos : 0 < gapLen V s then
            condNCCactusValAux J₀ n₀ nCell m (children s) (gapWord V w s) fR
          else FactorProd.weight n₀ nCell fR
        else 1) =
        ((J₀ : ℂ) ^ (if 0 < gapLen V s then cumulantDegSum (children s) else 0))⁻¹ *
        (if 0 < gapLen V s then cumulantProd J₀ m (children s) (fun i => (w (gapEmbed V s i)).oldLabel) else 1) *
        ((slotList s).map fun B => FactorProd.weight n₀ nCell (blockFactorProd w B)).prod := by
      intro s hs_er
      have hlt : s.val + 1 < V.card := (hlt_iff s).mp ((hmem_er s).mp hs_er)
      dsimp only [slotList]
      rw [dif_pos hlt, dif_pos hlt]
      by_cases hpos : 0 < gapLen V s
      · rw [dif_pos hpos, if_pos hpos, if_pos hpos, if_pos hpos]
        rw [condNCCactusValAux_eq_core_mul_weight, (hih s hpos).2.2.2.2 J₀ J hJ₀ n₀ nCell m (gapWord V w s)]
        rw [List.map_append, List.prod_append, List.map_map, List.map_singleton, List.prod_singleton]
        have hmap_eq : (krewerasBlocksCore (children s)).map
              ((fun B => FactorProd.weight n₀ nCell (blockFactorProd w B)) ∘ fun B => B.image (gapEmbed V s)) =
            (krewerasBlocksCore (children s)).map
              (fun B => FactorProd.weight n₀ nCell (blockFactorProd (gapWord V w s) B)) := by
          refine List.map_congr_left fun B _ => ?_
          simp only [Function.comp_apply, blockFactorProd_image_gapEmbed]
        rw [hmap_eq, blockFactorProd_union, blockFactorProd_image_gapEmbed, blockFactorProd_singleton,
          blockFactorProd_rightSpineSet, FactorProd.mul_comm]
        have hlab : (fun i => (gapWord V w s i).oldLabel) = fun i => (w (gapEmbed V s i)).oldLabel := rfl
        rw [hlab]; ring
      · rw [dif_neg hpos, if_neg hpos, if_neg hpos, if_neg hpos, pow_zero, inv_one, one_mul, one_mul,
          List.map_singleton, List.prod_singleton, blockFactorProd_singleton]
    have hlast_val : (if _hpos : 0 < gapLen V sLast then
          condNCCactusCore J₀ n₀ nCell m (children sLast) (gapWord V w sLast)
        else 1) =
        ((J₀ : ℂ) ^ (if 0 < gapLen V sLast then cumulantDegSum (children sLast) else 0))⁻¹ *
        (if 0 < gapLen V sLast then cumulantProd J₀ m (children sLast) (fun i => (w (gapEmbed V sLast i)).oldLabel) else 1) *
        (lastCore.map fun B => FactorProd.weight n₀ nCell (blockFactorProd w B)).prod := by
      dsimp only [lastCore]
      by_cases hpos : 0 < gapLen V sLast
      · rw [dif_pos hpos, if_pos hpos, if_pos hpos, if_pos hpos]
        rw [(hih sLast hpos).2.2.2.2 J₀ J hJ₀ n₀ nCell m (gapWord V w sLast), List.map_map]
        have hmap_eq : (krewerasBlocksCore (children sLast)).map
              ((fun B => FactorProd.weight n₀ nCell (blockFactorProd w B)) ∘ fun B => B.image (gapEmbed V sLast)) =
            (krewerasBlocksCore (children sLast)).map
              (fun B => FactorProd.weight n₀ nCell (blockFactorProd (gapWord V w sLast) B)) := by
          refine List.map_congr_left fun B _ => ?_
          simp only [Function.comp_apply, blockFactorProd_image_gapEmbed]
        rw [hmap_eq]; rfl
      · simp [hpos]
    have hprod_er : (∏ s ∈ Finset.univ.erase sLast,
          if hs : s.val + 1 < V.card then
            let fR : FactorProd J₀ J := .elem (w (outerIdx V ⟨s.val + 1, hs⟩))
            if _hpos : 0 < gapLen V s then
              condNCCactusValAux J₀ n₀ nCell m (children s) (gapWord V w s) fR
            else FactorProd.weight n₀ nCell fR
          else 1) =
        (∏ s ∈ Finset.univ.erase sLast,
          ((J₀ : ℂ) ^ (if 0 < gapLen V s then cumulantDegSum (children s) else 0))⁻¹) *
        (∏ s ∈ Finset.univ.erase sLast,
          if 0 < gapLen V s then cumulantProd J₀ m (children s) (fun i => (w (gapEmbed V s i)).oldLabel) else 1) *
        (((List.finRange V.card).erase sLast).map fun x =>
          ((slotList x).map fun B => FactorProd.weight n₀ nCell (blockFactorProd w B)).prod).prod := by
      have h1 : (∏ s ∈ Finset.univ.erase sLast,
            if hs : s.val + 1 < V.card then
              let fR : FactorProd J₀ J := .elem (w (outerIdx V ⟨s.val + 1, hs⟩))
              if _hpos : 0 < gapLen V s then
                condNCCactusValAux J₀ n₀ nCell m (children s) (gapWord V w s) fR
              else FactorProd.weight n₀ nCell fR
            else 1) =
          ∏ s ∈ Finset.univ.erase sLast,
            (((J₀ : ℂ) ^ (if 0 < gapLen V s then cumulantDegSum (children s) else 0))⁻¹ *
              (if 0 < gapLen V s then cumulantProd J₀ m (children s) (fun i => (w (gapEmbed V s i)).oldLabel) else 1) *
              ((slotList s).map fun B => FactorProd.weight n₀ nCell (blockFactorProd w B)).prod) :=
        Finset.prod_congr rfl fun s hs => hslot_val s ((hmem_er s).mpr (Finset.ne_of_mem_erase hs))
      rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hto : ((List.finRange V.card).erase sLast).toFinset = Finset.univ.erase sLast := by
        ext s; simp [hmem_er]
      have hlast3 : (∏ s ∈ Finset.univ.erase sLast,
            ((slotList s).map fun B => FactorProd.weight n₀ nCell (blockFactorProd w B)).prod) =
          (((List.finRange V.card).erase sLast).map fun x =>
            ((slotList x).map fun B => FactorProd.weight n₀ nCell (blockFactorProd w B)).prod).prod := by
        rw [← hto, List.prod_toFinset _ hnodup_er]
      rw [hlast3]
    rw [hprod_er, hlast_val]
    -- Combine powers of `J₀⁻¹` and `cumulantProd` products over `Fin V.card`!
    have hpow_tot : ((J₀ : ℂ) ^ (V.card - 1))⁻¹ *
        ((∏ s ∈ Finset.univ.erase sLast,
            ((J₀ : ℂ) ^ (if 0 < gapLen V s then cumulantDegSum (children s) else 0))⁻¹) *
          ((J₀ : ℂ) ^ (if 0 < gapLen V sLast then cumulantDegSum (children sLast) else 0))⁻¹) =
        ((J₀ : ℂ) ^ (V.card - 1 + ∑ s : Fin V.card, if 0 < gapLen V s then cumulantDegSum (children s) else 0))⁻¹ := by
      have hm1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin V.card))
        (fun s => ((J₀ : ℂ) ^ (if 0 < gapLen V s then cumulantDegSum (children s) else 0))⁻¹)
        (Finset.mem_univ sLast)
      rw [mul_comm (∏ _ ∈ _, _), hm1]
      dsimp only
      rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, ← mul_inv, ← pow_add]
    have hcum_tot : (∏ s ∈ Finset.univ.erase sLast,
          if 0 < gapLen V s then cumulantProd J₀ m (children s) (fun i => (w (gapEmbed V s i)).oldLabel) else 1) *
        (if 0 < gapLen V sLast then cumulantProd J₀ m (children sLast) (fun i => (w (gapEmbed V sLast i)).oldLabel) else 1) =
        ∏ s : Fin V.card,
          if 0 < gapLen V s then cumulantProd J₀ m (children s) (fun i => (w (gapEmbed V s i)).oldLabel) else 1 := by
      have hm2 := Finset.mul_prod_erase (Finset.univ : Finset (Fin V.card))
        (fun s => if 0 < gapLen V s then cumulantProd J₀ m (children s) (fun i => (w (gapEmbed V s i)).oldLabel) else 1)
        (Finset.mem_univ sLast)
      rw [mul_comm, hm2]
    calc (((J₀ : ℂ) ^ (V.card - 1))⁻¹ * normCumulantArray J₀ m V.card (outerBlockLabels V fun i => (w i).oldLabel)) *
          ((∏ s ∈ Finset.univ.erase sLast, ((J₀ : ℂ) ^ (if 0 < gapLen V s then cumulantDegSum (children s) else 0))⁻¹) *
            (∏ s ∈ Finset.univ.erase sLast, if 0 < gapLen V s then cumulantProd J₀ m (children s) (fun i => (w (gapEmbed V s i)).oldLabel) else 1) *
            (((List.finRange V.card).erase sLast).map fun x => ((slotList x).map fun B => FactorProd.weight n₀ nCell (blockFactorProd w B)).prod).prod) *
          (((J₀ : ℂ) ^ (if 0 < gapLen V sLast then cumulantDegSum (children sLast) else 0))⁻¹ *
            (if 0 < gapLen V sLast then cumulantProd J₀ m (children sLast) (fun i => (w (gapEmbed V sLast i)).oldLabel) else 1) *
            (lastCore.map fun B => FactorProd.weight n₀ nCell (blockFactorProd w B)).prod)
        = (((J₀ : ℂ) ^ (V.card - 1))⁻¹ *
            ((∏ s ∈ Finset.univ.erase sLast, ((J₀ : ℂ) ^ (if 0 < gapLen V s then cumulantDegSum (children s) else 0))⁻¹) *
              ((J₀ : ℂ) ^ (if 0 < gapLen V sLast then cumulantDegSum (children sLast) else 0))⁻¹)) *
          (normCumulantArray J₀ m V.card (outerBlockLabels V fun i => (w i).oldLabel) *
            ((∏ s ∈ Finset.univ.erase sLast, if 0 < gapLen V s then cumulantProd J₀ m (children s) (fun i => (w (gapEmbed V s i)).oldLabel) else 1) *
              (if 0 < gapLen V sLast then cumulantProd J₀ m (children sLast) (fun i => (w (gapEmbed V sLast i)).oldLabel) else 1))) *
          ((((List.finRange V.card).erase sLast).map fun x => ((slotList x).map fun B => FactorProd.weight n₀ nCell (blockFactorProd w B)).prod).prod *
            (lastCore.map fun B => FactorProd.weight n₀ nCell (blockFactorProd w B)).prod) := by ring
      _ = _ := by rw [hpow_tot, hcum_tot]

/-- **Exact `J₀`-Free Euler Factorization of `condNCCactusVal / J₀` on Pure-Cell Words:**
when `D = J₀ * n₀` (`J₀ > 0, n₀ > 0`), ALL powers of `J₀` and `n₀` combine into `D` via
`krewerasCount T = cumulantDegSum T + 1`, yielding pure probability weights `p u = nCell u / D`! -/
theorem condNCCactusVal_div_J0_eq {k J₀ J D : ℕ} (hJ₀ : 0 < J₀) (hD_eq : D = J₀ * (D / J₀))
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (T : RootedCactus (k + 1)) (xs : Fin (k + 1) → Fin J₀ × Fin J) :
    condNCCactusVal J₀ (D / J₀) nCell m T (fun i => .joint (xs i)) / (J₀ : ℂ) =
      cumulantProd J₀ m T (fun i => (xs i).1) *
      ((krewerasBlocks T).map fun B =>
        krewerasBlockWeight (fun u => nCell u / (D : ℝ)) xs B).prod := by
  have hspec := krewerasBlocksCore_spec T
  have hJ₀_ne : (J₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hJ₀.ne'
  have hval : condNCCactusVal J₀ (D / J₀) nCell m T (fun i => .joint (xs i)) =
      ((J₀ : ℂ) ^ (cumulantDegSum T))⁻¹ *
      cumulantProd J₀ m T (fun i => (xs i).1) *
      ((krewerasBlocks T).map fun B =>
        krewerasBlockWeight (fun u => nCell u / ((D / J₀ : ℕ) : ℝ)) xs B).prod := by
    unfold condNCCactusVal
    rw [condNCCactusValAux_eq_core_mul_weight, FactorProd.one_mul,
      hspec.2.2.2.2 J₀ J hJ₀ (D / J₀) nCell m (fun i => .joint (xs i)),
      ← blockFactorProd_rightSpineSet]
    have hbl : krewerasBlocks T = krewerasBlocksCore T ++ [rightSpineSet T] := rfl
    rw [hbl, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    have hmap_eq : (krewerasBlocksCore T).map
          (fun B => FactorProd.weight (D / J₀) nCell (blockFactorProd (fun i => .joint (xs i)) B)) =
        (krewerasBlocksCore T).map
          (fun B => krewerasBlockWeight (fun u => nCell u / ((D / J₀ : ℕ) : ℝ)) xs B) :=
      List.map_congr_left fun B hB => factorProd_weight_of_finset_joint (D / J₀) nCell xs B (hspec.1 B hB)
    rw [hmap_eq, factorProd_weight_of_finset_joint (D / J₀) nCell xs (rightSpineSet T) (rightSpineSet_nonempty T)]
    have hlab : (fun i => (WordFactor.joint (J₀ := J₀) (J := J) (xs i)).oldLabel) = fun i => (xs i).1 := rfl
    rw [hlab]; ring
  rw [hval]
  have hlen : (krewerasBlocks T).length = cumulantDegSum T + 1 := by
    have hbl : krewerasBlocks T = krewerasBlocksCore T ++ [rightSpineSet T] := rfl
    rw [hbl, List.length_append, List.length_singleton, hspec.2.1,
      krewerasCount_eq_cumulantDegSum_add_one (Nat.succ_pos k)]
  -- Pull `(J₀ : ℂ)⁻¹` into each of the `cumulantDegSum T + 1` Kreweras block factors!
  have hscale_wt : ∀ B ∈ krewerasBlocks T,
      (J₀ : ℂ)⁻¹ * krewerasBlockWeight (fun u => nCell u / ((D / J₀ : ℕ) : ℝ)) xs B =
        krewerasBlockWeight (fun u => nCell u / (D : ℝ)) xs B := by
    intro B hB
    unfold krewerasBlockWeight
    split_ifs with hne hc
    · have hDcast : (D : ℝ) = (J₀ : ℝ) * ((D / J₀ : ℕ) : ℝ) := by exact_mod_cast hD_eq
      dsimp only
      rw [hDcast, ← div_div, div_eq_inv_mul (nCell _ / _)]
      push_cast; ring
    · simp
    · -- Impossible since every `B ∈ krewerasBlocks T` is nonempty!
      exfalso
      have hbl : krewerasBlocks T = krewerasBlocksCore T ++ [rightSpineSet T] := rfl
      rw [hbl, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact hne (hspec.1 B hB)
      · exact hne (rightSpineSet_nonempty T)
  have hprod_scale : ((J₀ : ℂ) ^ (krewerasBlocks T).length)⁻¹ *
        ((krewerasBlocks T).map fun B =>
          krewerasBlockWeight (fun u => nCell u / ((D / J₀ : ℕ) : ℝ)) xs B).prod =
      ((krewerasBlocks T).map fun B =>
        krewerasBlockWeight (fun u => nCell u / (D : ℝ)) xs B).prod := by
    have hconst : ((J₀ : ℂ) ^ (krewerasBlocks T).length)⁻¹ =
        ((krewerasBlocks T).map fun _ => (J₀ : ℂ)⁻¹).prod := by
      rw [List.map_const', List.prod_replicate, inv_pow]
    rw [hconst]
    have hzip : ∀ (L : List (Finset (Fin (k + 1)))) (f g : Finset (Fin (k + 1)) → ℂ),
        (∀ B ∈ L, (J₀ : ℂ)⁻¹ * f B = g B) →
        (L.map fun _ => (J₀ : ℂ)⁻¹).prod * (L.map f).prod = (L.map g).prod := by
      intro L f g hfg
      induction L with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [← ih fun B hB => hfg B (List.mem_cons_of_mem a hB), ← hfg a List.mem_cons_self]
        ring
    exact hzip (krewerasBlocks T) _ _ hscale_wt
  rw [div_eq_inv_mul]
  calc (J₀ : ℂ)⁻¹ * (((J₀ : ℂ) ^ (cumulantDegSum T))⁻¹ * cumulantProd J₀ m T (fun i => (xs i).1) *
          ((krewerasBlocks T).map fun B =>
            krewerasBlockWeight (fun u => nCell u / ((D / J₀ : ℕ) : ℝ)) xs B).prod)
      = cumulantProd J₀ m T (fun i => (xs i).1) *
        (((J₀ : ℂ) ^ (krewerasBlocks T).length)⁻¹ *
          ((krewerasBlocks T).map fun B =>
            krewerasBlockWeight (fun u => nCell u / ((D / J₀ : ℕ) : ℝ)) xs B).prod) := by
          rw [hlen, pow_succ, mul_inv]; ring
    _ = cumulantProd J₀ m T (fun i => (xs i).1) *
        ((krewerasBlocks T).map fun B =>
          krewerasBlockWeight (fun u => nCell u / (D : ℝ)) xs B).prod := by
          rw [hprod_scale]

/-- **Universal Rank-1 Off-Diagonal Schur Norm Bound for ANY Cactus `T : RootedCactus (k + 1)`:**
given probability weights `p : C → ℝ` (`0 ≤ p`, `∑ p = 1`), two distinct indices `i₀ ≠ i₁`, and
rank-1 bounded factors `F : Fin (k + 1) → C → ℂ` (`‖F r u‖ ≤ 1`), the `u ≠ v` off-diagonal matrix
obtained by contracting `∏ r, F r (xs r)` against `∏_{B ∈ krewerasBlocks T} krewerasBlockWeight p xs B`
and dividing by `p u * p v` has Schur multiplier norm `≤ 2` — COMPLETELY INDEPENDENT OF `C`, `J₀`, `J`, `D`, `h`! -/
theorem kreweras_rankOne_schur_le {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    {k : ℕ} (T : RootedCactus (k + 1)) {i₀ i₁ : Fin (k + 1)} (hi : i₀ ≠ i₁)
    (p : C → ℝ) (hp_nn : ∀ u, 0 ≤ p u) (hp_sum : ∑ u : C, p u = 1)
    (F : Fin (k + 1) → C → ℂ) (hF : ∀ r u, ‖F r u‖ ≤ 1) :
    ‖schurMulCLM (E := E) (fun u v =>
      if u ≠ v ∧ 0 < p u ∧ 0 < p v then
        (((p u * p v : ℝ) : ℂ))⁻¹ *
        ∑ xs : Fin (k + 1) → C,
          if xs i₀ = u ∧ xs i₁ = v then
            (∏ r : Fin (k + 1), F r (xs r)) *
            ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod
          else 0
      else 0)‖ ≤ 2 := by
  have hspec := krewerasBlocksCore_spec T
  let L := krewerasBlocks T
  have hL_eq : L = krewerasBlocksCore T ++ [rightSpineSet T] := rfl
  have hL_ne : ∀ B ∈ L, B.Nonempty := fun B hB => by
    rw [hL_eq, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hspec.1 B hB
    · exact rightSpineSet_nonempty T
  have hL_pw : L.Pairwise Disjoint := hspec.2.2.1
  have hL_cov : ∀ x : Fin (k + 1), ∃ B ∈ L, x ∈ B := hspec.2.2.2.1
  have hL_nodup : L.Nodup :=
    hL_pw.imp_of_mem fun {A B} hA _ hdisj heq => by
      subst heq
      obtain ⟨x, hx⟩ := hL_ne A hA
      exact Finset.disjoint_left.mp hdisj hx hx
  -- Locate the unique blocks `B₀, B₁ ∈ L` containing `i₀` and `i₁`!
  obtain ⟨B₀, hB₀_mem, hi₀B₀⟩ := hL_cov i₀
  obtain ⟨B₁, hB₁_mem, hi₁B₁⟩ := hL_cov i₁
  by_cases hsame : B₀ = B₁
  · -- Case 1: `i₀` and `i₁` are in the SAME Kreweras block `B₀`! Then for `u ≠ v`, the matrix is `0`!
    subst hsame
    have hzero : (fun u v =>
      if u ≠ v ∧ 0 < p u ∧ 0 < p v then
        (((p u * p v : ℝ) : ℂ))⁻¹ *
        ∑ xs : Fin (k + 1) → C,
          if xs i₀ = u ∧ xs i₁ = v then
            (∏ r : Fin (k + 1), F r (xs r)) *
            (L.map fun B => krewerasBlockWeight p xs B).prod
          else 0
      else 0) = fun _ _ => 0 := by
      funext u v
      split_ifs with hcond
      · suffices hsum0 : (∑ xs : Fin (k + 1) → C,
            if xs i₀ = u ∧ xs i₁ = v then
              (∏ r : Fin (k + 1), F r (xs r)) * (L.map fun B => krewerasBlockWeight p xs B).prod
            else 0) = 0 by rw [hsum0, mul_zero]
        refine Finset.sum_eq_zero fun xs _ => ?_
        split_ifs with hxs
        · have hB0_zero : krewerasBlockWeight p xs B₀ = 0 := by
            rw [krewerasBlockWeight_const_eq p xs i₀ hi₀B₀]
            rw [if_neg fun h => hcond.1 (hxs.1.symm.trans ((h i₁ hi₁B₁).symm.trans hxs.2))]
          have hp0 : (L.map fun B => krewerasBlockWeight p xs B).prod = 0 :=
            List.prod_eq_zero (List.mem_map.mpr ⟨B₀, hB₀_mem, hB0_zero⟩)
          rw [hp0, mul_zero]
        · rfl
      · rfl
    change ‖schurMulCLM (E := E) (fun u v =>
      if u ≠ v ∧ 0 < p u ∧ 0 < p v then
        (((p u * p v : ℝ) : ℂ))⁻¹ *
        ∑ xs : Fin (k + 1) → C,
          if xs i₀ = u ∧ xs i₁ = v then
            (∏ r : Fin (k + 1), F r (xs r)) *
            (L.map fun B => krewerasBlockWeight p xs B).prod
          else 0
      else 0)‖ ≤ 2
    rw [hzero]
    have h0clm : schurMulCLM (E := E) (fun _ _ => (0 : ℂ)) = 0 := by
      ext1 A; ext p q; simp [schurMulCLM_apply, schurMul]
    rw [h0clm, ContinuousLinearMap.opNorm_zero]; norm_num
  · -- Case 2: `B₀ ≠ B₁`! Factor the sum over the partition `L` into `γ * Φ₀(u) * Φ₁(v)`!
    let S_L : Finset (Finset (Fin (k + 1))) := L.toFinset
    let S_rest : Finset (Finset (Fin (k + 1))) := (S_L.erase B₀).erase B₁
    let Φ₀ (u : C) : ℂ := if 0 < p u then ∏ r ∈ B₀, F r u else 0
    let Φ₁ (v : C) : ℂ := if 0 < p v then ∏ r ∈ B₁, F r v else 0
    let γ : ℂ := ∏ B ∈ S_rest, ∑ z : C, ((p z : ℝ) : ℂ) * ∏ r ∈ B, F r z
    -- Verify the exact factorization for every `(u, v)` with `u ≠ v ∧ 0 < p u ∧ 0 < p v`!
    have hfactor : ∀ u v : C,
        (if u ≠ v ∧ 0 < p u ∧ 0 < p v then
          (((p u * p v : ℝ) : ℂ))⁻¹ *
          ∑ xs : Fin (k + 1) → C,
            if xs i₀ = u ∧ xs i₁ = v then
              (∏ r : Fin (k + 1), F r (xs r)) * (L.map fun B => krewerasBlockWeight p xs B).prod
            else 0
        else 0) =
        if u ≠ v then (γ * Φ₀ u) * Φ₁ v else 0 := by
      intro u v
      by_cases huv : u ≠ v
      · by_cases hpu : 0 < p u
        · by_cases hpv : 0 < p v
          · rw [if_pos ⟨huv, hpu, hpv⟩, if_pos huv]
            dsimp only [Φ₀, Φ₁]
            rw [if_pos hpu, if_pos hpv]
            -- Rewrite the sum over `xs : Fin (k + 1) → C` constant on every `B ∈ S_L` via bijection with `g : S_rest → C`!
            have hS_disj : (S_L : Set (Finset (Fin (k + 1)))).PairwiseDisjoint id := by
              intro A hA B hB hab
              have hA' : A ∈ L := List.mem_toFinset.mp hA
              have hB' : B ∈ L := List.mem_toFinset.mp hB
              have hpw := List.pairwise_iff_getElem.mp hL_pw
              obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hA'
              obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hB'
              rcases lt_trichotomy a b with hlt | rfl | hgt
              · exact hpw a b ha hb hlt
              · exact (hab rfl).elim
              · exact (hpw b a hb ha hgt).symm
            have hS_biU : S_L.biUnion id = Finset.univ := by
              ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, id_eq]
              obtain ⟨B, hBL, hxB⟩ := hL_cov x
              exact ⟨B, List.mem_toFinset.mpr hBL, hxB⟩
            -- Map each `g : S_rest → C` to the constant-on-blocks assignment `mkXs g : Fin (k + 1) → C`
            let blockOf (r : Fin (k + 1)) : Finset (Fin (k + 1)) := (hL_cov r).choose
            have hblockOf_mem : ∀ r, blockOf r ∈ S_L := fun r => List.mem_toFinset.mpr (hL_cov r).choose_spec.1
            have hmem_blockOf : ∀ r, r ∈ blockOf r := fun r => (hL_cov r).choose_spec.2
            have hblockOf_eq : ∀ {B : Finset (Fin (k + 1))}, B ∈ S_L → ∀ r ∈ B, blockOf r = B := by
              intro B hBS r hrB
              by_contra hne
              exact Finset.disjoint_left.mp (hS_disj (hblockOf_mem r) hBS hne) (hmem_blockOf r) hrB
            let mkXs (g : S_rest → C) (r : Fin (k + 1)) : C :=
              if hB : blockOf r ∈ S_rest then g ⟨blockOf r, hB⟩
              else if blockOf r = B₀ then u else v
            have hmkXs_B0 : ∀ g (r : Fin (k + 1)), r ∈ B₀ → mkXs g r = u := fun g r hr => by
              have hbr : blockOf r = B₀ := hblockOf_eq (List.mem_toFinset.mpr hB₀_mem) r hr
              have hnot : blockOf r ∉ S_rest := by rw [hbr]; simp [S_rest]
              dsimp only [mkXs]
              rw [dif_neg hnot, if_pos hbr]
            have hmkXs_B1 : ∀ g (r : Fin (k + 1)), r ∈ B₁ → mkXs g r = v := fun g r hr => by
              have hbr : blockOf r = B₁ := hblockOf_eq (List.mem_toFinset.mpr hB₁_mem) r hr
              have hnot : blockOf r ∉ S_rest := by rw [hbr]; simp [S_rest]
              have hne0 : blockOf r ≠ B₀ := by rw [hbr]; exact Ne.symm hsame
              dsimp only [mkXs]
              rw [dif_neg hnot, if_neg hne0]
            have hmkXs_rest : ∀ g (B : S_rest) (r : Fin (k + 1)), r ∈ B.val → mkXs g r = g B := fun g B r hr => by
              have hBS : B.val ∈ S_L := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase B.property)
              have hbr : blockOf r = B.val := hblockOf_eq hBS r hr
              have hin : blockOf r ∈ S_rest := hbr ▸ B.property
              dsimp only [mkXs]
              rw [dif_pos hin]
              congr 1
              exact Subtype.ext hbr
            have hmkXs_inj : Function.Injective mkXs := fun g₁ g₂ heq => by
              funext B
              have hBS : B.val ∈ S_L := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase B.property)
              obtain ⟨r, hr⟩ := hL_ne B.val (List.mem_toFinset.mp hBS)
              have h1 := hmkXs_rest g₁ B r hr
              have h2 := hmkXs_rest g₂ B r hr
              rw [← h1, ← h2, heq]
            -- Every nonzero term in the `xs`-sum comes from `mkXs g` for a unique `g : S_rest → C`!
            let term (xs : Fin (k + 1) → C) : ℂ :=
              if xs i₀ = u ∧ xs i₁ = v then
                (∏ r : Fin (k + 1), F r (xs r)) * (L.map fun B => krewerasBlockWeight p xs B).prod
              else 0
            have hsum_eq : (∑ xs : Fin (k + 1) → C, term xs) = ∑ g : S_rest → C, term (mkXs g) := by
              have hsub : (∑ xs ∈ Finset.univ.image mkXs, term xs) = ∑ xs : Fin (k + 1) → C, term xs := by
                refine Finset.sum_subset (Finset.subset_univ _) fun xs _ hnot => ?_
                by_contra hne0
                have hxs_uv : xs i₀ = u ∧ xs i₁ = v := by
                  by_contra h; exact hne0 (by simp [term, h])
                have hconst_B : ∀ B ∈ L, ∀ r₁ ∈ B, ∀ r₂ ∈ B, xs r₂ = xs r₁ := by
                  intro B hBL r₁ hr₁B
                  by_contra hnc
                  have hw0 : krewerasBlockWeight p xs B = 0 := by
                    rw [krewerasBlockWeight_const_eq p xs r₁ hr₁B, if_neg hnc]
                  have hp0 : (L.map fun B => krewerasBlockWeight p xs B).prod = 0 :=
                    List.prod_eq_zero (List.mem_map.mpr ⟨B, hBL, hw0⟩)
                  exact hne0 (by simp [term, hxs_uv, hp0])
                let g : S_rest → C := fun B =>
                  xs (hL_ne B.val (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase B.property)))).choose
                have hmk_eq : mkXs g = xs := by
                  funext r
                  have hbr_mem : blockOf r ∈ S_L := hblockOf_mem r
                  have hr_in : r ∈ blockOf r := hmem_blockOf r
                  dsimp only [mkXs]
                  split_ifs with hBr hB0
                  · dsimp only [g]
                    have hr0 : (hL_ne (blockOf r) (List.mem_toFinset.mp hbr_mem)).choose ∈ blockOf r :=
                      (hL_ne (blockOf r) (List.mem_toFinset.mp hbr_mem)).choose_spec
                    exact hconst_B (blockOf r) (List.mem_toFinset.mp hbr_mem) r hr_in _ hr0
                  · rw [hB0] at hr_in
                    exact hxs_uv.1.symm.trans (hconst_B B₀ hB₀_mem i₀ hi₀B₀ r hr_in).symm
                  · have hB1 : blockOf r = B₁ := by
                      by_contra hne1
                      exact hBr (Finset.mem_erase.mpr ⟨hne1, Finset.mem_erase.mpr ⟨hB0, hbr_mem⟩⟩)
                    rw [hB1] at hr_in
                    exact hxs_uv.2.symm.trans (hconst_B B₁ hB₁_mem i₁ hi₁B₁ r hr_in).symm
                exact hnot (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, hmk_eq⟩)
              rw [← hsub, Finset.sum_image (fun g₁ _ g₂ _ h => hmkXs_inj h)]
            have hB0_in : B₀ ∈ S_L := List.mem_toFinset.mpr hB₀_mem
            have hB1_in : B₁ ∈ S_L.erase B₀ := Finset.mem_erase.mpr ⟨Ne.symm hsame, List.mem_toFinset.mpr hB₁_mem⟩
            have hterm_mk : ∀ g : S_rest → C,
                term (mkXs g) = ((p u * p v : ℝ) : ℂ) * ((∏ r ∈ B₀, F r u) * (∏ r ∈ B₁, F r v)) *
                  ∏ B : S_rest, (((p (g B) : ℝ) : ℂ) * ∏ r ∈ B.val, F r (g B)) := by
              intro g
              have hcond : mkXs g i₀ = u ∧ mkXs g i₁ = v :=
                ⟨hmkXs_B0 g i₀ hi₀B₀, hmkXs_B1 g i₁ hi₁B₁⟩
              dsimp only [term]
              rw [if_pos hcond]
              have hF_prod : (∏ r : Fin (k + 1), F r (mkXs g r)) =
                  (∏ r ∈ B₀, F r u) * (∏ r ∈ B₁, F r v) *
                  ∏ B : S_rest, ∏ r ∈ B.val, F r (g B) := by
                have h1 : (∏ r : Fin (k + 1), F r (mkXs g r)) =
                    ∏ B ∈ S_L, ∏ r ∈ B, F r (mkXs g r) := by
                  conv_lhs => rw [← hS_biU]
                  exact Finset.prod_biUnion hS_disj
                rw [h1, ← Finset.mul_prod_erase S_L _ hB0_in, ← Finset.mul_prod_erase (S_L.erase B₀) _ hB1_in]
                have h0 : (∏ r ∈ B₀, F r (mkXs g r)) = ∏ r ∈ B₀, F r u :=
                  Finset.prod_congr rfl fun r hr => by rw [hmkXs_B0 g r hr]
                have h1' : (∏ r ∈ B₁, F r (mkXs g r)) = ∏ r ∈ B₁, F r v :=
                  Finset.prod_congr rfl fun r hr => by rw [hmkXs_B1 g r hr]
                have hrest : (∏ B ∈ S_rest, ∏ r ∈ B, F r (mkXs g r)) =
                    ∏ B : S_rest, ∏ r ∈ B.val, F r (g B) := by
                  rw [← Finset.prod_coe_sort S_rest]
                  refine Finset.prod_congr rfl fun B _ => Finset.prod_congr rfl fun r hr => ?_
                  rw [hmkXs_rest g B r hr]
                rw [h0, h1', hrest, mul_assoc]
              have hW_prod : (L.map fun B => krewerasBlockWeight p (mkXs g) B).prod =
                  ((p u * p v : ℝ) : ℂ) * ∏ B : S_rest, ((p (g B) : ℝ) : ℂ) := by
                rw [← List.prod_toFinset _ hL_nodup]
                change (∏ B ∈ S_L, krewerasBlockWeight p (mkXs g) B) = _
                rw [← Finset.mul_prod_erase S_L _ hB0_in, ← Finset.mul_prod_erase (S_L.erase B₀) _ hB1_in]
                have hw0 : krewerasBlockWeight p (mkXs g) B₀ = ((p u : ℝ) : ℂ) := by
                  rw [krewerasBlockWeight_const_eq p (mkXs g) i₀ hi₀B₀,
                    if_pos (fun r hr => (hmkXs_B0 g r hr).trans (hmkXs_B0 g i₀ hi₀B₀).symm),
                    hmkXs_B0 g i₀ hi₀B₀]
                have hw1 : krewerasBlockWeight p (mkXs g) B₁ = ((p v : ℝ) : ℂ) := by
                  rw [krewerasBlockWeight_const_eq p (mkXs g) i₁ hi₁B₁,
                    if_pos (fun r hr => (hmkXs_B1 g r hr).trans (hmkXs_B1 g i₁ hi₁B₁).symm),
                    hmkXs_B1 g i₁ hi₁B₁]
                have hwrest : (∏ B ∈ S_rest, krewerasBlockWeight p (mkXs g) B) =
                    ∏ B : S_rest, ((p (g B) : ℝ) : ℂ) := by
                  rw [← Finset.prod_coe_sort S_rest]
                  refine Finset.prod_congr rfl fun B _ => ?_
                  have hBS : B.val ∈ S_L := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase B.property)
                  obtain ⟨r₀, hr₀⟩ := hL_ne B.val (List.mem_toFinset.mp hBS)
                  rw [krewerasBlockWeight_const_eq p (mkXs g) r₀ hr₀,
                    if_pos (fun r hr => (hmkXs_rest g B r hr).trans (hmkXs_rest g B r₀ hr₀).symm),
                    hmkXs_rest g B r₀ hr₀]
                rw [hw0, hw1, hwrest]; push_cast; ring
              rw [hF_prod, hW_prod, Finset.prod_mul_distrib]; ring
            have hsum_val : (∑ xs : Fin (k + 1) → C, term xs) =
                ((p u * p v : ℝ) : ℂ) * ((∏ r ∈ B₀, F r u) * (∏ r ∈ B₁, F r v)) * γ := by
              rw [hsum_eq]
              simp_rw [hterm_mk, ← Finset.mul_sum]
              congr 1
              rw [← Fintype.prod_sum (fun (B : S_rest) (z : C) => ((p z : ℝ) : ℂ) * ∏ r ∈ B.val, F r z)]
              dsimp only [γ]
              rw [← Finset.prod_coe_sort S_rest]
            have hpu_pv_ne : ((p u * p v : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (mul_pos hpu hpv).ne'
            change (((p u * p v : ℝ) : ℂ))⁻¹ * (∑ xs : Fin (k + 1) → C, term xs) = _
            rw [hsum_val]
            calc (((p u * p v : ℝ) : ℂ))⁻¹ *
                  (((p u * p v : ℝ) : ℂ) * ((∏ r ∈ B₀, F r u) * (∏ r ∈ B₁, F r v)) * γ)
                = ((((p u * p v : ℝ) : ℂ))⁻¹ * ((p u * p v : ℝ) : ℂ)) *
                  (γ * (∏ r ∈ B₀, F r u) * (∏ r ∈ B₁, F r v)) := by ring
              _ = γ * (∏ r ∈ B₀, F r u) * (∏ r ∈ B₁, F r v) := by
                  rw [inv_mul_cancel₀ hpu_pv_ne, one_mul]
          · -- `p v = 0`
            have hpv0 : ¬ (u ≠ v ∧ 0 < p u ∧ 0 < p v) := fun h => hpv h.2.2
            rw [if_neg hpv0, if_pos huv]; simp [Φ₁, hpv]
        · -- `p u = 0`
          have hpu0 : ¬ (u ≠ v ∧ 0 < p u ∧ 0 < p v) := fun h => hpu h.2.1
          rw [if_neg hpu0, if_pos huv]; simp [Φ₀, hpu]
      · have hne0 : ¬ (u ≠ v ∧ 0 < p u ∧ 0 < p v) := fun h => huv h.1
        rw [if_neg hne0, if_neg huv]
    change ‖schurMulCLM (E := E) (fun u v =>
      if u ≠ v ∧ 0 < p u ∧ 0 < p v then
        (((p u * p v : ℝ) : ℂ))⁻¹ *
        ∑ xs : Fin (k + 1) → C,
          if xs i₀ = u ∧ xs i₁ = v then
            (∏ r : Fin (k + 1), F r (xs r)) *
            (L.map fun B => krewerasBlockWeight p xs B).prod
          else 0
      else 0)‖ ≤ 2
    have hfun_eq : (fun u v =>
        if u ≠ v ∧ 0 < p u ∧ 0 < p v then
          (((p u * p v : ℝ) : ℂ))⁻¹ *
          ∑ xs : Fin (k + 1) → C,
            if xs i₀ = u ∧ xs i₁ = v then
              (∏ r : Fin (k + 1), F r (xs r)) *
              (L.map fun B => krewerasBlockWeight p xs B).prod
            else 0
        else 0) = fun u v => if u ≠ v then (γ * Φ₀ u) * Φ₁ v else 0 :=
      funext fun u => funext fun v => hfactor u v
    rw [hfun_eq]
    have hΦ₀ : ∀ u, ‖Φ₀ u‖ ≤ 1 := fun u => by
      dsimp only [Φ₀]; split_ifs
      · rw [norm_prod]; exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun r _ => hF r u
      · simp
    have hΦ₁ : ∀ v, ‖Φ₁ v‖ ≤ 1 := fun v => by
      dsimp only [Φ₁]; split_ifs
      · rw [norm_prod]; exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun r _ => hF r v
      · simp
    have hγ : ‖γ‖ ≤ 1 := by
      dsimp only [γ]; rw [norm_prod]
      refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun B _ => ?_
      refine (norm_sum_le _ _).trans ?_
      calc ∑ z : C, ‖((p z : ℝ) : ℂ) * ∏ r ∈ B, F r z‖
          ≤ ∑ z : C, p z := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn z), norm_prod]
            exact mul_le_of_le_one_right (hp_nn z)
              (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun r _ => hF r z)
        _ = 1 := hp_sum
    have h1 := schurMulCLM_offDiag_bound (E := E) (fun u v => (γ * Φ₀ u) * Φ₁ v) zero_le_one fun u => by
      rw [norm_mul, norm_mul]
      calc ‖γ‖ * ‖Φ₀ u‖ * ‖Φ₁ u‖ ≤ 1 * 1 * 1 :=
            mul_le_mul (mul_le_mul hγ (hΦ₀ u) (norm_nonneg _) zero_le_one) (hΦ₁ u) (norm_nonneg _) (by norm_num)
        _ = 1 := by ring
    have h2 := schurMulCLM_rankOne_le (E := E) (fun u => γ * Φ₀ u) Φ₁ zero_le_one zero_le_one
      (fun u => by
        rw [norm_mul]
        calc ‖γ‖ * ‖Φ₀ u‖ ≤ 1 * 1 := mul_le_mul hγ (hΦ₀ u) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
      hΦ₁
    linarith

/-! #### Projective Rank-1 Approximation Calculus & Zero-Resolution Geodesic Model Schur Bounds -/

/-- Uniform finite rank-1 projective approximation of a tensor `W : (Fin k → C) → ℂ` with `ℓ¹` budget `B`. -/
def HasRank1Approx {k : ℕ} {C : Type*} (W : (Fin k → C) → ℂ) (B : ℝ) : Prop :=
  ∀ ε > 0, ∃ (N : ℕ) (c : Fin N → ℂ) (F : Fin N → Fin k → C → ℂ),
    (∀ a r u, ‖F a r u‖ ≤ 1) ∧
    (∑ a : Fin N, ‖c a‖ ≤ B) ∧
    (∀ xs : Fin k → C, ‖W xs - ∑ a : Fin N, c a * ∏ r : Fin k, F a r (xs r)‖ ≤ ε)

theorem HasRank1Approx.norm_le {k : ℕ} {C : Type*} {W : (Fin k → C) → ℂ} {B : ℝ}
    (hW : HasRank1Approx W B) (xs : Fin k → C) : ‖W xs‖ ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, c, F, hF, hc, happ⟩ := hW ε hε
  have hS : ‖∑ a : Fin N, c a * ∏ r : Fin k, F a r (xs r)‖ ≤ B := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a : Fin N, ‖c a * ∏ r : Fin k, F a r (xs r)‖
        ≤ ∑ a : Fin N, ‖c a‖ := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [norm_mul, norm_prod]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun r _ => hF a r (xs r))
      _ ≤ B := hc
  calc ‖W xs‖ = ‖(W xs - ∑ a : Fin N, c a * ∏ r : Fin k, F a r (xs r)) +
          ∑ a : Fin N, c a * ∏ r : Fin k, F a r (xs r)‖ := by rw [sub_add_cancel]
    _ ≤ ‖W xs - ∑ a : Fin N, c a * ∏ r : Fin k, F a r (xs r)‖ +
        ‖∑ a : Fin N, c a * ∏ r : Fin k, F a r (xs r)‖ := norm_add_le _ _
    _ ≤ ε + B := add_le_add (happ xs) hS
    _ = B + ε := add_comm _ _

theorem HasRank1Approx.one {k : ℕ} {C : Type*} :
    HasRank1Approx (fun _ : Fin k → C => (1 : ℂ)) 1 := by
  intro ε hε
  refine ⟨1, fun _ => 1, fun _ _ _ => 1, fun _ _ _ => by simp, by simp, fun _ => ?_⟩
  simp [hε.le]

theorem HasRank1Approx.conj {k : ℕ} {C : Type*} {W : (Fin k → C) → ℂ} {B : ℝ}
    (hW : HasRank1Approx W B) : HasRank1Approx (fun xs => star (W xs)) B := by
  intro ε hε
  obtain ⟨N, c, F, hF, hc, happ⟩ := hW ε hε
  refine ⟨N, fun a => star (c a), fun a r u => star (F a r u), fun a r u => by simpa using hF a r u,
    by simpa using hc, fun xs => ?_⟩
  have heq : star (W xs) - ∑ a : Fin N, star (c a) * ∏ r : Fin k, star (F a r (xs r)) =
      star (W xs - ∑ a : Fin N, c a * ∏ r : Fin k, F a r (xs r)) := by
    rw [star_sub, star_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => by rw [StarMul.star_mul, star_prod, mul_comm]
  rw [heq, norm_star]
  exact happ xs

theorem HasRank1Approx.comap {k : ℕ} {C C' : Type*} {W : (Fin k → C) → ℂ} {B : ℝ}
    (hW : HasRank1Approx W B) (f : C' → C) :
    HasRank1Approx (fun xs : Fin k → C' => W (fun r => f (xs r))) B := by
  intro ε hε
  obtain ⟨N, c, F, hF, hc, happ⟩ := hW ε hε
  exact ⟨N, c, fun a r u => F a r (f u), fun a r u => hF a r (f u), hc, fun xs => happ (fun r => f (xs r))⟩

theorem HasRank1Approx.comp_embed {r k : ℕ} {C : Type*} {W : (Fin r → C) → ℂ} {B : ℝ}
    (hW : HasRank1Approx W B) (φ : Fin r → Fin k) (hφ : Function.Injective φ) :
    HasRank1Approx (fun xs : Fin k → C => W (fun j => xs (φ j))) B := by
  intro ε hε
  obtain ⟨N, c, F, hF, hc, happ⟩ := hW ε hε
  let F' (a : Fin N) (i : Fin k) (u : C) : ℂ :=
    if hi : ∃ j : Fin r, φ j = i then F a hi.choose u else 1
  have hF' : ∀ a i u, ‖F' a i u‖ ≤ 1 := fun a i u => by
    dsimp only [F']; split_ifs with hi
    · exact hF a hi.choose u
    · simp
  refine ⟨N, c, F', hF', hc, fun xs => ?_⟩
  have hprod : ∀ a : Fin N, (∏ i : Fin k, F' a i (xs i)) = ∏ j : Fin r, F a j (xs (φ j)) := by
    intro a
    have hsub : (∏ i ∈ Finset.univ.image φ, F' a i (xs i)) = ∏ i : Fin k, F' a i (xs i) := by
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hnot => ?_
      dsimp only [F']
      have hne : ¬ ∃ j : Fin r, φ j = i := fun ⟨j, hj⟩ => hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
      rw [dif_neg hne]
    rw [← hsub, Finset.prod_image (fun j₁ _ j₂ _ h => hφ h)]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [F']
    have hex : ∃ j' : Fin r, φ j' = φ j := ⟨j, rfl⟩
    rw [dif_pos hex, hφ hex.choose_spec]
  simp_rw [hprod]
  exact happ (fun j => xs (φ j))

theorem HasRank1Approx.mul {k : ℕ} {C : Type*} {W₁ W₂ : (Fin k → C) → ℂ} {B₁ B₂ : ℝ}
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (h₁ : HasRank1Approx W₁ B₁) (h₂ : HasRank1Approx W₂ B₂) :
    HasRank1Approx (fun xs => W₁ xs * W₂ xs) (B₁ * B₂) := by
  intro ε hε
  let δ₁ : ℝ := ε / (2 * (B₂ + 1))
  let δ₂ : ℝ := ε / (2 * (B₁ + 1))
  have hδ₁ : 0 < δ₁ := by dsimp only [δ₁]; positivity
  have hδ₂ : 0 < δ₂ := by dsimp only [δ₂]; positivity
  obtain ⟨N₁, c₁, F₁, hF₁, hc₁, ha₁⟩ := h₁ δ₁ hδ₁
  obtain ⟨N₂, c₂, F₂, hF₂, hc₂, ha₂⟩ := h₂ δ₂ hδ₂
  let e : Fin (N₁ * N₂) ≃ Fin N₁ × Fin N₂ := finProdFinEquiv.symm
  let c (a : Fin (N₁ * N₂)) : ℂ := c₁ (e a).1 * c₂ (e a).2
  let F (a : Fin (N₁ * N₂)) (r : Fin k) (u : C) : ℂ := F₁ (e a).1 r u * F₂ (e a).2 r u
  refine ⟨N₁ * N₂, c, F, fun a r u => ?_, ?_, fun xs => ?_⟩
  · rw [norm_mul]
    calc ‖F₁ (e a).1 r u‖ * ‖F₂ (e a).2 r u‖ ≤ 1 * 1 :=
          mul_le_mul (hF₁ _ _ _) (hF₂ _ _ _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · have hsum : (∑ a : Fin (N₁ * N₂), ‖c a‖) = (∑ a₁ : Fin N₁, ‖c₁ a₁‖) * (∑ a₂ : Fin N₂, ‖c₂ a₂‖) := by
      rw [Fintype.sum_equiv e _ (fun p : Fin N₁ × Fin N₂ => ‖c₁ p.1 * c₂ p.2‖) (fun _ => rfl),
        Fintype.sum_prod_type]
      simp_rw [norm_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum]
    exact mul_le_mul hc₁ hc₂ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hB₁
  · let S₁ : ℂ := ∑ a₁ : Fin N₁, c₁ a₁ * ∏ r : Fin k, F₁ a₁ r (xs r)
    let S₂ : ℂ := ∑ a₂ : Fin N₂, c₂ a₂ * ∏ r : Fin k, F₂ a₂ r (xs r)
    have hprod_S : (∑ a : Fin (N₁ * N₂), c a * ∏ r : Fin k, F a r (xs r)) = S₁ * S₂ := by
      rw [Fintype.sum_equiv e _ (fun p : Fin N₁ × Fin N₂ =>
        (c₁ p.1 * c₂ p.2) * ∏ r : Fin k, (F₁ p.1 r (xs r) * F₂ p.2 r (xs r))) (fun _ => rfl),
        Fintype.sum_prod_type]
      dsimp only [S₁, S₂]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.prod_mul_distrib]; ring
    rw [hprod_S]
    have hS₂ : ‖S₂‖ ≤ B₂ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ a₂ : Fin N₂, ‖c₂ a₂ * ∏ r : Fin k, F₂ a₂ r (xs r)‖
          ≤ ∑ a₂ : Fin N₂, ‖c₂ a₂‖ := Finset.sum_le_sum fun a₂ _ => by
            rw [norm_mul, norm_prod]
            exact mul_le_of_le_one_right (norm_nonneg _)
              (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun r _ => hF₂ a₂ r (xs r))
        _ ≤ B₂ := hc₂
    have hW₁ : ‖W₁ xs‖ ≤ B₁ := h₁.norm_le xs
    have hsplit : W₁ xs * W₂ xs - S₁ * S₂ = W₁ xs * (W₂ xs - S₂) + (W₁ xs - S₁) * S₂ := by ring
    rw [hsplit]
    calc ‖W₁ xs * (W₂ xs - S₂) + (W₁ xs - S₁) * S₂‖
        ≤ ‖W₁ xs‖ * ‖W₂ xs - S₂‖ + ‖W₁ xs - S₁‖ * ‖S₂‖ := by
          simpa only [norm_mul] using norm_add_le (W₁ xs * (W₂ xs - S₂)) ((W₁ xs - S₁) * S₂)
      _ ≤ B₁ * δ₂ + δ₁ * B₂ := add_le_add
          (mul_le_mul hW₁ (ha₂ xs) (norm_nonneg _) hB₁)
          (mul_le_mul (ha₁ xs) hS₂ (norm_nonneg _) hδ₁.le)
      _ ≤ (B₁ + 1) * δ₂ + δ₁ * (B₂ + 1) := by nlinarith
      _ = ε / 2 + ε / 2 := by
          dsimp only [δ₁, δ₂]
          have hb1 : B₁ + 1 ≠ 0 := by linarith
          have hb2 : B₂ + 1 ≠ 0 := by linarith
          field_simp [hb1, hb2]
      _ = ε := add_halves ε

theorem HasRank1Approx.finset_prod {ι : Type*} [DecidableEq ι] {k : ℕ} {C : Type*}
    (s : Finset ι) (W : ι → (Fin k → C) → ℂ) (B : ι → ℝ)
    (hB : ∀ i ∈ s, 0 ≤ B i) (hW : ∀ i ∈ s, HasRank1Approx (W i) (B i)) :
    HasRank1Approx (fun xs => ∏ i ∈ s, W i xs) (∏ i ∈ s, B i) := by
  induction s using Finset.induction with
  | empty => simpa using HasRank1Approx.one
  | @insert a s ha ih =>
    have hWa : HasRank1Approx (W a) (B a) := hW a (Finset.mem_insert_self a s)
    have hBa : 0 ≤ B a := hB a (Finset.mem_insert_self a s)
    have hWs : HasRank1Approx (fun xs => ∏ i ∈ s, W i xs) (∏ i ∈ s, B i) :=
      ih (fun i hi => hB i (Finset.mem_insert_of_mem hi)) (fun i hi => hW i (Finset.mem_insert_of_mem hi))
    have hBs : 0 ≤ ∏ i ∈ s, B i := Finset.prod_nonneg fun i hi => hB i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.prod_insert ha] using hWa.mul hBa hBs hWs

/-- Pure `lam`-dependent projective norm ceiling for `cumulantProd J₀ m T` (ZERO `J₀, J, D, h`!). -/
def cumulantProjBound {lam : ℝ} (hl : 0 < lam) : {k : ℕ} → RootedCactus k → ℝ
  | 0, RootedCactus.empty => 1
  | _ + 1, RootedCactus.node V _ children =>
      ((nativeQCumulant_chebRep hl V.card).norm + 1) *
      ∏ s : Fin V.card, if 0 < gapLen V s then cumulantProjBound hl (children s) else 1

theorem cumulantProjBound_pos {lam : ℝ} (hl : 0 < lam) :
    ∀ {k : ℕ} (T : RootedCactus k), 0 < cumulantProjBound hl T
  | 0, RootedCactus.empty => by simp [cumulantProjBound]
  | _ + 1, RootedCactus.node V _ children => by
    rw [cumulantProjBound]
    have hnn : 0 ≤ (nativeQCumulant_chebRep hl V.card).norm :=
      (nativeQCumulant_chebRep hl V.card).norm_nonneg (lt_trans zero_lt_one (chebR_gt_one hl)).le
    have hp : 0 < ∏ s : Fin V.card, if 0 < gapLen V s then cumulantProjBound hl (children s) else 1 :=
      Finset.prod_pos fun s _ => by split_ifs; exact cumulantProjBound_pos hl (children s); exact zero_lt_one
    positivity

/-- Projective rank-1 approximation of `normCumulantArray J₀ m r` (`1 ≤ r ≤ 6`) whenever
`projEntryNorm (normCumulantArray J₀ m r - normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r) ≤ 1`:
ZERO growing `J₀`, `J`, `K`, `D/n_*`, or `h` factor on the coarse discrepancy (Kill Criterion #6)! -/
theorem normCumulantArray_hasRank1Approx {lam : ℝ} (hl : 0 < lam) {J₀ r : ℕ}
    (hJ₀ : 0 < J₀) (hr1 : 1 ≤ r) (hr6 : r ≤ 6)
    (m : List (Fin J₀) → ℂ)
    (hdisc : projEntryNorm (fun αs : Fin r → Fin J₀ =>
      normCumulantArray J₀ m r αs - normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r αs) ≤ 1) :
    HasRank1Approx (normCumulantArray J₀ m r) ((nativeQCumulant_chebRep hl r).norm + 1) := by
  intro ε hε
  let cQ := nativeQCumulant_chebRep hl r
  have hR1 : 1 < chebR lam := chebR_gt_one hl
  have hsum_abs : Summable (fun ns : Fin r → ℕ => |cQ.coeff ns|) :=
    cQ.summable_weighted.of_nonneg_of_le (fun _ => abs_nonneg _) fun ns =>
      le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR1.le)
  -- Pick a finite truncation `S` of `Fin r → ℕ` whose absolute tail is `≤ ε`!
  have hhas : Tendsto (fun S : Finset (Fin r → ℕ) => ∑ ns ∈ S, |cQ.coeff ns|) atTop
      (𝓝 (∑' ns : Fin r → ℕ, |cQ.coeff ns|)) := hsum_abs.hasSum
  rw [Metric.tendsto_atTop] at hhas
  obtain ⟨S, hS⟩ := hhas ε hε
  have hS_tail : (∑' ns : Fin r → ℕ, |cQ.coeff ns|) - ∑ ns ∈ S, |cQ.coeff ns| ≤ ε := by
    have hle : ∑ ns ∈ S, |cQ.coeff ns| ≤ ∑' ns : Fin r → ℕ, |cQ.coeff ns| :=
      hsum_abs.sum_le_tsum S fun _ _ => abs_nonneg _
    have hd := (hS S le_rfl).le
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hd
    exact hd
  let Δ (βs : Fin r → Fin J₀) : ℂ :=
    normCumulantArray J₀ m r βs - normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r βs
  -- Index set `ι := S ⊕ (Fin r → Fin J₀)`, reindexed to `Fin N`!
  let ι := (S : Type) ⊕ (Fin r → Fin J₀)
  let N := Fintype.card ι
  let e : Fin N ≃ ι := (Fintype.equivFin ι).symm
  let c (a : Fin N) : ℂ :=
    match e a with
    | Sum.inl ns => ((cQ.coeff ns.val : ℝ) : ℂ)
    | Sum.inr βs => Δ βs
  let F (a : Fin N) (j : Fin r) (α : Fin J₀) : ℂ :=
    match e a with
    | Sum.inl ns => ((cellCheb hl hJ₀ (ns.val j) α : ℝ) : ℂ)
    | Sum.inr βs => if α = βs j then 1 else 0
  refine ⟨N, c, F, fun a j α => ?_, ?_, fun αs => ?_⟩
  · dsimp only [F]
    cases e a with
    | inl ns =>
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact cellCheb_abs_le_one hl hJ₀ (ns.val j) α
    | inr βs => by_cases h : α = βs j <;> simp [h]
  · have hsum_c : (∑ a : Fin N, ‖c a‖) = (∑ ns ∈ S, |cQ.coeff ns|) + projEntryNorm Δ := by
      rw [Fintype.sum_equiv e (fun a => ‖c a‖) (fun x : ι => match x with
        | Sum.inl ns => ‖((cQ.coeff ns.val : ℝ) : ℂ)‖
        | Sum.inr βs => ‖Δ βs‖) (fun a => by dsimp only [c]; cases e a <;> rfl), Fintype.sum_sum_type]
      congr 1
      · rw [Finset.sum_coe_sort S (fun ns => ‖((cQ.coeff ns : ℝ) : ℂ)‖)]
        refine Finset.sum_congr rfl fun ns _ => by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hsum_c]
    have hS_le : ∑ ns ∈ S, |cQ.coeff ns| ≤ cQ.norm :=
      (hsum_abs.sum_le_tsum S fun _ _ => abs_nonneg _).trans (nativeQCumulant_chebRep_tsum_abs_le_norm hl r)
    exact add_le_add hS_le hdisc
  · have hsum_eval : (∑ a : Fin N, c a * ∏ j : Fin r, F a j (αs j)) =
        ((∑ ns ∈ S, cQ.coeff ns * ∏ j : Fin r, cellCheb hl hJ₀ (ns j) (αs j) : ℝ) : ℂ) + Δ αs := by
      rw [Fintype.sum_equiv e (fun a => c a * ∏ j : Fin r, F a j (αs j)) (fun x : ι => match x with
        | Sum.inl ns => ((cQ.coeff ns.val : ℝ) : ℂ) * ∏ j : Fin r, ((cellCheb hl hJ₀ (ns.val j) (αs j) : ℝ) : ℂ)
        | Sum.inr βs => Δ βs * ∏ j : Fin r, (if αs j = βs j then (1 : ℂ) else 0))
        (fun a => by dsimp only [c, F]; cases e a <;> rfl),
        Fintype.sum_sum_type]
      congr 1
      · rw [Finset.sum_coe_sort S (fun ns => ((cQ.coeff ns : ℝ) : ℂ) * ∏ j : Fin r, ((cellCheb hl hJ₀ (ns j) (αs j) : ℝ) : ℂ))]
        push_cast; rfl
      · rw [Finset.sum_eq_single αs]
        · simp
        · intro βs _ hne
          have hne_j : ∃ j : Fin r, αs j ≠ βs j := by
            by_contra hall; push_neg at hall; exact hne (funext fun j => (hall j).symm)
          obtain ⟨j, hj⟩ := hne_j
          have hp0 : (∏ i : Fin r, (if αs i = βs i then (1 : ℂ) else 0)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
          dsimp only
          rw [hp0, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum_eval]
    have hnat : normCumulantArray J₀ m r αs -
          (((∑ ns ∈ S, cQ.coeff ns * ∏ j : Fin r, cellCheb hl hJ₀ (ns j) (αs j) : ℝ) : ℂ) + Δ αs) =
        (((∑' ns : Fin r → ℕ, cQ.coeff ns * ∏ j : Fin r, cellCheb hl hJ₀ (ns j) (αs j)) -
          ∑ ns ∈ S, cQ.coeff ns * ∏ j : Fin r, cellCheb hl hJ₀ (ns j) (αs j) : ℝ) : ℂ) := by
      dsimp only [Δ]
      rw [show normCumulantArray J₀ m r αs -
          (((∑ ns ∈ S, cQ.coeff ns * ∏ j : Fin r, cellCheb hl hJ₀ (ns j) (αs j) : ℝ) : ℂ) +
            (normCumulantArray J₀ m r αs - normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r αs)) =
          normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r αs -
          ((∑ ns ∈ S, cQ.coeff ns * ∏ j : Fin r, cellCheb hl hJ₀ (ns j) (αs j) : ℝ) : ℂ) by ring,
        normCumulantArray_native_eq_cellAvg_le_six hl hJ₀ hr6 αs,
        nativeCumulantCellAvg_eq_tsum_cheb hl hJ₀ (by omega : 0 < r) αs]
      push_cast; rfl
    rw [hnat, Complex.norm_real, Real.norm_eq_abs]
    let f (ns : Fin r → ℕ) : ℝ := cQ.coeff ns * ∏ j : Fin r, cellCheb hl hJ₀ (ns j) (αs j)
    have hf_le : ∀ ns, |f ns| ≤ |cQ.coeff ns| := fun ns => by
      dsimp only [f]; rw [abs_mul, Finset.abs_prod]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => cellCheb_abs_le_one hl hJ₀ (ns j) (αs j))
    have hf_sum : Summable f :=
      Summable.of_abs (hsum_abs.of_nonneg_of_le (fun _ => abs_nonneg _) hf_le)
    have hdiff_tsum : (∑' ns, f ns) - ∑ ns ∈ S, f ns = ∑' ns : ↥((S : Set (Fin r → ℕ))ᶜ), f ns.val := by
      have h1 := hf_sum.sum_add_tsum_compl (s := S)
      linarith
    have hdiff_abs : (∑' ns, |cQ.coeff ns|) - ∑ ns ∈ S, |cQ.coeff ns| =
        ∑' ns : ↥((S : Set (Fin r → ℕ))ᶜ), |cQ.coeff ns.val| := by
      have h1 := hsum_abs.sum_add_tsum_compl (s := S)
      linarith
    rw [hdiff_tsum]
    calc |∑' ns : ↥((S : Set (Fin r → ℕ))ᶜ), f ns.val|
        ≤ ∑' ns : ↥((S : Set (Fin r → ℕ))ᶜ), |f ns.val| := by
          simpa only [Real.norm_eq_abs] using
            norm_tsum_le_tsum_norm (hf_sum.subtype _).norm
      _ ≤ ∑' ns : ↥((S : Set (Fin r → ℕ))ᶜ), |cQ.coeff ns.val| :=
          (hf_sum.abs.subtype _).tsum_le_tsum (fun ns => hf_le ns.val) (hsum_abs.subtype _)
      _ = (∑' ns, |cQ.coeff ns|) - ∑ ns ∈ S, |cQ.coeff ns| := hdiff_abs.symm
      _ ≤ ε := hS_tail

/-- Projective rank-1 approximation of `cumulantProd J₀ m T` for ANY `T : RootedCactus k` (`k ≤ 6`)! -/
theorem cumulantProd_hasRank1Approx {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (m : List (Fin J₀) → ℂ)
    (hdisc : ∀ r ∈ Finset.Icc 1 6, projEntryNorm (fun αs : Fin r → Fin J₀ =>
      normCumulantArray J₀ m r αs - normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r αs) ≤ 1) :
    ∀ {k : ℕ} (hk : k ≤ 6) (T : RootedCactus k),
      HasRank1Approx (cumulantProd J₀ m T) (cumulantProjBound hl T)
  | 0, _, RootedCactus.empty => HasRank1Approx.one
  | k + 1, hk, RootedCactus.node V h0 children => by
    have hr1 : 1 ≤ V.card := Finset.card_pos.mpr ⟨_, h0⟩
    have hr6 : V.card ≤ 6 := (Finset.card_le_univ V).trans (by simp; omega)
    have houter_raw := normCumulantArray_hasRank1Approx hl hJ₀ hr1 hr6 m
      (hdisc V.card (Finset.mem_Icc.mpr ⟨hr1, hr6⟩))
    have houter : HasRank1Approx (fun αs : Fin (k + 1) → Fin J₀ =>
        normCumulantArray J₀ m V.card (outerBlockLabels V αs))
        ((nativeQCumulant_chebRep hl V.card).norm + 1) :=
      houter_raw.comp_embed (outerIdx V) (outerIdx_strictMono V).injective
    have hchildren : HasRank1Approx (fun αs : Fin (k + 1) → Fin J₀ =>
        ∏ s : Fin V.card,
          if 0 < gapLen V s then cumulantProd J₀ m (children s) (fun i => αs (gapEmbed V s i)) else 1)
        (∏ s : Fin V.card, if 0 < gapLen V s then cumulantProjBound hl (children s) else 1) := by
      refine HasRank1Approx.finset_prod Finset.univ _ _ (fun s _ => ?_) (fun s _ => ?_)
      · split_ifs
        · exact (cumulantProjBound_pos hl (children s)).le
        · exact zero_le_one
      · split_ifs with hpos
        · have hgle : gapLen V s ≤ 6 := (gapLen_lt V s).le.trans (by omega)
          exact (cumulantProd_hasRank1Approx hl hJ₀ m hdisc hgle (children s)).comp_embed
            (gapEmbed V s) (gapEmbed_injective V s)
        · exact HasRank1Approx.one
    have hB1 : 0 ≤ (nativeQCumulant_chebRep hl V.card).norm + 1 := by
      linarith [(nativeQCumulant_chebRep hl V.card).norm_nonneg (lt_trans zero_lt_one (chebR_gt_one hl)).le]
    have hB2 : 0 ≤ ∏ s : Fin V.card, if 0 < gapLen V s then cumulantProjBound hl (children s) else 1 :=
      Finset.prod_nonneg fun s _ => by split_ifs; exact (cumulantProjBound_pos hl (children s)).le; exact zero_le_one
    exact houter.mul hB1 hB2 hchildren

/-- Projective rank-1 approximation of `cellDressedTensor hl hJ ξ` on `Fin 4 → Fin J₀ × Fin J`,
with `ℓ¹` bound `(nativeG4_chebRep hl).norm * C_emb * hsNorm s ξ` (ZERO `J₀, J, D, h`!). -/
theorem cellDressedTensor_hasRank1Approx {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s) :
    ∃ C_dress : ℝ, 0 < C_dress ∧
      ∀ {J₀ J : ℕ} (hJ : 0 < J) {h : ℕ} (ξ : HeadIdx4 h → ℂ),
        HasRank1Approx
          (fun xs : Fin 4 → Fin J₀ × Fin J => cellDressedTensor hl hJ ξ (xs 0) (xs 1) (xs 2) (xs 3))
          (C_dress * hsNorm s ξ) := by
  obtain ⟨C_emb, hCemb, hemb⟩ := head_l1_weight_le_hsNorm hl hs
  let cG := nativeG4_chebRep hl
  have hR1 : 1 < chebR lam := chebR_gt_one hl
  have hcG_nn : 0 ≤ cG.norm := cG.norm_nonneg (lt_trans zero_lt_one hR1).le
  refine ⟨(cG.norm + 1) * C_emb, by positivity, fun {J₀ J} hJ {h} ξ ε hε => ?_⟩
  have hsum_G : Summable (fun α : Fin 4 → ℕ => |cG.coeff α|) :=
    cG.summable_weighted.of_nonneg_of_le (fun _ => abs_nonneg _) fun α =>
      le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR1.le)
  have htsum_G : (∑' α : Fin 4 → ℕ, |cG.coeff α|) ≤ cG.norm := by
    refine hsum_G.tsum_le_tsum (fun α => le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR1.le))
      cG.summable_weighted
  let scale : ℝ := C_emb * hsNorm s ξ + 1
  have hscale_pos : 0 < scale := by dsimp only [scale]; have := Real.sqrt_nonneg (hsNormSq s ξ); positivity
  let δ : ℝ := ε / scale
  have hδ : 0 < δ := div_pos hε hscale_pos
  have hhas : Tendsto (fun S : Finset (Fin 4 → ℕ) => ∑ α ∈ S, |cG.coeff α|) atTop
      (𝓝 (∑' α : Fin 4 → ℕ, |cG.coeff α|)) := hsum_G.hasSum
  rw [Metric.tendsto_atTop] at hhas
  obtain ⟨S, hS⟩ := hhas δ hδ
  have hS_tail : (∑' α : Fin 4 → ℕ, |cG.coeff α|) - ∑ α ∈ S, |cG.coeff α| ≤ δ := by
    have hle := hsum_G.sum_le_tsum S fun _ _ => abs_nonneg _
    have hd := (hS S le_rfl).le
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hd
    exact hd
  let rad := bohrRawRadius lam
  have ha : 0 < rad :=
    div_pos zero_lt_two (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))))
  let ι := {α // α ∈ S} × HeadIdx4 h
  let N := Fintype.card ι
  let e : Fin N ≃ ι := (Fintype.equivFin ι).symm
  let wM (m : HeadIdx4 h) (r : Fin 4) : ℝ := qHermiteConst lam * ((m.val r : ℝ) + 1)
  have hwM_pos : ∀ m r, 0 < wM m r := fun m r => by
    dsimp only [wM]; have := qHermiteConst_pos hl; positivity
  let c (a : Fin N) : ℂ :=
    let α := (e a).1.val
    let m := (e a).2
    ((cG.coeff α : ℝ) : ℂ) * ξ m * (((∏ r : Fin 4, wM m r : ℝ) : ℂ))
  let F (a : Fin N) (r : Fin 4) (u : Fin J₀ × Fin J) : ℂ :=
    let α := (e a).1.val
    let m := (e a).2
    let x := newCellRep hl hJ u.2
    (((Polynomial.Chebyshev.T ℝ (α r : ℤ)).eval (x / rad) *
      orthoQHermite lam (m.val r) x / wM m r : ℝ) : ℂ)
  refine ⟨N, c, F, fun a r u => ?_, ?_, fun xs => ?_⟩
  · dsimp only [F]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (hwM_pos _ _)]
    rw [div_le_one (hwM_pos _ _)]
    have hx := newCellRep_mem hl hJ u.2
    have ht : |(Polynomial.Chebyshev.T ℝ (((e a).1.val r : ℕ) : ℤ)).eval (newCellRep hl hJ u.2 / rad)| ≤ 1 :=
      abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hx)
    have ho := orthoQHermite_abs_le hl ((e a).2.val r) hx
    exact (mul_le_mul ht ho (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · have hsum_c : (∑ a : Fin N, ‖c a‖) =
        (∑ α ∈ S, |cG.coeff α|) * ∑ m : HeadIdx4 h,
          ‖ξ m‖ * ((qHermiteConst lam) ^ 4 * ∏ r : Fin 4, ((m.val r : ℝ) + 1)) := by
      rw [Fintype.sum_equiv e _ (fun p : ι =>
          |cG.coeff p.1.val| * (‖ξ p.2‖ * ((qHermiteConst lam) ^ 4 * ∏ r : Fin 4, ((p.2.val r : ℝ) + 1))))
        (fun a => by
          dsimp only [c, wM]
          have hprod_nn : 0 ≤ (qHermiteConst lam) ^ 4 * ∏ r : Fin 4, (((e a).2.val r : ℝ) + 1) :=
            mul_nonneg (pow_nonneg (qHermiteConst_pos hl).le 4) (Finset.prod_nonneg fun _ _ => by positivity)
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            abs_of_nonneg hprod_nn]
          ring)]
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_coe_sort S (fun α => ∑ m : HeadIdx4 h, |cG.coeff α| * (‖ξ m‖ * ((qHermiteConst lam) ^ 4 * ∏ r : Fin 4, ((m.val r : ℝ) + 1))))]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum_c]
    have hS_le : ∑ α ∈ S, |cG.coeff α| ≤ cG.norm + 1 :=
      ((hsum_G.sum_le_tsum S fun _ _ => abs_nonneg _).trans htsum_G).trans (by linarith)
    calc (∑ α ∈ S, |cG.coeff α|) * ∑ m : HeadIdx4 h, ‖ξ m‖ * ((qHermiteConst lam) ^ 4 * ∏ r : Fin 4, ((m.val r : ℝ) + 1))
        ≤ (cG.norm + 1) * (C_emb * hsNorm s ξ) :=
          mul_le_mul hS_le (hemb h ξ) (Finset.sum_nonneg fun _ _ => by have := (qHermiteConst_pos hl).le; positivity)
            (by linarith)
      _ = (cG.norm + 1) * C_emb * hsNorm s ξ := by ring
  · -- Evaluate the finite rank-1 sum as `(G4_S * profileVal ξ)`!
    have hsum_eval : (∑ a : Fin N, c a * ∏ r : Fin 4, F a r (xs r)) =
        (((∑ α ∈ S, cG.coeff α * ∏ r : Fin 4,
            (Polynomial.Chebyshev.T ℝ (α r : ℤ)).eval (newCellRep hl hJ (xs r).2 / rad) : ℝ) : ℂ)) *
        profileVal lam ξ (newCellRep hl hJ (xs 0).2) (newCellRep hl hJ (xs 1).2)
          (newCellRep hl hJ (xs 2).2) (newCellRep hl hJ (xs 3).2) := by
      rw [Fintype.sum_equiv e _ (fun p : ι =>
        (((cG.coeff p.1.val * ∏ r : Fin 4,
            (Polynomial.Chebyshev.T ℝ (p.1.val r : ℤ)).eval (newCellRep hl hJ (xs r).2 / rad) : ℝ) : ℂ)) *
        (ξ p.2 * ((orthoBasis4 lam p.2.val ![newCellRep hl hJ (xs 0).2, newCellRep hl hJ (xs 1).2,
          newCellRep hl hJ (xs 2).2, newCellRep hl hJ (xs 3).2] : ℝ) : ℂ)))
        (fun a => by
          dsimp only [c, F, orthoBasis4]
          have hvec : ∀ r : Fin 4,
              ![newCellRep hl hJ (xs 0).2, newCellRep hl hJ (xs 1).2,
                newCellRep hl hJ (xs 2).2, newCellRep hl hJ (xs 3).2] r = newCellRep hl hJ (xs r).2 := by
            intro r; fin_cases r <;> rfl
          simp_rw [hvec]
          rw [← Complex.ofReal_prod]
          have hprod_div : (∏ r : Fin 4, wM (e a).2 r) *
              (∏ r : Fin 4, ((Polynomial.Chebyshev.T ℝ (((e a).1.val r : ℕ) : ℤ)).eval (newCellRep hl hJ (xs r).2 / rad) *
                orthoQHermite lam ((e a).2.val r) (newCellRep hl hJ (xs r).2) / wM (e a).2 r)) =
              (∏ r : Fin 4, (Polynomial.Chebyshev.T ℝ (((e a).1.val r : ℕ) : ℤ)).eval (newCellRep hl hJ (xs r).2 / rad)) *
              (∏ r : Fin 4, orthoQHermite lam ((e a).2.val r) (newCellRep hl hJ (xs r).2)) := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun r _ => ?_
            have hne := (hwM_pos (e a).2 r).ne'
            field_simp [hne]
          calc ((cG.coeff (e a).1.val : ℝ) : ℂ) * ξ (e a).2 * ((∏ r : Fin 4, wM (e a).2 r : ℝ) : ℂ) *
                ((∏ r : Fin 4, ((Polynomial.Chebyshev.T ℝ (((e a).1.val r : ℕ) : ℤ)).eval (newCellRep hl hJ (xs r).2 / rad) *
                  orthoQHermite lam ((e a).2.val r) (newCellRep hl hJ (xs r).2) / wM (e a).2 r) : ℝ) : ℂ)
              = ((cG.coeff (e a).1.val : ℝ) : ℂ) * ξ (e a).2 *
                (((∏ r : Fin 4, wM (e a).2 r) *
                  ∏ r : Fin 4, ((Polynomial.Chebyshev.T ℝ (((e a).1.val r : ℕ) : ℤ)).eval (newCellRep hl hJ (xs r).2 / rad) *
                    orthoQHermite lam ((e a).2.val r) (newCellRep hl hJ (xs r).2) / wM (e a).2 r) : ℝ) : ℂ) := by
                push_cast; ring
            _ = _ := by rw [hprod_div]; push_cast; ring)]
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_coe_sort S (fun α => ∑ m : HeadIdx4 h,
        (((cG.coeff α * ∏ r : Fin 4,
            (Polynomial.Chebyshev.T ℝ (α r : ℤ)).eval (newCellRep hl hJ (xs r).2 / rad) : ℝ) : ℂ)) *
        (ξ m * ((orthoBasis4 lam m.val ![newCellRep hl hJ (xs 0).2, newCellRep hl hJ (xs 1).2,
          newCellRep hl hJ (xs 2).2, newCellRep hl hJ (xs 3).2] : ℝ) : ℂ)))]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      push_cast; rfl
    rw [hsum_eval]
    unfold cellDressedTensor
    rw [← sub_mul, norm_mul]
    have hG4_eq : nativeGKernel lam (newCellRep hl hJ (xs 0).2) (newCellRep hl hJ (xs 1).2) *
          nativeGKernel lam (newCellRep hl hJ (xs 1).2) (newCellRep hl hJ (xs 2).2) *
          nativeGKernel lam (newCellRep hl hJ (xs 2).2) (newCellRep hl hJ (xs 3).2) *
          nativeGKernel lam (newCellRep hl hJ (xs 3).2) (newCellRep hl hJ (xs 0).2) =
        ∑' α : Fin 4 → ℕ, cG.coeff α * ∏ r : Fin 4,
          (Polynomial.Chebyshev.T ℝ (α r : ℤ)).eval (newCellRep hl hJ (xs r).2 / rad) := by
      have hev := cG.eq_eval (fun r : Fin 4 => newCellRep hl hJ (xs r).2) (fun r => newCellRep_mem hl hJ (xs r).2)
      simpa [cG, nativeG4_chebRep, rad] using hev
    have hG_err : ‖(((nativeGKernel lam (newCellRep hl hJ (xs 0).2) (newCellRep hl hJ (xs 1).2) *
            nativeGKernel lam (newCellRep hl hJ (xs 1).2) (newCellRep hl hJ (xs 2).2) *
            nativeGKernel lam (newCellRep hl hJ (xs 2).2) (newCellRep hl hJ (xs 3).2) *
            nativeGKernel lam (newCellRep hl hJ (xs 3).2) (newCellRep hl hJ (xs 0).2) : ℝ) : ℂ)) -
          (((∑ α ∈ S, cG.coeff α * ∏ r : Fin 4,
            (Polynomial.Chebyshev.T ℝ (α r : ℤ)).eval (newCellRep hl hJ (xs r).2 / rad) : ℝ) : ℂ))‖ ≤ δ := by
      rw [hG4_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      let g (α : Fin 4 → ℕ) : ℝ := cG.coeff α * ∏ r : Fin 4,
        (Polynomial.Chebyshev.T ℝ (α r : ℤ)).eval (newCellRep hl hJ (xs r).2 / rad)
      have hg_le : ∀ α, |g α| ≤ |cG.coeff α| := fun α => by
        dsimp only [g]; rw [abs_mul, Finset.abs_prod]
        refine mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun r _ => ?_)
        exact abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact newCellRep_mem hl hJ (xs r).2)
      have hg_sum : Summable g := Summable.of_abs (hsum_G.of_nonneg_of_le (fun _ => abs_nonneg _) hg_le)
      have h1 : (∑' α, g α) - ∑ α ∈ S, g α = ∑' α : ↥((S : Set (Fin 4 → ℕ))ᶜ), g α.val := by
        have := hg_sum.sum_add_tsum_compl (s := S); linarith
      have h2 : (∑' α, |cG.coeff α|) - ∑ α ∈ S, |cG.coeff α| = ∑' α : ↥((S : Set (Fin 4 → ℕ))ᶜ), |cG.coeff α.val| := by
        have := hsum_G.sum_add_tsum_compl (s := S); linarith
      rw [h1]
      calc |∑' α : ↥((S : Set (Fin 4 → ℕ))ᶜ), g α.val|
          ≤ ∑' α : ↥((S : Set (Fin 4 → ℕ))ᶜ), |g α.val| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hg_sum.subtype _).norm
        _ ≤ ∑' α : ↥((S : Set (Fin 4 → ℕ))ᶜ), |cG.coeff α.val| :=
            (hg_sum.abs.subtype _).tsum_le_tsum (fun α => hg_le α.val) (hsum_G.subtype _)
        _ = (∑' α, |cG.coeff α|) - ∑ α ∈ S, |cG.coeff α| := h2.symm
        _ ≤ δ := hS_tail
    have hprof_le : ‖profileVal lam ξ (newCellRep hl hJ (xs 0).2) (newCellRep hl hJ (xs 1).2)
          (newCellRep hl hJ (xs 2).2) (newCellRep hl hJ (xs 3).2)‖ ≤ C_emb * hsNorm s ξ := by
      unfold profileVal
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun m _ => ?_).trans (hemb h ξ)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      unfold orthoBasis4; rw [Finset.abs_prod]
      calc ∏ r : Fin 4, |orthoQHermite lam (m.val r) (![newCellRep hl hJ (xs 0).2, newCellRep hl hJ (xs 1).2,
              newCellRep hl hJ (xs 2).2, newCellRep hl hJ (xs 3).2] r)|
          ≤ ∏ r : Fin 4, (qHermiteConst lam * ((m.val r : ℝ) + 1)) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun r _ =>
              orthoQHermite_abs_le hl (m.val r) (by fin_cases r <;> exact newCellRep_mem hl hJ _)
        _ = (qHermiteConst lam) ^ 4 * ∏ r : Fin 4, ((m.val r : ℝ) + 1) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc ‖_‖ * ‖profileVal lam ξ _ _ _ _‖
        ≤ δ * (C_emb * hsNorm s ξ) := mul_le_mul hG_err hprof_le (norm_nonneg _) hδ.le
      _ ≤ δ * scale := mul_le_mul_of_nonneg_left (by dsimp only [scale]; linarith) hδ.le
      _ = ε := div_mul_cancel₀ ε hscale_pos.ne'

/-- **Master Zero-Resolution Cactus Schur Norm Bound:**
for ANY `T : RootedCactus (k + 1)` (`k + 1 ≤ 6`), ANY `i₀ ≠ i₁`, ANY probability weights
`p u = nCell u / D` (`∑ p = 1`), ANY `m` within `projEntryNorm ≤ 1` of `nativeCoarseMoment`,
and ANY test tensor `W` with `HasRank1Approx W B_W`:
`‖schurMulCLM M_{W, T}‖ ≤ 2 * B_W * cumulantProjBound hl T`! -/
theorem model_rank1_cactus_schur_le {lam : ℝ} (hl : 0 < lam)
    {k J₀ J D : ℕ} (hk6 : k + 1 ≤ 6) (hJ₀ : 0 < J₀) (hD_eq : D = J₀ * (D / J₀))
    {E : Fin J₀ × Fin J → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (nCell : Fin J₀ × Fin J → ℝ)
    (hp_nn : ∀ u, 0 ≤ nCell u / (D : ℝ))
    (hp_sum : ∑ u : Fin J₀ × Fin J, nCell u / (D : ℝ) = 1)
    (m : List (Fin J₀) → ℂ)
    (hdisc : ∀ r ∈ Finset.Icc 1 6, projEntryNorm (fun αs : Fin r → Fin J₀ =>
      normCumulantArray J₀ m r αs - normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r αs) ≤ 1)
    (T : RootedCactus (k + 1)) {i₀ i₁ : Fin (k + 1)} (hi : i₀ ≠ i₁)
    (W : (Fin (k + 1) → Fin J₀ × Fin J) → ℂ) {B_W : ℝ} (hBW : 0 ≤ B_W)
    (hW : HasRank1Approx W B_W) :
    let p (u : Fin J₀ × Fin J) : ℝ := nCell u / (D : ℝ)
    ‖schurMulCLM (E := E) (fun u v =>
      if u ≠ v ∧ 0 < p u ∧ 0 < p v then
        (((p u * p v : ℝ) : ℂ))⁻¹ *
        ∑ xs : Fin (k + 1) → Fin J₀ × Fin J,
          if xs i₀ = u ∧ xs i₁ = v then
            W xs * (condNCCactusVal J₀ (D / J₀) nCell m T (fun r => .joint (xs r)) / (J₀ : ℂ))
          else 0
      else 0)‖ ≤ 2 * B_W * cumulantProjBound hl T := by
  intro p
  have hcum : HasRank1Approx (fun xs : Fin (k + 1) → Fin J₀ × Fin J =>
      cumulantProd J₀ m T (fun r => (xs r).1)) (cumulantProjBound hl T) :=
    (cumulantProd_hasRank1Approx hl hJ₀ m hdisc hk6 T).comap Prod.fst
  have hprod : HasRank1Approx (fun xs : Fin (k + 1) → Fin J₀ × Fin J =>
      W xs * cumulantProd J₀ m T (fun r => (xs r).1)) (B_W * cumulantProjBound hl T) :=
    hW.mul hBW (cumulantProjBound_pos hl T).le hcum
  -- Rewrite `condNCCactusVal / J₀` via `condNCCactusVal_div_J0_eq`!
  have hmat_eq : (fun u v =>
      if u ≠ v ∧ 0 < p u ∧ 0 < p v then
        (((p u * p v : ℝ) : ℂ))⁻¹ *
        ∑ xs : Fin (k + 1) → Fin J₀ × Fin J,
          if xs i₀ = u ∧ xs i₁ = v then
            W xs * (condNCCactusVal J₀ (D / J₀) nCell m T (fun r => .joint (xs r)) / (J₀ : ℂ))
          else 0
      else 0) =
      fun u v =>
      if u ≠ v ∧ 0 < p u ∧ 0 < p v then
        (((p u * p v : ℝ) : ℂ))⁻¹ *
        ∑ xs : Fin (k + 1) → Fin J₀ × Fin J,
          if xs i₀ = u ∧ xs i₁ = v then
            (W xs * cumulantProd J₀ m T (fun r => (xs r).1)) *
            ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod
          else 0
      else 0 := by
    funext u v; split_ifs with hcond
    · congr 1; refine Finset.sum_congr rfl fun xs _ => ?_
      split_ifs
      · rw [condNCCactusVal_div_J0_eq hJ₀ hD_eq nCell m T xs, mul_assoc]
      · rfl
    · rfl
  rw [hmat_eq]
  -- Finish via `le_of_forall_pos_le_add` using `hprod` + `kreweras_rankOne_schur_le`!
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let K : ℝ := (Fintype.card (Fin J₀ × Fin J) : ℝ)
  let pmin_inv : ℝ := ∑ u : Fin J₀ × Fin J, if 0 < p u then (p u)⁻¹ else 0
  let scale : ℝ := K ^ 2 * (pmin_inv ^ 2 + 1) * (K ^ (k + 1) + 1) + 1
  have hscale_pos : 0 < scale := by dsimp only [scale, pmin_inv, K]; positivity
  let δ : ℝ := ε / scale
  have hδ : 0 < δ := div_pos hε hscale_pos
  obtain ⟨N, c, F, hF, hc, happ⟩ := hprod δ hδ
  let M_full (u v : Fin J₀ × Fin J) : ℂ :=
    if u ≠ v ∧ 0 < p u ∧ 0 < p v then
      (((p u * p v : ℝ) : ℂ))⁻¹ *
      ∑ xs : Fin (k + 1) → Fin J₀ × Fin J,
        if xs i₀ = u ∧ xs i₁ = v then
          (W xs * cumulantProd J₀ m T (fun r => (xs r).1)) *
          ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod
        else 0
    else 0
  let M_term (a : Fin N) (u v : Fin J₀ × Fin J) : ℂ :=
    if u ≠ v ∧ 0 < p u ∧ 0 < p v then
      (((p u * p v : ℝ) : ℂ))⁻¹ *
      ∑ xs : Fin (k + 1) → Fin J₀ × Fin J,
        if xs i₀ = u ∧ xs i₁ = v then
          (∏ r : Fin (k + 1), F a r (xs r)) *
          ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod
        else 0
    else 0
  let M_app (u v : Fin J₀ × Fin J) : ℂ := ∑ a : Fin N, c a * M_term a u v
  have htri : ‖schurMulCLM (E := E) M_full‖ ≤
      ‖schurMulCLM (E := E) M_app‖ + ‖schurMulCLM (E := E) (fun u v => M_full u v - M_app u v)‖ := by
    have hsplit : schurMulCLM (E := E) M_full =
        schurMulCLM (E := E) M_app + schurMulCLM (E := E) (fun u v => M_full u v - M_app u v) := by
      ext1 A; ext x y; simp [schurMulCLM_apply, schurMul, ContinuousLinearMap.add_apply]; ring
    rw [hsplit]; exact ContinuousLinearMap.opNorm_add_le _ _
  have hMain : ‖schurMulCLM (E := E) M_app‖ ≤ 2 * B_W * cumulantProjBound hl T := by
    have h1 : ‖schurMulCLM (E := E) M_app‖ ≤ ∑ a : Fin N, ‖schurMulCLM (E := E) (fun u v => c a * M_term a u v)‖ := by
      dsimp only [M_app]
      rw [schurMulCLM_finset_sum (E := E) Finset.univ (fun a u v => c a * M_term a u v)]
      exact norm_sum_le (Finset.univ : Finset (Fin N)) (fun a => schurMulCLM (E := E) (fun u v => c a * M_term a u v))
    calc ‖schurMulCLM (E := E) M_app‖
        ≤ ∑ a : Fin N, ‖schurMulCLM (E := E) (fun u v => c a * M_term a u v)‖ := h1
      _ ≤ ∑ a : Fin N, ‖c a‖ * 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          exact (schurMulCLM_const_mul_le (E := E) (c a) (M_term a)).trans
            (mul_le_mul_of_nonneg_left (kreweras_rankOne_schur_le T hi p hp_nn hp_sum (F a) (hF a)) (norm_nonneg _))
      _ = 2 * ∑ a : Fin N, ‖c a‖ := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ 2 * (B_W * cumulantProjBound hl T) := mul_le_mul_of_nonneg_left hc (by norm_num)
      _ = 2 * B_W * cumulantProjBound hl T := by ring
  have hRem : ‖schurMulCLM (E := E) (fun u v => M_full u v - M_app u v)‖ ≤ ε := by
    have hW_le1 : ∀ xs, ‖((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod‖ ≤ 1 := by
      intro xs
      have hp1 : ∀ u, p u ≤ 1 := fun u => by
        have := Finset.single_le_sum (fun v _ => hp_nn v) (Finset.mem_univ u)
        linarith [hp_sum]
      have hlist : ∀ L : List (Finset (Fin (k + 1))),
          ‖(L.map fun B => krewerasBlockWeight p xs B).prod‖ ≤ 1 := by
        intro L
        induction L with
        | nil => simp
        | cons B tl ih =>
          simp only [List.map_cons, List.prod_cons, norm_mul]
          have hB : ‖krewerasBlockWeight p xs B‖ ≤ 1 := by
            unfold krewerasBlockWeight
            split_ifs with hne hc'
            · rw [Complex.norm_real, Real.norm_of_nonneg (hp_nn _)]; exact hp1 _
            · simp
            · simp
          exact (mul_le_mul hB ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact hlist _
    have hentry : ∀ u v, ‖M_full u v - M_app u v‖ ≤ (pmin_inv ^ 2 + 1) * (K ^ (k + 1) + 1) * δ := by
      intro u v
      dsimp only [M_full, M_app, M_term]
      by_cases hcond : u ≠ v ∧ 0 < p u ∧ 0 < p v
      · rw [if_pos hcond]
        simp_rw [if_pos hcond]
        have heq_sub : (((p u * p v : ℝ) : ℂ))⁻¹ *
              (∑ xs : Fin (k + 1) → Fin J₀ × Fin J,
                if xs i₀ = u ∧ xs i₁ = v then
                  (W xs * cumulantProd J₀ m T (fun r => (xs r).1)) *
                  ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod
                else 0) -
              ∑ a : Fin N, c a * ((((p u * p v : ℝ) : ℂ))⁻¹ *
                ∑ xs : Fin (k + 1) → Fin J₀ × Fin J,
                  if xs i₀ = u ∧ xs i₁ = v then
                    (∏ r : Fin (k + 1), F a r (xs r)) *
                    ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod
                  else 0) =
            (((p u * p v : ℝ) : ℂ))⁻¹ *
              ∑ xs : Fin (k + 1) → Fin J₀ × Fin J,
                if xs i₀ = u ∧ xs i₁ = v then
                  (W xs * cumulantProd J₀ m T (fun r => (xs r).1) -
                    ∑ a : Fin N, c a * ∏ r : Fin (k + 1), F a r (xs r)) *
                  ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod
                else 0 := by
          have hswap : (∑ a : Fin N, c a * ((((p u * p v : ℝ) : ℂ))⁻¹ *
                ∑ xs : Fin (k + 1) → Fin J₀ × Fin J,
                  if xs i₀ = u ∧ xs i₁ = v then
                    (∏ r : Fin (k + 1), F a r (xs r)) *
                    ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod
                  else 0)) =
              (((p u * p v : ℝ) : ℂ))⁻¹ *
                ∑ xs : Fin (k + 1) → Fin J₀ × Fin J,
                  if xs i₀ = u ∧ xs i₁ = v then
                    (∑ a : Fin N, c a * ∏ r : Fin (k + 1), F a r (xs r)) *
                    ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod
                  else 0 := by
            simp_rw [← mul_assoc, mul_comm _ ((((p u * p v : ℝ) : ℂ))⁻¹), mul_assoc, ← Finset.mul_sum]
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun xs _ => ?_
            split_ifs
            · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
            · simp
          rw [hswap, ← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun xs _ => ?_
          split_ifs <;> ring
        rw [heq_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (mul_pos hcond.2.1 hcond.2.2).le]
        have hpu_inv : (p u)⁻¹ ≤ pmin_inv := by
          have := Finset.single_le_sum (f := fun z => if 0 < p z then (p z)⁻¹ else 0)
            (fun z _ => by dsimp only; split_ifs <;> positivity) (Finset.mem_univ u)
          simpa [hcond.2.1] using this
        have hpv_inv : (p v)⁻¹ ≤ pmin_inv := by
          have := Finset.single_le_sum (f := fun z => if 0 < p z then (p z)⁻¹ else 0)
            (fun z _ => by dsimp only; split_ifs <;> positivity) (Finset.mem_univ v)
          simpa [hcond.2.2] using this
        have hinv_le : (p u * p v)⁻¹ ≤ pmin_inv ^ 2 + 1 := by
          rw [mul_inv, sq]
          have hpmin_nn : 0 ≤ pmin_inv :=
            Finset.sum_nonneg fun z _ => by split_ifs <;> positivity
          have h1 : (p u)⁻¹ * (p v)⁻¹ ≤ pmin_inv * pmin_inv :=
            mul_le_mul hpu_inv hpv_inv (inv_nonneg.mpr hcond.2.2.le) hpmin_nn
          linarith
        have hsum_le : ‖∑ xs : Fin (k + 1) → Fin J₀ × Fin J,
              if xs i₀ = u ∧ xs i₁ = v then
                (W xs * cumulantProd J₀ m T (fun r => (xs r).1) -
                  ∑ a : Fin N, c a * ∏ r : Fin (k + 1), F a r (xs r)) *
                ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod
              else 0‖ ≤ (K ^ (k + 1) + 1) * δ := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ xs : Fin (k + 1) → Fin J₀ × Fin J, ‖_‖
              ≤ ∑ _xs : Fin (k + 1) → Fin J₀ × Fin J, δ := by
                refine Finset.sum_le_sum fun xs _ => ?_
                split_ifs
                · rw [norm_mul]
                  exact (mul_le_mul (happ xs) (hW_le1 xs) (norm_nonneg _) hδ.le).trans_eq (mul_one _)
                · simp [hδ.le]
            _ = K ^ (k + 1) * δ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
            _ ≤ (K ^ (k + 1) + 1) * δ := by nlinarith
        calc (p u * p v)⁻¹ * ‖_‖
            ≤ (pmin_inv ^ 2 + 1) * ((K ^ (k + 1) + 1) * δ) :=
              mul_le_mul hinv_le hsum_le (norm_nonneg _) (by positivity)
          _ = (pmin_inv ^ 2 + 1) * (K ^ (k + 1) + 1) * δ := by ring
      · rw [if_neg hcond]; simp_rw [if_neg hcond]; simp; positivity
    refine (schurMulCLM_entry_le (E := E) _ (by positivity) hentry).trans ?_
    calc K ^ 2 * ((pmin_inv ^ 2 + 1) * (K ^ (k + 1) + 1) * δ)
        ≤ scale * δ := by
          have : K ^ 2 * (pmin_inv ^ 2 + 1) * (K ^ (k + 1) + 1) ≤ scale := by dsimp only [scale]; linarith
          nlinarith
      _ = ε := mul_div_cancel₀ ε hscale_pos.ne'
  linarith

/-- Cyclic invariance of `coarseMoment hJ₀D Q₀`: `Tr(P_{α₀} Q₀ ⋯ P_{α_{k-1}} Q₀)` is invariant
under moving the first letter to the end. -/
theorem coarseMoment_cyclic {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (Q₀ : CMatrix (Fin D) (Fin D))
    (a : Fin J₀) (l : List (Fin J₀)) :
    coarseMoment hJ₀D Q₀ (a :: l) = coarseMoment hJ₀D Q₀ (l ++ [a]) := by
  unfold coarseMoment
  congr 1
  rw [List.map_cons, List.map_append, List.map_singleton, listWordProd_append]
  dsimp only [listWordProd]
  rw [Matrix.mul_one, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp [Matrix.mul_assoc]

/-- Exact geodesic model matrix for `measA` (`k = 4`):
`modelAMat u v = 4 * (p u * p v)⁻¹ * ∑ w t, κ u w t v * geodesicWordMean [.joint u, .joint w, .joint t, .joint v]`
on `u ≠ v ∧ 0 < p u ∧ 0 < p v`. -/
def modelAMat {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    {h : ℕ} (ξ : HeadIdx4 h → ℂ) (u v : Fin J₀ × Fin J) : ℂ :=
  let p (z : Fin J₀ × Fin J) : ℝ := nCell z / (D : ℝ)
  if u ≠ v ∧ 0 < p u ∧ 0 < p v then
    4 * (((p u * p v : ℝ) : ℂ))⁻¹ *
    ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
      cellDressedTensor hl hJ ξ u w t v *
      geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v]
  else 0

/-- Exact geodesic model matrix for `measGamma` (`k = 6`):
`modelGammaMat u v = 16 * (p u * p v)⁻¹ * ∑ w t t' w', star (κ u w' t' v) * κ u w t v * geodesicWordMean [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w']`
on `u ≠ v ∧ 0 < p u ∧ 0 < p v`. -/
def modelGammaMat {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    {h : ℕ} (ξ : HeadIdx4 h → ℂ) (u v : Fin J₀ × Fin J) : ℂ :=
  let p (z : Fin J₀ × Fin J) : ℝ := nCell z / (D : ℝ)
  if u ≠ v ∧ 0 < p u ∧ 0 < p v then
    16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
    ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J, ∑ w' : Fin J₀ × Fin J,
      star (cellDressedTensor hl hJ ξ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
      geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w']
  else 0

/-- **Zero-Resolution Schur Norm Ceiling for `modelAMat` and `modelGammaMat`:**
there exist `A_model, G_model > 0` depending ONLY on `(lam, s)` (ZERO `J₀`, ZERO `J`, ZERO `D`,
ZERO `h`, ZERO growing factor on `coarseArrayDiscrepancy`) bounding `‖schurMulCLM modelAMat‖`
and `‖schurMulCLM modelGammaMat‖` uniformly for all `ξ` with `hsNorm s ξ ≤ 1`! -/
theorem modelA_and_modelGamma_schur_le {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s) :
    ∃ A_model G_model : ℝ, 0 < A_model ∧ 0 < G_model ∧
      ∀ {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hD_eq : D = J₀ * (D / J₀))
        {E : Fin J₀ × Fin J → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
        (nCell : Fin J₀ × Fin J → ℝ)
        (_hp_nn : ∀ u, 0 ≤ nCell u / (D : ℝ))
        (_hp_sum : ∑ u : Fin J₀ × Fin J, nCell u / (D : ℝ) = 1)
        (m : List (Fin J₀) → ℂ)
        (_hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
        (_hdisc : ∀ r ∈ Finset.Icc 1 6, projEntryNorm (fun αs : Fin r → Fin J₀ =>
          normCumulantArray J₀ m r αs - normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r αs) ≤ 1)
        {h : ℕ} (ξ : HeadIdx4 h → ℂ),
        ‖schurMulCLM (E := E) (modelAMat hl (D := D) hJ nCell m ξ)‖ ≤ A_model * hsNorm s ξ ∧
        ‖schurMulCLM (E := E) (modelGammaMat hl (D := D) hJ nCell m ξ)‖ ≤ G_model * hsNorm s ξ ^ 2 := by
  obtain ⟨C_dress, hCdress, hdress⟩ := cellDressedTensor_hasRank1Approx hl hs
  let S4 : ℝ := ∑ T : RootedCactus 4, cumulantProjBound hl T
  let S6 : ℝ := ∑ T : RootedCactus 6, cumulantProjBound hl T
  have hS4_nn : 0 ≤ S4 := Finset.sum_nonneg fun T _ => (cumulantProjBound_pos hl T).le
  have hS6_nn : 0 ≤ S6 := Finset.sum_nonneg fun T _ => (cumulantProjBound_pos hl T).le
  let A_model : ℝ := 8 * C_dress * (S4 + 1)
  let G_model : ℝ := 32 * C_dress ^ 2 * (S6 + 1)
  refine ⟨A_model, G_model, by positivity, by positivity, ?_⟩
  intro D J₀ J hJ₀ hJ hD_eq E _ _ nCell hp_nn hp_sum m hm_cyc hdisc h ξ
  let p (z : Fin J₀ × Fin J) : ℝ := nCell z / (D : ℝ)
  have hJ₀_ne : (J₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hJ₀.ne'
  have hgeo_eq : ∀ {k : ℕ} (xs : Fin (k + 1) → Fin J₀ × Fin J),
      geodesicWordMean (D / J₀) nCell m (List.ofFn fun r => WordFactor.joint (xs r)) =
        ∑ T : RootedCactus (k + 1),
          condNCCactusVal J₀ (D / J₀) nCell m T (fun r => .joint (xs r)) / (J₀ : ℂ) := by
    intro k xs
    let w : List (WordFactor J₀ J) := List.ofFn fun r => WordFactor.joint (xs r)
    have hlen : w.length = k + 1 := List.length_ofFn
    have hne : w ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen
    have h1 := rescaledGeodesicMean_eq (D / J₀) nCell m w.length (jointCount w) w rfl rfl
    have h2 := rescaledGeodesicMean_eq_condNCMoment hJ₀ (D / J₀) nCell m hm_cyc w.length (jointCount w) w rfl rfl hne
    have h3 : (J₀ : ℂ) * geodesicWordMean (D / J₀) nCell m w = condNCMoment J₀ (D / J₀) nCell m w := by
      simpa [coarseCondMoment] using h1.symm.trans h2
    have hdiv : geodesicWordMean (D / J₀) nCell m w = condNCMoment J₀ (D / J₀) nCell m w / (J₀ : ℂ) := by
      rw [← h3, mul_div_cancel_left₀ _ hJ₀_ne]
    rw [hdiv]; unfold condNCMoment; rw [Finset.sum_div]
    have hcast : ∀ (n : ℕ) (hn : n = k + 1) (f : Fin n → WordFactor J₀ J),
        (∀ r : Fin n, f r = .joint (xs (r.cast hn))) →
        (∑ T : RootedCactus n, condNCCactusVal J₀ (D / J₀) nCell m T f / (J₀ : ℂ)) =
        ∑ T : RootedCactus (k + 1), condNCCactusVal J₀ (D / J₀) nCell m T (fun r => .joint (xs r)) / (J₀ : ℂ) := by
      intro n hn f hf; subst hn; congr 1; funext T; congr 1; congr 1; funext r; exact hf r
    exact hcast w.length hlen _ fun r => by
      change (List.ofFn fun i => WordFactor.joint (xs i))[r.val]'(by simpa [w] using r.isLt) = _
      rw [List.getElem_ofFn]; rfl
  constructor
  · -- `k = 4`: `modelAMat`
    let W4 (xs : Fin 4 → Fin J₀ × Fin J) : ℂ := cellDressedTensor hl hJ ξ (xs 0) (xs 1) (xs 2) (xs 3)
    let M4 (T : RootedCactus 4) (u v : Fin J₀ × Fin J) : ℂ :=
      if u ≠ v ∧ 0 < p u ∧ 0 < p v then
        (((p u * p v : ℝ) : ℂ))⁻¹ *
        ∑ xs : Fin 4 → Fin J₀ × Fin J,
          if xs 0 = u ∧ xs 3 = v then
            W4 xs * (condNCCactusVal J₀ (D / J₀) nCell m T (fun r => .joint (xs r)) / (J₀ : ℂ))
          else 0
      else 0
    have hA_eq : modelAMat hl (D := D) hJ nCell m ξ = fun u v => 4 * ∑ T : RootedCactus 4, M4 T u v := by
      funext u v; unfold modelAMat; dsimp only [M4]
      by_cases hcond : u ≠ v ∧ 0 < p u ∧ 0 < p v
      · rw [if_pos hcond]; simp_rw [if_pos hcond]
        rw [← Finset.mul_sum, mul_assoc]; congr 1; congr 1
        -- Reindex `xs : Fin 4 → Fin J₀ × Fin J` with `xs 0 = u ∧ xs 3 = v` to `(w, t)`!
        have hbij : (∑ xs : Fin 4 → Fin J₀ × Fin J,
              if xs 0 = u ∧ xs 3 = v then
                W4 xs * ∑ T : RootedCactus 4,
                  condNCCactusVal J₀ (D / J₀) nCell m T (fun r => .joint (xs r)) / (J₀ : ℂ)
              else 0) =
            ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
              cellDressedTensor hl hJ ξ u w t v *
              geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v] := by
          symm
          rw [← Fintype.sum_prod_type (fun wt : (Fin J₀ × Fin J) × (Fin J₀ × Fin J) =>
            cellDressedTensor hl hJ ξ u wt.1 wt.2 v *
            geodesicWordMean (D / J₀) nCell m [.joint u, .joint wt.1, .joint wt.2, .joint v])]
          let mk4 (wt : (Fin J₀ × Fin J) × (Fin J₀ × Fin J)) : Fin 4 → Fin J₀ × Fin J :=
            ![u, wt.1, wt.2, v]
          have hsub : (∑ xs ∈ Finset.univ.image mk4,
                if xs 0 = u ∧ xs 3 = v then
                  W4 xs * ∑ T : RootedCactus 4,
                    condNCCactusVal J₀ (D / J₀) nCell m T (fun r => .joint (xs r)) / (J₀ : ℂ)
                else 0) =
              ∑ xs : Fin 4 → Fin J₀ × Fin J,
                if xs 0 = u ∧ xs 3 = v then
                  W4 xs * ∑ T : RootedCactus 4,
                    condNCCactusVal J₀ (D / J₀) nCell m T (fun r => .joint (xs r)) / (J₀ : ℂ)
                else 0 := by
            refine Finset.sum_subset (Finset.subset_univ _) fun xs _ hnot => ?_
            split_ifs with hxs
            · exfalso; refine hnot (Finset.mem_image.mpr ⟨(xs 1, xs 2), Finset.mem_univ _, ?_⟩)
              funext r; fin_cases r <;> simp [mk4, hxs.1, hxs.2]
            · rfl
          rw [← hsub, Finset.sum_image (fun a _ b _ hab => by
            have h1 := congrFun hab 1; have h2 := congrFun hab 2
            exact Prod.ext h1 h2)]
          refine Finset.sum_congr rfl fun wt _ => ?_
          rw [if_pos ⟨rfl, rfl⟩, ← hgeo_eq (mk4 wt)]
          have hlist : List.ofFn (fun r : Fin 4 => WordFactor.joint (mk4 wt r)) =
              [.joint u, .joint wt.1, .joint wt.2, .joint v] := by
            simp [List.ofFn_succ, mk4]
          rw [hlist]; rfl
        rw [← hbij]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xs _ => ?_
        split_ifs
        · rw [Finset.mul_sum]
        · simp
      · rw [if_neg hcond]; simp_rw [if_neg hcond]; simp
    rw [hA_eq]
    have h1 : ‖schurMulCLM (E := E) (fun u v => 4 * ∑ T : RootedCactus 4, M4 T u v)‖ ≤
        4 * ∑ T : RootedCactus 4, ‖schurMulCLM (E := E) (M4 T)‖ := by
      refine (schurMulCLM_const_mul_le (E := E) 4 (fun u v => ∑ T : RootedCactus 4, M4 T u v)).trans ?_
      rw [show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num, schurMulCLM_finset_sum (E := E) Finset.univ M4]
      exact mul_le_mul_of_nonneg_left
        (norm_sum_le (Finset.univ : Finset (RootedCactus 4)) (fun T => schurMulCLM (E := E) (M4 T))) (by norm_num)
    have hterm : ∀ T : RootedCactus 4,
        ‖schurMulCLM (E := E) (M4 T)‖ ≤ 2 * (C_dress * hsNorm s ξ) * cumulantProjBound hl T := fun T =>
      model_rank1_cactus_schur_le hl (by norm_num) hJ₀ hD_eq nCell hp_nn hp_sum m hdisc T
        (by decide : (0 : Fin 4) ≠ 3) W4 (mul_nonneg hCdress.le (Real.sqrt_nonneg _)) (hdress hJ ξ)
    calc ‖schurMulCLM (E := E) (fun u v => 4 * ∑ T : RootedCactus 4, M4 T u v)‖
        ≤ 4 * ∑ T : RootedCactus 4, (2 * (C_dress * hsNorm s ξ) * cumulantProjBound hl T) :=
          h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ => hterm T) (by norm_num))
      _ = 8 * C_dress * S4 * hsNorm s ξ := by rw [← Finset.mul_sum]; ring
      _ ≤ A_model * hsNorm s ξ := by
          dsimp only [A_model]
          have := hsNorm_nonneg s ξ
          nlinarith
  · -- `k = 6`: `modelGammaMat`
    let e1 : Fin 4 → Fin 6 := ![0, 1, 2, 3]
    let e2 : Fin 4 → Fin 6 := ![0, 5, 4, 3]
    have he1 : Function.Injective e1 := by decide
    have he2 : Function.Injective e2 := by decide
    let W6 (xs : Fin 6 → Fin J₀ × Fin J) : ℂ :=
      star (cellDressedTensor hl hJ ξ (xs 0) (xs 5) (xs 4) (xs 3)) *
      cellDressedTensor hl hJ ξ (xs 0) (xs 1) (xs 2) (xs 3)
    have hW6 : HasRank1Approx W6 ((C_dress * hsNorm s ξ) ^ 2) := by
      have hA1 : HasRank1Approx (fun xs : Fin 6 → Fin J₀ × Fin J =>
          cellDressedTensor hl hJ ξ (xs 0) (xs 1) (xs 2) (xs 3)) (C_dress * hsNorm s ξ) :=
        (hdress hJ ξ).comp_embed e1 he1
      have hA2 : HasRank1Approx (fun xs : Fin 6 → Fin J₀ × Fin J =>
          star (cellDressedTensor hl hJ ξ (xs 0) (xs 5) (xs 4) (xs 3))) (C_dress * hsNorm s ξ) :=
        ((hdress hJ ξ).conj).comp_embed e2 he2
      have hnn := mul_nonneg hCdress.le (Real.sqrt_nonneg (hsNormSq s ξ))
      simpa only [sq] using hA2.mul hnn hnn hA1
    let M6 (T : RootedCactus 6) (u v : Fin J₀ × Fin J) : ℂ :=
      if u ≠ v ∧ 0 < p u ∧ 0 < p v then
        (((p u * p v : ℝ) : ℂ))⁻¹ *
        ∑ xs : Fin 6 → Fin J₀ × Fin J,
          if xs 0 = u ∧ xs 3 = v then
            W6 xs * (condNCCactusVal J₀ (D / J₀) nCell m T (fun r => .joint (xs r)) / (J₀ : ℂ))
          else 0
      else 0
    have hG_eq : modelGammaMat hl (D := D) hJ nCell m ξ = fun u v => 16 * ∑ T : RootedCactus 6, M6 T u v := by
      funext u v; unfold modelGammaMat; dsimp only [M6]
      by_cases hcond : u ≠ v ∧ 0 < p u ∧ 0 < p v
      · rw [if_pos hcond]; simp_rw [if_pos hcond]
        rw [← Finset.mul_sum, mul_assoc]; congr 1; congr 1
        have hbij : (∑ xs : Fin 6 → Fin J₀ × Fin J,
              if xs 0 = u ∧ xs 3 = v then
                W6 xs * ∑ T : RootedCactus 6,
                  condNCCactusVal J₀ (D / J₀) nCell m T (fun r => .joint (xs r)) / (J₀ : ℂ)
              else 0) =
            ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J, ∑ w' : Fin J₀ × Fin J,
              star (cellDressedTensor hl hJ ξ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
              geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] := by
          let mk6 (q : (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J)) :
              Fin 6 → Fin J₀ × Fin J :=
            ![u, q.1, q.2.1, v, q.2.2.1, q.2.2.2]
          have h4sum : (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J, ∑ w' : Fin J₀ × Fin J,
                star (cellDressedTensor hl hJ ξ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
                geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w']) =
              ∑ q : (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J),
                star (cellDressedTensor hl hJ ξ u q.2.2.2 q.2.2.1 v) * cellDressedTensor hl hJ ξ u q.1 q.2.1 v *
                geodesicWordMean (D / J₀) nCell m [.joint u, .joint q.1, .joint q.2.1, .joint v, .joint q.2.2.1, .joint q.2.2.2] := by
            simp only [Fintype.sum_prod_type]
          rw [h4sum]
          symm
          have hsub : (∑ xs ∈ Finset.univ.image mk6,
                if xs 0 = u ∧ xs 3 = v then
                  W6 xs * ∑ T : RootedCactus 6,
                    condNCCactusVal J₀ (D / J₀) nCell m T (fun r => .joint (xs r)) / (J₀ : ℂ)
                else 0) =
              ∑ xs : Fin 6 → Fin J₀ × Fin J,
                if xs 0 = u ∧ xs 3 = v then
                  W6 xs * ∑ T : RootedCactus 6,
                    condNCCactusVal J₀ (D / J₀) nCell m T (fun r => .joint (xs r)) / (J₀ : ℂ)
                else 0 := by
            refine Finset.sum_subset (Finset.subset_univ _) fun xs _ hnot => ?_
            split_ifs with hxs
            · exfalso; refine hnot (Finset.mem_image.mpr ⟨(xs 1, xs 2, xs 4, xs 5), Finset.mem_univ _, ?_⟩)
              funext r; fin_cases r <;> simp [mk6, hxs.1, hxs.2]
            · rfl
          rw [← hsub, Finset.sum_image (fun a _ b _ hab => by
            have h1 := congrFun hab 1; have h2 := congrFun hab 2
            have h4 := congrFun hab 4; have h5 := congrFun hab 5
            exact Prod.ext h1 (Prod.ext h2 (Prod.ext h4 h5)))]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [if_pos ⟨rfl, rfl⟩, ← hgeo_eq (mk6 q)]
          have hlist : List.ofFn (fun r : Fin 6 => WordFactor.joint (mk6 q r)) =
              [.joint u, .joint q.1, .joint q.2.1, .joint v, .joint q.2.2.1, .joint q.2.2.2] := by
            simp [List.ofFn_succ, mk6]
          rw [hlist]; rfl
        rw [← hbij]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xs _ => ?_
        split_ifs
        · rw [Finset.mul_sum]
        · simp
      · rw [if_neg hcond]; simp_rw [if_neg hcond]; simp
    rw [hG_eq]
    have h1 : ‖schurMulCLM (E := E) (fun u v => 16 * ∑ T : RootedCactus 6, M6 T u v)‖ ≤
        16 * ∑ T : RootedCactus 6, ‖schurMulCLM (E := E) (M6 T)‖ := by
      refine (schurMulCLM_const_mul_le (E := E) 16 (fun u v => ∑ T : RootedCactus 6, M6 T u v)).trans ?_
      rw [show ‖(16 : ℂ)‖ = (16 : ℝ) by norm_num, schurMulCLM_finset_sum (E := E) Finset.univ M6]
      exact mul_le_mul_of_nonneg_left
        (norm_sum_le (Finset.univ : Finset (RootedCactus 6)) (fun T => schurMulCLM (E := E) (M6 T))) (by norm_num)
    have hterm : ∀ T : RootedCactus 6,
        ‖schurMulCLM (E := E) (M6 T)‖ ≤ 2 * ((C_dress * hsNorm s ξ) ^ 2) * cumulantProjBound hl T := fun T =>
      model_rank1_cactus_schur_le hl (by norm_num) hJ₀ hD_eq nCell hp_nn hp_sum m hdisc T
        (by decide : (0 : Fin 6) ≠ 3) W6 (sq_nonneg _) hW6
    calc ‖schurMulCLM (E := E) (fun u v => 16 * ∑ T : RootedCactus 6, M6 T u v)‖
        ≤ 16 * ∑ T : RootedCactus 6, (2 * ((C_dress * hsNorm s ξ) ^ 2) * cumulantProjBound hl T) :=
          h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ => hterm T) (by norm_num))
      _ = 32 * C_dress ^ 2 * S6 * hsNorm s ξ ^ 2 := by rw [← Finset.mul_sum]; ring
      _ ≤ G_model * hsNorm s ξ ^ 2 := by
          dsimp only [G_model]
          have := sq_nonneg (hsNorm s ξ)
          nlinarith

end EulerCactusSchur

/-! ### Section 3: Pure-Cell `k = 4` / `k = 6` Trace-Word Expansion & Calibration Telescoping -/

section TraceWordAndCalibration

/-- Helper: trace of a 4-factor pure-cell product `D * wordTrace [u, w, t, v]` equals the explicit
4-index cell-restricted sum of `Y_mat` entries. -/
theorem dim_mul_wordTrace_four {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (perm : Equiv.Perm (Fin D)) (Q₀ : CMatrix (Fin D) (Fin D))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    (u w t v : Fin J₀ × Fin J) :
    let sl := jointSlot D J₀ J hJ₀ hJ perm
    let Y := conjugateSample hJ₀D perm U₀ Q₀
    (D : ℂ) * wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t, .joint v] U₀ =
      ∑ p : Fin D, ∑ j : Fin D, ∑ k : Fin D, ∑ q : Fin D,
        if sl p = u ∧ sl j = w ∧ sl k = t ∧ sl q = v then
          Y p j * Y j k * Y k q * Y q p
        else 0 := by
  intro sl Y
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [wordTrace_eq_traceWord, traceWord, ← mul_assoc, mul_inv_cancel₀ hDne, one_mul]
  rw [← listWordProd_ofFn_eq_wordProd]
  have hL : List.ofFn (fun r : Fin ([WordFactor.joint u, .joint w, .joint t, .joint v].length) =>
      pushFactorMatrix hJ₀ hJ hJ₀D perm ([WordFactor.joint u, .joint w, .joint t, .joint v].get r)) =
      [cellProj hJ₀ hJ perm u, cellProj hJ₀ hJ perm w, cellProj hJ₀ hJ perm t, cellProj hJ₀ hJ perm v] := by
    simp [List.ofFn_succ, pushFactorMatrix]
  rw [hL]
  dsimp only [listWordProd]
  rw [Matrix.mul_one]
  -- Expand `(P_u * Y * P_w * Y * P_t * Y * P_v * Y).trace`
  have hcell (x : Fin J₀ × Fin J) (M : CMatrix (Fin D) (Fin D)) (a b : Fin D) :
      (cellProj hJ₀ hJ perm x * M) a b = if sl a = x then M a b else 0 := by
    simp [cellProj, Matrix.diagonal_mul, sl]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.mul_assoc, hcell]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : sl p = u
  · simp only [hp, true_and, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : sl j = w
    · simp only [hj, true_and, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : sl k = t
      · simp only [hk, true_and, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq : sl q = v
        · simp only [hq, ↓reduceIte]; ring
        · simp only [hq, ↓reduceIte, mul_zero]
      · simp only [hk, false_and, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
    · simp only [hj, false_and, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
  · simp only [hp, false_and, ↓reduceIte, Finset.sum_const_zero]

/-- Helper: trace of a 6-factor pure-cell product `D * wordTrace [u, w, t, v, t', w']` equals the
explicit 6-index cell-restricted sum of `Y_mat` entries. -/
theorem dim_mul_wordTrace_six {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (perm : Equiv.Perm (Fin D)) (Q₀ : CMatrix (Fin D) (Fin D))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    (u w t v t' w' : Fin J₀ × Fin J) :
    let sl := jointSlot D J₀ J hJ₀ hJ perm
    let Y := conjugateSample hJ₀D perm U₀ Q₀
    (D : ℂ) * wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] U₀ =
      ∑ p : Fin D, ∑ j : Fin D, ∑ k : Fin D, ∑ q : Fin D, ∑ k' : Fin D, ∑ j' : Fin D,
        if sl p = u ∧ sl j = w ∧ sl k = t ∧ sl q = v ∧ sl k' = t' ∧ sl j' = w' then
          Y p j * Y j k * Y k q * Y q k' * Y k' j' * Y j' p
        else 0 := by
  intro sl Y
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [wordTrace_eq_traceWord, traceWord, ← mul_assoc, mul_inv_cancel₀ hDne, one_mul]
  rw [← listWordProd_ofFn_eq_wordProd]
  have hL : List.ofFn (fun r : Fin ([WordFactor.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'].length) =>
      pushFactorMatrix hJ₀ hJ hJ₀D perm ([WordFactor.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'].get r)) =
      [cellProj hJ₀ hJ perm u, cellProj hJ₀ hJ perm w, cellProj hJ₀ hJ perm t,
       cellProj hJ₀ hJ perm v, cellProj hJ₀ hJ perm t', cellProj hJ₀ hJ perm w'] := by
    simp [List.ofFn_succ, pushFactorMatrix]
  rw [hL]
  dsimp only [listWordProd]
  rw [Matrix.mul_one]
  have hcell (x : Fin J₀ × Fin J) (M : CMatrix (Fin D) (Fin D)) (a b : Fin D) :
      (cellProj hJ₀ hJ perm x * M) a b = if sl a = x then M a b else 0 := by
    simp [cellProj, Matrix.diagonal_mul, sl]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.mul_assoc, hcell]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : sl p = u
  · simp only [hp, true_and, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : sl j = w
    · simp only [hj, true_and, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : sl k = t
      · simp only [hk, true_and, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq : sl q = v
        · simp only [hq, true_and, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k' _ => ?_
          by_cases hk' : sl k' = t'
          · simp only [hk', true_and, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j' _ => ?_
            by_cases hj' : sl j' = w'
            · simp only [hj', ↓reduceIte]; ring
            · simp only [hj', ↓reduceIte, mul_zero]
          · simp only [hk', false_and, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
        · simp only [hq, false_and, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
      · simp only [hk, false_and, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
    · simp only [hj, false_and, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
  · simp only [hp, false_and, ↓reduceIte, Finset.sum_const_zero]

/-- Exact `k = 4` pure-cell `wordTrace` expansion of `measA` on the raw conjugate sample `Y_mat`:
matches `modelAMat` entry-for-entry with `geodesicWordMean` replaced by `wordTrace`! -/
theorem measA_raw_eq_wordTrace_sum {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)} (hQ₀ : Q₀.IsHermitian)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    {h : ℕ} {ξ : HeadIdx4 h → ℂ} (hξ : IsHermCyclic h ξ) (u v : Fin J₀ × Fin J) :
    let sl := jointSlot D J₀ J hJ₀ hJ perm
    let Y_mat := conjugateSample hJ₀D perm U₀ Q₀
    let Y_blk := asBlocks sl Y_mat
    let Z_Y := asBlocks sl (chartTangent hl hJ₀ hJ perm ξ Y_mat)
    let p (z : Fin J₀ × Fin J) : ℝ := Joint.size (FibreOf sl z) / (D : ℝ)
    measA (FibreOf sl) (D : ℝ) Y_blk Z_Y u v =
      if u ≠ v ∧ 0 < p u ∧ 0 < p v then
        4 * (((p u * p v : ℝ) : ℂ))⁻¹ *
        ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
          cellDressedTensor hl hJ ξ u w t v *
          wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t, .joint v] U₀
      else 0 := by
  intro sl Y_mat Y_blk Z_Y p
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hY_herm : Y_mat.IsHermitian := conjugateSample_isHermitian hJ₀D perm U₀ hQ₀
  have hcond_iff : (u ≠ v ∧ 0 < prescribedMass (FibreOf sl) (D : ℝ) u v) ↔ (u ≠ v ∧ 0 < p u ∧ 0 < p v) := by
    constructor
    · rintro ⟨huv, hm⟩
      refine ⟨huv, ?_, ?_⟩
      · unfold prescribedMass at hm; rw [if_neg huv.symm, sub_zero] at hm
        have hpos : 0 < Joint.size (FibreOf sl u) * Joint.size (FibreOf sl v) := by
          have := (div_pos_iff_of_pos_right hDpos).mp hm; exact this
        have hu : 0 < Joint.size (FibreOf sl u) := by
          rcases lt_or_eq_of_le (Nat.cast_nonneg (α := ℝ) (Fintype.card (FibreOf sl u))) with h1 | h1
          · exact h1
          · exfalso; simp [Joint.size, ← h1] at hpos
        exact div_pos hu hDpos
      · unfold prescribedMass at hm; rw [if_neg huv.symm, sub_zero] at hm
        have hpos : 0 < Joint.size (FibreOf sl u) * Joint.size (FibreOf sl v) := by
          have := (div_pos_iff_of_pos_right hDpos).mp hm; exact this
        have hv : 0 < Joint.size (FibreOf sl v) := by
          rcases lt_or_eq_of_le (Nat.cast_nonneg (α := ℝ) (Fintype.card (FibreOf sl v))) with h1 | h1
          · exact h1
          · exfalso; simp [Joint.size, ← h1] at hpos
        exact div_pos hv hDpos
    · rintro ⟨huv, hpu, hpv⟩
      refine ⟨huv, ?_⟩
      unfold prescribedMass; rw [if_neg huv.symm, sub_zero]
      have hu : 0 < Joint.size (FibreOf sl u) := (div_pos_iff_of_pos_right hDpos).mp hpu
      have hv : 0 < Joint.size (FibreOf sl v) := (div_pos_iff_of_pos_right hDpos).mp hpv
      exact div_pos (mul_pos hu hv) hDpos
  unfold measA projCoeff
  by_cases hcond : u ≠ v ∧ 0 < p u ∧ 0 < p v
  · rw [if_pos (hcond_iff.mpr hcond), if_pos hcond]
    have hZ_eq : chartTangent hl hJ₀ hJ perm ξ Y_mat =
        (4 : ℂ) • tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Y_mat :=
      chartTangent_eq_four_mul hl hJ₀ hJ perm hξ hY_herm
    -- Rewrite `hsInner (rows Y_blk u v) (rows Z_Y u v)` as sum over `p, q : Fin D` with `sl p = u, sl q = v`
    have hinner_eq : hsInner (Joint.rows Y_blk u v) (Joint.rows Z_Y u v) =
        4 * ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
          cellDressedTensor hl hJ ξ u w t v *
          ((D : ℂ) * wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t, .joint v] U₀) := by
      -- Step 1: express `hsInner` over `Fin D × Fin D`
      have h1 : hsInner (Joint.rows Y_blk u v) (Joint.rows Z_Y u v) =
          ∑ x : Fin D, ∑ y : Fin D,
            if sl x = u ∧ sl y = v then
              Y_mat y x * (chartTangent hl hJ₀ hJ perm ξ Y_mat) x y
            else 0 := by
        unfold hsInner
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Joint.rows, Matrix.submatrix_apply, Y_blk, Z_Y, asBlocks]
        rw [Finset.sum_comm]
        have hsum_fib : ∀ (c : Fin J₀ × Fin J) (f : Fin D → ℂ),
            (∑ i : FibreOf sl c, f (rankEquiv sl ⟨c, i⟩)) = ∑ x : Fin D, if sl x = c then f x else 0 := fun c f => by
          have hre (i : FibreOf sl c) : rankEquiv sl ⟨c, i⟩ = i.1 := by
            simp [rankEquiv]
          simp_rw [hre]
          rw [← Finset.sum_subtype (Finset.univ.filter fun x : Fin D => sl x = c)
            (fun x => Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ x, h⟩⟩) f]
          rw [Finset.sum_filter]
        rw [hsum_fib u (fun x => ∑ b : FibreOf sl v,
          star (Y_mat x (rankEquiv sl ⟨v, b⟩)) *
            chartTangent hl hJ₀ hJ perm ξ Y_mat x (rankEquiv sl ⟨v, b⟩))]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : sl x = u
        · rw [if_pos hx, hsum_fib v (fun y => star (Y_mat x y) * chartTangent hl hJ₀ hJ perm ξ Y_mat x y)]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : sl y = v
          · rw [if_pos hy, if_pos ⟨hx, hy⟩]
            congr 1
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hY_herm.eq y) x
          · rw [if_neg hy, if_neg (fun h => hy h.2)]
        · rw [if_neg hx]
          symm
          refine Finset.sum_eq_zero fun y _ => if_neg (fun h => hx h.1)
      rw [h1, hZ_eq]
      simp only [Matrix.smul_apply, smul_eq_mul, tensorCubicTerm, Matrix.of_apply,
        chartProfileTensor_eq_cellDressed]
      -- Pull out factor 4 and split `(j, k)` sums by `sl j = w, sl k = t`
      have hpull : (∑ x : Fin D, ∑ y : Fin D,
            if sl x = u ∧ sl y = v then
              Y_mat y x * (4 * ∑ j : Fin D, ∑ k : Fin D,
                cellDressedTensor hl hJ ξ (sl x) (sl j) (sl k) (sl y) *
                Y_mat x j * Y_mat j k * Y_mat k y)
            else 0) =
          4 * ∑ x : Fin D, ∑ j : Fin D, ∑ k : Fin D, ∑ y : Fin D,
            if sl x = u ∧ sl y = v then
              cellDressedTensor hl hJ ξ u (sl j) (sl k) v *
              (Y_mat x j * Y_mat j k * Y_mat k y * Y_mat y x)
            else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hswap : (∑ y : Fin D, 4 * if sl x = u ∧ sl y = v then
              Y_mat y x * (∑ j : Fin D, ∑ k : Fin D,
                cellDressedTensor hl hJ ξ (sl x) (sl j) (sl k) (sl y) *
                Y_mat x j * Y_mat j k * Y_mat k y)
            else 0) =
            ∑ y : Fin D, ∑ j : Fin D, ∑ k : Fin D,
              4 * if sl x = u ∧ sl y = v then
                cellDressedTensor hl hJ ξ u (sl j) (sl k) v *
                (Y_mat x j * Y_mat j k * Y_mat k y * Y_mat y x)
              else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hxy : sl x = u ∧ sl y = v
          · rw [if_pos hxy, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [if_pos hxy, hxy.1, hxy.2]; ring
          · simp [hxy]
        have houter : (∑ y : Fin D, if sl x = u ∧ sl y = v then
              Y_mat y x * (4 * ∑ j : Fin D, ∑ k : Fin D,
                cellDressedTensor hl hJ ξ (sl x) (sl j) (sl k) (sl y) *
                Y_mat x j * Y_mat j k * Y_mat k y)
            else 0) =
            ∑ y : Fin D, 4 * if sl x = u ∧ sl y = v then
              Y_mat y x * (∑ j : Fin D, ∑ k : Fin D,
                cellDressedTensor hl hJ ξ (sl x) (sl j) (sl k) (sl y) *
                Y_mat x j * Y_mat j k * Y_mat k y)
            else 0 := by
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
        rw [houter, hswap]
        simp_rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
      rw [hpull]
      congr 1
      -- Partition `∑ x j k y` by `w = sl j, t = sl k`
      simp_rw [dim_mul_wordTrace_four hD hJ₀ hJ hJ₀D perm Q₀ U₀, Finset.mul_sum]
      symm
      trans (∑ x : Fin D, ∑ j : Fin D, ∑ k : Fin D, ∑ y : Fin D,
        ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
          cellDressedTensor hl hJ ξ u w t v *
          if sl x = u ∧ sl j = w ∧ sl k = t ∧ sl y = v then
            Y_mat x j * Y_mat j k * Y_mat k y * Y_mat y x
          else 0)
      · have hswap14 : ∀ (g : (Fin J₀ × Fin J) → Fin D → Fin D → Fin D → Fin D → ℂ),
            (∑ a, ∑ x, ∑ j, ∑ k, ∑ y, g a x j k y) = ∑ x, ∑ j, ∑ k, ∑ y, ∑ a, g a x j k y := fun g => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
        have hswap24 : ∀ (f : (Fin J₀ × Fin J) → (Fin J₀ × Fin J) → Fin D → Fin D → Fin D → Fin D → ℂ),
            (∑ w, ∑ t, ∑ x, ∑ j, ∑ k, ∑ y, f w t x j k y) =
            ∑ x, ∑ j, ∑ k, ∑ y, ∑ w, ∑ t, f w t x j k y := fun f => by
          calc ∑ w, ∑ t, ∑ x, ∑ j, ∑ k, ∑ y, f w t x j k y
              = ∑ w, ∑ x, ∑ j, ∑ k, ∑ y, ∑ t, f w t x j k y :=
                Finset.sum_congr rfl fun w _ => hswap14 (f w)
            _ = ∑ x, ∑ j, ∑ k, ∑ y, ∑ w, ∑ t, f w t x j k y :=
                hswap14 (fun w x j k y => ∑ t, f w t x j k y)
        exact hswap24 _
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single (sl j)]
        · rw [Finset.sum_eq_single (sl k)]
          · by_cases hxy : sl x = u ∧ sl y = v
            · rw [if_pos ⟨hxy.1, rfl, rfl, hxy.2⟩, if_pos hxy]
            · rw [if_neg (fun h => hxy ⟨h.1, h.2.2.2⟩), if_neg hxy, mul_zero]
          · intro t _ ht; simp [ht.symm]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        · intro w _ hw; refine Finset.sum_eq_zero fun t _ => ?_; simp [hw.symm]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
    rw [hinner_eq]
    have hm_eq : ((prescribedMass (FibreOf sl) (D : ℝ) u v : ℝ) : ℂ) =
        (D : ℂ) * ((p u * p v : ℝ) : ℂ) := by
      unfold prescribedMass p
      rw [if_neg hcond.1.symm, sub_zero]
      push_cast
      field_simp [hDne]
    rw [hm_eq]
    have hpu_ne : (p u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcond.2.1.ne'
    have hpv_ne : (p v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcond.2.2.ne'
    have hpullD : (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
          cellDressedTensor hl hJ ξ u w t v *
          ((D : ℂ) * wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t, .joint v] U₀)) =
        (D : ℂ) * ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
          cellDressedTensor hl hJ ξ u w t v *
          wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t, .joint v] U₀ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [hpullD]
    push_cast
    field_simp [hDne, hpu_ne, hpv_ne]
  · rw [if_neg (fun h => hcond (hcond_iff.mp h)), if_neg hcond]

/-- Exact `k = 6` pure-cell `wordTrace` expansion of `measGamma` on the raw conjugate sample `Y_mat`:
matches `modelGammaMat` entry-for-entry with `geodesicWordMean` replaced by `wordTrace`! -/
theorem measGamma_raw_eq_wordTrace_sum {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)} (hQ₀ : Q₀.IsHermitian)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    {h : ℕ} {ξ : HeadIdx4 h → ℂ} (hξ : IsHermCyclic h ξ) (u v : Fin J₀ × Fin J) :
    let sl := jointSlot D J₀ J hJ₀ hJ perm
    let Y_mat := conjugateSample hJ₀D perm U₀ Q₀
    let Z_Y := asBlocks sl (chartTangent hl hJ₀ hJ perm ξ Y_mat)
    let p (z : Fin J₀ × Fin J) : ℝ := Joint.size (FibreOf sl z) / (D : ℝ)
    ((measGamma (FibreOf sl) (D : ℝ) Z_Y Z_Y u v : ℝ) : ℂ) =
      if u ≠ v ∧ 0 < p u ∧ 0 < p v then
        16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
        ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J, ∑ w' : Fin J₀ × Fin J,
          star (cellDressedTensor hl hJ ξ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
          wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] U₀
      else 0 := by
  intro sl Y_mat Z_Y p
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hY_herm : Y_mat.IsHermitian := conjugateSample_isHermitian hJ₀D perm U₀ hQ₀
  have hcond_iff : (u ≠ v ∧ 0 < prescribedMass (FibreOf sl) (D : ℝ) u v) ↔ (u ≠ v ∧ 0 < p u ∧ 0 < p v) := by
    constructor
    · rintro ⟨huv, hm⟩
      refine ⟨huv, ?_, ?_⟩
      · unfold prescribedMass at hm; rw [if_neg huv.symm, sub_zero] at hm
        have hpos : 0 < Joint.size (FibreOf sl u) * Joint.size (FibreOf sl v) :=
          (div_pos_iff_of_pos_right hDpos).mp hm
        have hu : 0 < Joint.size (FibreOf sl u) := by
          rcases lt_or_eq_of_le (Nat.cast_nonneg (α := ℝ) (Fintype.card (FibreOf sl u))) with h1 | h1
          · exact h1
          · exfalso; simp [Joint.size, ← h1] at hpos
        exact div_pos hu hDpos
      · unfold prescribedMass at hm; rw [if_neg huv.symm, sub_zero] at hm
        have hpos : 0 < Joint.size (FibreOf sl u) * Joint.size (FibreOf sl v) :=
          (div_pos_iff_of_pos_right hDpos).mp hm
        have hv : 0 < Joint.size (FibreOf sl v) := by
          rcases lt_or_eq_of_le (Nat.cast_nonneg (α := ℝ) (Fintype.card (FibreOf sl v))) with h1 | h1
          · exact h1
          · exfalso; simp [Joint.size, ← h1] at hpos
        exact div_pos hv hDpos
    · rintro ⟨huv, hpu, hpv⟩
      refine ⟨huv, ?_⟩
      unfold prescribedMass; rw [if_neg huv.symm, sub_zero]
      have hu : 0 < Joint.size (FibreOf sl u) := (div_pos_iff_of_pos_right hDpos).mp hpu
      have hv : 0 < Joint.size (FibreOf sl v) := (div_pos_iff_of_pos_right hDpos).mp hpv
      exact div_pos (mul_pos hu hv) hDpos
  unfold measGamma
  by_cases hcond : u ≠ v ∧ 0 < p u ∧ 0 < p v
  · rw [if_pos (hcond_iff.mpr hcond), if_pos hcond]
    have hre_eq : (((hsInner (Joint.rows Z_Y u v) (Joint.rows Z_Y u v)).re : ℝ) : ℂ) =
        hsInner (Joint.rows Z_Y u v) (Joint.rows Z_Y u v) := by
      rw [hsInner_self, Complex.ofReal_re]
    rw [Complex.ofReal_div, hre_eq]
    have hZ_eq : chartTangent hl hJ₀ hJ perm ξ Y_mat =
        (4 : ℂ) • tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Y_mat :=
      chartTangent_eq_four_mul hl hJ₀ hJ perm hξ hY_herm
    have hinner_eq : hsInner (Joint.rows Z_Y u v) (Joint.rows Z_Y u v) =
        16 * ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J, ∑ w' : Fin J₀ × Fin J,
          star (cellDressedTensor hl hJ ξ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
          ((D : ℂ) * wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] U₀) := by
      have h1 : hsInner (Joint.rows Z_Y u v) (Joint.rows Z_Y u v) =
          ∑ x : Fin D, ∑ y : Fin D,
            if sl x = u ∧ sl y = v then
              star ((chartTangent hl hJ₀ hJ perm ξ Y_mat) x y) *
                (chartTangent hl hJ₀ hJ perm ξ Y_mat) x y
            else 0 := by
        unfold hsInner
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Joint.rows, Matrix.submatrix_apply, Z_Y, asBlocks]
        rw [Finset.sum_comm]
        have hsum_fib : ∀ (c : Fin J₀ × Fin J) (f : Fin D → ℂ),
            (∑ i : FibreOf sl c, f (rankEquiv sl ⟨c, i⟩)) = ∑ x : Fin D, if sl x = c then f x else 0 := fun c f => by
          have hre (i : FibreOf sl c) : rankEquiv sl ⟨c, i⟩ = i.1 := by simp [rankEquiv]
          simp_rw [hre]
          rw [← Finset.sum_subtype (Finset.univ.filter fun x : Fin D => sl x = c)
            (fun x => Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ x, h⟩⟩) f]
          rw [Finset.sum_filter]
        rw [hsum_fib u (fun x => ∑ b : FibreOf sl v,
          star (chartTangent hl hJ₀ hJ perm ξ Y_mat x (rankEquiv sl ⟨v, b⟩)) *
            chartTangent hl hJ₀ hJ perm ξ Y_mat x (rankEquiv sl ⟨v, b⟩))]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : sl x = u
        · rw [if_pos hx, hsum_fib v (fun y =>
            star (chartTangent hl hJ₀ hJ perm ξ Y_mat x y) * chartTangent hl hJ₀ hJ perm ξ Y_mat x y)]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : sl y = v
          · rw [if_pos hy, if_pos ⟨hx, hy⟩]
          · rw [if_neg hy, if_neg (fun h => hy h.2)]
        · rw [if_neg hx]; symm; refine Finset.sum_eq_zero fun y _ => if_neg (fun h => hx h.1)
      rw [h1, hZ_eq]
      simp only [Matrix.smul_apply, smul_eq_mul, tensorCubicTerm, Matrix.of_apply,
        chartProfileTensor_eq_cellDressed]
      have hstar_Y (a b : Fin D) : star (Y_mat a b) = Y_mat b a := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hY_herm.eq b) a
      have hexp : (∑ x : Fin D, ∑ y : Fin D,
            if sl x = u ∧ sl y = v then
              star (4 * ∑ j' : Fin D, ∑ k' : Fin D,
                cellDressedTensor hl hJ ξ (sl x) (sl j') (sl k') (sl y) *
                Y_mat x j' * Y_mat j' k' * Y_mat k' y) *
              (4 * ∑ j : Fin D, ∑ k : Fin D,
                cellDressedTensor hl hJ ξ (sl x) (sl j) (sl k) (sl y) *
                Y_mat x j * Y_mat j k * Y_mat k y)
            else 0) =
          16 * ∑ x : Fin D, ∑ j : Fin D, ∑ k : Fin D, ∑ y : Fin D, ∑ k' : Fin D, ∑ j' : Fin D,
            if sl x = u ∧ sl y = v then
              star (cellDressedTensor hl hJ ξ u (sl j') (sl k') v) *
              cellDressedTensor hl hJ ξ u (sl j) (sl k) v *
              (Y_mat x j * Y_mat j k * Y_mat k y * Y_mat y k' * Y_mat k' j' * Y_mat j' x)
            else 0 := by
        have hstep1 : ∀ x y : Fin D,
            (if sl x = u ∧ sl y = v then
              star (4 * ∑ j' : Fin D, ∑ k' : Fin D,
                cellDressedTensor hl hJ ξ (sl x) (sl j') (sl k') (sl y) *
                Y_mat x j' * Y_mat j' k' * Y_mat k' y) *
              (4 * ∑ j : Fin D, ∑ k : Fin D,
                cellDressedTensor hl hJ ξ (sl x) (sl j) (sl k) (sl y) *
                Y_mat x j * Y_mat j k * Y_mat k y)
            else 0) =
            16 * ∑ j : Fin D, ∑ k : Fin D, ∑ k' : Fin D, ∑ j' : Fin D,
              if sl x = u ∧ sl y = v then
                star (cellDressedTensor hl hJ ξ u (sl j') (sl k') v) *
                cellDressedTensor hl hJ ξ u (sl j) (sl k) v *
                (Y_mat x j * Y_mat j k * Y_mat k y * Y_mat y k' * Y_mat k' j' * Y_mat j' x)
              else 0 := fun x y => by
          by_cases hxy : sl x = u ∧ sl y = v
          · rw [if_pos hxy]
            simp_rw [if_pos hxy, hxy.1, hxy.2]
            rw [StarMul.star_mul, show star (4 : ℂ) = (4 : ℂ) by norm_num, star_sum]
            simp_rw [star_sum, StarMul.star_mul, hstar_Y]
            -- Expand product of two double sums
            rw [show ((∑ j' : Fin D, ∑ k' : Fin D,
                  Y_mat y k' * (Y_mat k' j' * (Y_mat j' x * star (cellDressedTensor hl hJ ξ u (sl j') (sl k') v)))) * 4) *
                (4 * ∑ j : Fin D, ∑ k : Fin D,
                  cellDressedTensor hl hJ ξ u (sl j) (sl k) v * Y_mat x j * Y_mat j k * Y_mat k y) =
                16 * ((∑ j : Fin D, ∑ k : Fin D,
                  cellDressedTensor hl hJ ξ u (sl j) (sl k) v * Y_mat x j * Y_mat j k * Y_mat k y) *
                (∑ j' : Fin D, ∑ k' : Fin D,
                  Y_mat y k' * (Y_mat k' j' * (Y_mat j' x * star (cellDressedTensor hl hJ ξ u (sl j') (sl k') v))))) by ring]
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun k' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j' _ => by ring
          · simp [hxy]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_congr rfl fun y _ => hstep1 x y, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
      rw [hexp]
      congr 1
      simp_rw [dim_mul_wordTrace_six hD hJ₀ hJ hJ₀D perm Q₀ U₀, Finset.mul_sum]
      symm
      -- Move `∑ w t t' w'` inside `∑ x j k y k' j'`
      trans (∑ x : Fin D, ∑ j : Fin D, ∑ k : Fin D, ∑ y : Fin D, ∑ k' : Fin D, ∑ j' : Fin D,
        ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J, ∑ w' : Fin J₀ × Fin J,
          star (cellDressedTensor hl hJ ξ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
          if sl x = u ∧ sl j = w ∧ sl k = t ∧ sl y = v ∧ sl k' = t' ∧ sl j' = w' then
            Y_mat x j * Y_mat j k * Y_mat k y * Y_mat y k' * Y_mat k' j' * Y_mat j' x
          else 0)
      · have hswap16 : ∀ (g : (Fin J₀ × Fin J) → Fin D → Fin D → Fin D → Fin D → Fin D → Fin D → ℂ),
            (∑ a, ∑ x, ∑ j, ∑ k, ∑ y, ∑ k', ∑ j', g a x j k y k' j') =
            ∑ x, ∑ j, ∑ k, ∑ y, ∑ k', ∑ j', ∑ a, g a x j k y k' j' := fun g => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k' _ => Finset.sum_comm
        have hswap46 : ∀ (f : (Fin J₀ × Fin J) → (Fin J₀ × Fin J) → (Fin J₀ × Fin J) → (Fin J₀ × Fin J) →
            Fin D → Fin D → Fin D → Fin D → Fin D → Fin D → ℂ),
            (∑ w, ∑ t, ∑ t', ∑ w', ∑ x, ∑ j, ∑ k, ∑ y, ∑ k', ∑ j', f w t t' w' x j k y k' j') =
            ∑ x, ∑ j, ∑ k, ∑ y, ∑ k', ∑ j', ∑ w, ∑ t, ∑ t', ∑ w', f w t t' w' x j k y k' j' := fun f => by
          calc ∑ w, ∑ t, ∑ t', ∑ w', ∑ x, ∑ j, ∑ k, ∑ y, ∑ k', ∑ j', f w t t' w' x j k y k' j'
              = ∑ w, ∑ t, ∑ t', ∑ x, ∑ j, ∑ k, ∑ y, ∑ k', ∑ j', ∑ w', f w t t' w' x j k y k' j' :=
                Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => hswap16 (f w t t')
            _ = ∑ w, ∑ t, ∑ x, ∑ j, ∑ k, ∑ y, ∑ k', ∑ j', ∑ t', ∑ w', f w t t' w' x j k y k' j' :=
                Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ =>
                  hswap16 (fun t' x j k y k' j' => ∑ w', f w t t' w' x j k y k' j')
            _ = ∑ w, ∑ x, ∑ j, ∑ k, ∑ y, ∑ k', ∑ j', ∑ t, ∑ t', ∑ w', f w t t' w' x j k y k' j' :=
                Finset.sum_congr rfl fun w _ =>
                  hswap16 (fun t x j k y k' j' => ∑ t', ∑ w', f w t t' w' x j k y k' j')
            _ = ∑ x, ∑ j, ∑ k, ∑ y, ∑ k', ∑ j', ∑ w, ∑ t, ∑ t', ∑ w', f w t t' w' x j k y k' j' :=
                hswap16 (fun w x j k y k' j' => ∑ t, ∑ t', ∑ w', f w t t' w' x j k y k' j')
        exact hswap46 _
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.sum_eq_single (sl j)]
        · rw [Finset.sum_eq_single (sl k)]
          · rw [Finset.sum_eq_single (sl k')]
            · rw [Finset.sum_eq_single (sl j')]
              · by_cases hxy : sl x = u ∧ sl y = v
                · rw [if_pos ⟨hxy.1, rfl, rfl, hxy.2, rfl, rfl⟩, if_pos hxy]
                · rw [if_neg (fun h => hxy ⟨h.1, h.2.2.2.1⟩), if_neg hxy, mul_zero]
              · intro w' _ hw'; simp [hw'.symm]
              · intro h0; exact (h0 (Finset.mem_univ _)).elim
            · intro t' _ ht'; refine Finset.sum_eq_zero fun w' _ => ?_; simp [ht'.symm]
            · intro h0; exact (h0 (Finset.mem_univ _)).elim
          · intro t _ ht; refine Finset.sum_eq_zero fun t' _ => Finset.sum_eq_zero fun w' _ => ?_; simp [ht.symm]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        · intro w _ hw; refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun t' _ => Finset.sum_eq_zero fun w' _ => ?_; simp [hw.symm]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
    rw [hinner_eq]
    have hm_eq : ((prescribedMass (FibreOf sl) (D : ℝ) u v : ℝ) : ℂ) =
        (D : ℂ) * ((p u * p v : ℝ) : ℂ) := by
      unfold prescribedMass p
      rw [if_neg hcond.1.symm, sub_zero]
      push_cast
      field_simp [hDne]
    rw [hm_eq]
    have hpu_ne : (p u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcond.2.1.ne'
    have hpv_ne : (p v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcond.2.2.ne'
    have hpullD : (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J, ∑ w' : Fin J₀ × Fin J,
          star (cellDressedTensor hl hJ ξ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
          ((D : ℂ) * wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] U₀)) =
        (D : ℂ) * ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J, ∑ w' : Fin J₀ × Fin J,
          star (cellDressedTensor hl hJ ξ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
          wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] U₀ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t' _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w' _ => by ring
    rw [hpullD]
    push_cast
    field_simp [hDne, hpu_ne, hpv_ne]
  · rw [if_neg (fun h => hcond (hcond_iff.mp h)), if_neg hcond]; simp

/-- Block Hilbert–Schmidt ratio bound on off-diagonal cells: if `nStar ≤ n_u` for all `u` and
`0 < nStar`, then `‖hsInner (rows A u v) (rows B u v)‖ / m_{uv} ≤ (D / nStar) * ‖A‖ * ‖B‖`. -/
theorem hsInner_rows_div_mass_le {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    {D nStar : ℝ} (hD : 0 < D) (hnStar : 0 < nStar)
    (hsize : ∀ u : C, nStar ≤ Joint.size (E u))
    (A B : Matrix (Σ a, E a) (Σ a, E a) ℂ) {u v : C} (huv : u ≠ v) :
    ‖hsInner (Joint.rows A u v) (Joint.rows B u v)‖ / prescribedMass E D u v ≤
      (D / nStar) * ‖A‖ * ‖B‖ := by
  have hsu : 0 < Joint.size (E u) := lt_of_lt_of_le hnStar (hsize u)
  have hsv : 0 < Joint.size (E v) := lt_of_lt_of_le hnStar (hsize v)
  have hprod : 0 < Joint.size (E u) * Joint.size (E v) := mul_pos hsu hsv
  have hm : prescribedMass E D u v = Joint.size (E u) * Joint.size (E v) / D := by
    unfold prescribedMass; rw [if_neg huv.symm, sub_zero]
  rw [hm]
  have h1 := hsInner_rows_le_sqrt_size A B u v
  have hratio : Real.sqrt (Joint.size (E u) * Joint.size (E v)) / (Joint.size (E u) * Joint.size (E v) / D) ≤
      D / nStar := by
    have hsq : Real.sqrt (Joint.size (E u) * Joint.size (E v)) ≠ 0 := (Real.sqrt_pos.mpr hprod).ne'
    have hge : nStar ≤ Real.sqrt (Joint.size (E u) * Joint.size (E v)) := by
      rw [← Real.sqrt_sq hnStar.le]
      exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul (hsize u) (hsize v) hnStar.le hsu.le)
    have hsimp : Real.sqrt (Joint.size (E u) * Joint.size (E v)) / (Joint.size (E u) * Joint.size (E v) / D) =
        D / Real.sqrt (Joint.size (E u) * Joint.size (E v)) := by
      have hsq2 : Real.sqrt (Joint.size (E u) * Joint.size (E v)) * Real.sqrt (Joint.size (E u) * Joint.size (E v)) =
          Joint.size (E u) * Joint.size (E v) := Real.mul_self_sqrt hprod.le
      calc Real.sqrt (Joint.size (E u) * Joint.size (E v)) / (Joint.size (E u) * Joint.size (E v) / D)
          = D * Real.sqrt (Joint.size (E u) * Joint.size (E v)) / (Joint.size (E u) * Joint.size (E v)) := by
              field_simp [hprod.ne', hD.ne']
        _ = D * Real.sqrt (Joint.size (E u) * Joint.size (E v)) /
            (Real.sqrt (Joint.size (E u) * Joint.size (E v)) * Real.sqrt (Joint.size (E u) * Joint.size (E v))) := by
              rw [hsq2]
        _ = D / Real.sqrt (Joint.size (E u) * Joint.size (E v)) := by field_simp [hsq]
    rw [hsimp]
    exact div_le_div_of_nonneg_left hD.le hnStar hge
  calc ‖hsInner (Joint.rows A u v) (Joint.rows B u v)‖ / (Joint.size (E u) * Joint.size (E v) / D)
      ≤ (Real.sqrt (Joint.size (E u) * Joint.size (E v)) * ‖A‖ * ‖B‖) / (Joint.size (E u) * Joint.size (E v) / D) :=
        div_le_div_of_nonneg_right h1 (div_pos hprod hD).le
    _ = (Real.sqrt (Joint.size (E u) * Joint.size (E v)) / (Joint.size (E u) * Joint.size (E v) / D)) * ‖A‖ * ‖B‖ := by ring
    _ ≤ (D / nStar) * ‖A‖ * ‖B‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio (norm_nonneg A)) (norm_nonneg B)

/-- **Calibration Perturbation Bound for `measA` and `measGamma`:**
telescopes `(Q_base, Z_Q)` against `(Y_blk, Z_Y)` on `goodAdmitted` in `schurMulCLM` operator norm. -/
theorem measA_and_measGamma_calib_diff_le {lam : ℝ} (hl : 0 < lam) {d J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) {Mbar εH εOcc nStar C_Z : ℝ}
    (hMbar : 0 ≤ Mbar) (hnStar : 0 < nStar) (hCZ : 0 ≤ C_Z)
    (nBar : Fin J₀ × Fin J → ℝ) (Q₀ : CMatrix (Fin (2 ^ d)) (Fin (2 ^ d)))
    (perm : Equiv.Perm (Fin (2 ^ d)))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ)
    (hgood : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀)
    (hsize : ∀ u : Fin J₀ × Fin J, nStar ≤ Joint.size (FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm) u))
    {s h : ℕ} {ξ : HeadIdx4 h → ℂ}
    (hZ1 : ∀ {Q : CMatrix (Fin (2 ^ d)) (Fin (2 ^ d))}, Q.IsHermitian →
      ‖chartTangent hl hJ₀ hJ perm ξ Q‖ ≤ C_Z * ‖Q‖ ^ 3 * hsNorm s ξ)
    (hZ2 : ∀ {Q₁ Q₂ : CMatrix (Fin (2 ^ d)) (Fin (2 ^ d))}, Q₁.IsHermitian → Q₂.IsHermitian →
      ‖chartTangent hl hJ₀ hJ perm ξ Q₁ - chartTangent hl hJ₀ hJ perm ξ Q₂‖ ≤
        C_Z * (‖Q₁‖ ^ 2 + ‖Q₁‖ * ‖Q₂‖ + ‖Q₂‖ ^ 2) * ‖Q₁ - Q₂‖ * hsNorm s ξ) :
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
    let D : ℝ := ((2 ^ d : ℕ) : ℝ)
    let K : ℝ := (Fintype.card (Fin J₀ × Fin J) : ℝ)
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀
    let Y_mat := conjugateSample hgood.choose.2.1 perm U₀ Q₀
    let Y_blk := asBlocks sl Y_mat
    let Z_Q := asBlocks sl (chartTangent hl hJ₀ hJ perm ξ (unblocks sl Q_base))
    let Z_Y := asBlocks sl (chartTangent hl hJ₀ hJ perm ξ Y_mat)
    ‖schurMulCLM (E := FibreOf sl) (fun u v =>
        measA (FibreOf sl) D Q_base Z_Q u v - measA (FibreOf sl) D Y_blk Z_Y u v)‖ ≤
      4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) * K ^ 3 * (D / nStar) * εH * hsNorm s ξ ∧
    ‖schurMulCLM (E := FibreOf sl) (fun u v =>
        ((measGamma (FibreOf sl) D Z_Q Z_Q u v : ℝ) : ℂ) -
        ((measGamma (FibreOf sl) D Z_Y Z_Y u v : ℝ) : ℂ))‖ ≤
      6 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) * K ^ 3 * (D / nStar) * εH * hsNorm s ξ ^ 2 := by
  intro sl D K Q_base Y_mat Y_blk Z_Q Z_Y
  rcases hgood with ⟨href, hocc, hhaar⟩
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hdim : ∑ u : Fin J₀ × Fin J, Joint.size (FibreOf sl u) = D := by
    dsimp [D, Joint.size]
    have hcard : ∑ u : Fin J₀ × Fin J, Fintype.card (FibreOf sl u) = 2 ^ d := by
      simpa using (Fintype.card_sigma (α := FibreOf sl)).symm.trans (Fintype.card_congr (rankEquiv sl))
    exact_mod_cast hcard
  have hY_herm : Y_mat.IsHermitian := conjugateSample_isHermitian href.2.1 perm U₀ href.2.2.2.2.2.2.2.2.1
  have hY_norm : ‖Y_mat‖ ≤ Mbar :=
    (conjugateSample_opNorm_le href.2.1 perm U₀ Q₀).trans href.2.2.2.2.2.2.2.2.2
  have hYblk_herm : Y_blk.IsHermitian := isHermitian_asBlocks sl hY_herm
  have hYblk_norm : ‖Y_blk‖ ≤ Mbar := by rw [l2_opNorm_asBlocks]; exact hY_norm
  have hQ_eq : Q_base = calibrateBlocks (FibreOf sl) D (centerBlocks Y_blk) := by
    dsimp only [Q_base]; unfold factoryBaseBlocks
    rw [dif_pos ⟨href, hocc, hhaar⟩]
  have hgb := goodBranch_core hDpos hdim hYblk_herm hYblk_norm hMbar
    href.2.2.2.2.1 href.2.2.2.2.2.1 hhaar.1 hhaar.2 href.2.2.2.2.2.2.2.1
  have hQ_herm : Q_base.IsHermitian := by rw [hQ_eq]; exact hgb.1.self_adjoint
  have hQ_diff : ‖Q_base - Y_blk‖ ≤ (2 * Mbar + 3) * K * εH := by rw [hQ_eq]; exact hgb.2
  have hQ_norm : ‖Q_base‖ ≤ Mbar + 1 := by
    have h1 := hgb.1.norm
    rw [← hQ_eq] at h1
    exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp h1
  have hQmat_herm : (unblocks sl Q_base).IsHermitian := isHermitian_unblocks sl hQ_herm
  have hQmat_norm : ‖unblocks sl Q_base‖ ≤ Mbar + 1 := by rw [l2_opNorm_unblocks]; exact hQ_norm
  have hQmat_diff : ‖unblocks sl Q_base - Y_mat‖ ≤ (2 * Mbar + 3) * K * εH := by
    have hsub : unblocks sl Q_base - Y_mat = unblocks sl (Q_base - Y_blk) := by
      ext i j; simp [unblocks, Y_blk, asBlocks]
    rw [hsub, l2_opNorm_unblocks]
    exact hQ_diff
  have hεH0 : 0 ≤ εH := href.2.2.2.2.1
  have hhs_nn : 0 ≤ hsNorm s ξ := Real.sqrt_nonneg _
  have hZQ_le : ‖Z_Q‖ ≤ C_Z * (Mbar + 1) ^ 3 * hsNorm s ξ := by
    dsimp only [Z_Q]; rw [l2_opNorm_asBlocks]
    calc ‖chartTangent hl hJ₀ hJ perm ξ (unblocks sl Q_base)‖
        ≤ C_Z * ‖unblocks sl Q_base‖ ^ 3 * hsNorm s ξ := hZ1 hQmat_herm
      _ ≤ C_Z * (Mbar + 1) ^ 3 * hsNorm s ξ := by
          gcongr
  have hZY_le : ‖Z_Y‖ ≤ C_Z * (Mbar + 1) ^ 3 * hsNorm s ξ := by
    dsimp only [Z_Y]; rw [l2_opNorm_asBlocks]
    calc ‖chartTangent hl hJ₀ hJ perm ξ Y_mat‖
        ≤ C_Z * ‖Y_mat‖ ^ 3 * hsNorm s ξ := hZ1 hY_herm
      _ ≤ C_Z * (Mbar + 1) ^ 3 * hsNorm s ξ := by
          have hle : ‖Y_mat‖ ≤ Mbar + 1 := by linarith
          gcongr
  have hZdiff_le : ‖Z_Q - Z_Y‖ ≤ 3 * C_Z * (Mbar + 1) ^ 2 * ((2 * Mbar + 3) * K * εH) * hsNorm s ξ := by
    have hsub : Z_Q - Z_Y = asBlocks sl (chartTangent hl hJ₀ hJ perm ξ (unblocks sl Q_base) -
        chartTangent hl hJ₀ hJ perm ξ Y_mat) := by ext p q; simp [Z_Q, Z_Y, asBlocks]
    rw [hsub, l2_opNorm_asBlocks]
    have h1 := hZ2 hQmat_herm hY_herm
    have hquad : ‖unblocks sl Q_base‖ ^ 2 + ‖unblocks sl Q_base‖ * ‖Y_mat‖ + ‖Y_mat‖ ^ 2 ≤ 3 * (Mbar + 1) ^ 2 := by
      have hY1 : ‖Y_mat‖ ≤ Mbar + 1 := by linarith
      nlinarith [norm_nonneg (unblocks sl Q_base), norm_nonneg Y_mat]
    calc ‖chartTangent hl hJ₀ hJ perm ξ (unblocks sl Q_base) - chartTangent hl hJ₀ hJ perm ξ Y_mat‖
        ≤ C_Z * (‖unblocks sl Q_base‖ ^ 2 + ‖unblocks sl Q_base‖ * ‖Y_mat‖ + ‖Y_mat‖ ^ 2) *
            ‖unblocks sl Q_base - Y_mat‖ * hsNorm s ξ := h1
      _ ≤ C_Z * (3 * (Mbar + 1) ^ 2) * ((2 * Mbar + 3) * K * εH) * hsNorm s ξ := by
          refine mul_le_mul_of_nonneg_right ?_ hhs_nn
          refine mul_le_mul (mul_le_mul_of_nonneg_left hquad hCZ) hQmat_diff (norm_nonneg _) (by positivity)
      _ = 3 * C_Z * (Mbar + 1) ^ 2 * ((2 * Mbar + 3) * K * εH) * hsNorm s ξ := by ring
  constructor
  · -- `measA` difference
    have hentry : ∀ u v : Fin J₀ × Fin J,
        ‖measA (FibreOf sl) D Q_base Z_Q u v - measA (FibreOf sl) D Y_blk Z_Y u v‖ ≤
          4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) * K * (D / nStar) * εH * hsNorm s ξ := fun u v => by
      unfold measA projCoeff
      by_cases hcond : u ≠ v ∧ 0 < prescribedMass (FibreOf sl) D u v
      · rw [if_pos hcond, if_pos hcond, ← sub_div, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hcond.2.le]
        have hbilin : hsInner (Joint.rows Q_base u v) (Joint.rows Z_Q u v) -
              hsInner (Joint.rows Y_blk u v) (Joint.rows Z_Y u v) =
            hsInner (Joint.rows (Q_base - Y_blk) u v) (Joint.rows Z_Q u v) +
            hsInner (Joint.rows Y_blk u v) (Joint.rows (Z_Q - Z_Y) u v) := by
          unfold hsInner
          have hr1 : Joint.rows (Q_base - Y_blk) u v = Joint.rows Q_base u v - Joint.rows Y_blk u v := by
            ext i j; simp [Joint.rows]
          have hr2 : Joint.rows (Z_Q - Z_Y) u v = Joint.rows Z_Q u v - Joint.rows Z_Y u v := by
            ext i j; simp [Joint.rows]
          rw [hr1, hr2, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.trace_sub, Matrix.trace_sub]
          ring
        rw [hbilin]
        have htri : ‖hsInner (Joint.rows (Q_base - Y_blk) u v) (Joint.rows Z_Q u v) +
              hsInner (Joint.rows Y_blk u v) (Joint.rows (Z_Q - Z_Y) u v)‖ / prescribedMass (FibreOf sl) D u v ≤
            ‖hsInner (Joint.rows (Q_base - Y_blk) u v) (Joint.rows Z_Q u v)‖ / prescribedMass (FibreOf sl) D u v +
            ‖hsInner (Joint.rows Y_blk u v) (Joint.rows (Z_Q - Z_Y) u v)‖ / prescribedMass (FibreOf sl) D u v := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (norm_add_le _ _) hcond.2.le
        have hterm1 : ‖hsInner (Joint.rows (Q_base - Y_blk) u v) (Joint.rows Z_Q u v)‖ /
              prescribedMass (FibreOf sl) D u v ≤
            (D / nStar) * ((2 * Mbar + 3) * K * εH) * (C_Z * (Mbar + 1) ^ 3 * hsNorm s ξ) :=
          (hsInner_rows_div_mass_le hDpos hnStar hsize _ _ hcond.1).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left hQ_diff (div_pos hDpos hnStar).le) hZQ_le
              (norm_nonneg _) (by positivity))
        have hterm2 : ‖hsInner (Joint.rows Y_blk u v) (Joint.rows (Z_Q - Z_Y) u v)‖ /
              prescribedMass (FibreOf sl) D u v ≤
            (D / nStar) * (Mbar + 1) * (3 * C_Z * (Mbar + 1) ^ 2 * ((2 * Mbar + 3) * K * εH) * hsNorm s ξ) :=
          (hsInner_rows_div_mass_le hDpos hnStar hsize _ _ hcond.1).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left (hYblk_norm.trans (by linarith)) (div_pos hDpos hnStar).le) hZdiff_le
              (norm_nonneg _) (by positivity))
        linarith
      · rw [if_neg hcond, if_neg hcond, _root_.sub_self, norm_zero]; positivity
    refine (schurMulCLM_entry_le (E := FibreOf sl) _ (by positivity) hentry).trans_eq ?_
    dsimp only [K]; ring
  · -- `measGamma` difference
    have hentry : ∀ u v : Fin J₀ × Fin J,
        ‖((measGamma (FibreOf sl) D Z_Q Z_Q u v : ℝ) : ℂ) -
          ((measGamma (FibreOf sl) D Z_Y Z_Y u v : ℝ) : ℂ)‖ ≤
          6 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) * K * (D / nStar) * εH * hsNorm s ξ ^ 2 := fun u v => by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      unfold measGamma
      by_cases hcond : u ≠ v ∧ 0 < prescribedMass (FibreOf sl) D u v
      · rw [if_pos hcond, if_pos hcond, ← sub_div, abs_div, abs_of_pos hcond.2]
        have hre_le : |(hsInner (Joint.rows Z_Q u v) (Joint.rows Z_Q u v)).re -
              (hsInner (Joint.rows Z_Y u v) (Joint.rows Z_Y u v)).re| ≤
            ‖hsInner (Joint.rows Z_Q u v) (Joint.rows Z_Q u v) -
              hsInner (Joint.rows Z_Y u v) (Joint.rows Z_Y u v)‖ := by
          rw [← Complex.sub_re]
          exact Complex.abs_re_le_norm _
        have hbilin : hsInner (Joint.rows Z_Q u v) (Joint.rows Z_Q u v) -
              hsInner (Joint.rows Z_Y u v) (Joint.rows Z_Y u v) =
            hsInner (Joint.rows (Z_Q - Z_Y) u v) (Joint.rows Z_Q u v) +
            hsInner (Joint.rows Z_Y u v) (Joint.rows (Z_Q - Z_Y) u v) := by
          unfold hsInner
          have hr : Joint.rows (Z_Q - Z_Y) u v = Joint.rows Z_Q u v - Joint.rows Z_Y u v := by
            ext i j; simp [Joint.rows]
          rw [hr, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.trace_sub, Matrix.trace_sub]
          ring
        have htri : |(hsInner (Joint.rows Z_Q u v) (Joint.rows Z_Q u v)).re -
              (hsInner (Joint.rows Z_Y u v) (Joint.rows Z_Y u v)).re| / prescribedMass (FibreOf sl) D u v ≤
            ‖hsInner (Joint.rows (Z_Q - Z_Y) u v) (Joint.rows Z_Q u v)‖ / prescribedMass (FibreOf sl) D u v +
            ‖hsInner (Joint.rows Z_Y u v) (Joint.rows (Z_Q - Z_Y) u v)‖ / prescribedMass (FibreOf sl) D u v := by
          rw [← add_div]
          refine div_le_div_of_nonneg_right ?_ hcond.2.le
          exact hre_le.trans (by rw [hbilin]; exact norm_add_le _ _)
        have hterm1 : ‖hsInner (Joint.rows (Z_Q - Z_Y) u v) (Joint.rows Z_Q u v)‖ /
              prescribedMass (FibreOf sl) D u v ≤
            (D / nStar) * (3 * C_Z * (Mbar + 1) ^ 2 * ((2 * Mbar + 3) * K * εH) * hsNorm s ξ) *
              (C_Z * (Mbar + 1) ^ 3 * hsNorm s ξ) :=
          (hsInner_rows_div_mass_le hDpos hnStar hsize _ _ hcond.1).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left hZdiff_le (div_pos hDpos hnStar).le) hZQ_le
              (norm_nonneg _) (by positivity))
        have hterm2 : ‖hsInner (Joint.rows Z_Y u v) (Joint.rows (Z_Q - Z_Y) u v)‖ /
              prescribedMass (FibreOf sl) D u v ≤
            (D / nStar) * (C_Z * (Mbar + 1) ^ 3 * hsNorm s ξ) *
              (3 * C_Z * (Mbar + 1) ^ 2 * ((2 * Mbar + 3) * K * εH) * hsNorm s ξ) :=
          (hsInner_rows_div_mass_le hDpos hnStar hsize _ _ hcond.1).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left hZY_le (div_pos hDpos hnStar).le) hZdiff_le
              (norm_nonneg _) (by positivity))
        linarith
      · rw [if_neg hcond, if_neg hcond, _root_.sub_self, abs_zero]; positivity
    refine (schurMulCLM_entry_le (E := FibreOf sl) _ (by positivity) hentry).trans_eq ?_
    dsimp only [K]; ring

end TraceWordAndCalibration

/-! ### Section 4: Pure-Cell `traceWord_concentration` Union Bound & Superpolynomial Decay on `effFactoryMeasure` -/

section AdmissionProbability

/-- Pure-cell concentration event on `U₀` (strictly independent of raw draw `X` and profile `ξ`):
every pure-cell `k = 4` and `k = 6` trace word lies within `t` of its conditional Haar mean. -/
def pureCellConcEvent {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (Q₀ : CMatrix (Fin D) (Fin D)) (t : ℝ)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) : Prop :=
  (∀ w : Fin 4 → Fin J₀ × Fin J,
    let wl : List (WordFactor J₀ J) := List.ofFn fun r => .joint (w r)
    ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ wl U₀ -
      ∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ wl x ∂coarseHaarMeasure D J₀‖ < t) ∧
  (∀ w : Fin 6 → Fin J₀ × Fin J,
    let wl : List (WordFactor J₀ J) := List.ofFn fun r => .joint (w r)
    ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ wl U₀ -
      ∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ wl x ∂coarseHaarMeasure D J₀‖ < t)

/-- Finite-union Haar concentration bound for `pureCellConcEvent` via `traceWord_concentration`:
`Pr_{coarseHaarMeasure}(¬ pureCellConcEvent) ≤ 4 * (K^4 + K^6) * exp(-(D * n₀ * t²) / (3456 * M^12))`. -/
theorem pureCellConcEvent_compl_prob_le (published : MeckesMeckesCor17) {D J₀ J : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (hn₀ : 0 < D / J₀) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)} {M : ℝ} (hM : 1 ≤ M)
    (hQ : ‖Q₀‖ ≤ M) {t : ℝ} (ht : 0 < t) :
    let K : ℝ := (Fintype.card (Fin J₀ × Fin J) : ℝ)
    (coarseHaarMeasure D J₀).real {U₀ | ¬ pureCellConcEvent hJ₀ hJ hJ₀D perm Q₀ t U₀} ≤
      4 * (K ^ 4 + K ^ 6) *
        Real.exp (-((D : ℝ) * ((D / J₀ : ℕ) : ℝ) * t ^ 2) / (3456 * M ^ 12)) := by
  intro K
  haveI : IsProbabilityMeasure (coarseHaarMeasure D J₀) := coarseHaarMeasure_isProbability D J₀
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let μ := coarseHaarMeasure D J₀
  let S4 (w : Fin 4 → Fin J₀ × Fin J) : Set (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :=
    let wl : List (WordFactor J₀ J) := List.ofFn fun r => .joint (w r)
    {U₀ | t ≤ ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ wl U₀ - ∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ wl x ∂μ‖}
  let S6 (w : Fin 6 → Fin J₀ × Fin J) : Set (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :=
    let wl : List (WordFactor J₀ J) := List.ofFn fun r => .joint (w r)
    {U₀ | t ≤ ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ wl U₀ - ∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ wl x ∂μ‖}
  have hsub : {U₀ | ¬ pureCellConcEvent hJ₀ hJ hJ₀D perm Q₀ t U₀} ⊆
      (⋃ w : Fin 4 → Fin J₀ × Fin J, S4 w) ∪ (⋃ w : Fin 6 → Fin J₀ × Fin J, S6 w) := by
    intro U₀ hU₀
    unfold pureCellConcEvent at hU₀
    push_neg at hU₀
    by_cases h4 : ∀ w : Fin 4 → Fin J₀ × Fin J,
        ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ (List.ofFn fun r => .joint (w r)) U₀ -
          ∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ (List.ofFn fun r => .joint (w r)) x ∂μ‖ < t
    · right; obtain ⟨w, hw⟩ := hU₀ h4
      exact Set.mem_iUnion.mpr ⟨w, not_lt.mp hw⟩
    · left; push_neg at h4; obtain ⟨w, hw⟩ := h4
      exact Set.mem_iUnion.mpr ⟨w, hw⟩
  have hword_bd : ∀ {k : ℕ} (hk : 1 ≤ k) (hk6 : k ≤ 6) (w : Fin k → Fin J₀ × Fin J),
      let wl : List (WordFactor J₀ J) := List.ofFn fun r => .joint (w r)
      μ.real {U₀ | t ≤ ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ wl U₀ -
        ∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ wl x ∂μ‖} ≤
      4 * Real.exp (-((D : ℝ) * ((D / J₀ : ℕ) : ℝ) * t ^ 2) / (3456 * M ^ 12)) := by
    intro k hk hk6 w wl
    let B : Fin wl.length → CMatrix (Fin D) (Fin D) :=
      fun r => pushFactorMatrix hJ₀ hJ hJ₀D perm (wl.get r)
    have hlen : wl.length = k := List.length_ofFn
    have hwl_eq : ∀ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ wl U₀ = traceWord hJ₀D perm Q₀ B U₀ :=
      fun U₀ => wordTrace_eq_traceWord hJ₀ hJ hJ₀D perm Q₀ wl U₀
    simp_rw [hwl_eq]
    have hconc := traceWord_concentration published hD hJ₀ hn₀ hJ₀D perm hMpos hQ
      (by omega : 1 ≤ wl.length) B (fun r => pushFactorMatrix_opNorm_le hJ₀ hJ hJ₀D perm _) ht
    refine hconc.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    rw [neg_div, neg_div]
    refine neg_le_neg ?_
    rw [hlen]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have hk2 : (k : ℝ) ^ 2 ≤ 36 := by
      have hk6r : (k : ℝ) ≤ 6 := by exact_mod_cast hk6
      nlinarith
    have hMpow : M ^ (2 * k) ≤ M ^ 12 := pow_le_pow_right₀ hM (by omega)
    calc 96 * (k : ℝ) ^ 2 * M ^ (2 * k)
        ≤ 96 * 36 * M ^ 12 := mul_le_mul (mul_le_mul_of_nonneg_left hk2 (by norm_num)) hMpow (by positivity) (by norm_num)
      _ = 3456 * M ^ 12 := by ring
  have hreal_mono : μ.real {U₀ | ¬ pureCellConcEvent hJ₀ hJ hJ₀D perm Q₀ t U₀} ≤
      μ.real (⋃ w : Fin 4 → Fin J₀ × Fin J, S4 w) + μ.real (⋃ w : Fin 6 → Fin J₀ × Fin J, S6 w) := by
    refine (MeasureTheory.measureReal_mono hsub).trans (MeasureTheory.measureReal_union_le _ _)
  have hU4 : μ.real (⋃ w : Fin 4 → Fin J₀ × Fin J, S4 w) ≤
      K ^ 4 * (4 * Real.exp (-((D : ℝ) * ((D / J₀ : ℕ) : ℝ) * t ^ 2) / (3456 * M ^ 12))) := by
    have h1 := MeasureTheory.measureReal_iUnion_fintype_le (μ := μ) S4
    refine h1.trans ?_
    calc ∑ w : Fin 4 → Fin J₀ × Fin J, μ.real (S4 w)
        ≤ ∑ _w : Fin 4 → Fin J₀ × Fin J,
            (4 * Real.exp (-((D : ℝ) * ((D / J₀ : ℕ) : ℝ) * t ^ 2) / (3456 * M ^ 12))) :=
          Finset.sum_le_sum fun w _ => hword_bd (by norm_num) (by norm_num) w
      _ = K ^ 4 * _ := by simp [K]
  have hU6 : μ.real (⋃ w : Fin 6 → Fin J₀ × Fin J, S6 w) ≤
      K ^ 6 * (4 * Real.exp (-((D : ℝ) * ((D / J₀ : ℕ) : ℝ) * t ^ 2) / (3456 * M ^ 12))) := by
    have h1 := MeasureTheory.measureReal_iUnion_fintype_le (μ := μ) S6
    refine h1.trans ?_
    calc ∑ w : Fin 6 → Fin J₀ × Fin J, μ.real (S6 w)
        ≤ ∑ _w : Fin 6 → Fin J₀ × Fin J,
            (4 * Real.exp (-((D : ℝ) * ((D / J₀ : ℕ) : ℝ) * t ^ 2) / (3456 * M ^ 12))) :=
          Finset.sum_le_sum fun w _ => hword_bd (by norm_num) (by norm_num) w
      _ = K ^ 6 * _ := by simp [K]
  linarith

/-- Fubini/Tonelli upper bound for any `(perm, U₀)`-event whose conditional Haar failure
probability is uniformly bounded by `pBad` across all permutations `perm`. -/
theorem factoryMeasure_pureHaar_compl_le {l : ℝ} (h : 0 < l) {D J₀ : ℕ} (hD2 : 2 ≤ D)
    {Lrate : ℝ} (hL : 0 ≤ Lrate) (r : Fin D → Fin D → ℝ)
    (P : Equiv.Perm (Fin D) → (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) → Prop)
    {pBad : ℝ} (hpBad_nn : 0 ≤ pBad)
    (hP : ∀ perm : Equiv.Perm (Fin D), (coarseHaarMeasure D J₀).real {U₀ | ¬ P perm U₀} ≤ pBad) :
    (factoryMeasure l D J₀ Lrate r {w | ¬ P w.2.2 w.2.1}).toReal ≤ pBad := by
  classical
  haveI : IsProbabilityMeasure (WallInverse.law l D) := WallInverse.probability h hD2
  haveI : IsProbabilityMeasure (coarseHaarMeasure D J₀) := coarseHaarMeasure_isProbability D J₀
  haveI : IsProbabilityMeasure (interchangeMeasure D Lrate r) := interchangeMeasure_isProbability hL r
  haveI : IsProbabilityMeasure (factoryMeasure l D J₀ Lrate r) :=
    factoryMeasure_isProbability h hD2 hL r
  let μ₁ := WallInverse.law l D
  let μ₂ := coarseHaarMeasure D J₀
  let μ₃ := interchangeMeasure D Lrate r
  let S : Set ((Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) × Equiv.Perm (Fin D)) :=
    {p | ¬ P p.2 p.1}
  have hprod_eq : factoryMeasure l D J₀ Lrate r {w | ¬ P w.2.2 w.2.1} = (μ₂.prod μ₃) S := by
    have hset : {w : FactorySpace D J₀ | ¬ P w.2.2 w.2.1} = Set.univ ×ˢ S := by ext w; simp [S]
    rw [hset]
    change (μ₁.prod (μ₂.prod μ₃)) (Set.univ ×ˢ S) = (μ₂.prod μ₃) S
    rw [Measure.prod_prod, measure_univ, one_mul]
  rw [hprod_eq]
  have hS_union : S = ⋃ perm : Equiv.Perm (Fin D),
      {U₀ | ¬ P perm U₀} ×ˢ ({perm} : Set (Equiv.Perm (Fin D))) := by
    ext ⟨U₀, perm⟩; simp [S]
  have hle_sum : (μ₂.prod μ₃) S ≤ ∑ perm : Equiv.Perm (Fin D),
      μ₂ {U₀ | ¬ P perm U₀} * μ₃ {perm} := by
    rw [hS_union]
    refine (measure_iUnion_fintype_le (μ₂.prod μ₃) _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun perm _ => Measure.prod_prod _ _
  have hfin : (∑ perm : Equiv.Perm (Fin D), μ₂ {U₀ | ¬ P perm U₀} * μ₃ {perm}) ≠ ⊤ :=
    ne_of_lt (ENNReal.sum_lt_top.mpr fun perm _ =>
      ENNReal.mul_lt_top (measure_lt_top μ₂ _) (measure_lt_top μ₃ _))
  have htoReal := ENNReal.toReal_mono hfin hle_sum
  rw [ENNReal.toReal_sum fun perm _ =>
    (ENNReal.mul_lt_top (measure_lt_top μ₂ _) (measure_lt_top μ₃ _)).ne] at htoReal
  refine htoReal.trans ?_
  calc ∑ perm : Equiv.Perm (Fin D), (μ₂ {U₀ | ¬ P perm U₀} * μ₃ {perm}).toReal
      ≤ ∑ perm : Equiv.Perm (Fin D), pBad * (μ₃ {perm}).toReal := by
        refine Finset.sum_le_sum fun perm _ => ?_
        rw [ENNReal.toReal_mul]
        exact mul_le_mul_of_nonneg_right (hP perm) ENNReal.toReal_nonneg
    _ = pBad * ∑ perm : Equiv.Perm (Fin D), (μ₃ {perm}).toReal := (Finset.mul_sum _ _ _).symm
    _ = pBad * (μ₃ Set.univ).toReal := by
        congr 1
        rw [← ENNReal.toReal_sum fun perm _ => (measure_lt_top μ₃ _).ne]
        congr 1
        have huniv : (Set.univ : Set (Equiv.Perm (Fin D))) = ⋃ perm : Equiv.Perm (Fin D), {perm} := by
          ext x; simp
        rw [huniv, measure_iUnion (fun a b hab => Set.disjoint_singleton.mpr hab)
          (fun _ => measurableSet_singleton _), tsum_fintype]
    _ = pBad := by rw [measure_univ, ENNReal.toReal_one, mul_one]

/-- Sample-to-geodesic Schur norm difference on `pureCellConcEvent`:
bounds `‖schurMulCLM (measA_raw - modelAMat)‖` and `‖schurMulCLM (measGamma_raw - modelGammaMat)‖`
uniformly over all `h` and `ξ`. -/
theorem meas_raw_sub_model_schur_le (published : MeckesMeckesCor17) {lam : ℝ} (hl : 0 < lam)
    {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (hn₀ : 0 < D / J₀)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)} (hQ₀ : Q₀.IsHermitian)
    {M nStar t C_dress : ℝ} (hM : 0 < M) (hQnorm : ‖Q₀‖ ≤ M) (hnStar : 0 < nStar) (ht : 0 ≤ t)
    (hCdress : 0 ≤ C_dress)
    (hsize : ∀ u : Fin J₀ × Fin J, nStar ≤ Joint.size (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    (hpure : pureCellConcEvent hJ₀ hJ hJ₀D perm Q₀ t U₀)
    {s h : ℕ} {ξ : HeadIdx4 h → ℂ} (hξ : IsHermCyclic h ξ)
    (hdress_pt : ∀ u w t' v : Fin J₀ × Fin J, ‖cellDressedTensor hl hJ ξ u w t' v‖ ≤ C_dress * hsNorm s ξ) :
    let sl := jointSlot D J₀ J hJ₀ hJ perm
    let nCell : Fin J₀ × Fin J → ℝ := fun u => Joint.size (FibreOf sl u)
    let m := coarseMoment hJ₀D Q₀
    let Y_mat := conjugateSample hJ₀D perm U₀ Q₀
    let Y_blk := asBlocks sl Y_mat
    let Z_Y := asBlocks sl (chartTangent hl hJ₀ hJ perm ξ Y_mat)
    let K : ℝ := (Fintype.card (Fin J₀ × Fin J) : ℝ)
    let δ4 : ℝ := t + wordErrBound J₀ M 4 / ((D / J₀ : ℕ) : ℝ) ^ 2
    let δ6 : ℝ := t + wordErrBound J₀ M 6 / ((D / J₀ : ℕ) : ℝ) ^ 2
    ‖schurMulCLM (E := FibreOf sl) (fun u v =>
        measA (FibreOf sl) (D : ℝ) Y_blk Z_Y u v - modelAMat hl (D := D) hJ nCell m ξ u v)‖ ≤
      4 * C_dress * K ^ 4 * ((D : ℝ) / nStar) ^ 2 * δ4 * hsNorm s ξ ∧
    ‖schurMulCLM (E := FibreOf sl) (fun u v =>
        ((measGamma (FibreOf sl) (D : ℝ) Z_Y Z_Y u v : ℝ) : ℂ) -
        modelGammaMat hl (D := D) hJ nCell m ξ u v)‖ ≤
      16 * C_dress ^ 2 * K ^ 6 * ((D : ℝ) / nStar) ^ 2 * δ6 * hsNorm s ξ ^ 2 := by
  intro sl nCell m Y_mat Y_blk Z_Y K δ4 δ6
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hhs_nn : 0 ≤ hsNorm s ξ := Real.sqrt_nonneg _
  have hδ4_nn : 0 ≤ δ4 := add_nonneg ht (div_nonneg (wordErrBound_nonneg J₀ hM.le 4) (sq_nonneg _))
  have hδ6_nn : 0 ≤ δ6 := add_nonneg ht (div_nonneg (wordErrBound_nonneg J₀ hM.le 6) (sq_nonneg _))
  have hp_inv_le : ∀ u v : Fin J₀ × Fin J,
      0 < nCell u / (D : ℝ) → 0 < nCell v / (D : ℝ) →
      ‖(((nCell u / (D : ℝ) * (nCell v / (D : ℝ)) : ℝ) : ℂ))⁻¹‖ ≤ ((D : ℝ) / nStar) ^ 2 := fun u v hpu hpv => by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (mul_pos hpu hpv).le]
    have hu : nStar / (D : ℝ) ≤ nCell u / (D : ℝ) := div_le_div_of_nonneg_right (hsize u) hDpos.le
    have hv : nStar / (D : ℝ) ≤ nCell v / (D : ℝ) := div_le_div_of_nonneg_right (hsize v) hDpos.le
    have hprod : (nStar / (D : ℝ)) ^ 2 ≤ nCell u / (D : ℝ) * (nCell v / (D : ℝ)) := by
      rw [sq]; exact mul_le_mul hu hv (div_pos hnStar hDpos).le hpu.le
    calc (nCell u / (D : ℝ) * (nCell v / (D : ℝ)))⁻¹
        ≤ ((nStar / (D : ℝ)) ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos (div_pos hnStar hDpos)) hprod
      _ = ((D : ℝ) / nStar) ^ 2 := by rw [← inv_pow, inv_div]
  have hword_diff4 : ∀ u w t' v : Fin J₀ × Fin J,
      ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t', .joint v] U₀ -
        geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t', .joint v]‖ ≤ δ4 := fun u w t' v => by
    let wf : Fin 4 → Fin J₀ × Fin J := ![u, w, t', v]
    have hwl : List.ofFn (fun r => WordFactor.joint (wf r)) = [.joint u, .joint w, .joint t', .joint v] := by
      simp [List.ofFn_succ, wf]
    have hc := (hpure.1 wf).le
    rw [hwl] at hc
    have hm := wordTrace_mean_sub_geodesic_le published hD hJ₀ hJ hn₀ hJ₀D hJD perm hM hQnorm
      [.joint u, .joint w, .joint t', .joint v]
    have hlen4 : ([WordFactor.joint u, .joint w, .joint t', .joint v] : List (WordFactor J₀ J)).length = 4 := rfl
    rw [hlen4] at hm
    calc ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t', .joint v] U₀ -
            geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t', .joint v]‖
        = ‖(wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t', .joint v] U₀ -
              ∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t', .joint v] x ∂coarseHaarMeasure D J₀) +
            ((∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t', .joint v] x ∂coarseHaarMeasure D J₀) -
              geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t', .joint v])‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ δ4 := add_le_add hc hm
  have hword_diff6 : ∀ u w t1 v t2 w2 : Fin J₀ × Fin J,
      ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t1, .joint v, .joint t2, .joint w2] U₀ -
        geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t1, .joint v, .joint t2, .joint w2]‖ ≤ δ6 :=
    fun u w t1 v t2 w2 => by
      let wf : Fin 6 → Fin J₀ × Fin J := ![u, w, t1, v, t2, w2]
      have hwl : List.ofFn (fun r => WordFactor.joint (wf r)) =
          [.joint u, .joint w, .joint t1, .joint v, .joint t2, .joint w2] := by
        simp [List.ofFn_succ, wf]
      have hc := (hpure.2 wf).le
      rw [hwl] at hc
      have hm := wordTrace_mean_sub_geodesic_le published hD hJ₀ hJ hn₀ hJ₀D hJD perm hM hQnorm
        [.joint u, .joint w, .joint t1, .joint v, .joint t2, .joint w2]
      have hlen6 : ([WordFactor.joint u, .joint w, .joint t1, .joint v, .joint t2, .joint w2] :
          List (WordFactor J₀ J)).length = 6 := rfl
      rw [hlen6] at hm
      calc ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t1, .joint v, .joint t2, .joint w2] U₀ -
              geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t1, .joint v, .joint t2, .joint w2]‖
          = ‖(wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t1, .joint v, .joint t2, .joint w2] U₀ -
                ∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t1, .joint v, .joint t2, .joint w2] x ∂coarseHaarMeasure D J₀) +
              ((∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t1, .joint v, .joint t2, .joint w2] x ∂coarseHaarMeasure D J₀) -
                geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t1, .joint v, .joint t2, .joint w2])‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
        _ ≤ δ6 := add_le_add hc hm
  constructor
  · -- `k = 4`
    have hentry : ∀ u v : Fin J₀ × Fin J,
        ‖measA (FibreOf sl) (D : ℝ) Y_blk Z_Y u v - modelAMat hl (D := D) hJ nCell m ξ u v‖ ≤
          4 * C_dress * K ^ 2 * ((D : ℝ) / nStar) ^ 2 * δ4 * hsNorm s ξ := fun u v => by
      rw [measA_raw_eq_wordTrace_sum hl hD hJ₀ hJ hJ₀D perm hQ₀ U₀ hξ u v]
      unfold modelAMat
      by_cases hcond : u ≠ v ∧ 0 < nCell u / (D : ℝ) ∧ 0 < nCell v / (D : ℝ)
      · rw [if_pos hcond, if_pos hcond, ← mul_sub, norm_mul, norm_mul,
          show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
        have hsum_le : ‖(∑ w : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J,
              cellDressedTensor hl hJ ξ u w t' v *
                wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t', .joint v] U₀) -
            (∑ w : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J,
              cellDressedTensor hl hJ ξ u w t' v *
                geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t', .joint v])‖ ≤
            K ^ 2 * (C_dress * hsNorm s ξ * δ4) := by
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans ?_
          calc ∑ w : Fin J₀ × Fin J, ‖(∑ t' : Fin J₀ × Fin J, _) - (∑ t' : Fin J₀ × Fin J, _)‖
              ≤ ∑ _w : Fin J₀ × Fin J, ∑ _t' : Fin J₀ × Fin J, (C_dress * hsNorm s ξ * δ4) := by
                refine Finset.sum_le_sum fun w _ => ?_
                rw [← Finset.sum_sub_distrib]
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t' _ => ?_)
                rw [← mul_sub, norm_mul]
                exact mul_le_mul (hdress_pt u w t' v) (hword_diff4 u w t' v) (norm_nonneg _) (by positivity)
            _ = K ^ 2 * (C_dress * hsNorm s ξ * δ4) := by simp [K, sq]; ring
        calc 4 * ‖(((nCell u / (D : ℝ) * (nCell v / (D : ℝ)) : ℝ) : ℂ))⁻¹‖ * ‖_‖
            ≤ 4 * ((D : ℝ) / nStar) ^ 2 * (K ^ 2 * (C_dress * hsNorm s ξ * δ4)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hp_inv_le u v hcond.2.1 hcond.2.2) (by norm_num))
                hsum_le (norm_nonneg _) (by positivity)
          _ = 4 * C_dress * K ^ 2 * ((D : ℝ) / nStar) ^ 2 * δ4 * hsNorm s ξ := by ring
      · rw [if_neg hcond, if_neg hcond, _root_.sub_self, norm_zero]; positivity
    refine (schurMulCLM_entry_le (E := FibreOf sl) _ (by positivity) hentry).trans_eq ?_
    dsimp only [K]; ring
  · -- `k = 6`
    have hentry : ∀ u v : Fin J₀ × Fin J,
        ‖((measGamma (FibreOf sl) (D : ℝ) Z_Y Z_Y u v : ℝ) : ℂ) -
          modelGammaMat hl (D := D) hJ nCell m ξ u v‖ ≤
          16 * C_dress ^ 2 * K ^ 4 * ((D : ℝ) / nStar) ^ 2 * δ6 * hsNorm s ξ ^ 2 := fun u v => by
      rw [measGamma_raw_eq_wordTrace_sum hl hD hJ₀ hJ hJ₀D perm hQ₀ U₀ hξ u v]
      unfold modelGammaMat
      by_cases hcond : u ≠ v ∧ 0 < nCell u / (D : ℝ) ∧ 0 < nCell v / (D : ℝ)
      · rw [if_pos hcond, if_pos hcond, ← mul_sub, norm_mul, norm_mul,
          show ‖(16 : ℂ)‖ = (16 : ℝ) by norm_num]
        have hsum_le : ‖(∑ w, ∑ t1, ∑ t2, ∑ w2,
              star (cellDressedTensor hl hJ ξ u w2 t2 v) * cellDressedTensor hl hJ ξ u w t1 v *
                wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t1, .joint v, .joint t2, .joint w2] U₀) -
            (∑ w, ∑ t1, ∑ t2, ∑ w2,
              star (cellDressedTensor hl hJ ξ u w2 t2 v) * cellDressedTensor hl hJ ξ u w t1 v *
                geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t1, .joint v, .joint t2, .joint w2])‖ ≤
            K ^ 4 * ((C_dress * hsNorm s ξ) ^ 2 * δ6) := by
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans ?_
          calc ∑ w : Fin J₀ × Fin J, _
              ≤ ∑ _w : Fin J₀ × Fin J, ∑ _t1 : Fin J₀ × Fin J, ∑ _t2 : Fin J₀ × Fin J, ∑ _w2 : Fin J₀ × Fin J,
                  ((C_dress * hsNorm s ξ) ^ 2 * δ6) := by
                refine Finset.sum_le_sum fun w _ => ?_
                rw [← Finset.sum_sub_distrib]
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t1 _ => ?_)
                rw [← Finset.sum_sub_distrib]
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t2 _ => ?_)
                rw [← Finset.sum_sub_distrib]
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w2 _ => ?_)
                rw [← mul_sub, norm_mul, norm_mul, norm_star]
                refine mul_le_mul ?_ (hword_diff6 u w t1 v t2 w2) (norm_nonneg _) (by positivity)
                rw [sq]
                exact mul_le_mul (hdress_pt u w2 t2 v) (hdress_pt u w t1 v) (norm_nonneg _) (by positivity)
            _ = K ^ 4 * ((C_dress * hsNorm s ξ) ^ 2 * δ6) := by simp [K]; ring
        calc 16 * ‖(((nCell u / (D : ℝ) * (nCell v / (D : ℝ)) : ℝ) : ℂ))⁻¹‖ * ‖_‖
            ≤ 16 * ((D : ℝ) / nStar) ^ 2 * (K ^ 4 * ((C_dress * hsNorm s ξ) ^ 2 * δ6)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hp_inv_le u v hcond.2.1 hcond.2.2) (by norm_num))
                hsum_le (norm_nonneg _) (by positivity)
          _ = 16 * C_dress ^ 2 * K ^ 4 * ((D : ℝ) / nStar) ^ 2 * δ6 * hsNorm s ξ ^ 2 := by ring
      · rw [if_neg hcond, if_neg hcond, _root_.sub_self, norm_zero]; positivity
    refine (schurMulCLM_entry_le (E := FibreOf sl) _ (by positivity) hentry).trans_eq ?_
    dsimp only [K]; ring

/-- Helper: extract the `r ∈ [1, 6]` cumulant discrepancy bound from `coarseArrayDiscrepancy < 1`. -/
theorem normCumulant_disc_le_of_coarseArrayDiscrepancy {J₀ : ℕ} {m₁ m₂ : List (Fin J₀) → ℂ}
    (h : coarseArrayDiscrepancy J₀ m₁ m₂ ≤ 1) :
    ∀ r ∈ Finset.Icc 1 6, projEntryNorm (fun αs : Fin r → Fin J₀ =>
      normCumulantArray J₀ m₁ r αs - normCumulantArray J₀ m₂ r αs) ≤ 1 := by
  intro r hr
  have hr12 : r ∈ Finset.Icc 1 coarseCensusMaxDeg := by
    rw [Finset.mem_Icc] at hr ⊢; unfold coarseCensusMaxDeg; omega
  have hle_sum :
      (projEntryNorm (fun αs : Fin r → Fin J₀ => normMomentArray J₀ m₁ r αs - normMomentArray J₀ m₂ r αs) +
       projEntryNorm (fun αs : Fin r → Fin J₀ => normCumulantArray J₀ m₁ r αs - normCumulantArray J₀ m₂ r αs) +
       ((allRootedCacti r).map fun T =>
          projEntryNorm (fun αs : Fin r → Fin J₀ => cactusArrayVal J₀ m₁ T αs - cactusArrayVal J₀ m₂ T αs)).sum) ≤
      coarseArrayDiscrepancy J₀ m₁ m₂ := by
    unfold coarseArrayDiscrepancy
    exact Finset.single_le_sum
      (f := fun k =>
        projEntryNorm (fun αs : Fin k → Fin J₀ => normMomentArray J₀ m₁ k αs - normMomentArray J₀ m₂ k αs) +
        projEntryNorm (fun αs : Fin k → Fin J₀ => normCumulantArray J₀ m₁ k αs - normCumulantArray J₀ m₂ k αs) +
        ((allRootedCacti k).map fun T =>
          projEntryNorm (fun αs : Fin k → Fin J₀ => cactusArrayVal J₀ m₁ T αs - cactusArrayVal J₀ m₂ T αs)).sum)
      (fun k _ => add_nonneg (add_nonneg (projEntryNorm_nonneg _) (projEntryNorm_nonneg _))
        (List.sum_nonneg fun x hx => by obtain ⟨T, _, rfl⟩ := List.mem_map.mp hx; exact projEntryNorm_nonneg _)) hr12
  have h1 := projEntryNorm_nonneg (fun αs : Fin r → Fin J₀ => normMomentArray J₀ m₁ r αs - normMomentArray J₀ m₂ r αs)
  have h3 : 0 ≤ ((allRootedCacti r).map fun T =>
      projEntryNorm (fun αs : Fin r → Fin J₀ => cactusArrayVal J₀ m₁ T αs - cactusArrayVal J₀ m₂ T αs)).sum :=
    List.sum_nonneg fun x hx => by obtain ⟨T, _, rfl⟩ := List.mem_map.mp hx; exact projEntryNorm_nonneg _
  linarith

/-- Helper: `coarseMoment` is invariant under `reindexDim`. -/
private theorem coarseMoment_reindexDim {D₁ D₂ J₀ : ℕ} (h : D₁ = D₂) (h1 : J₀ ∣ D₁) (h2 : J₀ ∣ D₂)
    (Q : CMatrix (Fin D₁) (Fin D₁)) (αs : List (Fin J₀)) :
    coarseMoment h2 (reindexDim h Q) αs = coarseMoment h1 Q αs := by
  subst h; rfl

/-- **Terminal M4B.3 §4.3 Admission Probability Theorem (Selected Stage):**
There exist head-independent constants `A_star, G_star > 0` depending ONLY on `(lam, s)`
(independent of `D, J₀, J, hSeq, c, L`) such that for EVERY head schedule `hSeq : ℕ → ℕ` and
EVERY `r : ℕ`, the combined complement `(goodAdmitted ∩ chartEventE)^c` decays superpolynomially
on the literal physical product measure `selectedFactoryMeasure`. -/
theorem selected_goodAdmitted_and_chartEventE_compl_superpoly
    {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s) :
    ∃ A_star G_star : ℝ, 0 < A_star ∧ 0 < G_star ∧
      ∀ (published : MeckesMeckesCor17) {c : ℝ} (_hc : 0 < c)
        (L : ComplexLaboratory lam) (hSeq : ℕ → ℕ) (r : ℕ),
        Tendsto (fun i =>
          (((2 ^ L.N i : ℕ) : ℝ) ^ r) *
            (selectedFactoryMeasure hl L i
              {w | ¬ (goodAdmitted
                  (Nat.two_pow_pos (selectedStage hl L i))
                  (slotsAt_pos (c := c) (D := 2 ^ L.N i) (Nat.two_pow_pos (selectedStage hl L i)))
                  (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                  (factoryMeanCount lam (c := c) (selectedB hl L) (selectedTau L) L.N (selectedStage hl L) i)
                  w.2.2 w.2.1 (selectedQ0 hl c L i) ∧
                chartEventE hl
                  (Nat.two_pow_pos (selectedStage hl L i))
                  (slotsAt_pos (c := c) (D := 2 ^ L.N i) (Nat.two_pow_pos (selectedStage hl L i)))
                  (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                  (factoryMeanCount lam (c := c) (selectedB hl L) (selectedTau L) L.N (selectedStage hl L) i)
                  (selectedQ0 hl c L i) s (hSeq i) A_star G_star w.2.2 w.2.1)}).toReal)
          atTop (𝓝 0) := by
  obtain ⟨A_model, G_model, hA_pos, hG_pos, hmodel⟩ := modelA_and_modelGamma_schur_le hl hs
  obtain ⟨C_dress, hCdress, hdress⟩ := cellDressedTensor_hasRank1Approx hl hs
  obtain ⟨C_Z, hCZ_pos, hCZ⟩ := chartTangent_head_uniform_opNorm_bounds hl hs
  refine ⟨A_model + 1, G_model + 1, by positivity, by positivity, ?_⟩
  intro published c hc L hSeq r
  let Mbar := selectedMbar lam
  have hMbar_ge1 : 1 ≤ Mbar := selectedMbar_ge_one lam
  have hMbar_pos : 0 < Mbar := lt_of_lt_of_le zero_lt_one hMbar_ge1
  have hD_top : Tendsto (fun i => (2 ^ L.N i : ℕ)) atTop atTop := by
    simpa [Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hD_top
  -- Polynomial upper bounds for `wordErrBound J₀ Mbar 4` and `wordErrBound J₀ Mbar 6`
  obtain ⟨Cw4, Pw4, hCw4_nn, hCw4⟩ := wordErrBound_le_poly Mbar hMbar_ge1 4
  obtain ⟨Cw6, Pw6, hCw6_nn, hCw6⟩ := wordErrBound_le_poly Mbar hMbar_ge1 6
  let C_calA : ℝ := 4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3)
  let C_calG : ℝ := 6 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3)
  let C_modA : ℝ := 4 * C_dress
  let C_modG : ℝ := 16 * C_dress ^ 2
  -- Occupancy lower constant `c₀ = 1 - exp(-mehlerLowerConst lam) > 0`
  let c₀ : ℝ := 1 - Real.exp (-mehlerLowerConst lam)
  have hc₀ : 0 < c₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mehlerLowerConst_pos hl)))
  have hk_log : ∀ᶠ i in atTop,
      (1 : ℝ) ≤ ((2 ^ selectedStage hl L i : ℕ) : ℝ) ∧
      ((2 ^ selectedStage hl L i : ℕ) : ℝ) ≤ Real.log (2 ^ L.N i) := by
    filter_upwards [selectedStage_admitted_eventually hl L] with i hadm
    refine ⟨by exact_mod_cast Nat.succ_le_of_lt (Nat.two_pow_pos _), ?_⟩
    simpa [Quenched.dimension] using hadm.choose_spec.1
  have hdvd := dyadic_stages_dvd hc (d := L.N) (k := selectedStage hl L) hD_top hk_log
  -- Key eventual asymptotic bounds in `D = 2^(L.N i)`
  have hD_log_1_64 : ∀ᶠ i in atTop,
      Real.log (((2 ^ L.N i : ℕ) : ℝ)) ≤ (((2 ^ L.N i : ℕ) : ℝ)) ^ (1 / 4 : ℝ) ∧
      Real.log (Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp (Real.exp 2))) ≤ (((2 ^ L.N i : ℕ) : ℝ)) ^ (1 / 64 : ℝ) ∧
      (Fintype.card (Fin (2 ^ selectedStage hl L i) × Fin (slotsAt c (2 ^ L.N i) (2 ^ selectedStage hl L i))) : ℝ) ≤
        (((2 ^ L.N i : ℕ) : ℝ)) ^ (1 / 64 : ℝ) := by
    have h1 : ∀ᶠ i in atTop, ‖Real.log (((2 ^ L.N i : ℕ) : ℝ))‖ ≤ 1 * ‖(((2 ^ L.N i : ℕ) : ℝ)) ^ (1 / 4 : ℝ)‖ :=
      hDr_top.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound (by norm_num : (0 : ℝ) < 1))
    have h2 : ∀ᶠ D : ℝ in atTop,
        Real.log (Real.log (D + Real.exp (Real.exp 2))) ≤ D ^ (1 / 64 : ℝ) := by
      have hlog : Tendsto (fun D : ℝ => Real.log (D + Real.exp (Real.exp 2)) / D ^ (1 / 64 : ℝ)) atTop (𝓝 0) := by
        have hcomp := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 64)).tendsto_div_nhds_zero.comp
          (tendsto_id.atTop_add (tendsto_const_nhds (x := Real.exp (Real.exp 2))))
        have hrat : Tendsto (fun D : ℝ => ((D + Real.exp (Real.exp 2)) / D) ^ (1 / 64 : ℝ)) atTop (𝓝 1) := by
          have h1' : Tendsto (fun D : ℝ => 1 + Real.exp (Real.exp 2) / D) atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
          rw [add_zero] at h1'
          have h2' : Tendsto (fun D : ℝ => (D + Real.exp (Real.exp 2)) / D) atTop (𝓝 1) :=
            h1'.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD; field_simp [hD.ne'])
          simpa using (Real.continuousAt_rpow_const (1 : ℝ) (1 / 64 : ℝ) (Or.inl one_ne_zero)).tendsto.comp h2'
        have hmul := hcomp.mul hrat
        rw [zero_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
        dsimp only [Function.comp_apply, id_eq]
        have hpos : 0 < D + Real.exp (Real.exp 2) := by positivity
        rw [Real.div_rpow hpos.le hD.le]
        field_simp [(Real.rpow_pos_of_pos hpos _).ne', (Real.rpow_pos_of_pos hD _).ne']
      filter_upwards [hlog.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
        eventually_gt_atTop (1 : ℝ)] with D hD1 hDgt
      have hpos : 0 < D + Real.exp (Real.exp 2) := by positivity
      have hlt : Real.log (D + Real.exp (Real.exp 2)) < D ^ (1 / 64 : ℝ) :=
        (div_lt_one (Real.rpow_pos_of_pos (by linarith) _)).mp hD1
      exact (Real.log_le_self (Real.log_nonneg (by linarith [Real.exp_pos (Real.exp 2), Real.add_one_le_exp (Real.exp 2)]))).trans hlt.le
    have hK_bd : ∀ᶠ i in atTop,
        (Fintype.card (Fin (2 ^ selectedStage hl L i) × Fin (slotsAt c (2 ^ L.N i) (2 ^ selectedStage hl L i))) : ℝ) ≤
          (((2 ^ L.N i : ℕ) : ℝ)) ^ (1 / 64 : ℝ) := by
      have hll_top : Tendsto (fun i => Real.log (Real.log (((2 ^ L.N i : ℕ) : ℝ)))) atTop atTop :=
        Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hDr_top)
      have hll_div : Tendsto (fun i => Real.log (Real.log (((2 ^ L.N i : ℕ) : ℝ))) / Real.log (((2 ^ L.N i : ℕ) : ℝ)))
          atTop (𝓝 0) := by
        have haux : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
          (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr'
            (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _; rw [Real.rpow_one])
        exact haux.comp (Real.tendsto_log_atTop.comp hDr_top)
      filter_upwards [hk_log, hDr_top.eventually (eventually_ge_atTop (Real.exp (Real.exp 2))),
        hll_top.eventually (eventually_ge_atTop (max 1 (12 * 128 * c))),
        hll_div.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 512)),
        (Real.tendsto_log_atTop.comp hDr_top).eventually (eventually_ge_atTop (512 * (c + 1)))]
        with i hki hDbig hll_ge hll_small hlog_big
      let D : ℝ := ((2 ^ L.N i : ℕ) : ℝ)
      let J₀ : ℕ := 2 ^ selectedStage hl L i
      let J : ℕ := slotsAt c (2 ^ L.N i) J₀
      have hD_gt1 : 1 < D := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (Real.exp 2), Real.exp_pos 2]) hDbig
      have hD_pos : 0 < D := lt_trans zero_lt_one hD_gt1
      have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
      have hy_ge1 : 1 ≤ Real.log (Real.log D) := (le_max_left _ _).trans hll_ge
      have hy_pos : 0 < Real.log (Real.log D) := lt_of_lt_of_le zero_lt_one hy_ge1
      have hy_gec : 12 * 128 * c ≤ Real.log (Real.log D) := (le_max_right _ _).trans hll_ge
      have hcard_eq : (Fintype.card (Fin J₀ × Fin J) : ℝ) = (J₀ : ℝ) * (J : ℝ) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
      rw [hcard_eq]
      have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (slotsAt_pos (Nat.two_pow_pos _))
      have hJ0_pos : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos _)
      rw [Real.rpow_def_of_pos hD_pos]
      refine (Real.exp_log (mul_pos hJ0_pos hJ_pos)).symm.trans_le (Real.exp_le_exp.mpr ?_)
      have hD_cast : (2 : ℝ) ^ L.N i = D := by dsimp only [D]; push_cast; rfl
      have hJ_eq : (J : ℝ) = (J₀ : ℝ) * (2 : ℝ) ^ ⌈c * (⌈12 * Real.log D / Real.log (Real.log D)⌉₊ : ℝ) / Real.log 2⌉₊ := by
        dsimp only [J, slotsAt]; push_cast; rw [hD_cast]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hJ_eq, Real.log_mul hJ0_pos.ne' (by positivity), Real.log_mul hJ0_pos.ne' (by positivity), Real.log_pow]
      have hlogJ0 : Real.log (J₀ : ℝ) ≤ Real.log (Real.log D) :=
        Real.log_le_log hJ0_pos (by simpa [J₀, hD_cast] using hki.2)
      have hceil1 : (⌈12 * Real.log D / Real.log (Real.log D)⌉₊ : ℝ) ≤ 12 * Real.log D / Real.log (Real.log D) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hceil2 : (⌈c * (⌈12 * Real.log D / Real.log (Real.log D)⌉₊ : ℝ) / Real.log 2⌉₊ : ℝ) * Real.log 2 ≤
          c * (⌈12 * Real.log D / Real.log (Real.log D)⌉₊ : ℝ) + 1 := by
        have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ c * (⌈12 * Real.log D / Real.log (Real.log D)⌉₊ : ℝ) / Real.log 2)).le hlog2_pos.le
        rw [add_mul, div_mul_cancel₀ _ hlog2_pos.ne', one_mul] at h
        linarith
      have hc_term : c * (12 * Real.log D / Real.log (Real.log D)) ≤ Real.log D / 128 := by
        rw [← mul_div_assoc, div_le_iff₀ hy_pos]
        nlinarith [mul_le_mul_of_nonneg_right hy_gec hlogD_pos.le]
      have hll_term : Real.log (Real.log D) ≤ Real.log D / 512 := by
        exact ((div_lt_iff₀ hlogD_pos).mp hll_small).le.trans_eq (by ring)
      have hconst_term : c + 1 ≤ Real.log D / 512 := by
        dsimp only [Function.comp_apply] at hlog_big
        change 512 * (c + 1) ≤ Real.log D at hlog_big
        linarith
      have hc_ceil : c * (⌈12 * Real.log D / Real.log (Real.log D)⌉₊ : ℝ) ≤ Real.log D / 128 + c := by
        nlinarith [mul_le_mul_of_nonneg_left hceil1 hc.le]
      linarith
    filter_upwards [h1, hDr_top.eventually h2, hK_bd, hDr_top.eventually (eventually_ge_atTop 2)] with i h1i h2i hKi hD2
    refine ⟨?_, h2i, hKi⟩
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at h1i
    exact h1i
  -- Eventually `goodAdmitted ∧ pureCellConcEvent(D^{-3/8}) → chartEventE(hSeq i, A_model+1, G_model+1)`!
  have himp_ev : ∀ᶠ i in atTop,
      ∀ (hdiv : 2 ^ selectedStage hl L i ∣ 2 ^ L.N i)
        (perm : Equiv.Perm (Fin (2 ^ L.N i)))
        (U₀ : Fin (2 ^ selectedStage hl L i) → Matrix.unitaryGroup (Fin (2 ^ L.N i / 2 ^ selectedStage hl L i)) ℂ),
        goodAdmitted (Nat.two_pow_pos (selectedStage hl L i))
          (slotsAt_pos (c := c) (D := 2 ^ L.N i) (Nat.two_pow_pos (selectedStage hl L i)))
          Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (factoryMeanCount lam (c := c) (selectedB hl L) (selectedTau L) L.N (selectedStage hl L) i)
          perm U₀ (selectedQ0 hl c L i) →
        pureCellConcEvent (Nat.two_pow_pos (selectedStage hl L i))
          (slotsAt_pos (c := c) (D := 2 ^ L.N i) (Nat.two_pow_pos (selectedStage hl L i)))
          hdiv perm (selectedQ0 hl c L i) ((((2 ^ L.N i : ℕ) : ℝ)) ^ (-(3 / 8 : ℝ))) U₀ →
        chartEventE hl (Nat.two_pow_pos (selectedStage hl L i))
          (slotsAt_pos (c := c) (D := 2 ^ L.N i) (Nat.two_pow_pos (selectedStage hl L i)))
          Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (factoryMeanCount lam (c := c) (selectedB hl L) (selectedTau L) L.N (selectedStage hl L) i)
          (selectedQ0 hl c L i) s (hSeq i) (A_model + 1) (G_model + 1) perm U₀ := by
    have hpow_calA : Tendsto (fun i => C_calA * (((2 ^ L.N i : ℕ) : ℝ)) ^ (-(10 / 64 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 10 / 64)).comp hDr_top).const_mul C_calA
    have hpow_calG : Tendsto (fun i => C_calG * (((2 ^ L.N i : ℕ) : ℝ)) ^ (-(10 / 64 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 10 / 64)).comp hDr_top).const_mul C_calG
    have hpow_modA : Tendsto (fun i => C_modA * (2 * (((2 ^ L.N i : ℕ) : ℝ)) ^ (-(14 / 64 : ℝ)))) atTop (𝓝 0) := by
      simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 14 / 64)).comp hDr_top).const_mul 2).const_mul C_modA
    have hpow_modG : Tendsto (fun i => C_modG * (2 * (((2 ^ L.N i : ℕ) : ℝ)) ^ (-(12 / 64 : ℝ)))) atTop (𝓝 0) := by
      simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 12 / 64)).comp hDr_top).const_mul 2).const_mul C_modG
    have hw4_small : ∀ᶠ i in atTop, Cw4 * (Real.log (((2 ^ L.N i : ℕ) : ℝ))) ^ Pw4 / (((2 ^ L.N i : ℕ) : ℝ)) ^ (3 / 2 : ℝ) ≤
        (((2 ^ L.N i : ℕ) : ℝ)) ^ (-(3 / 8 : ℝ)) := by
      have h0 : Tendsto (fun D : ℝ => Cw4 * (Real.log D) ^ Pw4 / D ^ (9 / 8 : ℝ)) atTop (𝓝 0) := by
        have hlim : Tendsto (fun D : ℝ => (Real.log D) ^ Pw4 / D ^ (9 / 8 : ℝ)) atTop (𝓝 0) := by
          by_cases hP0 : Pw4 = 0
          · subst hP0; simpa using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 8) |>.congr'
              (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD; rw [Real.rpow_neg hD.le, inv_eq_one_div])
          · have hlogp := (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / ((Pw4 : ℝ) + 1))).tendsto_div_nhds_zero
            have hpow := hlogp.pow Pw4
            rw [zero_pow hP0] at hpow
            have hinv : Tendsto (fun D : ℝ => D ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) :=
              tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)
            have hmul := hpow.mul hinv
            rw [mul_zero] at hmul
            refine squeeze_zero' (by
              filter_upwards [eventually_ge_atTop (1 : ℝ)] with D hD
              exact div_nonneg (pow_nonneg (Real.log_nonneg hD) _) (Real.rpow_nonneg (by linarith) _)) ?_ hmul
            filter_upwards [eventually_ge_atTop (1 : ℝ)] with D hD
            have hDpos : 0 < D := by linarith
            rw [div_pow, ← Real.rpow_natCast (D ^ _), ← Real.rpow_mul hDpos.le,
              div_mul_eq_mul_div, Real.rpow_neg hDpos.le, ← div_eq_mul_inv, div_div, ← Real.rpow_add hDpos]
            refine div_le_div_of_nonneg_left (pow_nonneg (Real.log_nonneg hD) _) (Real.rpow_pos_of_pos hDpos _) ?_
            refine Real.rpow_le_rpow_of_exponent_le hD ?_
            have hfrac : (1 : ℝ) / ((Pw4 : ℝ) + 1) * (Pw4 : ℝ) ≤ 1 := by
              rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
            linarith
        simpa [mul_div_assoc] using hlim.const_mul Cw4
      filter_upwards [(h0.comp hDr_top).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
        hDr_top.eventually (eventually_ge_atTop 2)] with i hi hD2
      have hDpos : (0 : ℝ) < ((2 ^ L.N i : ℕ) : ℝ) := by linarith
      have hsplit : (((2 ^ L.N i : ℕ) : ℝ)) ^ (3 / 2 : ℝ) =
          (((2 ^ L.N i : ℕ) : ℝ)) ^ (9 / 8 : ℝ) * (((2 ^ L.N i : ℕ) : ℝ)) ^ (3 / 8 : ℝ) := by
        rw [← Real.rpow_add hDpos]; norm_num
      rw [hsplit, ← div_div, Real.rpow_neg hDpos.le, ← one_div]
      exact div_le_div_of_nonneg_right hi.le (Real.rpow_pos_of_pos hDpos _).le
    have hw6_small : ∀ᶠ i in atTop, Cw6 * (Real.log (((2 ^ L.N i : ℕ) : ℝ))) ^ Pw6 / (((2 ^ L.N i : ℕ) : ℝ)) ^ (3 / 2 : ℝ) ≤
        (((2 ^ L.N i : ℕ) : ℝ)) ^ (-(3 / 8 : ℝ)) := by
      have h0 : Tendsto (fun D : ℝ => Cw6 * (Real.log D) ^ Pw6 / D ^ (9 / 8 : ℝ)) atTop (𝓝 0) := by
        have hlim : Tendsto (fun D : ℝ => (Real.log D) ^ Pw6 / D ^ (9 / 8 : ℝ)) atTop (𝓝 0) := by
          by_cases hP0 : Pw6 = 0
          · subst hP0; simpa using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 8) |>.congr'
              (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD; rw [Real.rpow_neg hD.le, inv_eq_one_div])
          · have hlogp := (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / ((Pw6 : ℝ) + 1))).tendsto_div_nhds_zero
            have hpow := hlogp.pow Pw6
            rw [zero_pow hP0] at hpow
            have hinv : Tendsto (fun D : ℝ => D ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) :=
              tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)
            have hmul := hpow.mul hinv
            rw [mul_zero] at hmul
            refine squeeze_zero' (by
              filter_upwards [eventually_ge_atTop (1 : ℝ)] with D hD
              exact div_nonneg (pow_nonneg (Real.log_nonneg hD) _) (Real.rpow_nonneg (by linarith) _)) ?_ hmul
            filter_upwards [eventually_ge_atTop (1 : ℝ)] with D hD
            have hDpos : 0 < D := by linarith
            rw [div_pow, ← Real.rpow_natCast (D ^ _), ← Real.rpow_mul hDpos.le,
              div_mul_eq_mul_div, Real.rpow_neg hDpos.le, ← div_eq_mul_inv, div_div, ← Real.rpow_add hDpos]
            refine div_le_div_of_nonneg_left (pow_nonneg (Real.log_nonneg hD) _) (Real.rpow_pos_of_pos hDpos _) ?_
            refine Real.rpow_le_rpow_of_exponent_le hD ?_
            have hfrac : (1 : ℝ) / ((Pw6 : ℝ) + 1) * (Pw6 : ℝ) ≤ 1 := by
              rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
            linarith
        simpa [mul_div_assoc] using hlim.const_mul Cw6
      filter_upwards [(h0.comp hDr_top).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
        hDr_top.eventually (eventually_ge_atTop 2)] with i hi hD2
      have hDpos : (0 : ℝ) < ((2 ^ L.N i : ℕ) : ℝ) := by linarith
      have hsplit : (((2 ^ L.N i : ℕ) : ℝ)) ^ (3 / 2 : ℝ) =
          (((2 ^ L.N i : ℕ) : ℝ)) ^ (9 / 8 : ℝ) * (((2 ^ L.N i : ℕ) : ℝ)) ^ (3 / 8 : ℝ) := by
        rw [← Real.rpow_add hDpos]; norm_num
      rw [hsplit, ← div_div, Real.rpow_neg hDpos.le, ← one_div]
      exact div_le_div_of_nonneg_right hi.le (Real.rpow_pos_of_pos hDpos _).le
    filter_upwards [selectedStage_admitted_eventually hl L,
      prefixReady_eventually hl hc L,
      hD_log_1_64, hk_log, hdvd,
      hDr_top.eventually (eventually_ge_atTop (max 256 ((4 / c₀) ^ (64 : ℕ)))),
      hpow_calA.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      hpow_calG.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      hpow_modA.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      hpow_modG.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      hw4_small, hw6_small]
      with i hadm hpr ⟨hlog4, hll64, hK64⟩ hki hdvdi hDbig hcalAi hcalGi hmodAi hmodGi hw4i hw6i
    intro hdiv perm U₀ hgood hpure
    let D : ℝ := ((2 ^ L.N i : ℕ) : ℝ)
    let J₀ : ℕ := 2 ^ selectedStage hl L i
    let J : ℕ := slotsAt c (2 ^ L.N i) J₀
    let hJ₀ : 0 < J₀ := Nat.two_pow_pos _
    let hJ : 0 < J := slotsAt_pos hJ₀
    let sl := jointSlot (2 ^ L.N i) J₀ J hJ₀ hJ perm
    let nStar : ℝ := D ^ (61 / 64 : ℝ)
    let K : ℝ := (Fintype.card (Fin J₀ × Fin J) : ℝ)
    have hDpos : 0 < D := by dsimp [D]; positivity
    have hDge256 : 256 ≤ D := le_trans (le_max_left _ _) hDbig
    have hD_nat : 0 < 2 ^ L.N i := Nat.two_pow_pos _
    have hnStar_pos : 0 < nStar := Real.rpow_pos_of_pos hDpos _
    have hK_le : K ≤ D ^ (1 / 64 : ℝ) := hK64
    have hK_pos : 0 < K := by
      dsimp only [K]
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
      exact mul_pos (Nat.cast_pos.mpr hJ₀) (Nat.cast_pos.mpr hJ)
    have hn0_real : ((2 ^ L.N i / J₀ : ℕ) : ℝ) = D / (J₀ : ℝ) := by
      rw [Nat.cast_div hdiv (by positivity)]
    have hJ0_le_log : (J₀ : ℝ) ≤ Real.log D := by
      simpa [D, J₀] using hki.2
    have hn0_ge : D ^ (3 / 4 : ℝ) ≤ ((2 ^ L.N i / J₀ : ℕ) : ℝ) := by
      rw [hn0_real]
      have hJ0_le : (J₀ : ℝ) ≤ D ^ (1 / 4 : ℝ) := hJ0_le_log.trans hlog4
      calc D ^ (3 / 4 : ℝ) = D / D ^ (1 / 4 : ℝ) := by
            rw [eq_div_iff (by positivity), ← Real.rpow_add hDpos]; norm_num
        _ ≤ D / (J₀ : ℝ) := div_le_div_of_nonneg_left hDpos.le (by positivity) hJ0_le
    have hn0_pos : 0 < 2 ^ L.N i / J₀ := by
      have : (1 : ℝ) ≤ ((2 ^ L.N i / J₀ : ℕ) : ℝ) :=
        (Real.one_le_rpow (by linarith) (by norm_num)).trans hn0_ge
      exact_mod_cast (lt_of_lt_of_le zero_lt_one this)
    -- Lower bound `n_u ≥ nStar = D^{61/64}` on `occAdmitted`
    have hsize : ∀ u : Fin J₀ × Fin J, nStar ≤ Joint.size (FibreOf sl u) := by
      intro ⟨α, a⟩
      have hb0 : 0 < selectedB hl L i := slowScheduleB_pos (selectedEpsilonTotal_pos hl L i) _
      have hb1 : selectedB hl L i ≤ 1 := slowScheduleB_le_one (selectedEpsilonTotal_pos hl L i) _
      have hτ0 : 0 < selectedTau L i := slowScheduleTau_pos _
      have hθ1 : selectedTau L i * selectedB hl L i ≤ 1 := by
        rw [selectedTau, selectedB, slowSchedule_tau_mul_b]
        exact slowScheduleTheta_le_one (selectedEpsilonTotal_pos hl L i) _
      have hθlo : (Real.log (Real.log (D + Real.exp (Real.exp 2))))⁻¹ ≤ selectedTau L i * selectedB hl L i := by
        rw [selectedTau, selectedB, slowSchedule_tau_mul_b]
        simpa [D, Quenched.dimension] using slowScheduleTheta_ge_inv_loglog
          (selectedEpsilonTotal hl L i) (Quenched.dim (L.N i))
      have hoh : factoryOccTol L.N i ≤ 1 / 2 := by
        unfold factoryOccTol
        have h1 : (2 : ℝ) ≤ D ^ (1 / 8 : ℝ) := by
          have h2 : (2 : ℝ) ^ (8 : ℕ) ≤ D := by norm_num; linarith
          have h3 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ)) h2 (by norm_num : (0 : ℝ) ≤ 1 / 8)
          rw [← Real.rpow_natCast (2 : ℝ) 8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h3
          norm_num at h3
          exact h3
        change D ^ (-(1 / 8 : ℝ)) ≤ 1 / 2
        rw [Real.rpow_neg hDpos.le]
        exact (inv_le_comm₀ (Real.rpow_pos_of_pos hDpos _) (by norm_num)).mpr (by norm_num; exact h1)
      have hhalf := physical_card_fibreOf_ge_half hl (selectedB hl L) (selectedTau L) L.N (selectedStage hl L) i
        hb0 hb1 hτ0 hθ1 hdiv hdvdi.2.2.1 hoh hgood.choose_spec.1 α a
      have hll_pos : 0 < Real.log (Real.log (D + Real.exp (Real.exp 2))) := by
        have h1 : Real.exp 2 < D + Real.exp (Real.exp 2) := by
          have := Real.add_one_le_exp (Real.exp 2)
          have := Real.exp_pos 2
          linarith
        have h2 : (2 : ℝ) < Real.log (D + Real.exp (Real.exp 2)) := by
          nth_rw 1 [← Real.log_exp 2]
          exact Real.log_lt_log (Real.exp_pos 2) h1
        exact Real.log_pos (by linarith)
      have hθ_ge : (D ^ (1 / 64 : ℝ))⁻¹ ≤ selectedTau L i * selectedB hl L i :=
        (inv_anti₀ hll_pos hll64).trans hθlo
      have hDb1 : 4 / c₀ ≤ D ^ (1 / 64 : ℝ) := by
        have h1 : (4 / c₀) ^ (64 : ℕ) ≤ D := le_trans (le_max_right _ _) hDbig
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 64)
        rw [← Real.rpow_natCast (4 / c₀) 64, ← Real.rpow_mul (by positivity)] at h2
        norm_num at h2; exact h2
      have hmul_c0 : 2 * nStar ≤ c₀ * (D ^ (1 / 64 : ℝ))⁻¹ * D / K := by
        have h4 : 2 * D ^ (61 / 64 : ℝ) ≤ (c₀ / 2) * D ^ (62 / 64 : ℝ) := by
          have h1 : 4 ≤ c₀ * D ^ (1 / 64 : ℝ) := by
            have := (div_le_iff₀ hc₀).mp hDb1; linarith
          have h2 : D ^ (62 / 64 : ℝ) = D ^ (61 / 64 : ℝ) * D ^ (1 / 64 : ℝ) := by
            rw [← Real.rpow_add hDpos]; norm_num
          rw [h2]; nlinarith [Real.rpow_nonneg hDpos.le (61 / 64 : ℝ)]
        have h5 : (c₀ / 2) * D ^ (62 / 64 : ℝ) ≤ c₀ * (D ^ (1 / 64 : ℝ))⁻¹ * D / K := by
          have hD62 : D ^ (62 / 64 : ℝ) = (D ^ (1 / 64 : ℝ))⁻¹ * D / D ^ (1 / 64 : ℝ) := by
            rw [eq_div_iff (by positivity), ← Real.rpow_add hDpos]; norm_num
            rw [eq_comm, inv_mul_eq_iff_eq_mul₀ (by positivity), ← Real.rpow_add hDpos]; norm_num
          rw [hD62]
          calc (c₀ / 2) * ((D ^ (1 / 64 : ℝ))⁻¹ * D / D ^ (1 / 64 : ℝ))
              ≤ c₀ * ((D ^ (1 / 64 : ℝ))⁻¹ * D / D ^ (1 / 64 : ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ ≤ c₀ * ((D ^ (1 / 64 : ℝ))⁻¹ * D / K) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hK_pos hK_le) hc₀.le
            _ = c₀ * (D ^ (1 / 64 : ℝ))⁻¹ * D / K := by ring
        dsimp only [nStar]; linarith
      have hK_eq : ((J₀ : ℕ) : ℝ) * (J : ℝ) = K := by
        dsimp [K, J₀, J]; rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
      have hfloor_ge : 2 * nStar ≤ c₀ * D * (selectedTau L i * selectedB hl L i) / K := by
        have h1 : c₀ * (D ^ (1 / 64 : ℝ))⁻¹ * D / K ≤ c₀ * D * (selectedTau L i * selectedB hl L i) / K := by
          apply div_le_div_of_nonneg_right _ hK_pos.le
          have := mul_le_mul_of_nonneg_left hθ_ge (mul_nonneg hc₀.le hDpos.le)
          linarith
        linarith
      rw [hK_eq] at hhalf
      change nStar ≤ (Fintype.card (FibreOf sl (α, a)) : ℝ)
      dsimp only [c₀, D, J₀, J] at hfloor_ge ⊢
      linarith
    -- Check `coarseArrayDiscrepancy ≤ 1` for `selectedQ0` on `prefixReady`
    have hdisc : ∀ r' ∈ Finset.Icc 1 6, projEntryNorm (fun αs : Fin r' → Fin J₀ =>
        normCumulantArray J₀ (coarseMoment hdiv (selectedQ0 hl c L i)) r' αs -
        normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r' αs) ≤ 1 := by
      refine normCumulant_disc_le_of_coarseArrayDiscrepancy ?_
      have hq_eq : selectedQ0 hl c L i =
          reindexDim (Quenched.dimension (L.N i)) (calRef hpr.2.1.choose (recRef lam (slot L.cfrozen.toFrozen i))) := by
        unfold selectedQ0; rw [dif_pos hpr]
      have hm_eq : coarseMoment hdiv (selectedQ0 hl c L i) =
          coarseMoment hpr.2.1.choose (calRef hpr.2.1.choose (recRef lam (slot L.cfrozen.toFrozen i))) := by
        funext αs
        rw [hq_eq]
        exact coarseMoment_reindexDim (Quenched.dimension (L.N i)) hpr.2.1.choose hdiv _ αs
      rw [hm_eq]
      have hlt := hpr.2.1.choose_spec.2.2.2.2.2
      have hpow_le : (2 : ℝ)⁻¹ ^ selectedStage hl L i ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      exact hlt.le.trans hpow_le
    -- Verify the quantitative bounds on calibration & sample-to-model errors
    have hD_div_nStar : D / nStar = D ^ (3 / 64 : ℝ) := by
      dsimp only [nStar]
      conv_lhs => arg 1; rw [← Real.rpow_one D]
      rw [← Real.rpow_sub hDpos]; norm_num
    have hcal_pow : K ^ 3 * (D / nStar) * factoryHaarTol L.N i ≤ D ^ (-(10 / 64 : ℝ)) := by
      rw [hD_div_nStar]; unfold factoryHaarTol; change K ^ 3 * D ^ (3 / 64 : ℝ) * D ^ (-(1 / 4 : ℝ)) ≤ _
      have hK3 : K ^ 3 ≤ D ^ (3 / 64 : ℝ) := by
        calc K ^ 3 ≤ (D ^ (1 / 64 : ℝ)) ^ 3 := pow_le_pow_left₀ hK_pos.le hK_le 3
          _ = D ^ (3 / 64 : ℝ) := by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hDpos.le]; norm_num
      calc K ^ 3 * D ^ (3 / 64 : ℝ) * D ^ (-(1 / 4 : ℝ))
          ≤ D ^ (3 / 64 : ℝ) * D ^ (3 / 64 : ℝ) * D ^ (-(1 / 4 : ℝ)) := by gcongr
        _ = D ^ (-(10 / 64 : ℝ)) := by
            rw [← Real.rpow_add hDpos, ← Real.rpow_add hDpos]; norm_num
    have hδ4_le : D ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 4 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 ≤
        2 * D ^ (-(3 / 8 : ℝ)) := by
      have hJ0_ge1 : 1 ≤ J₀ := Nat.succ_le_of_lt hJ₀
      have hw_le : wordErrBound J₀ Mbar 4 ≤ Cw4 * (Real.log D) ^ Pw4 := by
        refine (hCw4 J₀ hJ0_ge1).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ0_le_log Pw4) hCw4_nn
      have hn0_sq : D ^ (3 / 2 : ℝ) ≤ ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 := by
        calc D ^ (3 / 2 : ℝ) = (D ^ (3 / 4 : ℝ)) ^ 2 := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hDpos.le]; norm_num
          _ ≤ ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hn0_ge 2
      have hdiv_le : wordErrBound J₀ Mbar 4 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 ≤ D ^ (-(3 / 8 : ℝ)) := by
        calc wordErrBound J₀ Mbar 4 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2
            ≤ Cw4 * (Real.log D) ^ Pw4 / D ^ (3 / 2 : ℝ) :=
              div_le_div₀ (by positivity) hw_le (Real.rpow_pos_of_pos hDpos _) hn0_sq
          _ ≤ D ^ (-(3 / 8 : ℝ)) := hw4i
      linarith
    have hδ6_le : D ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 6 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 ≤
        2 * D ^ (-(3 / 8 : ℝ)) := by
      have hJ0_ge1 : 1 ≤ J₀ := Nat.succ_le_of_lt hJ₀
      have hw_le : wordErrBound J₀ Mbar 6 ≤ Cw6 * (Real.log D) ^ Pw6 := by
        refine (hCw6 J₀ hJ0_ge1).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ0_le_log Pw6) hCw6_nn
      have hn0_sq : D ^ (3 / 2 : ℝ) ≤ ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 := by
        calc D ^ (3 / 2 : ℝ) = (D ^ (3 / 4 : ℝ)) ^ 2 := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hDpos.le]; norm_num
          _ ≤ ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hn0_ge 2
      have hdiv_le : wordErrBound J₀ Mbar 6 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 ≤ D ^ (-(3 / 8 : ℝ)) := by
        calc wordErrBound J₀ Mbar 6 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2
            ≤ Cw6 * (Real.log D) ^ Pw6 / D ^ (3 / 2 : ℝ) :=
              div_le_div₀ (by positivity) hw_le (Real.rpow_pos_of_pos hDpos _) hn0_sq
          _ ≤ D ^ (-(3 / 8 : ℝ)) := hw6i
      linarith
    have hmod4_pow : K ^ 4 * (D / nStar) ^ 2 * (2 * D ^ (-(3 / 8 : ℝ))) ≤ 2 * D ^ (-(14 / 64 : ℝ)) := by
      rw [hD_div_nStar]
      have hK4 : K ^ 4 ≤ D ^ (4 / 64 : ℝ) := by
        calc K ^ 4 ≤ (D ^ (1 / 64 : ℝ)) ^ 4 := pow_le_pow_left₀ hK_pos.le hK_le 4
          _ = D ^ (4 / 64 : ℝ) := by rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hDpos.le]; norm_num
      have hsq : (D ^ (3 / 64 : ℝ)) ^ 2 = D ^ (6 / 64 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hDpos.le]; norm_num
      rw [hsq]
      calc K ^ 4 * D ^ (6 / 64 : ℝ) * (2 * D ^ (-(3 / 8 : ℝ)))
          ≤ D ^ (4 / 64 : ℝ) * D ^ (6 / 64 : ℝ) * (2 * D ^ (-(3 / 8 : ℝ))) := by gcongr
        _ = 2 * (D ^ (4 / 64 : ℝ) * D ^ (6 / 64 : ℝ) * D ^ (-(3 / 8 : ℝ))) := by ring
        _ = 2 * D ^ (-(14 / 64 : ℝ)) := by
            rw [← Real.rpow_add hDpos, ← Real.rpow_add hDpos]; norm_num
    have hmod6_pow : K ^ 6 * (D / nStar) ^ 2 * (2 * D ^ (-(3 / 8 : ℝ))) ≤ 2 * D ^ (-(12 / 64 : ℝ)) := by
      rw [hD_div_nStar]
      have hK6 : K ^ 6 ≤ D ^ (6 / 64 : ℝ) := by
        calc K ^ 6 ≤ (D ^ (1 / 64 : ℝ)) ^ 6 := pow_le_pow_left₀ hK_pos.le hK_le 6
          _ = D ^ (6 / 64 : ℝ) := by rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hDpos.le]; norm_num
      have hsq : (D ^ (3 / 64 : ℝ)) ^ 2 = D ^ (6 / 64 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hDpos.le]; norm_num
      rw [hsq]
      calc K ^ 6 * D ^ (6 / 64 : ℝ) * (2 * D ^ (-(3 / 8 : ℝ)))
          ≤ D ^ (6 / 64 : ℝ) * D ^ (6 / 64 : ℝ) * (2 * D ^ (-(3 / 8 : ℝ))) := by gcongr
        _ = 2 * (D ^ (6 / 64 : ℝ) * D ^ (6 / 64 : ℝ) * D ^ (-(3 / 8 : ℝ))) := by ring
        _ = 2 * D ^ (-(12 / 64 : ℝ)) := by
            rw [← Real.rpow_add hDpos, ← Real.rpow_add hDpos]; norm_num
    -- Now prove `chartEventE` for EVERY `ξ` with `IsHermCyclic (hSeq i) ξ` and `hsNorm s ξ ≤ 1`!
    intro ξ hξ hξ_norm
    have hhs_nn : 0 ≤ hsNorm s ξ := Real.sqrt_nonneg _
    have hhs_sq : hsNorm s ξ ^ 2 ≤ 1 := by nlinarith
    let nCell : Fin J₀ × Fin J → ℝ := fun u => Joint.size (FibreOf sl u)
    let m := coarseMoment hdiv (selectedQ0 hl c L i)
    have hD_eq : 2 ^ L.N i = J₀ * (2 ^ L.N i / J₀) := (Nat.mul_div_cancel' hdiv).symm
    have hp_nn : ∀ u, 0 ≤ nCell u / D := fun u => div_nonneg (Nat.cast_nonneg _) hDpos.le
    have hp_sum : ∑ u : Fin J₀ × Fin J, nCell u / D = 1 := by
      rw [← Finset.sum_div]
      have hcard : ∑ u : Fin J₀ × Fin J, Fintype.card (FibreOf sl u) = 2 ^ L.N i := by
        simpa using (Fintype.card_sigma (α := FibreOf sl)).symm.trans (Fintype.card_congr (rankEquiv sl))
      have hsum : ∑ u : Fin J₀ × Fin J, nCell u = D := by
        dsimp [nCell, Joint.size, D]; exact_mod_cast hcard
      rw [hsum, div_self hDpos.ne']
    have hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]) :=
      coarseMoment_cyclic hdiv (selectedQ0 hl c L i)
    obtain ⟨hmodA_bd, hmodG_bd⟩ := hmodel hJ₀ hJ hD_eq (E := FibreOf sl) nCell hp_nn hp_sum m hm_cyc hdisc ξ
    obtain ⟨hcalA_bd, hcalG_bd⟩ := measA_and_measGamma_calib_diff_le hl hJ₀ hJ hMbar_pos.le hnStar_pos hCZ_pos.le
      _ (selectedQ0 hl c L i) perm U₀ hgood hsize (hCZ hJ₀ hJ perm hξ).1 (hCZ hJ₀ hJ perm hξ).2
    have hdress_pt : ∀ u w t' v : Fin J₀ × Fin J, ‖cellDressedTensor hl hJ ξ u w t' v‖ ≤ C_dress * hsNorm s ξ :=
      fun u w t' v => by
        have h := (hdress hJ ξ).norm_le ![u, w, t', v]
        simpa using h
    obtain ⟨hrawA_bd, hrawG_bd⟩ := meas_raw_sub_model_schur_le published hl hD_nat hJ₀ hJ hn0_pos hdiv
      hdvdi.2.2.1 perm hgood.choose.2.2.2.2.2.2.2.2.1 hMbar_pos hgood.choose.2.2.2.2.2.2.2.2.2
      hnStar_pos (Real.rpow_nonneg hDpos.le _) hCdress.le hsize U₀ hpure hξ hdress_pt
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (factoryMeanCount lam (c := c) (selectedB hl L) (selectedTau L) L.N (selectedStage hl L) i) perm U₀ (selectedQ0 hl c L i)
    let Y_mat := conjugateSample hdiv perm U₀ (selectedQ0 hl c L i)
    let Y_blk := asBlocks sl Y_mat
    let Z_Q := asBlocks sl (chartTangent hl hJ₀ hJ perm ξ (unblocks sl Q_base))
    let Z_Y := asBlocks sl (chartTangent hl hJ₀ hJ perm ξ Y_mat)
    have htri_clm : ∀ f g h' : (Fin J₀ × Fin J) → (Fin J₀ × Fin J) → ℂ,
        ‖schurMulCLM (E := FibreOf sl) f‖ ≤
          ‖schurMulCLM (E := FibreOf sl) h'‖ +
          ‖schurMulCLM (E := FibreOf sl) (fun u v => g u v - h' u v)‖ +
          ‖schurMulCLM (E := FibreOf sl) (fun u v => f u v - g u v)‖ := fun f g h' => by
      have heq : schurMulCLM (E := FibreOf sl) f =
          schurMulCLM (E := FibreOf sl) h' +
          schurMulCLM (E := FibreOf sl) (fun u v => g u v - h' u v) +
          schurMulCLM (E := FibreOf sl) (fun u v => f u v - g u v) := by
        ext1 A; ext p q
        simp only [ContinuousLinearMap.add_apply, schurMulCLM_apply, Matrix.add_apply, schurMul, Matrix.of_apply]
        ring
      rw [heq]
      exact (ContinuousLinearMap.opNorm_add_le _ _).trans
        (add_le_add (ContinuousLinearMap.opNorm_add_le _ _) le_rfl)
    constructor
    · -- `measA` total bound `≤ A_model + 1`
      have h1 := htri_clm (measA (FibreOf sl) D Q_base Z_Q) (measA (FibreOf sl) D Y_blk Z_Y)
        (modelAMat hl (D := 2 ^ L.N i) hJ nCell m ξ)
      have hmod1 : ‖schurMulCLM (E := FibreOf sl) (modelAMat hl (D := 2 ^ L.N i) hJ nCell m ξ)‖ ≤ A_model :=
        hmodA_bd.trans (mul_le_of_le_one_right hA_pos.le hξ_norm)
      have hcal1 : ‖schurMulCLM (E := FibreOf sl) (fun u v => measA (FibreOf sl) D Q_base Z_Q u v -
            measA (FibreOf sl) D Y_blk Z_Y u v)‖ ≤ 1 / 2 := by
        refine hcalA_bd.trans ?_
        have h2 : C_calA * (K ^ 3 * (D / nStar) * factoryHaarTol L.N i) * hsNorm s ξ ≤
            C_calA * D ^ (-(10 / 64 : ℝ)) := by
          calc C_calA * (K ^ 3 * (D / nStar) * factoryHaarTol L.N i) * hsNorm s ξ
              ≤ C_calA * (K ^ 3 * (D / nStar) * factoryHaarTol L.N i) * 1 :=
                mul_le_mul_of_nonneg_left hξ_norm (by dsimp [C_calA, factoryHaarTol]; positivity)
            _ = C_calA * (K ^ 3 * (D / nStar) * factoryHaarTol L.N i) := mul_one _
            _ ≤ C_calA * D ^ (-(10 / 64 : ℝ)) :=
                mul_le_mul_of_nonneg_left hcal_pow (by dsimp [C_calA]; positivity)
        have hrew : 4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) * K ^ 3 * (D / nStar) * factoryHaarTol L.N i * hsNorm s ξ =
            C_calA * (K ^ 3 * (D / nStar) * factoryHaarTol L.N i) * hsNorm s ξ := by dsimp [C_calA]; ring
        rw [hrew]
        exact h2.trans hcalAi.le
      have hraw1 : ‖schurMulCLM (E := FibreOf sl) (fun u v => measA (FibreOf sl) D Y_blk Z_Y u v -
            modelAMat hl (D := 2 ^ L.N i) hJ nCell m ξ u v)‖ ≤ 1 / 2 := by
        refine hrawA_bd.trans ?_
        have hrew : 4 * C_dress * K ^ 4 * (D / nStar) ^ 2 *
              (D ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 4 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2) * hsNorm s ξ =
            C_modA * (K ^ 4 * (D / nStar) ^ 2 *
              (D ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 4 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2)) * hsNorm s ξ := by
          dsimp [C_modA]; ring
        rw [hrew]
        have h2 : C_modA * (K ^ 4 * (D / nStar) ^ 2 *
              (D ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 4 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2)) * hsNorm s ξ ≤
            C_modA * (2 * D ^ (-(14 / 64 : ℝ))) := by
          have hnn : 0 ≤ D ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 4 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 :=
            add_nonneg (Real.rpow_nonneg hDpos.le _) (div_nonneg (wordErrBound_nonneg J₀ hMbar_pos.le 4) (sq_nonneg _))
          calc _ ≤ C_modA * (K ^ 4 * (D / nStar) ^ 2 *
                  (D ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 4 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2)) * 1 :=
                mul_le_mul_of_nonneg_left hξ_norm (by dsimp [C_modA]; positivity)
            _ = C_modA * (K ^ 4 * (D / nStar) ^ 2 *
                  (D ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 4 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2)) := mul_one _
            _ ≤ C_modA * (K ^ 4 * (D / nStar) ^ 2 * (2 * D ^ (-(3 / 8 : ℝ)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ4_le (by positivity)) (by dsimp [C_modA]; positivity)
            _ ≤ C_modA * (2 * D ^ (-(14 / 64 : ℝ))) :=
                mul_le_mul_of_nonneg_left hmod4_pow (by dsimp [C_modA]; positivity)
        exact h2.trans hmodAi.le
      linarith
    · -- `measGamma` total bound `≤ G_model + 1`
      have h1 := htri_clm
        (fun u v => (measGamma (FibreOf sl) D Z_Q Z_Q u v : ℂ))
        (fun u v => (measGamma (FibreOf sl) D Z_Y Z_Y u v : ℂ))
        (modelGammaMat hl (D := 2 ^ L.N i) hJ nCell m ξ)
      have hmod1 : ‖schurMulCLM (E := FibreOf sl) (modelGammaMat hl (D := 2 ^ L.N i) hJ nCell m ξ)‖ ≤ G_model :=
        hmodG_bd.trans (mul_le_of_le_one_right hG_pos.le hhs_sq)
      have hcal1 : ‖schurMulCLM (E := FibreOf sl) (fun u v =>
            ((measGamma (FibreOf sl) D Z_Q Z_Q u v : ℝ) : ℂ) -
            ((measGamma (FibreOf sl) D Z_Y Z_Y u v : ℝ) : ℂ))‖ ≤ 1 / 2 := by
        refine hcalG_bd.trans ?_
        have hrew : 6 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) * K ^ 3 * (D / nStar) * factoryHaarTol L.N i * hsNorm s ξ ^ 2 =
            C_calG * (K ^ 3 * (D / nStar) * factoryHaarTol L.N i) * hsNorm s ξ ^ 2 := by dsimp [C_calG]; ring
        rw [hrew]
        have h2 : C_calG * (K ^ 3 * (D / nStar) * factoryHaarTol L.N i) * hsNorm s ξ ^ 2 ≤
            C_calG * D ^ (-(10 / 64 : ℝ)) := by
          calc _ ≤ C_calG * (K ^ 3 * (D / nStar) * factoryHaarTol L.N i) * 1 :=
                mul_le_mul_of_nonneg_left hhs_sq (by dsimp [C_calG, factoryHaarTol]; positivity)
            _ = C_calG * (K ^ 3 * (D / nStar) * factoryHaarTol L.N i) := mul_one _
            _ ≤ C_calG * D ^ (-(10 / 64 : ℝ)) :=
                mul_le_mul_of_nonneg_left hcal_pow (by dsimp [C_calG]; positivity)
        exact h2.trans hcalGi.le
      have hraw1 : ‖schurMulCLM (E := FibreOf sl) (fun u v =>
            ((measGamma (FibreOf sl) D Z_Y Z_Y u v : ℝ) : ℂ) -
            modelGammaMat hl (D := 2 ^ L.N i) hJ nCell m ξ u v)‖ ≤ 1 / 2 := by
        refine hrawG_bd.trans ?_
        have hrew : 16 * C_dress ^ 2 * K ^ 6 * (D / nStar) ^ 2 *
              (D ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 6 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2) * hsNorm s ξ ^ 2 =
            C_modG * (K ^ 6 * (D / nStar) ^ 2 *
              (D ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 6 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2)) * hsNorm s ξ ^ 2 := by
          dsimp [C_modG]; ring
        rw [hrew]
        have h2 : C_modG * (K ^ 6 * (D / nStar) ^ 2 *
              (D ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 6 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2)) * hsNorm s ξ ^ 2 ≤
            C_modG * (2 * D ^ (-(12 / 64 : ℝ))) := by
          have hnn : 0 ≤ D ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 6 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 :=
            add_nonneg (Real.rpow_nonneg hDpos.le _) (div_nonneg (wordErrBound_nonneg J₀ hMbar_pos.le 6) (sq_nonneg _))
          calc _ ≤ C_modG * (K ^ 6 * (D / nStar) ^ 2 *
                  (D ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 6 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2)) * 1 :=
                mul_le_mul_of_nonneg_left hhs_sq (by dsimp [C_modG]; positivity)
            _ = C_modG * (K ^ 6 * (D / nStar) ^ 2 *
                  (D ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 6 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2)) := mul_one _
            _ ≤ C_modG * (K ^ 6 * (D / nStar) ^ 2 * (2 * D ^ (-(3 / 8 : ℝ)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ6_le (by positivity)) (by dsimp [C_modG]; positivity)
            _ ≤ C_modG * (2 * D ^ (-(12 / 64 : ℝ))) :=
                mul_le_mul_of_nonneg_left hmod6_pow (by dsimp [C_modG]; positivity)
        exact h2.trans hmodGi.le
      linarith
  -- Now combine `physical_goodAdmitted_compl_superpoly` with `pureCellConcEvent_compl_prob_le`!
  have hgood_sup := physical_goodAdmitted_compl_superpoly published hl hc L r
  have hexp_sup : Tendsto (fun i =>
      (((2 ^ L.N i : ℕ) : ℝ) ^ r) *
        (8 * (((2 ^ L.N i : ℕ) : ℝ)) ^ (1 / 8 : ℝ) *
          Real.exp (-(((2 ^ L.N i : ℕ) : ℝ)) / (3456 * Mbar ^ 12)))) atTop (𝓝 0) := by
    have hconst : (0 : ℝ) < (3456 * Mbar ^ 12)⁻¹ := by positivity
    have hlim : Tendsto (fun D : ℝ => D ^ (r + 1) * Real.exp (-D / (3456 * Mbar ^ 12))) atTop (𝓝 0) := by
      have h1 := ((isLittleO_pow_exp_atTop (n := r + 1)).tendsto_div_nhds_zero.comp
        (tendsto_id.const_mul_atTop hconst)).const_mul ((3456 * Mbar ^ 12) ^ (r + 1))
      rw [mul_zero] at h1
      refine h1.congr' (Eventually.of_forall fun D => ?_)
      dsimp only [Function.comp_apply, id_eq]
      have hcne : (3456 * Mbar ^ 12) ≠ 0 := by positivity
      have hpow : (3456 * Mbar ^ 12) ^ (r + 1) * ((3456 * Mbar ^ 12)⁻¹ * D) ^ (r + 1) = D ^ (r + 1) := by
        rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ hcne, one_mul]
      rw [div_eq_mul_inv, ← Real.exp_neg, ← mul_assoc, hpow]
      congr 2; rw [div_eq_mul_inv]; ring
    have hlim8 := (hlim.comp hDr_top).const_mul 8
    rw [mul_zero] at hlim8
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hlim8
    filter_upwards [hDr_top.eventually (eventually_ge_atTop (1 : ℝ))] with i hD1
    have hDpos : (0 : ℝ) < ((2 ^ L.N i : ℕ) : ℝ) := by linarith
    have h18 : (((2 ^ L.N i : ℕ) : ℝ)) ^ (1 / 8 : ℝ) ≤ ((2 ^ L.N i : ℕ) : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (((2 ^ L.N i : ℕ) : ℝ))]
      exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have hr1 : (((2 ^ L.N i : ℕ) : ℝ) ^ r) * ((2 ^ L.N i : ℕ) : ℝ) = ((2 ^ L.N i : ℕ) : ℝ) ^ (r + 1) := by
      rw [pow_succ]
    calc (((2 ^ L.N i : ℕ) : ℝ) ^ r) * (8 * (((2 ^ L.N i : ℕ) : ℝ)) ^ (1 / 8 : ℝ) *
            Real.exp (-(((2 ^ L.N i : ℕ) : ℝ)) / (3456 * Mbar ^ 12)))
        ≤ (((2 ^ L.N i : ℕ) : ℝ) ^ r) * (8 * ((2 ^ L.N i : ℕ) : ℝ) *
            Real.exp (-(((2 ^ L.N i : ℕ) : ℝ)) / (3456 * Mbar ^ 12))) := by gcongr
      _ = 8 * (((2 ^ L.N i : ℕ) : ℝ) ^ (r + 1) *
            Real.exp (-(((2 ^ L.N i : ℕ) : ℝ)) / (3456 * Mbar ^ 12))) := by rw [← hr1]; ring
  have hsum_zero : Tendsto (fun i =>
      (((2 ^ L.N i : ℕ) : ℝ) ^ r) *
        (selectedFactoryMeasure hl L i
          {w | ¬ goodAdmitted (Nat.two_pow_pos (selectedStage hl L i))
            (slotsAt_pos (c := c) (D := 2 ^ L.N i) (Nat.two_pow_pos (selectedStage hl L i)))
            Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
            (factoryMeanCount lam (c := c) (selectedB hl L) (selectedTau L) L.N (selectedStage hl L) i)
            w.2.2 w.2.1 (selectedQ0 hl c L i)}).toReal +
      (((2 ^ L.N i : ℕ) : ℝ) ^ r) *
        (8 * (((2 ^ L.N i : ℕ) : ℝ)) ^ (1 / 8 : ℝ) *
          Real.exp (-(((2 ^ L.N i : ℕ) : ℝ)) / (3456 * Mbar ^ 12)))) atTop (𝓝 (0 + 0)) :=
    hgood_sup.add hexp_sup
  rw [add_zero] at hsum_zero
  refine squeeze_zero' (Eventually.of_forall fun i => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) ENNReal.toReal_nonneg) ?_ hsum_zero
  filter_upwards [himp_ev, selectedQ0_refAdmitted_eventually hl hc L, hD_log_1_64, hk_log,
    hD_top.eventually (eventually_ge_atTop 2), hDr_top.eventually (eventually_ge_atTop 2)]
    with i himpi hrefi ⟨hlog4, _, hK64⟩ hki hD2 hD2r
  let D : ℝ := ((2 ^ L.N i : ℕ) : ℝ)
  let J₀ : ℕ := 2 ^ selectedStage hl L i
  let J : ℕ := slotsAt c (2 ^ L.N i) J₀
  let hJ₀ : 0 < J₀ := Nat.two_pow_pos _
  let hJ : 0 < J := slotsAt_pos hJ₀
  let hdiv : J₀ ∣ 2 ^ L.N i := hrefi.1.2.1
  let K : ℝ := (Fintype.card (Fin J₀ × Fin J) : ℝ)
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hD_nat : 0 < 2 ^ L.N i := Nat.two_pow_pos _
  haveI : IsProbabilityMeasure (selectedFactoryMeasure hl L i) :=
    factoryMeasure_isProbability hl hD2
      (physicalInterchangeRate_nonneg (selectedTau L i) (physicalSwapRates lam (selectedB hl L i) (2 ^ L.N i)))
      (physicalSwapRates lam (selectedB hl L i) (2 ^ L.N i))
  have hn0_real : ((2 ^ L.N i / J₀ : ℕ) : ℝ) = D / (J₀ : ℝ) := by
    rw [Nat.cast_div hdiv (by positivity)]
  have hn0_ge : D ^ (3 / 4 : ℝ) ≤ ((2 ^ L.N i / J₀ : ℕ) : ℝ) := by
    rw [hn0_real]
    have hJ0_le_log' : (J₀ : ℝ) ≤ Real.log D := by simpa [D, J₀] using hki.2
    have hJ0_le : (J₀ : ℝ) ≤ D ^ (1 / 4 : ℝ) := hJ0_le_log'.trans hlog4
    calc D ^ (3 / 4 : ℝ) = D / D ^ (1 / 4 : ℝ) := by
          rw [eq_div_iff (by positivity), ← Real.rpow_add hDpos]; norm_num
      _ ≤ D / (J₀ : ℝ) := div_le_div_of_nonneg_left hDpos.le (by positivity) hJ0_le
  have hn0_pos : 0 < 2 ^ L.N i / J₀ := by
    have : (1 : ℝ) ≤ ((2 ^ L.N i / J₀ : ℕ) : ℝ) :=
      (Real.one_le_rpow (by linarith) (by norm_num)).trans hn0_ge
    exact_mod_cast (lt_of_lt_of_le zero_lt_one this)
  let S_bad : Set (FactorySpace (2 ^ L.N i) J₀) :=
    {w | ¬ (goodAdmitted hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (factoryMeanCount lam (c := c) (selectedB hl L) (selectedTau L) L.N (selectedStage hl L) i)
        w.2.2 w.2.1 (selectedQ0 hl c L i) ∧
      chartEventE hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (factoryMeanCount lam (c := c) (selectedB hl L) (selectedTau L) L.N (selectedStage hl L) i)
        (selectedQ0 hl c L i) s (hSeq i) (A_model + 1) (G_model + 1) w.2.2 w.2.1)}
  have hsub : S_bad ⊆
      {w | ¬ goodAdmitted hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (factoryMeanCount lam (c := c) (selectedB hl L) (selectedTau L) L.N (selectedStage hl L) i)
        w.2.2 w.2.1 (selectedQ0 hl c L i)} ∪
      {w | ¬ pureCellConcEvent hJ₀ hJ hdiv w.2.2 (selectedQ0 hl c L i) (D ^ (-(3 / 8 : ℝ))) w.2.1} := by
    intro w hw
    by_cases hg : goodAdmitted hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (factoryMeanCount lam (c := c) (selectedB hl L) (selectedTau L) L.N (selectedStage hl L) i)
        w.2.2 w.2.1 (selectedQ0 hl c L i)
    · right; intro hp; exact hw ⟨hg, himpi hdiv w.2.2 w.2.1 hg hp⟩
    · left; exact hg
  let S₁ : Set (FactorySpace (2 ^ L.N i) J₀) :=
    {w | ¬ goodAdmitted hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (factoryMeanCount lam (c := c) (selectedB hl L) (selectedTau L) L.N (selectedStage hl L) i)
      w.2.2 w.2.1 (selectedQ0 hl c L i)}
  let S₂ : Set (FactorySpace (2 ^ L.N i) J₀) :=
    {w | ¬ pureCellConcEvent hJ₀ hJ hdiv w.2.2 (selectedQ0 hl c L i) (D ^ (-(3 / 8 : ℝ))) w.2.1}
  have hunion : (selectedFactoryMeasure hl L i S_bad).toReal ≤
      (selectedFactoryMeasure hl L i S₁).toReal + (selectedFactoryMeasure hl L i S₂).toReal := by
    have hμ1 : selectedFactoryMeasure hl L i S₁ ≠ ⊤ := (measure_lt_top (selectedFactoryMeasure hl L i) S₁).ne
    have hμ2 : selectedFactoryMeasure hl L i S₂ ≠ ⊤ := (measure_lt_top (selectedFactoryMeasure hl L i) S₂).ne
    have hle : selectedFactoryMeasure hl L i S_bad ≤
        selectedFactoryMeasure hl L i S₁ + selectedFactoryMeasure hl L i S₂ :=
      (measure_mono hsub).trans (measure_union_le S₁ S₂)
    calc (selectedFactoryMeasure hl L i S_bad).toReal
        ≤ (selectedFactoryMeasure hl L i S₁ + selectedFactoryMeasure hl L i S₂).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hμ1, hμ2⟩) hle
      _ = (selectedFactoryMeasure hl L i S₁).toReal + (selectedFactoryMeasure hl L i S₂).toReal :=
          ENNReal.toReal_add hμ1 hμ2
  have hpure_le : (selectedFactoryMeasure hl L i
      {w | ¬ pureCellConcEvent hJ₀ hJ hdiv w.2.2 (selectedQ0 hl c L i) (D ^ (-(3 / 8 : ℝ))) w.2.1}).toReal ≤
      8 * D ^ (1 / 8 : ℝ) * Real.exp (-D / (3456 * Mbar ^ 12)) := by
    refine factoryMeasure_pureHaar_compl_le hl hD2
      (physicalInterchangeRate_nonneg _ _) _
      (fun perm U₀ => pureCellConcEvent hJ₀ hJ hdiv perm (selectedQ0 hl c L i) (D ^ (-(3 / 8 : ℝ))) U₀)
      (by positivity) fun perm => ?_
    have hc1 := pureCellConcEvent_compl_prob_le published hD_nat hJ₀ hJ hn0_pos hdiv perm hMbar_ge1
      hrefi.1.2.2.2.2.2.2.2.2.2 (Real.rpow_pos_of_pos hDpos (-(3 / 8 : ℝ)))
    refine hc1.trans ?_
    have hK_bd : 4 * (K ^ 4 + K ^ 6) ≤ 8 * D ^ (1 / 8 : ℝ) := by
      have hK4 : K ^ 4 ≤ D ^ (1 / 8 : ℝ) := by
        calc K ^ 4 ≤ (D ^ (1 / 64 : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hK64 4
          _ = D ^ (4 / 64 : ℝ) := by rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hDpos.le]; norm_num
          _ ≤ D ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hK6 : K ^ 6 ≤ D ^ (1 / 8 : ℝ) := by
        calc K ^ 6 ≤ (D ^ (1 / 64 : ℝ)) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hK64 6
          _ = D ^ (6 / 64 : ℝ) := by rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hDpos.le]; norm_num
          _ ≤ D ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    have hexp_le : Real.exp (-(D * ((2 ^ L.N i / J₀ : ℕ) : ℝ) * (D ^ (-(3 / 8 : ℝ))) ^ 2) / (3456 * Mbar ^ 12)) ≤
        Real.exp (-D / (3456 * Mbar ^ 12)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div]
      apply neg_le_neg
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have ht2 : (D ^ (-(3 / 8 : ℝ))) ^ 2 = D ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hDpos.le]; norm_num
      rw [ht2]
      calc D = D * (D ^ (3 / 4 : ℝ) * D ^ (-(3 / 4 : ℝ))) := by
              rw [← Real.rpow_add hDpos]; norm_num
        _ ≤ D * (((2 ^ L.N i / J₀ : ℕ) : ℝ) * D ^ (-(3 / 4 : ℝ))) := by gcongr
        _ = D * ((2 ^ L.N i / J₀ : ℕ) : ℝ) * D ^ (-(3 / 4 : ℝ)) := by ring
    exact mul_le_mul hK_bd hexp_le (Real.exp_pos _).le (by positivity)
  have hmul := mul_le_mul_of_nonneg_left (hunion.trans (add_le_add le_rfl hpure_le)) (pow_nonneg hDpos.le r)
  rw [mul_add] at hmul
  exact hmul

/-- Dependent-type transport helper: equal `(J₀, J, B, τ, Q₀)` give equal failure probability of
`goodAdmitted ∧ chartEventE`. -/
private theorem factoryMeasure_good_and_chart_congr {lam : ℝ} (hl : 0 < lam) {d : ℕ}
    {J₀₁ J₀₂ J₁ J₂ : ℕ} (hJ0eq : J₀₁ = J₀₂) (hJeq : J₁ = J₂)
    (hJ₀₁ : 0 < J₀₁) (hJ₁ : 0 < J₁) (hJ₀₂ : 0 < J₀₂) (hJ₂ : 0 < J₂)
    {b₁ b₂ τ₁ τ₂ : ℝ} (hb : b₁ = b₂) (hτ : τ₁ = τ₂)
    (Mbar εH εOcc : ℝ) (Q₀ : CMatrix (Fin (2 ^ d)) (Fin (2 ^ d)))
    (s h : ℕ) (A_star G_star : ℝ) :
    (factoryMeasure lam (2 ^ d) J₀₁
        (physicalInterchangeRate τ₁ (physicalSwapRates lam b₁ (2 ^ d)))
        (physicalSwapRates lam b₁ (2 ^ d))
      {w | ¬ (goodAdmitted hJ₀₁ hJ₁ Mbar εH εOcc
          (interchangeMeanCount hJ₀₁ hJ₁ (physicalInterchangeMeasure lam b₁ τ₁ (2 ^ d)))
          w.2.2 w.2.1 Q₀ ∧
        chartEventE hl hJ₀₁ hJ₁ Mbar εH εOcc
          (interchangeMeanCount hJ₀₁ hJ₁ (physicalInterchangeMeasure lam b₁ τ₁ (2 ^ d)))
          Q₀ s h A_star G_star w.2.2 w.2.1)}).toReal =
    (factoryMeasure lam (2 ^ d) J₀₂
        (physicalInterchangeRate τ₂ (physicalSwapRates lam b₂ (2 ^ d)))
        (physicalSwapRates lam b₂ (2 ^ d))
      {w | ¬ (goodAdmitted hJ₀₂ hJ₂ Mbar εH εOcc
          (interchangeMeanCount hJ₀₂ hJ₂ (physicalInterchangeMeasure lam b₂ τ₂ (2 ^ d)))
          w.2.2 w.2.1 Q₀ ∧
        chartEventE hl hJ₀₂ hJ₂ Mbar εH εOcc
          (interchangeMeanCount hJ₀₂ hJ₂ (physicalInterchangeMeasure lam b₂ τ₂ (2 ^ d)))
          Q₀ s h A_star G_star w.2.2 w.2.1)}).toReal := by
  subst hJ0eq; subst hJeq; subst hb; subst hτ; rfl

/-- **All-`D` Effective-Measure Superpolynomial Admission Theorem (M4B.3 §4.3 Terminal Theorem):**
There exist head-independent constants `A_star, G_star > 0` depending ONLY on `(lam, s)`
such that for EVERY head schedule `hSeq : ℕ → ℕ` and EVERY `r : ℕ`,
`D_i^r * Pr_{effFactoryMeasure}((goodAdmitted ∩ chartEventE (hSeq i) A_star G_star)^c) → 0`. -/
theorem eff_goodAdmitted_and_chartEventE_compl_superpoly
    {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s) :
    ∃ A_star G_star : ℝ, 0 < A_star ∧ 0 < G_star ∧
      ∀ (published : MeckesMeckesCor17) {c : ℝ} (_hc : 0 < c)
        (L : ComplexLaboratory lam) (hSeq : ℕ → ℕ) (r : ℕ),
        Tendsto (fun i =>
          (((2 ^ L.N i : ℕ) : ℝ) ^ r) *
            (effFactoryMeasure hl c L i
              {w | ¬ (goodAdmitted (effJ0_pos hl c L i) (effJ_pos hl c L i)
                  (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                  (effMeanCount hl c L i) w.2.2 w.2.1 (effQ0 hl c L i) ∧
                chartEventE hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                  (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                  (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w.2.2 w.2.1)}).toReal)
          atTop (𝓝 0) := by
  obtain ⟨A_star, G_star, hA, hG, hsel⟩ := selected_goodAdmitted_and_chartEventE_compl_superpoly hl hs
  refine ⟨A_star, G_star, hA, hG, fun published c hc L hSeq r => ?_⟩
  refine (hsel published hc L hSeq r).congr' ?_
  filter_upwards [eff_eq_selected_eventually hl hc L] with i ⟨_, hJ0, hJ, _, hB, hTau⟩
  congr 1
  symm
  exact factoryMeasure_good_and_chart_congr hl hJ0 hJ
    (effJ0_pos hl c L i) (effJ_pos hl c L i)
    (Nat.two_pow_pos (selectedStage hl L i))
    (slotsAt_pos (c := c) (D := 2 ^ L.N i) (Nat.two_pow_pos (selectedStage hl L i)))
    hB hTau (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
    (selectedQ0 hl c L i) s (hSeq i) A_star G_star

end AdmissionProbability

end SixBirdsBH.Replica.Gravitational.WallChart

