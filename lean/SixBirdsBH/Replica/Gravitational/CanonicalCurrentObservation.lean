/-
Copyright (c) 2026 Six Birds Black Hole Program. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SixBirdsBH.Replica.Gravitational.PacketOperationalReturn

/-!
# Bounded Current-Bin Observation on the Formed Operational Subtype (A3.2 Module 1)

Resolves both domain discrepancies structurally for the `1/(4N)` operational packet family:
1. L2-operator-norm bridges: entrywise-to-operator bound `‖M‖ ≤ N * η`, entry bound `‖M i j‖ ≤ ‖M‖`,
   spectral sandwich & Weyl perturbation for Hermitian matrices, trace-to-operator bound for PSD
   matrices, and unitary/reindexing invariance.
2. Exact physical current bounds on formed samples `q ∈ E_op` (reindexed to `I` via `eW : Fin N ≃ I`):
   `(1/2) I ≤ R ≤ (3/2) I`, `g I ≤ A_B ≤ T I`, `‖S_B‖ ≤ √(3T/2) ≤ T + 2`.
3. Exact `3N² + N` real coordinate layout `CurrentCoord N` (`Fintype.card = 3 * N ^ 2 + N`),
   measurable left-closed floor binning `⌊x / δ⌋` with midpoint `(d + 1/2) δ` (exact error `≤ δ/2`
   and finite digit bound `|d| ≤ ⌈cap / δ⌉` including negative coordinates and exact boundaries),
   and pure-digit Hermitian/complex matrix decoding with operator-norm error `≤ N δ ≤ 2 N δ`.
4. Formed subtype `Ω_* = {q // q ∈ E_op}` with induced probability measure `μ_* = μ₄.comap Subtype.val`,
   inclusion pushforward `μ_*.map Subtype.val = μ₄` (no second normalization), Haar pushforward
   transport, finite attained-outcome subtype `O_* = Set.range bin`, and conservative rational
   bounds `0 < g' ≤ g`, `T ≤ T'` preserving full real-valued generality of `(g, T)`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.CanonicalCurrent

open MeasureTheory Set Filter Real Matrix SixBirdsQGGR
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.CanonicalFormationBall
open SixBirdsBH.Replica.Gravitational.CanonicalFormedHaar
open SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame
open SixBirdsBH.Replica.Gravitational.PacketOperational
open SixBirdsBH.Replica.Gravitational.JtDysonAndEnsembleReturn
open SixBirdsBH.Replica.Scrambling
open scoped Matrix MatrixOrder ComplexOrder ENNReal Topology BigOperators Matrix.Norms.L2Operator

/-! ### Section 1: L2 Operator Norm, Spectral Sandwich, and Reindexing Bridges -/

section OperatorNormBridges

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] in
lemma euclidean_norm_sq_eq (v : EuclideanSpace ℂ I) :
    ‖v‖ ^ 2 = ∑ i : I, ‖v i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]

lemma l2_opNorm_mulVec_le (M : CMatrix I I) (v : EuclideanSpace ℂ I) :
    ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ ≤ ‖M‖ * ‖v‖ := by
  let f : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M
  have h1 : ‖f v‖ ≤ ‖f‖ * ‖v‖ := ContinuousLinearMap.le_opNorm f v
  have hf : ‖f‖ = ‖M‖ := (Matrix.l2_opNorm_def M).symm
  rw [hf] at h1
  exact h1

/-- Entrywise bound implies L2 operator norm bound: if `‖M i j‖ ≤ η` for all `i, j`,
then `‖M‖ ≤ (Fintype.card I : ℝ) * η`. -/
theorem l2_opNorm_le_card_mul_entry {M : CMatrix I I} {η : ℝ} (hη : 0 ≤ η)
    (hM : ∀ i j, ‖M i j‖ ≤ η) :
    ‖M‖ ≤ (Fintype.card I : ℝ) * η := by
  rw [Matrix.l2_opNorm_def]
  let f : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M
  change ‖f‖ ≤ (Fintype.card I : ℝ) * η
  refine ContinuousLinearMap.opNorm_le_bound f (mul_nonneg (Nat.cast_nonneg _) hη) fun v => ?_
  have hsq : ‖f v‖ ^ 2 ≤ ((Fintype.card I : ℝ) * η * ‖v‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hrow : ∀ i : I, ‖(f v) i‖ ^ 2 ≤ (Fintype.card I : ℝ) * η ^ 2 * ‖v‖ ^ 2 := fun i => by
      have happly : (f v) i = ∑ j : I, M i j * v j := rfl
      rw [happly]
      have hcs : ‖∑ j : I, M i j * v j‖ ^ 2 ≤
          (∑ j : I, ‖M i j‖ ^ 2) * (∑ j : I, ‖v j‖ ^ 2) := by
        have htri : ‖∑ j : I, M i j * v j‖ ≤ ∑ j : I, ‖M i j‖ * ‖v j‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul _ _).le)
        have hsq1 : ‖∑ j : I, M i j * v j‖ ^ 2 ≤ (∑ j : I, ‖M i j‖ * ‖v j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        exact hsq1.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖M i j‖) (fun j => ‖v j‖))
      have hrow_sum : ∑ j : I, ‖M i j‖ ^ 2 ≤ (Fintype.card I : ℝ) * η ^ 2 := by
        calc ∑ j : I, ‖M i j‖ ^ 2
            ≤ ∑ _j : I, η ^ 2 := Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hM i j) 2
          _ = (Fintype.card I : ℝ) * η ^ 2 := by simp
      rw [← euclidean_norm_sq_eq v] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hrow_sum (sq_nonneg _))
    calc ∑ i : I, ‖(f v) i‖ ^ 2
        ≤ ∑ _i : I, (Fintype.card I : ℝ) * η ^ 2 * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => hrow i
      _ = (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) * η ^ 2 * ‖v‖ ^ 2) := by simp
      _ = ((Fintype.card I : ℝ) * η * ‖v‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hη) (norm_nonneg _))).mp hsq

/-- Every matrix entry is bounded in norm by the L2 operator norm. -/
theorem norm_entry_le_l2_opNorm (M : CMatrix I I) (i j : I) : ‖M i j‖ ≤ ‖M‖ := by
  let e : EuclideanSpace ℂ I := EuclideanSpace.single j (1 : ℂ)
  have he : ‖e‖ = 1 := by simp [e]
  have h1 : ‖(WithLp.toLp 2 (M *ᵥ e.ofLp)) i‖ ≤ ‖WithLp.toLp 2 (M *ᵥ e.ofLp)‖ :=
    PiLp.norm_apply_le (WithLp.toLp 2 (M *ᵥ e.ofLp)) i
  have h2 : ‖WithLp.toLp 2 (M *ᵥ e.ofLp)‖ ≤ ‖M‖ * ‖e‖ := l2_opNorm_mulVec_le M e
  have h3 : (WithLp.toLp 2 (M *ᵥ e.ofLp)) i = M i j := by
    change (M *ᵥ e.ofLp) i = M i j
    simp [Matrix.mulVec, dotProduct, e]
  rw [h3] at h1
  rw [he, mul_one] at h2
  exact h1.trans h2

/-- Hermitian matrix satisfies `‖H‖ ≤ b` iff every eigenvalue has `|λ_k| ≤ b`,
and spectral sandwich `a • 1 ≤ H ≤ b • 1` gives `a ≤ λ_k ≤ b` for every eigenvalue. -/
theorem hermitian_eigenvalues_ge_of_posSemidef {H : CMatrix I I} (hH : H.IsHermitian) {a : ℝ}
    (ha : (H - a • (1 : CMatrix I I)).PosSemidef) (k : I) :
    a ≤ hH.eigenvalues k := by
  let v : I → ℂ := fun i => hH.eigenvectorBasis k i
  have hnorm : ‖hH.eigenvectorBasis k‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k
  have hv_dot : star v ⬝ᵥ v = 1 := by
    have h1 : star v ⬝ᵥ v = ((‖hH.eigenvectorBasis k‖ ^ 2 : ℝ) : ℂ) := by
      rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum, dotProduct]
      exact Finset.sum_congr rfl fun i _ => by simp [v, Complex.conj_mul']
    rw [h1, hnorm]; simp
  have hmul : H *ᵥ v = (hH.eigenvalues k : ℂ) • v := hH.mulVec_eigenvectorBasis k
  have hq : 0 ≤ star v ⬝ᵥ ((H - a • (1 : CMatrix I I)) *ᵥ v) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp ha).2 v
  have hcalc : star v ⬝ᵥ ((H - a • (1 : CMatrix I I)) *ᵥ v) =
      (((hH.eigenvalues k - a : ℝ) : ℂ)) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmul, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, hv_dot]
    simp [Complex.real_smul]
  rw [hcalc, Complex.zero_le_real] at hq
  linarith

theorem hermitian_eigenvalues_le_of_posSemidef {H : CMatrix I I} (hH : H.IsHermitian) {b : ℝ}
    (hb : (b • (1 : CMatrix I I) - H).PosSemidef) (k : I) :
    hH.eigenvalues k ≤ b := by
  let v : I → ℂ := fun i => hH.eigenvectorBasis k i
  have hnorm : ‖hH.eigenvectorBasis k‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k
  have hv_dot : star v ⬝ᵥ v = 1 := by
    have h1 : star v ⬝ᵥ v = ((‖hH.eigenvectorBasis k‖ ^ 2 : ℝ) : ℂ) := by
      rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum, dotProduct]
      exact Finset.sum_congr rfl fun i _ => by simp [v, Complex.conj_mul']
    rw [h1, hnorm]; simp
  have hmul : H *ᵥ v = (hH.eigenvalues k : ℂ) • v := hH.mulVec_eigenvectorBasis k
  have hq : 0 ≤ star v ⬝ᵥ ((b • (1 : CMatrix I I) - H) *ᵥ v) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hb).2 v
  have hcalc : star v ⬝ᵥ ((b • (1 : CMatrix I I) - H) *ᵥ v) =
      (((b - hH.eigenvalues k : ℝ) : ℂ)) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmul, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, hv_dot]
    simp [Complex.real_smul]
  rw [hcalc, Complex.zero_le_real] at hq
  linarith

/-- Unitary congruence preserves L2 operator norm. -/
theorem l2_opNorm_mul_unitary_left (U : Matrix.unitaryGroup I ℂ) (M : CMatrix I I) :
    ‖U.val * M‖ = ‖M‖ := by
  have hUU : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hU1 : ‖U.val‖ ≤ 1 := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self U.val
    rw [hUU] at h1
    have hone : ‖(1 : CMatrix I I)‖ ≤ 1 := by
      have hd : (1 : CMatrix I I) = diagonal (fun _ => (1 : ℂ)) := Matrix.diagonal_one.symm
      rw [hd, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro _; simp
    nlinarith [norm_nonneg U.val]
  have hU1' : ‖U.valᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact hU1
  have hle1 : ‖U.val * M‖ ≤ ‖M‖ :=
    (Matrix.l2_opNorm_mul U.val M).trans (by nlinarith [norm_nonneg M])
  have hle2 : ‖M‖ ≤ ‖U.val * M‖ := by
    have heq : U.valᴴ * (U.val * M) = M := by
      rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
    calc ‖M‖ = ‖U.valᴴ * (U.val * M)‖ := by rw [heq]
      _ ≤ ‖U.valᴴ‖ * ‖U.val * M‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖U.val * M‖ := mul_le_mul_of_nonneg_right hU1' (norm_nonneg _)
      _ = ‖U.val * M‖ := one_mul _
  exact le_antisymm hle1 hle2

theorem l2_opNorm_mul_unitary_right (M : CMatrix I I) (U : Matrix.unitaryGroup I ℂ) :
    ‖M * U.val‖ = ‖M‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose (M * U.val), Matrix.conjTranspose_mul]
  let U' : Matrix.unitaryGroup I ℂ := ⟨U.valᴴ, by
    rw [Matrix.mem_unitaryGroup_iff']
    change U.valᴴᴴ * U.valᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp U.property⟩
  have h := l2_opNorm_mul_unitary_left U' Mᴴ
  simpa [U', Matrix.l2_opNorm_conjTranspose] using h

/-- For Hermitian `H`, `‖H‖ ≤ b` whenever `b ≥ 0` and every eigenvalue has `|λ_k| ≤ b`. -/
theorem hermitian_l2_opNorm_le_of_eigenvalues {H : CMatrix I I} (hH : H.IsHermitian) {b : ℝ}
    (hb : 0 ≤ b) (heig : ∀ k, |hH.eigenvalues k| ≤ b) : ‖H‖ ≤ b := by
  let U : Matrix.unitaryGroup I ℂ := hH.eigenvectorUnitary
  let Ustar : Matrix.unitaryGroup I ℂ := ⟨U.valᴴ, by
    rw [Matrix.mem_unitaryGroup_iff']
    change U.valᴴᴴ * U.valᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp U.property⟩
  have hspec : H = U.val * diagonal (fun k => (hH.eigenvalues k : ℂ)) * Ustar.val :=
    hH.spectral_theorem
  rw [hspec, l2_opNorm_mul_unitary_right, l2_opNorm_mul_unitary_left, Matrix.l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg hb]
  intro k
  simpa [Complex.norm_real, Real.norm_eq_abs] using heig k

/-- Hermitian perturbation (Weyl): if `H` is Hermitian with `‖H‖ ≤ r`, then
`(r • 1 - H).PosSemidef` and `(H + r • 1).PosSemidef`. -/
theorem hermitian_posSemidef_of_l2_opNorm_le {H : CMatrix I I} (hH : H.IsHermitian) {r : ℝ}
    (hr : ‖H‖ ≤ r) :
    (r • (1 : CMatrix I I) - H).PosSemidef ∧ (H + r • (1 : CMatrix I I)).PosSemidef := by
  have hnorm_bound : ∀ v : I → ℂ, |(star v ⬝ᵥ (H *ᵥ v)).re| ≤ r * ‖WithLp.toLp 2 v‖ ^ 2 := fun v => by
    let w : EuclideanSpace ℂ I := WithLp.toLp 2 v
    let Hw : EuclideanSpace ℂ I := WithLp.toLp 2 (H *ᵥ w.ofLp)
    have hinner : star v ⬝ᵥ (H *ᵥ v) = @inner ℂ _ _ w Hw := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have h1 : |(star v ⬝ᵥ (H *ᵥ v)).re| ≤ ‖@inner ℂ _ _ w Hw‖ := by
      rw [← hinner]; exact Complex.abs_re_le_norm _
    have h2 : ‖@inner ℂ _ _ w Hw‖ ≤ ‖w‖ * ‖Hw‖ := norm_inner_le_norm w Hw
    have h3 : ‖Hw‖ ≤ ‖H‖ * ‖w‖ := l2_opNorm_mulVec_le H w
    calc |(star v ⬝ᵥ (H *ᵥ v)).re|
        ≤ ‖w‖ * (‖H‖ * ‖w‖) := h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg w)))
      _ = ‖H‖ * ‖w‖ ^ 2 := by ring
      _ ≤ r * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hr (sq_nonneg _)
  have hv_dot : ∀ v : I → ℂ, star v ⬝ᵥ v = ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) := fun v => by
    rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by simp [Complex.conj_mul']
  have hH_im : ∀ v : I → ℂ, (star v ⬝ᵥ (H *ᵥ v)).im = 0 := fun v => by
    have hconj : star (star v ⬝ᵥ (H *ᵥ v)) = star v ⬝ᵥ (H *ᵥ v) := by
      calc star (star v ⬝ᵥ (H *ᵥ v))
          = ∑ i : I, (∑ j : I, star (v j) * star (H i j)) * v i := by
            simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', star_star, Pi.star_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_comm]
            congr 1; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        _ = ∑ i : I, ∑ j : I, star (v j) * (star (H i j) * v i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : I, ∑ i : I, star (v j) * (H j i * v i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            have hij : star (H i j) = H j i := by
              have := congrFun (congrFun hH.eq j) i
              simpa [Matrix.conjTranspose_apply] using this
            rw [hij]
        _ = star v ⬝ᵥ (H *ᵥ v) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    have := congrArg Complex.im hconj
    simp at this
    linarith
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.IsHermitian, hH.eq], fun v => ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      hv_dot, Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, hH_im v]
    exact ⟨by linarith [(abs_le.mp (hnorm_bound v)).2], by simp⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.IsHermitian, hH.eq], fun v => ?_⟩
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
      hv_dot, Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, hH_im v]
    exact ⟨by linarith [(abs_le.mp (hnorm_bound v)).1], by simp⟩

/-- Weyl sandwich perturbation for Hermitian matrices. -/
theorem hermitian_sandwich_perturb {A Ahat : CMatrix I I} (hA : A.IsHermitian)
    (hAhat : Ahat.IsHermitian) {a b ε : ℝ}
    (hlo : (A - a • (1 : CMatrix I I)).PosSemidef)
    (hhi : (b • (1 : CMatrix I I) - A).PosSemidef)
    (herr : ‖Ahat - A‖ ≤ ε) :
    (Ahat - (a - ε) • (1 : CMatrix I I)).PosSemidef ∧
    ((b + ε) • (1 : CMatrix I I) - Ahat).PosSemidef := by
  have hdiff := hermitian_posSemidef_of_l2_opNorm_le (hAhat.sub hA) herr
  constructor
  · have heq : Ahat - (a - ε) • (1 : CMatrix I I) =
        (A - a • (1 : CMatrix I I)) + ((Ahat - A) + ε • (1 : CMatrix I I)) := by
      rw [sub_smul]; abel
    rw [heq]; exact hlo.add hdiff.2
  · have heq : (b + ε) • (1 : CMatrix I I) - Ahat =
        (b • (1 : CMatrix I I) - A) + (ε • (1 : CMatrix I I) - (Ahat - A)) := by
      rw [add_smul]; abel
    rw [heq]; exact hhi.add hdiff.1

/-- Simultaneous reindexing preserves L2 operator norm. -/
theorem l2_opNorm_reindex (e : I ≃ J) (M : CMatrix I I) :
    ‖Matrix.reindex e e M‖ = ‖M‖ := by
  let P : EuclideanSpace ℂ I → EuclideanSpace ℂ J := fun u => WithLp.toLp 2 (fun j => u (e.symm j))
  let Q : EuclideanSpace ℂ J → EuclideanSpace ℂ I := fun v => WithLp.toLp 2 (fun i => v (e i))
  have hP_norm : ∀ u, ‖P u‖ = ‖u‖ := fun u => by
    have hsq : ‖P u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Equiv.sum_comp e.symm fun i => ‖u i‖ ^ 2
    nlinarith [norm_nonneg (P u), norm_nonneg u]
  have hQ_norm : ∀ v, ‖Q v‖ = ‖v‖ := fun v => by
    have hsq : ‖Q v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Equiv.sum_comp e fun j => ‖v j‖ ^ 2
    nlinarith [norm_nonneg (Q v), norm_nonneg v]
  have hcomp : ∀ v : EuclideanSpace ℂ J,
      WithLp.toLp 2 ((Matrix.reindex e e M) *ᵥ v.ofLp) = P (WithLp.toLp 2 (M *ᵥ (Q v).ofLp)) := fun v => by
    ext j
    change ((Matrix.reindex e e M) *ᵥ v.ofLp) j = (M *ᵥ (Q v).ofLp) (e.symm j)
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, Q]
    exact (Equiv.sum_comp e fun k => M (e.symm j) (e.symm k) * v k).symm.trans (by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp)
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun v => ?_
    change ‖WithLp.toLp 2 ((Matrix.reindex e e M) *ᵥ v.ofLp)‖ ≤ ‖M‖ * ‖v‖
    rw [hcomp v, hP_norm, ← hQ_norm v]
    exact l2_opNorm_mulVec_le M (Q v)
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (Matrix.reindex e e M)) fun u => ?_
    change ‖WithLp.toLp 2 (M *ᵥ u.ofLp)‖ ≤ ‖Matrix.reindex e e M‖ * ‖u‖
    have hQP : Q (P u) = u := by ext i; simp [P, Q]
    have h1 : ‖WithLp.toLp 2 (M *ᵥ u.ofLp)‖ = ‖WithLp.toLp 2 ((Matrix.reindex e e M) *ᵥ (P u).ofLp)‖ := by
      rw [hcomp (P u), hQP, hP_norm]
    rw [h1, ← hP_norm u]
    exact l2_opNorm_mulVec_le (Matrix.reindex e e M) (P u)

/-- If `A` is PSD and `A.trace.re ≤ T`, then `(T • 1 - A).PosSemidef` and `‖A‖ ≤ T`. -/
theorem posSemidef_le_trace_smul_one {A : CMatrix I I} (hA : A.PosSemidef) {T : ℝ}
    (hT : A.trace.re ≤ T) :
    (T • (1 : CMatrix I I) - A).PosSemidef ∧ ‖A‖ ≤ T := by
  have hH : A.IsHermitian := hA.isHermitian
  have heig_nn : ∀ k, 0 ≤ hH.eigenvalues k := fun k => hA.eigenvalues_nonneg k
  let U : Matrix.unitaryGroup I ℂ := hH.eigenvectorUnitary
  have hUU' : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hUU : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hspec : A = U.val * diagonal (fun k => (hH.eigenvalues k : ℂ)) * U.valᴴ :=
    hH.spectral_theorem
  have htr : ∑ k : I, hH.eigenvalues k = A.trace.re := by
    have h1 : A.trace = ∑ k : I, (hH.eigenvalues k : ℂ) := by
      calc A.trace
          = (U.val * diagonal (fun k => (hH.eigenvalues k : ℂ)) * U.valᴴ).trace := congrArg Matrix.trace hspec
        _ = (U.valᴴ * U.val * diagonal (fun k => (hH.eigenvalues k : ℂ))).trace := Matrix.trace_mul_cycle _ _ _
        _ = (diagonal (fun k => (hH.eigenvalues k : ℂ))).trace := by rw [hUU', Matrix.one_mul]
        _ = ∑ k : I, (hH.eigenvalues k : ℂ) := Matrix.trace_diagonal _
    have hre := congrArg Complex.re h1
    simpa using hre.symm
  have heig_le : ∀ k, hH.eigenvalues k ≤ T := fun k => by
    have hk : hH.eigenvalues k ≤ ∑ j : I, hH.eigenvalues j :=
      Finset.single_le_sum (fun j _ => heig_nn j) (Finset.mem_univ k)
    linarith
  have hT_nn : 0 ≤ T := by
    have hsum_nn : 0 ≤ ∑ j : I, hH.eigenvalues j := Finset.sum_nonneg fun j _ => heig_nn j
    linarith
  constructor
  · have h1 : T • (1 : CMatrix I I) - A =
        U.val * diagonal (fun k => ((T - hH.eigenvalues k : ℝ) : ℂ)) * U.valᴴ := by
      have hdiag : diagonal (fun k : I => ((T - hH.eigenvalues k : ℝ) : ℂ)) =
          T • (1 : CMatrix I I) - diagonal (fun k : I => (hH.eigenvalues k : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
      rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hUU, ← hspec]
    rw [h1, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hd : (diagonal (fun k : I => ((T - hH.eigenvalues k : ℝ) : ℂ))).PosSemidef :=
      Matrix.PosSemidef.diagonal fun k => Complex.zero_le_real.mpr (sub_nonneg.mpr (heig_le k))
    refine ⟨?_, fun v => ?_⟩
    · simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hd.isHermitian.eq, Matrix.mul_assoc]
    · have hq : star v ⬝ᵥ ((U.val * diagonal (fun k => ((T - hH.eigenvalues k : ℝ) : ℂ)) * U.valᴴ) *ᵥ v) =
          star (U.valᴴ *ᵥ v) ⬝ᵥ (diagonal (fun k => ((T - hH.eigenvalues k : ℝ) : ℂ)) *ᵥ (U.valᴴ *ᵥ v)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [hq]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hd).2 (U.valᴴ *ᵥ v)
  · exact hermitian_l2_opNorm_le_of_eigenvalues hH hT_nn fun k => by
      rw [abs_of_nonneg (heig_nn k)]; exact heig_le k

end OperatorNormBridges

/-! ### Section 2: Physical Currents `(R, A_B, S_B)` and Formed-Domain Bounds -/

section PhysicalCurrents

/-- Physical current `R = Fᴴ F = diag(r)` on `Fin N`. -/
def physCurrentR {N : ℕ} (κ : ℝ) (s : spectralBoxEvent (opWeights (N := N) κ)) :
    CMatrix (Fin N) (Fin N) :=
  (squareFrame (opWeights (N := N) κ s))ᴴ * squareFrame (opWeights (N := N) κ s)

/-- Physical current `A_B = (F B)ᴴ (F B) = Bᴴ R B` on `Fin N`. -/
def physCurrentA {N : ℕ} (κ : ℝ)
    (q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2)) :
    CMatrix (Fin N) (Fin N) :=
  let F := squareFrame (opWeights (N := N) κ q.1)
  let B := opSafeBasis q.2
  (F * B)ᴴ * (F * B)

/-- Physical current `S_B = (F B)ᴴ F = Bᴴ R` on `Fin N`. -/
def physCurrentS {N : ℕ} (κ : ℝ)
    (q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2)) :
    CMatrix (Fin N) (Fin N) :=
  let F := squareFrame (opWeights (N := N) κ q.1)
  let B := opSafeBasis q.2
  (F * B)ᴴ * F

theorem physCurrentR_eq_diagonal {N : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (s : spectralBoxEvent (opWeights (N := N) κ)) :
    physCurrentR κ s = diagonal (fun i => (opWeights (N := N) κ s i : ℂ)) :=
  opSquareFrame_gram _ (opWeights_nonneg hκ s)

theorem physCurrentR_isHermitian {N : ℕ} (κ : ℝ)
    (s : spectralBoxEvent (opWeights (N := N) κ)) :
    (physCurrentR κ s).IsHermitian :=
  (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian

theorem physCurrentA_isHermitian {N : ℕ} (κ : ℝ)
    (q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2)) :
    (physCurrentA κ q).IsHermitian :=
  (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian

theorem physCurrent_exposure_eq {N : ℕ} (κ : ℝ)
    (q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2)) :
    canonicalFullGramUnitary (squareFrame (opWeights (N := N) κ q.1)) (opSafeBasis q.2) =
      (CFC.sqrt (physCurrentA κ q))⁻¹ * physCurrentS κ q * (CFC.sqrt (physCurrentR κ q.1))⁻¹ :=
  rfl

/-- **Formed-Domain Physical Current Bounds:**
on any formed sample `q ∈ E_op` (`q.1 ∈ spectralBoxEvent`, `q.2 ∈ formation r g T`),
`(1/2) I ≤ R ≤ (3/2) I`, `g I ≤ A_B ≤ T I`, and `‖S_B‖ ≤ √(3 T / 2) ≤ T + 2`. -/
theorem formed_physical_current_bounds {N : ℕ} {κ g T : ℝ} (hκ : 0 < κ) (hg : 0 < g)
    (q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2))
    (hq : q.2 ∈ formation (opWeights (N := N) κ q.1) g T) :
    let R := physCurrentR κ q.1
    let A := physCurrentA κ q
    let S := physCurrentS κ q
    (R - (1 / 2 : ℝ) • (1 : CMatrix (Fin N) (Fin N))).PosSemidef ∧
    ((3 / 2 : ℝ) • (1 : CMatrix (Fin N) (Fin N)) - R).PosSemidef ∧
    ‖R‖ ≤ 3 / 2 ∧
    (A - g • (1 : CMatrix (Fin N) (Fin N))).PosSemidef ∧
    (T • (1 : CMatrix (Fin N) (Fin N)) - A).PosSemidef ∧
    ‖A‖ ≤ T ∧
    ‖S‖ ≤ Real.sqrt (3 * T / 2) ∧
    ‖S‖ ≤ T + 2 := by
  intro R A S
  have hR_diag : R = diagonal (fun i => (opWeights (N := N) κ q.1 i : ℂ)) :=
    physCurrentR_eq_diagonal hκ q.1
  have hbox := q.1.property
  have hR_lo : (R - (1 / 2 : ℝ) • (1 : CMatrix (Fin N) (Fin N))).PosSemidef := by
    have heq : R - (1 / 2 : ℝ) • (1 : CMatrix (Fin N) (Fin N)) =
        diagonal (fun i => ((opWeights (N := N) κ q.1 i - 1 / 2 : ℝ) : ℂ)) := by
      rw [hR_diag]; ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
    rw [heq]
    exact Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (sub_nonneg.mpr (hbox i).1)
  have hR_hi : ((3 / 2 : ℝ) • (1 : CMatrix (Fin N) (Fin N)) - R).PosSemidef := by
    have heq : (3 / 2 : ℝ) • (1 : CMatrix (Fin N) (Fin N)) - R =
        diagonal (fun i => ((3 / 2 - opWeights (N := N) κ q.1 i : ℝ) : ℂ)) := by
      rw [hR_diag]; ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
    rw [heq]
    exact Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (sub_nonneg.mpr (hbox i).2)
  have hR_norm : ‖R‖ ≤ 3 / 2 := by
    rw [hR_diag, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    have hi0 : 0 ≤ opWeights (N := N) κ q.1 i := by linarith [(hbox i).1]
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hi0] using (hbox i).2
  have hB_eq : opSafeBasis q.2 = basisBlock q.2 :=
    opSafeBasis_eq_on_formation (opWeights_nonneg hκ q.1) hg hq
  have hgrams := (formation_iff_grams (opWeights (N := N) κ q.1) (opWeights_nonneg hκ q.1)
    q.2 hg.le T).mp hq
  have hA_eq : A = (basisBlock q.2)ᴴ * diagonal (fun i => (opWeights (N := N) κ q.1 i : ℂ)) * basisBlock q.2 := by
    dsimp only [A, physCurrentA]
    rw [hB_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (squareFrame _ )ᴴ,
      opSquareFrame_gram _ (opWeights_nonneg hκ q.1), Matrix.mul_assoc]
  have hA_lo : (A - g • (1 : CMatrix (Fin N) (Fin N))).PosSemidef := by
    rw [hA_eq]; exact hgrams.1
  have hA_psd : A.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  have hC_psd : ((codeBlock q.2)ᴴ * diagonal (fun i => (opWeights (N := N) κ q.1 i : ℂ)) * codeBlock q.2).PosSemidef := by
    have h1 : ((codeBlock q.2)ᴴ * diagonal (fun i => (opWeights (N := N) κ q.1 i : ℂ)) * codeBlock q.2 -
        g • (1 : CMatrix (Fin 2) (Fin 2))).PosSemidef := hgrams.2.1
    have h2 : (g • (1 : CMatrix (Fin 2) (Fin 2))).PosSemidef := Matrix.PosSemidef.one.smul hg.le
    simpa using h1.add h2
  have hC_tr_nn : 0 ≤ ((codeBlock q.2)ᴴ * diagonal (fun i => (opWeights (N := N) κ q.1 i : ℂ)) * codeBlock q.2).trace.re :=
    (RCLike.nonneg_iff.mp hC_psd.trace_nonneg).1
  have hA_tr : A.trace.re ≤ T := by
    have hsum_le : ((basisBlock q.2)ᴴ * diagonal (fun i => (opWeights (N := N) κ q.1 i : ℂ)) * basisBlock q.2).trace.re +
        ((codeBlock q.2)ᴴ * diagonal (fun i => (opWeights (N := N) κ q.1 i : ℂ)) * codeBlock q.2).trace.re ≤ T :=
      hgrams.2.2
    rw [hA_eq]; linarith
  obtain ⟨hA_hi, hA_norm⟩ := posSemidef_le_trace_smul_one hA_psd hA_tr
  have hT_nn : 0 ≤ T := (norm_nonneg A).trans hA_norm
  have hF_norm : ‖squareFrame (opWeights (N := N) κ q.1)‖ ≤ Real.sqrt (3 / 2) := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (squareFrame (opWeights (N := N) κ q.1))
    have h2 : ‖squareFrame (opWeights (N := N) κ q.1)‖ ^ 2 ≤ 3 / 2 := by
      have : ‖squareFrame (opWeights (N := N) κ q.1)‖ ^ 2 = ‖R‖ := by
        rw [sq, ← h1]; rfl
      linarith
    exact (Real.le_sqrt (norm_nonneg _) (by norm_num)).mpr h2
  have hGB_norm : ‖squareFrame (opWeights (N := N) κ q.1) * opSafeBasis q.2‖ ≤ Real.sqrt T := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self
      (squareFrame (opWeights (N := N) κ q.1) * opSafeBasis q.2)
    have h2 : ‖squareFrame (opWeights (N := N) κ q.1) * opSafeBasis q.2‖ ^ 2 ≤ T := by
      have : ‖squareFrame (opWeights (N := N) κ q.1) * opSafeBasis q.2‖ ^ 2 = ‖A‖ := by
        rw [sq, ← h1]; rfl
      linarith
    exact (Real.le_sqrt (norm_nonneg _) hT_nn).mpr h2
  have hS_norm : ‖S‖ ≤ Real.sqrt (3 * T / 2) := by
    dsimp only [S, physCurrentS]
    calc ‖(squareFrame (opWeights (N := N) κ q.1) * opSafeBasis q.2)ᴴ *
            squareFrame (opWeights (N := N) κ q.1)‖
        ≤ ‖(squareFrame (opWeights (N := N) κ q.1) * opSafeBasis q.2)ᴴ‖ *
            ‖squareFrame (opWeights (N := N) κ q.1)‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖squareFrame (opWeights (N := N) κ q.1) * opSafeBasis q.2‖ *
            ‖squareFrame (opWeights (N := N) κ q.1)‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ Real.sqrt T * Real.sqrt (3 / 2) :=
          mul_le_mul hGB_norm hF_norm (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (3 * T / 2) := by rw [← Real.sqrt_mul hT_nn]; congr 1; ring
  have hS_lin : Real.sqrt (3 * T / 2) ≤ T + 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  exact ⟨hR_lo, hR_hi, hR_norm, hA_lo, hA_hi, hA_norm, hS_norm, hS_norm.trans hS_lin⟩

end PhysicalCurrents

/-! ### Section 3: Exact `3N² + N` Coordinate Layout, Left-Closed Floor Binning, and Decoding -/

section CoordinateBinning

/-- Exact `3N² + N` real coordinates of `(R, A_B, S_B)`:
- `N` diagonal real entries of `R`,
- `N` diagonal real entries of Hermitian `A_B`,
- `N(N-1)/2` real and `N(N-1)/2` imaginary strictly upper-triangular entries of `A_B`,
- `N²` real and `N²` imaginary entries of complex `S_B`. -/
inductive CurrentCoord (N : ℕ) where
  | diagR (i : Fin N)
  | diagA (i : Fin N)
  | offReA (i j : Fin N) (h : i < j)
  | offImA (i j : Fin N) (h : i < j)
  | reS (i j : Fin N)
  | imS (i j : Fin N)
  deriving DecidableEq

/-- Explicit equivalence of `CurrentCoord N` with a finite sum of `Fin` / subtype types. -/
def currentCoordEquiv (N : ℕ) :
    CurrentCoord N ≃
      (Fin N ⊕ Fin N) ⊕
      ({p : Fin N × Fin N // p.1 < p.2} ⊕ {p : Fin N × Fin N // p.1 < p.2}) ⊕
      ((Fin N × Fin N) ⊕ (Fin N × Fin N)) where
  toFun
    | .diagR i => .inl (.inl i)
    | .diagA i => .inl (.inr i)
    | .offReA i j h => .inr (.inl (.inl ⟨(i, j), h⟩))
    | .offImA i j h => .inr (.inl (.inr ⟨(i, j), h⟩))
    | .reS i j => .inr (.inr (.inl (i, j)))
    | .imS i j => .inr (.inr (.inr (i, j)))
  invFun
    | .inl (.inl i) => .diagR i
    | .inl (.inr i) => .diagA i
    | .inr (.inl (.inl ⟨(i, j), h⟩)) => .offReA i j h
    | .inr (.inl (.inr ⟨(i, j), h⟩)) => .offImA i j h
    | .inr (.inr (.inl (i, j))) => .reS i j
    | .inr (.inr (.inr (i, j))) => .imS i j
  left_inv c := by cases c <;> rfl
  right_inv x := by rcases x with (i | i) | ((⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩) | (⟨i, j⟩ | ⟨i, j⟩)) <;> rfl

instance (N : ℕ) : Fintype (CurrentCoord N) :=
  Fintype.ofEquiv _ (currentCoordEquiv N).symm

/-- Exact coordinate count: `|{p : Fin N × Fin N // p.1 < p.2}| * 2 + N = N²`. -/
private lemma two_mul_card_lt_add (N : ℕ) :
    2 * Fintype.card {p : Fin N × Fin N // p.1 < p.2} + N = N ^ 2 := by
  have hpart : Fintype.card (Fin N × Fin N) =
      Fintype.card {p : Fin N × Fin N // p.1 < p.2} +
      Fintype.card {p : Fin N × Fin N // p.1 = p.2} +
      Fintype.card {p : Fin N × Fin N // p.2 < p.1} := by
    let e : (Fin N × Fin N) ≃
        ({p : Fin N × Fin N // p.1 < p.2} ⊕ {p : Fin N × Fin N // p.1 = p.2}) ⊕
        {p : Fin N × Fin N // p.2 < p.1} :=
      { toFun := fun p =>
          if h1 : p.1 < p.2 then .inl (.inl ⟨p, h1⟩)
          else if h2 : p.1 = p.2 then .inl (.inr ⟨p, h2⟩)
          else .inr ⟨p, lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)⟩
        invFun := fun x => match x with
          | .inl (.inl q) => q.1
          | .inl (.inr q) => q.1
          | .inr q => q.1
        left_inv := fun p => by
          by_cases h1 : p.1 < p.2
          · simp [h1]
          · by_cases h2 : p.1 = p.2 <;> simp [h1, h2]
        right_inv := fun x => by
          rcases x with (⟨p, h1⟩ | ⟨p, h2⟩) | ⟨p, h3⟩
          · simp [h1]
          · simp [h2]
          · have h1 : ¬ p.1 < p.2 := not_lt_of_gt h3
            have h2 : p.1 ≠ p.2 := ne_of_gt h3
            simp [h1, h2] }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum]
  have hsymm : Fintype.card {p : Fin N × Fin N // p.2 < p.1} =
      Fintype.card {p : Fin N × Fin N // p.1 < p.2} :=
    Fintype.card_congr
      { toFun := fun ⟨p, h⟩ => ⟨(p.2, p.1), h⟩
        invFun := fun ⟨p, h⟩ => ⟨(p.2, p.1), h⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hdiag : Fintype.card {p : Fin N × Fin N // p.1 = p.2} = N := by
    have heq : Fintype.card {p : Fin N × Fin N // p.1 = p.2} = Fintype.card (Fin N) :=
      Fintype.card_congr
        { toFun := fun ⟨p, _⟩ => p.1
          invFun := fun i => ⟨(i, i), rfl⟩
          left_inv := fun ⟨⟨i, j⟩, h⟩ => by
            dsimp only at h
            subst h
            rfl
          right_inv := fun _ => rfl }
    rw [heq, Fintype.card_fin]
  rw [Fintype.card_prod, Fintype.card_fin, hsymm, hdiag] at hpart
  have hsq : N * N = N ^ 2 := (sq N).symm
  omega

/-- Exact count of real binned coordinates: `3 N² + N`. -/
theorem card_currentCoord (N : ℕ) : Fintype.card (CurrentCoord N) = 3 * N ^ 2 + N := by
  rw [Fintype.card_congr (currentCoordEquiv N)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h := two_mul_card_lt_add N
  have hsq : N * N = N ^ 2 := (sq N).symm
  omega

/-- Extract each of the `3N² + N` real coordinates from `(R, A, S)`. -/
def extractCurrentCoord {N : ℕ} (R A S : CMatrix (Fin N) (Fin N)) : CurrentCoord N → ℝ
  | .diagR i => (R i i).re
  | .diagA i => (A i i).re
  | .offReA i j _ => (A i j).re
  | .offImA i j _ => (A i j).im
  | .reS i j => (S i j).re
  | .imS i j => (S i j).im

/-- Left-closed floor binning `⌊x / δ⌋` matching `check_canonical_current_bins.py`. -/
def binCoord (δ : ℚ) (x : ℝ) : ℤ := ⌊x / (δ : ℝ)⌋

/-- Exact rational midpoint `(d + 1/2) * δ` of bin `d`. -/
def binCenter (δ : ℚ) (d : ℤ) : ℚ := δ * ((d : ℚ) + 1 / 2)

theorem measurable_binCoord (δ : ℚ) : Measurable (binCoord δ) :=
  Int.measurable_floor.comp (measurable_id.div_const (δ : ℝ))

theorem abs_binCenter_sub_le {δ : ℚ} (hδ : 0 < δ) (x : ℝ) :
    |((binCenter δ (binCoord δ x) : ℚ) : ℝ) - x| ≤ (δ : ℝ) / 2 := by
  have hδR : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr hδ
  have hlo : ((binCoord δ x : ℤ) : ℝ) ≤ x / (δ : ℝ) := Int.floor_le (x / (δ : ℝ))
  have hhi : x / (δ : ℝ) < ((binCoord δ x : ℤ) : ℝ) + 1 := Int.lt_floor_add_one (x / (δ : ℝ))
  have hlo' : ((binCoord δ x : ℤ) : ℝ) * (δ : ℝ) ≤ x := (le_div_iff₀ hδR).mp hlo
  have hhi' : x < (((binCoord δ x : ℤ) : ℝ) + 1) * (δ : ℝ) := (div_lt_iff₀ hδR).mp hhi
  have hc : ((binCenter δ (binCoord δ x) : ℚ) : ℝ) =
      (δ : ℝ) * (((binCoord δ x : ℤ) : ℝ) + 1 / 2) := by
    unfold binCenter; push_cast; ring
  rw [hc, abs_le]
  constructor <;> linarith

/-- Exact integer digit bound `|⌊x / δ⌋| ≤ ⌈cap / δ⌉` for every `x ∈ [-cap, cap]`
(including negative values and exact bin boundaries). -/
theorem abs_binCoord_le {δ cap : ℚ} (hδ : 0 < δ) {x : ℝ} (hx : |x| ≤ (cap : ℝ)) :
    |binCoord δ x| ≤ (Nat.ceil (cap / δ) : ℤ) := by
  have hδR : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr hδ
  have hceil : (cap : ℝ) / (δ : ℝ) ≤ ((Nat.ceil (cap / δ) : ℕ) : ℝ) := by
    have hq : cap / δ ≤ (Nat.ceil (cap / δ) : ℚ) := Nat.le_ceil (cap / δ)
    have hr : ((cap / δ : ℚ) : ℝ) ≤ ((Nat.ceil (cap / δ) : ℚ) : ℝ) := by exact_mod_cast hq
    simpa [Rat.cast_div] using hr
  have hxb := abs_le.mp hx
  have hdiv_lo : -((Nat.ceil (cap / δ) : ℕ) : ℝ) ≤ x / (δ : ℝ) := by
    have h1 : -(cap : ℝ) / (δ : ℝ) ≤ x / (δ : ℝ) := div_le_div_of_nonneg_right hxb.1 hδR.le
    rw [neg_div] at h1
    linarith
  have hdiv_hi : x / (δ : ℝ) ≤ ((Nat.ceil (cap / δ) : ℕ) : ℝ) :=
    (div_le_div_of_nonneg_right hxb.2 hδR.le).trans hceil
  rw [abs_le]
  constructor
  · have h1 : ((-(Nat.ceil (cap / δ) : ℤ) : ℤ) : ℝ) ≤ x / (δ : ℝ) := by
      simpa using hdiv_lo
    exact Int.le_floor.mpr h1
  · have h1 : ((binCoord δ x : ℤ) : ℝ) ≤ ((Nat.ceil (cap / δ) : ℤ) : ℝ) :=
      (Int.floor_le (x / (δ : ℝ))).trans (by simpa using hdiv_hi)
    exact_mod_cast h1

/-- Pure-digit encoding of `(R, A, S)` into `3N² + N` integer bin indices. -/
def encodeCurrentDigits {N : ℕ} (δ : ℚ) (R A S : CMatrix (Fin N) (Fin N)) :
    CurrentCoord N → ℤ :=
  fun c => binCoord δ (extractCurrentCoord R A S c)

/-- Pure-digit rational-complex decoding of diagonal `R̂` (Hermitian & diagonal by construction). -/
def decodeR {N : ℕ} (δ : ℚ) (digits : CurrentCoord N → ℤ) : CMatrix (Fin N) (Fin N) :=
  diagonal fun i => ((binCenter δ (digits (.diagR i)) : ℚ) : ℂ)

/-- Pure-digit rational-complex decoding of Hermitian `Â` from upper-triangular bins
(strictly Hermitian by construction for every digit vector). -/
def decodeA {N : ℕ} (δ : ℚ) (digits : CurrentCoord N → ℤ) : CMatrix (Fin N) (Fin N) :=
  fun i j =>
    if h1 : i = j then
      ((binCenter δ (digits (.diagA i)) : ℚ) : ℂ)
    else if h2 : i < j then
      ((binCenter δ (digits (.offReA i j h2)) : ℚ) : ℂ) +
        Complex.I * ((binCenter δ (digits (.offImA i j h2)) : ℚ) : ℂ)
    else
      have h3 : j < i := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1)
      ((binCenter δ (digits (.offReA j i h3)) : ℚ) : ℂ) -
        Complex.I * ((binCenter δ (digits (.offImA j i h3)) : ℚ) : ℂ)

/-- Pure-digit rational-complex decoding of complex `Ŝ`. -/
def decodeS {N : ℕ} (δ : ℚ) (digits : CurrentCoord N → ℤ) : CMatrix (Fin N) (Fin N) :=
  fun i j =>
    ((binCenter δ (digits (.reS i j)) : ℚ) : ℂ) +
      Complex.I * ((binCenter δ (digits (.imS i j)) : ℚ) : ℂ)

theorem decodeR_isHermitian {N : ℕ} (δ : ℚ) (digits : CurrentCoord N → ℤ) :
    (decodeR δ digits).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [decodeR]
  · simp [decodeR, hij, Ne.symm hij]

theorem decodeA_isHermitian {N : ℕ} (δ : ℚ) (digits : CurrentCoord N → ℤ) :
    (decodeA δ digits).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, decodeA]
  by_cases h1 : i = j
  · subst h1; simp
  · by_cases h2 : i < j
    · have h1' : j ≠ i := Ne.symm h1
      have h2' : ¬ j < i := not_lt_of_gt h2
      simp [h1, h1', h2, h2', sub_eq_add_neg]
    · have h3 : j < i := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1)
      have h1' : j ≠ i := Ne.symm h1
      simp [h1, h1', h2, h3, sub_eq_add_neg]

private lemma norm_complex_sub_le {a b : ℝ} {z : ℂ} {ε : ℝ}
    (ha : |a - z.re| ≤ ε) (hb : |b - z.im| ≤ ε) :
    ‖((a : ℂ) + Complex.I * (b : ℂ)) - z‖ ≤ 2 * ε := by
  have hre : (((a : ℂ) + Complex.I * (b : ℂ)) - z).re = a - z.re := by simp
  have him : (((a : ℂ) + Complex.I * (b : ℂ)) - z).im = b - z.im := by simp
  have h1 := Complex.norm_le_abs_re_add_abs_im (((a : ℂ) + Complex.I * (b : ℂ)) - z)
  rw [hre, him] at h1
  linarith

/-- **Uniform Operator-Norm Decoding Error Theorem:**
for any diagonal real `R`, Hermitian `A`, and complex `S` on `Fin N`, the pure-digit decoders
`decodeR`, `decodeA`, `decodeS` satisfy `‖R̂ - R‖ ≤ N δ`, `‖Â - A‖ ≤ N δ`, `‖Ŝ - S‖ ≤ N δ`
(and hence `≤ 2 N δ`). -/
theorem decode_current_opNorm_errors {N : ℕ} {δ : ℚ} (hδ : 0 < δ)
    {r : Fin N → ℝ} {A S : CMatrix (Fin N) (Fin N)} (hA : A.IsHermitian) :
    let R : CMatrix (Fin N) (Fin N) := diagonal fun i => (r i : ℂ)
    let d := encodeCurrentDigits δ R A S
    ‖decodeR δ d - R‖ ≤ (N : ℝ) * (δ : ℝ) ∧
    ‖decodeA δ d - A‖ ≤ (N : ℝ) * (δ : ℝ) ∧
    ‖decodeS δ d - S‖ ≤ (N : ℝ) * (δ : ℝ) := by
  intro R d
  have hδR : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr hδ
  refine ⟨?_, ?_, ?_⟩
  · refine (l2_opNorm_le_card_mul_entry hδR.le fun i j => ?_).trans_eq (by simp)
    by_cases hij : i = j
    · subst hij
      have h1 : (decodeR δ d - R) i i =
          ((((binCenter δ (binCoord δ (r i)) : ℚ) : ℝ) - r i : ℝ) : ℂ) := by
        simp [decodeR, R, d, encodeCurrentDigits, extractCurrentCoord]
      rw [h1, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_binCenter_sub_le hδ (r i)).trans (by linarith)
    · simp [decodeR, R, hij, hδR.le]
  · refine (l2_opNorm_le_card_mul_entry hδR.le fun i j => ?_).trans_eq (by simp)
    by_cases h1 : i = j
    · subst h1
      have him0 : (A i i).im = 0 := by
        have hconj := congrFun (congrFun hA.eq i) i
        simp only [Matrix.conjTranspose_apply, Complex.star_def] at hconj
        have := congrArg Complex.im hconj
        simp at this; linarith
      have hsub : (decodeA δ d - A) i i =
          ((((binCenter δ (binCoord δ (A i i).re) : ℚ) : ℝ) - (A i i).re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [decodeA, d, encodeCurrentDigits, extractCurrentCoord]
        · simp [decodeA, him0]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_binCenter_sub_le hδ (A i i).re).trans (by linarith)
    · by_cases h2 : i < j
      · have heq : (decodeA δ d - A) i j =
            (((binCenter δ (binCoord δ (A i j).re) : ℚ) : ℝ) : ℂ) +
              Complex.I * (((binCenter δ (binCoord δ (A i j).im) : ℚ) : ℝ) : ℂ) - A i j := by
          simp [decodeA, h1, h2, d, encodeCurrentDigits, extractCurrentCoord]
        rw [heq]
        have := norm_complex_sub_le (z := A i j)
          (abs_binCenter_sub_le hδ (A i j).re) (abs_binCenter_sub_le hδ (A i j).im)
        linarith
      · have h3 : j < i := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1)
        have hAji : A i j = star (A j i) := by
          have := congrFun (congrFun hA.eq i) j
          simpa [Matrix.conjTranspose_apply] using this.symm
        have hre : (A i j).re = (A j i).re := by rw [hAji]; simp
        have him : (A i j).im = -(A j i).im := by rw [hAji]; simp
        have heq : (decodeA δ d - A) i j =
            (((binCenter δ (binCoord δ (A j i).re) : ℚ) : ℝ) : ℂ) +
              Complex.I * ((-(binCenter δ (binCoord δ (A j i).im) : ℚ) : ℝ) : ℂ) - A i j := by
          simp only [Matrix.sub_apply, decodeA, h1, h2, dite_false, d, encodeCurrentDigits,
            extractCurrentCoord]
          push_cast; ring
        rw [heq]
        have hre_bd : |((binCenter δ (binCoord δ (A j i).re) : ℚ) : ℝ) - (A i j).re| ≤ (δ : ℝ) / 2 := by
          rw [hre]; exact abs_binCenter_sub_le hδ (A j i).re
        have him_bd : |-((binCenter δ (binCoord δ (A j i).im) : ℚ) : ℝ) - (A i j).im| ≤ (δ : ℝ) / 2 := by
          rw [him, show -((binCenter δ (binCoord δ (A j i).im) : ℚ) : ℝ) - -(A j i).im =
            -(((binCenter δ (binCoord δ (A j i).im) : ℚ) : ℝ) - (A j i).im) by ring, abs_neg]
          exact abs_binCenter_sub_le hδ (A j i).im
        have := norm_complex_sub_le (z := A i j) hre_bd him_bd
        linarith
  · refine (l2_opNorm_le_card_mul_entry hδR.le fun i j => ?_).trans_eq (by simp)
    have heq : (decodeS δ d - S) i j =
        (((binCenter δ (binCoord δ (S i j).re) : ℚ) : ℝ) : ℂ) +
          Complex.I * (((binCenter δ (binCoord δ (S i j).im) : ℚ) : ℝ) : ℂ) - S i j := by
      simp [decodeS, d, encodeCurrentDigits, extractCurrentCoord]
    rw [heq]
    have := norm_complex_sub_le (z := S i j)
      (abs_binCenter_sub_le hδ (S i j).re) (abs_binCenter_sub_le hδ (S i j).im)
    linarith

/-- Finite syntactic digit box `CurrentCoord N → [-limit, limit]`. -/
abbrev FiniteDigitBox (N limit : ℕ) :=
  CurrentCoord N → Set.Icc (-(limit : ℤ)) (limit : ℤ)

/-- All `3N² + N` digits of a formed sample lie in `[-limit, limit]` for `limit = ⌈(T' + 2) / δ⌉`. -/
theorem formed_digits_mem_box {N : ℕ} {κ g T : ℝ} {T' δ : ℚ}
    (hκ : 0 < κ) (hg : 0 < g) (hTT' : T ≤ (T' : ℝ)) (hδ : 0 < δ)
    (q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2))
    (hq : q.2 ∈ formation (opWeights (N := N) κ q.1) g T) (c : CurrentCoord N) :
    encodeCurrentDigits δ (physCurrentR κ q.1) (physCurrentA κ q) (physCurrentS κ q) c ∈
      Set.Icc (-(Nat.ceil ((T' + 2) / δ) : ℤ)) (Nat.ceil ((T' + 2) / δ) : ℤ) := by
  obtain ⟨_, _, hR_n, _, _, hA_n, _, hS_n⟩ := formed_physical_current_bounds hκ hg q hq
  have hT_nn : 0 ≤ T := (norm_nonneg (physCurrentA κ q)).trans hA_n
  have hcoord : |extractCurrentCoord (physCurrentR κ q.1) (physCurrentA κ q) (physCurrentS κ q) c| ≤
      ((T' + 2 : ℚ) : ℝ) := by
    have hcap : T + 2 ≤ ((T' + 2 : ℚ) : ℝ) := by push_cast; linarith
    cases c with
    | diagR i =>
        calc |(physCurrentR κ q.1 i i).re| ≤ ‖physCurrentR κ q.1 i i‖ := Complex.abs_re_le_norm _
          _ ≤ ‖physCurrentR κ q.1‖ := norm_entry_le_l2_opNorm _ _ _
          _ ≤ 3 / 2 := hR_n
          _ ≤ ((T' + 2 : ℚ) : ℝ) := by linarith
    | diagA i =>
        calc |(physCurrentA κ q i i).re| ≤ ‖physCurrentA κ q i i‖ := Complex.abs_re_le_norm _
          _ ≤ ‖physCurrentA κ q‖ := norm_entry_le_l2_opNorm _ _ _
          _ ≤ T := hA_n
          _ ≤ ((T' + 2 : ℚ) : ℝ) := by linarith
    | offReA i j _ =>
        calc |(physCurrentA κ q i j).re| ≤ ‖physCurrentA κ q i j‖ := Complex.abs_re_le_norm _
          _ ≤ ‖physCurrentA κ q‖ := norm_entry_le_l2_opNorm _ _ _
          _ ≤ T := hA_n
          _ ≤ ((T' + 2 : ℚ) : ℝ) := by linarith
    | offImA i j _ =>
        calc |(physCurrentA κ q i j).im| ≤ ‖physCurrentA κ q i j‖ := Complex.abs_im_le_norm _
          _ ≤ ‖physCurrentA κ q‖ := norm_entry_le_l2_opNorm _ _ _
          _ ≤ T := hA_n
          _ ≤ ((T' + 2 : ℚ) : ℝ) := by linarith
    | reS i j =>
        calc |(physCurrentS κ q i j).re| ≤ ‖physCurrentS κ q i j‖ := Complex.abs_re_le_norm _
          _ ≤ ‖physCurrentS κ q‖ := norm_entry_le_l2_opNorm _ _ _
          _ ≤ T + 2 := hS_n
          _ ≤ ((T' + 2 : ℚ) : ℝ) := hcap
    | imS i j =>
        calc |(physCurrentS κ q i j).im| ≤ ‖physCurrentS κ q i j‖ := Complex.abs_im_le_norm _
          _ ≤ ‖physCurrentS κ q‖ := norm_entry_le_l2_opNorm _ _ _
          _ ≤ T + 2 := hS_n
          _ ≤ ((T' + 2 : ℚ) : ℝ) := hcap
  exact abs_le.mp (abs_binCoord_le hδ hcoord)

end CoordinateBinning

/-! ### Section 4: Formed Subtype Measure, Inclusion Transport, and Rational Conservative Budget -/

section FormedSubtype

set_option maxHeartbeats 1200000 in
local instance curMatrixMeas (P Q : Type*) : MeasurableSpace (CMatrix P Q) := borel _
local instance curMatrixBorel (P Q : Type*) : BorelSpace (CMatrix P Q) := ⟨rfl⟩

set_option maxHeartbeats 1200000

private lemma continuous_mat_mul {N : ℕ} :
    Continuous (fun p : CMatrix (Fin N) (Fin N) × CMatrix (Fin N) (Fin N) => p.1 * p.2) :=
  continuous_matrix fun i j => by
    simp only [Matrix.mul_apply]
    exact continuous_finset_sum _ fun k _ =>
      (continuous_fst.matrix_elem i k).mul (continuous_snd.matrix_elem k j)

private lemma continuous_mat_conjTranspose {N : ℕ} :
    Continuous (fun M : CMatrix (Fin N) (Fin N) => Mᴴ) :=
  continuous_matrix fun i j => continuous_star.comp (continuous_id.matrix_elem j i)

/-- Measurability of the physical current triple `(R, A_B, S_B)` on `H_op × Sample`. -/
theorem measurable_physCurrentR {N : ℕ} (κ : ℝ) :
    Measurable (fun q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2) =>
      physCurrentR κ q.1) := by
  have hF : Measurable (fun q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2) =>
      squareFrame (opWeights (N := N) κ q.1)) :=
    (opSquareFrame_measurable κ).comp (measurable_subtype_coe.comp measurable_fst)
  exact continuous_mat_mul.measurable.comp ((continuous_mat_conjTranspose.measurable.comp hF).prodMk hF)

theorem measurable_physCurrentA {N : ℕ} (κ : ℝ) :
    Measurable (fun q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2) =>
      physCurrentA κ q) := by
  have hF : Measurable (fun q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2) =>
      squareFrame (opWeights (N := N) κ q.1)) :=
    (opSquareFrame_measurable κ).comp (measurable_subtype_coe.comp measurable_fst)
  have hB : Measurable (fun q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2) =>
      opSafeBasis q.2) := opSafeBasis_measurable.comp measurable_snd
  have hFB := continuous_mat_mul.measurable.comp (hF.prodMk hB)
  exact continuous_mat_mul.measurable.comp ((continuous_mat_conjTranspose.measurable.comp hFB).prodMk hFB)

theorem measurable_physCurrentS {N : ℕ} (κ : ℝ) :
    Measurable (fun q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2) =>
      physCurrentS κ q) := by
  have hF : Measurable (fun q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2) =>
      squareFrame (opWeights (N := N) κ q.1)) :=
    (opSquareFrame_measurable κ).comp (measurable_subtype_coe.comp measurable_fst)
  have hB : Measurable (fun q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2) =>
      opSafeBasis q.2) := opSafeBasis_measurable.comp measurable_snd
  have hFB := continuous_mat_mul.measurable.comp (hF.prodMk hB)
  exact continuous_mat_mul.measurable.comp ((continuous_mat_conjTranspose.measurable.comp hFB).prodMk hF)

theorem measurable_encodeCurrentDigits {N : ℕ} (κ : ℝ) (δ : ℚ) :
    Measurable (fun q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2) =>
      encodeCurrentDigits δ (physCurrentR κ q.1) (physCurrentA κ q) (physCurrentS κ q)) := by
  refine measurable_pi_lambda _ fun c => (measurable_binCoord δ).comp ?_
  have hmR := measurable_physCurrentR (N := N) κ
  have hmA := measurable_physCurrentA (N := N) κ
  have hmS := measurable_physCurrentS (N := N) κ
  cases c with
  | diagR i => exact (Complex.continuous_re.comp (continuous_id.matrix_elem i i)).measurable.comp hmR
  | diagA i => exact (Complex.continuous_re.comp (continuous_id.matrix_elem i i)).measurable.comp hmA
  | offReA i j _ => exact (Complex.continuous_re.comp (continuous_id.matrix_elem i j)).measurable.comp hmA
  | offImA i j _ => exact (Complex.continuous_im.comp (continuous_id.matrix_elem i j)).measurable.comp hmA
  | reS i j => exact (Complex.continuous_re.comp (continuous_id.matrix_elem i j)).measurable.comp hmS
  | imS i j => exact (Complex.continuous_im.comp (continuous_id.matrix_elem i j)).measurable.comp hmS

/-- Formed-subtype probability measure transport: if `μ` is a probability measure on `Ω` with
`μ Eᶜ = 0` and `MeasurableSet E`, then `μ_* := μ.comap Subtype.val` on `{ω // ω ∈ E}` is a
probability measure whose pushforward along `Subtype.val` equals `μ` (zero second normalization). -/
theorem subtype_comap_map_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E) (hcompl : μ Eᶜ = 0) :
    let μ_sub : Measure {ω // ω ∈ E} := μ.comap Subtype.val
    IsProbabilityMeasure μ_sub ∧ μ_sub.map Subtype.val = μ := by
  intro μ_sub
  have hmap : μ_sub.map Subtype.val = μ := by
    have hrest : μ_sub.map Subtype.val = μ.restrict E := by
      ext s hs
      rw [Measure.map_apply measurable_subtype_coe hs,
        (MeasurableEmbedding.subtype_coe hE).comap_apply, Measure.restrict_apply hs]
      congr 1
      ext x
      simp [and_comm]
    rw [hrest]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl)
  have hprob : IsProbabilityMeasure μ_sub := ⟨by
    have h1 : μ_sub Set.univ = (μ_sub.map Subtype.val) Set.univ := by
      rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]; simp
    rw [h1, hmap, measure_univ]⟩
  exact ⟨hprob, hmap⟩

/-- Conservative rational bounds for arbitrary real formed-source parameters `g > 0`,
`2 g (N + 2) < T`: yields rational `0 < g' ≤ g` and `T ≤ T'` with `2 g' (N + 2) < T'`. -/
theorem exists_rational_formed_budget {N : ℕ} {g T : ℝ} (hg : 0 < g)
    (hT : 2 * g * ((N : ℝ) + 2) < T) :
    ∃ g' T' : ℚ, 0 < g' ∧ (g' : ℝ) ≤ g ∧ T ≤ (T' : ℝ) ∧
      2 * (g' : ℝ) * ((N : ℝ) + 2) < (T' : ℝ) := by
  obtain ⟨g', hg'0, hg'g⟩ := exists_rat_btwn hg
  obtain ⟨T', hTT', _⟩ := exists_rat_btwn (show T < T + 1 by linarith)
  refine ⟨g', T', by exact_mod_cast hg'0, hg'g.le, hTT'.le, ?_⟩
  have hN : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  nlinarith

end FormedSubtype

end SixBirdsBH.Replica.Gravitational.CanonicalCurrent
