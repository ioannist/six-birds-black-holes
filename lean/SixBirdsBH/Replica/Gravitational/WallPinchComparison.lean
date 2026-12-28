import SixBirdsBH.Replica.Gravitational.WallPinchWords
import SixBirdsBH.Replica.Gravitational.WallPinchCut

/-!
# M4C.1 File 3: Realized-Chart Connected Comparison (`WallPinchComparison`)

On any sample satisfying `goodAdmitted ∧ chartEventE ∧ pureCellConcEvent12` (with
`hsNorm s ξ ≤ chartFixedRadius A_star G_star`):
1. Freezes the realized scalar coefficients `α = chartAlpha`, `β = chartBeta` (bounded uniformly
   by `2` and `1` without asserting independence from Haar `U₀`).
2. Replaces the calibrated base `Q_base` by the conjugated reference `Y` inside `chartBlocks`
   using `goodBranch_core` and `chartTangent_head_uniform_opNorm_bounds`, yielding `O(K * εH)`
   per-block and trace error.
3. Expands both the 2-edge block mass and the 4-edge repeated-middle cross trace via
   `cellProj_twoEdge_trace_expand` and `cellProj_fourEdge_trace_expand`, then applies
   `pureCellConcEvent12`, `wordTrace_mean_sub_geodesic_le`, and `geodesicWordMean_sub_flatProb_le`
   at the **empirical** joint probabilities `p_emp u = n_u / D` with **`ε_p = 0`**.
4. Combines the exact 2-edge prescribed mass (`chartBlocks_masses`) with the Kreweras zero-cut
   identity (`fourEdgeFlatTriple_sub_prod_sub_distinct_norm_le`) to bound
   `|Joint.cumulant Q D v u w - D * (DistinctCorners).re|` and
   `|Joint.gamma F Q D - pinchConnectedGamma F D p_emp m E_real|`, preserving exact `n_v + 1`,
   empirical occupancy, and unapproximated weights `weightMean F v u w`.
-/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory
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

set_option maxHeartbeats 800000

local instance instPinchCmpMeasMat {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance instPinchCmpBorelMat {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance instPinchCmpCompactU {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance instPinchCmpProbHaar {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance instPinchCmpMeasPerm {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
local instance instPinchCmpSingPerm {D : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩

section MatrixAndCoeffBounds

/-- Realized 2-term edge list `[⟨false, chartAlpha, 0⟩, ⟨true, chartBeta, ξ⟩]` directly on `Fin J₀ × Fin J`. -/
def realizedEdges {lam : ℝ} (hl : 0 < lam) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) {h : ℕ}
    (ξ : HeadIdx4 h → ℂ) (perm : Equiv.Perm (Fin (2 ^ d)))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ) :
    List (FlatEdgeSpec J₀ J h) :=
  let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
  let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀
  let Z_blk := asBlocks sl (chartTangent hl hJ₀ hJ perm ξ (unblocks sl Q_base))
  [ ⟨false, chartAlpha (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk, 0⟩,
    ⟨true, chartBeta (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk, ξ⟩ ]

/-- Connected empirical contraction receiver corresponding to `Joint.gamma F Q D`, retaining the
exact denominator `n_v + 1`, empirical probabilities `p_emp`, and unapproximated `weightMean F`. -/
def pinchConnectedGamma {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ} (hJ : 0 < J)
    {E : Fin J₀ × Fin J → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (F : ∀ v, E v → ∀ u w, E u → E w → ℝ) (D : ℝ)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (edges : List (FlatEdgeSpec J₀ J h)) : ℝ :=
  ∑ v : Fin J₀ × Fin J, ∑ u : Fin J₀ × Fin J, ∑ w : Fin J₀ × Fin J,
    if u ≠ v ∧ w ≠ v ∧ u ≠ w then
      Joint.weightMean F v u w *
        (D * (fourEdgeFlatTriplePred hl hJ p m DistinctCorners edges edges edges edges v u w).re) /
        (Joint.size (E v) + 1)
    else 0

theorem norm_entry_le_l2_opNorm {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℂ) (i : I) (j : J) : ‖A i j‖ ≤ ‖A‖ := by
  let ej : EuclideanSpace ℂ J := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have hej : ‖ej‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ k : J, ‖ej k‖ ^ 2 = 1 := by
      simp [ej, Pi.single_apply, apply_ite norm]
    rw [hsq, Real.sqrt_one]
  have h1 : ‖A i j‖ = ‖(Matrix.toEuclideanLin A ej) i‖ := by
    simp [ej, Matrix.toLpLin_apply, Matrix.mulVec_single]
  rw [h1]
  exact (PiLp.norm_apply_le _ i).trans <|
    (ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin A).toContinuousLinearMap ej).trans (by
      rw [hej, mul_one]; exact le_rfl)

theorem norm_trace_le_card_mul_opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.trace‖ ≤ (n : ℝ) * ‖A‖ := by
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin n, ‖A.diag i‖
      ≤ ∑ _i : Fin n, ‖A‖ := Finset.sum_le_sum fun i _ => norm_entry_le_l2_opNorm A i i
    _ = (n : ℝ) * ‖A‖ := by simp

theorem cellProj_opNorm_le_one {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) (z : Fin J₀ × Fin J) :
    ‖cellProj hJ₀ hJ perm z‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  have hi : (cellProj hJ₀ hJ perm z *ᵥ x) i =
      if jointSlot D J₀ J hJ₀ hJ perm i = z then x i else 0 := by
    simp [cellProj, Matrix.mulVec_diagonal]
  change ‖(cellProj hJ₀ hJ perm z *ᵥ x.ofLp) i‖ ^ 2 ≤ ‖x.ofLp i‖ ^ 2
  rw [hi]; split_ifs <;> simp

theorem cellProj_mul_mul_cellProj_opNorm_le {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) (a b : Fin J₀ × Fin J) (A : Matrix (Fin D) (Fin D) ℂ) :
    ‖cellProj hJ₀ hJ perm a * A * cellProj hJ₀ hJ perm b‖ ≤ ‖A‖ := by
  have ha := cellProj_opNorm_le_one hJ₀ hJ perm a
  have hb := cellProj_opNorm_le_one hJ₀ hJ perm b
  calc ‖cellProj hJ₀ hJ perm a * A * cellProj hJ₀ hJ perm b‖
      ≤ ‖cellProj hJ₀ hJ perm a * A‖ * ‖cellProj hJ₀ hJ perm b‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖cellProj hJ₀ hJ perm a‖ * ‖A‖) * 1 :=
        mul_le_mul (Matrix.l2_opNorm_mul _ _) hb (norm_nonneg _) (by positivity)
    _ ≤ 1 * ‖A‖ * 1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) zero_le_one
    _ = ‖A‖ := by ring

theorem norm_chartAlpha_chartBeta_le {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    {D A_star G_star : ℝ} (hA : 0 ≤ A_star) (hG : 0 ≤ G_star)
    {Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ}
    (hschur : ‖schurMulCLM (E := E) (projCoeff E D Q Z)‖ ≤
      A_star * chartFixedRadius A_star G_star)
    (u v : C) :
    ‖chartAlpha E D Q Z u v‖ ≤ 2 ∧ ‖chartBeta E D Q Z u v‖ ≤ 1 := by
  have hsq := chartFixedRadius_sq_bound hA hG
  have hAr_le1 : A_star * chartFixedRadius A_star G_star ≤ 1 := by
    have hnn : 0 ≤ A_star * chartFixedRadius A_star G_star :=
      mul_nonneg hA (chartFixedRadius_pos A_star G_star).le
    have h2 : (A_star * chartFixedRadius A_star G_star) ^ 2 ≤ 1 := by
      have : A_star ^ 2 * (chartFixedRadius A_star G_star) ^ 2 ≤ 1 / 8 := by
        nlinarith [sq_nonneg (chartFixedRadius A_star G_star)]
      nlinarith
    nlinarith
  have hinv_le1 : ‖(((Real.sqrt (1 + projCurve E D Q Z u v))⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
    have hpc : 0 ≤ projCurve E D Q Z u v := projCurve_nonneg E D Q Z u v
    have hsqrt1 : 1 ≤ Real.sqrt (1 + projCurve E D Q Z u v) := by
      rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ hsqrt1
  unfold chartAlpha chartBeta
  by_cases hcond : u ≠ v ∧ 0 < prescribedMass E D u v
  · rw [if_pos hcond, if_pos hcond]
    have hne_u : Nonempty (E u) := by
      by_contra h0
      have hsz : Joint.size (E u) = 0 := by simp [Joint.size, Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp h0)]
      have : prescribedMass E D u v = 0 := by unfold prescribedMass; rw [if_neg hcond.1.symm, hsz]; simp
      linarith [hcond.2]
    have hne_v : Nonempty (E v) := by
      by_contra h0
      have hsz : Joint.size (E v) = 0 := by simp [Joint.size, Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp h0)]
      have : prescribedMass E D u v = 0 := by unfold prescribedMass; rw [if_neg hcond.1.symm, hsz]; simp
      linarith [hcond.2]
    have hma : ‖measA E D Q Z u v‖ ≤ 1 := by
      change ‖projCoeff E D Q Z u v‖ ≤ 1
      exact (norm_entry_le_schurMulCLM (E := E) (projCoeff E D Q Z) hne_u hne_v).trans
        (hschur.trans hAr_le1)
    have h1m : ‖(1 : ℂ) - measA E D Q Z u v‖ ≤ 2 := by
      calc ‖(1 : ℂ) - measA E D Q Z u v‖ ≤ ‖(1 : ℂ)‖ + ‖measA E D Q Z u v‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by rw [norm_one]; linarith
        _ = 2 := by norm_num
    refine ⟨?_, hinv_le1⟩
    rw [norm_mul]
    calc _ ≤ 1 * 2 := mul_le_mul hinv_le1 h1m (norm_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  · rw [if_neg hcond, if_neg hcond, norm_one, norm_zero]
    exact ⟨by norm_num, zero_le_one⟩

/-- Entrywise/matrix identity `unblocks sl (chartBlocks Q Z) = detEdgeMat false α 0 Q_mat + detEdgeMat true β ξ Q_mat`. -/
theorem unblocks_chartBlocks_eq_add_detEdgeMat {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D))
    (Q_base : Matrix (Σ u, FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u)
      (Σ u, FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) ℂ)
    (ξ : HeadIdx4 h → ℂ) :
    let sl := jointSlot D J₀ J hJ₀ hJ perm
    let Q_mat := unblocks sl Q_base
    let Z_blk := asBlocks sl (chartTangent hl hJ₀ hJ perm ξ Q_mat)
    let α := chartAlpha (FibreOf sl) (D : ℝ) Q_base Z_blk
    let β := chartBeta (FibreOf sl) (D : ℝ) Q_base Z_blk
    unblocks sl (chartBlocks (FibreOf sl) (D : ℝ) Q_base Z_blk) =
      detEdgeMat hl (h := h) hJ₀ hJ perm false α 0 Q_mat +
      detEdgeMat hl hJ₀ hJ perm true β ξ Q_mat := by
  intro sl Q_mat Z_blk α β
  ext i j
  simp only [unblocks, detEdgeMat, schurMul, asBlocks, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.of_apply, Bool.false_eq_true, ↓reduceIte, chartBlocks_apply_decomp,
    Equiv.apply_symm_apply]
  rfl

/-- Per-block replacement bound between `detEdgeMat false α 0 A + detEdgeMat true β ξ A` for
`A = Q_mat` vs `A = Y_mat`. -/
theorem cellProj_pair_edge_diff_le {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D))
    (α β : Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ) (ξ : HeadIdx4 h → ℂ)
    (Q_mat Y_mat : Matrix (Fin D) (Fin D) ℂ) (a b : Fin J₀ × Fin J) :
    let MQ := detEdgeMat hl (h := h) hJ₀ hJ perm false α 0 Q_mat + detEdgeMat hl hJ₀ hJ perm true β ξ Q_mat
    let MY := detEdgeMat hl (h := h) hJ₀ hJ perm false α 0 Y_mat + detEdgeMat hl hJ₀ hJ perm true β ξ Y_mat
    ‖cellProj hJ₀ hJ perm a * MQ * cellProj hJ₀ hJ perm b -
      cellProj hJ₀ hJ perm a * MY * cellProj hJ₀ hJ perm b‖ ≤
      ‖α a b‖ * ‖Q_mat - Y_mat‖ +
      ‖β a b‖ * ‖chartTangent hl hJ₀ hJ perm ξ Q_mat - chartTangent hl hJ₀ hJ perm ξ Y_mat‖ := by
  intro MQ MY
  have hblk : ∀ (c : Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ) (b' : Bool) (ζ : HeadIdx4 h → ℂ)
      (A : Matrix (Fin D) (Fin D) ℂ),
      cellProj hJ₀ hJ perm a * detEdgeMat hl hJ₀ hJ perm b' c ζ A * cellProj hJ₀ hJ perm b =
        c a b • (cellProj hJ₀ hJ perm a * (if b' then chartTangent hl hJ₀ hJ perm ζ A else A) *
          cellProj hJ₀ hJ perm b) := by
    intro c b' ζ A; ext i j
    simp only [cellProj, detEdgeMat, unblocks, asBlocks, schurMul, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.submatrix_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Equiv.apply_symm_apply]
    by_cases hi : jointSlot D J₀ J hJ₀ hJ perm i = a
    · by_cases hj : jointSlot D J₀ J hJ₀ hJ perm j = b
      · have h1 : ((rankEquiv (jointSlot D J₀ J hJ₀ hJ perm)).symm i).1 = a := hi
        have h2 : ((rankEquiv (jointSlot D J₀ J hJ₀ hJ perm)).symm j).1 = b := hj
        simp [hi, hj, h1, h2]
      · simp [hi, hj]
    · simp [hi]
  have hrew : cellProj hJ₀ hJ perm a * MQ * cellProj hJ₀ hJ perm b -
      cellProj hJ₀ hJ perm a * MY * cellProj hJ₀ hJ perm b =
      α a b • (cellProj hJ₀ hJ perm a * (Q_mat - Y_mat) * cellProj hJ₀ hJ perm b) +
      β a b • (cellProj hJ₀ hJ perm a *
        (chartTangent hl hJ₀ hJ perm ξ Q_mat - chartTangent hl hJ₀ hJ perm ξ Y_mat) *
        cellProj hJ₀ hJ perm b) := by
    simp only [MQ, MY, Matrix.mul_add, Matrix.add_mul, hblk, Bool.false_eq_true, ↓reduceIte,
      Matrix.mul_sub, Matrix.sub_mul, smul_sub]
    abel
  rw [hrew]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (cellProj_mul_mul_cellProj_opNorm_le hJ₀ hJ perm a b _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (cellProj_mul_mul_cellProj_opNorm_le hJ₀ hJ perm a b _) (norm_nonneg _))

theorem cellProj_pair_edge_opNorm_le {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D))
    (α β : Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ) (ξ : HeadIdx4 h → ℂ)
    (A : Matrix (Fin D) (Fin D) ℂ) (a b : Fin J₀ × Fin J) :
    let MA := detEdgeMat hl (h := h) hJ₀ hJ perm false α 0 A + detEdgeMat hl hJ₀ hJ perm true β ξ A
    ‖cellProj hJ₀ hJ perm a * MA * cellProj hJ₀ hJ perm b‖ ≤
      ‖α a b‖ * ‖A‖ + ‖β a b‖ * ‖chartTangent hl hJ₀ hJ perm ξ A‖ := by
  intro MA
  have hblk : ∀ (c : Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ) (b' : Bool) (ζ : HeadIdx4 h → ℂ),
      cellProj hJ₀ hJ perm a * detEdgeMat hl hJ₀ hJ perm b' c ζ A * cellProj hJ₀ hJ perm b =
        c a b • (cellProj hJ₀ hJ perm a * (if b' then chartTangent hl hJ₀ hJ perm ζ A else A) *
          cellProj hJ₀ hJ perm b) := by
    intro c b' ζ; ext i j
    simp only [cellProj, detEdgeMat, unblocks, asBlocks, schurMul, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.submatrix_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Equiv.apply_symm_apply]
    by_cases hi : jointSlot D J₀ J hJ₀ hJ perm i = a
    · by_cases hj : jointSlot D J₀ J hJ₀ hJ perm j = b
      · have h1 : ((rankEquiv (jointSlot D J₀ J hJ₀ hJ perm)).symm i).1 = a := hi
        have h2 : ((rankEquiv (jointSlot D J₀ J hJ₀ hJ perm)).symm j).1 = b := hj
        simp [hi, hj, h1, h2]
      · simp [hi, hj]
    · simp [hi]
  simp only [MA, Matrix.mul_add, Matrix.add_mul, hblk, Bool.false_eq_true, ↓reduceIte]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (cellProj_mul_mul_cellProj_opNorm_le hJ₀ hJ perm a b _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (cellProj_mul_mul_cellProj_opNorm_le hJ₀ hJ perm a b _) (norm_nonneg _))

theorem norm_trace_mul2_sub_le {n : ℕ} {A₁ A₂ B₁ B₂ : Matrix (Fin n) (Fin n) ℂ}
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hA₂ : ‖A₂‖ ≤ M) (hB₁ : ‖B₁‖ ≤ M)
    (hd₁ : ‖A₁ - B₁‖ ≤ δ) (hd₂ : ‖A₂ - B₂‖ ≤ δ) :
    ‖(A₁ * A₂).trace - (B₁ * B₂).trace‖ ≤ (n : ℝ) * (2 * M * δ) := by
  rw [← Matrix.trace_sub]
  refine (norm_trace_le_card_mul_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hsplit : A₁ * A₂ - B₁ * B₂ = (A₁ - B₁) * A₂ + B₁ * (A₂ - B₂) := by noncomm_ring
  rw [hsplit]
  have h1 : ‖(A₁ - B₁) * A₂‖ ≤ δ * M :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hd₁ hA₂ (norm_nonneg _) hδ)
  have h2 : ‖B₁ * (A₂ - B₂)‖ ≤ M * δ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hB₁ hd₂ (norm_nonneg _) hM)
  linarith [norm_add_le ((A₁ - B₁) * A₂) (B₁ * (A₂ - B₂))]

theorem norm_trace_mul4_sub_le {n : ℕ} {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Matrix (Fin n) (Fin n) ℂ}
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hA₁ : ‖A₁‖ ≤ M) (hA₂ : ‖A₂‖ ≤ M) (hA₃ : ‖A₃‖ ≤ M) (hA₄ : ‖A₄‖ ≤ M)
    (hB₁ : ‖B₁‖ ≤ M) (hB₂ : ‖B₂‖ ≤ M) (hB₃ : ‖B₃‖ ≤ M) (hB₄ : ‖B₄‖ ≤ M)
    (hd₁ : ‖A₁ - B₁‖ ≤ δ) (hd₂ : ‖A₂ - B₂‖ ≤ δ) (hd₃ : ‖A₃ - B₃‖ ≤ δ) (hd₄ : ‖A₄ - B₄‖ ≤ δ) :
    ‖(A₁ * A₂ * A₃ * A₄).trace - (B₁ * B₂ * B₃ * B₄).trace‖ ≤ (n : ℝ) * (4 * M ^ 3 * δ) := by
  have _ := hA₁; have _ := hB₄
  rw [← Matrix.trace_sub]
  refine (norm_trace_le_card_mul_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hsplit : A₁ * A₂ * A₃ * A₄ - B₁ * B₂ * B₃ * B₄ =
      (A₁ - B₁) * (A₂ * A₃ * A₄) + B₁ * (A₂ - B₂) * (A₃ * A₄) +
      (B₁ * B₂) * (A₃ - B₃) * A₄ + (B₁ * B₂ * B₃) * (A₄ - B₄) := by noncomm_ring
  rw [hsplit]
  have hm2 : ∀ X Y : Matrix (Fin n) (Fin n) ℂ, ‖X‖ ≤ M → ‖Y‖ ≤ M → ‖X * Y‖ ≤ M ^ 2 := fun X Y hX hY =>
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hX hY (norm_nonneg _) hM).trans_eq (by ring))
  have hm3 : ∀ X Y Z : Matrix (Fin n) (Fin n) ℂ, ‖X‖ ≤ M → ‖Y‖ ≤ M → ‖Z‖ ≤ M → ‖X * Y * Z‖ ≤ M ^ 3 :=
    fun X Y Z hX hY hZ =>
      (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul (hm2 X Y hX hY) hZ (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring))
  have ht1 : ‖(A₁ - B₁) * (A₂ * A₃ * A₄)‖ ≤ M ^ 3 * δ :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hd₁ (hm3 A₂ A₃ A₄ hA₂ hA₃ hA₄) (norm_nonneg _) hδ).trans_eq (by ring))
  have ht2 : ‖B₁ * (A₂ - B₂) * (A₃ * A₄)‖ ≤ M ^ 3 * δ := by
    have h1 := (Matrix.l2_opNorm_mul B₁ (A₂ - B₂)).trans (mul_le_mul hB₁ hd₂ (norm_nonneg _) hM)
    exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul h1 (hm2 A₃ A₄ hA₃ hA₄) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have ht3 : ‖(B₁ * B₂) * (A₃ - B₃) * A₄‖ ≤ M ^ 3 * δ := by
    have h1 := (Matrix.l2_opNorm_mul (B₁ * B₂) (A₃ - B₃)).trans (mul_le_mul (hm2 B₁ B₂ hB₁ hB₂) hd₃ (norm_nonneg _) (sq_nonneg _))
    exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul h1 hA₄ (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have ht4 : ‖(B₁ * B₂ * B₃) * (A₄ - B₄)‖ ≤ M ^ 3 * δ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hm3 B₁ B₂ B₃ hB₁ hB₂ hB₃) hd₄ (norm_nonneg _) (by positivity))
  have ha1 := norm_add_le ((A₁ - B₁) * (A₂ * A₃ * A₄) + B₁ * (A₂ - B₂) * (A₃ * A₄) + (B₁ * B₂) * (A₃ - B₃) * A₄)
    ((B₁ * B₂ * B₃) * (A₄ - B₄))
  have ha2 := norm_add_le ((A₁ - B₁) * (A₂ * A₃ * A₄) + B₁ * (A₂ - B₂) * (A₃ * A₄))
    ((B₁ * B₂) * (A₃ - B₃) * A₄)
  have ha3 := norm_add_le ((A₁ - B₁) * (A₂ * A₃ * A₄)) (B₁ * (A₂ - B₂) * (A₃ * A₄))
  linarith

end MatrixAndCoeffBounds

section WordAndGammaComparison

/-- Single-word comparison from `wordTrace` to `geodesicWordMeanFlatProb` at **empirical**
`p_emp u = n_u / D` (`ε_p = 0`) on `pureCellConcEvent12`. -/
theorem wordTrace_sub_flatProb_emp_le (published : MeckesMeckesCor17) {k D J₀ J : ℕ}
    (hk1 : 1 ≤ k) (hk12 : k + 1 ≤ 12) (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hn₀ : 0 < D / J₀) (hJ₀D : J₀ ∣ D) (hJD : J ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)}
    {M t δ₂ M_cum : ℝ} (hM : 0 < M) (hQ : ‖Q₀‖ ≤ M) (hδ₂ : 0 ≤ δ₂) (hM1 : 1 ≤ M_cum)
    (hm2 : ∀ α : Fin 2 → Fin J₀, ‖normCumulantArray J₀ (coarseMoment hJ₀D Q₀) 2 α - 1‖ ≤ δ₂)
    (hm_bd : ∀ r : ℕ, r ≤ 12 → ∀ α : Fin r → Fin J₀, ‖normCumulantArray J₀ (coarseMoment hJ₀D Q₀) r α‖ ≤ M_cum)
    {U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ}
    (hpure : pureCellConcEvent12 hJ₀ hJ hJ₀D perm Q₀ t U₀)
    (xs : Fin (k + 1) → Fin J₀ × Fin J) :
    let sl := jointSlot D J₀ J hJ₀ hJ perm
    let p_emp : Fin J₀ × Fin J → ℝ := fun u => Joint.size (FibreOf sl u) / (D : ℝ)
    ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ (List.ofFn fun i => WordFactor.joint (xs i)) U₀ -
      geodesicWordMeanFlatProb p_emp (coarseMoment hJ₀D Q₀) xs‖ ≤
      t + wordErrBound J₀ M (k + 1) / ((D / J₀ : ℕ) : ℝ) ^ 2 +
        (Fintype.card (RootedCactus (k + 1)) : ℝ) * (((k : ℝ) + 1) * M_cum ^ (k + 1) * δ₂) := by
  intro sl p_emp
  let wl := List.ofFn fun i : Fin (k + 1) => WordFactor.joint (xs i)
  have h1 : ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ wl U₀ -
      ∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ wl x ∂coarseHaarMeasure D J₀‖ ≤ t :=
    (hpure (k + 1) (by omega) hk12 xs).le
  have h2 := wordTrace_mean_sub_geodesic_le published hD hJ₀ hJ hn₀ hJ₀D hJD perm hM hQ wl
  rw [show wl.length = k + 1 from List.length_ofFn] at h2
  have hD_eq : D = J₀ * (D / J₀) := (Nat.mul_div_cancel' hJ₀D).symm
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hp_nn : ∀ u, 0 ≤ p_emp u := fun u => div_nonneg (Nat.cast_nonneg _) hDpos.le
  have hp_le : ∀ u, p_emp u ≤ 1 := fun u => by
    refine (div_le_one hDpos).mpr ?_
    unfold Joint.size FibreOf
    exact_mod_cast (Fintype.card_subtype_le (fun i : Fin D => sl i = u)).trans_eq (Fintype.card_fin D)
  have h3 := geodesicWordMean_sub_flatProb_le (k := k) (ε_p := 0) hk1 hD hJ₀ hD_eq
    le_rfl hδ₂ hM1 hp_nn hp_le hp_nn hp_le (fun u => by dsimp only [p_emp]; rw [_root_.sub_self, abs_zero])
    (coarseMoment_cyclic hJ₀D Q₀) hm2 (fun r hr => hm_bd r (hr.trans hk12)) xs
  rw [zero_add] at h3
  have htri1 := norm_sub_le_norm_sub_add_norm_sub
    (wordTrace hJ₀ hJ hJ₀D perm Q₀ wl U₀)
    (∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ wl x ∂coarseHaarMeasure D J₀)
    (geodesicWordMeanFlatProb p_emp (coarseMoment hJ₀D Q₀) xs)
  have htri2 := norm_sub_le_norm_sub_add_norm_sub
    (∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ wl x ∂coarseHaarMeasure D J₀)
    (geodesicWordMean (D / J₀) (fun u => Joint.size (FibreOf sl u)) (coarseMoment hJ₀D Q₀) wl)
    (geodesicWordMeanFlatProb p_emp (coarseMoment hJ₀D Q₀) xs)
  linarith

private theorem edgeFactorWeight_sum_norm_le {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ}
    (hJ : 0 < J) (b : Bool) (c : Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ)
    (ζ : HeadIdx4 h → ℂ) {C_c C_t : ℝ} (hCc : 0 ≤ C_c) (_hCt : 0 ≤ C_t)
    (hc : ∀ u v, ‖c u v‖ ≤ C_c)
    (hζ : ∀ u w t v : Fin J₀ × Fin J, ‖cellDressedTensor hl hJ ζ u w t v‖ ≤ C_t)
    (u v : Fin J₀ × Fin J) :
    ∑ aux : EdgeAux b J₀ J, ‖edgeFactorWeight hl hJ b c ζ u v aux‖ ≤
      if b then 4 * C_c * C_t * (Fintype.card (Fin J₀ × Fin J) : ℝ) ^ 2 else C_c := by
  cases b
  · simp [edgeFactorWeight, EdgeAux]; exact hc u v
  · simp only [edgeFactorWeight, EdgeAux, ↓reduceIte]
    calc ∑ wt : (Fin J₀ × Fin J) × (Fin J₀ × Fin J), ‖4 * c u v * cellDressedTensor hl hJ ζ u wt.1 wt.2 v‖
        ≤ ∑ _wt : (Fin J₀ × Fin J) × (Fin J₀ × Fin J), (4 * C_c * C_t) := by
          refine Finset.sum_le_sum fun wt _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_ofNat]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hc u v) (by norm_num))
            (hζ u wt.1 wt.2 v) (norm_nonneg _) (by positivity)
      _ = 4 * C_c * C_t * (Fintype.card (Fin J₀ × Fin J) : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]; ring

/-- Edge-weight bound for the realized 2-term list `[⟨false, α, 0⟩, ⟨true, β, ξ⟩]`. -/
private theorem twoEdge_sum_norm_le {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (α β : Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ) (ξ : HeadIdx4 h → ℂ)
    {C_t : ℝ} (hCt : 0 ≤ C_t)
    (hα : ∀ u v, ‖α u v‖ ≤ 2) (hβ : ∀ u v, ‖β u v‖ ≤ 1)
    (hζ : ∀ u w t v : Fin J₀ × Fin J, ‖cellDressedTensor hl hJ ξ u w t v‖ ≤ C_t)
    (e : FlatEdgeSpec J₀ J h) (he : e ∈ ([⟨false, α, 0⟩, ⟨true, β, ξ⟩] : List (FlatEdgeSpec J₀ J h)))
    (u v : Fin J₀ × Fin J) :
    ∑ aux : EdgeAux e.b J₀ J, ‖edgeFactorWeight hl hJ e.b e.c e.ζ u v aux‖ ≤
      (2 + 4 * C_t) * (Fintype.card (Fin J₀ × Fin J) : ℝ) ^ 2 := by
  have hK1 : (1 : ℝ) ≤ (Fintype.card (Fin J₀ × Fin J) : ℝ) := by
    have : 1 ≤ Fintype.card (Fin J₀ × Fin J) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.mul_pos hJ₀ hJ
    exact_mod_cast this
  have hK2 : (1 : ℝ) ≤ (Fintype.card (Fin J₀ × Fin J) : ℝ) ^ 2 := one_le_pow₀ hK1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · have h1 := edgeFactorWeight_sum_norm_le hl (h := h) hJ false α 0 (C_c := 2) (C_t := 0) (by norm_num) le_rfl hα
      (fun a b c d => by simp [cellDressedTensor, profileVal]) u v
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    nlinarith
  · have h1 := edgeFactorWeight_sum_norm_le hl hJ true β ξ zero_le_one hCt hβ hζ u v
    simp only [↓reduceIte, mul_one] at h1
    nlinarith

/-- Uniform sample-level 2-edge flat sum comparison for `MY = detEdgeMat false α 0 Y + detEdgeMat true β ξ Y`. -/
theorem twoEdge_MY_sub_flat_le {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ}
    (_hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)} (hQ₀ : Q₀.IsHermitian)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (α β : Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ) {ξ : HeadIdx4 h → ℂ} (hξ : IsHermCyclic h ξ)
    {C_t ε_w : ℝ} (hCt : 0 ≤ C_t) (hεw : 0 ≤ ε_w)
    (hα : ∀ u v, ‖α u v‖ ≤ 2) (hβ : ∀ u v, ‖β u v‖ ≤ 1)
    (hζ : ∀ u w t v : Fin J₀ × Fin J, ‖cellDressedTensor hl hJ ξ u w t v‖ ≤ C_t)
    (hword : ∀ {k : ℕ}, 1 ≤ k → k + 1 ≤ 6 → ∀ xs : Fin (k + 1) → Fin J₀ × Fin J,
      ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ (List.ofFn fun i => WordFactor.joint (xs i)) U₀ -
        geodesicWordMeanFlatProb p m xs‖ ≤ ε_w)
    (v u : Fin J₀ × Fin J) :
    let Y := conjugateSample hJ₀D perm U₀ Q₀
    let MY := detEdgeMat hl (h := h) hJ₀ hJ perm false α 0 Y + detEdgeMat hl hJ₀ hJ perm true β ξ Y
    let E_r : List (FlatEdgeSpec J₀ J h) := [⟨false, α, 0⟩, ⟨true, β, ξ⟩]
    let K : ℝ := (Fintype.card (Fin J₀ × Fin J) : ℝ)
    ‖(((D : ℝ)⁻¹ : ℂ) * (cellProj hJ₀ hJ perm v * MY * (cellProj hJ₀ hJ perm u * MY)).trace) -
      twoEdgeFlatSum hl hJ p m E_r E_r v u‖ ≤
      4 * (2 + 4 * C_t) ^ 2 * K ^ 4 * ε_w := by
  intro Y MY E_r K
  have h0_hc : IsHermCyclic h (0 : HeadIdx4 h → ℂ) := ⟨fun _ => rfl, fun _ => by simp⟩
  let M0 := detEdgeMat hl (h := h) hJ₀ hJ perm false α 0 Y
  let M1 := detEdgeMat hl hJ₀ hJ perm true β ξ Y
  have hpair : ∀ (e₁ e₂ : FlatEdgeSpec J₀ J h),
      e₁ ∈ E_r → e₂ ∈ E_r →
      ‖(((D : ℝ)⁻¹ : ℂ) * (cellProj hJ₀ hJ perm v * detEdgeMat hl hJ₀ hJ perm e₁.b e₁.c e₁.ζ Y *
          (cellProj hJ₀ hJ perm u * detEdgeMat hl hJ₀ hJ perm e₂.b e₂.c e₂.ζ Y)).trace) -
        ∑ aux₁ : EdgeAux e₁.b J₀ J, edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ v u aux₁ *
        ∑ aux₂ : EdgeAux e₂.b J₀ J, edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ u v aux₂ *
          (let L := edgeFactorList e₁.b v aux₁ ++ edgeFactorList e₂.b u aux₂
           have hpos : 0 < L.length := by
             simp only [L, List.length_append, edgeFactorList_length]; cases e₁.b <;> cases e₂.b <;> decide
           geodesicWordMeanFlatProb p m (fun i : Fin (L.length - 1 + 1) =>
             match L.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩)))‖ ≤
        (2 + 4 * C_t) ^ 2 * K ^ 4 * ε_w := by
    intro e₁ e₂ he₁ he₂
    have hζ₁ : IsHermCyclic h e₁.ζ := by
      simp only [E_r, List.mem_cons, List.not_mem_nil, or_false] at he₁
      rcases he₁ with rfl | rfl <;> assumption
    have hζ₂ : IsHermCyclic h e₂.ζ := by
      simp only [E_r, List.mem_cons, List.not_mem_nil, or_false] at he₂
      rcases he₂ with rfl | rfl <;> assumption
    rw [cellProj_twoEdge_trace_expand hl hJ₀ hJ hJ₀D perm hQ₀ U₀ e₁.b e₂.b e₁.c e₂.c hζ₁ hζ₂ v u]
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    have hb₁ := twoEdge_sum_norm_le hl hJ₀ hJ α β ξ hCt hα hβ hζ e₁ he₁ v u
    have hb₂ := twoEdge_sum_norm_le hl hJ₀ hJ α β ξ hCt hα hβ hζ e₂ he₂ u v
    refine (norm_sum_le _ _).trans ?_
    calc ∑ aux₁, ‖edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ v u aux₁ * _‖
        ≤ ∑ aux₁, ‖edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ v u aux₁‖ *
            ((2 + 4 * C_t) * K ^ 2 * ε_w) := by
          refine Finset.sum_le_sum fun aux₁ _ => ?_
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine (norm_sum_le _ _).trans ?_
          calc ∑ aux₂, ‖edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ u v aux₂ * _‖
              ≤ ∑ aux₂, ‖edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ u v aux₂‖ * ε_w := by
                refine Finset.sum_le_sum fun aux₂ _ => ?_
                rw [norm_mul]
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                have hwt_bd : ∀ (b₁ b₂ : Bool) (a₁ : EdgeAux b₁ J₀ J) (a₂ : EdgeAux b₂ J₀ J),
                    ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ (edgeFactorList b₁ v a₁ ++ edgeFactorList b₂ u a₂) U₀ -
                      (let L := edgeFactorList b₁ v a₁ ++ edgeFactorList b₂ u a₂
                       have hpos : 0 < L.length := by
                         simp only [L, List.length_append, edgeFactorList_length]; cases b₁ <;> cases b₂ <;> decide
                       geodesicWordMeanFlatProb p m (fun i : Fin (L.length - 1 + 1) =>
                         match L.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩)))‖ ≤ ε_w := by
                  intro b₁ b₂ a₁ a₂
                  cases b₁ <;> cases b₂
                  · convert hword (k := 1) (by omega) (by omega) ![v, u] using 2
                    simp only [edgeFactorList, List.cons_append, List.nil_append, List.length_cons,
                      List.length_nil, List.get_eq_getElem, List.ofFn_succ, List.ofFn_zero,
                      Fin.val_cast, Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero,
                      Matrix.cons_val_succ, Nat.reduceAdd, Nat.reduceSub]
                    congr 2; funext i; fin_cases i <;> rfl
                  · convert hword (k := 3) (by omega) (by omega) ![v, u, a₂.1, a₂.2] using 2
                    simp [edgeFactorList, List.ofFn_succ]; congr 1; funext i; fin_cases i <;> rfl
                  · convert hword (k := 3) (by omega) (by omega) ![v, a₁.1, a₁.2, u] using 2
                    simp [edgeFactorList, List.ofFn_succ]; congr 1; funext i; fin_cases i <;> rfl
                  · convert hword (k := 5) (by omega) (by omega) ![v, a₁.1, a₁.2, u, a₂.1, a₂.2] using 2
                    simp [edgeFactorList, List.ofFn_succ]; congr 1; funext i; fin_cases i <;> rfl
                exact hwt_bd e₁.b e₂.b aux₁ aux₂
            _ = (∑ aux₂, ‖edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ u v aux₂‖) * ε_w := (Finset.sum_mul _ _ _).symm
            _ ≤ ((2 + 4 * C_t) * K ^ 2) * ε_w := mul_le_mul_of_nonneg_right hb₂ hεw
      _ = (∑ aux₁, ‖edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ v u aux₁‖) * ((2 + 4 * C_t) * K ^ 2 * ε_w) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((2 + 4 * C_t) * K ^ 2) * ((2 + 4 * C_t) * K ^ 2 * ε_w) :=
          mul_le_mul_of_nonneg_right hb₁ (by positivity)
      _ = (2 + 4 * C_t) ^ 2 * K ^ 4 * ε_w := by ring
  let e0 : FlatEdgeSpec J₀ J h := ⟨false, α, 0⟩
  let e1 : FlatEdgeSpec J₀ J h := ⟨true, β, ξ⟩
  have h0m : e0 ∈ E_r := by simp [E_r, e0]
  have h1m : e1 ∈ E_r := by simp [E_r, e1]
  have hexp_lhs : (((D : ℝ)⁻¹ : ℂ) * (cellProj hJ₀ hJ perm v * MY * (cellProj hJ₀ hJ perm u * MY)).trace) =
      (((D : ℝ)⁻¹ : ℂ) * (cellProj hJ₀ hJ perm v * M0 * (cellProj hJ₀ hJ perm u * M0)).trace) +
      (((D : ℝ)⁻¹ : ℂ) * (cellProj hJ₀ hJ perm v * M0 * (cellProj hJ₀ hJ perm u * M1)).trace) +
      (((D : ℝ)⁻¹ : ℂ) * (cellProj hJ₀ hJ perm v * M1 * (cellProj hJ₀ hJ perm u * M0)).trace) +
      (((D : ℝ)⁻¹ : ℂ) * (cellProj hJ₀ hJ perm v * M1 * (cellProj hJ₀ hJ perm u * M1)).trace) := by
    simp only [MY, M0, M1, Matrix.add_mul, Matrix.trace_add, mul_add]; ring
  rw [hexp_lhs]
  unfold twoEdgeFlatSum
  simp only [E_r, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h00 := hpair e0 e0 h0m h0m
  have h01 := hpair e0 e1 h0m h1m
  have h10 := hpair e1 e0 h1m h0m
  have h11 := hpair e1 e1 h1m h1m
  dsimp only [e0, e1] at h00 h01 h10 h11
  have hsub_rew : ∀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℂ,
      (a₁ + a₂ + a₃ + a₄) - ((b₁ + b₂) + (b₃ + b₄)) =
        ((a₁ - b₁) + (a₂ - b₂)) + ((a₃ - b₃) + (a₄ - b₄)) := by intros; ring
  dsimp only [M0, M1]
  rw [hsub_rew]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans ?_
  refine (add_le_add (add_le_add h00 h01) (add_le_add h10 h11)).trans_eq ?_
  ring

/-- Uniform sample-level 4-edge flat sum comparison for `MY = detEdgeMat false α 0 Y + detEdgeMat true β ξ Y`. -/
theorem fourEdge_MY_sub_flat_le {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ}
    (_hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)} (hQ₀ : Q₀.IsHermitian)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (α β : Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ) {ξ : HeadIdx4 h → ℂ} (hξ : IsHermCyclic h ξ)
    {C_t ε_w : ℝ} (hCt : 0 ≤ C_t) (hεw : 0 ≤ ε_w)
    (hα : ∀ u v, ‖α u v‖ ≤ 2) (hβ : ∀ u v, ‖β u v‖ ≤ 1)
    (hζ : ∀ u w t v : Fin J₀ × Fin J, ‖cellDressedTensor hl hJ ξ u w t v‖ ≤ C_t)
    (hword : ∀ {k : ℕ}, 1 ≤ k → k + 1 ≤ 12 → ∀ xs : Fin (k + 1) → Fin J₀ × Fin J,
      ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ (List.ofFn fun i => WordFactor.joint (xs i)) U₀ -
        geodesicWordMeanFlatProb p m xs‖ ≤ ε_w)
    (v u w : Fin J₀ × Fin J) :
    let Y := conjugateSample hJ₀D perm U₀ Q₀
    let MY := detEdgeMat hl (h := h) hJ₀ hJ perm false α 0 Y + detEdgeMat hl hJ₀ hJ perm true β ξ Y
    let E_r : List (FlatEdgeSpec J₀ J h) := [⟨false, α, 0⟩, ⟨true, β, ξ⟩]
    let K : ℝ := (Fintype.card (Fin J₀ × Fin J) : ℝ)
    ‖(((D : ℝ)⁻¹ : ℂ) *
        (cellProj hJ₀ hJ perm v * MY * (cellProj hJ₀ hJ perm u * MY) *
         (cellProj hJ₀ hJ perm v * MY) * (cellProj hJ₀ hJ perm w * MY)).trace) -
      fourEdgeFlatTriplePred hl hJ p m (fun _ _ _ _ _ => True) E_r E_r E_r E_r v u w‖ ≤
      16 * (2 + 4 * C_t) ^ 4 * K ^ 8 * ε_w := by
  intro Y MY E_r K
  have h0_hc : IsHermCyclic h (0 : HeadIdx4 h → ℂ) := ⟨fun _ => rfl, fun _ => by simp⟩
  let Mof (e : FlatEdgeSpec J₀ J h) := detEdgeMat hl hJ₀ hJ perm e.b e.c e.ζ Y
  have hquad : ∀ (e₁ e₂ e₃ e₄ : FlatEdgeSpec J₀ J h),
      e₁ ∈ E_r → e₂ ∈ E_r → e₃ ∈ E_r → e₄ ∈ E_r →
      ‖(((D : ℝ)⁻¹ : ℂ) *
          (cellProj hJ₀ hJ perm v * Mof e₄ * (cellProj hJ₀ hJ perm u * Mof e₃) *
           (cellProj hJ₀ hJ perm v * Mof e₂) * (cellProj hJ₀ hJ perm w * Mof e₁)).trace) -
        ∑ aux₄ : EdgeAux e₄.b J₀ J, edgeFactorWeight hl hJ e₄.b e₄.c e₄.ζ v u aux₄ *
        ∑ aux₃ : EdgeAux e₃.b J₀ J, edgeFactorWeight hl hJ e₃.b e₃.c e₃.ζ u v aux₃ *
        ∑ aux₂ : EdgeAux e₂.b J₀ J, edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ v w aux₂ *
        ∑ aux₁ : EdgeAux e₁.b J₀ J, edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ w v aux₁ *
          geodesicWordMeanFlatProbPred p m (fun _ => True)
            (fourEdgeWord hJ e₁.b e₂.b e₃.b e₄.b v w v u aux₁ aux₂ aux₃ aux₄)‖ ≤
        (2 + 4 * C_t) ^ 4 * K ^ 8 * ε_w := by
    intro e₁ e₂ e₃ e₄ he₁ he₂ he₃ he₄
    have hζ_of : ∀ e, e ∈ E_r → IsHermCyclic h e.ζ := fun e he => by
      simp only [E_r, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> assumption
    rw [cellProj_fourEdge_trace_expand hl hJ₀ hJ hJ₀D perm hQ₀ U₀ e₁.b e₂.b e₃.b e₄.b
      e₁.c e₂.c e₃.c e₄.c (hζ_of _ he₁) (hζ_of _ he₂) (hζ_of _ he₃) (hζ_of _ he₄) v w v u]
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    have hb₄ := twoEdge_sum_norm_le hl hJ₀ hJ α β ξ hCt hα hβ hζ e₄ he₄ v u
    have hb₃ := twoEdge_sum_norm_le hl hJ₀ hJ α β ξ hCt hα hβ hζ e₃ he₃ u v
    have hb₂ := twoEdge_sum_norm_le hl hJ₀ hJ α β ξ hCt hα hβ hζ e₂ he₂ v w
    have hb₁ := twoEdge_sum_norm_le hl hJ₀ hJ α β ξ hCt hα hβ hζ e₁ he₁ w v
    set B := (2 + 4 * C_t) * K ^ 2
    have hB_nn : 0 ≤ B := by positivity
    have hstep : ∀ {α : Type} [Fintype α] (w : α → ℂ) (f : α → ℂ) {W R : ℝ},
        0 ≤ R → (∑ x, ‖w x‖) ≤ W → (∀ x, ‖f x‖ ≤ R) → ‖∑ x, w x * f x‖ ≤ W * R := by
      intro α _ wf ff W R hR hW hf
      refine (norm_sum_le _ _).trans ?_
      calc ∑ x, ‖wf x * ff x‖ ≤ ∑ x, ‖wf x‖ * R :=
            Finset.sum_le_sum fun x _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf x) (norm_nonneg _)
        _ = (∑ x, ‖wf x‖) * R := (Finset.sum_mul _ _ _).symm
        _ ≤ W * R := mul_le_mul_of_nonneg_right hW hR
    have htot : ‖∑ aux₄ : EdgeAux e₄.b J₀ J, edgeFactorWeight hl hJ e₄.b e₄.c e₄.ζ v u aux₄ *
        ∑ aux₃ : EdgeAux e₃.b J₀ J, edgeFactorWeight hl hJ e₃.b e₃.c e₃.ζ u v aux₃ *
        ∑ aux₂ : EdgeAux e₂.b J₀ J, edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ v w aux₂ *
        ∑ aux₁ : EdgeAux e₁.b J₀ J, edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ w v aux₁ *
          (wordTrace hJ₀ hJ hJ₀D perm Q₀
            (List.ofFn fun r => WordFactor.joint (fourEdgeWord hJ e₁.b e₂.b e₃.b e₄.b v w v u aux₁ aux₂ aux₃ aux₄ r)) U₀ -
          geodesicWordMeanFlatProbPred p m (fun _ => True)
            (fourEdgeWord hJ e₁.b e₂.b e₃.b e₄.b v w v u aux₁ aux₂ aux₃ aux₄))‖ ≤
        B * (B * (B * (B * ε_w))) :=
      hstep _ _ (by positivity) hb₄ fun aux₄ =>
      hstep _ _ (by positivity) hb₃ fun aux₃ =>
      hstep _ _ (by positivity) hb₂ fun aux₂ =>
      hstep _ _ hεw hb₁ fun aux₁ => by
        have hlen : 1 ≤ fourEdgeLen e₁.b e₂.b e₃.b e₄.b ∧ fourEdgeLen e₁.b e₂.b e₃.b e₄.b + 1 ≤ 12 := by
          unfold fourEdgeLen lenB; cases e₁.b <;> cases e₂.b <;> cases e₃.b <;> cases e₄.b <;> decide
        exact hword hlen.1 hlen.2 (fourEdgeWord hJ e₁.b e₂.b e₃.b e₄.b v w v u aux₁ aux₂ aux₃ aux₄)
    exact htot.trans_eq (by dsimp [B]; ring)
  -- Express LHS as 4-fold sum over `E_r`
  have hMY_eq : MY = Mof ⟨false, α, 0⟩ + Mof ⟨true, β, ξ⟩ := rfl
  let lhsTerm (e₁ e₂ e₃ e₄ : FlatEdgeSpec J₀ J h) : ℂ :=
    (((D : ℝ)⁻¹ : ℂ) *
      (cellProj hJ₀ hJ perm v * Mof e₄ * (cellProj hJ₀ hJ perm u * Mof e₃) *
       (cellProj hJ₀ hJ perm v * Mof e₂) * (cellProj hJ₀ hJ perm w * Mof e₁)).trace)
  let rhsTerm (e₁ e₂ e₃ e₄ : FlatEdgeSpec J₀ J h) : ℂ :=
    ∑ aux₄ : EdgeAux e₄.b J₀ J, edgeFactorWeight hl hJ e₄.b e₄.c e₄.ζ v u aux₄ *
    ∑ aux₃ : EdgeAux e₃.b J₀ J, edgeFactorWeight hl hJ e₃.b e₃.c e₃.ζ u v aux₃ *
    ∑ aux₂ : EdgeAux e₂.b J₀ J, edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ v w aux₂ *
    ∑ aux₁ : EdgeAux e₁.b J₀ J, edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ w v aux₁ *
      geodesicWordMeanFlatProbPred p m (fun _ => True)
        (fourEdgeWord hJ e₁.b e₂.b e₃.b e₄.b v w v u aux₁ aux₂ aux₃ aux₄)
  have hlhs_list : (((D : ℝ)⁻¹ : ℂ) *
      (cellProj hJ₀ hJ perm v * MY * (cellProj hJ₀ hJ perm u * MY) *
       (cellProj hJ₀ hJ perm v * MY) * (cellProj hJ₀ hJ perm w * MY)).trace) =
      (E_r.map fun e₁ => (E_r.map fun e₂ => (E_r.map fun e₃ => (E_r.map fun e₄ =>
        lhsTerm e₁ e₂ e₃ e₄).sum).sum).sum).sum := by
    simp only [hMY_eq, E_r, lhsTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Matrix.add_mul, Matrix.trace_add, mul_add]
  rw [hlhs_list]
  have hlist_sub_norm : ∀ {α : Type} (l : List α) (f g : α → ℂ) {R : ℝ},
      (∀ x ∈ l, ‖f x - g x‖ ≤ R) → ‖(l.map f).sum - (l.map g).sum‖ ≤ (l.length : ℝ) * R := by
    intro α l f g R hfg; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 : (f a + (t.map f).sum) - (g a + (t.map g).sum) = (f a - g a) + ((t.map f).sum - (t.map g).sum) := by ring
      rw [h1]
      have ha := hfg a (List.mem_cons_self ..)
      have ht := ih fun x hx => hfg x (List.mem_cons_of_mem a hx)
      linarith [norm_add_le (f a - g a) ((t.map f).sum - (t.map g).sum)]
  unfold fourEdgeFlatTriplePred
  refine (hlist_sub_norm E_r _ _ (R := (E_r.length : ℝ) * ((E_r.length : ℝ) * ((E_r.length : ℝ) *
      ((2 + 4 * C_t) ^ 4 * K ^ 8 * ε_w)))) fun e₁ he₁ =>
    hlist_sub_norm E_r _ _ fun e₂ he₂ =>
    hlist_sub_norm E_r _ _ fun e₃ he₃ =>
    hlist_sub_norm E_r _ _ fun e₄ he₄ => hquad e₁ e₂ e₃ e₄ he₁ he₂ he₃ he₄).trans_eq ?_
  have hlen : (E_r.length : ℝ) = 2 := by simp [E_r]
  rw [hlen]; ring

/-- **Master Deterministic Sample-Level M4C.1 Comparison:**
on any sample `(perm, U₀)` satisfying `goodAdmitted ∧ chartEventE ∧ pureCellConcEvent12` with
`hsNorm s ξ ≤ chartFixedRadius A_star G_star`, `Joint.gamma F (asBlocks sl permChartMatrix) D`
agrees with `pinchConnectedGamma hl hJ F D p_emp m E_real` up to an explicit fast error
preserving `n_v + 1`, empirical occupancy `p_emp`, and exact unapproximated `weightMean F`. -/
theorem gamma_permChartMatrix_sub_pinchConnected_le (published : MeckesMeckesCor17)
    {lam : ℝ} (hl : 0 < lam) {d : ℕ} (hd : 1 ≤ d) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ 2 ^ d) (hJD : J ∣ 2 ^ d) (hn₀ : 0 < 2 ^ d / J₀)
    {Mbar εH εOcc nStar t δ₂_cum M_cum C_Z C_dress A_star G_star B_F : ℝ}
    (hMbar1 : 1 ≤ Mbar) (hεH0 : 0 ≤ εH) (hnStar : 0 < nStar) (ht : 0 ≤ t)
    (hδ₂_cum : 0 ≤ δ₂_cum) (hM_cum1 : 1 ≤ M_cum)
    (hCZ_nn : 0 ≤ C_Z) (hCd_nn : 0 ≤ C_dress)
    (hA_nn : 0 ≤ A_star) (hG_nn : 0 ≤ G_star) (hBF_nn : 0 ≤ B_F)
    (nBar : Fin J₀ × Fin J → ℝ) {Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ}
    (hm2 : ∀ α : Fin 2 → Fin J₀, ‖normCumulantArray J₀ (coarseMoment hJ₀D Q₀) 2 α - 1‖ ≤ δ₂_cum)
    (hm_bd : ∀ r : ℕ, r ≤ 12 → ∀ α : Fin r → Fin J₀,
      ‖normCumulantArray J₀ (coarseMoment hJ₀D Q₀) r α‖ ≤ M_cum)
    {s h : ℕ} (w : FactorySpace (2 ^ d) J₀)
    (ξ : (Fin (2 ^ d) → ℝ) → HeadIdx4 h → ℂ)
    (hξ : IsHermCyclic h (ξ w.1))
    (hnorm_ξ : hsNorm s (ξ w.1) ≤ chartFixedRadius A_star G_star)
    (hZ_bd : ∀ Q : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ, Q.IsHermitian →
      ‖chartTangent hl hJ₀ hJ w.2.2 (ξ w.1) Q‖ ≤ C_Z * ‖Q‖ ^ 3 * hsNorm s (ξ w.1))
    (hZ_lip : ∀ Q₁ Q₂ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ, Q₁.IsHermitian → Q₂.IsHermitian →
      ‖chartTangent hl hJ₀ hJ w.2.2 (ξ w.1) Q₁ - chartTangent hl hJ₀ hJ w.2.2 (ξ w.1) Q₂‖ ≤
        C_Z * (‖Q₁‖ ^ 2 + ‖Q₁‖ * ‖Q₂‖ + ‖Q₂‖ ^ 2) * ‖Q₁ - Q₂‖ * hsNorm s (ξ w.1))
    (hdress : ∀ a b c e : Fin J₀ × Fin J,
      ‖cellDressedTensor hl hJ (ξ w.1) a b c e‖ ≤ C_dress * hsNorm s (ξ w.1))
    (hgood : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀)
    (hE : chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1)
    (hpure : pureCellConcEvent12 hJ₀ hJ hJ₀D w.2.2 Q₀ t w.2.1)
    (hsize : ∀ u : Fin J₀ × Fin J, nStar ≤ Joint.size (FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2) u))
    (ε_w : ℝ) (hεw_nn : 0 ≤ ε_w)
    (hεw_ge : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ 12 →
      t + wordErrBound J₀ Mbar (k + 1) / ((2 ^ d / J₀ : ℕ) : ℝ) ^ 2 +
        (Fintype.card (RootedCactus (k + 1)) : ℝ) * (((k : ℝ) + 1) * M_cum ^ (k + 1) * δ₂_cum) ≤ ε_w)
    (F : ∀ v, FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2) v →
      ∀ u r, FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2) u →
        FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2) r → ℝ)
    (hF_bd : ∀ v u r, u ≠ v ∧ r ≠ v ∧ u ≠ r → |Joint.weightMean F v u r| ≤ B_F) :
    let D : ℝ := ((2 ^ d : ℕ) : ℝ)
    let K : ℝ := (Fintype.card (Fin J₀ × Fin J) : ℝ)
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
    let p_emp : Fin J₀ × Fin J → ℝ := fun u => Joint.size (FibreOf sl u) / D
    let Q_chart := permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star ξ w
    let E_r := realizedEdges hl hJ₀ hJ Mbar εH εOcc nBar Q₀ (ξ w.1) w.2.2 w.2.1
    let r_s := chartFixedRadius A_star G_star
    let M_blk := 2 * (Mbar + 1) + C_Z * (Mbar + 1) ^ 3 * r_s
    let δ_cal := (2 + 3 * C_Z * (Mbar + 1) ^ 2 * r_s) * ((2 * Mbar + 3) * K * εH)
    let δ_2 := 2 * M_blk * δ_cal + 4 * (2 + 4 * C_dress * r_s) ^ 2 * K ^ 4 * ε_w
    let δ_4 := 4 * M_blk ^ 3 * δ_cal + 16 * (2 + 4 * C_dress * r_s) ^ 4 * K ^ 8 * ε_w
    |Joint.gamma F (asBlocks sl Q_chart) D -
      pinchConnectedGamma hl hJ F D p_emp (coarseMoment hJ₀D Q₀) E_r| ≤
      B_F * K ^ 3 * (D / nStar) * (δ_4 + 2 * δ_2 + (D / nStar) * δ_2 ^ 2) := by
  intro D K sl p_emp Q_chart E_r r_s M_blk δ_cal δ_2 δ_4
  have hD_nat : 0 < 2 ^ d := Nat.two_pow_pos d
  have hDpos : 0 < D := Nat.cast_pos.mpr hD_nat
  have hMbar_pos : 0 < Mbar := lt_of_lt_of_le zero_lt_one hMbar1
  have hr_pos : 0 < r_s := chartFixedRadius_pos A_star G_star
  obtain ⟨href, hocc, hhaar⟩ := hgood
  have hQ0_herm : Q₀.IsHermitian := href.2.2.2.2.2.2.2.2.1
  have hQ0_norm : ‖Q₀‖ ≤ Mbar := href.2.2.2.2.2.2.2.2.2
  have hεH12 : εH ≤ 1 / 2 := href.2.2.2.2.2.1
  have heD : (2 * Mbar + 3) * K * εH ≤ 1 := href.2.2.2.2.2.2.2.1
  let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
  let Q_mat := unblocks sl Q_base
  let Y_mat := conjugateSample hJ₀D w.2.2 w.2.1 Q₀
  let Z_blk := asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 (ξ w.1) Q_mat)
  let α := chartAlpha (FibreOf sl) D Q_base Z_blk
  let β := chartBeta (FibreOf sl) D Q_base Z_blk
  let MY := detEdgeMat hl (h := h) hJ₀ hJ w.2.2 false α 0 Y_mat + detEdgeMat hl hJ₀ hJ w.2.2 true β (ξ w.1) Y_mat
  have hdim : ∑ u : Fin J₀ × Fin J, Joint.size (FibreOf sl u) = D := by
    dsimp only [D, Joint.size]
    rw [← Nat.cast_sum, ← Fintype.card_sigma, Fintype.card_congr (rankEquiv sl), Fintype.card_fin]
  have hY_herm : Y_mat.IsHermitian := conjugateSample_isHermitian hJ₀D w.2.2 w.2.1 hQ0_herm
  have hY_norm : ‖Y_mat‖ ≤ Mbar := (conjugateSample_opNorm_le hJ₀D w.2.2 w.2.1 Q₀).trans hQ0_norm
  have hgood_core := goodBranch_core (E := FibreOf sl) hDpos hdim
    (isHermitian_asBlocks sl hY_herm) (by rw [l2_opNorm_asBlocks]; exact hY_norm)
    hMbar_pos.le hεH0 hεH12 hhaar.1 hhaar.2 heD
  have hQbase_eq : Q_base = calibrateBlocks (FibreOf sl) D (centerBlocks (asBlocks sl Y_mat)) := by
    dsimp only [Q_base]; unfold factoryBaseBlocks; rw [dif_pos ⟨href, hocc, hhaar⟩]
  have hQbase_core : Joint.Core Q_base D ((Mbar + 1) ^ 2) := hQbase_eq ▸ hgood_core.1
  have hQmat_diff : ‖Q_mat - Y_mat‖ ≤ (2 * Mbar + 3) * K * εH := by
    have h1 : Q_mat - Y_mat = unblocks sl (Q_base - asBlocks sl Y_mat) := by
      ext i j; simp [unblocks, asBlocks, Q_mat]
    rw [h1, l2_opNorm_unblocks, hQbase_eq]; exact hgood_core.2
  have hQmat_herm : Q_mat.IsHermitian := isHermitian_unblocks sl hQbase_core.self_adjoint
  have hQmat_norm : ‖Q_mat‖ ≤ Mbar + 1 := by
    calc ‖Q_mat‖ = ‖Y_mat + (Q_mat - Y_mat)‖ := by rw [add_sub_cancel]
      _ ≤ ‖Y_mat‖ + ‖Q_mat - Y_mat‖ := norm_add_le _ _
      _ ≤ Mbar + 1 := by linarith
  have hY_norm1 : ‖Y_mat‖ ≤ Mbar + 1 := by linarith
  have hQchart_eq : Q_chart = unblocks sl (chartBlocks (FibreOf sl) D Q_base Z_blk) := by
    dsimp only [Q_chart]; unfold permChartMatrix; rw [if_pos ⟨⟨href, hocc, hhaar⟩, hE⟩]
  have hQchart_decomp : Q_chart =
      detEdgeMat hl (h := h) hJ₀ hJ w.2.2 false α 0 Q_mat + detEdgeMat hl hJ₀ hJ w.2.2 true β (ξ w.1) Q_mat :=
    hQchart_eq.trans (unblocks_chartBlocks_eq_add_detEdgeMat hl hJ₀ hJ w.2.2 Q_base (ξ w.1))
  have hcadm := chartAdmitted_of_chartEventE hl hd hJ₀ hJ Mbar εH εOcc nBar Q₀
    hA_nn hG_nn hCZ_nn w.2.2 w.2.1 hE hξ hnorm_ξ hZ_bd
  have hQchart_herm : Q_chart.IsHermitian :=
    hQchart_eq ▸ isHermitian_unblocks sl (chartBlocks_isHermitian _ _ hQbase_core.self_adjoint hcadm.1)
  have hαβ : ∀ a b, ‖α a b‖ ≤ 2 ∧ ‖β a b‖ ≤ 1 :=
    norm_chartAlpha_chartBeta_le hA_nn hG_nn hcadm.2.2.1
  have hhs_nn : 0 ≤ hsNorm s (ξ w.1) := Real.sqrt_nonneg _
  have hZQ_norm : ‖chartTangent hl hJ₀ hJ w.2.2 (ξ w.1) Q_mat‖ ≤ C_Z * (Mbar + 1) ^ 3 * r_s :=
    (hZ_bd Q_mat hQmat_herm).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hQmat_norm 3) hCZ_nn)
        hnorm_ξ hhs_nn (by positivity))
  have hZY_norm : ‖chartTangent hl hJ₀ hJ w.2.2 (ξ w.1) Y_mat‖ ≤ C_Z * (Mbar + 1) ^ 3 * r_s :=
    (hZ_bd Y_mat hY_herm).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hY_norm1 3) hCZ_nn)
        hnorm_ξ hhs_nn (by positivity))
  have hZ_diff : ‖chartTangent hl hJ₀ hJ w.2.2 (ξ w.1) Q_mat -
      chartTangent hl hJ₀ hJ w.2.2 (ξ w.1) Y_mat‖ ≤
      3 * C_Z * (Mbar + 1) ^ 2 * r_s * ((2 * Mbar + 3) * K * εH) := by
    have h1 := hZ_lip Q_mat Y_mat hQmat_herm hY_herm
    have hquad : ‖Q_mat‖ ^ 2 + ‖Q_mat‖ * ‖Y_mat‖ + ‖Y_mat‖ ^ 2 ≤ 3 * (Mbar + 1) ^ 2 := by
      have ha := pow_le_pow_left₀ (norm_nonneg _) hQmat_norm 2
      have hb := pow_le_pow_left₀ (norm_nonneg _) hY_norm1 2
      have hc := mul_le_mul hQmat_norm hY_norm1 (norm_nonneg _) (by linarith)
      nlinarith
    calc _ ≤ C_Z * (3 * (Mbar + 1) ^ 2) * ((2 * Mbar + 3) * K * εH) * r_s :=
          h1.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hquad hCZ_nn) hQmat_diff
            (norm_nonneg _) (by positivity)) hnorm_ξ hhs_nn (by positivity))
      _ = _ := by ring
  have hA_bd : ∀ a b, ‖cellProj hJ₀ hJ w.2.2 a * Q_chart * cellProj hJ₀ hJ w.2.2 b‖ ≤ M_blk := fun a b => by
    rw [hQchart_decomp]
    refine (cellProj_pair_edge_opNorm_le hl hJ₀ hJ w.2.2 α β (ξ w.1) Q_mat a b).trans ?_
    have h1 := mul_le_mul (hαβ a b).1 hQmat_norm (norm_nonneg _) (by norm_num)
    have h2 := mul_le_mul (hαβ a b).2 hZQ_norm (norm_nonneg _) zero_le_one
    dsimp [M_blk]; linarith
  have hB_bd : ∀ a b, ‖cellProj hJ₀ hJ w.2.2 a * MY * cellProj hJ₀ hJ w.2.2 b‖ ≤ M_blk := fun a b => by
    refine (cellProj_pair_edge_opNorm_le hl hJ₀ hJ w.2.2 α β (ξ w.1) Y_mat a b).trans ?_
    have h1 := mul_le_mul (hαβ a b).1 hY_norm1 (norm_nonneg _) (by norm_num)
    have h2 := mul_le_mul (hαβ a b).2 hZY_norm (norm_nonneg _) zero_le_one
    dsimp [M_blk]; linarith
  have hAB_diff : ∀ a b, ‖cellProj hJ₀ hJ w.2.2 a * Q_chart * cellProj hJ₀ hJ w.2.2 b -
      cellProj hJ₀ hJ w.2.2 a * MY * cellProj hJ₀ hJ w.2.2 b‖ ≤ δ_cal := fun a b => by
    rw [hQchart_decomp]
    refine (cellProj_pair_edge_diff_le hl hJ₀ hJ w.2.2 α β (ξ w.1) Q_mat Y_mat a b).trans ?_
    have h1 := mul_le_mul (hαβ a b).1 hQmat_diff (norm_nonneg _) (by norm_num)
    have h2 := mul_le_mul (hαβ a b).2 hZ_diff (norm_nonneg _) zero_le_one
    dsimp [δ_cal]; linarith
  have hMblk_nn : 0 ≤ M_blk := by dsimp [M_blk]; positivity
  have hδcal_nn : 0 ≤ δ_cal := by dsimp [δ_cal]; positivity
  have hδ2_nn : 0 ≤ δ_2 := by dsimp [δ_2]; positivity
  have hδ4_nn : 0 ≤ δ_4 := by dsimp [δ_4]; positivity
  have hword_bd : ∀ {k : ℕ}, 1 ≤ k → k + 1 ≤ 12 → ∀ xs : Fin (k + 1) → Fin J₀ × Fin J,
      ‖wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ (List.ofFn fun i => WordFactor.joint (xs i)) w.2.1 -
        geodesicWordMeanFlatProb p_emp (coarseMoment hJ₀D Q₀) xs‖ ≤ ε_w :=
    fun hk1 hk12 xs =>
      (wordTrace_sub_flatProb_emp_le published hk1 hk12 hD_nat hJ₀ hJ hn₀ hJ₀D hJD
        w.2.2 hMbar_pos hQ0_norm hδ₂_cum hM_cum1 hm2 hm_bd hpure xs).trans (hεw_ge _ hk1 hk12)
  have hdress_r : ∀ a b c e, ‖cellDressedTensor hl hJ (ξ w.1) a b c e‖ ≤ C_dress * r_s :=
    fun a b c e => (hdress a b c e).trans (mul_le_mul_of_nonneg_left hnorm_ξ hCd_nn)
  have hmasses := chartBlocks_masses (FibreOf sl) hQbase_core Z_blk
  have hp_pos : ∀ z, 0 < p_emp z := fun z => div_pos (lt_of_lt_of_le hnStar (hsize z)) hDpos
  have hp_le1 : ∀ z, p_emp z ≤ 1 := fun z => (div_le_one hDpos).mpr <| by
    dsimp only [D, Joint.size, FibreOf]
    exact_mod_cast (Fintype.card_subtype_le (fun i : Fin (2 ^ d) => sl i = z)).trans_eq (Fintype.card_fin _)
  -- Per-pair 2-edge flat sum error `≤ δ_2`
  have htwo_err : ∀ v u, v ≠ u →
      ‖twoEdgeFlatSum hl hJ p_emp (coarseMoment hJ₀D Q₀) E_r E_r v u -
        ((p_emp v * p_emp u : ℝ) : ℂ)‖ ≤ δ_2 := by
    intro v u hvu
    have hnev : Nonempty (FibreOf sl v) := by
      have hpos : 0 < Joint.size (FibreOf sl v) := lt_of_lt_of_le hnStar (hsize v)
      dsimp only [Joint.size] at hpos
      exact Fintype.card_pos_iff.mp (by exact_mod_cast hpos)
    have hmass_eq : (((D : ℝ)⁻¹ : ℂ) *
        ((cellProj hJ₀ hJ w.2.2 v * Q_chart * cellProj hJ₀ hJ w.2.2 u) *
         (cellProj hJ₀ hJ w.2.2 u * Q_chart * cellProj hJ₀ hJ w.2.2 v)).trace) =
        ((p_emp v * p_emp u : ℝ) : ℂ) := by
      rw [← mass_asBlocks_eq_cellProj_trace hJ₀ hJ w.2.2 hQchart_herm v u,
        hQchart_eq, asBlocks_unblocks, hmasses v (Classical.choice hnev) u]
      unfold prescribedMass; rw [if_neg hvu.symm, sub_zero]
      dsimp only [p_emp]; push_cast; field_simp [hDpos.ne']
    have hcal2 : ‖(((D : ℝ)⁻¹ : ℂ) *
        ((cellProj hJ₀ hJ w.2.2 v * Q_chart * cellProj hJ₀ hJ w.2.2 u) *
         (cellProj hJ₀ hJ w.2.2 u * Q_chart * cellProj hJ₀ hJ w.2.2 v)).trace) -
        (((D : ℝ)⁻¹ : ℂ) *
        (cellProj hJ₀ hJ w.2.2 v * MY * (cellProj hJ₀ hJ w.2.2 u * MY)).trace)‖ ≤ 2 * M_blk * δ_cal := by
      rw [← trace_cellProj_mul2_simplify, ← mul_sub, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hDpos.le]
      have ht2 := norm_trace_mul2_sub_le hMblk_nn hδcal_nn (hA_bd u v) (hB_bd v u)
        (hAB_diff v u) (hAB_diff u v)
      calc D⁻¹ * ‖_‖ ≤ D⁻¹ * (D * (2 * M_blk * δ_cal)) :=
            mul_le_mul_of_nonneg_left ht2 (inv_nonneg.mpr hDpos.le)
        _ = 2 * M_blk * δ_cal := by field_simp [hDpos.ne']
    have hw2 := twoEdge_MY_sub_flat_le hl hD_nat hJ₀ hJ hJ₀D w.2.2 hQ0_herm w.2.1
      p_emp (coarseMoment hJ₀D Q₀) α β hξ (by positivity) hεw_nn
      (fun a b => (hαβ a b).1) (fun a b => (hαβ a b).2) hdress_r
      (fun hk1 hk6 xs => hword_bd hk1 (by omega) xs) v u
    rw [norm_sub_rev, ← hmass_eq]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      ((((D : ℝ)⁻¹ : ℂ) *
        ((cellProj hJ₀ hJ w.2.2 v * Q_chart * cellProj hJ₀ hJ w.2.2 u) *
         (cellProj hJ₀ hJ w.2.2 u * Q_chart * cellProj hJ₀ hJ w.2.2 v)).trace))
      ((((D : ℝ)⁻¹ : ℂ) * (cellProj hJ₀ hJ w.2.2 v * MY * (cellProj hJ₀ hJ w.2.2 u * MY)).trace))
      (twoEdgeFlatSum hl hJ p_emp (coarseMoment hJ₀D Q₀) E_r E_r v u)
    have hw2' : ‖(((D : ℝ)⁻¹ : ℂ) * (cellProj hJ₀ hJ w.2.2 v * MY * (cellProj hJ₀ hJ w.2.2 u * MY)).trace) -
        twoEdgeFlatSum hl hJ p_emp (coarseMoment hJ₀D Q₀) E_r E_r v u‖ ≤
        4 * (2 + 4 * C_dress * r_s) ^ 2 * K ^ 4 * ε_w := by
      dsimp only at hw2
      rwa [show 4 * (C_dress * r_s) = 4 * C_dress * r_s by ring] at hw2
    dsimp only [δ_2]; linarith
  -- Sum over distinct triples `(v, u, r)`
  unfold Joint.gamma pinchConnectedGamma
  simp only [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ v, |∑ u, ∑ r, _|
      ≤ ∑ _v : Fin J₀ × Fin J, ∑ _u : Fin J₀ × Fin J, ∑ _r : Fin J₀ × Fin J,
          (B_F * (D / nStar) * (δ_4 + 2 * δ_2 + (D / nStar) * δ_2 ^ 2)) := by
        refine Finset.sum_le_sum fun v _ => (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun u _ => (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun r _ => ?_
        by_cases hdist : u ≠ v ∧ r ≠ v ∧ u ≠ r
        · rw [if_pos hdist, if_pos hdist]
          have hnv_ge : nStar ≤ Joint.size (FibreOf sl v) + 1 := by linarith [hsize v]
          have hnv_pos : 0 < Joint.size (FibreOf sl v) + 1 := lt_of_lt_of_le hnStar hnv_ge
          have hcal4 : ‖(((D : ℝ)⁻¹ : ℂ) *
              ((cellProj hJ₀ hJ w.2.2 v * Q_chart * cellProj hJ₀ hJ w.2.2 u) *
               (cellProj hJ₀ hJ w.2.2 u * Q_chart * cellProj hJ₀ hJ w.2.2 v) *
               (cellProj hJ₀ hJ w.2.2 v * Q_chart * cellProj hJ₀ hJ w.2.2 r) *
               (cellProj hJ₀ hJ w.2.2 r * Q_chart * cellProj hJ₀ hJ w.2.2 v)).trace) -
              (((D : ℝ)⁻¹ : ℂ) *
              (cellProj hJ₀ hJ w.2.2 v * MY * (cellProj hJ₀ hJ w.2.2 u * MY) *
               (cellProj hJ₀ hJ w.2.2 v * MY) * (cellProj hJ₀ hJ w.2.2 r * MY)).trace)‖ ≤
              4 * M_blk ^ 3 * δ_cal := by
            rw [← trace_cellProj_mul4_simplify, ← mul_sub, norm_mul, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg hDpos.le]
            have ht4 := norm_trace_mul4_sub_le hMblk_nn hδcal_nn
              (hA_bd v u) (hA_bd u v) (hA_bd v r) (hA_bd r v)
              (hB_bd v u) (hB_bd u v) (hB_bd v r) (hB_bd r v)
              (hAB_diff v u) (hAB_diff u v) (hAB_diff v r) (hAB_diff r v)
            calc D⁻¹ * ‖_‖ ≤ D⁻¹ * (D * (4 * M_blk ^ 3 * δ_cal)) :=
                  mul_le_mul_of_nonneg_left ht4 (inv_nonneg.mpr hDpos.le)
              _ = 4 * M_blk ^ 3 * δ_cal := by field_simp [hDpos.ne']
          have hw4 := fourEdge_MY_sub_flat_le hl hD_nat hJ₀ hJ hJ₀D w.2.2 hQ0_herm w.2.1
            p_emp (coarseMoment hJ₀D Q₀) α β hξ (by positivity) hεw_nn
            (fun a b => (hαβ a b).1) (fun a b => (hαβ a b).2) hdress_r hword_bd v u r
          have hcut := fourEdgeFlatTriple_sub_prod_sub_distinct_norm_le hl hJ (coarseMoment hJ₀D Q₀)
            E_r E_r E_r E_r hdist (hp_pos v) (hp_pos u).le (hp_pos r).le (hp_le1 u) (hp_le1 r)
            hδ2_nn (htwo_err v u hdist.1.symm) (htwo_err v r hdist.2.1.symm)
          have hinv_pv : (p_emp v)⁻¹ ≤ D / nStar := by
            dsimp only [p_emp]; rw [inv_div]
            exact div_le_div_of_nonneg_left hDpos.le hnStar (hsize v)
          have hcum_c : ‖(((D : ℝ)⁻¹ : ℂ) *
              ((cellProj hJ₀ hJ w.2.2 v * Q_chart * cellProj hJ₀ hJ w.2.2 u) *
               (cellProj hJ₀ hJ w.2.2 u * Q_chart * cellProj hJ₀ hJ w.2.2 v) *
               (cellProj hJ₀ hJ w.2.2 v * Q_chart * cellProj hJ₀ hJ w.2.2 r) *
               (cellProj hJ₀ hJ w.2.2 r * Q_chart * cellProj hJ₀ hJ w.2.2 v)).trace -
              ((p_emp u * p_emp v * p_emp r : ℝ) : ℂ)) -
              fourEdgeFlatTriplePred hl hJ p_emp (coarseMoment hJ₀D Q₀) DistinctCorners E_r E_r E_r E_r v u r‖ ≤
              δ_4 + 2 * δ_2 + (D / nStar) * δ_2 ^ 2 := by
            set zQ := (((D : ℝ)⁻¹ : ℂ) *
              ((cellProj hJ₀ hJ w.2.2 v * Q_chart * cellProj hJ₀ hJ w.2.2 u) *
               (cellProj hJ₀ hJ w.2.2 u * Q_chart * cellProj hJ₀ hJ w.2.2 v) *
               (cellProj hJ₀ hJ w.2.2 v * Q_chart * cellProj hJ₀ hJ w.2.2 r) *
               (cellProj hJ₀ hJ w.2.2 r * Q_chart * cellProj hJ₀ hJ w.2.2 v)).trace)
            set zY := (((D : ℝ)⁻¹ : ℂ) *
              (cellProj hJ₀ hJ w.2.2 v * MY * (cellProj hJ₀ hJ w.2.2 u * MY) *
               (cellProj hJ₀ hJ w.2.2 v * MY) * (cellProj hJ₀ hJ w.2.2 r * MY)).trace)
            set zF := fourEdgeFlatTriplePred hl hJ p_emp (coarseMoment hJ₀D Q₀) (fun _ _ _ _ _ => True) E_r E_r E_r E_r v u r
            set zP := ((p_emp u * p_emp v * p_emp r : ℝ) : ℂ)
            set zD := fourEdgeFlatTriplePred hl hJ p_emp (coarseMoment hJ₀D Q₀) DistinctCorners E_r E_r E_r E_r v u r
            have hsp : (zQ - zP) - zD = (zQ - zY) + (zY - zF) + ((zF - zP) - zD) := by ring
            rw [hsp]
            have ht1 := norm_add_le ((zQ - zY) + (zY - zF)) ((zF - zP) - zD)
            have ht2 := norm_add_le (zQ - zY) (zY - zF)
            have hsq_le := mul_le_mul_of_nonneg_right hinv_pv (sq_nonneg δ_2)
            have hw4' : ‖zY - zF‖ ≤ 16 * (2 + 4 * C_dress * r_s) ^ 4 * K ^ 8 * ε_w := by
              dsimp only at hw4
              rwa [show 4 * (C_dress * r_s) = 4 * C_dress * r_s by ring] at hw4
            dsimp only [δ_4]; linarith
          have hcum_r : |Joint.cumulant (asBlocks sl Q_chart) D v u r -
              D * (fourEdgeFlatTriplePred hl hJ p_emp (coarseMoment hJ₀D Q₀) DistinctCorners E_r E_r E_r E_r v u r).re| ≤
              D * (δ_4 + 2 * δ_2 + (D / nStar) * δ_2 ^ 2) := by
            have hrew_r : Joint.cumulant (asBlocks sl Q_chart) D v u r -
                D * (fourEdgeFlatTriplePred hl hJ p_emp (coarseMoment hJ₀D Q₀) DistinctCorners E_r E_r E_r E_r v u r).re =
                D * ((((D : ℝ)⁻¹ : ℂ) *
                  ((cellProj hJ₀ hJ w.2.2 v * Q_chart * cellProj hJ₀ hJ w.2.2 u) *
                   (cellProj hJ₀ hJ w.2.2 u * Q_chart * cellProj hJ₀ hJ w.2.2 v) *
                   (cellProj hJ₀ hJ w.2.2 v * Q_chart * cellProj hJ₀ hJ w.2.2 r) *
                   (cellProj hJ₀ hJ w.2.2 r * Q_chart * cellProj hJ₀ hJ w.2.2 v)).trace -
                  ((p_emp u * p_emp v * p_emp r : ℝ) : ℂ)) -
                  fourEdgeFlatTriplePred hl hJ p_emp (coarseMoment hJ₀D Q₀) DistinctCorners E_r E_r E_r E_r v u r).re := by
              unfold Joint.cumulant
              rw [cross_asBlocks_eq_cellProj_trace hJ₀ hJ w.2.2 hQchart_herm v u r,
                ← Complex.ofReal_inv]
              simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero, p_emp]
              field_simp [hDpos.ne']
            rw [hrew_r, abs_mul, abs_of_pos hDpos]
            exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hcum_c) hDpos.le
          have hfrac_rew : Joint.weightMean F v u r * Joint.cumulant (asBlocks sl Q_chart) D v u r / (Joint.size (FibreOf sl v) + 1) -
              Joint.weightMean F v u r * (D * (fourEdgeFlatTriplePred hl hJ p_emp (coarseMoment hJ₀D Q₀) DistinctCorners E_r E_r E_r E_r v u r).re) / (Joint.size (FibreOf sl v) + 1) =
              Joint.weightMean F v u r * (Joint.cumulant (asBlocks sl Q_chart) D v u r -
                D * (fourEdgeFlatTriplePred hl hJ p_emp (coarseMoment hJ₀D Q₀) DistinctCorners E_r E_r E_r E_r v u r).re) /
                (Joint.size (FibreOf sl v) + 1) := by ring
          rw [hfrac_rew, abs_div, abs_mul, abs_of_pos hnv_pos]
          calc |Joint.weightMean F v u r| * |Joint.cumulant _ D v u r - _| / (Joint.size (FibreOf sl v) + 1)
              ≤ B_F * (D * (δ_4 + 2 * δ_2 + (D / nStar) * δ_2 ^ 2)) / nStar :=
                div_le_div₀ (by positivity) (mul_le_mul (hF_bd v u r hdist) hcum_r (abs_nonneg _) hBF_nn) hnStar hnv_ge
            _ = B_F * (D / nStar) * (δ_4 + 2 * δ_2 + (D / nStar) * δ_2 ^ 2) := by ring
        · rw [if_neg hdist, if_neg hdist, _root_.sub_self, abs_zero]; positivity
    _ = B_F * K ^ 3 * (D / nStar) * (δ_4 + 2 * δ_2 + (D / nStar) * δ_2 ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, K]; ring

end WordAndGammaComparison

end SixBirdsBH.Replica.Gravitational.WallChart
