import SixBirdsBH.Replica.Gravitational.WallFactoryCells

/-! Block transport, L2 operator norm bounds (unitary conjugation, contractive diagonal
pinching, row-decomposed block Schur multipliers), joint diagonal trace centering,
and good-branch Frobenius/mass calibration for the M3 physical factory. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallFactory
open Matrix Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.Joint
open SixBirdsBH.Replica.Scrambling
set_option maxHeartbeats 650000

def unblocks {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C] (s : Fin D → C)
    (B : Matrix (Σ u, FibreOf s u) (Σ u, FibreOf s u) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  B.submatrix (rankEquiv s).symm (rankEquiv s).symm

theorem asBlocks_unblocks {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C] (s : Fin D → C)
    (B : Matrix (Σ u, FibreOf s u) (Σ u, FibreOf s u) ℂ) :
    asBlocks s (unblocks s B) = B := by
  ext p q
  change B ((rankEquiv s).symm (rankEquiv s p)) ((rankEquiv s).symm (rankEquiv s q)) = B p q
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem unblocks_asBlocks {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C] (s : Fin D → C)
    (Q : Matrix (Fin D) (Fin D) ℂ) :
    unblocks s (asBlocks s Q) = Q := by
  ext i j
  change Q (rankEquiv s ((rankEquiv s).symm i)) (rankEquiv s ((rankEquiv s).symm j)) = Q i j
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem isHermitian_asBlocks {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C] (s : Fin D → C)
    {Q : Matrix (Fin D) (Fin D) ℂ} (hQ : Q.IsHermitian) :
    (asBlocks s Q).IsHermitian := by
  ext p q
  simpa [asBlocks] using congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => M (rankEquiv s p) (rankEquiv s q)) hQ

theorem isHermitian_unblocks {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C] (s : Fin D → C)
    {B : Matrix (Σ u, FibreOf s u) (Σ u, FibreOf s u) ℂ} (hB : B.IsHermitian) :
    (unblocks s B).IsHermitian := by
  ext i j
  simpa [unblocks] using congrArg (fun M => M ((rankEquiv s).symm i) ((rankEquiv s).symm j)) hB

private theorem power_eq_norm_sq {I : Type*} [Fintype I] [DecidableEq I] (x : EuclideanSpace ℂ I) :
    power (fun i => x i) = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, power, Complex.normSq_eq_norm_sq]

private theorem l2_opNorm_le_of_power {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I J ℂ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : EuclideanSpace ℂ J, power (A *ᵥ fun j => x j) ≤ M ^ 2 * ‖x‖ ^ 2) :
    ‖A‖ ≤ M := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := I) (n := J)).trans
      LinearMap.toContinuousLinearMap A) x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    have hlhs : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := I) (n := J)).trans
        LinearMap.toContinuousLinearMap A) x‖ ^ 2 = power (A *ᵥ fun j => x j) := by
      simp only [EuclideanSpace.norm_sq_eq, power, Complex.normSq_eq_norm_sq]
      rfl
    rw [hlhs, mul_pow]
    exact h x
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg x))).mp hsq

private theorem l2_opNorm_submatrix_equiv_le {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : J ≃ I) (A : Matrix I I ℂ) :
    ‖A.submatrix e e‖ ≤ ‖A‖ := by
  refine l2_opNorm_le_of_power (A.submatrix e e) (norm_nonneg A) fun x => ?_
  let y : EuclideanSpace ℂ I := WithLp.toLp 2 (fun i => x (e.symm i))
  have hy_norm : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, y]
    exact e.symm.sum_comp (fun j => ‖x j‖ ^ 2)
  have hmul (j : J) : (A.submatrix e e *ᵥ (fun k => x k)) j = (A *ᵥ (fun i => y i)) (e j) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, y]
    have hcomp := e.sum_comp (fun i => A (e j) i * x (e.symm i))
    rw [← hcomp]
    refine Finset.sum_congr rfl fun k _ => by simp
  calc power (A.submatrix e e *ᵥ (fun k => x k))
      = ∑ j : J, Complex.normSq ((A *ᵥ (fun i => y i)) (e j)) := by
          unfold power; exact Finset.sum_congr rfl fun j _ => by rw [hmul j]
    _ = ∑ i : I, Complex.normSq ((A *ᵥ (fun i => y i)) i) := by
          exact e.sum_comp fun i => Complex.normSq ((A *ᵥ fun k => y k) i)
    _ = power (A *ᵥ (fun i => y i)) := rfl
    _ ≤ ‖A‖ ^ 2 * power (fun i => y i) := power_estimate A (fun i => y i)
    _ = ‖A‖ ^ 2 * ‖x‖ ^ 2 := by rw [power_eq_norm_sq, hy_norm]

theorem l2_opNorm_submatrix_equiv {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : J ≃ I) (A : Matrix I I ℂ) :
    ‖A.submatrix e e‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_submatrix_equiv_le e A) ?_
  have hback := l2_opNorm_submatrix_equiv_le e.symm (A.submatrix e e)
  have heq : (A.submatrix e e).submatrix e.symm e.symm = A := by
    ext i j; simp
  simpa [heq] using hback

theorem l2_opNorm_asBlocks {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C] (s : Fin D → C)
    (Q : Matrix (Fin D) (Fin D) ℂ) :
    ‖asBlocks s Q‖ = ‖Q‖ :=
  l2_opNorm_submatrix_equiv (rankEquiv s) Q

theorem l2_opNorm_unblocks {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C] (s : Fin D → C)
    (B : Matrix (Σ u, FibreOf s u) (Σ u, FibreOf s u) ℂ) :
    ‖unblocks s B‖ = ‖B‖ :=
  l2_opNorm_submatrix_equiv (rankEquiv s).symm B

theorem l2_opNorm_unitary_le {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) : ‖U.val‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := by
    have hone : (1 : Matrix I I ℂ) = Matrix.diagonal (fun _ : I => (1 : ℂ)) := by
      ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
    rw [hone, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro _; simp
  have hmul : ‖U.val‖ * ‖U.val‖ ≤ 1 := by
    have hsq := Matrix.l2_opNorm_conjTranspose_mul_self U.val
    have hUU : U.valᴴ * U.val = 1 := U.property.1
    rw [hUU] at hsq
    linarith
  nlinarith [norm_nonneg U.val]

theorem l2_opNorm_unitary_conj_le {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) (A : Matrix I I ℂ) :
    ‖U.val * A * U.valᴴ‖ ≤ ‖A‖ := by
  have hU := l2_opNorm_unitary_le U
  have hUh : ‖U.valᴴ‖ ≤ 1 := by simpa [Matrix.l2_opNorm_conjTranspose] using hU
  calc ‖U.val * A * U.valᴴ‖
      ≤ ‖U.val * A‖ * ‖U.valᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖U.val‖ * ‖A‖) * ‖U.valᴴ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖A‖) * 1 := by
        refine mul_le_mul ?_ hUh (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
        exact mul_le_mul_of_nonneg_right hU (norm_nonneg _)
    _ = ‖A‖ := by ring

/-- Equivalence `Fin J₀ × Fin (D / J₀) ≃ Fin D` matching `jointSlot`'s old-cell coordinate. -/
def coarseEquiv {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) : Fin J₀ × Fin (D / J₀) ≃ Fin D :=
  finProdFinEquiv.trans (finCongr (Nat.mul_div_cancel' hJ₀D))

/-- Block-diagonal coarse Haar unitary on `Fin D`. -/
def coarseBlockMatrix {D J₀ : ℕ} (hJ₀D : J₀ ∣ D)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  (Matrix.of fun p q : Fin J₀ × Fin (D / J₀) =>
    if p.1 = q.1 then (U₀ p.1).val p.2 q.2 else 0).submatrix
      (coarseEquiv hJ₀D).symm (coarseEquiv hJ₀D).symm

theorem coarseBlockMatrix_mem_unitary {D J₀ : ℕ} (hJ₀D : J₀ ∣ D)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    coarseBlockMatrix hJ₀D U₀ ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  let e := coarseEquiv hJ₀D
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [coarseBlockMatrix, Matrix.star_apply, Matrix.submatrix_apply, Matrix.of_apply]
  rw [(coarseEquiv hJ₀D).symm.sum_comp (fun p : Fin J₀ × Fin (D / J₀) =>
    (if ((coarseEquiv hJ₀D).symm i).1 = p.1 then
      (U₀ ((coarseEquiv hJ₀D).symm i).1).val ((coarseEquiv hJ₀D).symm i).2 p.2 else 0) *
    star (if ((coarseEquiv hJ₀D).symm j).1 = p.1 then
      (U₀ ((coarseEquiv hJ₀D).symm j).1).val ((coarseEquiv hJ₀D).symm j).2 p.2 else 0))]
  change (∑ p : Fin J₀ × Fin (D / J₀),
    (if (e.symm i).1 = p.1 then (U₀ (e.symm i).1).val (e.symm i).2 p.2 else 0) *
    star (if (e.symm j).1 = p.1 then (U₀ (e.symm j).1).val (e.symm j).2 p.2 else 0)) = _
  by_cases hij : (e.symm i).1 = (e.symm j).1
  · have heq : (∑ p : Fin J₀ × Fin (D / J₀),
      (if (e.symm i).1 = p.1 then (U₀ (e.symm i).1).val (e.symm i).2 p.2 else 0) *
      star (if (e.symm j).1 = p.1 then (U₀ (e.symm j).1).val (e.symm j).2 p.2 else 0)) =
        ∑ q : Fin (D / J₀), (U₀ (e.symm i).1).val (e.symm i).2 q *
          star ((U₀ (e.symm j).1).val (e.symm j).2 q) := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single_of_mem (e.symm i).1 (Finset.mem_univ _)]
      · simp [hij]
      · intro a _ ha
        simp [ha.symm]
    rw [heq, hij]
    have hUU := congrArg (fun M : Matrix _ _ ℂ => M (e.symm i).2 (e.symm j).2)
      (U₀ (e.symm j).1).property.2
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hUU
    rw [hUU]
    by_cases h2 : (e.symm i).2 = (e.symm j).2
    · have hij_full : i = j := e.symm.injective (Prod.ext hij h2)
      simp [hij_full, h2]
    · have hij_ne : i ≠ j := fun h => h2 (congrArg Prod.snd (congrArg e.symm h))
      simp [hij_ne, h2]
  · have hne_sum : (∑ p : Fin J₀ × Fin (D / J₀),
      (if (e.symm i).1 = p.1 then (U₀ (e.symm i).1).val (e.symm i).2 p.2 else 0) *
      star (if (e.symm j).1 = p.1 then (U₀ (e.symm j).1).val (e.symm j).2 p.2 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases h1 : (e.symm i).1 = p.1
      · have h2 : (e.symm j).1 ≠ p.1 := fun h => hij (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]
    have hij_ne : i ≠ j := fun h => hij (congrArg Prod.fst (congrArg e.symm h))
    rw [hne_sum]
    simp [hij_ne]

/-- Exact physical conjugation `Y = perm U₀ Q₀ U₀* perm*`. -/
def conjugateSample {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (perm : Equiv.Perm (Fin D))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    (Q₀ : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  let U := coarseBlockMatrix hJ₀D U₀
  (U * Q₀ * Uᴴ).submatrix perm.symm perm.symm

theorem conjugateSample_isHermitian {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (perm : Equiv.Perm (Fin D))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    {Q₀ : Matrix (Fin D) (Fin D) ℂ} (hQ₀ : Q₀.IsHermitian) :
    (conjugateSample hJ₀D perm U₀ Q₀).IsHermitian := by
  unfold conjugateSample
  refine Matrix.IsHermitian.submatrix ?_ perm.symm
  let U := coarseBlockMatrix hJ₀D U₀
  change (U * Q₀ * Uᴴ)ᴴ = U * Q₀ * Uᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hQ₀.eq, Matrix.mul_assoc]

theorem conjugateSample_opNorm_le {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (perm : Equiv.Perm (Fin D))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    (Q₀ : Matrix (Fin D) (Fin D) ℂ) :
    ‖conjugateSample hJ₀D perm U₀ Q₀‖ ≤ ‖Q₀‖ := by
  unfold conjugateSample
  rw [l2_opNorm_submatrix_equiv perm.symm]
  exact l2_opNorm_unitary_conj_le ⟨coarseBlockMatrix hJ₀D U₀, coarseBlockMatrix_mem_unitary hJ₀D U₀⟩ Q₀

/-- Contractive block-diagonal pinching on `Σ u, E u`. -/
def pinchBlocks {C : Type*} [DecidableEq C] {E : C → Type*}
    (A : Matrix (Σ u, E u) (Σ u, E u) ℂ) : Matrix (Σ u, E u) (Σ u, E u) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then A p q else 0

/-- Block-diagonal operator assembled from per-block square matrices `f u`. -/
def diagBlocks {C : Type*} [DecidableEq C] {E : C → Type*}
    (f : ∀ u, Matrix (E u) (E u) ℂ) : Matrix (Σ u, E u) (Σ u, E u) ℂ :=
  Matrix.of fun p q => if h : p.1 = q.1 then f p.1 p.2 (cast (congrArg E h.symm) q.2) else 0

/-- Block Schur multiplier by block coefficients `c u v`. -/
def schurMul {C : Type*} {E : C → Type*} (c : C → C → ℂ)
    (A : Matrix (Σ u, E u) (Σ u, E u) ℂ) : Matrix (Σ u, E u) (Σ u, E u) ℂ :=
  Matrix.of fun p q => c p.1 q.1 * A p q

theorem pinchBlocks_opNorm_le {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (A : Matrix (Σ u, E u) (Σ u, E u) ℂ) :
    ‖pinchBlocks A‖ ≤ ‖A‖ := by
  refine l2_opNorm_le_of_power (pinchBlocks A) (norm_nonneg A) fun x => ?_
  let xu : ∀ u, E u → ℂ := fun u i => x ⟨u, i⟩
  have hx_split : power (fun p => x p) = ∑ u : C, power (xu u) := Fintype.sum_sigma _
  have hmul_row (u : C) (i : E u) :
      (pinchBlocks A *ᵥ (fun p => x p)) ⟨u, i⟩ = (rows A u u *ᵥ xu u) i := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma,
      Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [pinchBlocks, rows, xu]
    · intro v _ hv
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [pinchBlocks, hv.symm]
  have hpow_row (u : C) : power (rows A u u *ᵥ xu u) ≤ ‖A‖ ^ 2 * power (xu u) := by
    let yu : (Σ w, E w) → ℂ := fun p => if h : p.1 = u then xu u (cast (congrArg E h) p.2) else 0
    have hyu_pow : power yu = power (xu u) := by
      unfold power
      rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
      · simp [yu]
      · intro v _ hv; simp [yu, hv]
    have hAy (i : E u) : (A *ᵥ yu) ⟨u, i⟩ = (rows A u u *ᵥ xu u) i := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma,
        Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [yu, rows]
      · intro v _ hv; simp [yu, hv]
    have hterm : power (rows A u u *ᵥ xu u) ≤ power (A *ᵥ yu) := by
      unfold power
      rw [Fintype.sum_sigma]
      refine Finset.single_le_sum (fun v _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
        (Finset.mem_univ u) |>.trans_eq' ?_
      exact Finset.sum_congr rfl fun i _ => by rw [hAy i]
    exact hterm.trans ((power_estimate A yu).trans_eq (by rw [hyu_pow]))
  calc power (pinchBlocks A *ᵥ (fun p => x p))
      = ∑ u : C, power (rows A u u *ᵥ xu u) := by
          unfold power
          rw [Fintype.sum_sigma]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => by rw [hmul_row]
    _ ≤ ∑ u : C, (‖A‖ ^ 2 * power (xu u)) := Finset.sum_le_sum fun u _ => hpow_row u
    _ = ‖A‖ ^ 2 * (∑ u : C, power (xu u)) := (Finset.mul_sum _ _ _).symm
    _ = ‖A‖ ^ 2 * ‖x‖ ^ 2 := by rw [← hx_split, power_eq_norm_sq]

theorem diagBlocks_opNorm_le {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (f : ∀ u, Matrix (E u) (E u) ℂ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ u, ‖f u‖ ≤ M) :
    ‖diagBlocks f‖ ≤ M := by
  refine l2_opNorm_le_of_power (diagBlocks f) hM fun x => ?_
  let xu : ∀ u, E u → ℂ := fun u i => x ⟨u, i⟩
  have hx_split : power (fun p => x p) = ∑ u : C, power (xu u) := Fintype.sum_sigma _
  have hmul_row (u : C) (i : E u) :
      (diagBlocks f *ᵥ (fun p => x p)) ⟨u, i⟩ = (f u *ᵥ xu u) i := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma,
      Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [diagBlocks, xu]
    · intro v _ hv
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [diagBlocks, hv.symm]
  have hpow_row (u : C) : power (f u *ᵥ xu u) ≤ M ^ 2 * power (xu u) :=
    (power_estimate (f u) (xu u)).trans <|
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf u) 2)
        (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  calc power (diagBlocks f *ᵥ (fun p => x p))
      = ∑ u : C, power (f u *ᵥ xu u) := by
          unfold power
          rw [Fintype.sum_sigma]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => by rw [hmul_row]
    _ ≤ ∑ u : C, (M ^ 2 * power (xu u)) := Finset.sum_le_sum fun u _ => hpow_row u
    _ = M ^ 2 * (∑ u : C, power (xu u)) := (Finset.mul_sum _ _ _).symm
    _ = M ^ 2 * ‖x‖ ^ 2 := by rw [← hx_split, power_eq_norm_sq]

private theorem l2_opNorm_rows_le {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (A : Matrix (Σ u, E u) (Σ u, E u) ℂ) (v u : C) :
    ‖rows A v u‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
  let y : (Σ w, E w) → ℂ := fun p => if h : p.1 = u then x (cast (congrArg E h) p.2) else 0
  have hy_pow : power y = ‖x‖ ^ 2 := by
    unfold power
    rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
    · simp only [y, ↓reduceDIte, cast_eq, EuclideanSpace.norm_sq_eq, Complex.normSq_eq_norm_sq]
    · intro w _ hw; simp [y, hw]
  have hrow (i : E v) : (A *ᵥ y) ⟨v, i⟩ = (rows A v u *ᵥ (fun k => x k)) i := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma,
      Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
    · simp [y, rows, Matrix.mulVec, dotProduct]
    · intro w _ hw; simp [y, hw]
  have hsq : ‖(EuclideanSpace.equiv (E v) ℂ).symm (rows A v u *ᵥ fun k => x k)‖ ^ 2 ≤
      (‖A‖ * ‖x‖) ^ 2 := by
    calc ‖(EuclideanSpace.equiv (E v) ℂ).symm (rows A v u *ᵥ fun k => x k)‖ ^ 2
        = power (rows A v u *ᵥ fun k => x k) := by
          simp only [EuclideanSpace.norm_sq_eq, power, Complex.normSq_eq_norm_sq]; rfl
      _ ≤ power (A *ᵥ y) := by
          unfold power
          rw [Fintype.sum_sigma]
          refine Finset.single_le_sum (fun w _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
            (Finset.mem_univ v) |>.trans_eq' ?_
          exact Finset.sum_congr rfl fun i _ => by rw [hrow i]
      _ ≤ ‖A‖ ^ 2 * power y := power_estimate A y
      _ = (‖A‖ * ‖x‖) ^ 2 := by rw [hy_pow]; ring
  have heq : ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := E v) (n := E u)).trans
      LinearMap.toContinuousLinearMap (rows A v u)) x =
      (EuclideanSpace.equiv (E v) ℂ).symm (rows A v u *ᵥ fun k => x k) := rfl
  rw [heq]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp hsq

/-- Row-decomposed block Schur multiplier bound: `‖schurMul c A‖ ≤ K * B * ‖A‖`. -/
theorem schurMul_opNorm_le {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (c : C → C → ℂ) {B : ℝ} (hB : 0 ≤ B) (hc : ∀ u v, ‖c u v‖ ≤ B)
    (A : Matrix (Σ u, E u) (Σ u, E u) ℂ) :
    ‖schurMul c A‖ ≤ (Fintype.card C : ℝ) * B * ‖A‖ := by
  have hK : (0 : ℝ) ≤ Fintype.card C := Nat.cast_nonneg _
  refine l2_opNorm_le_of_power (schurMul c A) (by positivity) fun x => ?_
  let xu : ∀ u, EuclideanSpace ℂ (E u) := fun u => WithLp.toLp 2 (fun i => x ⟨u, i⟩)
  have hx_sq : ∑ u : C, ‖xu u‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, xu]
    exact (Fintype.sum_sigma fun p => ‖x p‖ ^ 2).symm
  have hsum_norm : ∑ u : C, ‖xu u‖ ≤ Real.sqrt (Fintype.card C : ℝ) * ‖x‖ := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset C)) (f := fun u => ‖xu u‖)
    simp only [Finset.card_univ] at hcs
    rw [hx_sq] at hcs
    have hrhs : (Fintype.card C : ℝ) * ‖x‖ ^ 2 = (Real.sqrt (Fintype.card C : ℝ) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK]
    rw [hrhs] at hcs
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hcs
  have hrow_vec (v : C) :
      ‖WithLp.toLp 2 (fun i : E v => (schurMul c A *ᵥ (fun p => x p)) ⟨v, i⟩)‖ ≤
        B * ‖A‖ * (∑ u : C, ‖xu u‖) := by
    let rv (u : C) : EuclideanSpace ℂ (E v) :=
      WithLp.toLp 2 (fun i : E v => (rows A v u *ᵥ fun j => xu u j) i)
    have hsplit : WithLp.toLp 2 (fun i : E v => (schurMul c A *ᵥ (fun p => x p)) ⟨v, i⟩) =
        ∑ u : C, c v u • rv u := by
      ext i
      have hof : ((∑ u : C, c v u • rv u).ofLp) i = ∑ u : C, c v u * (rv u).ofLp i := by
        induction (Finset.univ : Finset C) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
      change (schurMul c A *ᵥ fun p => x.ofLp p) ⟨v, i⟩ = (∑ u : C, c v u • rv u).ofLp i
      rw [hof, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [schurMul, Matrix.of_apply, rv, rows, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [xu, Matrix.submatrix_apply, mul_assoc]
    rw [hsplit]
    calc ‖∑ u : C, c v u • rv u‖
        ≤ ∑ u : C, ‖c v u • rv u‖ := norm_sum_le _ _
      _ = ∑ u : C, ‖c v u‖ * ‖rv u‖ := Finset.sum_congr rfl fun u _ => norm_smul _ _
      _ ≤ ∑ u : C, B * (‖A‖ * ‖xu u‖) := by
          refine Finset.sum_le_sum fun u _ => mul_le_mul (hc v u) ?_ (norm_nonneg _) hB
          have hl : ‖rv u‖ ≤ ‖rows A v u‖ * ‖xu u‖ := by
            have hlin := ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := E v) (n := E u)).trans
              LinearMap.toContinuousLinearMap (rows A v u)).le_opNorm (xu u)
            rw [← Matrix.l2_opNorm_def] at hlin
            exact hlin
          exact hl.trans (mul_le_mul_of_nonneg_right (l2_opNorm_rows_le A v u) (norm_nonneg _))
      _ = B * ‖A‖ * ∑ u : C, ‖xu u‖ := by simp_rw [← mul_assoc, ← Finset.mul_sum]
  have hrow_sq (v : C) :
      ‖WithLp.toLp 2 (fun i : E v => (schurMul c A *ᵥ (fun p => x p)) ⟨v, i⟩)‖ ^ 2 ≤
        (Fintype.card C : ℝ) * (B * ‖A‖ * ‖x‖) ^ 2 := by
    have h1 := (hrow_vec v).trans (mul_le_mul_of_nonneg_left hsum_norm (by positivity))
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine hsq1.trans_eq ?_
    have hrt : (Real.sqrt (Fintype.card C : ℝ) * ‖x‖) ^ 2 = (Fintype.card C : ℝ) * ‖x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK]
    rw [mul_pow, hrt]
    ring
  calc power (schurMul c A *ᵥ (fun p => x p))
      = ∑ v : C, ‖WithLp.toLp 2 (fun i : E v => (schurMul c A *ᵥ (fun p => x p)) ⟨v, i⟩)‖ ^ 2 := by
        unfold power
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp [EuclideanSpace.norm_sq_eq, Complex.normSq_eq_norm_sq]
    _ ≤ ∑ _v : C, ((Fintype.card C : ℝ) * (B * ‖A‖ * ‖x‖) ^ 2) :=
        Finset.sum_le_sum fun v _ => hrow_sq v
    _ = ((Fintype.card C : ℝ) * B * ‖A‖) ^ 2 * ‖x‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Joint diagonal-block trace average `(Tr Y_uu).re / n_u` (`0` on empty cells). -/
def blockMean {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (Y : Matrix (Σ u, E u) (Σ u, E u) ℂ) (u : C) : ℝ :=
  (rows Y u u).trace.re / size (E u)

/-- Center each joint diagonal block by subtracting `(Tr Y_uu / n_u) I_u`. -/
def centerBlocks {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (Y : Matrix (Σ u, E u) (Σ u, E u) ℂ) : Matrix (Σ u, E u) (Σ u, E u) ℂ :=
  Y - diagBlocks (fun u => ((blockMean Y u : ℝ) : ℂ) • (1 : Matrix (E u) (E u) ℂ))

theorem centerBlocks_isHermitian {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    {Y : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hY : Y.IsHermitian) :
    (centerBlocks Y).IsHermitian := by
  unfold centerBlocks
  refine Matrix.IsHermitian.sub hY ?_
  ext ⟨u, i⟩ ⟨v, j⟩
  simp only [Matrix.conjTranspose_apply, diagBlocks, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceDIte, cast_eq, StarMul.star_mul, Complex.star_def]
    by_cases hij : j = i
    · subst hij; simp
    · have hij' : i ≠ j := fun h => hij h.symm
      simp [hij, hij']
  · have hvu : v ≠ u := fun h => huv h.symm
    simp [huv, hvu]

private theorem trace_hermitian_im_zero {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (hA : A.IsHermitian) : A.trace.im = 0 := by
  have hconj : star A.trace = A.trace := by
    rw [← Matrix.trace_conjTranspose, hA.eq]
  simpa [Complex.star_def, Complex.conj_eq_iff_im] using hconj

theorem centerBlocks_trace {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    {Y : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hY : Y.IsHermitian) (v : C) :
    (rows (centerBlocks Y) v v).trace = 0 := by
  by_cases hn : Fintype.card (E v) = 0
  · haveI : IsEmpty (E v) := Fintype.card_eq_zero_iff.mp hn
    simp [Matrix.trace]
  · have hn_pos : (0 : ℝ) < size (E v) := by
      unfold size
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hYv : (rows Y v v).IsHermitian := by
      ext i j
      simpa [rows] using congrArg (fun M => M ⟨v, i⟩ ⟨v, j⟩) hY.eq
    have him : (rows Y v v).trace.im = 0 := trace_hermitian_im_zero hYv
    have hre : (rows Y v v).trace = ((rows Y v v).trace.re : ℂ) := by
      apply Complex.ext <;> simp [him]
    have hrows : rows (centerBlocks Y) v v =
        rows Y v v - ((blockMean Y v : ℝ) : ℂ) • (1 : Matrix (E v) (E v) ℂ) := by
      ext i j
      simp only [centerBlocks, rows, diagBlocks, Matrix.submatrix_apply, Matrix.sub_apply,
        Matrix.of_apply, ↓reduceDIte, cast_eq, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    rw [hrows, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, hre, blockMean]
    simp only [smul_eq_mul, Fintype.card_eq_nat_card]
    have hsz : (Nat.card (E v) : ℂ) = (size (E v) : ℂ) := by
      simp [size]
    rw [hsz]
    have hne : (size (E v) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
    push_cast
    field_simp [hne]
    ring

theorem centerBlocks_singleton {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    {Y : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hY : Y.IsHermitian) (v : C)
    (hs : Subsingleton (E v)) :
    rows (centerBlocks Y) v v = 0 := by
  ext i j
  have hij : i = j := hs.allEq i j
  subst hij
  have htr : (rows (centerBlocks Y) v v).trace = 0 := centerBlocks_trace hY v
  rw [Matrix.trace, Finset.sum_eq_single i] at htr
  · simpa [Matrix.diag_apply] using htr
  · intro b _ hb; exact (hb (hs.allEq b i)).elim
  · intro hi; exact (hi (Finset.mem_univ _)).elim

theorem centerBlocks_diff_norm_le {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (Y : Matrix (Σ u, E u) (Σ u, E u) ℂ) {εH : ℝ} (hε : 0 ≤ εH)
    (hm : ∀ u, |blockMean Y u| ≤ εH) :
    ‖centerBlocks Y - Y‖ ≤ εH := by
  have heq : centerBlocks Y - Y =
      -(diagBlocks fun u => ((blockMean Y u : ℝ) : ℂ) • (1 : Matrix (E u) (E u) ℂ)) := by
    unfold centerBlocks; exact sub_sub_cancel_left Y _
  rw [heq, norm_neg]
  refine diagBlocks_opNorm_le _ hε fun u => ?_
  have hdiag : ((blockMean Y u : ℝ) : ℂ) • (1 : Matrix (E u) (E u) ℂ) =
      Matrix.diagonal (fun _ : E u => ((blockMean Y u : ℝ) : ℂ)) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hε]
  intro _
  simpa [Complex.norm_real] using hm u

def prescribedMass {C : Type*} (E : C → Type*) [∀ u, Fintype (E u)]
    [DecidableEq C] (D : ℝ) (u v : C) : ℝ :=
  (size (E u) * size (E v) - (if v = u then 1 else 0)) / D

def calibFactor {C : Type*} [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)]
    [∀ u, DecidableEq (E u)] (D : ℝ) (Y' : Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) : ℝ :=
  if 0 < prescribedMass E D u v then Real.sqrt (mass (rows Y' u v) / prescribedMass E D u v) else 1

def calibrateBlocks {C : Type*} [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)]
    [∀ u, DecidableEq (E u)] (D : ℝ) (Y' : Matrix (Σ u, E u) (Σ u, E u) ℂ) :
    Matrix (Σ u, E u) (Σ u, E u) ℂ :=
  schurMul (fun u v => (((calibFactor E D Y' u v)⁻¹ : ℝ) : ℂ)) Y'

private theorem prescribedMass_symm {C : Type*} [DecidableEq C] (E : C → Type*)
    [∀ u, Fintype (E u)] (D : ℝ) (u v : C) :
    prescribedMass E D u v = prescribedMass E D v u := by
  by_cases huv : u = v <;> simp [prescribedMass, huv, eq_comm (a := v), mul_comm]

private theorem mass_conjTranspose {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ) :
    mass Mᴴ = mass M := by
  have h1 : (Mᴴ * M).trace = (M * Mᴴ).trace := Matrix.trace_mul_comm Mᴴ M
  have hc := congrArg Complex.re h1
  simpa only [mass, Joint.gram, Matrix.conjTranspose_conjTranspose] using hc

private theorem calibFactor_symm {C : Type*} [DecidableEq C] {E : C → Type*}
    [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] {D : ℝ}
    {Y' : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hY' : Y'.IsHermitian) (u v : C) :
    calibFactor E D Y' u v = calibFactor E D Y' v u := by
  unfold calibFactor
  have hrow : rows Y' v u = (rows Y' u v)ᴴ := by
    ext j i
    have := congrArg (fun M => M ⟨v, j⟩ ⟨u, i⟩) hY'.eq.symm
    simpa [rows, Matrix.conjTranspose_apply] using this
  rw [prescribedMass_symm, hrow, mass_conjTranspose]

private theorem mass_nonneg_real {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ) :
    0 ≤ mass M := by
  simp only [mass, Joint.gram, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  have : (M i j * star (M i j)).re = Complex.normSq (M i j) := by
    change (M i j * (starRingEnd ℂ) (M i j)).re = Complex.normSq (M i j)
    rw [Complex.mul_conj]
    simp
  rw [this]
  exact Complex.normSq_nonneg _

private theorem mass_smul_real {I J : Type*} [Fintype I] [Fintype J] (r : ℝ) (M : Matrix I J ℂ) :
    mass ((r : ℂ) • M) = r ^ 2 * mass M := by
  have h : Joint.gram ((r : ℂ) • M) = ((r ^ 2 : ℝ) : ℂ) • Joint.gram M := by
    unfold Joint.gram
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    push_cast; ring_nf
  simp only [mass, h, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private theorem goodBranch_masses {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    {D εH : ℝ} (hD : 0 < D) {Y : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hY : Y.IsHermitian)
    (hε12 : εH ≤ 1 / 2)
    (hf : ∀ u v, 0 < prescribedMass E D u v →
      |calibFactor E D (centerBlocks Y) u v - 1| ≤ εH) :
    ∀ v, E v → ∀ u,
      mass (rows (calibrateBlocks E D (centerBlocks Y)) v u) = prescribedMass E D v u := by
  intro v jv u
  let Y' := centerBlocks Y
  have hrow : rows (calibrateBlocks E D Y') v u =
      (((calibFactor E D Y' v u)⁻¹ : ℝ) : ℂ) • rows Y' v u := by
    ext i k
    simp [calibrateBlocks, schurMul, rows]
  rw [hrow, mass_smul_real]
  by_cases hm : 0 < prescribedMass E D v u
  · have hfb := hf v u hm
    have hf_pos : 0 < calibFactor E D Y' v u := by linarith [(abs_le.mp hfb).1]
    have hsq : (calibFactor E D Y' v u) ^ 2 = mass (rows Y' v u) / prescribedMass E D v u := by
      unfold calibFactor
      rw [if_pos hm]
      exact Real.sq_sqrt (div_nonneg (mass_nonneg_real _) hm.le)
    have hms_pos : 0 < mass (rows Y' v u) := by
      have hm_eq := mul_pos (sq_pos_of_pos hf_pos) hm
      rw [hsq, div_mul_cancel₀ _ hm.ne'] at hm_eq
      exact hm_eq
    rw [inv_pow, hsq, inv_div, div_mul_cancel₀ _ hms_pos.ne']
  · by_cases hve : IsEmpty (E v)
    · exact (hve.elim jv)
    · by_cases hue : IsEmpty (E u)
      · have hzero : mass (rows Y' v u) = 0 := by
          simp [mass, Joint.gram, Matrix.trace, Matrix.mul_apply]
        have hu0 : size (E u) = 0 := by simp [size, Fintype.card_eq_zero]
        have hvu : v ≠ u := fun h => by subst h; exact hue.elim jv
        simp [prescribedMass, hu0, hvu.symm, hzero]
      · haveI : Nonempty (E v) := not_isEmpty_iff.mp hve
        haveI : Nonempty (E u) := not_isEmpty_iff.mp hue
        have hvp : 0 < size (E v) := by
          unfold size; exact Nat.cast_pos.mpr Fintype.card_pos
        have hup : 0 < size (E u) := by
          unfold size; exact Nat.cast_pos.mpr Fintype.card_pos
        have huv : u = v := by
          by_contra hne
          have hpos : 0 < prescribedMass E D v u := by
            unfold prescribedMass
            rw [if_neg hne, sub_zero]
            exact div_pos (mul_pos hvp hup) hD
          exact hm hpos
        subst u
        have hle1 : Fintype.card (E v) ≤ 1 := by
          by_contra hgt
          have hge2 : (2 : ℝ) ≤ size (E v) := by
            unfold size; exact_mod_cast (by omega : 2 ≤ Fintype.card (E v))
          have hpos : 0 < prescribedMass E D v v := by
            unfold prescribedMass
            rw [if_pos rfl]
            exact div_pos (by nlinarith) hD
          exact hm hpos
        have hsub : Subsingleton (E v) := Fintype.card_le_one_iff_subsingleton.mp hle1
        haveI : Unique (E v) := ⟨⟨jv⟩, fun k => hsub.allEq k jv⟩
        have hsz1 : size (E v) = 1 := by simp [size]
        have hr0 : rows Y' v v = 0 := centerBlocks_singleton hY v hsub
        simp [Y', hr0, mass, Joint.gram, prescribedMass, hsz1]

theorem goodBranch_core {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    {D Mbar εH : ℝ} (hD : 0 < D) (hdim : ∑ u, size (E u) = D)
    {Y : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hY : Y.IsHermitian)
    (hYnorm : ‖Y‖ ≤ Mbar) (hMbar : 0 ≤ Mbar)
    (hε0 : 0 ≤ εH) (hε12 : εH ≤ 1 / 2)
    (hmean : ∀ u, |blockMean Y u| ≤ εH)
    (hf : ∀ u v, 0 < prescribedMass E D u v →
      |calibFactor E D (centerBlocks Y) u v - 1| ≤ εH)
    (heD : (2 * Mbar + 3) * (Fintype.card C : ℝ) * εH ≤ 1) :
    Core (calibrateBlocks E D (centerBlocks Y)) D ((Mbar + 1) ^ 2) ∧
    ‖calibrateBlocks E D (centerBlocks Y) - Y‖ ≤ (2 * Mbar + 3) * (Fintype.card C : ℝ) * εH := by
  let _ := hMbar
  let Y' := centerBlocks Y
  let Q := calibrateBlocks E D Y'
  have hY'herm : Y'.IsHermitian := centerBlocks_isHermitian hY
  have hQherm : Q.IsHermitian := by
    ext p q
    simp only [Q, calibrateBlocks, schurMul, Matrix.conjTranspose_apply, Matrix.of_apply,
      StarMul.star_mul, Complex.star_def]
    rw [calibFactor_symm hY'herm p.1 q.1, mul_comm]
    simp only [Complex.conj_ofReal]
    congr 1
    simpa [Matrix.conjTranspose_apply] using congrArg (fun M => M p q) hY'herm.eq
  have hQcenter : ∀ v, (rows Q v v).trace = 0 := by
    intro v
    have hrow : rows Q v v = (((calibFactor E D Y' v v)⁻¹ : ℝ) : ℂ) • rows Y' v v := by
      ext i j; simp [Q, calibrateBlocks, schurMul, rows]
    rw [hrow, Matrix.trace_smul, centerBlocks_trace hY v, smul_zero]
  have hQmass := goodBranch_masses hD hY hε12 hf
  have hY'diff : ‖Y' - Y‖ ≤ εH := centerBlocks_diff_norm_le Y hε0 hmean
  have hY'norm : ‖Y'‖ ≤ Mbar + 1 / 2 := by
    calc ‖Y'‖ = ‖Y + (Y' - Y)‖ := by rw [add_sub_cancel]
      _ ≤ ‖Y‖ + ‖Y' - Y‖ := norm_add_le _ _
      _ ≤ Mbar + εH := add_le_add hYnorm hY'diff
      _ ≤ Mbar + 1 / 2 := by linarith
  have hc_bound (u v : C) : ‖(((calibFactor E D Y' u v)⁻¹ - 1 : ℝ) : ℂ)‖ ≤ 2 * εH := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases hm : 0 < prescribedMass E D u v
    · have hfb := abs_le.mp (hf u v hm)
      have hfpos : 1 / 2 ≤ calibFactor E D Y' u v := by linarith
      have hfgt : 0 < calibFactor E D Y' u v := by linarith
      have hdiff : |(calibFactor E D Y' u v)⁻¹ - 1| =
          |1 - calibFactor E D Y' u v| / calibFactor E D Y' u v := by
        rw [show (calibFactor E D Y' u v)⁻¹ - 1 =
            (1 - calibFactor E D Y' u v) / calibFactor E D Y' u v by field_simp,
          abs_div, abs_of_pos hfgt]
      rw [hdiff, abs_sub_comm]
      have hnum : |calibFactor E D Y' u v - 1| ≤ εH := hf u v hm
      calc |calibFactor E D Y' u v - 1| / calibFactor E D Y' u v
          ≤ εH / (1 / 2) := div_le_div₀ hε0 hnum (by norm_num) hfpos
        _ = 2 * εH := by ring
    · have h1 : calibFactor E D Y' u v = 1 := by simp [calibFactor, hm]
      rw [h1]
      simp [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε0]
  have hschur_diff : Q - Y' =
      schurMul (fun u v => (((calibFactor E D Y' u v)⁻¹ - 1 : ℝ) : ℂ)) Y' := by
    ext p q
    simp [Q, calibrateBlocks, schurMul]
    ring
  have hQ_Y' : ‖Q - Y'‖ ≤ (Fintype.card C : ℝ) * (2 * εH) * (Mbar + 1 / 2) := by
    rw [hschur_diff]
    exact (schurMul_opNorm_le _ (by positivity) hc_bound Y').trans
      (mul_le_mul_of_nonneg_left hY'norm (by positivity))
  have hK : (1 : ℝ) ≤ Fintype.card C := by
    have hne : Nonempty C := by
      by_contra hnc
      haveI : IsEmpty C := not_nonempty_iff.mp hnc
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hdim
      linarith
    exact_mod_cast Fintype.card_pos (α := C)
  have hQY_diff : ‖Q - Y‖ ≤ (2 * Mbar + 3) * (Fintype.card C : ℝ) * εH := by
    calc ‖Q - Y‖ = ‖(Q - Y') + (Y' - Y)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖Q - Y'‖ + ‖Y' - Y‖ := norm_add_le _ _
      _ ≤ (Fintype.card C : ℝ) * (2 * εH) * (Mbar + 1 / 2) + 1 * εH :=
          add_le_add hQ_Y' (by simpa using hY'diff)
      _ ≤ (Fintype.card C : ℝ) * (2 * εH) * (Mbar + 1 / 2) + (Fintype.card C : ℝ) * (2 * εH) := by
          nlinarith
      _ = (2 * Mbar + 3) * (Fintype.card C : ℝ) * εH := by ring
  have hQnorm : ‖Q‖ ≤ Mbar + 1 := by
    calc ‖Q‖ = ‖Y + (Q - Y)‖ := by rw [add_sub_cancel]
      _ ≤ ‖Y‖ + ‖Q - Y‖ := norm_add_le _ _
      _ ≤ Mbar + 1 := add_le_add hYnorm (hQY_diff.trans heD)
  refine ⟨⟨hQherm, hdim, hD, pow_le_pow_left₀ (norm_nonneg _) hQnorm 2, hQcenter, hQmass⟩, hQY_diff⟩

#print axioms unblocks
#print axioms asBlocks_unblocks
#print axioms unblocks_asBlocks
#print axioms isHermitian_asBlocks
#print axioms isHermitian_unblocks
#print axioms l2_opNorm_submatrix_equiv
#print axioms l2_opNorm_asBlocks
#print axioms l2_opNorm_unblocks
#print axioms l2_opNorm_unitary_le
#print axioms l2_opNorm_unitary_conj_le
#print axioms coarseEquiv
#print axioms coarseBlockMatrix
#print axioms coarseBlockMatrix_mem_unitary
#print axioms conjugateSample
#print axioms conjugateSample_isHermitian
#print axioms conjugateSample_opNorm_le
#print axioms pinchBlocks
#print axioms diagBlocks
#print axioms schurMul
#print axioms pinchBlocks_opNorm_le
#print axioms diagBlocks_opNorm_le
#print axioms schurMul_opNorm_le
#print axioms blockMean
#print axioms centerBlocks
#print axioms centerBlocks_isHermitian
#print axioms centerBlocks_trace
#print axioms centerBlocks_singleton
#print axioms centerBlocks_diff_norm_le
#print axioms prescribedMass
#print axioms calibFactor
#print axioms calibrateBlocks
#print axioms goodBranch_core
end SixBirdsBH.Replica.Gravitational.WallFactory
