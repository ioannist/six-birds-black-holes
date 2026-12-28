import SixBirdsBH.Replica.Gravitational.WallHaarConcentration

/-! Conditional block-Haar trace-word recursion, parametric amalgamated free-product
comparison through arbitrary word length (covering degrees 4, 6, and 12 uniformly),
and the decisive degree-4 repeated-middle pilot across all old-label coincidences. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallFactory
open Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory
open scoped ENNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsQGGR
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.Joint
open SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Closure.Approximate.MeckesConcentration
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
set_option maxHeartbeats 650000

local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsHaarMeasure (frameHaar (I := I)) := by
  unfold frameHaar; infer_instance
local instance {D J₀ : ℕ} : IsProbabilityMeasure (coarseHaarMeasure D J₀) :=
  coarseHaarMeasure_isProbability D J₀

/-! ### Section 1: Old-block embeddings, pulled-back joint projections, and list words -/

/-- Diagonal indicator projection onto old coarse block `α : Fin J₀`. -/
def oldBlockProj {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (α : Fin J₀) : CMatrix (Fin D) (Fin D) :=
  Matrix.diagonal fun p : Fin D => if ((coarseEquiv hJ₀D).symm p).1 = α then (1 : ℂ) else 0

/-- Pushforward of `oldBlockProj hJ₀D α` through `perm` (`Π P_α Πᴴ`), deterministic in `U₀`. -/
def oldBlockProjPush {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (perm : Equiv.Perm (Fin D)) (α : Fin J₀) :
    CMatrix (Fin D) (Fin D) :=
  Matrix.diagonal fun p : Fin D => if ((coarseEquiv hJ₀D).symm (perm.symm p)).1 = α then (1 : ℂ) else 0

/-- Pre-Haar joint-cell diagonal projection `Πᴴ P_u Π`. -/
def cellProjPre {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D))
    (u : Fin J₀ × Fin J) : CMatrix (Fin D) (Fin D) :=
  Matrix.diagonal fun p : Fin D => if jointSlot D J₀ J hJ₀ hJ perm (perm p) = u then (1 : ℂ) else 0

/-- Pulled-back joint projection `B_u(U₀) = Uᴴ Πᴴ P_u Π U`. -/
def pulledProj {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (u : Fin J₀ × Fin J)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) : CMatrix (Fin D) (Fin D) :=
  (coarseBlockMatrix hJ₀D U₀)ᴴ * cellProjPre hJ₀ hJ perm u * coarseBlockMatrix hJ₀D U₀

/-- Embed an `n₀ × n₀` matrix `A` on old block `α` and the identity `1` on all other blocks. -/
def embedBlock {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (α : Fin J₀)
    (A : CMatrix (Fin (D / J₀)) (Fin (D / J₀))) : CMatrix (Fin D) (Fin D) :=
  Matrix.of fun i j =>
    let pi := (coarseEquiv hJ₀D).symm i
    let pj := (coarseEquiv hJ₀D).symm j
    if pi.1 = pj.1 then
      if pi.1 = α then A pi.2 pj.2 else if pi.2 = pj.2 then 1 else 0
    else 0

/-- Embed an `n₀ × n₀` matrix `X` on old block `α` and `0` on all other blocks. -/
def embedBlockZero {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (α : Fin J₀)
    (X : CMatrix (Fin (D / J₀)) (Fin (D / J₀))) : CMatrix (Fin D) (Fin D) :=
  Matrix.of fun i j =>
    let pi := (coarseEquiv hJ₀D).symm i
    let pj := (coarseEquiv hJ₀D).symm j
    if pi.1 = α ∧ pj.1 = α then X pi.2 pj.2 else 0

theorem oldBlockProj_opNorm_le {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (α : Fin J₀) :
    ‖oldBlockProj hJ₀D α‖ ≤ 1 := by
  unfold oldBlockProj
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro p; split_ifs <;> simp

theorem oldBlockProjPush_opNorm_le {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (perm : Equiv.Perm (Fin D))
    (α : Fin J₀) : ‖oldBlockProjPush hJ₀D perm α‖ ≤ 1 := by
  unfold oldBlockProjPush
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro p; split_ifs <;> simp

theorem cellProjPre_opNorm_le {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) (u : Fin J₀ × Fin J) :
    ‖cellProjPre hJ₀ hJ perm u‖ ≤ 1 := by
  unfold cellProjPre
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro p; split_ifs <;> simp

theorem pulledProj_opNorm_le {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (u : Fin J₀ × Fin J)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    ‖pulledProj hJ₀ hJ hJ₀D perm u U₀‖ ≤ 1 := by
  unfold pulledProj
  have hU : ‖coarseBlockMatrix hJ₀D U₀‖ ≤ 1 :=
    l2_opNorm_unitary_le ⟨coarseBlockMatrix hJ₀D U₀, coarseBlockMatrix_mem_unitary hJ₀D U₀⟩
  have hUh : ‖(coarseBlockMatrix hJ₀D U₀)ᴴ‖ ≤ 1 := by
    simpa [Matrix.l2_opNorm_conjTranspose] using hU
  calc ‖(coarseBlockMatrix hJ₀D U₀)ᴴ * cellProjPre hJ₀ hJ perm u * coarseBlockMatrix hJ₀D U₀‖
      ≤ ‖(coarseBlockMatrix hJ₀D U₀)ᴴ * cellProjPre hJ₀ hJ perm u‖ * ‖coarseBlockMatrix hJ₀D U₀‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(coarseBlockMatrix hJ₀D U₀)ᴴ‖ * ‖cellProjPre hJ₀ hJ perm u‖) * ‖coarseBlockMatrix hJ₀D U₀‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * 1) * 1 := mul_le_mul
        (mul_le_mul hUh (cellProjPre_opNorm_le hJ₀ hJ perm u) (norm_nonneg _) zero_le_one)
        hU (norm_nonneg _) (by norm_num)
    _ = 1 := by ring

theorem pulledProj_continuous {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (u : Fin J₀ × Fin J) :
    Continuous (pulledProj hJ₀ hJ hJ₀D perm u) := by
  unfold pulledProj
  have hU := coarseBlockMatrix_continuous hJ₀D
  have hUh : Continuous (fun U₀ => (coarseBlockMatrix hJ₀D U₀)ᴴ) := by
    rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
    exact continuous_star.comp (hU.matrix_elem j i)
  exact (hUh.mul continuous_const).mul hU

theorem oldBlockProj_mul_oldBlockProj {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (α β : Fin J₀) :
    oldBlockProj hJ₀D α * oldBlockProj hJ₀D β =
      if α = β then oldBlockProj hJ₀D α else 0 := by
  ext i j
  simp only [oldBlockProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hαβ : α = β
  · subst hαβ
    simp only [↓reduceIte]
    by_cases hij : i = j
    · subst hij; by_cases h : ((coarseEquiv hJ₀D).symm i).1 = α <;> simp [h]
    · simp [hij]
  · simp only [hαβ, ↓reduceIte, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij
      by_cases h1 : ((coarseEquiv hJ₀D).symm i).1 = α
      · simp [h1, hαβ]
      · simp [h1]
    · simp [hij]

theorem oldBlockProj_trace {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (α : Fin J₀) :
    (oldBlockProj hJ₀D α).trace = ((D / J₀ : ℕ) : ℂ) := by
  unfold oldBlockProj
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply, ↓reduceIte]
  rw [← (coarseEquiv hJ₀D).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβ; simp [hβ]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem oldBlockProj_comm_coarseBlockMatrix {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (α : Fin J₀)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    oldBlockProj hJ₀D α * coarseBlockMatrix hJ₀D U₀ =
      coarseBlockMatrix hJ₀D U₀ * oldBlockProj hJ₀D α := by
  ext i j
  simp only [oldBlockProj, Matrix.diagonal_mul, Matrix.mul_diagonal, coarseBlockMatrix,
    Matrix.submatrix_apply, Matrix.of_apply]
  by_cases h1 : ((coarseEquiv hJ₀D).symm i).1 = ((coarseEquiv hJ₀D).symm j).1
  · simp [h1]
  · simp [h1]

private theorem coarseEquiv_symm_fst_eq_jointSlot_fst' {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D)) (p : Fin D) :
    ((coarseEquiv hJ₀D).symm (perm.symm p)).1 = (jointSlot D J₀ J hJ₀ hJ perm p).1 := by
  have hD : 0 < D := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact p.elim0)
  have hcond : 0 < D ∧ J₀ ∣ D ∧ J ∣ D := ⟨hD, hJ₀D, hJD⟩
  have h1 : (coarseEquiv hJ₀D).symm (perm.symm p) =
      (⟨(perm.symm p).val / (D / J₀),
          Nat.div_lt_of_lt_mul (by rw [Nat.div_mul_cancel hJ₀D]; exact (perm.symm p).isLt)⟩,
       ⟨(perm.symm p).val % (D / J₀),
          Nat.mod_lt _ (Nat.div_pos (Nat.le_of_dvd hD hJ₀D) hJ₀)⟩) := by
    apply (coarseEquiv hJ₀D).injective
    rw [Equiv.apply_symm_apply]
    ext
    simp only [coarseEquiv]
    exact (Nat.mod_add_div _ _).symm
  rw [h1]
  simp only [jointSlot, hD, hJ₀D, hJD, and_self, ↓reduceDIte]

private theorem coarseEquiv_symm_snd_inj_on_fibre' {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D)) (u : Fin J₀ × Fin J)
    {p q : FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u}
    (h : ((coarseEquiv hJ₀D).symm (perm.symm p.val)).2 =
         ((coarseEquiv hJ₀D).symm (perm.symm q.val)).2) : p = q := by
  apply Subtype.ext
  apply perm.symm.injective
  apply (coarseEquiv hJ₀D).symm.injective
  apply Prod.ext
  · rw [coarseEquiv_symm_fst_eq_jointSlot_fst' hJ₀ hJ hJ₀D hJD perm p.val,
        coarseEquiv_symm_fst_eq_jointSlot_fst' hJ₀ hJ hJ₀D hJD perm q.val, p.property, q.property]
  · exact h

theorem oldBlockProj_mul_cellProjPre {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D))
    (α : Fin J₀) (u : Fin J₀ × Fin J) :
    oldBlockProj hJ₀D α * cellProjPre hJ₀ hJ perm u =
      if u.1 = α then cellProjPre hJ₀ hJ perm u else 0 := by
  ext i j
  simp only [oldBlockProj, cellProjPre, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hu : u.1 = α
  · simp only [hu, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      by_cases hslot : jointSlot D J₀ J hJ₀ hJ perm (perm i) = u
      · have hf : ((coarseEquiv hJ₀D).symm i).1 = α := by
          have h := coarseEquiv_symm_fst_eq_jointSlot_fst' hJ₀ hJ hJ₀D hJD perm (perm i)
          simp only [Equiv.symm_apply_apply] at h
          rw [h, hslot, hu]
        simp [hslot, hf]
      · simp [hslot]
    · simp [hij]
  · simp only [hu, ↓reduceIte, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hslot : jointSlot D J₀ J hJ₀ hJ perm (perm i) = u
      · have hf : ((coarseEquiv hJ₀D).symm i).1 ≠ α := by
          have h := coarseEquiv_symm_fst_eq_jointSlot_fst' hJ₀ hJ hJ₀D hJD perm (perm i)
          simp only [Equiv.symm_apply_apply] at h
          rw [h, hslot]; exact hu
        simp [hslot, hf]
      · simp [hslot]
    · simp [hij]

theorem cellProjPre_mul_oldBlockProj {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D))
    (u : Fin J₀ × Fin J) (α : Fin J₀) :
    cellProjPre hJ₀ hJ perm u * oldBlockProj hJ₀D α =
      if u.1 = α then cellProjPre hJ₀ hJ perm u else 0 := by
  have hcomm : cellProjPre hJ₀ hJ perm u * oldBlockProj hJ₀D α =
      oldBlockProj hJ₀D α * cellProjPre hJ₀ hJ perm u := by
    ext i j
    simp only [cellProjPre, oldBlockProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp [mul_comm]
    · simp [hij]
  rw [hcomm, oldBlockProj_mul_cellProjPre hJ₀ hJ hJ₀D hJD perm α u]

theorem cellProjPre_mul_cellProjPre {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) (u v : Fin J₀ × Fin J) :
    cellProjPre hJ₀ hJ perm u * cellProjPre hJ₀ hJ perm v =
      if u = v then cellProjPre hJ₀ hJ perm u else 0 := by
  ext i j
  simp only [cellProjPre, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    by_cases hij : i = j
    · subst hij; by_cases h : jointSlot D J₀ J hJ₀ hJ perm (perm i) = u <;> simp [h]
    · simp [hij]
  · simp only [huv, ↓reduceIte, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij
      by_cases h1 : jointSlot D J₀ J hJ₀ hJ perm (perm i) = u
      · simp [h1, huv]
      · simp [h1]
    · simp [hij]

theorem coarseBlockMatrix_conjTranspose_mul {D J₀ : ℕ} (hJ₀D : J₀ ∣ D)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    (coarseBlockMatrix hJ₀D U₀)ᴴ * coarseBlockMatrix hJ₀D U₀ = 1 :=
  (Matrix.mem_unitaryGroup_iff'.mp (coarseBlockMatrix_mem_unitary hJ₀D U₀))

theorem coarseBlockMatrix_mul_conjTranspose {D J₀ : ℕ} (hJ₀D : J₀ ∣ D)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    coarseBlockMatrix hJ₀D U₀ * (coarseBlockMatrix hJ₀D U₀)ᴴ = 1 :=
  (Matrix.mem_unitaryGroup_iff.mp (coarseBlockMatrix_mem_unitary hJ₀D U₀))

theorem oldBlockProj_comm_coarseBlockMatrix_conjTranspose {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (α : Fin J₀)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    oldBlockProj hJ₀D α * (coarseBlockMatrix hJ₀D U₀)ᴴ =
      (coarseBlockMatrix hJ₀D U₀)ᴴ * oldBlockProj hJ₀D α := by
  have hH : (oldBlockProj hJ₀D α)ᴴ = oldBlockProj hJ₀D α := by
    ext i j
    simp only [Matrix.conjTranspose_apply, oldBlockProj, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; split_ifs <;> simp
    · simp [hij, Ne.symm hij]
  have h := congrArg Matrix.conjTranspose (oldBlockProj_comm_coarseBlockMatrix hJ₀D α U₀)
  simp only [Matrix.conjTranspose_mul, hH] at h
  exact h.symm

theorem oldBlockProj_mul_pulledProj {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D))
    (α : Fin J₀) (u : Fin J₀ × Fin J) (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    oldBlockProj hJ₀D α * pulledProj hJ₀ hJ hJ₀D perm u U₀ =
      if u.1 = α then pulledProj hJ₀ hJ hJ₀D perm u U₀ else 0 := by
  unfold pulledProj
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
    oldBlockProj_comm_coarseBlockMatrix_conjTranspose hJ₀D α U₀,
    Matrix.mul_assoc (coarseBlockMatrix hJ₀D U₀)ᴴ,
    oldBlockProj_mul_cellProjPre hJ₀ hJ hJ₀D hJD perm α u]
  split_ifs <;> simp [Matrix.mul_assoc]

theorem pulledProj_mul_oldBlockProj {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D))
    (u : Fin J₀ × Fin J) (α : Fin J₀) (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    pulledProj hJ₀ hJ hJ₀D perm u U₀ * oldBlockProj hJ₀D α =
      if u.1 = α then pulledProj hJ₀ hJ hJ₀D perm u U₀ else 0 := by
  unfold pulledProj
  rw [Matrix.mul_assoc, ← oldBlockProj_comm_coarseBlockMatrix hJ₀D α U₀,
    ← Matrix.mul_assoc, Matrix.mul_assoc (coarseBlockMatrix hJ₀D U₀)ᴴ,
    cellProjPre_mul_oldBlockProj hJ₀ hJ hJ₀D hJD perm u α]
  split_ifs <;> simp [Matrix.mul_assoc]

theorem pulledProj_mul_pulledProj {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (perm : Equiv.Perm (Fin D))
    (u v : Fin J₀ × Fin J) (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    pulledProj hJ₀ hJ hJ₀D perm u U₀ * pulledProj hJ₀ hJ hJ₀D perm v U₀ =
      if u = v then pulledProj hJ₀ hJ hJ₀D perm u U₀ else 0 := by
  unfold pulledProj
  have h1 : (coarseBlockMatrix hJ₀D U₀)ᴴ * cellProjPre hJ₀ hJ perm u * coarseBlockMatrix hJ₀D U₀ *
      ((coarseBlockMatrix hJ₀D U₀)ᴴ * cellProjPre hJ₀ hJ perm v * coarseBlockMatrix hJ₀D U₀) =
      (coarseBlockMatrix hJ₀D U₀)ᴴ *
        (cellProjPre hJ₀ hJ perm u * (coarseBlockMatrix hJ₀D U₀ * (coarseBlockMatrix hJ₀D U₀)ᴴ) *
          cellProjPre hJ₀ hJ perm v) * coarseBlockMatrix hJ₀D U₀ := by
    noncomm_ring
  rw [h1, coarseBlockMatrix_mul_conjTranspose hJ₀D U₀, Matrix.mul_one,
    cellProjPre_mul_cellProjPre hJ₀ hJ perm u v]
  split_ifs <;> simp

theorem pulledProj_trace {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (perm : Equiv.Perm (Fin D))
    (u : Fin J₀ × Fin J) (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    (pulledProj hJ₀ hJ hJ₀D perm u U₀).trace =
      (size (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) : ℂ) := by
  unfold pulledProj
  rw [Matrix.trace_mul_cycle, coarseBlockMatrix_mul_conjTranspose hJ₀D U₀, Matrix.one_mul]
  unfold cellProjPre
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply, ↓reduceIte]
  rw [Equiv.sum_comp perm (fun x => if jointSlot D J₀ J hJ₀ hJ perm x = u then (1 : ℂ) else 0)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change ((Finset.univ.filter fun x : Fin D => jointSlot D J₀ J hJ₀ hJ perm x = u).card : ℂ) =
    ((Fintype.card {x : Fin D // jointSlot D J₀ J hJ₀ hJ perm x = u} : ℕ) : ℂ)
  rw [Fintype.card_subtype]

theorem embedBlock_conjTranspose {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (α : Fin J₀)
    (A : CMatrix (Fin (D / J₀)) (Fin (D / J₀))) :
    (embedBlock hJ₀D α A)ᴴ = embedBlock hJ₀D α Aᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, embedBlock, Matrix.of_apply]
  by_cases h1 : ((coarseEquiv hJ₀D).symm j).1 = ((coarseEquiv hJ₀D).symm i).1
  · rw [if_pos h1, if_pos h1.symm, ← h1]
    by_cases h2 : ((coarseEquiv hJ₀D).symm j).1 = α
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : ((coarseEquiv hJ₀D).symm j).2 = ((coarseEquiv hJ₀D).symm i).2
      · rw [if_pos h3, if_pos h3.symm]; simp
      · rw [if_neg h3, if_neg (Ne.symm h3)]; simp
  · rw [if_neg h1, if_neg (Ne.symm h1)]; simp

theorem coarseBlockMatrix_update_mul_right {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (α : Fin J₀)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    (V : Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    coarseBlockMatrix hJ₀D (Function.update U₀ α (U₀ α * V)) =
      coarseBlockMatrix hJ₀D U₀ * embedBlock hJ₀D α V.val := by
  ext i j
  simp only [Matrix.mul_apply, coarseBlockMatrix, embedBlock, Matrix.submatrix_apply, Matrix.of_apply]
  rw [← (coarseEquiv hJ₀D).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  by_cases hij : ((coarseEquiv hJ₀D).symm i).1 = ((coarseEquiv hJ₀D).symm j).1
  · rw [if_pos hij, Finset.sum_eq_single ((coarseEquiv hJ₀D).symm i).1]
    · simp only [↓reduceIte, ← hij]
      by_cases hα : ((coarseEquiv hJ₀D).symm i).1 = α
      · rw [hα, Function.update_self, Submonoid.coe_mul, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => by simp
      · rw [Function.update_of_ne hα]
        simp only [hα, ↓reduceIte]
        rw [Finset.sum_eq_single ((coarseEquiv hJ₀D).symm j).2]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
    · intro β _ hβ
      refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hβ]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [if_neg hij]
    symm
    refine Finset.sum_eq_zero fun β _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : ((coarseEquiv hJ₀D).symm i).1 = β
    · have h2 : β ≠ ((coarseEquiv hJ₀D).symm j).1 := by rwa [← h1]
      simp [h1, h2]
    · simp [h1]

theorem pulledProj_update_mul_right {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (α : Fin J₀) (u : Fin J₀ × Fin J)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    (V : Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    pulledProj hJ₀ hJ hJ₀D perm u (Function.update U₀ α (U₀ α * V)) =
      (embedBlock hJ₀D α V.val)ᴴ * pulledProj hJ₀ hJ hJ₀D perm u U₀ * embedBlock hJ₀D α V.val := by
  unfold pulledProj
  rw [coarseBlockMatrix_update_mul_right hJ₀D α U₀ V, Matrix.conjTranspose_mul]
  noncomm_ring

theorem embedBlock_comm_oldBlockProj {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (α β : Fin J₀)
    (A : CMatrix (Fin (D / J₀)) (Fin (D / J₀))) :
    oldBlockProj hJ₀D β * embedBlock hJ₀D α A = embedBlock hJ₀D α A * oldBlockProj hJ₀D β := by
  ext i j
  simp only [oldBlockProj, embedBlock, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
  by_cases h1 : ((coarseEquiv hJ₀D).symm i).1 = ((coarseEquiv hJ₀D).symm j).1
  · rw [if_pos h1, ← h1]; by_cases h2 : ((coarseEquiv hJ₀D).symm i).1 = β <;> simp [h2]
  · simp [h1]

theorem embedBlock_unitary {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (α : Fin J₀)
    (V : Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    (embedBlock hJ₀D α V.val)ᴴ * embedBlock hJ₀D α V.val = 1 := by
  have h := coarseBlockMatrix_conjTranspose_mul hJ₀D (Function.update (fun _ => 1) α V)
  have heq : coarseBlockMatrix hJ₀D (Function.update (fun _ => 1) α V) = embedBlock hJ₀D α V.val := by
    ext i j
    simp only [coarseBlockMatrix, embedBlock, Matrix.submatrix_apply, Matrix.of_apply]
    by_cases h1 : ((coarseEquiv hJ₀D).symm i).1 = ((coarseEquiv hJ₀D).symm j).1
    · rw [if_pos h1, if_pos h1]
      by_cases h2 : ((coarseEquiv hJ₀D).symm i).1 = α
      · rw [h2, Function.update_self]; simp
      · rw [Function.update_of_ne h2]; simp [h2, Matrix.one_apply]
    · simp [h1]
  rwa [heq] at h

theorem embedBlock_opNorm_le {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (α : Fin J₀)
    (V : Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    ‖embedBlock hJ₀D α V.val‖ ≤ 1 := by
  have heq : coarseBlockMatrix hJ₀D (Function.update (fun _ => 1) α V) = embedBlock hJ₀D α V.val := by
    ext i j
    simp only [coarseBlockMatrix, embedBlock, Matrix.submatrix_apply, Matrix.of_apply]
    by_cases h1 : ((coarseEquiv hJ₀D).symm i).1 = ((coarseEquiv hJ₀D).symm j).1
    · rw [if_pos h1, if_pos h1]
      by_cases h2 : ((coarseEquiv hJ₀D).symm i).1 = α
      · rw [h2, Function.update_self]; simp
      · rw [Function.update_of_ne h2]; simp [h2, Matrix.one_apply]
    · simp [h1]
  rw [← heq]
  exact l2_opNorm_unitary_le ⟨_, coarseBlockMatrix_mem_unitary hJ₀D _⟩

theorem oldBlockProj_update_conj {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (α β : Fin J₀)
    (V : Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    (embedBlock hJ₀D α V.val)ᴴ * oldBlockProj hJ₀D β * embedBlock hJ₀D α V.val =
      oldBlockProj hJ₀D β := by
  rw [Matrix.mul_assoc, embedBlock_comm_oldBlockProj hJ₀D α β V.val, ← Matrix.mul_assoc,
    embedBlock_unitary hJ₀D α V, Matrix.one_mul]

/-- List-based alternating matrix word `M_0 Q_0 M_1 Q_0 ⋯ M_{k-1} Q_0`. -/
def listWordProd {I : Type*} [Fintype I] [DecidableEq I] (Q : Matrix I I ℂ) :
    List (Matrix I I ℂ) → Matrix I I ℂ
  | [] => 1
  | M :: Ms => M * Q * listWordProd Q Ms

theorem listWordProd_append {I : Type*} [Fintype I] [DecidableEq I] (Q : Matrix I I ℂ)
    (L R : List (Matrix I I ℂ)) :
    listWordProd Q (L ++ R) = listWordProd Q L * listWordProd Q R := by
  induction L with
  | nil => simp [listWordProd]
  | cons M Ms ih => simp only [List.cons_append, listWordProd, ih, Matrix.mul_assoc]

theorem listWordProd_ofFn_eq_wordProd {I : Type*} [Fintype I] [DecidableEq I] (Q : Matrix I I ℂ) :
    ∀ (k : ℕ) (B : Fin k → Matrix I I ℂ), listWordProd Q (List.ofFn B) = wordProd k B Q
  | 0, _ => rfl
  | k + 1, B => by
      rw [List.ofFn_succ', List.concat_eq_append, listWordProd_append, listWordProd_ofFn_eq_wordProd Q k, wordProd]
      simp [listWordProd]

theorem listWordProd_opNorm_le {I : Type} [Fintype I] [DecidableEq I] {Q : CMatrix I I} {M : ℝ}
    (hM : 0 ≤ M) (hQ : ‖Q‖ ≤ M) :
    ∀ (Bs : List (CMatrix I I)), (∀ B ∈ Bs, ‖B‖ ≤ 1) → ‖listWordProd Q Bs‖ ≤ M ^ Bs.length
  | [], _ => by
      simp only [listWordProd, List.length_nil, pow_zero]
      have h1 : (1 : CMatrix I I) = Matrix.diagonal (fun _ : I => (1 : ℂ)) := by
        ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
      rw [h1, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro _; simp
  | B :: Bs, hBs => by
      simp only [listWordProd, List.length_cons, pow_succ']
      have hB : ‖B‖ ≤ 1 := hBs B List.mem_cons_self
      have htail := listWordProd_opNorm_le hM hQ Bs (fun x hx => hBs x (List.mem_cons_of_mem _ hx))
      have hBQ : ‖B * Q‖ ≤ M :=
        (Matrix.l2_opNorm_mul _ _).trans <|
          (mul_le_mul hB hQ (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul hBQ htail (norm_nonneg _) hM)

/-- Factors in an alternating coarse/joint trace word: either a pulled-back joint projection `B_u`
or a deterministic old-block projection `P_α`. -/
inductive WordFactor (J₀ J : ℕ) : Type
  | joint (u : Fin J₀ × Fin J) : WordFactor J₀ J
  | old (α : Fin J₀) : WordFactor J₀ J
  deriving DecidableEq

/-- Pulled-back matrix realization of a `WordFactor`. -/
def factorMatrix {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (f : WordFactor J₀ J)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) : CMatrix (Fin D) (Fin D) :=
  match f with
  | WordFactor.joint u => pulledProj hJ₀ hJ hJ₀D perm u U₀
  | WordFactor.old α => oldBlockProj hJ₀D α

/-- Deterministic pushforward matrix realization of a `WordFactor` (in the `conjugateSample` frame). -/
def pushFactorMatrix {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (f : WordFactor J₀ J) : CMatrix (Fin D) (Fin D) :=
  match f with
  | WordFactor.joint u => cellProj hJ₀ hJ perm u
  | WordFactor.old α => oldBlockProjPush hJ₀D perm α

theorem factorMatrix_opNorm_le {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (f : WordFactor J₀ J)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    ‖factorMatrix hJ₀ hJ hJ₀D perm f U₀‖ ≤ 1 := by
  cases f with
  | joint u => exact pulledProj_opNorm_le hJ₀ hJ hJ₀D perm u U₀
  | old α => exact oldBlockProj_opNorm_le hJ₀D α

theorem pushFactorMatrix_opNorm_le {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (f : WordFactor J₀ J) :
    ‖pushFactorMatrix hJ₀ hJ hJ₀D perm f‖ ≤ 1 := by
  cases f with
  | joint u => exact cellProj_opNorm_le hJ₀ hJ perm u
  | old α => exact oldBlockProjPush_opNorm_le hJ₀D perm α

theorem factorMatrix_continuous {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (f : WordFactor J₀ J) :
    Continuous (factorMatrix hJ₀ hJ hJ₀D perm f) := by
  cases f with
  | joint u => exact pulledProj_continuous hJ₀ hJ hJ₀D perm u
  | old α => exact continuous_const

theorem factorMatrix_update_mul_right {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (α : Fin J₀) (f : WordFactor J₀ J)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    (V : Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    factorMatrix hJ₀ hJ hJ₀D perm f (Function.update U₀ α (U₀ α * V)) =
      (embedBlock hJ₀D α V.val)ᴴ * factorMatrix hJ₀ hJ hJ₀D perm f U₀ * embedBlock hJ₀D α V.val := by
  cases f with
  | joint u => exact pulledProj_update_mul_right hJ₀ hJ hJ₀D perm α u U₀ V
  | old β => exact (oldBlockProj_update_conj hJ₀D α β V).symm

/-- Normalized trace `D⁻¹ Tr(M_0 Q_0 ⋯ M_{k-1} Q_0)` of a `WordFactor` word. -/
def wordTrace {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (Q₀ : CMatrix (Fin D) (Fin D)) (w : List (WordFactor J₀ J))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) : ℂ :=
  ((D : ℂ))⁻¹ * (listWordProd Q₀ (w.map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)).trace

theorem wordTrace_eq_traceWord {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (Q₀ : CMatrix (Fin D) (Fin D)) (w : List (WordFactor J₀ J))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    wordTrace hJ₀ hJ hJ₀D perm Q₀ w U₀ =
      traceWord hJ₀D perm Q₀ (fun r : Fin w.length => pushFactorMatrix hJ₀ hJ hJ₀D perm (w.get r)) U₀ := by
  unfold wordTrace traceWord
  congr 1
  rw [← listWordProd_ofFn_eq_wordProd]
  let U := coarseBlockMatrix hJ₀D U₀
  have hUUh : U * Uᴴ = 1 := coarseBlockMatrix_mul_conjTranspose hJ₀D U₀
  have hUhU : Uᴴ * U = 1 := coarseBlockMatrix_conjTranspose_mul hJ₀D U₀
  have hsub_mul (A B : CMatrix (Fin D) (Fin D)) :
      (A * B).submatrix perm.symm perm.symm =
        A.submatrix perm.symm perm.symm * B.submatrix perm.symm perm.symm := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    exact (perm.symm.sum_comp (fun k => A (perm.symm i) k * B k (perm.symm j))).symm
  have hpush (f : WordFactor J₀ J) :
      pushFactorMatrix hJ₀ hJ hJ₀D perm f * conjugateSample hJ₀D perm U₀ Q₀ =
        (U * (factorMatrix hJ₀ hJ hJ₀D perm f U₀ * Q₀) * Uᴴ).submatrix perm.symm perm.symm := by
    have hstep : pushFactorMatrix hJ₀ hJ hJ₀D perm f =
        (U * factorMatrix hJ₀ hJ hJ₀D perm f U₀ * Uᴴ).submatrix perm.symm perm.symm := by
      cases f with
      | joint u =>
        simp only [pushFactorMatrix, factorMatrix, pulledProj]
        have hcancel : U * (Uᴴ * cellProjPre hJ₀ hJ perm u * U) * Uᴴ = cellProjPre hJ₀ hJ perm u := by
          calc U * (Uᴴ * cellProjPre hJ₀ hJ perm u * U) * Uᴴ
              = (U * Uᴴ) * cellProjPre hJ₀ hJ perm u * (U * Uᴴ) := by noncomm_ring
            _ = cellProjPre hJ₀ hJ perm u := by rw [hUUh, Matrix.one_mul, Matrix.mul_one]
        rw [hcancel]
        ext i j
        simp only [cellProj, cellProjPre, Matrix.submatrix_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : perm.symm i ≠ perm.symm j := fun h => hij (perm.symm.injective h)
          simp [hij, hne]
      | old α =>
        simp only [pushFactorMatrix, factorMatrix]
        have hcancel : U * oldBlockProj hJ₀D α * Uᴴ = oldBlockProj hJ₀D α := by
          rw [← oldBlockProj_comm_coarseBlockMatrix hJ₀D α U₀, Matrix.mul_assoc, hUUh, Matrix.mul_one]
        rw [hcancel]
        ext i j
        simp only [oldBlockProjPush, oldBlockProj, Matrix.submatrix_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : perm.symm i ≠ perm.symm j := fun h => hij (perm.symm.injective h)
          simp [hij, hne]
    rw [hstep]
    change _ * (U * Q₀ * Uᴴ).submatrix perm.symm perm.symm = _
    rw [← hsub_mul]
    congr 1
    calc U * factorMatrix hJ₀ hJ hJ₀D perm f U₀ * Uᴴ * (U * Q₀ * Uᴴ)
        = U * factorMatrix hJ₀ hJ hJ₀D perm f U₀ * (Uᴴ * U) * Q₀ * Uᴴ := by noncomm_ring
      _ = U * (factorMatrix hJ₀ hJ hJ₀D perm f U₀ * Q₀) * Uᴴ := by
          rw [hUhU, Matrix.mul_one]; noncomm_ring
  have hprod : ∀ l : List (WordFactor J₀ J),
      listWordProd (conjugateSample hJ₀D perm U₀ Q₀) (l.map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) =
        (U * listWordProd Q₀ (l.map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀) * Uᴴ).submatrix
          perm.symm perm.symm := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, listWordProd, Matrix.mul_one, hUUh]
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : perm.symm i ≠ perm.symm j := fun h => hij (perm.symm.injective h)
        simp [hij, hne]
    | cons f fs ih =>
      simp only [List.map_cons, listWordProd, hpush f, ih, ← hsub_mul]
      congr 1
      calc U * (factorMatrix hJ₀ hJ hJ₀D perm f U₀ * Q₀) * Uᴴ *
            (U * listWordProd Q₀ (fs.map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀) * Uᴴ)
          = U * (factorMatrix hJ₀ hJ hJ₀D perm f U₀ * Q₀) * (Uᴴ * U) *
              listWordProd Q₀ (fs.map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀) * Uᴴ := by noncomm_ring
        _ = U * (factorMatrix hJ₀ hJ hJ₀D perm f U₀ * Q₀ *
              listWordProd Q₀ (fs.map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)) * Uᴴ := by
            rw [hUhU, Matrix.mul_one]; noncomm_ring
  have hmap_ofFn : List.ofFn (fun r : Fin w.length => pushFactorMatrix hJ₀ hJ hJ₀D perm (w.get r)) =
      w.map (pushFactorMatrix hJ₀ hJ hJ₀D perm) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2; simp
  rw [hmap_ofFn, hprod w]
  have htr_sub (A : CMatrix (Fin D) (Fin D)) : (A.submatrix perm.symm perm.symm).trace = A.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact perm.symm.sum_comp (fun k => A k k)
  rw [htr_sub, Matrix.trace_mul_cycle, hUhU, Matrix.one_mul]

theorem wordTrace_continuous {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (Q₀ : CMatrix (Fin D) (Fin D)) (w : List (WordFactor J₀ J)) :
    Continuous (wordTrace hJ₀ hJ hJ₀D perm Q₀ w) := by
  have heq : wordTrace hJ₀ hJ hJ₀D perm Q₀ w =
      traceWord hJ₀D perm Q₀ (fun r : Fin w.length => pushFactorMatrix hJ₀ hJ hJ₀D perm (w.get r)) := by
    funext U₀; exact wordTrace_eq_traceWord hJ₀ hJ hJ₀D perm Q₀ w U₀
  rw [heq]
  exact traceWord_continuous hJ₀D perm Q₀ _

theorem wordTrace_append_comm {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (Q₀ : CMatrix (Fin D) (Fin D))
    (L R : List (WordFactor J₀ J)) (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    wordTrace hJ₀ hJ hJ₀D perm Q₀ (L ++ R) U₀ = wordTrace hJ₀ hJ hJ₀D perm Q₀ (R ++ L) U₀ := by
  unfold wordTrace
  simp only [List.map_append, listWordProd_append]
  rw [Matrix.trace_mul_comm]

theorem norm_trace_le_card_mul_opNorm {I : Type} [Fintype I] [DecidableEq I] (A : CMatrix I I) :
    ‖A.trace‖ ≤ (Fintype.card I : ℝ) * ‖A‖ := by
  have h1 := norm_trace_mul_le_hsNorm A (1 : CMatrix I I)
  rw [Matrix.mul_one, hsNorm_one] at h1
  calc ‖A.trace‖
      ≤ hsNorm A * Real.sqrt (Fintype.card I : ℝ) := h1
    _ ≤ (‖A‖ * Real.sqrt (Fintype.card I : ℝ)) * Real.sqrt (Fintype.card I : ℝ) :=
        mul_le_mul_of_nonneg_right (hsNorm_le_opNorm_mul_sqrt A) (Real.sqrt_nonneg _)
    _ = ‖A‖ * (Real.sqrt (Fintype.card I : ℝ) * Real.sqrt (Fintype.card I : ℝ)) := by ring
    _ = (Fintype.card I : ℝ) * ‖A‖ := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]; ring

theorem wordTrace_norm_le {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)} {M : ℝ}
    (hM : 0 ≤ M) (hQ : ‖Q₀‖ ≤ M) (w : List (WordFactor J₀ J))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ w U₀‖ ≤ M ^ w.length := by
  unfold wordTrace
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have htr := norm_trace_le_card_mul_opNorm
    (listWordProd Q₀ (w.map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀))
  rw [Fintype.card_fin] at htr
  have hop := listWordProd_opNorm_le hM hQ (w.map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)
    (fun B hB => by
      rcases List.mem_map.mp hB with ⟨f, _, rfl⟩
      exact factorMatrix_opNorm_le hJ₀ hJ hJ₀D perm f U₀)
  rw [List.length_map] at hop
  calc (D : ℝ)⁻¹ * ‖(listWordProd Q₀ (w.map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)).trace‖
      ≤ (D : ℝ)⁻¹ * ((D : ℝ) * ‖listWordProd Q₀ (w.map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)‖) :=
        mul_le_mul_of_nonneg_left htr (by positivity)
    _ = ‖listWordProd Q₀ (w.map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)‖ := by
        field_simp [hDpos.ne']
    _ ≤ M ^ w.length := hop

theorem wordTrace_cov_le (published : MeckesMeckesCor17) {D J₀ J : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (hn₀ : 0 < D / J₀) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)} {M : ℝ} (hM : 0 < M)
    (hQ : ‖Q₀‖ ≤ M) (w₁ w₂ : List (WordFactor J₀ J))
    (hw₁ : 1 ≤ w₁.length) (hw₂ : 1 ≤ w₂.length) :
    ‖(∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ w₁ U₀ * wordTrace hJ₀ hJ hJ₀D perm Q₀ w₂ U₀
          ∂coarseHaarMeasure D J₀) -
      (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ w₁ U₀ ∂coarseHaarMeasure D J₀) *
      (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ w₂ U₀ ∂coarseHaarMeasure D J₀)‖ ≤
      384 * (w₁.length : ℝ) * (w₂.length : ℝ) * M ^ (w₁.length + w₂.length) /
        ((D : ℝ) * ((D / J₀ : ℕ) : ℝ)) := by
  simp_rw [wordTrace_eq_traceWord hJ₀ hJ hJ₀D perm Q₀]
  exact traceWord_cov_le published hD hJ₀ hn₀ hJ₀D perm hM hQ hw₁ hw₂
    (fun r => pushFactorMatrix hJ₀ hJ hJ₀D perm (w₁.get r))
    (fun r => pushFactorMatrix_opNorm_le hJ₀ hJ hJ₀D perm (w₁.get r))
    (fun r => pushFactorMatrix hJ₀ hJ hJ₀D perm (w₂.get r))
    (fun r => pushFactorMatrix_opNorm_le hJ₀ hJ hJ₀D perm (w₂.get r))

/-! ### Section 2: Skew-Hermitian HS-orthonormal basis, explicit unitary curves, and Schwinger–Dyson -/

/-- Index type for the explicit real HS-orthonormal skew-Hermitian basis of `u(n)`. -/
abbrev SkewBasisIdx (n : ℕ) : Type :=
  Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2} ⊕ {p : Fin n × Fin n // p.1 < p.2}

/-- Explicit real HS-orthonormal basis of skew-Hermitian `n × n` matrices:
`i E_{aa}`, `(E_{ab} - E_{ba}) / √2`, and `i (E_{ab} + E_{ba}) / √2` (`a < b`). -/
def skewBasis (n : ℕ) : SkewBasisIdx n → CMatrix (Fin n) (Fin n)
  | Sum.inl a => Matrix.of fun i j => if i = a ∧ j = a then Complex.I else 0
  | Sum.inr (Sum.inl ⟨⟨a, b⟩, _⟩) =>
      Matrix.of fun i j =>
        if i = a ∧ j = b then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
        else if i = b ∧ j = a then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹
        else 0
  | Sum.inr (Sum.inr ⟨⟨a, b⟩, _⟩) =>
      Matrix.of fun i j =>
        if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
        else 0

/-- Explicit closed-form unitary curves `V(t) = 1 + t X + O(t²)` for each basis element `X`. -/
def skewBasisCurve (n : ℕ) (idx : SkewBasisIdx n) (t : ℝ) : Matrix.unitaryGroup (Fin n) ℂ :=
  match idx with
  | Sum.inl a =>
      ⟨Matrix.diagonal fun i => if i = a then Complex.exp (Complex.I * t) else 1, by
        rw [Matrix.mem_unitaryGroup_iff]
        ext i j
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, Finset.sum_eq_single i]
          · by_cases hi : i = a
            · subst hi
              simp only [↓reduceIte, Complex.star_def]
              rw [← Complex.exp_conj]
              simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
              ring_nf; simp
            · simp [hi]
          · intro k _ hk; simp [hk.symm]
          · intro hi; exact (hi (Finset.mem_univ _)).elim
        · rw [if_neg hij]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hik : i = k
          · subst hik; simp [Ne.symm hij]
          · simp [hik]⟩
  | Sum.inr (Sum.inl ⟨⟨a, b⟩, hab⟩) =>
      let θ : ℝ := t / Real.sqrt 2
      ⟨Matrix.of fun i j =>
          if i = a ∧ j = a then ((Real.cos θ : ℝ) : ℂ)
          else if i = b ∧ j = b then ((Real.cos θ : ℝ) : ℂ)
          else if i = a ∧ j = b then ((Real.sin θ : ℝ) : ℂ)
          else if i = b ∧ j = a then -((Real.sin θ : ℝ) : ℂ)
          else if i = j then 1 else 0, by
        have hne : a ≠ b := ne_of_lt hab
        rw [Matrix.mem_unitaryGroup_iff]
        ext i j
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
        by_cases hi : i = a ∨ i = b
        · rcases hi with hia | hib
          · subst i
            rw [Finset.sum_eq_add a b hne]
            · simp only [↓reduceIte, hne, Ne.symm hne, true_and, false_and]
              by_cases hja : j = a
              · subst j
                simp only [↓reduceIte, hne, and_self, and_false,
                  and_true, Complex.star_def, Complex.conj_ofReal]
                have hc : ((Real.cos θ ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) = 1 := by
                  rw [Real.cos_sq_add_sin_sq]; simp
                simp only [Complex.ofReal_add, Complex.ofReal_pow] at hc
                linear_combination hc
              · by_cases hjb : j = b
                · subst j
                  simp only [↓reduceIte, hne, Ne.symm hne, and_self, and_false,
                    and_true, Complex.star_def, map_neg, Complex.conj_ofReal]
                  ring
                · simp [hja, hjb, Ne.symm hja]
            · intro k _ ⟨hka, hkb⟩; simp [hka, hkb, Ne.symm hka, hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
            · intro h; exact (h (Finset.mem_univ _)).elim
          · subst i
            rw [Finset.sum_eq_add b a (Ne.symm hne)]
            · simp only [↓reduceIte, hne, Ne.symm hne, true_and, false_and]
              by_cases hjb : j = b
              · subst j
                simp only [↓reduceIte, Ne.symm hne, and_self, and_false,
                  and_true, Complex.star_def, map_neg, Complex.conj_ofReal]
                have hc : ((Real.cos θ ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) = 1 := by
                  rw [Real.cos_sq_add_sin_sq]; simp
                simp only [Complex.ofReal_add, Complex.ofReal_pow] at hc
                linear_combination hc
              · by_cases hja : j = a
                · subst j
                  simp only [↓reduceIte, hne, Ne.symm hne, and_self, and_false,
                    and_true, Complex.star_def, Complex.conj_ofReal]
                  ring
                · simp [hja, hjb, Ne.symm hjb]
            · intro k _ ⟨hkb, hka⟩; simp [hka, hkb, Ne.symm hkb, Ne.symm hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
            · intro h; exact (h (Finset.mem_univ _)).elim
        · push_neg at hi
          rcases hi with ⟨hia, hib⟩
          rw [Finset.sum_eq_single i]
          · simp only [hia, hib, false_and, ↓reduceIte, one_mul]
            by_cases hij : i = j
            · subst hij; simp [hia, hib]
            · simp [hij, Ne.symm hij]
          · intro k _ hki
            simp [hia, hib, Ne.symm hki]
          · intro h; exact (h (Finset.mem_univ _)).elim⟩
  | Sum.inr (Sum.inr ⟨⟨a, b⟩, hab⟩) =>
      let θ : ℝ := t / Real.sqrt 2
      ⟨Matrix.of fun i j =>
          if i = a ∧ j = a then ((Real.cos θ : ℝ) : ℂ)
          else if i = b ∧ j = b then ((Real.cos θ : ℝ) : ℂ)
          else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then Complex.I * ((Real.sin θ : ℝ) : ℂ)
          else if i = j then 1 else 0, by
        have hne : a ≠ b := ne_of_lt hab
        rw [Matrix.mem_unitaryGroup_iff]
        ext i j
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
        by_cases hi : i = a ∨ i = b
        · rcases hi with hia | hib
          · subst i
            rw [Finset.sum_eq_add a b hne]
            · simp only [↓reduceIte, hne, Ne.symm hne, true_and, false_and, or_false]
              by_cases hja : j = a
              · subst j
                simp only [↓reduceIte, hne, and_self, and_false,
                  and_true, or_false, Complex.star_def, map_mul, Complex.conj_I,
                  Complex.conj_ofReal]
                have hc : ((Real.cos θ ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) = 1 := by
                  rw [Real.cos_sq_add_sin_sq]; simp
                simp only [Complex.ofReal_add, Complex.ofReal_pow] at hc
                have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
                linear_combination hc - (Real.sin θ : ℂ) ^ 2 * hI
              · by_cases hjb : j = b
                · subst j
                  simp only [↓reduceIte, hne, Ne.symm hne, and_self, and_false,
                    and_true, false_or, Complex.star_def, map_mul, Complex.conj_I,
                    Complex.conj_ofReal]
                  ring
                · simp [hja, hjb, Ne.symm hja]
            · intro k _ ⟨hka, hkb⟩; simp [hka, hkb, Ne.symm hka, hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
            · intro h; exact (h (Finset.mem_univ _)).elim
          · subst i
            rw [Finset.sum_eq_add b a (Ne.symm hne)]
            · simp only [↓reduceIte, hne, Ne.symm hne, true_and, false_and, false_or]
              by_cases hjb : j = b
              · subst j
                simp only [↓reduceIte, Ne.symm hne, and_self, and_false,
                  and_true, false_or, Complex.star_def, map_mul, Complex.conj_I,
                  Complex.conj_ofReal]
                have hc : ((Real.cos θ ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) = 1 := by
                  rw [Real.cos_sq_add_sin_sq]; simp
                simp only [Complex.ofReal_add, Complex.ofReal_pow] at hc
                have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
                linear_combination hc - (Real.sin θ : ℂ) ^ 2 * hI
              · by_cases hja : j = a
                · subst j
                  simp only [↓reduceIte, hne, Ne.symm hne, and_self, and_false,
                    and_true, or_false, Complex.star_def, map_mul, Complex.conj_I,
                    Complex.conj_ofReal]
                  ring
                · simp [hja, hjb, Ne.symm hjb]
            · intro k _ ⟨hkb, hka⟩; simp [hka, hkb, Ne.symm hkb, Ne.symm hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
            · intro h; exact (h (Finset.mem_univ _)).elim
        · push_neg at hi
          rcases hi with ⟨hia, hib⟩
          rw [Finset.sum_eq_single i]
          · simp only [hia, hib, false_and, or_self, ↓reduceIte, one_mul]
            by_cases hij : i = j
            · subst hij; simp [hia, hib]
            · simp [hij, Ne.symm hij]
          · intro k _ hki
            simp [hia, hib, Ne.symm hki]
          · intro h; exact (h (Finset.mem_univ _)).elim⟩

theorem skewBasis_skewHermitian (n : ℕ) (idx : SkewBasisIdx n) :
    (skewBasis n idx)ᴴ = -skewBasis n idx := by
  cases idx with
  | inl a =>
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, skewBasis, Matrix.of_apply]
    by_cases h : i = a ∧ j = a
    · simp [h.1, h.2]
    · have h' : ¬(j = a ∧ i = a) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
      simp [h, h']
  | inr s =>
    cases s with
    | inl p =>
      rcases p with ⟨⟨a, b⟩, hab⟩
      have hne : a ≠ b := ne_of_lt hab
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, skewBasis, Matrix.of_apply]
      by_cases h1 : i = a ∧ j = b
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hne, Ne.symm hne]
      · by_cases h2 : i = b ∧ j = a
        · rcases h2 with ⟨rfl, rfl⟩
          simp [hne, Ne.symm hne]
        · have h1' : ¬(j = a ∧ i = b) := fun ⟨ha, hb⟩ => h2 ⟨hb, ha⟩
          have h2' : ¬(j = b ∧ i = a) := fun ⟨hb, ha⟩ => h1 ⟨ha, hb⟩
          simp [h1, h2, h1', h2']
    | inr p =>
      rcases p with ⟨⟨a, b⟩, hab⟩
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, skewBasis, Matrix.of_apply]
      have hor : ((j = a ∧ i = b) ∨ (j = b ∧ i = a)) ↔ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
        tauto
      by_cases h : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
      · rw [if_pos (hor.mpr h), if_pos h]
        simp
      · rw [if_neg (fun h' => h (hor.mp h')), if_neg h]; simp

private theorem abs_cos_sub_one_le (t : ℝ) : |Real.cos t - 1| ≤ t ^ 2 / 2 := by
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have h := Real.cos_two_mul' (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at h
    linarith [Real.sin_sq_add_cos_sq (t / 2)]
  rw [hcos, show 1 - 2 * Real.sin (t / 2) ^ 2 - 1 = -(2 * Real.sin (t / 2) ^ 2) by ring,
    abs_neg, abs_of_nonneg (by positivity)]
  have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  nlinarith

private theorem abs_sin_sub_self_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |Real.sin t - t| ≤ t ^ 2 := by
  let g : ℝ → ℝ := fun x => Real.sin x - x
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt g (Real.cos x - 1) (Set.Icc 0 t) x :=
    fun x _ => ((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc (0 : ℝ) t, ‖Real.cos x - 1‖ ≤ t ^ 2 / 2 := fun x hx => by
    rw [Real.norm_eq_abs]
    exact (abs_cos_sub_one_le x).trans (by
      have hsq : x ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
      linarith)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc 0 t) (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0)
  simp only [g, Real.sin_zero, sub_zero, Real.norm_eq_abs] at hmvt
  rw [abs_of_nonneg ht0] at hmvt
  have ht3 : t ^ 2 / 2 * t ≤ t ^ 2 := by nlinarith
  exact hmvt.trans ht3

theorem opNorm_le_hsNorm {I : Type} [Fintype I] [DecidableEq I] (A : CMatrix I I) :
    ‖A‖ ≤ hsNorm A := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (hsNorm_nonneg_gen A) fun v => ?_
  have hsq : ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) v‖ ^ 2 ≤
      (hsNorm A * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hsNorm_sq_eq_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcs : (∑ j : I, ‖A i j‖ * ‖v j‖) ^ 2 ≤
        (∑ j : I, ‖A i j‖ ^ 2) * (∑ j : I, ‖v j‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖v j‖)
    have h1 : ‖(((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) v) i‖ ^ 2 ≤
        (∑ j : I, ‖A i j‖ * ‖v j‖) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have heq : (((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) v) i =
          ∑ j : I, A i j * v j := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [heq]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul _ _).le)
    have h2 : (∑ j : I, ‖A i j‖ ^ 2) = ∑ j : I, Complex.normSq (A i j) :=
      Finset.sum_congr rfl fun j _ => (Complex.normSq_eq_norm_sq _).symm
    rw [h2] at hcs
    exact h1.trans hcs
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hsNorm_nonneg_gen A) (norm_nonneg v))).mp hsq

theorem skewBasisCurve_approx_hsNorm (n : ℕ) (idx : SkewBasisIdx n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    hsNorm ((skewBasisCurve n idx t).val - (1 + (t : ℂ) • skewBasis n idx)) ≤ 4 * t ^ 2 := by
  have hsq_le : hsNorm ((skewBasisCurve n idx t).val - (1 + (t : ℂ) • skewBasis n idx)) ^ 2 ≤
      (4 * t ^ 2) ^ 2 := by
    rw [hsNorm_sq_eq_sum]
    cases idx with
    | inl a =>
      have hterm : ∀ i j : Fin n,
          Complex.normSq (((skewBasisCurve n (Sum.inl a) t).val -
            (1 + (t : ℂ) • skewBasis n (Sum.inl a))) i j) =
          if i = a ∧ j = a then Complex.normSq (Complex.exp (Complex.I * t) - (1 + (t : ℂ) * Complex.I))
          else 0 := fun i j => by
        simp only [skewBasisCurve, skewBasis, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.diagonal_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
        by_cases h : i = a ∧ j = a
        · simp [h.1, h.2]
        · by_cases hij : i = j
          · subst hij
            have hia : i ≠ a := fun ha => h ⟨ha, ha⟩
            simp [hia]
          · simp [h, hij]
      simp_rw [hterm]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · simp only [and_self, ↓reduceIte, Complex.normSq_eq_norm_sq]
          have hdiff : Complex.exp (Complex.I * t) - (1 + (t : ℂ) * Complex.I) =
              ((Real.cos t - 1 : ℝ) : ℂ) + Complex.I * ((Real.sin t - t : ℝ) : ℂ) := by
            rw [mul_comm Complex.I (t : ℂ), Complex.exp_mul_I]
            push_cast; ring
          have hn : ‖Complex.exp (Complex.I * t) - (1 + (t : ℂ) * Complex.I)‖ ≤ 4 * t ^ 2 := by
            rw [hdiff]
            calc ‖((Real.cos t - 1 : ℝ) : ℂ) + Complex.I * ((Real.sin t - t : ℝ) : ℂ)‖
                ≤ ‖((Real.cos t - 1 : ℝ) : ℂ)‖ + ‖Complex.I * ((Real.sin t - t : ℝ) : ℂ)‖ := norm_add_le _ _
              _ = |Real.cos t - 1| + |Real.sin t - t| := by
                  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_eq_abs, Real.norm_eq_abs]
              _ ≤ t ^ 2 / 2 + t ^ 2 := add_le_add (abs_cos_sub_one_le t) (abs_sin_sub_self_le ht0 ht1)
              _ ≤ 4 * t ^ 2 := by nlinarith
          exact pow_le_pow_left₀ (norm_nonneg _) hn 2
        · intro j _ hj; simp [hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_; simp [hi]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | inr s =>
      let θ : ℝ := t / Real.sqrt 2
      have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
      have hθ1 : θ ≤ 1 := by
        dsimp [θ]
        have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
        exact (div_le_one (by positivity)).mpr (ht1.trans h1)
      have hcos_le : |Real.cos θ - 1| ^ 2 ≤ t ^ 4 := by
        have h1 : |Real.cos θ - 1| ≤ t ^ 2 := (abs_cos_sub_one_le θ).trans (by
          dsimp [θ]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; nlinarith)
        calc |Real.cos θ - 1| ^ 2 ≤ (t ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = t ^ 4 := by ring
      have hsin_le : |Real.sin θ - θ| ^ 2 ≤ t ^ 4 := by
        have h1 : |Real.sin θ - θ| ≤ t ^ 2 := (abs_sin_sub_self_le hθ0 hθ1).trans (by
          dsimp [θ]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; nlinarith)
        calc |Real.sin θ - θ| ^ 2 ≤ (t ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = t ^ 4 := by ring
      cases s with
      | inl p =>
        rcases p with ⟨⟨a, b⟩, hab⟩
        have hne : a ≠ b := ne_of_lt hab
        have hterm : ∀ i j : Fin n,
            Complex.normSq (((skewBasisCurve n (Sum.inr (Sum.inl ⟨⟨a, b⟩, hab⟩)) t).val -
              (1 + (t : ℂ) • skewBasis n (Sum.inr (Sum.inl ⟨⟨a, b⟩, hab⟩)))) i j) ≤
            if (i = a ∨ i = b) ∧ (j = a ∨ j = b) then t ^ 4 else 0 := fun i j => by
          simp only [skewBasisCurve, skewBasis, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
          by_cases h : (i = a ∨ i = b) ∧ (j = a ∨ j = b)
          · rw [if_pos h]
            rcases h with ⟨rfl | rfl, rfl | rfl⟩
            · simp only [↓reduceIte, hne, and_self, and_false, false_and, mul_zero, add_zero]
              rw [show (Real.cos θ : ℂ) - 1 = ((Real.cos θ - 1 : ℝ) : ℂ) by push_cast; ring,
                Complex.normSq_ofReal, ← sq]
              simpa [sq_abs] using hcos_le
            · simp only [↓reduceIte, hne, Ne.symm hne, and_self, and_false, false_and, zero_add]
              rw [show (Real.sin θ : ℂ) - (t : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
                  ((Real.sin θ - θ : ℝ) : ℂ) by dsimp [θ]; push_cast; ring,
                Complex.normSq_ofReal, ← sq]
              simpa [sq_abs] using hsin_le
            · simp only [↓reduceIte, hne, Ne.symm hne, and_self, and_false, false_and, zero_add]
              rw [show -(Real.sin θ : ℂ) - (t : ℂ) * -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
                  -((Real.sin θ - θ : ℝ) : ℂ) by dsimp [θ]; push_cast; ring,
                Complex.normSq_neg, Complex.normSq_ofReal, ← sq]
              simpa [sq_abs] using hsin_le
            · simp only [↓reduceIte, Ne.symm hne, and_self, and_false, false_and, mul_zero, add_zero]
              rw [show (Real.cos θ : ℂ) - 1 = ((Real.cos θ - 1 : ℝ) : ℂ) by push_cast; ring,
                Complex.normSq_ofReal, ← sq]
              simpa [sq_abs] using hcos_le
          · rw [if_neg h]
            have hzero : ((if i = a ∧ j = a then (Real.cos θ : ℂ)
                else if i = b ∧ j = b then (Real.cos θ : ℂ)
                else if i = a ∧ j = b then (Real.sin θ : ℂ)
                else if i = b ∧ j = a then -(Real.sin θ : ℂ)
                else if i = j then 1 else 0) -
                ((if i = j then 1 else 0) + (t : ℂ) *
                  (if i = a ∧ j = b then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
                   else if i = b ∧ j = a then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0))) = 0 := by
              have h1 : ¬(i = a ∧ j = a) := fun ⟨h1, h2⟩ => h ⟨Or.inl h1, Or.inl h2⟩
              have h2 : ¬(i = b ∧ j = b) := fun ⟨h1, h2⟩ => h ⟨Or.inr h1, Or.inr h2⟩
              have h3 : ¬(i = a ∧ j = b) := fun ⟨h1, h2⟩ => h ⟨Or.inl h1, Or.inr h2⟩
              have h4 : ¬(i = b ∧ j = a) := fun ⟨h1, h2⟩ => h ⟨Or.inr h1, Or.inl h2⟩
              simp [h1, h2, h3, h4]
            rw [hzero, map_zero]
        refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j).trans ?_
        have hsum4 : (∑ i : Fin n, ∑ j : Fin n, if (i = a ∨ i = b) ∧ (j = a ∨ j = b) then t ^ 4 else 0) =
            4 * t ^ 4 := by
          rw [Finset.sum_eq_add a b hne]
          · simp only [true_or, or_true, true_and]
            have hinner : (∑ j : Fin n, if j = a ∨ j = b then t ^ 4 else 0) = 2 * t ^ 4 := by
              rw [Finset.sum_eq_add a b hne]
              · simp; ring
              · intro j _ ⟨hja, hjb⟩; simp [hja, hjb]
              · intro h; exact (h (Finset.mem_univ _)).elim
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [hinner]; ring
          · intro i _ ⟨hia, hib⟩
            refine Finset.sum_eq_zero fun j _ => ?_; simp [hia, hib]
          · intro h; exact (h (Finset.mem_univ _)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum4]; nlinarith
      | inr p =>
        rcases p with ⟨⟨a, b⟩, hab⟩
        have hne : a ≠ b := ne_of_lt hab
        have hterm : ∀ i j : Fin n,
            Complex.normSq (((skewBasisCurve n (Sum.inr (Sum.inr ⟨⟨a, b⟩, hab⟩)) t).val -
              (1 + (t : ℂ) • skewBasis n (Sum.inr (Sum.inr ⟨⟨a, b⟩, hab⟩)))) i j) ≤
            if (i = a ∨ i = b) ∧ (j = a ∨ j = b) then t ^ 4 else 0 := fun i j => by
          simp only [skewBasisCurve, skewBasis, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
          by_cases h : (i = a ∨ i = b) ∧ (j = a ∨ j = b)
          · rw [if_pos h]
            rcases h with ⟨rfl | rfl, rfl | rfl⟩
            · simp only [↓reduceIte, hne, and_self, and_false, false_and, or_self,
                mul_zero, add_zero]
              rw [show (Real.cos θ : ℂ) - 1 = ((Real.cos θ - 1 : ℝ) : ℂ) by push_cast; ring,
                Complex.normSq_ofReal, ← sq]
              simpa [sq_abs] using hcos_le
            · simp only [↓reduceIte, hne, Ne.symm hne, and_self, and_false, false_and, true_or,
                zero_add]
              rw [show Complex.I * (Real.sin θ : ℂ) - (t : ℂ) * (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) =
                  Complex.I * ((Real.sin θ - θ : ℝ) : ℂ) by dsimp [θ]; push_cast; ring,
                map_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal, ← sq]
              simpa [sq_abs] using hsin_le
            · simp only [↓reduceIte, hne, Ne.symm hne, and_self, and_false, false_and, or_true,
                zero_add]
              rw [show Complex.I * (Real.sin θ : ℂ) - (t : ℂ) * (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) =
                  Complex.I * ((Real.sin θ - θ : ℝ) : ℂ) by dsimp [θ]; push_cast; ring,
                map_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal, ← sq]
              simpa [sq_abs] using hsin_le
            · simp only [↓reduceIte, Ne.symm hne, and_self, and_false, false_and, or_self,
                mul_zero, add_zero]
              rw [show (Real.cos θ : ℂ) - 1 = ((Real.cos θ - 1 : ℝ) : ℂ) by push_cast; ring,
                Complex.normSq_ofReal, ← sq]
              simpa [sq_abs] using hcos_le
          · rw [if_neg h]
            have h1 : ¬(i = a ∧ j = a) := fun ⟨h1, h2⟩ => h ⟨Or.inl h1, Or.inl h2⟩
            have h2 : ¬(i = b ∧ j = b) := fun ⟨h1, h2⟩ => h ⟨Or.inr h1, Or.inr h2⟩
            have h3 : ¬((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := fun ho =>
              ho.elim (fun ⟨h1, h2⟩ => h ⟨Or.inl h1, Or.inr h2⟩)
                (fun ⟨h1, h2⟩ => h ⟨Or.inr h1, Or.inl h2⟩)
            have hzero : ((if i = a ∧ j = a then (Real.cos θ : ℂ)
                else if i = b ∧ j = b then (Real.cos θ : ℂ)
                else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then Complex.I * (Real.sin θ : ℂ)
                else if i = j then 1 else 0) -
                ((if i = j then 1 else 0) + (t : ℂ) *
                  (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0))) = 0 := by
              simp [h1, h2, h3]
            rw [hzero, map_zero]
        refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j).trans ?_
        have hsum4 : (∑ i : Fin n, ∑ j : Fin n, if (i = a ∨ i = b) ∧ (j = a ∨ j = b) then t ^ 4 else 0) =
            4 * t ^ 4 := by
          rw [Finset.sum_eq_add a b hne]
          · simp only [true_or, or_true, true_and]
            have hinner : (∑ j : Fin n, if j = a ∨ j = b then t ^ 4 else 0) = 2 * t ^ 4 := by
              rw [Finset.sum_eq_add a b hne]
              · simp; ring
              · intro j _ ⟨hja, hjb⟩; simp [hja, hjb]
              · intro h; exact (h (Finset.mem_univ _)).elim
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [hinner]; ring
          · intro i _ ⟨hia, hib⟩
            refine Finset.sum_eq_zero fun j _ => ?_; simp [hia, hib]
          · intro h; exact (h (Finset.mem_univ _)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum4]; nlinarith
  exact (sq_le_sq₀ (hsNorm_nonneg_gen _) (by positivity)).mp hsq_le

/-- Exact Casimir/completeness identity for the skew-Hermitian HS-orthonormal basis of `u(n)`:
`∑_X X M X = -Tr(M) • I_n`. -/
theorem sum_skewBasis_mul_mul (n : ℕ) (M : CMatrix (Fin n) (Fin n)) :
    (∑ idx : SkewBasisIdx n, skewBasis n idx * M * skewBasis n idx) = -M.trace • (1 : CMatrix (Fin n) (Fin n)) := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  -- Evaluate each of the three sums at `(p, q)`
  have hdiag : (∑ a : Fin n, (skewBasis n (Sum.inl a) * M * skewBasis n (Sum.inl a)) p q) =
      if p = q then -M p p else 0 := by
    have hterm (a : Fin n) :
        (skewBasis n (Sum.inl a) * M * skewBasis n (Sum.inl a)) p q =
          if a = p ∧ a = q then -M p p else 0 := by
      simp only [Matrix.mul_apply, skewBasis, Matrix.of_apply]
      by_cases hp : a = p
      · subst hp
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single a]
          · by_cases hq : a = q
            · subst hq
              simp only [and_self, ↓reduceIte, mul_assoc]
              rw [mul_comm (M a a) Complex.I, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
            · simp [hq, Ne.symm hq]
          · intro k _ hk; simp [hk]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro l _ hl; simp [hl]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hp, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun l _ => ?_
        have h0 : (∑ k : Fin n, (if p = a ∧ k = a then Complex.I else 0) * M k l) = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [Ne.symm hp]
        rw [h0, zero_mul]
    simp_rw [hterm]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp only [hpq, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases h : a = p
      · subst h; simp [hpq]
      · simp [h]
  have hpair (a b : Fin n) (hab : a < b) :
      (skewBasis n (Sum.inr (Sum.inl ⟨⟨a, b⟩, hab⟩)) * M *
          skewBasis n (Sum.inr (Sum.inl ⟨⟨a, b⟩, hab⟩))) p q +
      (skewBasis n (Sum.inr (Sum.inr ⟨⟨a, b⟩, hab⟩)) * M *
          skewBasis n (Sum.inr (Sum.inr ⟨⟨a, b⟩, hab⟩))) p q =
      if p = q then (if p = a then -M b b else if p = b then -M a a else 0) else 0 := by
    have hne : a ≠ b := ne_of_lt hab
    have hinv2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      simp
    have h1 (X : CMatrix (Fin n) (Fin n)) (c1 c2 : ℂ)
        (hX : ∀ i j, X i j = if i = a ∧ j = b then c1 else if i = b ∧ j = a then c2 else 0) :
        (X * M * X) p q =
          if p = a ∧ q = a then c1 * c2 * M b b
          else if p = b ∧ q = b then c2 * c1 * M a a
          else if p = a ∧ q = b then c1 * c1 * M b a
          else if p = b ∧ q = a then c2 * c2 * M a b
          else 0 := by
      simp only [Matrix.mul_apply, hX]
      by_cases hp : p = a
      · subst p
        have hstep : (∑ l : Fin n, (∑ k : Fin n,
            (if a = a ∧ k = b then c1 else if a = b ∧ k = a then c2 else 0) * M k l) *
            (if l = a ∧ q = b then c1 else if l = b ∧ q = a then c2 else 0)) =
            c1 * M b a * (if q = b then c1 else 0) + c1 * M b b * (if q = a then c2 else 0) := by
          rw [Finset.sum_eq_add a b hne]
          · simp only [hne, Ne.symm hne, false_and, true_and, ↓reduceIte]
            congr 1
            · rw [Finset.sum_eq_single b]
              · simp
              · intro k _ hkb; simp [hkb]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · rw [Finset.sum_eq_single b]
              · simp
              · intro k _ hkb; simp [hkb]
              · intro h; exact (h (Finset.mem_univ _)).elim
          · intro l _ ⟨hla, hlb⟩; simp [hla, hlb]
          · intro h; exact (h (Finset.mem_univ _)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hstep]
        by_cases hqa : q = a
        · subst q; simp [hne]; ring
        · by_cases hqb : q = b
          · subst q; simp [hne, Ne.symm hne]; ring
          · simp [hqa, hqb, hne]
      · by_cases hpb : p = b
        · subst p
          have hstep : (∑ l : Fin n, (∑ k : Fin n,
              (if b = a ∧ k = b then c1 else if b = b ∧ k = a then c2 else 0) * M k l) *
              (if l = a ∧ q = b then c1 else if l = b ∧ q = a then c2 else 0)) =
              c2 * M a a * (if q = b then c1 else 0) + c2 * M a b * (if q = a then c2 else 0) := by
            rw [Finset.sum_eq_add a b hne]
            · simp only [hne, Ne.symm hne, false_and, true_and, ↓reduceIte]
              congr 1
              · rw [Finset.sum_eq_single a]
                · simp
                · intro k _ hka; simp [hka]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · rw [Finset.sum_eq_single a]
                · simp
                · intro k _ hka; simp [hka]
                · intro h; exact (h (Finset.mem_univ _)).elim
            · intro l _ ⟨hla, hlb⟩; simp [hla, hlb]
            · intro h; exact (h (Finset.mem_univ _)).elim
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hstep]
          by_cases hqb : q = b
          · subst q; simp [Ne.symm hne]; ring
          · by_cases hqa : q = a
            · subst q; simp [hne, Ne.symm hne]; ring
            · simp [hqa, hqb, Ne.symm hne]
        · simp only [hp, hpb, false_and, ↓reduceIte]
          refine Finset.sum_eq_zero fun l _ => by simp
    have hreal := h1 (skewBasis n (Sum.inr (Sum.inl ⟨⟨a, b⟩, hab⟩)))
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ (-((Real.sqrt 2 : ℝ) : ℂ)⁻¹) (fun i j => rfl)
    have himag := h1 (skewBasis n (Sum.inr (Sum.inr ⟨⟨a, b⟩, hab⟩)))
      (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) (fun i j => by
        simp only [skewBasis, Matrix.of_apply]
        by_cases h1 : i = a ∧ j = b
        · simp [h1]
        · by_cases h2 : i = b ∧ j = a
          · simp [h2]
          · simp [h1, h2])
    rw [hreal, himag]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    by_cases h1 : p = a ∧ q = a
    · rcases h1 with ⟨hpa, hqa⟩; subst p; subst q
      simp only [↓reduceIte, and_self]
      calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * M b b +
            Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * M b b
          = (Complex.I * Complex.I - 1) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * M b b := by ring
        _ = -M b b := by rw [hI2, hinv2]; ring
    · by_cases h2 : p = b ∧ q = b
      · rcases h2 with ⟨hpb, hqb⟩; subst p; subst q
        simp only [↓reduceIte, Ne.symm hne, and_self]
        calc -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * M a a +
              Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * M a a
            = (Complex.I * Complex.I - 1) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * M a a := by ring
          _ = -M a a := by rw [hI2, hinv2]; ring
      · by_cases h3 : p = a ∧ q = b
        · rcases h3 with ⟨hpa, hqb⟩; subst p; subst q
          simp only [↓reduceIte, hne, Ne.symm hne, and_self, and_false, false_and]
          calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * M b a +
                Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * M b a
              = (Complex.I * Complex.I + 1) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * M b a := by ring
            _ = 0 := by rw [hI2]; ring
        · by_cases h4 : p = b ∧ q = a
          · rcases h4 with ⟨hpb, hqa⟩; subst p; subst q
            simp only [↓reduceIte, hne, Ne.symm hne, and_self, and_false, false_and]
            calc -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * M a b +
                  Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * M a b
                = (Complex.I * Complex.I + 1) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * M a b := by ring
              _ = 0 := by rw [hI2]; ring
          · simp only [h1, h2, h3, h4, ↓reduceIte, add_zero]
            by_cases hpq : p = q
            · subst hpq
              have hpa : p ≠ a := fun ha => h1 ⟨ha, ha⟩
              have hpb : p ≠ b := fun hb => h2 ⟨hb, hb⟩
              simp [hpa, hpb]
            · simp [hpq]
  rw [hdiag, ← Finset.sum_add_distrib]
  have hpair_sum : (∑ x : {p : Fin n × Fin n // p.1 < p.2},
      ((skewBasis n (Sum.inr (Sum.inl x)) * M * skewBasis n (Sum.inr (Sum.inl x))) p q +
       (skewBasis n (Sum.inr (Sum.inr x)) * M * skewBasis n (Sum.inr (Sum.inr x))) p q)) =
      ∑ x : {p : Fin n × Fin n // p.1 < p.2},
        if p = q then (if p = x.val.1 then -M x.val.2 x.val.2 else if p = x.val.2 then -M x.val.1 x.val.1 else 0)
        else 0 :=
    Finset.sum_congr rfl fun ⟨⟨a, b⟩, hab⟩ _ => hpair a b hab
  rw [hpair_sum]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, mul_one]
    -- Sum `-M c c` over all `c ≠ p` splits into `c > p` (where `x = (p, c)`) and `c < p` (where `x = (c, p)`).
    have hsplit : (∑ x : {r : Fin n × Fin n // r.1 < r.2},
        if p = x.val.1 then -M x.val.2 x.val.2 else if p = x.val.2 then -M x.val.1 x.val.1 else 0) =
        ∑ c : Fin n, if c = p then 0 else -M c c := by
      have hsub1 : (∑ x : {r : Fin n × Fin n // r.1 < r.2},
          ((if p = x.val.1 then -M x.val.2 x.val.2 else 0) +
           (if p = x.val.2 then -M x.val.1 x.val.1 else 0))) =
          ∑ x : {r : Fin n × Fin n // r.1 < r.2},
            if p = x.val.1 then -M x.val.2 x.val.2 else if p = x.val.2 then -M x.val.1 x.val.1 else 0 := by
        refine Finset.sum_congr rfl fun ⟨⟨a, b⟩, hab⟩ _ => ?_
        by_cases h1 : p = a
        · subst h1; simp [ne_of_lt hab]
        · simp [h1]
      rw [← hsub1, Finset.sum_add_distrib]
      have hgt : (∑ x : {r : Fin n × Fin n // r.1 < r.2}, if p = x.val.1 then -M x.val.2 x.val.2 else 0) =
          ∑ c : Fin n, if p < c then -M c c else 0 := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun r : Fin n × Fin n => r.1 < r.2)
          (fun r => Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ r, h⟩⟩)
          (fun r => if p = r.1 then -M r.2 r.2 else 0),
          Finset.sum_filter, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single p]
        · refine Finset.sum_congr rfl fun c _ => by simp
        · intro a _ ha; refine Finset.sum_eq_zero fun c _ => by simp [Ne.symm ha]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hlt : (∑ x : {r : Fin n × Fin n // r.1 < r.2}, if p = x.val.2 then -M x.val.1 x.val.1 else 0) =
          ∑ c : Fin n, if c < p then -M c c else 0 := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun r : Fin n × Fin n => r.1 < r.2)
          (fun r => Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ r, h⟩⟩)
          (fun r => if p = r.2 then -M r.1 r.1 else 0),
          Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single p]
        · refine Finset.sum_congr rfl fun c _ => by simp
        · intro b _ hb; refine Finset.sum_eq_zero fun c _ => by simp [Ne.symm hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hgt, hlt, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rcases lt_trichotomy c p with h1 | rfl | h2
      · simp [h1, ne_of_lt h1, not_lt_of_gt h1]
      · simp
      · simp [h2, ne_of_gt h2, not_lt_of_gt h2]
    rw [hsplit]
    have htr : -M.trace = -M p p + ∑ c : Fin n, if c = p then 0 else -M c c := by
      simp only [Matrix.trace, Matrix.diag_apply, ← Finset.sum_neg_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      congr 1
      symm
      calc (∑ c : Fin n, if c = p then 0 else -M c c)
          = ∑ c : Fin n, if c ≠ p then -M c c else 0 :=
            Finset.sum_congr rfl fun c _ => by by_cases hc : c = p <;> simp [hc]
        _ = ∑ c ∈ Finset.univ.filter (· ≠ p), -M c c := (Finset.sum_filter _ _).symm
        _ = ∑ c ∈ Finset.univ.erase p, -M c c :=
            Finset.sum_congr (by ext c; simp [Finset.mem_erase]) (fun _ _ => rfl)
    rw [htr]
  · simp [hpq]

/-- Embedded block Casimir identity: `∑_X X̂ M X̂ = -Tr(P_α M) • P_α`. -/
theorem sum_embedBlockZero_mul_mul {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (α : Fin J₀)
    (M : CMatrix (Fin D) (Fin D)) :
    (∑ idx : SkewBasisIdx (D / J₀),
      embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) * M *
        embedBlockZero hJ₀D α (skewBasis (D / J₀) idx)) =
      -(oldBlockProj hJ₀D α * M).trace • oldBlockProj hJ₀D α := by
  have hmul (X : CMatrix (Fin (D / J₀)) (Fin (D / J₀))) :
      embedBlockZero hJ₀D α X * M * embedBlockZero hJ₀D α X =
        embedBlockZero hJ₀D α (X * coarseBlock hJ₀D M α α * X) := by
    ext i j
    simp only [Matrix.mul_apply, embedBlockZero, coarseBlock, Matrix.of_apply]
    set pi := (coarseEquiv hJ₀D).symm i
    set pj := (coarseEquiv hJ₀D).symm j
    by_cases hα : pi.1 = α ∧ pj.1 = α
    · rcases hα with ⟨h1, h2⟩
      simp only [h1, h2, true_and, ↓reduceIte]
      rw [← (coarseEquiv hJ₀D).sum_comp]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single α]
      · refine Finset.sum_congr rfl fun l _ => ?_
        simp only [↓reduceIte, true_and]
        congr 1
        rw [← (coarseEquiv hJ₀D).sum_comp]
        simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single α]
        · refine Finset.sum_congr rfl fun k _ => by simp
        · intro β _ hβ; refine Finset.sum_eq_zero fun k _ => by simp [hβ]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro β _ hβ; refine Finset.sum_eq_zero fun l _ => by simp [hβ]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hα, ↓reduceIte]
      by_cases h1 : pi.1 = α
      · have h2 : pj.1 ≠ α := fun h => hα ⟨h1, h⟩
        refine Finset.sum_eq_zero fun l _ => by simp [h2]
      · refine Finset.sum_eq_zero fun l _ => ?_
        have h0 : (∑ k : Fin D, (if pi.1 = α ∧ ((coarseEquiv hJ₀D).symm k).1 = α
            then X pi.2 ((coarseEquiv hJ₀D).symm k).2 else 0) * M k l) = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [h1]
        rw [h0, zero_mul]
  simp_rw [hmul]
  have hlin : (∑ idx : SkewBasisIdx (D / J₀),
      embedBlockZero hJ₀D α (skewBasis (D / J₀) idx * coarseBlock hJ₀D M α α * skewBasis (D / J₀) idx)) =
      embedBlockZero hJ₀D α (∑ idx : SkewBasisIdx (D / J₀),
        skewBasis (D / J₀) idx * coarseBlock hJ₀D M α α * skewBasis (D / J₀) idx) := by
    ext i j
    simp only [Matrix.sum_apply, embedBlockZero, Matrix.of_apply]
    split_ifs <;> simp
  rw [hlin, sum_skewBasis_mul_mul]
  have htr : (coarseBlock hJ₀D M α α).trace = (oldBlockProj hJ₀D α * M).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, coarseBlock, oldBlockProj, Matrix.diagonal_mul,
      Matrix.of_apply]
    symm
    rw [← (coarseEquiv hJ₀D).sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβ; refine Finset.sum_eq_zero fun k _ => by simp [hβ]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [htr]
  ext i j
  simp only [embedBlockZero, oldBlockProj, Matrix.of_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    by_cases h1 : ((coarseEquiv hJ₀D).symm i).1 = α <;> simp [h1]
  · have hne : (coarseEquiv hJ₀D).symm i ≠ (coarseEquiv hJ₀D).symm j :=
      fun h => hij ((coarseEquiv hJ₀D).symm.injective h)
    simp only [hij, ↓reduceIte, mul_zero]
    by_cases hα : ((coarseEquiv hJ₀D).symm i).1 = α ∧ ((coarseEquiv hJ₀D).symm j).1 = α
    · have h2 : ((coarseEquiv hJ₀D).symm i).2 ≠ ((coarseEquiv hJ₀D).symm j).2 := fun h =>
        hne (Prod.ext (hα.1.trans hα.2.symm) h)
      simp [hα.1, hα.2, h2]
    · simp [hα]

theorem sum_embedBlockZero_sq {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (α : Fin J₀) :
    (∑ idx : SkewBasisIdx (D / J₀),
      embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) *
        embedBlockZero hJ₀D α (skewBasis (D / J₀) idx)) =
      -((D / J₀ : ℕ) : ℂ) • oldBlockProj hJ₀D α := by
  have h := sum_embedBlockZero_mul_mul hJ₀D α 1
  simp only [Matrix.mul_one, oldBlockProj_trace] at h
  exact h

theorem sum_trace_embedBlockZero_mul {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (α : Fin J₀)
    (A B : CMatrix (Fin D) (Fin D)) :
    (∑ idx : SkewBasisIdx (D / J₀),
      (embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) * A *
        embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) * B).trace) =
      -(oldBlockProj hJ₀D α * A).trace * (oldBlockProj hJ₀D α * B).trace := by
  rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_embedBlockZero_mul_mul hJ₀D α A,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, neg_mul]

/-- Right-invariance of `coarseHaarMeasure D J₀` in a single coarse block `α`. -/
theorem coarseHaarMeasure_update_right_invariant {D J₀ : ℕ} (α : Fin J₀)
    (V : Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) → F) :
    (∫ U₀, f (Function.update U₀ α (U₀ α * V)) ∂coarseHaarMeasure D J₀) =
      ∫ U₀, f U₀ ∂coarseHaarMeasure D J₀ := by
  let eCoord : ∀ β : Fin J₀,
      Matrix.unitaryGroup (Fin (D / J₀)) ℂ ≃ᵐ Matrix.unitaryGroup (Fin (D / J₀)) ℂ :=
    fun β => if β = α then MeasurableEquiv.mulRight V else MeasurableEquiv.refl _
  let e : (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) ≃ᵐ
      (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :=
    MeasurableEquiv.piCongrRight eCoord
  have he_apply : ∀ U₀, e U₀ = Function.update U₀ α (U₀ α * V) := fun U₀ => by
    funext β
    change eCoord β (U₀ β) = _
    dsimp [eCoord]
    by_cases h : β = α
    · subst h; simp
    · simp [h]
  have hmp_coord (β : Fin J₀) :
      MeasurePreserving (eCoord β) (frameHaar (I := Fin (D / J₀))) (frameHaar (I := Fin (D / J₀))) := by
    dsimp [eCoord]
    by_cases h : β = α
    · simp only [h, ↓reduceIte]
      let μ := frameHaar (I := Fin (D / J₀))
      let ν := μ.map (fun U : Matrix.unitaryGroup (Fin (D / J₀)) ℂ => U * V)
      haveI : IsHaarMeasure ν := isHaarMeasure_map_mul_right μ V
      haveI : IsProbabilityMeasure ν :=
        Measure.isProbabilityMeasure_map (measurable_mul_const V).aemeasurable
      exact MeasurePreserving.mk (MeasurableEquiv.mulRight V).measurable
        (isHaarMeasure_eq_of_isProbabilityMeasure ν μ)
    · simp only [h, ↓reduceIte]; exact MeasurePreserving.id _
  have hmp : MeasurePreserving e (coarseHaarMeasure D J₀) (coarseHaarMeasure D J₀) := by
    unfold coarseHaarMeasure
    have hmap : (Measure.pi fun _ : Fin J₀ => frameHaar (I := Fin (D / J₀))).map e =
        Measure.pi fun _ : Fin J₀ => frameHaar (I := Fin (D / J₀)) := by
      have hpi := MeasureTheory.measurePreserving_pi
        (fun _ => frameHaar (I := Fin (D / J₀))) (fun _ => frameHaar (I := Fin (D / J₀))) hmp_coord
      exact hpi.map_eq
    exact MeasurePreserving.mk e.measurable hmap
  simpa [he_apply] using hmp.integral_comp' f

/-- Uniform `O(t²)` first-order expansion of `listWordProd Q₀` under `O(t²)` matrix perturbations. -/
private theorem listWordProd_perturb_approx {I : Type} [Fintype I] [DecidableEq I]
    {Q : CMatrix I I} {M C₁ CD t : ℝ} (hM : 0 ≤ M) (hQ : ‖Q‖ ≤ M)
    (hC₁ : 0 ≤ C₁) (hCD : 0 ≤ CD) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ (Bs Bs' Ds : List (CMatrix I I))
      (hlen' : Bs'.length = Bs.length) (hlenD : Ds.length = Bs.length),
      (∀ B ∈ Bs, ‖B‖ ≤ 1) → (∀ B' ∈ Bs', ‖B'‖ ≤ 1) → (∀ D ∈ Ds, ‖D‖ ≤ CD) →
      (∀ (j : ℕ) (hj : j < Bs.length),
        ‖Bs'[j]'(by omega) - (Bs[j] + (t : ℂ) • Ds[j]'(by omega))‖ ≤ C₁ * t ^ 2) →
      ‖listWordProd Q Bs' -
        (listWordProd Q Bs + (t : ℂ) • ∑ j : Fin Bs.length,
          listWordProd Q (Bs.take j.val) * (Ds[j.val]'(by omega) * Q) *
            listWordProd Q (Bs.drop (j.val + 1)))‖ ≤
        (Bs.length : ℝ) * (C₁ + CD * (Bs.length : ℝ) * (CD + C₁)) * M ^ Bs.length * t ^ 2 := by
  intro Bs
  induction Bs with
  | nil =>
    intro Bs' Ds hlen' hlenD _ _ _ _
    cases Bs' with
    | nil =>
      cases Ds with
      | nil => simp [listWordProd]
      | cons _ _ => simp at hlenD
    | cons _ _ => simp at hlen'
  | cons B Bs ih =>
    intro Bs' Ds hlen' hlenD hBs hBs' hDs happrox
    cases Bs' with
    | nil => simp at hlen'
    | cons B' Bs' =>
      cases Ds with
      | nil => simp at hlenD
      | cons D Ds =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen' hlenD
        have hB : ‖B‖ ≤ 1 := hBs B List.mem_cons_self
        have hB' : ‖B'‖ ≤ 1 := hBs' B' List.mem_cons_self
        have hD : ‖D‖ ≤ CD := hDs D List.mem_cons_self
        have hBs_tail : ∀ x ∈ Bs, ‖x‖ ≤ 1 := fun x hx => hBs x (List.mem_cons_of_mem _ hx)
        have hBs'_tail : ∀ x ∈ Bs', ‖x‖ ≤ 1 := fun x hx => hBs' x (List.mem_cons_of_mem _ hx)
        have hDs_tail : ∀ x ∈ Ds, ‖x‖ ≤ CD := fun x hx => hDs x (List.mem_cons_of_mem _ hx)
        have happrox0 : ‖B' - (B + (t : ℂ) • D)‖ ≤ C₁ * t ^ 2 := happrox 0 (Nat.zero_lt_succ _)
        have happrox_tail : ∀ (j : ℕ) (hj : j < Bs.length),
            ‖Bs'[j]'(by omega) - (Bs[j] + (t : ℂ) • Ds[j]'(by omega))‖ ≤ C₁ * t ^ 2 :=
          fun j hj => happrox (j + 1) (Nat.succ_lt_succ hj)
        have hih := ih Bs' Ds hlen' hlenD hBs_tail hBs'_tail hDs_tail happrox_tail
        let P := listWordProd Q Bs
        let P' := listWordProd Q Bs'
        let ΔP := ∑ j : Fin Bs.length,
          listWordProd Q (Bs.take j.val) * (Ds[j.val]'(by omega) * Q) *
            listWordProd Q (Bs.drop (j.val + 1))
        have hsum_split : (∑ j : Fin (B :: Bs).length,
            listWordProd Q ((B :: Bs).take j.val) *
              ((D :: Ds)[j.val]'(by have := j.isLt; simp only [List.length_cons] at *; omega) * Q) *
              listWordProd Q ((B :: Bs).drop (j.val + 1))) =
            D * Q * P + B * Q * ΔP := by
          change (∑ j : Fin (Bs.length + 1), _) = _
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, List.take_zero, listWordProd, Matrix.one_mul, List.getElem_cons_zero,
            List.drop_succ_cons, List.drop_zero, Fin.val_succ, List.take_succ_cons,
            List.getElem_cons_succ, P, ΔP, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.mul_assoc]
        have hP' : ‖P'‖ ≤ M ^ Bs.length := by
          simpa [P', hlen'] using listWordProd_opNorm_le hM hQ Bs' hBs'_tail
        have hΔP : ‖ΔP‖ ≤ (Bs.length : ℝ) * CD * M ^ Bs.length := by
          refine (norm_sum_le _ _).trans ?_
          have hterm : ∀ j : Fin Bs.length,
              ‖listWordProd Q (Bs.take j.val) * (Ds[j.val]'(by omega) * Q) *
                listWordProd Q (Bs.drop (j.val + 1))‖ ≤ CD * M ^ Bs.length := fun j => by
            have h1 := listWordProd_opNorm_le hM hQ (Bs.take j.val)
              (fun x hx => hBs_tail x (List.mem_of_mem_take hx))
            have h2 : ‖Ds[j.val]'(by omega) * Q‖ ≤ CD * M :=
              (Matrix.l2_opNorm_mul _ _).trans
                (mul_le_mul (hDs_tail _ (List.getElem_mem _)) hQ (norm_nonneg _) hCD)
            have h3 := listWordProd_opNorm_le hM hQ (Bs.drop (j.val + 1))
              (fun x hx => hBs_tail x (List.mem_of_mem_drop hx))
            have hlen_sum : (Bs.take j.val).length + 1 + (Bs.drop (j.val + 1)).length = Bs.length := by
              simp [List.length_take, List.length_drop]
            calc ‖listWordProd Q (Bs.take j.val) * (Ds[j.val]'(by omega) * Q) *
                    listWordProd Q (Bs.drop (j.val + 1))‖
                ≤ ‖listWordProd Q (Bs.take j.val) * (Ds[j.val]'(by omega) * Q)‖ *
                    ‖listWordProd Q (Bs.drop (j.val + 1))‖ := Matrix.l2_opNorm_mul _ _
              _ ≤ (‖listWordProd Q (Bs.take j.val)‖ * ‖Ds[j.val]'(by omega) * Q‖) *
                    ‖listWordProd Q (Bs.drop (j.val + 1))‖ :=
                    mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
              _ ≤ (M ^ (Bs.take j.val).length * (CD * M)) * M ^ (Bs.drop (j.val + 1)).length :=
                    mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg hM _)) h3
                      (norm_nonneg _) (by positivity)
              _ = CD * M ^ ((Bs.take j.val).length + 1 + (Bs.drop (j.val + 1)).length) := by
                    rw [pow_add, pow_add, pow_one]; ring
              _ = CD * M ^ Bs.length := by rw [hlen_sum]
          exact (Finset.sum_le_sum fun j _ => hterm j).trans (by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring_nf; rfl)
        have hP'_sub_P : ‖P' - P‖ ≤ ((Bs.length : ℝ) * (CD + C₁) * M ^ Bs.length) * t := by
          -- Bound `P' - P = (P' - (P + t • ΔP)) + t • ΔP`? Simpler: direct telescoping on `P' - P`!
          have h1 : ∀ (L L' : List (CMatrix I I)) (hl : L'.length = L.length),
              (∀ x ∈ L, ‖x‖ ≤ 1) → (∀ x ∈ L', ‖x‖ ≤ 1) →
              (∀ (j : ℕ) (hj : j < L.length), ‖L'[j]'(by omega) - L[j]‖ ≤ (CD + C₁) * t) →
              ‖listWordProd Q L' - listWordProd Q L‖ ≤ (L.length : ℝ) * (CD + C₁) * M ^ L.length * t := by
            intro L
            induction L with
            | nil =>
              intro L' hl _ _ _; cases L' with | nil => simp [listWordProd] | cons _ _ => simp at hl
            | cons a as iha =>
              intro L' hl ha ha' hd
              cases L' with
              | nil => simp at hl
              | cons a' as' =>
                simp only [List.length_cons, Nat.succ.injEq] at hl
                have hsplit' : listWordProd Q (a' :: as') - listWordProd Q (a :: as) =
                    (a' - a) * (Q * listWordProd Q as') + (a * Q) * (listWordProd Q as' - listWordProd Q as) := by
                  simp only [listWordProd]; noncomm_ring
                rw [hsplit']
                have ha0 : ‖a' - a‖ ≤ (CD + C₁) * t := hd 0 (Nat.zero_lt_succ _)
                have has' := listWordProd_opNorm_le hM hQ as' (fun x hx => ha' x (List.mem_cons_of_mem _ hx))
                rw [hl] at has'
                have hiha := iha as' hl (fun x hx => ha x (List.mem_cons_of_mem _ hx))
                  (fun x hx => ha' x (List.mem_cons_of_mem _ hx)) (fun j hj => hd (j + 1) (Nat.succ_lt_succ hj))
                have ht1' : ‖(a' - a) * (Q * listWordProd Q as')‖ ≤ (CD + C₁) * M ^ (as.length + 1) * t := by
                  calc ‖(a' - a) * (Q * listWordProd Q as')‖
                      ≤ ‖a' - a‖ * ‖Q * listWordProd Q as'‖ := Matrix.l2_opNorm_mul _ _
                    _ ≤ ‖a' - a‖ * (‖Q‖ * ‖listWordProd Q as'‖) :=
                        mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
                    _ ≤ ((CD + C₁) * t) * (M * M ^ as.length) :=
                        mul_le_mul ha0 (mul_le_mul hQ has' (norm_nonneg _) hM) (by positivity) (by positivity)
                    _ = (CD + C₁) * M ^ (as.length + 1) * t := by rw [pow_succ']; ring
                have ht2' : ‖(a * Q) * (listWordProd Q as' - listWordProd Q as)‖ ≤
                    (as.length : ℝ) * (CD + C₁) * M ^ (as.length + 1) * t := by
                  have haQ : ‖a * Q‖ ≤ M :=
                    (Matrix.l2_opNorm_mul _ _).trans
                      ((mul_le_mul (ha a List.mem_cons_self) hQ (norm_nonneg _) zero_le_one).trans_eq (one_mul M))
                  calc ‖(a * Q) * (listWordProd Q as' - listWordProd Q as)‖
                      ≤ ‖a * Q‖ * ‖listWordProd Q as' - listWordProd Q as‖ := Matrix.l2_opNorm_mul _ _
                    _ ≤ M * ((as.length : ℝ) * (CD + C₁) * M ^ as.length * t) :=
                        mul_le_mul haQ hiha (norm_nonneg _) hM
                    _ = (as.length : ℝ) * (CD + C₁) * M ^ (as.length + 1) * t := by rw [pow_succ']; ring
                calc ‖(a' - a) * (Q * listWordProd Q as') + (a * Q) * (listWordProd Q as' - listWordProd Q as)‖
                    ≤ ‖(a' - a) * (Q * listWordProd Q as')‖ + ‖(a * Q) * (listWordProd Q as' - listWordProd Q as)‖ :=
                      norm_add_le _ _
                  _ ≤ (CD + C₁) * M ^ (as.length + 1) * t + (as.length : ℝ) * (CD + C₁) * M ^ (as.length + 1) * t :=
                      add_le_add ht1' ht2'
                  _ = ((as.length + 1 : ℕ) : ℝ) * (CD + C₁) * M ^ (as.length + 1) * t := by push_cast; ring
          exact h1 Bs Bs' hlen' hBs_tail hBs'_tail fun j hj => by
            have h := happrox_tail j hj
            have heq : Bs'[j]'(by omega) - Bs[j] =
                (Bs'[j]'(by omega) - (Bs[j] + (t : ℂ) • Ds[j]'(by omega))) + (t : ℂ) • Ds[j]'(by omega) := by
              abel
            rw [heq]
            calc ‖(Bs'[j]'(by omega) - (Bs[j] + (t : ℂ) • Ds[j]'(by omega))) + (t : ℂ) • Ds[j]'(by omega)‖
                ≤ ‖Bs'[j]'(by omega) - (Bs[j] + (t : ℂ) • Ds[j]'(by omega))‖ + ‖(t : ℂ) • Ds[j]'(by omega)‖ :=
                  norm_add_le _ _
              _ ≤ C₁ * t ^ 2 + t * CD := by
                  refine add_le_add h ?_
                  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
                  exact mul_le_mul_of_nonneg_left (hDs_tail _ (List.getElem_mem _)) ht0
              _ ≤ (CD + C₁) * t := by
                  have ht2 : t ^ 2 ≤ t := by nlinarith
                  nlinarith
        -- Now decompose `B' Q P' - (B Q P + t • (D Q P + B Q ΔP))`
        rw [hsum_split]
        have hdecomp : listWordProd Q (B' :: Bs') -
            (listWordProd Q (B :: Bs) + (t : ℂ) • (D * Q * P + B * Q * ΔP)) =
            (B' - (B + (t : ℂ) • D)) * (Q * P') +
            (B * Q) * (P' - (P + (t : ℂ) • ΔP)) +
            (t : ℂ) • ((D * Q) * (P' - P)) := by
          simp only [listWordProd, P, P', Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
            Matrix.mul_add, smul_add, smul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
          abel
        rw [hdecomp]
        have ht1 : ‖(B' - (B + (t : ℂ) • D)) * (Q * P')‖ ≤ C₁ * M ^ (Bs.length + 1) * t ^ 2 := by
          calc ‖(B' - (B + (t : ℂ) • D)) * (Q * P')‖
              ≤ ‖B' - (B + (t : ℂ) • D)‖ * ‖Q * P'‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ ‖B' - (B + (t : ℂ) • D)‖ * (‖Q‖ * ‖P'‖) :=
                mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
            _ ≤ (C₁ * t ^ 2) * (M * M ^ Bs.length) :=
                mul_le_mul happrox0 (mul_le_mul hQ hP' (norm_nonneg _) hM) (by positivity) (by positivity)
            _ = C₁ * M ^ (Bs.length + 1) * t ^ 2 := by rw [pow_succ']; ring
        have ht2 : ‖(B * Q) * (P' - (P + (t : ℂ) • ΔP))‖ ≤
            (Bs.length : ℝ) * (C₁ + CD * (Bs.length : ℝ) * (CD + C₁)) * M ^ (Bs.length + 1) * t ^ 2 := by
          have hBQ : ‖B * Q‖ ≤ M :=
            (Matrix.l2_opNorm_mul _ _).trans
              ((mul_le_mul hB hQ (norm_nonneg _) zero_le_one).trans_eq (one_mul M))
          calc ‖(B * Q) * (P' - (P + (t : ℂ) • ΔP))‖
              ≤ ‖B * Q‖ * ‖P' - (P + (t : ℂ) • ΔP)‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ M * ((Bs.length : ℝ) * (C₁ + CD * (Bs.length : ℝ) * (CD + C₁)) * M ^ Bs.length * t ^ 2) :=
                mul_le_mul hBQ hih (norm_nonneg _) hM
            _ = (Bs.length : ℝ) * (C₁ + CD * (Bs.length : ℝ) * (CD + C₁)) * M ^ (Bs.length + 1) * t ^ 2 := by
                rw [pow_succ']; ring
        have ht3 : ‖(t : ℂ) • ((D * Q) * (P' - P))‖ ≤
            (CD * (Bs.length : ℝ) * (CD + C₁)) * M ^ (Bs.length + 1) * t ^ 2 := by
          have hDQ : ‖D * Q‖ ≤ CD * M :=
            (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hD hQ (norm_nonneg _) hCD)
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
          calc t * ‖(D * Q) * (P' - P)‖
              ≤ t * (‖D * Q‖ * ‖P' - P‖) := mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) ht0
            _ ≤ t * ((CD * M) * ((Bs.length : ℝ) * (CD + C₁) * M ^ Bs.length * t)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hDQ hP'_sub_P (norm_nonneg _) (by positivity)) ht0
            _ = (CD * (Bs.length : ℝ) * (CD + C₁)) * M ^ (Bs.length + 1) * t ^ 2 := by
                rw [pow_succ']; ring
        have hstep : (C₁ + CD * (Bs.length : ℝ) * (CD + C₁)) +
            (Bs.length : ℝ) * (C₁ + CD * (Bs.length : ℝ) * (CD + C₁)) ≤
            ((Bs.length + 1 : ℕ) : ℝ) * (C₁ + CD * ((Bs.length + 1 : ℕ) : ℝ) * (CD + C₁)) := by
          have hnn : 0 ≤ CD * (CD + C₁) := by positivity
          have hbl : (0 : ℝ) ≤ Bs.length := Nat.cast_nonneg _
          push_cast; nlinarith
        calc ‖(B' - (B + (t : ℂ) • D)) * (Q * P') + (B * Q) * (P' - (P + (t : ℂ) • ΔP)) +
                (t : ℂ) • ((D * Q) * (P' - P))‖
            ≤ ‖(B' - (B + (t : ℂ) • D)) * (Q * P') + (B * Q) * (P' - (P + (t : ℂ) • ΔP))‖ +
                ‖(t : ℂ) • ((D * Q) * (P' - P))‖ := norm_add_le _ _
          _ ≤ ‖(B' - (B + (t : ℂ) • D)) * (Q * P')‖ + ‖(B * Q) * (P' - (P + (t : ℂ) • ΔP))‖ +
                ‖(t : ℂ) • ((D * Q) * (P' - P))‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ((C₁ + CD * (Bs.length : ℝ) * (CD + C₁)) +
                (Bs.length : ℝ) * (C₁ + CD * (Bs.length : ℝ) * (CD + C₁))) *
                M ^ (Bs.length + 1) * t ^ 2 := by linarith
          _ ≤ ((Bs.length + 1 : ℕ) : ℝ) * (C₁ + CD * ((Bs.length + 1 : ℕ) : ℝ) * (CD + C₁)) *
                M ^ (Bs.length + 1) * t ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hstep (pow_nonneg hM _)) (sq_nonneg t)

private theorem embedBlock_sub_linear_opNorm_le {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (α : Fin J₀)
    (A X : CMatrix (Fin (D / J₀)) (Fin (D / J₀))) (t : ℝ) :
    ‖embedBlock hJ₀D α A - (1 + (t : ℂ) • embedBlockZero hJ₀D α X)‖ ≤
      hsNorm (A - (1 + (t : ℂ) • X)) := by
  refine (opNorm_le_hsNorm _).trans ?_
  have hsq : hsNorm (embedBlock hJ₀D α A - (1 + (t : ℂ) • embedBlockZero hJ₀D α X)) ^ 2 =
      hsNorm (A - (1 + (t : ℂ) • X)) ^ 2 := by
    rw [hsNorm_sq_eq_sum, hsNorm_sq_eq_sum, ← (coarseEquiv hJ₀D).sum_comp]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [← (coarseEquiv hJ₀D).sum_comp]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single α]
      · refine Finset.sum_congr rfl fun b _ => ?_
        congr 1
        simp only [embedBlock, embedBlockZero, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.of_apply, Matrix.one_apply, smul_eq_mul, Equiv.symm_apply_apply, ↓reduceIte,
          and_self]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : coarseEquiv hJ₀D (α, a) ≠ coarseEquiv hJ₀D (α, b) :=
            fun h => hab (Prod.mk.inj ((coarseEquiv hJ₀D).injective h)).2
          simp [hab, hne]
      · intro β _ hβ
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : coarseEquiv hJ₀D (α, a) ≠ coarseEquiv hJ₀D (β, b) :=
          fun h => hβ (Prod.mk.inj ((coarseEquiv hJ₀D).injective h)).1.symm
        simp [embedBlock, embedBlockZero, hβ, Ne.symm hβ, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro β _ hβ
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← (coarseEquiv hJ₀D).sum_comp]
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hbg : β = γ
      · subst hbg
        by_cases hab : a = b
        · subst hab; simp [embedBlock, embedBlockZero, hβ]
        · have hne : coarseEquiv hJ₀D (β, a) ≠ coarseEquiv hJ₀D (β, b) :=
            fun h => hab (Prod.mk.inj ((coarseEquiv hJ₀D).injective h)).2
          simp [embedBlock, embedBlockZero, hβ, hab, hne]
      · have hne : coarseEquiv hJ₀D (β, a) ≠ coarseEquiv hJ₀D (γ, b) :=
          fun h => hbg (Prod.mk.inj ((coarseEquiv hJ₀D).injective h)).1
        simp [embedBlock, embedBlockZero, hβ, hbg, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  exact (sq_le_sq₀ (hsNorm_nonneg_gen _) (hsNorm_nonneg_gen _)).mp hsq.le

private theorem hsNorm_skewBasis_le (n : ℕ) (idx : SkewBasisIdx n) :
    hsNorm (skewBasis n idx) ≤ 1 := by
  have hsq : hsNorm (skewBasis n idx) ^ 2 ≤ 1 := by
    rw [hsNorm_sq_eq_sum]
    cases idx with
    | inl a =>
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · simp [skewBasis]
        · intro j _ hj; simp [skewBasis, hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i _ hi; refine Finset.sum_eq_zero fun j _ => by simp [skewBasis, hi]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | inr s =>
      have hinv2 : Complex.normSq (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℝ) := by
        rw [map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      cases s with
      | inl p =>
        rcases p with ⟨⟨a, b⟩, hab⟩
        have hne : a ≠ b := ne_of_lt hab
        rw [Finset.sum_eq_add a b hne]
        · rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
          · simp [skewBasis, hne, Ne.symm hne, hinv2]; norm_num
          · intro j _ hja; simp [skewBasis, hja, Ne.symm hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
          · intro j _ hjb; simp [skewBasis, hjb, hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro i _ ⟨hia, hib⟩; refine Finset.sum_eq_zero fun j _ => by simp [skewBasis, hia, hib]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      | inr p =>
        rcases p with ⟨⟨a, b⟩, hab⟩
        have hne : a ≠ b := ne_of_lt hab
        rw [Finset.sum_eq_add a b hne]
        · rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
          · simp [skewBasis, hne, Ne.symm hne, hinv2]; norm_num
          · intro j _ hja; simp [skewBasis, hja, Ne.symm hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
          · intro j _ hjb; simp [skewBasis, hjb, hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro i _ ⟨hia, hib⟩; refine Finset.sum_eq_zero fun j _ => by simp [skewBasis, hia, hib]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
  exact (sq_le_sq₀ (hsNorm_nonneg_gen _) zero_le_one).mp (by simpa using hsq)

private theorem embedBlockZero_opNorm_le {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (α : Fin J₀)
    (X : CMatrix (Fin (D / J₀)) (Fin (D / J₀))) :
    ‖embedBlockZero hJ₀D α X‖ ≤ hsNorm X := by
  refine (opNorm_le_hsNorm _).trans ?_
  have hsq : hsNorm (embedBlockZero hJ₀D α X) ^ 2 = hsNorm X ^ 2 := by
    rw [hsNorm_sq_eq_sum, hsNorm_sq_eq_sum, ← (coarseEquiv hJ₀D).sum_comp]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [← (coarseEquiv hJ₀D).sum_comp]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single α]
      · refine Finset.sum_congr rfl fun b _ => by simp [embedBlockZero]
      · intro β _ hβ; refine Finset.sum_eq_zero fun b _ => by simp [embedBlockZero, hβ]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro β _ hβ
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← (coarseEquiv hJ₀D).sum_comp]
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun b _ => by simp [embedBlockZero, hβ]
    · intro h; exact (h (Finset.mem_univ _)).elim
  exact (sq_le_sq₀ (hsNorm_nonneg_gen _) (hsNorm_nonneg_gen _)).mp hsq.le

/-- Single-generator Schwinger–Dyson identity for `coarseHaarMeasure D J₀` along basis element `X̂`,
proved by uniform `O(t²)` curve perturbation without matrix exponentials or dominated convergence. -/
theorem schwinger_dyson_single_X {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (Q₀ : CMatrix (Fin D) (Fin D)) (α : Fin J₀)
    (idx : SkewBasisIdx (D / J₀)) (w : List (WordFactor J₀ J)) :
    let Xhat := embedBlockZero hJ₀D α (skewBasis (D / J₀) idx)
    (∫ U₀, ∑ j : Fin w.length,
      (Xhat * listWordProd Q₀ ((w.take j.val).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀) *
        ((factorMatrix hJ₀ hJ hJ₀D perm (w.get j) U₀ * Xhat -
          Xhat * factorMatrix hJ₀ hJ hJ₀D perm (w.get j) U₀) * Q₀) *
        listWordProd Q₀ ((w.drop (j.val + 1)).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)).trace
      ∂coarseHaarMeasure D J₀) = 0 := by
  intro Xhat
  let μ := coarseHaarMeasure D J₀
  let X := skewBasis (D / J₀) idx
  have hX_skew : Xᴴ = -X := skewBasis_skewHermitian (D / J₀) idx
  have hXhat_skew : Xhatᴴ = -Xhat := by
    ext i j
    simp only [Xhat, Matrix.conjTranspose_apply, Matrix.neg_apply, embedBlockZero, Matrix.of_apply]
    by_cases h : ((coarseEquiv hJ₀D).symm i).1 = α ∧ ((coarseEquiv hJ₀D).symm j).1 = α
    · rw [if_pos ⟨h.2, h.1⟩, if_pos h]
      simpa [Matrix.conjTranspose_apply] using congrArg (fun A => A ((coarseEquiv hJ₀D).symm i).2 ((coarseEquiv hJ₀D).symm j).2) hX_skew
    · have h' : ¬(((coarseEquiv hJ₀D).symm j).1 = α ∧ ((coarseEquiv hJ₀D).symm i).1 = α) :=
        fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
      simp [h, h']
  have hXhat_norm : ‖Xhat‖ ≤ 1 := (embedBlockZero_opNorm_le hJ₀D α X).trans (hsNorm_skewBasis_le (D / J₀) idx)
  let M : ℝ := ‖Q₀‖
  have hM : 0 ≤ M := norm_nonneg _
  let derivIntegrand (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) : ℂ :=
    ∑ j : Fin w.length,
      (Xhat * listWordProd Q₀ ((w.take j.val).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀) *
        ((factorMatrix hJ₀ hJ hJ₀D perm (w.get j) U₀ * Xhat -
          Xhat * factorMatrix hJ₀ hJ hJ₀D perm (w.get j) U₀) * Q₀) *
        listWordProd Q₀ ((w.drop (j.val + 1)).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)).trace
  let C_tot : ℝ := (D : ℝ) * ((w.length : ℝ) * (17 + 2 * (w.length : ℝ) * (2 + 17)) * M ^ w.length)
  have hC_nn : 0 ≤ C_tot := by positivity
  -- Prove `‖∫ derivIntegrand‖ ≤ C_tot * t` for all `t ∈ (0, 1]`
  have hbound (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) : ‖∫ U₀, derivIntegrand U₀ ∂μ‖ ≤ C_tot * t := by
    let V := skewBasisCurve (D / J₀) idx t
    let E := embedBlock hJ₀D α V.val
    have hE_norm : ‖E‖ ≤ 1 := embedBlock_opNorm_le hJ₀D α V
    have hEh_norm : ‖Eᴴ‖ ≤ 1 := by simpa [Matrix.l2_opNorm_conjTranspose] using hE_norm
    -- Use `skewBasisCurve_approx_hsNorm` + `embedBlock_sub_linear_opNorm_le`
    have hE_approx : ‖E - (1 + (t : ℂ) • Xhat)‖ ≤ 4 * t ^ 2 :=
      (embedBlock_sub_linear_opNorm_le hJ₀D α V.val X t).trans
        (skewBasisCurve_approx_hsNorm (D / J₀) idx ht0.le ht1)
    have hEh_approx : ‖Eᴴ - (1 - (t : ℂ) • Xhat)‖ ≤ 4 * t ^ 2 := by
      have heq : Eᴴ - (1 - (t : ℂ) • Xhat) = (E - (1 + (t : ℂ) • Xhat))ᴴ := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
          Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hXhat_skew, smul_neg]
        abel
      rw [heq, Matrix.l2_opNorm_conjTranspose]
      exact hE_approx
    have hconj_approx (B : CMatrix (Fin D) (Fin D)) (hB : ‖B‖ ≤ 1) :
        ‖Eᴴ * B * E - (B + (t : ℂ) • (B * Xhat - Xhat * B))‖ ≤ 17 * t ^ 2 := by
      let R1 := Eᴴ - (1 - (t : ℂ) • Xhat)
      let R2 := E - (1 + (t : ℂ) • Xhat)
      have hdecomp : Eᴴ * B * E - (B + (t : ℂ) • (B * Xhat - Xhat * B)) =
          R1 * (B * E) + ((1 - (t : ℂ) • Xhat) * B) * R2 - ((t : ℂ) * (t : ℂ)) • (Xhat * B * Xhat) := by
        dsimp [R1, R2]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.one_mul,
          Matrix.mul_one, smul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.mul_assoc, ← Complex.ofReal_mul, Complex.coe_smul]
        abel
      rw [hdecomp]
      have h1 : ‖R1 * (B * E)‖ ≤ 4 * t ^ 2 := by
        calc ‖R1 * (B * E)‖
            ≤ ‖R1‖ * ‖B * E‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ ‖R1‖ * (‖B‖ * ‖E‖) := mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ ≤ (4 * t ^ 2) * (1 * 1) :=
              mul_le_mul hEh_approx (mul_le_mul hB hE_norm (norm_nonneg _) zero_le_one)
                (by positivity) (by positivity)
          _ = 4 * t ^ 2 := by ring
      have h1mX : ‖(1 : CMatrix (Fin D) (Fin D)) - (t : ℂ) • Xhat‖ ≤ 2 := by
        have hI1 : ‖(1 : CMatrix (Fin D) (Fin D))‖ ≤ 1 := by
          have h1d : (1 : CMatrix (Fin D) (Fin D)) = Matrix.diagonal (fun _ : Fin D => (1 : ℂ)) := by
            ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
          rw [h1d, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
          intro _; simp
        calc ‖(1 : CMatrix (Fin D) (Fin D)) - (t : ℂ) • Xhat‖
            ≤ ‖(1 : CMatrix (Fin D) (Fin D))‖ + ‖(t : ℂ) • Xhat‖ := norm_sub_le _ _
          _ ≤ 1 + t * 1 := by
              refine add_le_add hI1 ?_
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0.le]
              exact mul_le_mul_of_nonneg_left hXhat_norm ht0.le
          _ ≤ 2 := by linarith
      have h2 : ‖((1 - (t : ℂ) • Xhat) * B) * R2‖ ≤ 8 * t ^ 2 := by
        calc ‖((1 - (t : ℂ) • Xhat) * B) * R2‖
            ≤ ‖(1 - (t : ℂ) • Xhat) * B‖ * ‖R2‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖(1 : CMatrix (Fin D) (Fin D)) - (t : ℂ) • Xhat‖ * ‖B‖) * ‖R2‖ :=
              mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ ≤ (2 * 1) * (4 * t ^ 2) :=
              mul_le_mul (mul_le_mul h1mX hB (norm_nonneg _) (by norm_num)) hE_approx
                (norm_nonneg _) (by norm_num)
          _ = 8 * t ^ 2 := by ring
      have h3 : ‖((t : ℂ) * (t : ℂ)) • (Xhat * B * Xhat)‖ ≤ t ^ 2 := by
        rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0.le]
        have hXBX : ‖Xhat * B * Xhat‖ ≤ 1 := by
          calc ‖Xhat * B * Xhat‖
              ≤ ‖Xhat * B‖ * ‖Xhat‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ (‖Xhat‖ * ‖B‖) * ‖Xhat‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
            _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul hXhat_norm hB (norm_nonneg _) zero_le_one)
                hXhat_norm (norm_nonneg _) (by norm_num)
            _ = 1 := by ring
        calc t * t * ‖Xhat * B * Xhat‖ ≤ t * t * 1 := mul_le_mul_of_nonneg_left hXBX (by positivity)
          _ = t ^ 2 := by ring
      calc ‖R1 * (B * E) + ((1 - (t : ℂ) • Xhat) * B) * R2 - ((t : ℂ) * (t : ℂ)) • (Xhat * B * Xhat)‖
          ≤ ‖R1 * (B * E) + ((1 - (t : ℂ) • Xhat) * B) * R2‖ + ‖((t : ℂ) * (t : ℂ)) • (Xhat * B * Xhat)‖ :=
            norm_sub_le _ _
        _ ≤ ‖R1 * (B * E)‖ + ‖((1 - (t : ℂ) • Xhat) * B) * R2‖ + ‖((t : ℂ) * (t : ℂ)) • (Xhat * B * Xhat)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ 4 * t ^ 2 + 8 * t ^ 2 + t ^ 2 := by linarith
        _ ≤ 17 * t ^ 2 := by nlinarith
    -- Pointwise trace perturbation bound for every `U₀`
    let F (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) : ℂ :=
      (Xhat * listWordProd Q₀ (w.map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)).trace
    have hF_cont : Continuous F := by
      have hprod : Continuous (fun U₀ => listWordProd Q₀ (w.map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)) := by
        generalize w = L
        induction L with
        | nil => exact continuous_const
        | cons f fs ih =>
          simp only [List.map_cons, listWordProd]
          exact ((factorMatrix_continuous hJ₀ hJ hJ₀D perm f).mul continuous_const).mul ih
      exact continuous_finset_sum _ fun i _ => (continuous_const.mul hprod).matrix_elem i i
    have hF_int : Integrable F μ := hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hF_upd_cont : Continuous (fun U₀ => F (Function.update U₀ α (U₀ α * V))) := by
      have hupd : Continuous (fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ =>
          Function.update U₀ α (U₀ α * V)) := by
        rw [continuous_pi_iff]; intro β
        by_cases h : β = α
        · subst β; simp only [Function.update_self]; exact (continuous_apply α).mul continuous_const
        · simp only [Function.update_of_ne h]; exact continuous_apply β
      exact hF_cont.comp hupd
    have hF_upd_int : Integrable (fun U₀ => F (Function.update U₀ α (U₀ α * V))) μ :=
      hF_upd_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hderiv_cont : Continuous derivIntegrand := by
      refine continuous_finset_sum _ fun j _ => ?_
      have htake : Continuous (fun U₀ => listWordProd Q₀ ((w.take j.val).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)) := by
        generalize w.take j.val = L
        induction L with
        | nil => exact continuous_const
        | cons f fs ih => simp only [List.map_cons, listWordProd]; exact ((factorMatrix_continuous hJ₀ hJ hJ₀D perm f).mul continuous_const).mul ih
      have hdrop : Continuous (fun U₀ => listWordProd Q₀ ((w.drop (j.val + 1)).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)) := by
        generalize w.drop (j.val + 1) = L
        induction L with
        | nil => exact continuous_const
        | cons f fs ih => simp only [List.map_cons, listWordProd]; exact ((factorMatrix_continuous hJ₀ hJ hJ₀D perm f).mul continuous_const).mul ih
      have hmid : Continuous (fun U₀ => (factorMatrix hJ₀ hJ hJ₀D perm (w.get j) U₀ * Xhat -
          Xhat * factorMatrix hJ₀ hJ hJ₀D perm (w.get j) U₀) * Q₀) :=
        (((factorMatrix_continuous hJ₀ hJ hJ₀D perm (w.get j)).mul continuous_const).sub
          (continuous_const.mul (factorMatrix_continuous hJ₀ hJ hJ₀D perm (w.get j)))).mul continuous_const
      exact continuous_finset_sum _ fun i _ =>
        (((continuous_const.mul htake).mul hmid).mul hdrop).matrix_elem i i
    have hderiv_int : Integrable derivIntegrand μ :=
      hderiv_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
        ‖(F (Function.update U₀ α (U₀ α * V)) - F U₀) - (t : ℂ) * derivIntegrand U₀‖ ≤ C_tot * t ^ 2 := by
      let Bs := w.map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀
      let Bs' := w.map fun f => factorMatrix hJ₀ hJ hJ₀D perm f (Function.update U₀ α (U₀ α * V))
      let Ds := w.map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀ * Xhat - Xhat * factorMatrix hJ₀ hJ hJ₀D perm f U₀
      have hper := listWordProd_perturb_approx (Q := Q₀) (M := M) (C₁ := 17) (CD := 2) (t := t)
        hM (le_refl M) (by norm_num) (by norm_num) ht0.le ht1 Bs Bs' Ds
        (by simp [Bs, Bs']) (by simp [Bs, Ds])
        (fun B hB => by rcases List.mem_map.mp hB with ⟨f, _, rfl⟩; exact factorMatrix_opNorm_le hJ₀ hJ hJ₀D perm f U₀)
        (fun B' hB' => by rcases List.mem_map.mp hB' with ⟨f, _, rfl⟩; exact factorMatrix_opNorm_le hJ₀ hJ hJ₀D perm f _)
        (fun D hD => by
          rcases List.mem_map.mp hD with ⟨f, _, rfl⟩
          have hf := factorMatrix_opNorm_le hJ₀ hJ hJ₀D perm f U₀
          calc ‖factorMatrix hJ₀ hJ hJ₀D perm f U₀ * Xhat - Xhat * factorMatrix hJ₀ hJ hJ₀D perm f U₀‖
              ≤ ‖factorMatrix hJ₀ hJ hJ₀D perm f U₀ * Xhat‖ + ‖Xhat * factorMatrix hJ₀ hJ hJ₀D perm f U₀‖ := norm_sub_le _ _
            _ ≤ ‖factorMatrix hJ₀ hJ hJ₀D perm f U₀‖ * ‖Xhat‖ + ‖Xhat‖ * ‖factorMatrix hJ₀ hJ hJ₀D perm f U₀‖ :=
                add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
            _ ≤ 1 * 1 + 1 * 1 := add_le_add (mul_le_mul hf hXhat_norm (norm_nonneg _) zero_le_one)
                (mul_le_mul hXhat_norm hf (norm_nonneg _) zero_le_one)
            _ = 2 := by norm_num)
        (fun j hj => by
          have hjw : j < w.length := by simpa [Bs] using hj
          simp only [Bs, Bs', Ds, List.getElem_map]
          rw [factorMatrix_update_mul_right hJ₀ hJ hJ₀D perm α w[j] U₀ V]
          exact hconj_approx _ (factorMatrix_opNorm_le hJ₀ hJ hJ₀D perm w[j] U₀))
      have hlenBs : Bs.length = w.length := List.length_map _
      have hlenDs : Ds.length = Bs.length := by simp [Bs, Ds]
      have hdiff_eq : (F (Function.update U₀ α (U₀ α * V)) - F U₀) - (t : ℂ) * derivIntegrand U₀ =
          (Xhat * (listWordProd Q₀ Bs' - (listWordProd Q₀ Bs + (t : ℂ) • ∑ j : Fin Bs.length,
            listWordProd Q₀ (Bs.take j.val) * (Ds[j.val]'(by omega) * Q₀) *
              listWordProd Q₀ (Bs.drop (j.val + 1))))).trace := by
        simp only [F, derivIntegrand, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
          Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum,
          Matrix.trace_sum]
        rw [← sub_sub]
        congr 2
        refine Finset.sum_equiv (finCongr hlenBs).symm (fun _ => by simp) (fun j _ => ?_)
        simp only [Bs, Ds, ← List.map_take, ← List.map_drop, List.getElem_map, finCongr_symm,
          finCongr_apply, Fin.val_cast, List.get_eq_getElem, Matrix.mul_assoc]
      rw [hdiff_eq]
      let diffM := listWordProd Q₀ Bs' - (listWordProd Q₀ Bs + (t : ℂ) • ∑ j : Fin Bs.length,
        listWordProd Q₀ (Bs.take j.val) * (Ds[j.val]'(by omega) * Q₀) *
          listWordProd Q₀ (Bs.drop (j.val + 1)))
      calc ‖(Xhat * diffM).trace‖
          ≤ (D : ℝ) * ‖Xhat * diffM‖ := by
            have htr := norm_trace_le_card_mul_opNorm (Xhat * diffM)
            simpa [Fintype.card_fin] using htr
        _ ≤ (D : ℝ) * (‖Xhat‖ * ‖diffM‖) :=
            mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (Nat.cast_nonneg _)
        _ ≤ (D : ℝ) * (1 * ((Bs.length : ℝ) * (17 + 2 * (Bs.length : ℝ) * (2 + 17)) * M ^ Bs.length * t ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hXhat_norm hper (norm_nonneg _) zero_le_one) (Nat.cast_nonneg _)
        _ = C_tot * t ^ 2 := by rw [hlenBs]; dsimp [C_tot]; ring
    -- Integrate: `∫ (F(update) - F) = 0` by `coarseHaarMeasure_update_right_invariant`!
    have hzero : (∫ U₀, (F (Function.update U₀ α (U₀ α * V)) - F U₀) ∂μ) = 0 := by
      rw [integral_sub hF_upd_int hF_int, coarseHaarMeasure_update_right_invariant α V F, _root_.sub_self]
    have hdiff_int : Integrable (fun U₀ => F (Function.update U₀ α (U₀ α * V)) - F U₀) μ :=
      hF_upd_int.sub hF_int
    have hsmul_int : Integrable (fun U₀ => (t : ℂ) * derivIntegrand U₀) μ :=
      hderiv_int.const_mul _
    have hInt_eq : -((t : ℂ) * ∫ U₀, derivIntegrand U₀ ∂μ) =
        ∫ U₀, ((F (Function.update U₀ α (U₀ α * V)) - F U₀) - (t : ℂ) * derivIntegrand U₀) ∂μ := by
      rw [integral_sub hdiff_int hsmul_int, hzero, integral_const_mul, _root_.zero_sub]
    have hnorm_t : t * ‖∫ U₀, derivIntegrand U₀ ∂μ‖ ≤ C_tot * t ^ 2 := by
      calc t * ‖∫ U₀, derivIntegrand U₀ ∂μ‖
          = ‖-((t : ℂ) * ∫ U₀, derivIntegrand U₀ ∂μ)‖ := by
            rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0.le]
        _ = ‖∫ U₀, ((F (Function.update U₀ α (U₀ α * V)) - F U₀) - (t : ℂ) * derivIntegrand U₀) ∂μ‖ := by
            rw [hInt_eq]
        _ ≤ ∫ U₀, ‖(F (Function.update U₀ α (U₀ α * V)) - F U₀) - (t : ℂ) * derivIntegrand U₀‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _U₀, C_tot * t ^ 2 ∂μ :=
            integral_mono (((hF_upd_int.sub hF_int).sub (hderiv_int.const_mul _)).norm)
              (integrable_const _) hpt
        _ = C_tot * t ^ 2 := by
            rw [integral_const]; simp [Measure.real, measure_univ]
    nlinarith
  -- From `∀ t ∈ (0, 1], ‖z‖ ≤ C_tot * t`, conclude `z = 0`
  by_contra hne
  have hpos : 0 < ‖∫ U₀, derivIntegrand U₀ ∂μ‖ := norm_pos_iff.mpr hne
  let t : ℝ := min 1 (‖∫ U₀, derivIntegrand U₀ ∂μ‖ / (2 * (C_tot + 1)))
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos hpos (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have hle := hbound t ht0 ht1
  have hlt : C_tot * t < ‖∫ U₀, derivIntegrand U₀ ∂μ‖ := by
    have ht2 : t ≤ ‖∫ U₀, derivIntegrand U₀ ∂μ‖ / (2 * (C_tot + 1)) := min_le_right _ _
    have h1 : C_tot * t ≤ C_tot * (‖∫ U₀, derivIntegrand U₀ ∂μ‖ / (2 * (C_tot + 1))) :=
      mul_le_mul_of_nonneg_left ht2 hC_nn
    have h2 : C_tot / (2 * (C_tot + 1)) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have h3 : C_tot * (‖∫ U₀, derivIntegrand U₀ ∂μ‖ / (2 * (C_tot + 1))) =
        (C_tot / (2 * (C_tot + 1))) * ‖∫ U₀, derivIntegrand U₀ ∂μ‖ := by ring
    nlinarith
  linarith

private lemma wordTrace_integrable {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (perm : Equiv.Perm (Fin D)) (Q₀ : CMatrix (Fin D) (Fin D))
    (w : List (WordFactor J₀ J)) :
    Integrable (wordTrace hJ₀ hJ hJ₀D perm Q₀ w) (coarseHaarMeasure D J₀) :=
  (wordTrace_continuous hJ₀ hJ hJ₀D perm Q₀ w).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma wordTrace_mul_integrable {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (perm : Equiv.Perm (Fin D)) (Q₀ : CMatrix (Fin D) (Fin D))
    (w₁ w₂ : List (WordFactor J₀ J)) :
    Integrable
      (fun U₀ => wordTrace hJ₀ hJ hJ₀D perm Q₀ w₁ U₀ * wordTrace hJ₀ hJ hJ₀D perm Q₀ w₂ U₀)
      (coarseHaarMeasure D J₀) :=
  ((wordTrace_continuous hJ₀ hJ hJ₀D perm Q₀ w₁).mul
    (wordTrace_continuous hJ₀ hJ hJ₀D perm Q₀ w₂)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma schwinger_dyson_block_haar_pointwise {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D)) (Q₀ : CMatrix (Fin D) (Fin D))
    (u : Fin J₀ × Fin J) (rest : List (WordFactor J₀ J))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    let w := WordFactor.joint u :: rest
    let α := u.1
    let s := jointSlot D J₀ J hJ₀ hJ perm
    (∑ idx : SkewBasisIdx (D / J₀), ∑ j : Fin w.length,
      (embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) *
        listWordProd Q₀ ((w.take j.val).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀) *
        ((factorMatrix hJ₀ hJ hJ₀D perm (w.get j) U₀ *
            embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) -
          embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) *
            factorMatrix hJ₀ hJ hJ₀D perm (w.get j) U₀) * Q₀) *
        listWordProd Q₀ ((w.drop (j.val + 1)).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)).trace) =
    (D : ℂ) * (((D / J₀ : ℕ) : ℂ) * wordTrace hJ₀ hJ hJ₀D perm Q₀ w U₀ -
      (size (FibreOf s u) : ℂ) * wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old α :: rest) U₀ -
      (D : ℂ) * ∑ m : Fin rest.length,
        match rest.get m with
        | WordFactor.old _ => 0
        | WordFactor.joint v =>
          if v.1 = α then
            (if u = v then
              wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
              wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old α :: rest.drop (m.val + 1)) U₀
             else 0) -
            wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
            wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint v :: rest.drop (m.val + 1)) U₀
          else 0) := by
  intro w α s
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD)
  rw [Finset.sum_comm]
  -- Split `j = 0` from `j = m.succ` (`m : Fin rest.length`)
  change (∑ j : Fin (rest.length + 1), _) = _
  rw [Fin.sum_univ_succ]
  -- Evaluate `j = 0`
  have hj0 : (∑ idx : SkewBasisIdx (D / J₀),
      (embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) *
        listWordProd Q₀ ((w.take (0 : Fin w.length).val).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀) *
        ((factorMatrix hJ₀ hJ hJ₀D perm (w.get (0 : Fin w.length)) U₀ *
            embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) -
          embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) *
            factorMatrix hJ₀ hJ hJ₀D perm (w.get (0 : Fin w.length)) U₀) * Q₀) *
        listWordProd Q₀ ((w.drop ((0 : Fin w.length).val + 1)).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)).trace) =
      ((D / J₀ : ℕ) : ℂ) * (D : ℂ) * wordTrace hJ₀ hJ hJ₀D perm Q₀ w U₀ -
      (size (FibreOf s u) : ℂ) * (D : ℂ) * wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old α :: rest) U₀ := by
    let B0 := pulledProj hJ₀ hJ hJ₀D perm u U₀
    let R0 := Q₀ * listWordProd Q₀ (rest.map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)
    have hterm0 (idx : SkewBasisIdx (D / J₀)) :
        (embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) *
          listWordProd Q₀ ((w.take (0 : Fin w.length).val).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀) *
          ((factorMatrix hJ₀ hJ hJ₀D perm (w.get (0 : Fin w.length)) U₀ *
              embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) -
            embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) *
              factorMatrix hJ₀ hJ hJ₀D perm (w.get (0 : Fin w.length)) U₀) * Q₀) *
          listWordProd Q₀ ((w.drop ((0 : Fin w.length).val + 1)).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)).trace =
        (embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) * B0 *
            embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) * R0).trace -
        (embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) *
            embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) * (B0 * R0)).trace := by
      simp only [w, Fin.val_zero, List.take_zero, List.map_nil, listWordProd, Matrix.one_mul,
        List.get_eq_getElem, List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero,
        factorMatrix, B0, R0, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
    simp_rw [hterm0, Finset.sum_sub_distrib, sum_trace_embedBlockZero_mul hJ₀D α B0 R0]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_embedBlockZero_sq hJ₀D α,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hPB0 : oldBlockProj hJ₀D α * B0 = B0 := by
      simpa [α, B0] using oldBlockProj_mul_pulledProj hJ₀ hJ hJ₀D hJD perm u.1 u U₀
    have htrB0 : B0.trace = (size (FibreOf s u) : ℂ) := pulledProj_trace hJ₀ hJ hJ₀D perm u U₀
    rw [hPB0, htrB0]
    have hW_eq : (B0 * R0).trace = (D : ℂ) * wordTrace hJ₀ hJ hJ₀D perm Q₀ w U₀ := by
      simp only [wordTrace, w, List.map_cons, listWordProd, factorMatrix, B0, R0, Matrix.mul_assoc]
      field_simp [hDne]
    have hPR0_eq : (oldBlockProj hJ₀D α * R0).trace =
        (D : ℂ) * wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old α :: rest) U₀ := by
      simp only [wordTrace, List.map_cons, listWordProd, factorMatrix, R0, Matrix.mul_assoc]
      field_simp [hDne]
    rw [← Matrix.mul_assoc (oldBlockProj hJ₀D α) B0 R0, hPB0, hW_eq, hPR0_eq]
    ring
  -- Evaluate `j = m.succ` (`m : Fin rest.length`)
  have hjm (m : Fin rest.length) :
      (∑ idx : SkewBasisIdx (D / J₀),
        (embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) *
          listWordProd Q₀ ((w.take m.succ.val).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀) *
          ((factorMatrix hJ₀ hJ hJ₀D perm (w.get m.succ) U₀ *
              embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) -
            embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) *
              factorMatrix hJ₀ hJ hJ₀D perm (w.get m.succ) U₀) * Q₀) *
          listWordProd Q₀ ((w.drop (m.succ.val + 1)).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)).trace) =
      -((D : ℂ) ^ 2 *
        match rest.get m with
        | WordFactor.old _ => 0
        | WordFactor.joint v =>
          if v.1 = α then
            (if u = v then
              wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
              wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old α :: rest.drop (m.val + 1)) U₀
             else 0) -
            wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
            wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint v :: rest.drop (m.val + 1)) U₀
          else 0) := by
    let Lm := listWordProd Q₀ ((WordFactor.joint u :: rest.take m.val).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)
    let Bm := factorMatrix hJ₀ hJ hJ₀D perm (rest.get m) U₀
    let Rm := Q₀ * listWordProd Q₀ ((rest.drop (m.val + 1)).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)
    have hterm_m (idx : SkewBasisIdx (D / J₀)) :
        (embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) *
          listWordProd Q₀ ((w.take m.succ.val).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀) *
          ((factorMatrix hJ₀ hJ hJ₀D perm (w.get m.succ) U₀ *
              embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) -
            embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) *
              factorMatrix hJ₀ hJ hJ₀D perm (w.get m.succ) U₀) * Q₀) *
          listWordProd Q₀ ((w.drop (m.succ.val + 1)).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)).trace =
        (embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) * (Lm * Bm) *
            embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) * Rm).trace -
        (embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) * Lm *
            embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) * (Bm * Rm)).trace := by
      simp only [w, Fin.val_succ, List.take_succ_cons, List.drop_succ_cons, List.get_eq_getElem,
        List.getElem_cons_succ, Lm, Bm, Rm, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
        Matrix.mul_assoc]
    simp_rw [hterm_m, Finset.sum_sub_distrib,
      sum_trace_embedBlockZero_mul hJ₀D α (Lm * Bm) Rm,
      sum_trace_embedBlockZero_mul hJ₀D α Lm (Bm * Rm)]
    have hPLm : oldBlockProj hJ₀D α * Lm = Lm := by
      simp only [Lm, List.map_cons, listWordProd, factorMatrix, ← Matrix.mul_assoc]
      congr 2
      simpa [α] using oldBlockProj_mul_pulledProj hJ₀ hJ hJ₀D hJD perm u.1 u U₀
    have hLm_tr : Lm.trace = (D : ℂ) * wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ := by
      simp only [wordTrace, Lm]; field_simp [hDne]
    have hPRm_tr : (oldBlockProj hJ₀D α * Rm).trace =
        (D : ℂ) * wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old α :: rest.drop (m.val + 1)) U₀ := by
      simp only [wordTrace, List.map_cons, listWordProd, factorMatrix, Rm, Matrix.mul_assoc]
      field_simp [hDne]
    cases hfm : rest.get m with
    | old β =>
      have hBm : Bm = oldBlockProj hJ₀D β := by dsimp only [Bm]; rw [hfm]; rfl
      rw [hBm]
      -- `P_α * (Lm * P_β) = Lm * P_β`, and by cyclicity `Tr(Lm * P_β) = Tr(P_β * Lm) = δ_{αβ} Tr(Lm)`,
      -- while `P_α * (P_β * Rm) = δ_{αβ} P_α * Rm`! So the two terms cancel identically!
      have hPLB : (oldBlockProj hJ₀D α * (Lm * oldBlockProj hJ₀D β)).trace =
          if α = β then Lm.trace else 0 := by
        rw [← Matrix.mul_assoc, hPLm, Matrix.trace_mul_comm]
        have h1 : oldBlockProj hJ₀D β * Lm = if α = β then Lm else 0 := by
          simp only [Lm, List.map_cons, listWordProd, factorMatrix, ← Matrix.mul_assoc]
          rw [oldBlockProj_mul_pulledProj hJ₀ hJ hJ₀D hJD perm β u U₀]
          split_ifs <;> simp
        rw [h1]; split_ifs <;> simp
      have hPBR : (oldBlockProj hJ₀D α * (oldBlockProj hJ₀D β * Rm)).trace =
          if α = β then (oldBlockProj hJ₀D α * Rm).trace else 0 := by
        rw [← Matrix.mul_assoc, oldBlockProj_mul_oldBlockProj hJ₀D α β]
        split_ifs <;> simp
      rw [hPLB, hPLm, hPBR]
      split_ifs <;> ring
    | joint v =>
      have hBm : Bm = pulledProj hJ₀ hJ hJ₀D perm v U₀ := by dsimp only [Bm]; rw [hfm]; rfl
      rw [hBm]
      by_cases hvα : v.1 = α
      · simp only [hvα, ↓reduceIte]
        have hPBv : oldBlockProj hJ₀D α * pulledProj hJ₀ hJ hJ₀D perm v U₀ =
            pulledProj hJ₀ hJ hJ₀D perm v U₀ := by
          rw [oldBlockProj_mul_pulledProj hJ₀ hJ hJ₀D hJD perm α v U₀, if_pos hvα]
        have hLB_tr : (oldBlockProj hJ₀D α * (Lm * pulledProj hJ₀ hJ hJ₀D perm v U₀)).trace =
            if u = v then Lm.trace else 0 := by
          rw [← Matrix.mul_assoc, hPLm, Matrix.trace_mul_comm]
          have hvu : pulledProj hJ₀ hJ hJ₀D perm v U₀ * Lm = if u = v then Lm else 0 := by
            simp only [Lm, List.map_cons, listWordProd, factorMatrix, ← Matrix.mul_assoc]
            rw [pulledProj_mul_pulledProj hJ₀ hJ hJ₀D perm v u]
            by_cases huv : u = v
            · subst huv; simp
            · simp [huv, Ne.symm huv]
          rw [hvu]; split_ifs <;> simp
        have hBR_tr : (oldBlockProj hJ₀D α * (pulledProj hJ₀ hJ hJ₀D perm v U₀ * Rm)).trace =
            (D : ℂ) * wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint v :: rest.drop (m.val + 1)) U₀ := by
          rw [← Matrix.mul_assoc, hPBv]
          simp only [wordTrace, List.map_cons, listWordProd, factorMatrix, Rm, Matrix.mul_assoc]
          field_simp [hDne]
        rw [hLB_tr, hPLm, hBR_tr, hLm_tr, hPRm_tr]
        split_ifs <;> ring
      · simp only [hvα, ↓reduceIte, mul_zero, neg_zero]
        have hPBv : oldBlockProj hJ₀D α * pulledProj hJ₀ hJ hJ₀D perm v U₀ = 0 := by
          rw [oldBlockProj_mul_pulledProj hJ₀ hJ hJ₀D hJD perm α v U₀, if_neg hvα]
        have huv : u ≠ v := fun h => hvα (by rw [← h])
        have hLB_tr : (oldBlockProj hJ₀D α * (Lm * pulledProj hJ₀ hJ hJ₀D perm v U₀)).trace = 0 := by
          rw [← Matrix.mul_assoc, hPLm, Matrix.trace_mul_comm]
          have hvu : pulledProj hJ₀ hJ hJ₀D perm v U₀ * Lm = 0 := by
            simp only [Lm, List.map_cons, listWordProd, factorMatrix, ← Matrix.mul_assoc]
            rw [pulledProj_mul_pulledProj hJ₀ hJ hJ₀D perm v u, if_neg (Ne.symm huv)]
            simp
          rw [hvu, Matrix.trace_zero]
        rw [hLB_tr, ← Matrix.mul_assoc (oldBlockProj hJ₀D α) (pulledProj hJ₀ hJ hJ₀D perm v U₀) Rm,
          hPBv, Matrix.zero_mul, Matrix.trace_zero]
        ring
  rw [hj0]
  have hsum_m : (∑ m : Fin rest.length, ∑ idx : SkewBasisIdx (D / J₀),
      (embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) *
        listWordProd Q₀ ((w.take m.succ.val).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀) *
        ((factorMatrix hJ₀ hJ hJ₀D perm (w.get m.succ) U₀ *
            embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) -
          embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) *
            factorMatrix hJ₀ hJ hJ₀D perm (w.get m.succ) U₀) * Q₀) *
        listWordProd Q₀ ((w.drop (m.succ.val + 1)).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)).trace) =
      -((D : ℂ) ^ 2 * ∑ m : Fin rest.length,
        match rest.get m with
        | WordFactor.old _ => 0
        | WordFactor.joint v =>
          if v.1 = α then
            (if u = v then
              wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
              wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old α :: rest.drop (m.val + 1)) U₀
             else 0) -
            wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
            wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint v :: rest.drop (m.val + 1)) U₀
          else 0) := by
    simp_rw [hjm, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hsum_m]
  ring

/-- Exact one-step block-Haar Schwinger–Dyson recurrence for any word beginning with a joint
projection `WordFactor.joint u` (`α = u.1`). -/
theorem schwinger_dyson_block_haar {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D)) (Q₀ : CMatrix (Fin D) (Fin D))
    (u : Fin J₀ × Fin J) (rest : List (WordFactor J₀ J)) :
    let μ := coarseHaarMeasure D J₀
    let s := jointSlot D J₀ J hJ₀ hJ perm
    ((D / J₀ : ℕ) : ℂ) * (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest) U₀ ∂μ) =
      (size (FibreOf s u) : ℂ) *
        (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old u.1 :: rest) U₀ ∂μ) +
      (D : ℂ) * ∑ m : Fin rest.length,
        match rest.get m with
        | WordFactor.old _ => 0
        | WordFactor.joint v =>
          if v.1 = u.1 then
            (if u = v then
              ∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
                    wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old u.1 :: rest.drop (m.val + 1)) U₀ ∂μ
             else 0) -
            (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
                   wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint v :: rest.drop (m.val + 1)) U₀ ∂μ)
          else 0 := by
  intro μ s
  let w := WordFactor.joint u :: rest
  let α := u.1
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD)
  -- Sum `schwinger_dyson_single_X` over `idx : SkewBasisIdx (D / J₀)`
  have hsum_zero : (∫ U₀, ∑ idx : SkewBasisIdx (D / J₀), ∑ j : Fin w.length,
      (embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) *
        listWordProd Q₀ ((w.take j.val).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀) *
        ((factorMatrix hJ₀ hJ hJ₀D perm (w.get j) U₀ *
            embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) -
          embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) *
            factorMatrix hJ₀ hJ hJ₀D perm (w.get j) U₀) * Q₀) *
        listWordProd Q₀ ((w.drop (j.val + 1)).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)).trace
      ∂μ) = 0 := by
    rw [integral_finset_sum]
    · exact Finset.sum_eq_zero fun idx _ => schwinger_dyson_single_X hJ₀ hJ hJ₀D perm Q₀ α idx w
    · intro idx _
      refine integrable_finset_sum _ fun j _ => ?_
      have hcont : Continuous (fun U₀ =>
          (embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) *
            listWordProd Q₀ ((w.take j.val).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀) *
            ((factorMatrix hJ₀ hJ hJ₀D perm (w.get j) U₀ *
                embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) -
              embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) *
                factorMatrix hJ₀ hJ hJ₀D perm (w.get j) U₀) * Q₀) *
            listWordProd Q₀ ((w.drop (j.val + 1)).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)).trace) := by
        have htake : Continuous (fun U₀ => listWordProd Q₀ ((w.take j.val).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)) := by
          generalize w.take j.val = L
          induction L with
          | nil => exact continuous_const
          | cons f fs ih => simp only [List.map_cons, listWordProd]; exact ((factorMatrix_continuous hJ₀ hJ hJ₀D perm f).mul continuous_const).mul ih
        have hdrop : Continuous (fun U₀ => listWordProd Q₀ ((w.drop (j.val + 1)).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)) := by
          generalize w.drop (j.val + 1) = L
          induction L with
          | nil => exact continuous_const
          | cons f fs ih => simp only [List.map_cons, listWordProd]; exact ((factorMatrix_continuous hJ₀ hJ hJ₀D perm f).mul continuous_const).mul ih
        have hmid : Continuous (fun U₀ => (factorMatrix hJ₀ hJ hJ₀D perm (w.get j) U₀ *
            embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) -
            embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) *
            factorMatrix hJ₀ hJ hJ₀D perm (w.get j) U₀) * Q₀) :=
          (((factorMatrix_continuous hJ₀ hJ hJ₀D perm (w.get j)).mul continuous_const).sub
            (continuous_const.mul (factorMatrix_continuous hJ₀ hJ hJ₀D perm (w.get j)))).mul continuous_const
        exact continuous_finset_sum _ fun i _ =>
          (((continuous_const.mul htake).mul hmid).mul hdrop).matrix_elem i i
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Integrate `schwinger_dyson_block_haar_pointwise`, cancel `(D : ℂ) ≠ 0`, and rearrange!
  let splitTerm (m : Fin rest.length) :
      (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) → ℂ :=
    match rest.get m with
    | WordFactor.old _ => fun _ => 0
    | WordFactor.joint v =>
      if v.1 = α then
        if u = v then
          fun U₀ =>
            wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
            wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old α :: rest.drop (m.val + 1)) U₀ -
            wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
            wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint v :: rest.drop (m.val + 1)) U₀
        else
          fun U₀ =>
            -(wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
              wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint v :: rest.drop (m.val + 1)) U₀)
      else fun _ => 0
  have hsplit_eq (m : Fin rest.length) (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
      (match rest.get m with
        | WordFactor.old _ => (0 : ℂ)
        | WordFactor.joint v =>
          if v.1 = α then
            (if u = v then
              wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
              wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old α :: rest.drop (m.val + 1)) U₀
             else 0) -
            wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
            wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint v :: rest.drop (m.val + 1)) U₀
          else 0) = splitTerm m U₀ := by
    dsimp only [splitTerm]
    cases rest.get m with
    | old _ => rfl
    | joint v =>
      by_cases hv : v.1 = α
      · simp only [hv, ↓reduceIte]
        by_cases huv : u = v <;> simp [huv]
      · simp [hv]
  have hpt' (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
      (∑ idx : SkewBasisIdx (D / J₀), ∑ j : Fin w.length,
        (embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) *
          listWordProd Q₀ ((w.take j.val).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀) *
          ((factorMatrix hJ₀ hJ hJ₀D perm (w.get j) U₀ *
              embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) -
            embedBlockZero hJ₀D α (skewBasis (D / J₀) idx) *
              factorMatrix hJ₀ hJ hJ₀D perm (w.get j) U₀) * Q₀) *
          listWordProd Q₀ ((w.drop (j.val + 1)).map fun f => factorMatrix hJ₀ hJ hJ₀D perm f U₀)).trace) =
      (D : ℂ) * (((D / J₀ : ℕ) : ℂ) * wordTrace hJ₀ hJ hJ₀D perm Q₀ w U₀ -
        (size (FibreOf s u) : ℂ) * wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old α :: rest) U₀ -
        (D : ℂ) * ∑ m : Fin rest.length, splitTerm m U₀) := by
    rw [schwinger_dyson_block_haar_pointwise hD hJ₀ hJ hJ₀D hJD perm Q₀ u rest U₀]
    congr 2; congr 1
    exact Finset.sum_congr rfl fun m _ => hsplit_eq m U₀
  simp_rw [hpt'] at hsum_zero
  rw [integral_const_mul] at hsum_zero
  have hinner_zero := (mul_eq_zero.mp hsum_zero).resolve_left hDne
  have hi_w : Integrable (wordTrace hJ₀ hJ hJ₀D perm Q₀ w) μ :=
    wordTrace_integrable hJ₀ hJ hJ₀D perm Q₀ w
  have hi_old : Integrable (wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old α :: rest)) μ :=
    wordTrace_integrable hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old α :: rest)
  have hi_m (m : Fin rest.length) : Integrable (splitTerm m) μ := by
    dsimp only [splitTerm]
    cases rest.get m with
    | old _ => exact integrable_const 0
    | joint v =>
      by_cases hv : v.1 = α
      · simp only [hv, ↓reduceIte]
        have hi2 := wordTrace_mul_integrable hJ₀ hJ hJ₀D perm Q₀
          (WordFactor.joint u :: rest.take m.val) (WordFactor.joint v :: rest.drop (m.val + 1))
        by_cases huv : u = v
        · rw [if_pos huv]
          have hi1 := wordTrace_mul_integrable hJ₀ hJ hJ₀D perm Q₀
            (WordFactor.joint u :: rest.take m.val) (WordFactor.old α :: rest.drop (m.val + 1))
          exact hi1.sub hi2
        · rw [if_neg huv]
          exact hi2.neg
      · simp only [hv, ↓reduceIte]; exact integrable_const 0
  have hi12 : Integrable (fun U₀ =>
      ((D / J₀ : ℕ) : ℂ) * wordTrace hJ₀ hJ hJ₀D perm Q₀ w U₀ -
      (size (FibreOf s u) : ℂ) * wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old α :: rest) U₀) μ :=
    (hi_w.const_mul _).sub (hi_old.const_mul _)
  have hi3 : Integrable (fun U₀ => (D : ℂ) * ∑ m : Fin rest.length, splitTerm m U₀) μ :=
    (integrable_finset_sum _ fun m _ => hi_m m).const_mul _
  rw [integral_sub hi12 hi3,
    integral_sub (hi_w.const_mul _) (hi_old.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finset_sum _ (fun m _ => hi_m m)] at hinner_zero
  have hsum_push : (∑ m : Fin rest.length, ∫ U₀, splitTerm m U₀ ∂μ) =
      ∑ m : Fin rest.length,
        match rest.get m with
        | WordFactor.old _ => 0
        | WordFactor.joint v =>
          if v.1 = α then
            (if u = v then
              ∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
                    wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old α :: rest.drop (m.val + 1)) U₀ ∂μ
             else 0) -
            (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
                   wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint v :: rest.drop (m.val + 1)) U₀ ∂μ)
          else 0 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [splitTerm]
    cases rest.get m with
    | old _ => simp
    | joint v =>
      by_cases hv : v.1 = α
      · simp only [hv, ↓reduceIte]
        have h2 := wordTrace_mul_integrable hJ₀ hJ hJ₀D perm Q₀
          (WordFactor.joint u :: rest.take m.val) (WordFactor.joint v :: rest.drop (m.val + 1))
        by_cases huv : u = v
        · rw [if_pos huv, if_pos huv]
          have h1 := wordTrace_mul_integrable hJ₀ hJ hJ₀D perm Q₀
            (WordFactor.joint u :: rest.take m.val) (WordFactor.old α :: rest.drop (m.val + 1))
          exact integral_sub h1 h2
        · rw [if_neg huv, if_neg huv, _root_.zero_sub, integral_neg]
      · simp [hv]
  rw [hsum_push] at hinner_zero
  linear_combination hinner_zero

/-! ### Section 3: Parametric amalgamated free-product recursion and universal comparison -/

/-- Number of joint-projection factors in a `WordFactor` list. -/
def jointCount {J₀ J : ℕ} : List (WordFactor J₀ J) → ℕ
  | [] => 0
  | WordFactor.joint _ :: rest => jointCount rest + 1
  | WordFactor.old _ :: rest => jointCount rest

theorem jointCount_le_length {J₀ J : ℕ} : ∀ w : List (WordFactor J₀ J), jointCount w ≤ w.length
  | [] => le_refl 0
  | WordFactor.joint _ :: rest => Nat.succ_le_succ (jointCount_le_length rest)
  | WordFactor.old _ :: rest => (jointCount_le_length rest).trans (Nat.le_succ _)

theorem jointCount_append {J₀ J : ℕ} (L R : List (WordFactor J₀ J)) :
    jointCount (L ++ R) = jointCount L + jointCount R := by
  induction L with
  | nil => simp [jointCount]
  | cons f fs ih =>
    cases f with
    | joint _ => simp [jointCount, ih]; omega
    | old _ => simp [jointCount, ih]

/-- Extract the old coarse label of a `WordFactor`. -/
def WordFactor.oldLabel {J₀ J : ℕ} : WordFactor J₀ J → Fin J₀
  | WordFactor.joint u => u.1
  | WordFactor.old α => α

/-- Find the prefix of old-only factors before the first `WordFactor.joint u`, if any. -/
def splitFirstJoint {J₀ J : ℕ} :
    List (WordFactor J₀ J) → Option (List (Fin J₀) × (Fin J₀ × Fin J) × List (WordFactor J₀ J))
  | [] => Option.none
  | WordFactor.joint u :: rest => Option.some ([], u, rest)
  | WordFactor.old α :: rest =>
      match splitFirstJoint rest with
      | Option.none => Option.none
      | Option.some (pre, u, post) => Option.some (α :: pre, u, post)

theorem splitFirstJoint_none_iff {J₀ J : ℕ} :
    ∀ w : List (WordFactor J₀ J), splitFirstJoint w = Option.none ↔ jointCount w = 0
  | [] => by simp [splitFirstJoint, jointCount]
  | WordFactor.joint u :: rest => by simp [splitFirstJoint, jointCount]
  | WordFactor.old α :: rest => by
      simp only [splitFirstJoint, jointCount]
      cases h : splitFirstJoint rest with
      | none => simp [(splitFirstJoint_none_iff rest).mp h]
      | some val =>
        have hne : jointCount rest ≠ 0 := by
          intro h0; exact absurd ((splitFirstJoint_none_iff rest).mpr h0) (by rw [h]; simp)
        simp [hne]

theorem splitFirstJoint_some {J₀ J : ℕ} :
    ∀ {w : List (WordFactor J₀ J)} {pre : List (Fin J₀)} {u : Fin J₀ × Fin J}
      {post : List (WordFactor J₀ J)},
      splitFirstJoint w = Option.some (pre, u, post) →
      w = pre.map WordFactor.old ++ WordFactor.joint u :: post
  | [], _, _, _, h => by simp [splitFirstJoint] at h
  | WordFactor.joint v :: rest, pre, u, post, h => by
      simp only [splitFirstJoint, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl
  | WordFactor.old α :: rest, pre, u, post, h => by
      simp only [splitFirstJoint] at h
      cases hs : splitFirstJoint rest with
      | none => rw [hs] at h; simp at h
      | some val =>
        rcases val with ⟨pre', u', post'⟩
        rw [hs] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        have ih := splitFirstJoint_some hs
        simp [ih]

theorem jointCount_map_old {J₀ J : ℕ} (pre : List (Fin J₀)) :
    jointCount (pre.map (WordFactor.old (J := J))) = 0 := by
  induction pre with
  | nil => rfl
  | cons α rest ih => simp [jointCount, ih]

/-- Coarse moment table of `Q₀` on old-block words: `D⁻¹ Tr(P_{α_0} Q₀ ⋯ P_{α_{k-1}} Q₀)`. -/
def coarseMoment {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (Q₀ : CMatrix (Fin D) (Fin D))
    (αs : List (Fin J₀)) : ℂ :=
  ((D : ℂ))⁻¹ * (listWordProd Q₀ (αs.map (oldBlockProj hJ₀D))).trace

/-- Parametric amalgamated free-product (geodesic) word mean, defined by well-founded recursion
on `(w.length, jointCount w)` from an arbitrary coarse-moment table `mCoarse`. -/
def geodesicWordMean {J₀ J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (mCoarse : List (Fin J₀) → ℂ) (w : List (WordFactor J₀ J)) : ℂ :=
  match hs : splitFirstJoint w with
  | Option.none => mCoarse (w.map WordFactor.oldLabel)
  | Option.some (pre, u, post) =>
      let rest := post ++ pre.map WordFactor.old
      have hlen_eq : (WordFactor.old u.1 :: rest).length = w.length := by
        have hw := splitFirstJoint_some hs
        rw [hw]; simp [rest]; omega
      have hjc_lt : jointCount (WordFactor.old u.1 :: rest) < jointCount w := by
        have hw := splitFirstJoint_some hs
        rw [hw, jointCount_append, jointCount_map_old, zero_add]
        simp only [jointCount, rest, jointCount_append, jointCount_map_old, add_zero]
        omega
      ((nCell u / (n₀ : ℝ) : ℝ) : ℂ) *
        geodesicWordMean n₀ nCell mCoarse (WordFactor.old u.1 :: rest) +
      (J₀ : ℂ) * ∑ m : Fin rest.length,
        match rest.get m with
        | WordFactor.old _ => 0
        | WordFactor.joint v =>
          if v.1 = u.1 then
            have h1_lt : (WordFactor.joint u :: rest.take m.val).length < w.length := by
              have hm := m.isLt; simp [List.length_take] at *; omega
            have h2_lt : (WordFactor.old u.1 :: rest.drop (m.val + 1)).length < w.length := by
              have hm := m.isLt; simp [List.length_drop] at *; omega
            have h3_lt : (WordFactor.joint v :: rest.drop (m.val + 1)).length < w.length := by
              have hm := m.isLt; simp [List.length_drop] at *; omega
            (if u = v then
              geodesicWordMean n₀ nCell mCoarse (WordFactor.joint u :: rest.take m.val) *
              geodesicWordMean n₀ nCell mCoarse (WordFactor.old u.1 :: rest.drop (m.val + 1))
             else 0) -
            geodesicWordMean n₀ nCell mCoarse (WordFactor.joint u :: rest.take m.val) *
            geodesicWordMean n₀ nCell mCoarse (WordFactor.joint v :: rest.drop (m.val + 1))
          else 0
termination_by (w.length, jointCount w)
decreasing_by
  all_goals first
    | (rw [hlen_eq]; exact Prod.Lex.right _ hjc_lt)
    | exact Prod.Lex.left _ _ h1_lt
    | exact Prod.Lex.left _ _ h2_lt

theorem geodesicWordMean_of_none {J₀ J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (mCoarse : List (Fin J₀) → ℂ) {w : List (WordFactor J₀ J)}
    (h : splitFirstJoint w = Option.none) :
    geodesicWordMean n₀ nCell mCoarse w = mCoarse (w.map WordFactor.oldLabel) := by
  rw [geodesicWordMean]
  split
  · rfl
  · simp_all

theorem geodesicWordMean_of_some {J₀ J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (mCoarse : List (Fin J₀) → ℂ) {w : List (WordFactor J₀ J)}
    {pre : List (Fin J₀)} {u : Fin J₀ × Fin J} {post : List (WordFactor J₀ J)}
    (h : splitFirstJoint w = Option.some (pre, u, post)) :
    let rest := post ++ pre.map WordFactor.old
    geodesicWordMean n₀ nCell mCoarse w =
      ((nCell u / (n₀ : ℝ) : ℝ) : ℂ) *
        geodesicWordMean n₀ nCell mCoarse (WordFactor.old u.1 :: rest) +
      (J₀ : ℂ) * ∑ m : Fin rest.length,
        match rest.get m with
        | WordFactor.old _ => 0
        | WordFactor.joint v =>
          if v.1 = u.1 then
            (if u = v then
              geodesicWordMean n₀ nCell mCoarse (WordFactor.joint u :: rest.take m.val) *
              geodesicWordMean n₀ nCell mCoarse (WordFactor.old u.1 :: rest.drop (m.val + 1))
             else 0) -
            geodesicWordMean n₀ nCell mCoarse (WordFactor.joint u :: rest.take m.val) *
            geodesicWordMean n₀ nCell mCoarse (WordFactor.joint v :: rest.drop (m.val + 1))
          else 0 := by
  intro rest
  rw [geodesicWordMean]
  split
  · simp_all
  · next pre' u' post' hs =>
    rw [h] at hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩
    rfl

/-- Explicit upper bound `geodesicBound J₀ M k` for `‖geodesicWordMean w‖` at word length `k`. -/
def geodesicBound (J₀ : ℕ) (M : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
      M ^ (k + 1) +
      ((k + 1 : ℕ) : ℝ) * (2 * (J₀ : ℝ) *
        ∑ m : Fin k, geodesicBound J₀ M (m.val + 1) * geodesicBound J₀ M (k - m.val))
termination_by k => k
decreasing_by
  · exact Nat.succ_lt_succ m.isLt
  · omega

theorem geodesicBound_nonneg (J₀ : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∀ k : ℕ, 0 ≤ geodesicBound J₀ M k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [geodesicBound]
    | succ k =>
      rw [geodesicBound]
      have hsum : 0 ≤ ∑ m : Fin k, geodesicBound J₀ M (m.val + 1) * geodesicBound J₀ M (k - m.val) :=
        Finset.sum_nonneg fun m _ =>
          mul_nonneg (ih (m.val + 1) (Nat.succ_lt_succ m.isLt)) (ih (k - m.val) (by omega))
      positivity

/-- Stronger `jointCount`-indexed bound `geodesicBoundStep J₀ M k jc` used in the induction. -/
def geodesicBoundStep (J₀ : ℕ) (M : ℝ) (k jc : ℕ) : ℝ :=
  match k with
  | 0 => 1
  | k' + 1 =>
      M ^ (k' + 1) +
      (jc : ℝ) * (2 * (J₀ : ℝ) *
        ∑ m : Fin k', geodesicBound J₀ M (m.val + 1) * geodesicBound J₀ M (k' - m.val))

theorem geodesicBoundStep_le_geodesicBound (J₀ : ℕ) {M : ℝ} (hM : 0 ≤ M) {k jc : ℕ} (hjc : jc ≤ k) :
    geodesicBoundStep J₀ M k jc ≤ geodesicBound J₀ M k := by
  cases k with
  | zero => simp [geodesicBoundStep, geodesicBound]
  | succ k' =>
    rw [geodesicBoundStep, geodesicBound]
    have hsum : 0 ≤ ∑ m : Fin k', geodesicBound J₀ M (m.val + 1) * geodesicBound J₀ M (k' - m.val) :=
      Finset.sum_nonneg fun m _ =>
        mul_nonneg (geodesicBound_nonneg J₀ hM _) (geodesicBound_nonneg J₀ hM _)
    have hmul : (jc : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast hjc
    nlinarith [show (0 : ℝ) ≤ 2 * (J₀ : ℝ) *
      ∑ m : Fin k', geodesicBound J₀ M (m.val + 1) * geodesicBound J₀ M (k' - m.val) by positivity]

theorem geodesicWordMean_norm_le_step {J₀ J : ℕ} {n₀ : ℕ} (hn₀ : 0 < n₀)
    {nCell : Fin J₀ × Fin J → ℝ} (hn_nn : ∀ u, 0 ≤ nCell u) (hn_le : ∀ u, nCell u ≤ n₀)
    {mCoarse : List (Fin J₀) → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ αs : List (Fin J₀), ‖mCoarse αs‖ ≤ M ^ αs.length) :
    ∀ (k jc : ℕ) (w : List (WordFactor J₀ J)),
      w.length = k → jointCount w = jc →
      ‖geodesicWordMean n₀ nCell mCoarse w‖ ≤ geodesicBoundStep J₀ M k jc := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro jc
    induction jc with
    | zero =>
      intro w hlen hjc
      have hnone : splitFirstJoint w = Option.none := (splitFirstJoint_none_iff w).mpr hjc
      rw [geodesicWordMean_of_none n₀ nCell mCoarse hnone]
      have h1 : ‖mCoarse (w.map WordFactor.oldLabel)‖ ≤ M ^ k := by
        simpa [hlen] using hm (w.map WordFactor.oldLabel)
      cases k with
      | zero => simpa [geodesicBoundStep] using h1
      | succ k' => simp [geodesicBoundStep]; exact h1
    | succ jc ihjc =>
      intro w hlen hjc
      cases hs : splitFirstJoint w with
      | none =>
        have h0 := (splitFirstJoint_none_iff w).mp hs
        omega
      | some val =>
        rcases val with ⟨pre, u, post⟩
        rw [geodesicWordMean_of_some n₀ nCell mCoarse hs]
        let rest := post ++ pre.map WordFactor.old
        have hw := splitFirstJoint_some hs
        have hk_pos : ∃ k', k = k' + 1 := by
          have : 0 < w.length := by rw [hw]; simp
          cases k with
          | zero => omega
          | succ k' => exact ⟨k', rfl⟩
        rcases hk_pos with ⟨k', rfl⟩
        have hrest_len : rest.length = k' := by
          have : w.length = rest.length + 1 := by rw [hw]; simp [rest]; omega
          omega
        have hlen_old : (WordFactor.old u.1 :: rest).length = k' + 1 := by simp [hrest_len]
        have hjc_old : jointCount (WordFactor.old u.1 :: rest) = jc := by
          have h1 : jointCount w = jointCount rest + 1 := by
            rw [hw, jointCount_append, jointCount_map_old, zero_add]
            simp only [jointCount, rest, jointCount_append, jointCount_map_old, add_zero]
          have h2 : jointCount (WordFactor.old u.1 :: rest) = jointCount rest := rfl
          omega
        have hratio : ‖((nCell u / (n₀ : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hn_nn u) (Nat.cast_nonneg _))]
          exact (div_le_one (Nat.cast_pos.mpr hn₀)).mpr (hn_le u)
        have hterm1 : ‖((nCell u / (n₀ : ℝ) : ℝ) : ℂ) *
            geodesicWordMean n₀ nCell mCoarse (WordFactor.old u.1 :: rest)‖ ≤
            geodesicBoundStep J₀ M (k' + 1) jc := by
          calc ‖((nCell u / (n₀ : ℝ) : ℝ) : ℂ) *
                geodesicWordMean n₀ nCell mCoarse (WordFactor.old u.1 :: rest)‖
              = ‖((nCell u / (n₀ : ℝ) : ℝ) : ℂ)‖ *
                ‖geodesicWordMean n₀ nCell mCoarse (WordFactor.old u.1 :: rest)‖ := norm_mul _ _
            _ ≤ 1 * geodesicBoundStep J₀ M (k' + 1) jc :=
                mul_le_mul hratio (ihjc _ hlen_old hjc_old) (norm_nonneg _) zero_le_one
            _ = geodesicBoundStep J₀ M (k' + 1) jc := one_mul _
        have hterm2 (m : Fin rest.length) :
            ‖(match rest.get m with
              | WordFactor.old _ => (0 : ℂ)
              | WordFactor.joint v =>
                if v.1 = u.1 then
                  (if u = v then
                    geodesicWordMean n₀ nCell mCoarse (WordFactor.joint u :: rest.take m.val) *
                    geodesicWordMean n₀ nCell mCoarse (WordFactor.old u.1 :: rest.drop (m.val + 1))
                   else 0) -
                  geodesicWordMean n₀ nCell mCoarse (WordFactor.joint u :: rest.take m.val) *
                  geodesicWordMean n₀ nCell mCoarse (WordFactor.joint v :: rest.drop (m.val + 1))
                else 0)‖ ≤
            2 * (geodesicBound J₀ M (m.val + 1) * geodesicBound J₀ M (k' - m.val)) := by
          have hm_lt : m.val < k' := by omega
          have h1len : (WordFactor.joint u :: rest.take m.val).length = m.val + 1 := by
            simp [List.length_take]
          have h2len : (WordFactor.old u.1 :: rest.drop (m.val + 1)).length = k' - m.val := by
            simp [List.length_drop, hrest_len]; omega
          have hb1 : ‖geodesicWordMean n₀ nCell mCoarse (WordFactor.joint u :: rest.take m.val)‖ ≤
              geodesicBound J₀ M (m.val + 1) :=
            (ihk (m.val + 1) (Nat.succ_lt_succ hm_lt) _ _ h1len rfl).trans
              (geodesicBoundStep_le_geodesicBound J₀ hM (by rw [← h1len]; exact jointCount_le_length _))
          have hb2 : ‖geodesicWordMean n₀ nCell mCoarse (WordFactor.old u.1 :: rest.drop (m.val + 1))‖ ≤
              geodesicBound J₀ M (k' - m.val) :=
            (ihk (k' - m.val) (by omega) _ _ h2len rfl).trans
              (geodesicBoundStep_le_geodesicBound J₀ hM (by rw [← h2len]; exact jointCount_le_length _))
          cases rest.get m with
          | old _ =>
            simp only [norm_zero]
            exact mul_nonneg (by norm_num) (mul_nonneg (geodesicBound_nonneg J₀ hM _) (geodesicBound_nonneg J₀ hM _))
          | joint v =>
            by_cases hv : v.1 = u.1
            · simp only [hv, ↓reduceIte]
              have h3len : (WordFactor.joint v :: rest.drop (m.val + 1)).length = k' - m.val := by
                simp [List.length_drop, hrest_len]; omega
              have hb3 : ‖geodesicWordMean n₀ nCell mCoarse (WordFactor.joint v :: rest.drop (m.val + 1))‖ ≤
                  geodesicBound J₀ M (k' - m.val) :=
                (ihk (k' - m.val) (by omega) _ _ h3len rfl).trans
                  (geodesicBoundStep_le_geodesicBound J₀ hM (by rw [← h3len]; exact jointCount_le_length _))
              have hprod2 : ‖geodesicWordMean n₀ nCell mCoarse (WordFactor.joint u :: rest.take m.val) *
                  geodesicWordMean n₀ nCell mCoarse (WordFactor.joint v :: rest.drop (m.val + 1))‖ ≤
                  geodesicBound J₀ M (m.val + 1) * geodesicBound J₀ M (k' - m.val) := by
                rw [norm_mul]
                exact mul_le_mul hb1 hb3 (norm_nonneg _) (geodesicBound_nonneg J₀ hM _)
              have hprod1 : ‖(if u = v then
                  geodesicWordMean n₀ nCell mCoarse (WordFactor.joint u :: rest.take m.val) *
                  geodesicWordMean n₀ nCell mCoarse (WordFactor.old u.1 :: rest.drop (m.val + 1))
                 else 0)‖ ≤ geodesicBound J₀ M (m.val + 1) * geodesicBound J₀ M (k' - m.val) := by
                by_cases huv : u = v
                · rw [if_pos huv, norm_mul]
                  exact mul_le_mul hb1 hb2 (norm_nonneg _) (geodesicBound_nonneg J₀ hM _)
                · rw [if_neg huv, norm_zero]
                  exact mul_nonneg (geodesicBound_nonneg J₀ hM _) (geodesicBound_nonneg J₀ hM _)
              exact (norm_sub_le _ _).trans (by linarith)
            · simp only [hv, ↓reduceIte, norm_zero]
              exact mul_nonneg (by norm_num) (mul_nonneg (geodesicBound_nonneg J₀ hM _) (geodesicBound_nonneg J₀ hM _))
        have hsum_eq : (∑ m : Fin rest.length, 2 * (geodesicBound J₀ M (m.val + 1) * geodesicBound J₀ M (k' - m.val))) =
            2 * ∑ m : Fin k', geodesicBound J₀ M (m.val + 1) * geodesicBound J₀ M (k' - m.val) := by
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_equiv (finCongr hrest_len) (fun _ => by simp) (fun m _ => by simp)
        calc ‖((nCell u / (n₀ : ℝ) : ℝ) : ℂ) * geodesicWordMean n₀ nCell mCoarse (WordFactor.old u.1 :: rest) +
              (J₀ : ℂ) * ∑ m : Fin rest.length, _‖
            ≤ ‖((nCell u / (n₀ : ℝ) : ℝ) : ℂ) * geodesicWordMean n₀ nCell mCoarse (WordFactor.old u.1 :: rest)‖ +
              ‖(J₀ : ℂ) * ∑ m : Fin rest.length, _‖ := norm_add_le _ _
          _ ≤ geodesicBoundStep J₀ M (k' + 1) jc +
              (J₀ : ℝ) * ∑ m : Fin rest.length, 2 * (geodesicBound J₀ M (m.val + 1) * geodesicBound J₀ M (k' - m.val)) := by
              refine add_le_add hterm1 ?_
              rw [norm_mul, Complex.norm_natCast]
              exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => hterm2 m))
                (Nat.cast_nonneg _)
          _ = geodesicBoundStep J₀ M (k' + 1) (jc + 1) := by
              rw [hsum_eq]; simp only [geodesicBoundStep]; push_cast; ring

theorem geodesicWordMean_norm_le {J₀ J : ℕ} {n₀ : ℕ} (hn₀ : 0 < n₀)
    {nCell : Fin J₀ × Fin J → ℝ} (hn_nn : ∀ u, 0 ≤ nCell u) (hn_le : ∀ u, nCell u ≤ n₀)
    {mCoarse : List (Fin J₀) → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ αs : List (Fin J₀), ‖mCoarse αs‖ ≤ M ^ αs.length)
    (w : List (WordFactor J₀ J)) :
    ‖geodesicWordMean n₀ nCell mCoarse w‖ ≤ geodesicBound J₀ M w.length :=
  (geodesicWordMean_norm_le_step hn₀ hn_nn hn_le hM hm w.length (jointCount w) w rfl rfl).trans
    (geodesicBoundStep_le_geodesicBound J₀ hM (jointCount_le_length w))

/-- Explicit numerator `wordErrBound J₀ M k` such that
`‖E[wordTrace w] - geodesicWordMean w‖ ≤ wordErrBound J₀ M w.length / n₀²` for EVERY word `w`. -/
def wordErrBound (J₀ : ℕ) (M : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      ((k + 1 : ℕ) : ℝ) * ∑ m : Fin k, 2 *
        (384 * ((m.val + 1 : ℕ) : ℝ) * ((k - m.val : ℕ) : ℝ) * M ^ (k + 1) +
         (J₀ : ℝ) * M ^ (k - m.val) * wordErrBound J₀ M (m.val + 1) +
         (J₀ : ℝ) * geodesicBound J₀ M (m.val + 1) * wordErrBound J₀ M (k - m.val))
termination_by k => k
decreasing_by
  · exact Nat.succ_lt_succ m.isLt
  · omega

theorem wordErrBound_nonneg (J₀ : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∀ k : ℕ, 0 ≤ wordErrBound J₀ M k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [wordErrBound]
    | succ k =>
      rw [wordErrBound]
      have hsum : 0 ≤ ∑ m : Fin k, 2 *
          (384 * ((m.val + 1 : ℕ) : ℝ) * ((k - m.val : ℕ) : ℝ) * M ^ (k + 1) +
           (J₀ : ℝ) * M ^ (k - m.val) * wordErrBound J₀ M (m.val + 1) +
           (J₀ : ℝ) * geodesicBound J₀ M (m.val + 1) * wordErrBound J₀ M (k - m.val)) :=
        Finset.sum_nonneg fun m _ => by
          have h1 := ih (m.val + 1) (Nat.succ_lt_succ m.isLt)
          have h2 := ih (k - m.val) (by omega)
          have hb := geodesicBound_nonneg J₀ hM (m.val + 1)
          positivity
      positivity

def wordErrBoundStep (J₀ : ℕ) (M : ℝ) (k jc : ℕ) : ℝ :=
  match k with
  | 0 => 0
  | k' + 1 =>
      (jc : ℝ) * ∑ m : Fin k', 2 *
        (384 * ((m.val + 1 : ℕ) : ℝ) * ((k' - m.val : ℕ) : ℝ) * M ^ (k' + 1) +
         (J₀ : ℝ) * M ^ (k' - m.val) * wordErrBound J₀ M (m.val + 1) +
         (J₀ : ℝ) * geodesicBound J₀ M (m.val + 1) * wordErrBound J₀ M (k' - m.val))

theorem wordErrBoundStep_le (J₀ : ℕ) {M : ℝ} (hM : 0 ≤ M) {k jc : ℕ} (hjc : jc ≤ k) :
    wordErrBoundStep J₀ M k jc ≤ wordErrBound J₀ M k := by
  cases k with
  | zero => simp [wordErrBoundStep, wordErrBound]
  | succ k' =>
    rw [wordErrBoundStep, wordErrBound]
    have hsum : 0 ≤ ∑ m : Fin k', 2 *
        (384 * ((m.val + 1 : ℕ) : ℝ) * ((k' - m.val : ℕ) : ℝ) * M ^ (k' + 1) +
         (J₀ : ℝ) * M ^ (k' - m.val) * wordErrBound J₀ M (m.val + 1) +
         (J₀ : ℝ) * geodesicBound J₀ M (m.val + 1) * wordErrBound J₀ M (k' - m.val)) :=
      Finset.sum_nonneg fun m _ => by
        have h1 := wordErrBound_nonneg J₀ hM (m.val + 1)
        have h2 := wordErrBound_nonneg J₀ hM (k' - m.val)
        have hb := geodesicBound_nonneg J₀ hM (m.val + 1)
        positivity
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjc) hsum

theorem coarseMoment_norm_le {D J₀ : ℕ} (hD : 0 < D) (hJ₀D : J₀ ∣ D)
    {Q₀ : CMatrix (Fin D) (Fin D)} {M : ℝ} (hM : 0 ≤ M) (hQ : ‖Q₀‖ ≤ M)
    (αs : List (Fin J₀)) : ‖coarseMoment hJ₀D Q₀ αs‖ ≤ M ^ αs.length := by
  unfold coarseMoment
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have htr := norm_trace_le_card_mul_opNorm (listWordProd Q₀ (αs.map (oldBlockProj hJ₀D)))
  rw [Fintype.card_fin] at htr
  have hop := listWordProd_opNorm_le hM hQ (αs.map (oldBlockProj hJ₀D))
    (fun B hB => by rcases List.mem_map.mp hB with ⟨α, _, rfl⟩; exact oldBlockProj_opNorm_le hJ₀D α)
  rw [List.length_map] at hop
  calc (D : ℝ)⁻¹ * ‖(listWordProd Q₀ (αs.map (oldBlockProj hJ₀D))).trace‖
      ≤ (D : ℝ)⁻¹ * ((D : ℝ) * ‖listWordProd Q₀ (αs.map (oldBlockProj hJ₀D))‖) :=
        mul_le_mul_of_nonneg_left htr (by positivity)
    _ = ‖listWordProd Q₀ (αs.map (oldBlockProj hJ₀D))‖ := by field_simp [hDpos.ne']
    _ ≤ M ^ αs.length := hop

theorem size_fibreOf_le_n0 {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D) (hJD : J ∣ D)
    (perm : Equiv.Perm (Fin D)) (u : Fin J₀ × Fin J) :
    size (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) ≤ ((D / J₀ : ℕ) : ℝ) := by
  have hinj : Function.Injective (fun p : FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u =>
      ((coarseEquiv hJ₀D).symm (perm.symm p.val)).2) :=
    fun _ _ h => coarseEquiv_symm_snd_inj_on_fibre' hJ₀ hJ hJ₀D hJD perm u h
  have hcard : Fintype.card (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) ≤ D / J₀ := by
    simpa using Fintype.card_le_of_injective _ hinj
  change (Fintype.card (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) : ℝ) ≤ ((D / J₀ : ℕ) : ℝ)
  exact_mod_cast hcard

/-- Universal conditional trace-word comparison theorem for ALL word lengths `k ≥ 1` (covering
degrees 4, 6, and 12 simultaneously): the conditional expectation of `wordTrace w` under the
literal product-Haar law matches the amalgamated free-product recursion `geodesicWordMean w`
up to `wordErrBound J₀ M w.length / (D / J₀)²`. -/
theorem wordTrace_mean_sub_geodesic_le_step (published : MeckesMeckesCor17) {D J₀ J : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (hn₀ : 0 < D / J₀) (hJ₀D : J₀ ∣ D) (hJD : J ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)} {M : ℝ} (hM : 0 < M) (hQ : ‖Q₀‖ ≤ M) :
    ∀ (k jc : ℕ) (w : List (WordFactor J₀ J)),
      w.length = k → jointCount w = jc →
      ‖(∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ w U₀ ∂coarseHaarMeasure D J₀) -
        geodesicWordMean (D / J₀) (fun u => size (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u))
          (coarseMoment hJ₀D Q₀) w‖ ≤
      wordErrBoundStep J₀ M k jc / ((D / J₀ : ℕ) : ℝ) ^ 2 := by
  let μ := coarseHaarMeasure D J₀
  let s := jointSlot D J₀ J hJ₀ hJ perm
  let nCell : Fin J₀ × Fin J → ℝ := fun u => size (FibreOf s u)
  have hn_nn : ∀ u, 0 ≤ nCell u := fun u => Nat.cast_nonneg _
  have hn_le : ∀ u, nCell u ≤ (D / J₀ : ℕ) := fun u => size_fibreOf_le_n0 hJ₀ hJ hJ₀D hJD perm u
  have hn₀_pos : (0 : ℝ) < (D / J₀ : ℕ) := Nat.cast_pos.mpr hn₀
  have hD_eq : ((D : ℂ)) / ((D / J₀ : ℕ) : ℂ) = (J₀ : ℂ) := by
    have hmul : (D / J₀) * J₀ = D := Nat.div_mul_cancel hJ₀D
    have hne : ((D / J₀ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn₀)
    rw [div_eq_iff hne]
    exact_mod_cast hmul.symm.trans (mul_comm (D / J₀) J₀)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro jc
    induction jc with
    | zero =>
      intro w hlen hjc
      have hnone : splitFirstJoint w = Option.none := (splitFirstJoint_none_iff w).mpr hjc
      rw [geodesicWordMean_of_none (D / J₀) _ (coarseMoment hJ₀D Q₀) hnone]
      -- When `jointCount w = 0`, every factor is `WordFactor.old`, so `wordTrace w U₀ = coarseMoment (w.map oldLabel)`!
      have hconst (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
          wordTrace hJ₀ hJ hJ₀D perm Q₀ w U₀ = coarseMoment hJ₀D Q₀ (w.map WordFactor.oldLabel) := by
        unfold wordTrace coarseMoment
        congr 3
        clear hlen hnone
        induction w with
        | nil => rfl
        | cons f fs ih =>
          cases f with
          | joint u => simp [jointCount] at hjc
          | old α =>
            simp only [jointCount] at hjc
            simp only [List.map_cons, factorMatrix, WordFactor.oldLabel]
            congr 1; exact ih hjc
      have hint_eq : (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ w U₀ ∂μ) =
          coarseMoment hJ₀D Q₀ (w.map WordFactor.oldLabel) := by
        simp_rw [hconst, integral_const]
        simp [Measure.real, measure_univ]
      rw [hint_eq, _root_.sub_self, norm_zero]
      cases k with
      | zero => simp [wordErrBoundStep]
      | succ k' => simp [wordErrBoundStep]
    | succ jc ihjc =>
      intro w hlen hjc
      cases hs : splitFirstJoint w with
      | none =>
        have h0 := (splitFirstJoint_none_iff w).mp hs
        omega
      | some val =>
        rcases val with ⟨pre, u, post⟩
        rw [geodesicWordMean_of_some (D / J₀) _ (coarseMoment hJ₀D Q₀) hs]
        let rest := post ++ pre.map WordFactor.old
        have hw := splitFirstJoint_some hs
        have hk_pos : ∃ k', k = k' + 1 := by
          have : 0 < w.length := by rw [hw]; simp
          cases k with
          | zero => omega
          | succ k' => exact ⟨k', rfl⟩
        rcases hk_pos with ⟨k', rfl⟩
        have hrest_len : rest.length = k' := by
          have : w.length = rest.length + 1 := by rw [hw]; simp [rest]; omega
          omega
        -- Rotate `w = pre.map old ++ joint u :: post` to `joint u :: rest` without changing `wordTrace`!
        have hrot (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
            wordTrace hJ₀ hJ hJ₀D perm Q₀ w U₀ =
              wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest) U₀ := by
          rw [hw, wordTrace_append_comm]
          rfl
        simp_rw [hrot]
        -- Apply `schwinger_dyson_block_haar` and divide by `n₀`!
        have hsd := schwinger_dyson_block_haar hD hJ₀ hJ hJ₀D hJD perm Q₀ u rest
        have hn₀C : ((D / J₀ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn₀)
        have hsd_div : (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest) U₀ ∂μ) =
            ((nCell u / ((D / J₀ : ℕ) : ℝ) : ℝ) : ℂ) *
              (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old u.1 :: rest) U₀ ∂μ) +
            (J₀ : ℂ) * ∑ m : Fin rest.length,
              match rest.get m with
              | WordFactor.old _ => 0
              | WordFactor.joint v =>
                if v.1 = u.1 then
                  (if u = v then
                    ∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
                          wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old u.1 :: rest.drop (m.val + 1)) U₀ ∂μ
                   else 0) -
                  (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
                         wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint v :: rest.drop (m.val + 1)) U₀ ∂μ)
                else 0 := by
          apply mul_left_cancel₀ hn₀C
          rw [hsd, mul_add]
          congr 1
          · rw [← mul_assoc]; congr 1; dsimp only [nCell]; push_cast; field_simp [hn₀C]; rfl
          · rw [← mul_assoc]; congr 1; rw [← hD_eq]; field_simp [hn₀C]
        rw [hsd_div]
        -- Group the difference into first term + sum over `m : Fin rest.length`
        have hsub_eq :
            (((nCell u / ((D / J₀ : ℕ) : ℝ) : ℝ) : ℂ) *
              (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old u.1 :: rest) U₀ ∂μ) +
            (J₀ : ℂ) * ∑ m : Fin rest.length,
              (match rest.get m with
              | WordFactor.old _ => 0
              | WordFactor.joint v =>
                if v.1 = u.1 then
                  (if u = v then
                    ∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
                          wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old u.1 :: rest.drop (m.val + 1)) U₀ ∂μ
                   else 0) -
                  (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
                         wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint v :: rest.drop (m.val + 1)) U₀ ∂μ)
                else 0)) -
            (((nCell u / ((D / J₀ : ℕ) : ℝ) : ℝ) : ℂ) *
              geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.old u.1 :: rest) +
            (J₀ : ℂ) * ∑ m : Fin rest.length,
              (match rest.get m with
              | WordFactor.old _ => 0
              | WordFactor.joint v =>
                if v.1 = u.1 then
                  (if u = v then
                    geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint u :: rest.take m.val) *
                    geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.old u.1 :: rest.drop (m.val + 1))
                   else 0) -
                  geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint u :: rest.take m.val) *
                  geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint v :: rest.drop (m.val + 1))
                else 0)) =
            ((nCell u / ((D / J₀ : ℕ) : ℝ) : ℝ) : ℂ) *
              ((∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old u.1 :: rest) U₀ ∂μ) -
               geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.old u.1 :: rest)) +
            ∑ m : Fin rest.length, (J₀ : ℂ) *
              ((match rest.get m with
              | WordFactor.old _ => 0
              | WordFactor.joint v =>
                if v.1 = u.1 then
                  (if u = v then
                    ∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
                          wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old u.1 :: rest.drop (m.val + 1)) U₀ ∂μ
                   else 0) -
                  (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
                         wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint v :: rest.drop (m.val + 1)) U₀ ∂μ)
                else 0) -
               (match rest.get m with
              | WordFactor.old _ => 0
              | WordFactor.joint v =>
                if v.1 = u.1 then
                  (if u = v then
                    geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint u :: rest.take m.val) *
                    geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.old u.1 :: rest.drop (m.val + 1))
                   else 0) -
                  geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint u :: rest.take m.val) *
                  geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint v :: rest.drop (m.val + 1))
                else 0)) := by
          set fSum := fun m : Fin rest.length =>
            match rest.get m with
            | WordFactor.old _ => (0 : ℂ)
            | WordFactor.joint v =>
              if v.1 = u.1 then
                (if u = v then
                  ∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
                        wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old u.1 :: rest.drop (m.val + 1)) U₀ ∂μ
                 else 0) -
                (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
                       wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint v :: rest.drop (m.val + 1)) U₀ ∂μ)
              else 0
          set gSum := fun m : Fin rest.length =>
            match rest.get m with
            | WordFactor.old _ => (0 : ℂ)
            | WordFactor.joint v =>
              if v.1 = u.1 then
                (if u = v then
                  geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint u :: rest.take m.val) *
                  geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.old u.1 :: rest.drop (m.val + 1))
                 else 0) -
                geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint u :: rest.take m.val) *
                geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint v :: rest.drop (m.val + 1))
              else 0
          have hfg : (J₀ : ℂ) * ∑ m, fSum m - (J₀ : ℂ) * ∑ m, gSum m =
              ∑ m, (J₀ : ℂ) * (fSum m - gSum m) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun m _ => (mul_sub _ _ _).symm
          linear_combination hfg
        rw [hsub_eq]
        -- Helper to bound `‖J₀ * (E[W₁ W₂] - g₁ g₂)‖` for any two subwords `w₁, w₂` with `len₁ + len₂ = k' + 1`
        have hpair_err (w₁ w₂ : List (WordFactor J₀ J)) (hl1 : 1 ≤ w₁.length) (hl2 : 1 ≤ w₂.length)
            (hsum_l : w₁.length + w₂.length = k' + 1) :
            ‖(J₀ : ℂ) * ((∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ w₁ U₀ * wordTrace hJ₀ hJ hJ₀D perm Q₀ w₂ U₀ ∂μ) -
              geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) w₁ *
              geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) w₂)‖ ≤
            (384 * (w₁.length : ℝ) * (w₂.length : ℝ) * M ^ (k' + 1) +
             (J₀ : ℝ) * M ^ w₂.length * wordErrBound J₀ M w₁.length +
             (J₀ : ℝ) * geodesicBound J₀ M w₁.length * wordErrBound J₀ M w₂.length) /
              ((D / J₀ : ℕ) : ℝ) ^ 2 := by
          let E1 := ∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ w₁ U₀ ∂μ
          let E2 := ∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ w₂ U₀ ∂μ
          let g1 := geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) w₁
          let g2 := geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) w₂
          have hdecomp : (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ w₁ U₀ * wordTrace hJ₀ hJ hJ₀D perm Q₀ w₂ U₀ ∂μ) - g1 * g2 =
              ((∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ w₁ U₀ * wordTrace hJ₀ hJ hJ₀D perm Q₀ w₂ U₀ ∂μ) - E1 * E2) +
              (E1 - g1) * E2 + g1 * (E2 - g2) := by ring
          rw [hdecomp, mul_add, mul_add]
          have hcov : ‖(J₀ : ℂ) * ((∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ w₁ U₀ *
                wordTrace hJ₀ hJ hJ₀D perm Q₀ w₂ U₀ ∂μ) - E1 * E2)‖ ≤
              384 * (w₁.length : ℝ) * (w₂.length : ℝ) * M ^ (k' + 1) / ((D / J₀ : ℕ) : ℝ) ^ 2 := by
            rw [norm_mul, Complex.norm_natCast]
            have hc := wordTrace_cov_le published hD hJ₀ hJ hn₀ hJ₀D perm hM hQ w₁ w₂ hl1 hl2
            rw [hsum_l] at hc
            have hD_mul : (D : ℝ) = ((D / J₀ : ℕ) : ℝ) * (J₀ : ℝ) := by
              exact_mod_cast (Nat.div_mul_cancel hJ₀D).symm
            calc (J₀ : ℝ) * ‖(∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ w₁ U₀ *
                    wordTrace hJ₀ hJ hJ₀D perm Q₀ w₂ U₀ ∂μ) - E1 * E2‖
                ≤ (J₀ : ℝ) * (384 * (w₁.length : ℝ) * (w₂.length : ℝ) * M ^ (k' + 1) /
                    ((D : ℝ) * ((D / J₀ : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
              _ = 384 * (w₁.length : ℝ) * (w₂.length : ℝ) * M ^ (k' + 1) / ((D / J₀ : ℕ) : ℝ) ^ 2 := by
                  rw [hD_mul]; have hJ₀pos : (0 : ℝ) < J₀ := Nat.cast_pos.mpr hJ₀
                  field_simp [hn₀_pos.ne', hJ₀pos.ne']
          have hE2_le : ‖E2‖ ≤ M ^ w₂.length := by
            calc ‖E2‖ ≤ ∫ U₀, ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ w₂ U₀‖ ∂μ := norm_integral_le_integral_norm _
              _ ≤ ∫ _U₀, M ^ w₂.length ∂μ :=
                  integral_mono ((wordTrace_continuous hJ₀ hJ hJ₀D perm Q₀ w₂).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)).norm (integrable_const _)
                    (fun U₀ => wordTrace_norm_le hD hJ₀ hJ hJ₀D perm hM.le hQ w₂ U₀)
              _ = M ^ w₂.length := by rw [integral_const]; simp [Measure.real, measure_univ]
          have hg1_le : ‖g1‖ ≤ geodesicBound J₀ M w₁.length :=
            geodesicWordMean_norm_le hn₀ hn_nn hn_le hM.le (coarseMoment_norm_le hD hJ₀D hM.le hQ) w₁
          have herr1 : ‖E1 - g1‖ ≤ wordErrBound J₀ M w₁.length / ((D / J₀ : ℕ) : ℝ) ^ 2 :=
            (ihk w₁.length (by omega) _ w₁ rfl rfl).trans
              (div_le_div_of_nonneg_right (wordErrBoundStep_le J₀ hM.le (jointCount_le_length w₁)) (sq_nonneg _))
          have herr2 : ‖E2 - g2‖ ≤ wordErrBound J₀ M w₂.length / ((D / J₀ : ℕ) : ℝ) ^ 2 :=
            (ihk w₂.length (by omega) _ w₂ rfl rfl).trans
              (div_le_div_of_nonneg_right (wordErrBoundStep_le J₀ hM.le (jointCount_le_length w₂)) (sq_nonneg _))
          have ht2 : ‖(J₀ : ℂ) * ((E1 - g1) * E2)‖ ≤
              (J₀ : ℝ) * M ^ w₂.length * wordErrBound J₀ M w₁.length / ((D / J₀ : ℕ) : ℝ) ^ 2 := by
            rw [norm_mul, norm_mul, Complex.norm_natCast]
            calc (J₀ : ℝ) * (‖E1 - g1‖ * ‖E2‖)
                ≤ (J₀ : ℝ) * ((wordErrBound J₀ M w₁.length / ((D / J₀ : ℕ) : ℝ) ^ 2) * M ^ w₂.length) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul herr1 hE2_le (norm_nonneg _)
                    (div_nonneg (wordErrBound_nonneg J₀ hM.le _) (sq_nonneg _))) (Nat.cast_nonneg _)
              _ = (J₀ : ℝ) * M ^ w₂.length * wordErrBound J₀ M w₁.length / ((D / J₀ : ℕ) : ℝ) ^ 2 := by ring
          have ht3 : ‖(J₀ : ℂ) * (g1 * (E2 - g2))‖ ≤
              (J₀ : ℝ) * geodesicBound J₀ M w₁.length * wordErrBound J₀ M w₂.length / ((D / J₀ : ℕ) : ℝ) ^ 2 := by
            rw [norm_mul, norm_mul, Complex.norm_natCast]
            calc (J₀ : ℝ) * (‖g1‖ * ‖E2 - g2‖)
                ≤ (J₀ : ℝ) * (geodesicBound J₀ M w₁.length *
                    (wordErrBound J₀ M w₂.length / ((D / J₀ : ℕ) : ℝ) ^ 2)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul hg1_le herr2 (norm_nonneg _)
                    (geodesicBound_nonneg J₀ hM.le _)) (Nat.cast_nonneg _)
              _ = (J₀ : ℝ) * geodesicBound J₀ M w₁.length * wordErrBound J₀ M w₂.length / ((D / J₀ : ℕ) : ℝ) ^ 2 := by ring
          calc ‖(J₀ : ℂ) * ((∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ w₁ U₀ * wordTrace hJ₀ hJ hJ₀D perm Q₀ w₂ U₀ ∂μ) - E1 * E2) +
                (J₀ : ℂ) * ((E1 - g1) * E2) + (J₀ : ℂ) * (g1 * (E2 - g2))‖
              ≤ ‖(J₀ : ℂ) * ((∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ w₁ U₀ * wordTrace hJ₀ hJ hJ₀D perm Q₀ w₂ U₀ ∂μ) - E1 * E2) +
                (J₀ : ℂ) * ((E1 - g1) * E2)‖ + ‖(J₀ : ℂ) * (g1 * (E2 - g2))‖ := norm_add_le _ _
            _ ≤ ‖(J₀ : ℂ) * ((∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ w₁ U₀ * wordTrace hJ₀ hJ hJ₀D perm Q₀ w₂ U₀ ∂μ) - E1 * E2)‖ +
                ‖(J₀ : ℂ) * ((E1 - g1) * E2)‖ + ‖(J₀ : ℂ) * (g1 * (E2 - g2))‖ := add_le_add (norm_add_le _ _) le_rfl
            _ ≤ _ := by rw [add_div, add_div]; linarith
        -- Bound first term by `ihjc` and each split term `m` by `2 * hpair_err`
        have hlen_old : (WordFactor.old u.1 :: rest).length = k' + 1 := by simp [hrest_len]
        have hjc_old : jointCount (WordFactor.old u.1 :: rest) = jc := by
          have h1 : jointCount w = jointCount rest + 1 := by
            rw [hw, jointCount_append, jointCount_map_old, zero_add]
            simp only [jointCount, rest, jointCount_append, jointCount_map_old, add_zero]
          have h2 : jointCount (WordFactor.old u.1 :: rest) = jointCount rest := rfl
          omega
        have hratio : ‖((nCell u / ((D / J₀ : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hn_nn u) (Nat.cast_nonneg _))]
          exact (div_le_one hn₀_pos).mpr (hn_le u)
        have hfirst : ‖((nCell u / ((D / J₀ : ℕ) : ℝ) : ℝ) : ℂ) *
            ((∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old u.1 :: rest) U₀ ∂μ) -
              geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.old u.1 :: rest))‖ ≤
            wordErrBoundStep J₀ M (k' + 1) jc / ((D / J₀ : ℕ) : ℝ) ^ 2 := by
          rw [norm_mul]
          calc ‖((nCell u / ((D / J₀ : ℕ) : ℝ) : ℝ) : ℂ)‖ * _
              ≤ 1 * (wordErrBoundStep J₀ M (k' + 1) jc / ((D / J₀ : ℕ) : ℝ) ^ 2) :=
                mul_le_mul hratio (ihjc _ hlen_old hjc_old) (norm_nonneg _) zero_le_one
            _ = wordErrBoundStep J₀ M (k' + 1) jc / ((D / J₀ : ℕ) : ℝ) ^ 2 := one_mul _
        have hsplit (m : Fin rest.length) :
            ‖(J₀ : ℂ) *
              ((match rest.get m with
              | WordFactor.old _ => 0
              | WordFactor.joint v =>
                if v.1 = u.1 then
                  (if u = v then
                    ∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
                          wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old u.1 :: rest.drop (m.val + 1)) U₀ ∂μ
                   else 0) -
                  (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
                         wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint v :: rest.drop (m.val + 1)) U₀ ∂μ)
                else 0) -
               (match rest.get m with
              | WordFactor.old _ => 0
              | WordFactor.joint v =>
                if v.1 = u.1 then
                  (if u = v then
                    geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint u :: rest.take m.val) *
                    geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.old u.1 :: rest.drop (m.val + 1))
                   else 0) -
                  geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint u :: rest.take m.val) *
                  geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint v :: rest.drop (m.val + 1))
                else 0))‖ ≤
            2 * (384 * ((m.val + 1 : ℕ) : ℝ) * ((k' - m.val : ℕ) : ℝ) * M ^ (k' + 1) +
                 (J₀ : ℝ) * M ^ (k' - m.val) * wordErrBound J₀ M (m.val + 1) +
                 (J₀ : ℝ) * geodesicBound J₀ M (m.val + 1) * wordErrBound J₀ M (k' - m.val)) /
              ((D / J₀ : ℕ) : ℝ) ^ 2 := by
          have hm_lt : m.val < k' := by omega
          have h1len : (WordFactor.joint u :: rest.take m.val).length = m.val + 1 := by
            simp [List.length_take]
          have h2len : (WordFactor.old u.1 :: rest.drop (m.val + 1)).length = k' - m.val := by
            simp [List.length_drop, hrest_len]; omega
          have hrhs_nn : 0 ≤ (384 * ((m.val + 1 : ℕ) : ℝ) * ((k' - m.val : ℕ) : ℝ) * M ^ (k' + 1) +
                 (J₀ : ℝ) * M ^ (k' - m.val) * wordErrBound J₀ M (m.val + 1) +
                 (J₀ : ℝ) * geodesicBound J₀ M (m.val + 1) * wordErrBound J₀ M (k' - m.val)) /
              ((D / J₀ : ℕ) : ℝ) ^ 2 := by
            have h1 := wordErrBound_nonneg J₀ hM.le (m.val + 1)
            have h2 := wordErrBound_nonneg J₀ hM.le (k' - m.val)
            have hb := geodesicBound_nonneg J₀ hM.le (m.val + 1)
            positivity
          cases rest.get m with
          | old _ => simp only [_root_.sub_self, mul_zero, norm_zero]; rw [mul_div_assoc]; linarith
          | joint v =>
            by_cases hv : v.1 = u.1
            · simp only [hv, ↓reduceIte]
              have h3len : (WordFactor.joint v :: rest.drop (m.val + 1)).length = k' - m.val := by
                simp [List.length_drop, hrest_len]; omega
              have hp2 := hpair_err (WordFactor.joint u :: rest.take m.val)
                (WordFactor.joint v :: rest.drop (m.val + 1)) (by omega) (by omega) (by omega)
              rw [h1len, h3len] at hp2
              by_cases huv : u = v
              · rw [if_pos huv, if_pos huv]
                have hp1 := hpair_err (WordFactor.joint u :: rest.take m.val)
                  (WordFactor.old u.1 :: rest.drop (m.val + 1)) (by omega) (by omega) (by omega)
                rw [h1len, h2len] at hp1
                have hrew : (J₀ : ℂ) * (((∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
                      wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old u.1 :: rest.drop (m.val + 1)) U₀ ∂μ) -
                    (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
                      wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint v :: rest.drop (m.val + 1)) U₀ ∂μ)) -
                    (geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint u :: rest.take m.val) *
                     geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.old u.1 :: rest.drop (m.val + 1)) -
                     geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint u :: rest.take m.val) *
                     geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint v :: rest.drop (m.val + 1)))) =
                    (J₀ : ℂ) * ((∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
                      wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.old u.1 :: rest.drop (m.val + 1)) U₀ ∂μ) -
                    geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint u :: rest.take m.val) *
                    geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.old u.1 :: rest.drop (m.val + 1))) -
                    (J₀ : ℂ) * ((∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
                      wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint v :: rest.drop (m.val + 1)) U₀ ∂μ) -
                    geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint u :: rest.take m.val) *
                    geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint v :: rest.drop (m.val + 1))) := by
                  ring
                rw [hrew]
                exact (norm_sub_le _ _).trans (by rw [mul_div_assoc]; linarith)
              · rw [if_neg huv, if_neg huv, _root_.zero_sub, _root_.zero_sub]
                have hrew : (J₀ : ℂ) * (-(∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
                      wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint v :: rest.drop (m.val + 1)) U₀ ∂μ) -
                    -(geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint u :: rest.take m.val) *
                      geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint v :: rest.drop (m.val + 1)))) =
                    -((J₀ : ℂ) * ((∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint u :: rest.take m.val) U₀ *
                      wordTrace hJ₀ hJ hJ₀D perm Q₀ (WordFactor.joint v :: rest.drop (m.val + 1)) U₀ ∂μ) -
                    geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint u :: rest.take m.val) *
                    geodesicWordMean (D / J₀) nCell (coarseMoment hJ₀D Q₀) (WordFactor.joint v :: rest.drop (m.val + 1)))) := by
                  ring
                rw [hrew, norm_neg, mul_div_assoc]; linarith
            · simp only [hv, ↓reduceIte, _root_.sub_self, mul_zero, norm_zero]; rw [mul_div_assoc]; linarith
        have hsum_eq : (∑ m : Fin rest.length,
            2 * (384 * ((m.val + 1 : ℕ) : ℝ) * ((k' - m.val : ℕ) : ℝ) * M ^ (k' + 1) +
                 (J₀ : ℝ) * M ^ (k' - m.val) * wordErrBound J₀ M (m.val + 1) +
                 (J₀ : ℝ) * geodesicBound J₀ M (m.val + 1) * wordErrBound J₀ M (k' - m.val)) /
              ((D / J₀ : ℕ) : ℝ) ^ 2) =
            (∑ m : Fin k',
            2 * (384 * ((m.val + 1 : ℕ) : ℝ) * ((k' - m.val : ℕ) : ℝ) * M ^ (k' + 1) +
                 (J₀ : ℝ) * M ^ (k' - m.val) * wordErrBound J₀ M (m.val + 1) +
                 (J₀ : ℝ) * geodesicBound J₀ M (m.val + 1) * wordErrBound J₀ M (k' - m.val))) /
              ((D / J₀ : ℕ) : ℝ) ^ 2 := by
          rw [← Finset.sum_div]
          congr 1
          exact Finset.sum_equiv (finCongr hrest_len) (fun _ => by simp) (fun m _ => by simp)
        calc ‖_ + ∑ m : Fin rest.length, _‖
            ≤ ‖((nCell u / ((D / J₀ : ℕ) : ℝ) : ℝ) : ℂ) * _‖ + ‖∑ m : Fin rest.length, _‖ := norm_add_le _ _
          _ ≤ wordErrBoundStep J₀ M (k' + 1) jc / ((D / J₀ : ℕ) : ℝ) ^ 2 +
              (∑ m : Fin k', 2 * (384 * ((m.val + 1 : ℕ) : ℝ) * ((k' - m.val : ℕ) : ℝ) * M ^ (k' + 1) +
                (J₀ : ℝ) * M ^ (k' - m.val) * wordErrBound J₀ M (m.val + 1) +
                (J₀ : ℝ) * geodesicBound J₀ M (m.val + 1) * wordErrBound J₀ M (k' - m.val))) /
                ((D / J₀ : ℕ) : ℝ) ^ 2 :=
              add_le_add hfirst (((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => hsplit m)).trans_eq hsum_eq)
          _ = wordErrBoundStep J₀ M (k' + 1) (jc + 1) / ((D / J₀ : ℕ) : ℝ) ^ 2 := by
              simp only [wordErrBoundStep]; rw [← add_div]; congr 1; push_cast; ring

/-- Clean universal comparison theorem for any word `w` of arbitrary degree `k = w.length`. -/
theorem wordTrace_mean_sub_geodesic_le (published : MeckesMeckesCor17) {D J₀ J : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (hn₀ : 0 < D / J₀) (hJ₀D : J₀ ∣ D) (hJD : J ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)} {M : ℝ} (hM : 0 < M) (hQ : ‖Q₀‖ ≤ M)
    (w : List (WordFactor J₀ J)) :
    ‖(∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ w U₀ ∂coarseHaarMeasure D J₀) -
      geodesicWordMean (D / J₀) (fun u => size (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u))
        (coarseMoment hJ₀D Q₀) w‖ ≤
      wordErrBound J₀ M w.length / ((D / J₀ : ℕ) : ℝ) ^ 2 :=
  (wordTrace_mean_sub_geodesic_le_step published hD hJ₀ hJ hn₀ hJ₀D hJD perm hM hQ
    w.length (jointCount w) w rfl rfl).trans
    (div_le_div_of_nonneg_right (wordErrBoundStep_le J₀ hM.le (jointCount_le_length w)) (sq_nonneg _))

/-- Stability multiplier `geodesicStabBound J₀ M k` bounding the Lipschitz sensitivity of
`geodesicWordMean` to perturbations of the coarse-moment table `mCoarse` through degree `k`. -/
def geodesicStabBound (J₀ : ℕ) (M : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
      1 + ((k + 1 : ℕ) : ℝ) * (2 * (J₀ : ℝ) * ∑ m : Fin k,
        (geodesicBound J₀ M (k - m.val) * geodesicStabBound J₀ M (m.val + 1) +
         geodesicBound J₀ M (m.val + 1) * geodesicStabBound J₀ M (k - m.val)))
termination_by k => k
decreasing_by
  · exact Nat.succ_lt_succ m.isLt
  · omega

theorem geodesicStabBound_nonneg (J₀ : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∀ k : ℕ, 0 ≤ geodesicStabBound J₀ M k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [geodesicStabBound]
    | succ k =>
      rw [geodesicStabBound]
      have hsum : 0 ≤ ∑ m : Fin k,
          (geodesicBound J₀ M (k - m.val) * geodesicStabBound J₀ M (m.val + 1) +
           geodesicBound J₀ M (m.val + 1) * geodesicStabBound J₀ M (k - m.val)) :=
        Finset.sum_nonneg fun m _ =>
          add_nonneg (mul_nonneg (geodesicBound_nonneg J₀ hM _) (ih (m.val + 1) (Nat.succ_lt_succ m.isLt)))
            (mul_nonneg (geodesicBound_nonneg J₀ hM _) (ih (k - m.val) (by omega)))
      positivity

def geodesicStabBoundStep (J₀ : ℕ) (M : ℝ) (k jc : ℕ) : ℝ :=
  match k with
  | 0 => 1
  | k' + 1 =>
      1 + (jc : ℝ) * (2 * (J₀ : ℝ) * ∑ m : Fin k',
        (geodesicBound J₀ M (k' - m.val) * geodesicStabBound J₀ M (m.val + 1) +
         geodesicBound J₀ M (m.val + 1) * geodesicStabBound J₀ M (k' - m.val)))

theorem geodesicStabBoundStep_le (J₀ : ℕ) {M : ℝ} (hM : 0 ≤ M) {k jc : ℕ} (hjc : jc ≤ k) :
    geodesicStabBoundStep J₀ M k jc ≤ geodesicStabBound J₀ M k := by
  cases k with
  | zero => simp [geodesicStabBoundStep, geodesicStabBound]
  | succ k' =>
    rw [geodesicStabBoundStep, geodesicStabBound]
    have hsum : 0 ≤ ∑ m : Fin k',
        (geodesicBound J₀ M (k' - m.val) * geodesicStabBound J₀ M (m.val + 1) +
         geodesicBound J₀ M (m.val + 1) * geodesicStabBound J₀ M (k' - m.val)) :=
      Finset.sum_nonneg fun m _ =>
        add_nonneg (mul_nonneg (geodesicBound_nonneg J₀ hM _) (geodesicStabBound_nonneg J₀ hM _))
          (mul_nonneg (geodesicBound_nonneg J₀ hM _) (geodesicStabBound_nonneg J₀ hM _))
    have hmul : (jc : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast hjc
    nlinarith [show (0 : ℝ) ≤ 2 * (J₀ : ℝ) * ∑ m : Fin k',
      (geodesicBound J₀ M (k' - m.val) * geodesicStabBound J₀ M (m.val + 1) +
       geodesicBound J₀ M (m.val + 1) * geodesicStabBound J₀ M (k' - m.val)) by positivity]

/-- Stability of `geodesicWordMean` in the coarse-moment table `mCoarse`: bridges finite coarse
moments to native coarse moments uniformly through any fixed degree (e.g., degrees 6 and 12). -/
theorem geodesicWordMean_sub_le_step {J₀ J : ℕ} {n₀ : ℕ} (hn₀ : 0 < n₀)
    {nCell : Fin J₀ × Fin J → ℝ} (hn_nn : ∀ u, 0 ≤ nCell u) (hn_le : ∀ u, nCell u ≤ n₀)
    {m₁ m₂ : List (Fin J₀) → ℂ} {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hm₁ : ∀ αs, ‖m₁ αs‖ ≤ M ^ αs.length) (hm₂ : ∀ αs, ‖m₂ αs‖ ≤ M ^ αs.length) :
    ∀ (k jc : ℕ) (w : List (WordFactor J₀ J)),
      w.length = k → jointCount w = jc →
      (∀ αs : List (Fin J₀), αs.length ≤ k → ‖m₁ αs - m₂ αs‖ ≤ δ) →
      ‖geodesicWordMean n₀ nCell m₁ w - geodesicWordMean n₀ nCell m₂ w‖ ≤
        geodesicStabBoundStep J₀ M k jc * δ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro jc
    induction jc with
    | zero =>
      intro w hlen hjc hdiff
      have hnone : splitFirstJoint w = Option.none := (splitFirstJoint_none_iff w).mpr hjc
      rw [geodesicWordMean_of_none n₀ nCell m₁ hnone, geodesicWordMean_of_none n₀ nCell m₂ hnone]
      have h1 := hdiff (w.map WordFactor.oldLabel) (by simp [hlen])
      cases k with
      | zero => simpa [geodesicStabBoundStep] using h1
      | succ k' => simpa [geodesicStabBoundStep] using h1
    | succ jc ihjc =>
      intro w hlen hjc hdiff
      cases hs : splitFirstJoint w with
      | none =>
        have h0 := (splitFirstJoint_none_iff w).mp hs
        omega
      | some val =>
        rcases val with ⟨pre, u, post⟩
        rw [geodesicWordMean_of_some n₀ nCell m₁ hs, geodesicWordMean_of_some n₀ nCell m₂ hs]
        let rest := post ++ pre.map WordFactor.old
        have hw := splitFirstJoint_some hs
        have hk_pos : ∃ k', k = k' + 1 := by
          have : 0 < w.length := by rw [hw]; simp
          cases k with
          | zero => omega
          | succ k' => exact ⟨k', rfl⟩
        rcases hk_pos with ⟨k', rfl⟩
        have hrest_len : rest.length = k' := by
          have : w.length = rest.length + 1 := by rw [hw]; simp [rest]; omega
          omega
        have hlen_old : (WordFactor.old u.1 :: rest).length = k' + 1 := by simp [hrest_len]
        have hjc_old : jointCount (WordFactor.old u.1 :: rest) = jc := by
          have h1 : jointCount w = jointCount rest + 1 := by
            rw [hw, jointCount_append, jointCount_map_old, zero_add]
            simp only [jointCount, rest, jointCount_append, jointCount_map_old, add_zero]
          have h2 : jointCount (WordFactor.old u.1 :: rest) = jointCount rest := rfl
          omega
        have hratio : ‖((nCell u / (n₀ : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hn_nn u) (Nat.cast_nonneg _))]
          exact (div_le_one (Nat.cast_pos.mpr hn₀)).mpr (hn_le u)
        have hpair_diff (w₁ w₂ : List (WordFactor J₀ J)) (hl1 : w₁.length < k' + 1) (hl2 : w₂.length < k' + 1) :
            ‖geodesicWordMean n₀ nCell m₁ w₁ * geodesicWordMean n₀ nCell m₁ w₂ -
             geodesicWordMean n₀ nCell m₂ w₁ * geodesicWordMean n₀ nCell m₂ w₂‖ ≤
            (geodesicBound J₀ M w₂.length * geodesicStabBound J₀ M w₁.length +
             geodesicBound J₀ M w₁.length * geodesicStabBound J₀ M w₂.length) * δ := by
          have htel : geodesicWordMean n₀ nCell m₁ w₁ * geodesicWordMean n₀ nCell m₁ w₂ -
              geodesicWordMean n₀ nCell m₂ w₁ * geodesicWordMean n₀ nCell m₂ w₂ =
              (geodesicWordMean n₀ nCell m₁ w₁ - geodesicWordMean n₀ nCell m₂ w₁) *
                geodesicWordMean n₀ nCell m₂ w₂ +
              geodesicWordMean n₀ nCell m₁ w₁ *
                (geodesicWordMean n₀ nCell m₁ w₂ - geodesicWordMean n₀ nCell m₂ w₂) := by ring
          rw [htel]
          have hd1 : ‖geodesicWordMean n₀ nCell m₁ w₁ - geodesicWordMean n₀ nCell m₂ w₁‖ ≤
              geodesicStabBound J₀ M w₁.length * δ :=
            (ihk w₁.length hl1 _ w₁ rfl rfl (fun αs hαs => hdiff αs (by omega))).trans
              (mul_le_mul_of_nonneg_right (geodesicStabBoundStep_le J₀ hM (jointCount_le_length w₁)) hδ)
          have hd2 : ‖geodesicWordMean n₀ nCell m₁ w₂ - geodesicWordMean n₀ nCell m₂ w₂‖ ≤
              geodesicStabBound J₀ M w₂.length * δ :=
            (ihk w₂.length hl2 _ w₂ rfl rfl (fun αs hαs => hdiff αs (by omega))).trans
              (mul_le_mul_of_nonneg_right (geodesicStabBoundStep_le J₀ hM (jointCount_le_length w₂)) hδ)
          have hb1 := geodesicWordMean_norm_le hn₀ hn_nn hn_le hM hm₁ w₁
          have hb2 := geodesicWordMean_norm_le hn₀ hn_nn hn_le hM hm₂ w₂
          calc ‖(geodesicWordMean n₀ nCell m₁ w₁ - geodesicWordMean n₀ nCell m₂ w₁) *
                  geodesicWordMean n₀ nCell m₂ w₂ +
                geodesicWordMean n₀ nCell m₁ w₁ *
                  (geodesicWordMean n₀ nCell m₁ w₂ - geodesicWordMean n₀ nCell m₂ w₂)‖
              ≤ ‖geodesicWordMean n₀ nCell m₁ w₁ - geodesicWordMean n₀ nCell m₂ w₁‖ *
                  ‖geodesicWordMean n₀ nCell m₂ w₂‖ +
                ‖geodesicWordMean n₀ nCell m₁ w₁‖ *
                  ‖geodesicWordMean n₀ nCell m₁ w₂ - geodesicWordMean n₀ nCell m₂ w₂‖ :=
                (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
            _ ≤ (geodesicStabBound J₀ M w₁.length * δ) * geodesicBound J₀ M w₂.length +
                geodesicBound J₀ M w₁.length * (geodesicStabBound J₀ M w₂.length * δ) :=
                add_le_add (mul_le_mul hd1 hb2 (norm_nonneg _) (mul_nonneg (geodesicStabBound_nonneg J₀ hM _) hδ))
                  (mul_le_mul hb1 hd2 (norm_nonneg _) (geodesicBound_nonneg J₀ hM _))
            _ = (geodesicBound J₀ M w₂.length * geodesicStabBound J₀ M w₁.length +
                 geodesicBound J₀ M w₁.length * geodesicStabBound J₀ M w₂.length) * δ := by ring
        let stabTerm (mC : List (Fin J₀) → ℂ) (m : Fin rest.length) : ℂ :=
          match rest.get m with
          | WordFactor.old _ => (0 : ℂ)
          | WordFactor.joint v =>
            if v.1 = u.1 then
              (if u = v then
                geodesicWordMean n₀ nCell mC (WordFactor.joint u :: rest.take m.val) *
                geodesicWordMean n₀ nCell mC (WordFactor.old u.1 :: rest.drop (m.val + 1))
               else 0) -
              geodesicWordMean n₀ nCell mC (WordFactor.joint u :: rest.take m.val) *
              geodesicWordMean n₀ nCell mC (WordFactor.joint v :: rest.drop (m.val + 1))
            else 0
        have hsub : (((nCell u / (n₀ : ℝ) : ℝ) : ℂ) * geodesicWordMean n₀ nCell m₁ (WordFactor.old u.1 :: rest) +
              (J₀ : ℂ) * ∑ m : Fin rest.length, stabTerm m₁ m) -
            (((nCell u / (n₀ : ℝ) : ℝ) : ℂ) * geodesicWordMean n₀ nCell m₂ (WordFactor.old u.1 :: rest) +
              (J₀ : ℂ) * ∑ m : Fin rest.length, stabTerm m₂ m) =
            ((nCell u / (n₀ : ℝ) : ℝ) : ℂ) *
              (geodesicWordMean n₀ nCell m₁ (WordFactor.old u.1 :: rest) -
               geodesicWordMean n₀ nCell m₂ (WordFactor.old u.1 :: rest)) +
            (J₀ : ℂ) * ∑ m : Fin rest.length, (stabTerm m₁ m - stabTerm m₂ m) := by
          rw [Finset.sum_sub_distrib]; ring
        rw [hsub]
        have h1 : ‖((nCell u / (n₀ : ℝ) : ℝ) : ℂ) *
            (geodesicWordMean n₀ nCell m₁ (WordFactor.old u.1 :: rest) -
             geodesicWordMean n₀ nCell m₂ (WordFactor.old u.1 :: rest))‖ ≤
            geodesicStabBoundStep J₀ M (k' + 1) jc * δ := by
          rw [norm_mul]
          calc ‖((nCell u / (n₀ : ℝ) : ℝ) : ℂ)‖ * _
              ≤ 1 * (geodesicStabBoundStep J₀ M (k' + 1) jc * δ) :=
                mul_le_mul hratio (ihjc _ hlen_old hjc_old hdiff) (norm_nonneg _) zero_le_one
            _ = geodesicStabBoundStep J₀ M (k' + 1) jc * δ := one_mul _
        have h2 (m : Fin rest.length) :
            ‖(match rest.get m with
                | WordFactor.old _ => (0 : ℂ)
                | WordFactor.joint v =>
                  if v.1 = u.1 then
                    (if u = v then
                      geodesicWordMean n₀ nCell m₁ (WordFactor.joint u :: rest.take m.val) *
                      geodesicWordMean n₀ nCell m₁ (WordFactor.old u.1 :: rest.drop (m.val + 1))
                     else 0) -
                    geodesicWordMean n₀ nCell m₁ (WordFactor.joint u :: rest.take m.val) *
                    geodesicWordMean n₀ nCell m₁ (WordFactor.joint v :: rest.drop (m.val + 1))
                  else 0) -
               (match rest.get m with
                | WordFactor.old _ => (0 : ℂ)
                | WordFactor.joint v =>
                  if v.1 = u.1 then
                    (if u = v then
                      geodesicWordMean n₀ nCell m₂ (WordFactor.joint u :: rest.take m.val) *
                      geodesicWordMean n₀ nCell m₂ (WordFactor.old u.1 :: rest.drop (m.val + 1))
                     else 0) -
                    geodesicWordMean n₀ nCell m₂ (WordFactor.joint u :: rest.take m.val) *
                    geodesicWordMean n₀ nCell m₂ (WordFactor.joint v :: rest.drop (m.val + 1))
                  else 0)‖ ≤
            2 * (geodesicBound J₀ M (k' - m.val) * geodesicStabBound J₀ M (m.val + 1) +
                 geodesicBound J₀ M (m.val + 1) * geodesicStabBound J₀ M (k' - m.val)) * δ := by
          have hm_lt : m.val < k' := by omega
          have h1len : (WordFactor.joint u :: rest.take m.val).length = m.val + 1 := by
            simp [List.length_take]
          have h2len : (WordFactor.old u.1 :: rest.drop (m.val + 1)).length = k' - m.val := by
            simp [List.length_drop, hrest_len]; omega
          have hrhs_nn : 0 ≤ (geodesicBound J₀ M (k' - m.val) * geodesicStabBound J₀ M (m.val + 1) +
                 geodesicBound J₀ M (m.val + 1) * geodesicStabBound J₀ M (k' - m.val)) * δ :=
            mul_nonneg (add_nonneg (mul_nonneg (geodesicBound_nonneg J₀ hM _) (geodesicStabBound_nonneg J₀ hM _))
              (mul_nonneg (geodesicBound_nonneg J₀ hM _) (geodesicStabBound_nonneg J₀ hM _))) hδ
          cases rest.get m with
          | old _ => simp only [_root_.sub_self, norm_zero]; linarith
          | joint v =>
            by_cases hv : v.1 = u.1
            · simp only [hv, ↓reduceIte]
              have h3len : (WordFactor.joint v :: rest.drop (m.val + 1)).length = k' - m.val := by
                simp [List.length_drop, hrest_len]; omega
              have hp2 := hpair_diff (WordFactor.joint u :: rest.take m.val)
                (WordFactor.joint v :: rest.drop (m.val + 1)) (by omega) (by omega)
              rw [h1len, h3len] at hp2
              by_cases huv : u = v
              · rw [if_pos huv, if_pos huv]
                have hp1 := hpair_diff (WordFactor.joint u :: rest.take m.val)
                  (WordFactor.old u.1 :: rest.drop (m.val + 1)) (by omega) (by omega)
                rw [h1len, h2len] at hp1
                have hrew : (geodesicWordMean n₀ nCell m₁ (WordFactor.joint u :: rest.take m.val) *
                    geodesicWordMean n₀ nCell m₁ (WordFactor.old u.1 :: rest.drop (m.val + 1)) -
                    geodesicWordMean n₀ nCell m₁ (WordFactor.joint u :: rest.take m.val) *
                    geodesicWordMean n₀ nCell m₁ (WordFactor.joint v :: rest.drop (m.val + 1))) -
                  (geodesicWordMean n₀ nCell m₂ (WordFactor.joint u :: rest.take m.val) *
                    geodesicWordMean n₀ nCell m₂ (WordFactor.old u.1 :: rest.drop (m.val + 1)) -
                    geodesicWordMean n₀ nCell m₂ (WordFactor.joint u :: rest.take m.val) *
                    geodesicWordMean n₀ nCell m₂ (WordFactor.joint v :: rest.drop (m.val + 1))) =
                  (geodesicWordMean n₀ nCell m₁ (WordFactor.joint u :: rest.take m.val) *
                    geodesicWordMean n₀ nCell m₁ (WordFactor.old u.1 :: rest.drop (m.val + 1)) -
                    geodesicWordMean n₀ nCell m₂ (WordFactor.joint u :: rest.take m.val) *
                    geodesicWordMean n₀ nCell m₂ (WordFactor.old u.1 :: rest.drop (m.val + 1))) -
                  (geodesicWordMean n₀ nCell m₁ (WordFactor.joint u :: rest.take m.val) *
                    geodesicWordMean n₀ nCell m₁ (WordFactor.joint v :: rest.drop (m.val + 1)) -
                    geodesicWordMean n₀ nCell m₂ (WordFactor.joint u :: rest.take m.val) *
                    geodesicWordMean n₀ nCell m₂ (WordFactor.joint v :: rest.drop (m.val + 1))) := by ring
                rw [hrew]
                exact (norm_sub_le _ _).trans (by linarith)
              · rw [if_neg huv, if_neg huv, _root_.zero_sub, _root_.zero_sub]
                rw [show -(geodesicWordMean n₀ nCell m₁ (WordFactor.joint u :: rest.take m.val) *
                      geodesicWordMean n₀ nCell m₁ (WordFactor.joint v :: rest.drop (m.val + 1))) -
                    -(geodesicWordMean n₀ nCell m₂ (WordFactor.joint u :: rest.take m.val) *
                      geodesicWordMean n₀ nCell m₂ (WordFactor.joint v :: rest.drop (m.val + 1))) =
                    -(geodesicWordMean n₀ nCell m₁ (WordFactor.joint u :: rest.take m.val) *
                      geodesicWordMean n₀ nCell m₁ (WordFactor.joint v :: rest.drop (m.val + 1)) -
                      geodesicWordMean n₀ nCell m₂ (WordFactor.joint u :: rest.take m.val) *
                      geodesicWordMean n₀ nCell m₂ (WordFactor.joint v :: rest.drop (m.val + 1))) by ring,
                  norm_neg]
                linarith
            · simp [hv]; linarith
        have hsum_eq : (∑ m : Fin rest.length,
            2 * (geodesicBound J₀ M (k' - m.val) * geodesicStabBound J₀ M (m.val + 1) +
                 geodesicBound J₀ M (m.val + 1) * geodesicStabBound J₀ M (k' - m.val)) * δ) =
            (2 * ∑ m : Fin k',
              (geodesicBound J₀ M (k' - m.val) * geodesicStabBound J₀ M (m.val + 1) +
               geodesicBound J₀ M (m.val + 1) * geodesicStabBound J₀ M (k' - m.val))) * δ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          congr 2
          exact Finset.sum_equiv (finCongr hrest_len) (fun _ => by simp) (fun m _ => by simp)
        calc ‖_ + (J₀ : ℂ) * ∑ m : Fin rest.length, _‖
            ≤ ‖((nCell u / (n₀ : ℝ) : ℝ) : ℂ) * _‖ + ‖(J₀ : ℂ) * ∑ m : Fin rest.length, _‖ := norm_add_le _ _
          _ ≤ geodesicStabBoundStep J₀ M (k' + 1) jc * δ +
              (J₀ : ℝ) * ((2 * ∑ m : Fin k',
                (geodesicBound J₀ M (k' - m.val) * geodesicStabBound J₀ M (m.val + 1) +
                 geodesicBound J₀ M (m.val + 1) * geodesicStabBound J₀ M (k' - m.val))) * δ) := by
              refine add_le_add h1 ?_
              rw [norm_mul, Complex.norm_natCast]
              exact mul_le_mul_of_nonneg_left (((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => h2 m)).trans_eq hsum_eq)
                (Nat.cast_nonneg _)
          _ = geodesicStabBoundStep J₀ M (k' + 1) (jc + 1) * δ := by
              simp only [geodesicStabBoundStep]; push_cast; ring

theorem geodesicWordMean_sub_le {J₀ J : ℕ} {n₀ : ℕ} (hn₀ : 0 < n₀)
    {nCell : Fin J₀ × Fin J → ℝ} (hn_nn : ∀ u, 0 ≤ nCell u) (hn_le : ∀ u, nCell u ≤ n₀)
    {m₁ m₂ : List (Fin J₀) → ℂ} {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hm₁ : ∀ αs, ‖m₁ αs‖ ≤ M ^ αs.length) (hm₂ : ∀ αs, ‖m₂ αs‖ ≤ M ^ αs.length)
    (w : List (WordFactor J₀ J))
    (hdiff : ∀ αs : List (Fin J₀), αs.length ≤ w.length → ‖m₁ αs - m₂ αs‖ ≤ δ) :
    ‖geodesicWordMean n₀ nCell m₁ w - geodesicWordMean n₀ nCell m₂ w‖ ≤
      geodesicStabBound J₀ M w.length * δ :=
  (geodesicWordMean_sub_le_step hn₀ hn_nn hn_le hM hδ hm₁ hm₂ w.length (jointCount w) w rfl rfl hdiff).trans
    (mul_le_mul_of_nonneg_right (geodesicStabBoundStep_le J₀ hM (jointCount_le_length w)) hδ)

/-! ### Section 4: Decisive degree-4 repeated-middle pilot across all old-label coincidences -/

/-- Exact normalized second coarse cumulant `κ₂(α, β) = 1 - δ_{αβ} / n₀²` of a calibrated `Q₀`. -/
def coarseKappa2 (D J₀ : ℕ) (α β : Fin J₀) : ℂ :=
  1 - if α = β then (((D / J₀ : ℕ) : ℂ) ^ 2)⁻¹ else 0

/-- Exact `A_{J₀}`-valued fourth coarse cumulant `κ_{4,coarse}(α, β, γ, δ)` of a calibrated `Q₀`. -/
def coarseKappa4 {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (Q₀ : CMatrix (Fin D) (Fin D))
    (α β γ δ : Fin J₀) : ℂ :=
  ((J₀ : ℂ) ^ 4) * coarseMoment hJ₀D Q₀ [α, β, γ, δ] -
    (if α = γ then (J₀ : ℂ) * coarseKappa2 D J₀ α β * coarseKappa2 D J₀ α δ else 0) -
    (if β = δ then (J₀ : ℂ) * coarseKappa2 D J₀ α β * coarseKappa2 D J₀ β γ else 0)

theorem coarseMoment_singleton {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) {Q₀ : CMatrix (Fin D) (Fin D)}
    (hcal : CoarseBlockCalibrated hJ₀D Q₀) (α : Fin J₀) :
    coarseMoment hJ₀D Q₀ [α] = 0 := by
  unfold coarseMoment
  simp only [List.map_cons, List.map_nil, listWordProd, Matrix.mul_one]
  have htr : (oldBlockProj hJ₀D α * Q₀).trace = (coarseBlock hJ₀D Q₀ α α).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, oldBlockProj, coarseBlock, Matrix.diagonal_mul,
      Matrix.of_apply]
    rw [← (coarseEquiv hJ₀D).sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβ; refine Finset.sum_eq_zero fun k _ => by simp [hβ]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [htr, hcal.2.1 α, mul_zero]

theorem coarseMoment_pair {D J₀ : ℕ} (_hD : 0 < D) (hJ₀ : 0 < J₀) (hJ₀D : J₀ ∣ D)
    (hn₀ : 0 < D / J₀) {Q₀ : CMatrix (Fin D) (Fin D)} (hcal : CoarseBlockCalibrated hJ₀D Q₀)
    (α β : Fin J₀) :
    coarseMoment hJ₀D Q₀ [α, β] = ((J₀ : ℂ) ^ 2)⁻¹ * coarseKappa2 D J₀ α β := by
  unfold coarseMoment coarseKappa2
  simp only [List.map_cons, List.map_nil, listWordProd, Matrix.mul_one]
  have htr : (oldBlockProj hJ₀D α * Q₀ * (oldBlockProj hJ₀D β * Q₀)).trace =
      (mass (coarseBlock hJ₀D Q₀ α β) : ℂ) := by
    rw [← hsNorm_sq_eq_mass, hsNorm_sq_eq_sum]
    push_cast
    have hmul (γ : Fin J₀) (p q : Fin D) :
        (oldBlockProj hJ₀D γ * Q₀) p q =
          (if ((coarseEquiv hJ₀D).symm p).1 = γ then (1 : ℂ) else 0) * Q₀ p q := by
      simp [oldBlockProj, Matrix.diagonal_mul]
    simp only [Matrix.trace, Matrix.diag_apply, coarseBlock, Matrix.of_apply]
    conv_lhs =>
      arg 2; ext p
      rw [Matrix.mul_apply]
    simp_rw [hmul]
    rw [← (coarseEquiv hJ₀D).sum_comp]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (coarseEquiv hJ₀D).sum_comp]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single β]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Equiv.symm_apply_apply, ↓reduceIte, one_mul]
        have hba : Q₀ (coarseEquiv hJ₀D (β, j)) (coarseEquiv hJ₀D (α, i)) =
            star (Q₀ (coarseEquiv hJ₀D (α, i)) (coarseEquiv hJ₀D (β, j))) := by
          simpa [Matrix.conjTranspose_apply] using
            congrArg (fun M => M (coarseEquiv hJ₀D (β, j)) (coarseEquiv hJ₀D (α, i))) hcal.1.eq.symm
        rw [hba, Complex.star_def, Complex.normSq_eq_conj_mul_self, mul_comm]
      · intro γ _ hγ; refine Finset.sum_eq_zero fun j _ => by simp [Equiv.symm_apply_apply, hγ]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro γ _ hγ; refine Finset.sum_eq_zero fun i _ =>
        Finset.sum_eq_zero fun j _ => by simp [Equiv.symm_apply_apply, hγ]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [htr, hcal.2.2 α β]
  have hD_mul : (D : ℂ) = ((D / J₀ : ℕ) : ℂ) * (J₀ : ℂ) := by
    exact_mod_cast (Nat.div_mul_cancel hJ₀D).symm
  have hJ₀ne : (J₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hJ₀)
  have hn₀ne : ((D / J₀ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn₀)
  by_cases hαβ : α = β
  · subst hαβ; simp only [↓reduceIte]; push_cast; rw [hD_mul]; field_simp [hJ₀ne, hn₀ne]
  · simp only [hαβ, ↓reduceIte, sub_zero]; push_cast; rw [hD_mul]; field_simp [hJ₀ne, hn₀ne]

theorem coarseMoment_cycle4 {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (Q₀ : CMatrix (Fin D) (Fin D))
    (α β γ δ : Fin J₀) :
    coarseMoment hJ₀D Q₀ [β, γ, δ, α] = coarseMoment hJ₀D Q₀ [α, β, γ, δ] := by
  unfold coarseMoment
  congr 1
  have h1 : [β, γ, δ, α] = [β, γ, δ] ++ [α] := rfl
  have h2 : [α, β, γ, δ] = [α] ++ [β, γ, δ] := rfl
  rw [h1, h2, List.map_append, List.map_append, listWordProd_append, listWordProd_append,
    Matrix.trace_mul_comm]

/-- Exact closed-form evaluation of `geodesicWordMean` on the repeated-middle 4-word
`[joint v, joint u, joint v, joint w]` for distinct `u, v, w`, valid uniformly across ALL 5
old-label coincidence cases among `(u.1, v.1, w.1)`! -/
theorem geodesicWordMean_repeatedMiddle {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hn₀ : 0 < D / J₀) (perm : Equiv.Perm (Fin D))
    {Q₀ : CMatrix (Fin D) (Fin D)} (hcal : CoarseBlockCalibrated hJ₀D Q₀)
    {u v w : Fin J₀ × Fin J} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    let s := jointSlot D J₀ J hJ₀ hJ perm
    let pCell : Fin J₀ × Fin J → ℂ := fun x => ((size (FibreOf s x) / (D : ℝ) : ℝ) : ℂ)
    geodesicWordMean (D / J₀) (fun x => size (FibreOf s x)) (coarseMoment hJ₀D Q₀)
        [WordFactor.joint v, WordFactor.joint u, WordFactor.joint v, WordFactor.joint w] =
      pCell u * pCell v * pCell w * coarseKappa2 D J₀ u.1 v.1 * coarseKappa2 D J₀ v.1 w.1 +
      pCell u * pCell v ^ 2 * pCell w * coarseKappa4 hJ₀D Q₀ u.1 v.1 w.1 v.1 := by
  intro s pCell
  let nCell : Fin J₀ × Fin J → ℝ := fun x => size (FibreOf s x)
  let mC := coarseMoment hJ₀D Q₀
  let g := geodesicWordMean (D / J₀) nCell mC
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD)
  have hJ₀ne : (J₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hJ₀)
  have hn₀ne : ((D / J₀ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn₀)
  have hD_mul : (D : ℂ) = ((D / J₀ : ℕ) : ℂ) * (J₀ : ℂ) := by
    exact_mod_cast (Nat.div_mul_cancel hJ₀D).symm
  have hratio (x : Fin J₀ × Fin J) : ((nCell x / ((D / J₀ : ℕ) : ℝ) : ℝ) : ℂ) = (J₀ : ℂ) * pCell x := by
    dsimp only [nCell, pCell]; push_cast; rw [hD_mul]; field_simp [hJ₀ne, hn₀ne]
  have hm1 (α : Fin J₀) : mC [α] = 0 := coarseMoment_singleton hJ₀D hcal α
  have hm2 (α β : Fin J₀) : mC [α, β] = ((J₀ : ℂ) ^ 2)⁻¹ * coarseKappa2 D J₀ α β :=
    coarseMoment_pair hD hJ₀ hJ₀D hn₀ hcal α β
  -- Step 1: evaluate length-1 and length-2 geodesic means using a clean `rest`-normalized step lemma
  have hstep {w : List (WordFactor J₀ J)} {pre : List (Fin J₀)} {x : Fin J₀ × Fin J}
      {post rest : List (WordFactor J₀ J)}
      (hs : splitFirstJoint w = Option.some (pre, x, post))
      (hrest : post ++ pre.map WordFactor.old = rest) :
      g w = ((nCell x / ((D / J₀ : ℕ) : ℝ) : ℝ) : ℂ) * g (WordFactor.old x.1 :: rest) +
        (J₀ : ℂ) * ∑ m : Fin rest.length,
          match rest.get m with
          | WordFactor.old _ => 0
          | WordFactor.joint y =>
            if y.1 = x.1 then
              (if x = y then
                g (WordFactor.joint x :: rest.take m.val) *
                g (WordFactor.old x.1 :: rest.drop (m.val + 1))
               else 0) -
              g (WordFactor.joint x :: rest.take m.val) *
              g (WordFactor.joint y :: rest.drop (m.val + 1))
            else 0 := by
    subst hrest
    exact geodesicWordMean_of_some (D / J₀) nCell mC hs
  have hsum0 (f : Fin ([] : List (WordFactor J₀ J)).length → ℂ) : (∑ m, f m) = 0 :=
    Finset.sum_eq_zero fun m _ => Fin.elim0 m
  have hsum1 (a : WordFactor J₀ J) (f : Fin [a].length → ℂ) : (∑ m, f m) = f ⟨0, by simp⟩ :=
    Fin.sum_univ_one f
  have hsum3 (a b c : WordFactor J₀ J) (f : Fin [a, b, c].length → ℂ) :
      (∑ m, f m) = f ⟨0, by simp⟩ + f ⟨1, by simp⟩ + f ⟨2, by simp⟩ :=
    Fin.sum_univ_three f
  have hg1_old (α : Fin J₀) : g [WordFactor.old α] = 0 := by
    dsimp [g]; rw [geodesicWordMean_of_none _ _ _ rfl]; simp [WordFactor.oldLabel, hm1]
  have hg1_joint (x : Fin J₀ × Fin J) : g [WordFactor.joint x] = 0 := by
    rw [hstep (w := [WordFactor.joint x]) (rest := []) rfl rfl, hsum0, mul_zero, add_zero, hg1_old, mul_zero]
  have hg2_old (α β : Fin J₀) : g [WordFactor.old α, WordFactor.old β] = mC [α, β] := by
    dsimp [g]; rw [geodesicWordMean_of_none _ _ _ rfl]; rfl
  have hg2_oj (α : Fin J₀) (x : Fin J₀ × Fin J) :
      g [WordFactor.old α, WordFactor.joint x] = ((J₀ : ℂ))⁻¹ * pCell x * coarseKappa2 D J₀ x.1 α := by
    rw [hstep (w := [WordFactor.old α, WordFactor.joint x]) (rest := [WordFactor.old α]) rfl rfl, hsum1]
    simp only [List.get_eq_getElem, List.getElem_cons_zero, mul_zero, add_zero]
    rw [hg2_old, hm2, hratio x]; field_simp [hJ₀ne]
  have hg2_jo (x : Fin J₀ × Fin J) (α : Fin J₀) :
      g [WordFactor.joint x, WordFactor.old α] = ((J₀ : ℂ))⁻¹ * pCell x * coarseKappa2 D J₀ x.1 α := by
    rw [hstep (w := [WordFactor.joint x, WordFactor.old α]) (rest := [WordFactor.old α]) rfl rfl, hsum1]
    simp only [List.get_eq_getElem, List.getElem_cons_zero, mul_zero, add_zero]
    rw [hg2_old, hm2, hratio x]; field_simp [hJ₀ne]
  have hg2_jj (x y : Fin J₀ × Fin J) (hxy : x ≠ y) :
      g [WordFactor.joint x, WordFactor.joint y] = pCell x * pCell y * coarseKappa2 D J₀ x.1 y.1 := by
    rw [hstep (w := [WordFactor.joint x, WordFactor.joint y]) (rest := [WordFactor.joint y]) rfl rfl, hsum1]
    simp only [List.get_eq_getElem, List.getElem_cons_zero, if_neg hxy, _root_.zero_sub,
      List.take_zero, List.drop_succ_cons, List.drop_zero]
    rw [hg1_joint x, hg1_joint y, hg2_oj, hratio x]
    have hsym : coarseKappa2 D J₀ y.1 x.1 = coarseKappa2 D J₀ x.1 y.1 := by
      unfold coarseKappa2; by_cases h : y.1 = x.1
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hsym]; simp only [neg_zero, ite_self, mul_zero, add_zero]
    field_simp [hJ₀ne]
  -- Step 2: evaluate the 4-word `[old β, old γ, old β, old α]` chain
  have hg4_ojoo : g [WordFactor.old u.1, WordFactor.old v.1, WordFactor.joint w, WordFactor.old v.1] =
      (J₀ : ℂ) * pCell w * mC [u.1, v.1, w.1, v.1] := by
    rw [hstep (w := [WordFactor.old u.1, WordFactor.old v.1, WordFactor.joint w, WordFactor.old v.1])
      (rest := [WordFactor.old v.1, WordFactor.old u.1, WordFactor.old v.1]) rfl rfl, hsum3]
    simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ, add_zero, mul_zero]
    have h4o : g [WordFactor.old w.1, WordFactor.old v.1, WordFactor.old u.1, WordFactor.old v.1] =
        mC [w.1, v.1, u.1, v.1] := by
      dsimp [g]; rw [geodesicWordMean_of_none _ _ _ rfl]; rfl
    have hcyc : mC [w.1, v.1, u.1, v.1] = mC [u.1, v.1, w.1, v.1] :=
      (coarseMoment_cycle4 hJ₀D Q₀ v.1 w.1 v.1 u.1).trans
        (coarseMoment_cycle4 hJ₀D Q₀ u.1 v.1 w.1 v.1)
    rw [h4o, hcyc, hratio w]
  -- Step 3: evaluate `[old β, joint u, joint v, joint w]`
  have hg4_ojjj : g [WordFactor.old v.1, WordFactor.joint u, WordFactor.joint v, WordFactor.joint w] =
      (J₀ : ℂ) ^ 3 * pCell u * pCell v * pCell w * mC [u.1, v.1, w.1, v.1] -
      (if u.1 = w.1 then pCell u * pCell v * pCell w * coarseKappa2 D J₀ u.1 v.1 ^ 2 else 0) := by
    have hg4_ojjo : g [WordFactor.old u.1, WordFactor.joint v, WordFactor.joint w, WordFactor.old v.1] =
        (J₀ : ℂ) ^ 2 * pCell v * pCell w * mC [u.1, v.1, w.1, v.1] := by
      rw [hstep (w := [WordFactor.old u.1, WordFactor.joint v, WordFactor.joint w, WordFactor.old v.1])
        (rest := [WordFactor.joint w, WordFactor.old v.1, WordFactor.old u.1]) rfl rfl, hsum3]
      simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ, add_zero,
        if_neg hvw, _root_.zero_sub, List.take_zero, List.drop_succ_cons, List.drop_zero]
      rw [hg1_joint v]
      simp only [zero_mul, neg_zero, ite_self, mul_zero, add_zero]
      have h4_ojoo' : g [WordFactor.old v.1, WordFactor.joint w, WordFactor.old v.1, WordFactor.old u.1] =
          (J₀ : ℂ) * pCell w * mC [u.1, v.1, w.1, v.1] := by
        rw [hstep (w := [WordFactor.old v.1, WordFactor.joint w, WordFactor.old v.1, WordFactor.old u.1])
          (rest := [WordFactor.old v.1, WordFactor.old u.1, WordFactor.old v.1]) rfl rfl, hsum3]
        simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ, add_zero, mul_zero]
        have h4o : g [WordFactor.old w.1, WordFactor.old v.1, WordFactor.old u.1, WordFactor.old v.1] =
            mC [w.1, v.1, u.1, v.1] := by
          dsimp [g]; rw [geodesicWordMean_of_none _ _ _ rfl]; rfl
        have hcyc : mC [w.1, v.1, u.1, v.1] = mC [u.1, v.1, w.1, v.1] :=
          (coarseMoment_cycle4 hJ₀D Q₀ v.1 w.1 v.1 u.1).trans
            (coarseMoment_cycle4 hJ₀D Q₀ u.1 v.1 w.1 v.1)
        rw [h4o, hcyc, hratio w]
      rw [h4_ojoo', hratio v]; ring
    -- Now evaluate `g [old β, joint u, joint v, joint w]`!
    rw [hstep (w := [WordFactor.old v.1, WordFactor.joint u, WordFactor.joint v, WordFactor.joint w])
      (rest := [WordFactor.joint v, WordFactor.joint w, WordFactor.old v.1]) rfl rfl, hsum3]
    simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ, add_zero,
      if_neg huv, if_neg huw, _root_.zero_sub, List.take_zero, List.take_succ_cons,
      List.drop_succ_cons, List.drop_zero]
    rw [hg4_ojjo, hg1_joint u, hg2_jj u v huv, hg2_jo w v.1, hratio u]
    simp only [zero_mul, neg_zero, ite_self, zero_add]
    by_cases huw1 : u.1 = w.1
    · rw [if_pos huw1.symm, if_pos huw1, ← huw1]; field_simp [hJ₀ne]; ring
    · rw [if_neg (Ne.symm huw1), if_neg huw1]; ring
  -- Step 4: evaluate `g [joint v, joint u, joint v, joint w]`!
  change g [WordFactor.joint v, WordFactor.joint u, WordFactor.joint v, WordFactor.joint w] = _
  rw [hstep (w := [WordFactor.joint v, WordFactor.joint u, WordFactor.joint v, WordFactor.joint w])
    (rest := [WordFactor.joint u, WordFactor.joint v, WordFactor.joint w]) rfl rfl, hsum3]
  simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ,
    if_neg (Ne.symm huv), if_neg hvw, _root_.zero_sub, List.take_zero,
    List.take_succ_cons, List.drop_succ_cons, List.drop_zero]
  rw [hg4_ojjj, hg1_joint v, hg1_joint w, hg2_jj v u (Ne.symm huv), hg2_oj v.1 w,
    hg2_jj v w hvw, hratio v]
  simp only [zero_mul, mul_zero, neg_zero, ite_self, zero_add, add_zero]
  have hsym1 : coarseKappa2 D J₀ v.1 u.1 = coarseKappa2 D J₀ u.1 v.1 := by
    unfold coarseKappa2; by_cases h : v.1 = u.1
    · simp [h]
    · simp [h, Ne.symm h]
  have hsym2 : coarseKappa2 D J₀ w.1 v.1 = coarseKappa2 D J₀ v.1 w.1 := by
    unfold coarseKappa2; by_cases h : w.1 = v.1
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hsym1, hsym2]
  unfold coarseKappa4
  simp only [↓reduceIte]
  by_cases huw1 : u.1 = w.1
  · simp only [huw1, ↓reduceIte]
    field_simp [hJ₀ne]; ring
  · simp only [huw1, ↓reduceIte, sub_zero]
    field_simp [hJ₀ne]; ring

/-- Decisive degree-4 repeated-middle pilot: subtracting the calibrated pair cactus `pCell u * pCell v * pCell w`
BEFORE dividing by `pCell u * pCell v ^ 2 * pCell w` recovers `κ_{4,coarse}(u.1, v.1, w.1, v.1)` across ALL 5
old-label coincidence cases, with explicit finite covariance and `1 / n₀²` remainder bounds. -/
theorem repeatedMiddle_fourWord_pilot (published : MeckesMeckesCor17) {D J₀ J : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (hn₀ : 2 ≤ D / J₀) (hJ₀D : J₀ ∣ D) (hJD : J ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)} {M : ℝ} (hM : 0 < M)
    (hQ : ‖Q₀‖ ≤ M) (hcal : CoarseBlockCalibrated hJ₀D Q₀)
    {u v w : Fin J₀ × Fin J} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hu_pos : 0 < Fintype.card (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u))
    (hv_pos : 0 < Fintype.card (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) v))
    (hw_pos : 0 < Fintype.card (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) w)) :
    let s := jointSlot D J₀ J hJ₀ hJ perm
    let pCell : Fin J₀ × Fin J → ℝ := fun x => size (FibreOf s x) / (D : ℝ)
    let B4 : Fin 4 → CMatrix (Fin D) (Fin D) := fun r =>
      match r.val with
      | 0 => cellProj hJ₀ hJ perm v
      | 1 => cellProj hJ₀ hJ perm u
      | 2 => cellProj hJ₀ hJ perm v
      | _ => cellProj hJ₀ hJ perm w
    ‖((∫ U₀, traceWord hJ₀D perm Q₀ B4 U₀ ∂coarseHaarMeasure D J₀) -
        ((pCell u * pCell v * pCell w : ℝ) : ℂ)) / ((pCell u * pCell v ^ 2 * pCell w : ℝ) : ℂ) -
      coarseKappa4 hJ₀D Q₀ u.1 v.1 w.1 v.1‖ ≤
      (wordErrBound J₀ M 4 / (pCell u * pCell v ^ 2 * pCell w) + 2 / pCell v) / ((D / J₀ : ℕ) : ℝ) ^ 2 := by
  intro s pCell B4
  have hn₀_pos : 0 < D / J₀ := by omega
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hπu : 0 < pCell u := div_pos (Nat.cast_pos.mpr hu_pos) hDpos
  have hπv : 0 < pCell v := div_pos (Nat.cast_pos.mpr hv_pos) hDpos
  have hπw : 0 < pCell w := div_pos (Nat.cast_pos.mpr hw_pos) hDpos
  have hdenom_pos : 0 < pCell u * pCell v ^ 2 * pCell w := by positivity
  have hdenom_ne : ((pCell u * pCell v ^ 2 * pCell w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdenom_pos.ne'
  let w4 : List (WordFactor J₀ J) :=
    [WordFactor.joint v, WordFactor.joint u, WordFactor.joint v, WordFactor.joint w]
  have htrace_eq (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
      traceWord hJ₀D perm Q₀ B4 U₀ = wordTrace hJ₀ hJ hJ₀D perm Q₀ w4 U₀ := by
    rw [wordTrace_eq_traceWord hJ₀ hJ hJ₀D perm Q₀ w4 U₀]
    congr 1; funext r; fin_cases r <;> rfl
  simp_rw [htrace_eq]
  have hmain := wordTrace_mean_sub_geodesic_le published hD hJ₀ hJ hn₀_pos hJ₀D hJD perm hM hQ w4
  have hgeo := geodesicWordMean_repeatedMiddle hD hJ₀ hJ hJ₀D hn₀_pos perm hcal huv hvw huw
  -- Bound `‖κ₂(α, β) κ₂(β, γ) - 1‖ ≤ 2 / n₀²`
  have hκ2_diff : ‖coarseKappa2 D J₀ u.1 v.1 * coarseKappa2 D J₀ v.1 w.1 - 1‖ ≤
      2 / ((D / J₀ : ℕ) : ℝ) ^ 2 := by
    have hn₀R : (2 : ℝ) ≤ (D / J₀ : ℕ) := by exact_mod_cast hn₀
    have hn₀R_pos : (0 : ℝ) < (D / J₀ : ℕ) := by linarith
    have hinv_le : (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]; nlinarith
    have h1 : ‖coarseKappa2 D J₀ u.1 v.1 - 1‖ ≤ (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ := by
      unfold coarseKappa2
      by_cases h : u.1 = v.1
      · simp only [h, ↓reduceIte, sub_sub_cancel_left, norm_neg, norm_inv, norm_pow,
          Complex.norm_natCast, le_refl]
      · simp only [h, ↓reduceIte, sub_zero, _root_.sub_self, norm_zero]; positivity
    have h2 : ‖coarseKappa2 D J₀ v.1 w.1 - 1‖ ≤ (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ := by
      unfold coarseKappa2
      by_cases h : v.1 = w.1
      · simp only [h, ↓reduceIte, sub_sub_cancel_left, norm_neg, norm_inv, norm_pow,
          Complex.norm_natCast, le_refl]
      · simp only [h, ↓reduceIte, sub_zero, _root_.sub_self, norm_zero]; positivity
    have hb1 : ‖coarseKappa2 D J₀ u.1 v.1‖ ≤ 1 := by
      unfold coarseKappa2
      by_cases h : u.1 = v.1
      · simp only [h, ↓reduceIte]
        have heq : (1 : ℂ) - (((D / J₀ : ℕ) : ℂ) ^ 2)⁻¹ =
            ((1 - (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; ring
        rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        linarith [show (0 : ℝ) ≤ (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ by positivity]
      · simp [h]
    have htel : coarseKappa2 D J₀ u.1 v.1 * coarseKappa2 D J₀ v.1 w.1 - 1 =
        coarseKappa2 D J₀ u.1 v.1 * (coarseKappa2 D J₀ v.1 w.1 - 1) + (coarseKappa2 D J₀ u.1 v.1 - 1) := by
      ring
    rw [htel]
    calc ‖coarseKappa2 D J₀ u.1 v.1 * (coarseKappa2 D J₀ v.1 w.1 - 1) + (coarseKappa2 D J₀ u.1 v.1 - 1)‖
        ≤ ‖coarseKappa2 D J₀ u.1 v.1‖ * ‖coarseKappa2 D J₀ v.1 w.1 - 1‖ + ‖coarseKappa2 D J₀ u.1 v.1 - 1‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ 1 * (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ + (((D / J₀ : ℕ) : ℝ) ^ 2)⁻¹ :=
          add_le_add (mul_le_mul hb1 h2 (norm_nonneg _) zero_le_one) h1
      _ = 2 / ((D / J₀ : ℕ) : ℝ) ^ 2 := by ring
  -- Rewrite the LHS numerator using `hgeo`!
  have hgeo' : geodesicWordMean (D / J₀) (fun x => size (FibreOf s x)) (coarseMoment hJ₀D Q₀) w4 =
      (pCell u : ℂ) * (pCell v : ℂ) * (pCell w : ℂ) *
        coarseKappa2 D J₀ u.1 v.1 * coarseKappa2 D J₀ v.1 w.1 +
      (pCell u : ℂ) * (pCell v : ℂ) ^ 2 * (pCell w : ℂ) *
        coarseKappa4 hJ₀D Q₀ u.1 v.1 w.1 v.1 := by
    simpa [w4, s, pCell] using hgeo
  have hrew : ((∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ w4 U₀ ∂coarseHaarMeasure D J₀) -
        ((pCell u * pCell v * pCell w : ℝ) : ℂ)) / ((pCell u * pCell v ^ 2 * pCell w : ℝ) : ℂ) -
        coarseKappa4 hJ₀D Q₀ u.1 v.1 w.1 v.1 =
      ((∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ w4 U₀ ∂coarseHaarMeasure D J₀) -
        geodesicWordMean (D / J₀) (fun x => size (FibreOf s x)) (coarseMoment hJ₀D Q₀) w4) /
          ((pCell u * pCell v ^ 2 * pCell w : ℝ) : ℂ) +
      (coarseKappa2 D J₀ u.1 v.1 * coarseKappa2 D J₀ v.1 w.1 - 1) / ((pCell v : ℝ) : ℂ) := by
    rw [hgeo']
    have hπu_ne : ((pCell u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hπu.ne'
    have hπv_ne : ((pCell v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hπv.ne'
    have hπw_ne : ((pCell w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hπw.ne'
    push_cast
    field_simp [hπu_ne, hπv_ne, hπw_ne]
    ring
  rw [hrew]
  have hw4_len : w4.length = 4 := rfl
  rw [hw4_len] at hmain
  calc ‖((∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ w4 U₀ ∂coarseHaarMeasure D J₀) -
          geodesicWordMean (D / J₀) (fun x => size (FibreOf s x)) (coarseMoment hJ₀D Q₀) w4) /
            ((pCell u * pCell v ^ 2 * pCell w : ℝ) : ℂ) +
        (coarseKappa2 D J₀ u.1 v.1 * coarseKappa2 D J₀ v.1 w.1 - 1) / ((pCell v : ℝ) : ℂ)‖
      ≤ ‖((∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ w4 U₀ ∂coarseHaarMeasure D J₀) -
          geodesicWordMean (D / J₀) (fun x => size (FibreOf s x)) (coarseMoment hJ₀D Q₀) w4)‖ /
            (pCell u * pCell v ^ 2 * pCell w) +
        ‖coarseKappa2 D J₀ u.1 v.1 * coarseKappa2 D J₀ v.1 w.1 - 1‖ / pCell v := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdenom_pos]
        · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπv]
    _ ≤ (wordErrBound J₀ M 4 / ((D / J₀ : ℕ) : ℝ) ^ 2) / (pCell u * pCell v ^ 2 * pCell w) +
        (2 / ((D / J₀ : ℕ) : ℝ) ^ 2) / pCell v :=
        add_le_add (div_le_div_of_nonneg_right hmain hdenom_pos.le)
          (div_le_div_of_nonneg_right hκ2_diff hπv.le)
    _ = (wordErrBound J₀ M 4 / (pCell u * pCell v ^ 2 * pCell w) + 2 / pCell v) / ((D / J₀ : ℕ) : ℝ) ^ 2 := by ring

/-! ### Section 5: Polynomial degree growth of `wordErrBound` and physical-schedule vanishing -/

/-- Polynomial-in-`J₀` upper bound for `geodesicBound J₀ M k` at any fixed degree `k`. -/
theorem geodesicBound_le_poly (M : ℝ) (hM : 1 ≤ M) :
    ∀ k : ℕ, ∃ (C : ℝ) (P : ℕ), 0 ≤ C ∧ ∀ J₀ : ℕ, 1 ≤ J₀ →
      geodesicBound J₀ M k ≤ C * (J₀ : ℝ) ^ P := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact ⟨1, 0, zero_le_one, fun _ _ => by simp [geodesicBound]⟩
    | succ k' =>
      choose Cf Pf hCf_nn hCf using fun (m : Fin k') => ih (m.val + 1) (Nat.succ_lt_succ m.isLt)
      choose Cg Pg hCg_nn hCg using fun (m : Fin k') => ih (k' - m.val) (by omega)
      let Pmax : ℕ := Finset.univ.sup (fun m : Fin k' => Pf m + Pg m) + 1
      refine ⟨M ^ (k' + 1) + ((k' + 1 : ℕ) : ℝ) * (2 * ∑ m : Fin k', Cf m * Cg m), Pmax, ?_, fun J₀ hJ₀ => ?_⟩
      · have hsum : 0 ≤ ∑ m : Fin k', Cf m * Cg m :=
          Finset.sum_nonneg fun m _ => mul_nonneg (hCf_nn m) (hCg_nn m)
        have hM0 : 0 ≤ M := by linarith
        positivity
      · rw [geodesicBound]
        have hJ1 : (1 : ℝ) ≤ J₀ := by exact_mod_cast hJ₀
        have hpow_le (a b : ℕ) (hab : a ≤ b) : (J₀ : ℝ) ^ a ≤ (J₀ : ℝ) ^ b :=
          pow_le_pow_right₀ hJ1 hab
        have hsum_le : (J₀ : ℝ) * (∑ m : Fin k', geodesicBound J₀ M (m.val + 1) * geodesicBound J₀ M (k' - m.val)) ≤
            (∑ m : Fin k', Cf m * Cg m) * (J₀ : ℝ) ^ Pmax := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_le_sum fun m _ => ?_
          have hle_exp : Pf m + Pg m + 1 ≤ Pmax :=
            Nat.add_le_add_right (Finset.le_sup (f := fun m : Fin k' => Pf m + Pg m) (Finset.mem_univ m)) 1
          calc (J₀ : ℝ) * (geodesicBound J₀ M (m.val + 1) * geodesicBound J₀ M (k' - m.val))
              ≤ (J₀ : ℝ) * ((Cf m * (J₀ : ℝ) ^ Pf m) * (Cg m * (J₀ : ℝ) ^ Pg m)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (hCf m J₀ hJ₀) (hCg m J₀ hJ₀) (geodesicBound_nonneg J₀ (by linarith) _)
                    (mul_nonneg (hCf_nn m) (by positivity))) (by positivity)
            _ = (Cf m * Cg m) * (J₀ : ℝ) ^ (Pf m + Pg m + 1) := by rw [pow_add, pow_add, pow_one]; ring
            _ ≤ (Cf m * Cg m) * (J₀ : ℝ) ^ Pmax :=
                mul_le_mul_of_nonneg_left (hpow_le _ _ hle_exp) (mul_nonneg (hCf_nn m) (hCg_nn m))
        have hMpow : M ^ (k' + 1) ≤ M ^ (k' + 1) * (J₀ : ℝ) ^ Pmax := by
          have : (1 : ℝ) ≤ (J₀ : ℝ) ^ Pmax := one_le_pow₀ hJ1
          nlinarith [pow_nonneg (show (0 : ℝ) ≤ M by linarith) (k' + 1)]
        nlinarith

/-- Polynomial-in-`J₀` upper bound for `wordErrBound J₀ M k` at any fixed degree `k`
(e.g., `k = 4, 6, 12`), showing `wordErrBound J₀ M k / n₀² = O((log D)^P / D²) = D^{-2 + o(1)}`. -/
theorem wordErrBound_le_poly (M : ℝ) (hM : 1 ≤ M) :
    ∀ k : ℕ, ∃ (C : ℝ) (P : ℕ), 0 ≤ C ∧ ∀ J₀ : ℕ, 1 ≤ J₀ → wordErrBound J₀ M k ≤ C * (J₀ : ℝ) ^ P := by
  have hgeo_poly := geodesicBound_le_poly M hM
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact ⟨0, 0, le_refl 0, fun _ _ => by simp [wordErrBound]⟩
    | succ k' =>
      choose Cf Pf hCf_nn hCf using fun (m : Fin k') => ih (m.val + 1) (Nat.succ_lt_succ m.isLt)
      choose Cg Pg hCg_nn hCg using fun (m : Fin k') => ih (k' - m.val) (by omega)
      choose Cb Pb hCb_nn hCb using fun (m : Fin k') => hgeo_poly (m.val + 1)
      let Pmax : ℕ := Finset.univ.sup (fun m : Fin k' => max (Pf m + 1) (Pb m + Pg m + 1))
      let Ctot : ℝ := ((k' + 1 : ℕ) : ℝ) * ∑ m : Fin k', 2 *
        (384 * ((m.val + 1 : ℕ) : ℝ) * ((k' - m.val : ℕ) : ℝ) * M ^ (k' + 1) +
         M ^ (k' - m.val) * Cf m + Cb m * Cg m)
      refine ⟨Ctot, Pmax, ?_, fun J₀ hJ₀ => ?_⟩
      · have hM0 : 0 ≤ M := by linarith
        have hsum : 0 ≤ ∑ m : Fin k', 2 *
            (384 * ((m.val + 1 : ℕ) : ℝ) * ((k' - m.val : ℕ) : ℝ) * M ^ (k' + 1) +
             M ^ (k' - m.val) * Cf m + Cb m * Cg m) :=
          Finset.sum_nonneg fun m _ => by
            have := hCf_nn m; have := hCg_nn m; have := hCb_nn m; positivity
        dsimp [Ctot]; positivity
      · rw [wordErrBound]
        have hJ1 : (1 : ℝ) ≤ J₀ := by exact_mod_cast hJ₀
        have hpow_le (a b : ℕ) (hab : a ≤ b) : (J₀ : ℝ) ^ a ≤ (J₀ : ℝ) ^ b :=
          pow_le_pow_right₀ hJ1 hab
        dsimp only [Ctot]
        rw [mul_assoc, Finset.sum_mul]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (Nat.cast_nonneg _)
        have hm_sup : max (Pf m + 1) (Pb m + Pg m + 1) ≤ Pmax :=
          Finset.le_sup (f := fun m : Fin k' => max (Pf m + 1) (Pb m + Pg m + 1)) (Finset.mem_univ m)
        have hP1 : Pf m + 1 ≤ Pmax := (le_max_left _ _).trans hm_sup
        have hP2 : Pb m + Pg m + 1 ≤ Pmax := (le_max_right _ _).trans hm_sup
        have h1 : 384 * ((m.val + 1 : ℕ) : ℝ) * ((k' - m.val : ℕ) : ℝ) * M ^ (k' + 1) ≤
            384 * ((m.val + 1 : ℕ) : ℝ) * ((k' - m.val : ℕ) : ℝ) * M ^ (k' + 1) * (J₀ : ℝ) ^ Pmax := by
          have : (1 : ℝ) ≤ (J₀ : ℝ) ^ Pmax := one_le_pow₀ hJ1
          have hM0 : 0 ≤ M := by linarith
          nlinarith [show (0 : ℝ) ≤ 384 * ((m.val + 1 : ℕ) : ℝ) * ((k' - m.val : ℕ) : ℝ) * M ^ (k' + 1) by positivity]
        have h2 : (J₀ : ℝ) * M ^ (k' - m.val) * wordErrBound J₀ M (m.val + 1) ≤
            M ^ (k' - m.val) * Cf m * (J₀ : ℝ) ^ Pmax := by
          have hM0 : 0 ≤ M := by linarith
          calc (J₀ : ℝ) * M ^ (k' - m.val) * wordErrBound J₀ M (m.val + 1)
              ≤ (J₀ : ℝ) * M ^ (k' - m.val) * (Cf m * (J₀ : ℝ) ^ Pf m) :=
                mul_le_mul_of_nonneg_left (hCf m J₀ hJ₀) (by positivity)
            _ = M ^ (k' - m.val) * Cf m * (J₀ : ℝ) ^ (Pf m + 1) := by rw [pow_succ]; ring
            _ ≤ M ^ (k' - m.val) * Cf m * (J₀ : ℝ) ^ Pmax :=
                mul_le_mul_of_nonneg_left (hpow_le _ _ hP1) (mul_nonneg (pow_nonneg hM0 _) (hCf_nn m))
        have h3 : (J₀ : ℝ) * geodesicBound J₀ M (m.val + 1) * wordErrBound J₀ M (k' - m.val) ≤
            Cb m * Cg m * (J₀ : ℝ) ^ Pmax := by
          have hM0 : 0 ≤ M := by linarith
          calc (J₀ : ℝ) * geodesicBound J₀ M (m.val + 1) * wordErrBound J₀ M (k' - m.val)
              ≤ (J₀ : ℝ) * (Cb m * (J₀ : ℝ) ^ Pb m) * (Cg m * (J₀ : ℝ) ^ Pg m) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hCb m J₀ hJ₀) (by positivity))
                  (hCg m J₀ hJ₀) (wordErrBound_nonneg J₀ hM0 _) (mul_nonneg (by positivity) (mul_nonneg (hCb_nn m) (by positivity)))
            _ = Cb m * Cg m * (J₀ : ℝ) ^ (Pb m + Pg m + 1) := by rw [pow_add, pow_add, pow_one]; ring
            _ ≤ Cb m * Cg m * (J₀ : ℝ) ^ Pmax :=
                mul_le_mul_of_nonneg_left (hpow_le _ _ hP2) (mul_nonneg (hCb_nn m) (hCg_nn m))
        linarith

end SixBirdsBH.Replica.Gravitational.WallFactory

