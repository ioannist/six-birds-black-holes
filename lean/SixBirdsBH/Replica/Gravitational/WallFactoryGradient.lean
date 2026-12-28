import SixBirdsBH.Replica.Gravitational.WallFactoryChart

/-! General cyclic four-index cubic gradient `physicalFourCycleGrad` on finite matrices,
retaining `cyclicCubicZ` as a building block. Proves exact factor-four reduction on cyclic
Hermitian tensors, unconditional Hermiticity, additivity over independent separated profile
terms (including two-term separated profiles), permutation / diagonal-unitary /
coarse-block-unitary equivariance, and measurability. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallFactory
open Matrix MeasureTheory
open scoped BigOperators ComplexConjugate
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.Joint
open SixBirdsBH.Replica.Scrambling
set_option maxHeartbeats 650000

local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩

section GradientAlgebra

/-- Direct four-index cubic contraction `(tensorCubicTerm κ Q)_{i,l} =
∑ j k, κ i j k l * Q i j * Q j k * Q k l`. -/
def tensorCubicTerm {I : Type*} [Fintype I] [DecidableEq I]
    (κ : I → I → I → I → ℂ) (Q : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of fun i l => ∑ j : I, ∑ k : I, κ i j k l * Q i j * Q j k * Q k l

/-- Cyclic shift of a four-index tensor by `r ∈ Fin 4`. -/
def cyclicShift4 {I : Type*} (κ : I → I → I → I → ℂ) (r : Fin 4) : I → I → I → I → ℂ :=
  match r with
  | 0 => fun i j k l => κ i j k l
  | 1 => fun i j k l => κ j k l i
  | 2 => fun i j k l => κ k l i j
  | 3 => fun i j k l => κ l i j k

/-- Reverse-conjugate of a four-index tensor. -/
def revConj4 {I : Type*} (κ : I → I → I → I → ℂ) : I → I → I → I → ℂ :=
  fun i j k l => star (κ l k j i)

/-- Symmetrized Hermitian cyclic four-cycle cubic gradient of a four-index profile tensor `κ`. -/
def physicalFourCycleGrad {I : Type*} [Fintype I] [DecidableEq I]
    (κ : I → I → I → I → ℂ) (Q : Matrix I I ℂ) : Matrix I I ℂ :=
  ((1 / 2 : ℝ) : ℂ) • ∑ r : Fin 4,
    (tensorCubicTerm (cyclicShift4 κ r) Q + (tensorCubicTerm (cyclicShift4 κ r) Q)ᴴ)

theorem tensorCubicTerm_add {I : Type*} [Fintype I] [DecidableEq I]
    (κ₁ κ₂ : I → I → I → I → ℂ) (Q : Matrix I I ℂ) :
    tensorCubicTerm (fun i j k l => κ₁ i j k l + κ₂ i j k l) Q =
      tensorCubicTerm κ₁ Q + tensorCubicTerm κ₂ Q := by
  ext i l
  simp only [tensorCubicTerm, Matrix.of_apply, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib]

theorem physicalFourCycleGrad_add {I : Type*} [Fintype I] [DecidableEq I]
    (κ₁ κ₂ : I → I → I → I → ℂ) (Q : Matrix I I ℂ) :
    physicalFourCycleGrad (fun i j k l => κ₁ i j k l + κ₂ i j k l) Q =
      physicalFourCycleGrad κ₁ Q + physicalFourCycleGrad κ₂ Q := by
  unfold physicalFourCycleGrad
  have hshift : ∀ r : Fin 4,
      cyclicShift4 (fun i j k l => κ₁ i j k l + κ₂ i j k l) r =
        fun i j k l => cyclicShift4 κ₁ r i j k l + cyclicShift4 κ₂ r i j k l := by
    intro r
    fin_cases r <;> rfl
  simp_rw [hshift, tensorCubicTerm_add, Matrix.conjTranspose_add]
  rw [← smul_add]
  congr 1
  simp_rw [add_add_add_comm, Finset.sum_add_distrib]

theorem tensorCubicTerm_conjTranspose {I : Type*} [Fintype I] [DecidableEq I]
    (κ : I → I → I → I → ℂ) {Q : Matrix I I ℂ} (hQ : Q.IsHermitian) :
    (tensorCubicTerm κ Q)ᴴ = tensorCubicTerm (revConj4 κ) Q := by
  ext i l
  simp only [Matrix.conjTranspose_apply, tensorCubicTerm, revConj4, Matrix.of_apply,
    star_sum, StarMul.star_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hQ₁ : star (Q l k) = Q k l := by
    simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Matrix I I ℂ => M k l) hQ.eq
  have hQ₂ : star (Q k j) = Q j k := by
    simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Matrix I I ℂ => M j k) hQ.eq
  have hQ₃ : star (Q j i) = Q i j := by
    simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Matrix I I ℂ => M i j) hQ.eq
  simp only [mul_assoc]
  rw [hQ₃, hQ₂, hQ₁]
  ring

theorem physicalFourCycleGrad_isHermitian {I : Type*} [Fintype I] [DecidableEq I]
    (κ : I → I → I → I → ℂ) (Q : Matrix I I ℂ) :
    (physicalFourCycleGrad κ Q).IsHermitian := by
  unfold physicalFourCycleGrad
  let S : Matrix I I ℂ := ∑ r : Fin 4,
    (tensorCubicTerm (cyclicShift4 κ r) Q + (tensorCubicTerm (cyclicShift4 κ r) Q)ᴴ)
  have hS : S.IsHermitian := by
    change Sᴴ = S
    dsimp [S]
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  change (((1 / 2 : ℝ) : ℂ) • S)ᴴ = ((1 / 2 : ℝ) : ℂ) • S
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hS.eq]

theorem physicalFourCycleGrad_factor_four {I : Type*} [Fintype I] [DecidableEq I]
    (κ : I → I → I → I → ℂ) {Q : Matrix I I ℂ} (hQ : Q.IsHermitian)
    (hcyc : ∀ i j k l, κ i j k l = κ j k l i)
    (hrev : ∀ i j k l, star (κ l k j i) = κ i j k l) :
    physicalFourCycleGrad κ Q = (4 : ℂ) • tensorCubicTerm κ Q := by
  unfold physicalFourCycleGrad
  have hsh : ∀ r : Fin 4, cyclicShift4 κ r = κ := by
    intro r
    fin_cases r
    · rfl
    · funext i j k l; exact (hcyc i j k l).symm
    · funext i j k l; exact (hcyc i j k l).trans (hcyc j k l i) |>.symm
    · funext i j k l
      exact ((hcyc i j k l).trans (hcyc j k l i)).trans (hcyc k l i j) |>.symm
  have hct : (tensorCubicTerm κ Q)ᴴ = tensorCubicTerm κ Q := by
    rw [tensorCubicTerm_conjTranspose κ hQ]
    congr 1
    funext i j k l
    exact hrev i j k l
  simp_rw [hsh, hct]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ext i l
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- Four-index tensor for a separated product of four diagonal multipliers. -/
def separatedTensor {I : Type*} (d₀ d₁ d₂ d₃ : I → ℂ) : I → I → I → I → ℂ :=
  fun i j k l => d₀ i * d₁ j * d₂ k * d₃ l

/-- Cyclic shift of separated diagonal factors matching `cyclicShift4 (separatedTensor ...) r`. -/
theorem cyclicShift4_separated {I : Type*} (d₀ d₁ d₂ d₃ : I → ℂ) (r : Fin 4) :
    cyclicShift4 (separatedTensor d₀ d₁ d₂ d₃) r =
      match r with
      | 0 => separatedTensor d₀ d₁ d₂ d₃
      | 1 => separatedTensor d₃ d₀ d₁ d₂
      | 2 => separatedTensor d₂ d₃ d₀ d₁
      | 3 => separatedTensor d₁ d₂ d₃ d₀ := by
  fin_cases r <;> funext i j k l <;>
    simp only [cyclicShift4, separatedTensor] <;> ring

/-- Finite-head sum of `M` separated four-diagonal profiles. -/
def separatedSumTensor {I : Type*} {M : ℕ} (d₀ d₁ d₂ d₃ : Fin M → I → ℂ) :
    I → I → I → I → ℂ :=
  fun i j k l => ∑ m : Fin M, separatedTensor (d₀ m) (d₁ m) (d₂ m) (d₃ m) i j k l

/-- Physical cyclic four-edge tensor `G(i,j) G(j,k) G(k,l) G(l,i) ξ(i,j,k,l)`. -/
def physicalEdgeTensor {I : Type*} (G : I → I → ℂ) (ξ : I → I → I → I → ℂ) :
    I → I → I → I → ℂ :=
  fun i j k l => G i j * G j k * G k l * G l i * ξ i j k l

private theorem diag_mul_apply {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℂ) (M : Matrix I I ℂ) (i j : I) :
    (Matrix.diagonal d * M) i j = d i * M i j := by
  rw [Matrix.mul_apply]
  have h : ∀ k : I, Matrix.diagonal d i k * M k j = if k = i then d i * M i j else 0 := fun k => by
    by_cases hki : k = i
    · subst hki; simp
    · have hik : i ≠ k := fun h => hki h.symm
      simp [hik, hki]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem mul_diag_apply {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (d : I → ℂ) (i j : I) :
    (M * Matrix.diagonal d) i j = M i j * d j := by
  rw [Matrix.mul_apply]
  have h : ∀ k : I, M i k * Matrix.diagonal d k j = if k = j then M i j * d j else 0 := fun k => by
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem tensorCubicTerm_separated_eq {I : Type*} [Fintype I] [DecidableEq I]
    (d₀ d₁ d₂ d₃ : I → ℂ) (Q : Matrix I I ℂ) :
    tensorCubicTerm (separatedTensor d₀ d₁ d₂ d₃) Q =
      Matrix.diagonal d₀ * Q * Matrix.diagonal d₁ * Q * Matrix.diagonal d₂ * Q *
        Matrix.diagonal d₃ := by
  ext i l
  simp only [tensorCubicTerm, separatedTensor, Matrix.of_apply]
  have h1 : ∀ j : I, (Matrix.diagonal d₀ * Q * Matrix.diagonal d₁) i j = d₀ i * Q i j * d₁ j :=
    fun j => by rw [mul_diag_apply, diag_mul_apply]
  have h2 : ∀ k : I, (Matrix.diagonal d₀ * Q * Matrix.diagonal d₁ * Q * Matrix.diagonal d₂) i k =
      (∑ j : I, d₀ i * Q i j * d₁ j * Q j k) * d₂ k := fun k => by
    rw [mul_diag_apply, Matrix.mul_apply]
    simp_rw [h1]
  rw [mul_diag_apply, Matrix.mul_apply]
  simp_rw [h2]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem cyclicCubicZ_diagonal_eq {I : Type*} [Fintype I] [DecidableEq I]
    (d₀ d₁ d₂ d₃ : I → ℂ) {Q : Matrix I I ℂ} (hQ : Q.IsHermitian) :
    tensorCubicTerm (separatedTensor d₀ d₁ d₂ d₃) Q +
        (tensorCubicTerm (separatedTensor d₀ d₁ d₂ d₃) Q)ᴴ =
      cyclicCubicZ (Matrix.diagonal d₀) (Matrix.diagonal d₁) (Matrix.diagonal d₂)
        (Matrix.diagonal d₃) Q := by
  rw [tensorCubicTerm_separated_eq, cyclicCubicZ]
  congr 1
  simp only [Matrix.mul_assoc, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, hQ.eq]

theorem tensorCubicTerm_finset_sum {I : Type*} [Fintype I] [DecidableEq I] {M : ℕ}
    (κ : Fin M → I → I → I → I → ℂ) (Q : Matrix I I ℂ) :
    tensorCubicTerm (fun i j k l => ∑ m : Fin M, κ m i j k l) Q =
      ∑ m : Fin M, tensorCubicTerm (κ m) Q := by
  ext i l
  simp only [tensorCubicTerm, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]
  trans (∑ j : I, ∑ m : Fin M, ∑ k : I, κ m i j k l * Q i j * Q j k * Q k l)
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact Finset.sum_comm
  · exact Finset.sum_comm

/-- Direct link between `physicalFourCycleGrad` on a finite separated sum and `cyclicCubicZ` blocks. -/
theorem physicalFourCycleGrad_separatedSum_eq {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℕ} (d₀ d₁ d₂ d₃ : Fin M → I → ℂ) {Q : Matrix I I ℂ} (hQ : Q.IsHermitian) :
    physicalFourCycleGrad (separatedSumTensor d₀ d₁ d₂ d₃) Q =
      ((1 / 2 : ℝ) : ℂ) • ∑ m : Fin M,
        (cyclicCubicZ (Matrix.diagonal (d₀ m)) (Matrix.diagonal (d₁ m))
            (Matrix.diagonal (d₂ m)) (Matrix.diagonal (d₃ m)) Q +
         cyclicCubicZ (Matrix.diagonal (d₁ m)) (Matrix.diagonal (d₂ m))
            (Matrix.diagonal (d₃ m)) (Matrix.diagonal (d₀ m)) Q +
         cyclicCubicZ (Matrix.diagonal (d₂ m)) (Matrix.diagonal (d₃ m))
            (Matrix.diagonal (d₀ m)) (Matrix.diagonal (d₁ m)) Q +
         cyclicCubicZ (Matrix.diagonal (d₃ m)) (Matrix.diagonal (d₀ m))
            (Matrix.diagonal (d₁ m)) (Matrix.diagonal (d₂ m)) Q) := by
  unfold physicalFourCycleGrad separatedSumTensor
  congr 1
  have hsum : ∀ r : Fin 4,
      tensorCubicTerm (cyclicShift4 (fun i j k l =>
        ∑ m : Fin M, separatedTensor (d₀ m) (d₁ m) (d₂ m) (d₃ m) i j k l) r) Q =
        ∑ m : Fin M, tensorCubicTerm (cyclicShift4 (separatedTensor (d₀ m) (d₁ m) (d₂ m) (d₃ m)) r) Q := by
    intro r
    have hshift : cyclicShift4 (fun i j k l =>
        ∑ m : Fin M, separatedTensor (d₀ m) (d₁ m) (d₂ m) (d₃ m) i j k l) r =
        fun i j k l => ∑ m : Fin M, cyclicShift4 (separatedTensor (d₀ m) (d₁ m) (d₂ m) (d₃ m)) r i j k l := by
      fin_cases r <;> rfl
    rw [hshift]
    exact tensorCubicTerm_finset_sum (fun m => cyclicShift4 (separatedTensor (d₀ m) (d₁ m) (d₂ m) (d₃ m)) r) Q
  simp_rw [hsum, Matrix.conjTranspose_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fin.sum_univ_four]
  simp only [cyclicShift4_separated, cyclicCubicZ_diagonal_eq _ _ _ _ hQ]
  abel

/-- Two independent separated profile terms `(a₀..a₃)` and `(b₀..b₃)` and their Hermitian reverses
enter `physicalFourCycleGrad` additively. -/
theorem physicalFourCycleGrad_two_separated_terms {I : Type*} [Fintype I] [DecidableEq I]
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : I → ℂ) :
    ∀ Q : Matrix I I ℂ,
    physicalFourCycleGrad
        (fun i j k l => separatedTensor a₀ a₁ a₂ a₃ i j k l +
          separatedTensor b₀ b₁ b₂ b₃ i j k l) Q =
      physicalFourCycleGrad (separatedTensor a₀ a₁ a₂ a₃) Q +
        physicalFourCycleGrad (separatedTensor b₀ b₁ b₂ b₃) Q :=
  fun Q => physicalFourCycleGrad_add (separatedTensor a₀ a₁ a₂ a₃) (separatedTensor b₀ b₁ b₂ b₃) Q

end GradientAlgebra

section EquivarianceAndMeasurability

/-- Permutation matrix `P_π` on `Fin D` acting on the left by `(P_π Q)_i = Q_{π⁻¹ i}`. -/
def permMatrix {D : ℕ} (π : Equiv.Perm (Fin D)) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j => if π j = i then 1 else 0

theorem permMatrix_mul_apply {D : ℕ} (π : Equiv.Perm (Fin D))
    (A : Matrix (Fin D) (Fin D) ℂ) (i j : Fin D) :
    (permMatrix π * A) i j = A (π.symm i) j := by
  rw [Matrix.mul_apply]
  have h : ∀ k : Fin D, permMatrix π i k * A k j = if k = π.symm i then A k j else 0 := fun k => by
    simp only [permMatrix, Matrix.of_apply]
    by_cases hk : k = π.symm i
    · subst hk; simp
    · have hne : π k ≠ i := fun he => hk (π.symm_apply_eq.mpr he.symm).symm
      simp [hk, hne]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem mul_permMatrix_conjTranspose_apply {D : ℕ} (π : Equiv.Perm (Fin D))
    (A : Matrix (Fin D) (Fin D) ℂ) (i j : Fin D) :
    (A * (permMatrix π)ᴴ) i j = A i (π.symm j) := by
  rw [Matrix.mul_apply]
  have h : ∀ k : Fin D, A i k * (permMatrix π)ᴴ k j = if k = π.symm j then A i k else 0 := fun k => by
    simp only [Matrix.conjTranspose_apply, permMatrix, Matrix.of_apply]
    by_cases hk : k = π.symm j
    · subst hk; simp
    · have hne : π k ≠ j := fun he => hk (π.symm_apply_eq.mpr he.symm).symm
      simp [hk, hne]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem permMatrix_conj_apply {D : ℕ} (π : Equiv.Perm (Fin D))
    (A : Matrix (Fin D) (Fin D) ℂ) (i j : Fin D) :
    (permMatrix π * A * (permMatrix π)ᴴ) i j = A (π.symm i) (π.symm j) := by
  rw [mul_permMatrix_conjTranspose_apply, permMatrix_mul_apply]

theorem tensorCubicTerm_perm_conj {D : ℕ} (π : Equiv.Perm (Fin D))
    (κ : Fin D → Fin D → Fin D → Fin D → ℂ) (Q : Matrix (Fin D) (Fin D) ℂ) :
    permMatrix π * tensorCubicTerm κ Q * (permMatrix π)ᴴ =
      tensorCubicTerm (fun i j k l => κ (π.symm i) (π.symm j) (π.symm k) (π.symm l))
        (permMatrix π * Q * (permMatrix π)ᴴ) := by
  ext i l
  rw [permMatrix_conj_apply]
  simp only [tensorCubicTerm, Matrix.of_apply, permMatrix_conj_apply]
  rw [← Equiv.sum_comp π.symm (fun j => ∑ k : Fin D,
    κ (π.symm i) j k (π.symm l) * Q (π.symm i) j * Q j k * Q k (π.symm l))]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (Equiv.sum_comp π.symm (fun k =>
    κ (π.symm i) (π.symm j) k (π.symm l) * Q (π.symm i) (π.symm j) * Q (π.symm j) k *
      Q k (π.symm l))).symm

theorem physicalFourCycleGrad_perm_conj {D : ℕ} (π : Equiv.Perm (Fin D))
    (κ : Fin D → Fin D → Fin D → Fin D → ℂ) (Q : Matrix (Fin D) (Fin D) ℂ) :
    permMatrix π * physicalFourCycleGrad κ Q * (permMatrix π)ᴴ =
      physicalFourCycleGrad (fun i j k l => κ (π.symm i) (π.symm j) (π.symm k) (π.symm l))
        (permMatrix π * Q * (permMatrix π)ᴴ) := by
  unfold physicalFourCycleGrad
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hr : cyclicShift4 (fun i j k l => κ (π.symm i) (π.symm j) (π.symm k) (π.symm l)) r =
      fun i j k l => cyclicShift4 κ r (π.symm i) (π.symm j) (π.symm k) (π.symm l) := by
    fin_cases r <;> rfl
  rw [hr, Matrix.mul_add, Matrix.add_mul, tensorCubicTerm_perm_conj]
  congr 1
  have hc : permMatrix π * (tensorCubicTerm (cyclicShift4 κ r) Q)ᴴ * (permMatrix π)ᴴ =
      (permMatrix π * tensorCubicTerm (cyclicShift4 κ r) Q * (permMatrix π)ᴴ)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hc, tensorCubicTerm_perm_conj]

theorem tensorCubicTerm_diagUnitary_conj {I : Type*} [Fintype I] [DecidableEq I]
    {u : I → ℂ} (hu : ∀ i, star (u i) * u i = 1)
    (κ : I → I → I → I → ℂ) (Q : Matrix I I ℂ) :
    Matrix.diagonal u * tensorCubicTerm κ Q * (Matrix.diagonal u)ᴴ =
      tensorCubicTerm κ (Matrix.diagonal u * Q * (Matrix.diagonal u)ᴴ) := by
  have hconj : ∀ (M : Matrix I I ℂ) (a b : I),
      (Matrix.diagonal u * M * (Matrix.diagonal u)ᴴ) a b = u a * M a b * star (u b) := by
    intro M a b
    rw [Matrix.diagonal_conjTranspose, mul_diag_apply, diag_mul_apply]
    rfl
  ext i l
  rw [hconj]
  simp only [tensorCubicTerm, Matrix.of_apply, hconj, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  calc u i * (κ i j k l * Q i j * Q j k * Q k l) * star (u l)
      = κ i j k l * (u i * Q i j) * (star (u j) * u j) * Q j k * (star (u k) * u k) *
          (Q k l * star (u l)) := by
        rw [hu j, hu k]; ring
    _ = κ i j k l * (u i * Q i j * star (u j)) * (u j * Q j k * star (u k)) *
          (u k * Q k l * star (u l)) := by ring

theorem physicalFourCycleGrad_diagUnitary_conj {I : Type*} [Fintype I] [DecidableEq I]
    {u : I → ℂ} (hu : ∀ i, star (u i) * u i = 1)
    (κ : I → I → I → I → ℂ) (Q : Matrix I I ℂ) :
    Matrix.diagonal u * physicalFourCycleGrad κ Q * (Matrix.diagonal u)ᴴ =
      physicalFourCycleGrad κ (Matrix.diagonal u * Q * (Matrix.diagonal u)ᴴ) := by
  unfold physicalFourCycleGrad
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_add, Matrix.add_mul, tensorCubicTerm_diagUnitary_conj hu]
  congr 1
  have hc : Matrix.diagonal u * (tensorCubicTerm (cyclicShift4 κ r) Q)ᴴ * (Matrix.diagonal u)ᴴ =
      (Matrix.diagonal u * tensorCubicTerm (cyclicShift4 κ r) Q * (Matrix.diagonal u)ᴴ)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hc, tensorCubicTerm_diagUnitary_conj hu]

/-- Coarse-block unitary equivariance when `κ` factors through old coarse blocks `α ∈ Fin J₀`. -/
theorem tensorCubicTerm_coarseBlock_conj {D J₀ : ℕ} (hJ₀D : J₀ ∣ D)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    (κ₀ : Fin J₀ → Fin J₀ → Fin J₀ → Fin J₀ → ℂ) (Q : Matrix (Fin D) (Fin D) ℂ) :
    let e := coarseEquiv hJ₀D
    let U := coarseBlockMatrix hJ₀D U₀
    let κ : Fin D → Fin D → Fin D → Fin D → ℂ :=
      fun i j k l => κ₀ (e.symm i).1 (e.symm j).1 (e.symm k).1 (e.symm l).1
    U * tensorCubicTerm κ Q * Uᴴ = tensorCubicTerm κ (U * Q * Uᴴ) := by
  intro e U κ
  let ind (α : Fin J₀) (i : Fin D) : ℂ := if (e.symm i).1 = α then 1 else 0
  let P (α : Fin J₀) : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal (ind α)
  have hUP : ∀ α : Fin J₀, U * P α = P α * U := by
    intro α
    ext i j
    simp only [P, ind, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases hij : (e.symm i).1 = (e.symm j).1
    · simp [hij]
    · have hU0 : U i j = 0 := by
        simp only [U, coarseBlockMatrix, Matrix.submatrix_apply, Matrix.of_apply]
        exact if_neg hij
      simp [hU0]
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin D) ℂ := coarseBlockMatrix_mem_unitary hJ₀D U₀
  have hU_unit : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hdecomp : ∀ M : Matrix (Fin D) (Fin D) ℂ,
      tensorCubicTerm κ M = ∑ a : Fin J₀, ∑ b : Fin J₀, ∑ c : Fin J₀, ∑ d : Fin J₀,
        κ₀ a b c d • (P a * M * P b * M * P c * M * P d) := by
    intro M
    ext i l
    simp only [tensorCubicTerm, κ, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hsep : ∀ a b c d : Fin J₀,
        (P a * M * P b * M * P c * M * P d) i l =
          ∑ j : Fin D, ∑ k : Fin D,
            separatedTensor (ind a) (ind b) (ind c) (ind d) i j k l * M i j * M j k * M k l := by
      intro a b c d
      have h := congrArg (fun X : Matrix (Fin D) (Fin D) ℂ => X i l)
        (tensorCubicTerm_separated_eq (ind a) (ind b) (ind c) (ind d) M)
      simpa [P, tensorCubicTerm, Matrix.of_apply] using h.symm
    simp_rw [hsep, Finset.mul_sum]
    have h1 : ∀ j : Fin D,
        (∑ k : Fin D, ∑ a : Fin J₀, ∑ b : Fin J₀, ∑ c : Fin J₀, ∑ d : Fin J₀,
          κ₀ a b c d * (separatedTensor (ind a) (ind b) (ind c) (ind d) i j k l *
            M i j * M j k * M k l)) =
          ∑ a : Fin J₀, ∑ b : Fin J₀, ∑ c : Fin J₀, ∑ d : Fin J₀, ∑ k : Fin D,
            κ₀ a b c d * (separatedTensor (ind a) (ind b) (ind c) (ind d) i j k l *
              M i j * M j k * M k l) := by
      intro j
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      exact Finset.sum_comm
    have hswap : (∑ j : Fin D, ∑ a : Fin J₀, ∑ b : Fin J₀, ∑ c : Fin J₀, ∑ d : Fin J₀,
        ∑ k : Fin D, κ₀ a b c d * (separatedTensor (ind a) (ind b) (ind c) (ind d) i j k l *
          M i j * M j k * M k l)) =
        ∑ a : Fin J₀, ∑ b : Fin J₀, ∑ c : Fin J₀, ∑ d : Fin J₀,
          ∑ j : Fin D, ∑ k : Fin D, κ₀ a b c d * (separatedTensor (ind a) (ind b) (ind c) (ind d) i j k l *
            M i j * M j k * M k l) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      exact Finset.sum_comm
    rw [← hswap]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← h1 j]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [separatedTensor, ind]
    rw [Finset.sum_eq_single_of_mem (e.symm i).1 (Finset.mem_univ _)
      (fun a _ ha => by simp [ha.symm])]
    rw [Finset.sum_eq_single_of_mem (e.symm j).1 (Finset.mem_univ _)
      (fun b _ hb => by simp [hb.symm])]
    rw [Finset.sum_eq_single_of_mem (e.symm k).1 (Finset.mem_univ _)
      (fun c _ hc => by simp [hc.symm])]
    rw [Finset.sum_eq_single_of_mem (e.symm l).1 (Finset.mem_univ _)
      (fun d _ hd => by simp [hd.symm])]
    simp [mul_assoc]
  rw [hdecomp Q, hdecomp (U * Q * Uᴴ), Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hPU_H : P d * Uᴴ = Uᴴ * P d := by
    have h1 := congrArg Matrix.conjTranspose (hUP d)
    have hPd : (P d)ᴴ = P d := by
      ext p q
      simp only [P, ind, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hqp : q ≠ p := fun h => hpq h.symm
        simp [hpq, hqp]
    simpa [Matrix.conjTranspose_mul, hPd] using h1
  calc U * (P a * Q * P b * Q * P c * Q * P d) * Uᴴ
      = (U * P a) * Q * (1 * P b) * Q * (1 * P c) * Q * (P d * Uᴴ) := by
          simp only [Matrix.one_mul, Matrix.mul_assoc]
    _ = (P a * U) * Q * ((Uᴴ * U) * P b) * Q * ((Uᴴ * U) * P c) * Q * (Uᴴ * P d) := by
          rw [hUP a, ← hU_unit, hPU_H]
    _ = P a * (U * Q * Uᴴ) * (U * P b) * Q * (Uᴴ * (U * P c)) * Q * Uᴴ * P d := by
          simp only [Matrix.mul_assoc]
    _ = P a * (U * Q * Uᴴ) * P b * (U * Q * Uᴴ) * P c * (U * Q * Uᴴ) * P d := by
          rw [hUP b, hUP c]
          simp only [Matrix.mul_assoc]

theorem physicalFourCycleGrad_coarseBlock_conj {D J₀ : ℕ} (hJ₀D : J₀ ∣ D)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    (κ₀ : Fin J₀ → Fin J₀ → Fin J₀ → Fin J₀ → ℂ) (Q : Matrix (Fin D) (Fin D) ℂ) :
    let e := coarseEquiv hJ₀D
    let U := coarseBlockMatrix hJ₀D U₀
    let κ : Fin D → Fin D → Fin D → Fin D → ℂ :=
      fun i j k l => κ₀ (e.symm i).1 (e.symm j).1 (e.symm k).1 (e.symm l).1
    U * physicalFourCycleGrad κ Q * Uᴴ = physicalFourCycleGrad κ (U * Q * Uᴴ) := by
  intro e U κ
  unfold physicalFourCycleGrad
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  let κr₀ : Fin J₀ → Fin J₀ → Fin J₀ → Fin J₀ → ℂ := cyclicShift4 κ₀ r
  have hr : cyclicShift4 κ r =
      fun i j k l => κr₀ (e.symm i).1 (e.symm j).1 (e.symm k).1 (e.symm l).1 := by
    fin_cases r <;> rfl
  rw [hr, Matrix.mul_add, Matrix.add_mul, tensorCubicTerm_coarseBlock_conj hJ₀D U₀ κr₀ Q]
  congr 1
  have hc : U * (tensorCubicTerm (fun i j k l =>
        κr₀ (e.symm i).1 (e.symm j).1 (e.symm k).1 (e.symm l).1) Q)ᴴ * Uᴴ =
      (U * tensorCubicTerm (fun i j k l =>
        κr₀ (e.symm i).1 (e.symm j).1 (e.symm k).1 (e.symm l).1) Q * Uᴴ)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hc, tensorCubicTerm_coarseBlock_conj hJ₀D U₀ κr₀ Q]

/-- Block-diagonal product identity on `Σ u, E u`. -/
theorem diagBlocks_mul {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (f g : ∀ u, Matrix (E u) (E u) ℂ) :
    diagBlocks f * diagBlocks g = diagBlocks (fun u => f u * g u) := by
  ext ⟨u, i⟩ ⟨v, j⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  simp only [diagBlocks, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceDIte, cast_eq, Matrix.mul_apply]
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
    · simp only [↓reduceDIte, cast_eq]
    · intro w _ hwu
      have huw : u ≠ w := fun h => hwu h.symm
      simp [huw]
  · simp only [huv, ↓reduceDIte]
    refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases huw : u = w
    · subst huw
      simp [huv]
    · simp [huw]

/-- Block-diagonal conjugate transpose identity on `Σ u, E u`. -/
theorem diagBlocks_conjTranspose {C : Type*} [DecidableEq C]
    {E : C → Type*} (f : ∀ u, Matrix (E u) (E u) ℂ) :
    (diagBlocks f)ᴴ = diagBlocks (fun u => (f u)ᴴ) := by
  ext ⟨u, i⟩ ⟨v, j⟩
  simp only [Matrix.conjTranspose_apply, diagBlocks, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := fun h => huv h.symm
    simp [huv, hvu]

/-- Block-diagonal identity matrix on `Σ u, E u`. -/
theorem diagBlocks_one {C : Type*} [DecidableEq C]
    {E : C → Type*} [∀ u, DecidableEq (E u)] :
    diagBlocks (fun u => (1 : Matrix (E u) (E u) ℂ)) = 1 := by
  ext ⟨u, i⟩ ⟨v, j⟩
  simp only [diagBlocks, Matrix.of_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv]

/-- Variable-size joint-block unitary `diagBlocks (fun u => (V u).val)` is unitary on `Σ u, E u`. -/
theorem diagBlocks_mem_unitary {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (V : ∀ u, Matrix.unitaryGroup (E u) ℂ) :
    diagBlocks (fun u => (V u).val) ∈ Matrix.unitaryGroup (Σ u, E u) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (diagBlocks (fun u => (V u).val))ᴴ * diagBlocks (fun u => (V u).val) = 1
  rw [diagBlocks_conjTranspose, diagBlocks_mul]
  have h1 : (fun u => (V u).valᴴ * (V u).val) = fun u => (1 : Matrix (E u) (E u) ℂ) := by
    funext u
    exact Matrix.mem_unitaryGroup_iff'.mp (V u).property
  rw [h1, diagBlocks_one]

/-- Block-diagonal conjugation of a block matrix acts on each `(u, v)` block by `V_u A_{uv} V_v*`. -/
theorem rows_diagBlocks_conj {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (f g : ∀ u, Matrix (E u) (E u) ℂ) (A : Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) :
    rows (diagBlocks f * A * diagBlocks g) u v = f u * rows A u v * g v := by
  ext i j
  simp only [rows, Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_sigma,
    diagBlocks, Matrix.of_apply]
  rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
  · simp only [↓reduceDIte, cast_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
    · simp only [↓reduceDIte, cast_eq]
    · intro w _ hwu
      have huw : u ≠ w := fun h => hwu h.symm
      simp [huw]
  · intro w _ hwv
    simp [hwv]

/-- General variable-size block-diagonal unitary equivariance of `tensorCubicTerm` on `Σ u, E u`
whenever `κ` factors through cell labels `Sigma.fst`. -/
theorem tensorCubicTerm_blockUnitary_conj {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (V : ∀ u, Matrix.unitaryGroup (E u) ℂ)
    (κ₀ : C → C → C → C → ℂ) (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ) :
    let U := diagBlocks (fun u => (V u).val)
    let κ : (Σ u, E u) → (Σ u, E u) → (Σ u, E u) → (Σ u, E u) → ℂ :=
      fun p q r s => κ₀ p.1 q.1 r.1 s.1
    U * tensorCubicTerm κ Q * Uᴴ = tensorCubicTerm κ (U * Q * Uᴴ) := by
  intro U κ
  let ind (a : C) (p : Σ u, E u) : ℂ := if p.1 = a then 1 else 0
  let P (a : C) : Matrix (Σ u, E u) (Σ u, E u) ℂ := Matrix.diagonal (ind a)
  have hUP : ∀ a : C, U * P a = P a * U := by
    intro a
    ext p q
    rw [mul_diag_apply, diag_mul_apply]
    simp only [ind]
    by_cases hpq : p.1 = q.1
    · simp [hpq]
    · have hU0 : U p q = 0 := by simp [U, diagBlocks, hpq]
      simp [hU0]
  have hU_unit : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (diagBlocks_mem_unitary V)
  have hdecomp : ∀ M : Matrix (Σ u, E u) (Σ u, E u) ℂ,
      tensorCubicTerm κ M = ∑ a : C, ∑ b : C, ∑ c : C, ∑ d : C,
        κ₀ a b c d • (P a * M * P b * M * P c * M * P d) := by
    intro M
    ext p s
    simp only [tensorCubicTerm, κ, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hsep : ∀ a b c d : C,
        (P a * M * P b * M * P c * M * P d) p s =
          ∑ q : Σ u, E u, ∑ r : Σ u, E u,
            separatedTensor (ind a) (ind b) (ind c) (ind d) p q r s * M p q * M q r * M r s := by
      intro a b c d
      have h := congrArg (fun X : Matrix (Σ u, E u) (Σ u, E u) ℂ => X p s)
        (tensorCubicTerm_separated_eq (ind a) (ind b) (ind c) (ind d) M)
      simpa [P, tensorCubicTerm, Matrix.of_apply] using h.symm
    simp_rw [hsep, Finset.mul_sum]
    have h1 : ∀ q : Σ u, E u,
        (∑ r : Σ u, E u, ∑ a : C, ∑ b : C, ∑ c : C, ∑ d : C,
          κ₀ a b c d * (separatedTensor (ind a) (ind b) (ind c) (ind d) p q r s *
            M p q * M q r * M r s)) =
          ∑ a : C, ∑ b : C, ∑ c : C, ∑ d : C, ∑ r : Σ u, E u,
            κ₀ a b c d * (separatedTensor (ind a) (ind b) (ind c) (ind d) p q r s *
              M p q * M q r * M r s) := by
      intro q
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      exact Finset.sum_comm
    have hswap : (∑ q : Σ u, E u, ∑ a : C, ∑ b : C, ∑ c : C, ∑ d : C,
        ∑ r : Σ u, E u, κ₀ a b c d * (separatedTensor (ind a) (ind b) (ind c) (ind d) p q r s *
          M p q * M q r * M r s)) =
        ∑ a : C, ∑ b : C, ∑ c : C, ∑ d : C,
          ∑ q : Σ u, E u, ∑ r : Σ u, E u, κ₀ a b c d * (separatedTensor (ind a) (ind b) (ind c) (ind d) p q r s *
            M p q * M q r * M r s) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      exact Finset.sum_comm
    rw [← hswap]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← h1 q]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [separatedTensor, ind]
    rw [Finset.sum_eq_single_of_mem p.1 (Finset.mem_univ _) (fun a _ ha => by simp [ha.symm])]
    rw [Finset.sum_eq_single_of_mem q.1 (Finset.mem_univ _) (fun b _ hb => by simp [hb.symm])]
    rw [Finset.sum_eq_single_of_mem r.1 (Finset.mem_univ _) (fun c _ hc => by simp [hc.symm])]
    rw [Finset.sum_eq_single_of_mem s.1 (Finset.mem_univ _) (fun d _ hd => by simp [hd.symm])]
    simp [mul_assoc]
  rw [hdecomp Q, hdecomp (U * Q * Uᴴ), Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hPU_H : P d * Uᴴ = Uᴴ * P d := by
    have h1 := congrArg Matrix.conjTranspose (hUP d)
    have hPd : (P d)ᴴ = P d := by
      ext x y
      simp only [P, ind, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hyx : y ≠ x := fun h => hxy h.symm
        simp [hxy, hyx]
    simpa [Matrix.conjTranspose_mul, hPd] using h1
  calc U * (P a * Q * P b * Q * P c * Q * P d) * Uᴴ
      = (U * P a) * Q * (1 * P b) * Q * (1 * P c) * Q * (P d * Uᴴ) := by
          simp only [Matrix.one_mul, Matrix.mul_assoc]
    _ = (P a * U) * Q * ((Uᴴ * U) * P b) * Q * ((Uᴴ * U) * P c) * Q * (Uᴴ * P d) := by
          rw [hUP a, ← hU_unit, hPU_H]
    _ = P a * (U * Q * Uᴴ) * (U * P b) * Q * (Uᴴ * (U * P c)) * Q * Uᴴ * P d := by
          simp only [Matrix.mul_assoc]
    _ = P a * (U * Q * Uᴴ) * P b * (U * Q * Uᴴ) * P c * (U * Q * Uᴴ) * P d := by
          rw [hUP b, hUP c]
          simp only [Matrix.mul_assoc]

/-- General variable-size block-diagonal unitary equivariance of `physicalFourCycleGrad` on `Σ u, E u`. -/
theorem physicalFourCycleGrad_blockUnitary_conj {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (V : ∀ u, Matrix.unitaryGroup (E u) ℂ)
    (κ₀ : C → C → C → C → ℂ) (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ) :
    let U := diagBlocks (fun u => (V u).val)
    let κ : (Σ u, E u) → (Σ u, E u) → (Σ u, E u) → (Σ u, E u) → ℂ :=
      fun p q r s => κ₀ p.1 q.1 r.1 s.1
    U * physicalFourCycleGrad κ Q * Uᴴ = physicalFourCycleGrad κ (U * Q * Uᴴ) := by
  intro U κ
  unfold physicalFourCycleGrad
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  let κr₀ : C → C → C → C → ℂ := cyclicShift4 κ₀ r
  have hr : cyclicShift4 κ r = fun p q t w => κr₀ p.1 q.1 t.1 w.1 := by
    fin_cases r <;> rfl
  rw [hr, Matrix.mul_add, Matrix.add_mul, tensorCubicTerm_blockUnitary_conj V κr₀ Q]
  congr 1
  have hc : U * (tensorCubicTerm (fun p q t w => κr₀ p.1 q.1 t.1 w.1) Q)ᴴ * Uᴴ =
      (U * tensorCubicTerm (fun p q t w => κr₀ p.1 q.1 t.1 w.1) Q * Uᴴ)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hc, tensorCubicTerm_blockUnitary_conj V κr₀ Q]

/-- Variable-size joint-block unitary matrix `V = ⊕_u V_u` transported onto `Fin D` along any
partition `s : Fin D → C`. -/
def jointBlockUnitary {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (s : Fin D → C) (V : ∀ u : C, Matrix.unitaryGroup (FibreOf s u) ℂ) :
    Matrix (Fin D) (Fin D) ℂ :=
  unblocks s (diagBlocks (fun u => (V u).val))

theorem jointBlockUnitary_mem_unitary {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (s : Fin D → C) (V : ∀ u : C, Matrix.unitaryGroup (FibreOf s u) ℂ) :
    jointBlockUnitary s V ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hU := Matrix.mem_unitaryGroup_iff'.mp (diagBlocks_mem_unitary V)
  change (jointBlockUnitary s V)ᴴ * jointBlockUnitary s V = 1
  ext i j
  simp only [jointBlockUnitary, unblocks, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, Matrix.one_apply]
  have hsum := Equiv.sum_comp (rankEquiv s).symm (fun p =>
    star (diagBlocks (fun u => (V u).val) p ((rankEquiv s).symm i)) *
      diagBlocks (fun u => (V u).val) p ((rankEquiv s).symm j))
  rw [hsum]
  have hmul : ∑ p : Σ u : C, FibreOf s u,
      star (diagBlocks (fun u => (V u).val) p ((rankEquiv s).symm i)) *
        diagBlocks (fun u => (V u).val) p ((rankEquiv s).symm j) =
      ((diagBlocks (fun u => (V u).val))ᴴ * diagBlocks (fun u => (V u).val))
        ((rankEquiv s).symm i) ((rankEquiv s).symm j) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hmul]
  have hU' : (diagBlocks (fun u => (V u).val))ᴴ * diagBlocks (fun u => (V u).val) = 1 := hU
  rw [hU', Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (rankEquiv s).symm i ≠ (rankEquiv s).symm j := fun h => hij ((rankEquiv s).symm.injective h)
    simp [hij, hne]

/-- Exact variable-size joint-block unitary equivariance of `physicalFourCycleGrad` on `Fin D`
for any partition `s : Fin D → C` and cell-constant coefficient tensor `κ`. -/
theorem physicalFourCycleGrad_jointBlock_conj {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (s : Fin D → C) (V : ∀ u : C, Matrix.unitaryGroup (FibreOf s u) ℂ)
    (κ₀ : C → C → C → C → ℂ) (Q : Matrix (Fin D) (Fin D) ℂ) :
    let U := jointBlockUnitary s V
    let κ : Fin D → Fin D → Fin D → Fin D → ℂ := fun i j k l => κ₀ (s i) (s j) (s k) (s l)
    U * physicalFourCycleGrad κ Q * Uᴴ = physicalFourCycleGrad κ (U * Q * Uᴴ) := by
  intro U κ
  let e := rankEquiv s
  have he_fst : ∀ i : Fin D, (e.symm i).1 = s i := fun i => by
    have h := e.apply_symm_apply i
    have h2 : s (e (e.symm i)) = (e.symm i).1 := (e.symm i).2.property
    rw [h] at h2
    exact h2.symm
  have hsub_mul : ∀ A B : Matrix (Σ u, FibreOf s u) (Σ u, FibreOf s u) ℂ,
      unblocks s A * unblocks s B = unblocks s (A * B) := fun A B => by
    ext i j
    simp only [unblocks, Matrix.mul_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e.symm (fun p => A (e.symm i) p * B p (e.symm j))
  have hsub_ct : ∀ A : Matrix (Σ u, FibreOf s u) (Σ u, FibreOf s u) ℂ,
      (unblocks s A)ᴴ = unblocks s Aᴴ := fun A => by
    ext i j; rfl
  have hsub_tct : ∀ (f₀ : C → C → C → C → ℂ) (M : Matrix (Σ u, FibreOf s u) (Σ u, FibreOf s u) ℂ),
      tensorCubicTerm (fun i j k l => f₀ (s i) (s j) (s k) (s l)) (unblocks s M) =
        unblocks s (tensorCubicTerm (fun p q r w => f₀ p.1 q.1 r.1 w.1) M) := by
    intro f₀ M
    ext i l
    simp only [tensorCubicTerm, unblocks, Matrix.of_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [e]
    rw [he_fst i, he_fst l, he_fst q, he_fst r]
  have hsub_grad : ∀ M : Matrix (Σ u, FibreOf s u) (Σ u, FibreOf s u) ℂ,
      physicalFourCycleGrad κ (unblocks s M) =
        unblocks s (physicalFourCycleGrad (fun p q r w => κ₀ p.1 q.1 r.1 w.1) M) := by
    intro M
    unfold physicalFourCycleGrad
    have hsmul : ∀ (c : ℂ) (A : Matrix (Σ u, FibreOf s u) (Σ u, FibreOf s u) ℂ),
        c • unblocks s A = unblocks s (c • A) := fun c A => by ext i j; rfl
    have hsum : ∀ (g : Fin 4 → Matrix (Σ u, FibreOf s u) (Σ u, FibreOf s u) ℂ),
        (∑ r : Fin 4, unblocks s (g r)) = unblocks s (∑ r : Fin 4, g r) := fun g => by
      ext i j; simp [unblocks, Matrix.sum_apply]
    have hadd : ∀ (A B : Matrix (Σ u, FibreOf s u) (Σ u, FibreOf s u) ℂ),
        unblocks s A + unblocks s B = unblocks s (A + B) := fun A B => by ext i j; rfl
    rw [← hsmul, ← hsum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr1 : cyclicShift4 κ r = fun i j k l => cyclicShift4 κ₀ r (s i) (s j) (s k) (s l) := by
      fin_cases r <;> rfl
    have hr2 : cyclicShift4 (fun p q t w : Σ u, FibreOf s u => κ₀ p.1 q.1 t.1 w.1) r =
        fun p q t w : Σ u, FibreOf s u => cyclicShift4 κ₀ r p.1 q.1 t.1 w.1 := by
      fin_cases r <;> rfl
    rw [hr1, hr2, hsub_tct, hsub_ct, hadd]
  have hQeq : Q = unblocks s (asBlocks s Q) := (unblocks_asBlocks s Q).symm
  conv_lhs => rw [hQeq]
  conv_rhs => rw [hQeq]
  dsimp only [U, jointBlockUnitary]
  rw [hsub_grad, hsub_ct, hsub_mul, hsub_mul, hsub_mul, hsub_mul, hsub_grad]
  congr 1
  exact physicalFourCycleGrad_blockUnitary_conj V κ₀ (asBlocks s Q)

/-- Specialization of `physicalFourCycleGrad_jointBlock_conj` to new-cell-constant tensors
`κ_new : Fin J → Fin J → Fin J → Fin J → ℂ` on the joint partition `s = jointSlot D J₀ J hJ₀ hJ perm`. -/
theorem physicalFourCycleGrad_newCell_conj {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D))
    (V : ∀ u : Fin J₀ × Fin J, Matrix.unitaryGroup (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) ℂ)
    (κ_new : Fin J → Fin J → Fin J → Fin J → ℂ) (Q : Matrix (Fin D) (Fin D) ℂ) :
    let s := jointSlot D J₀ J hJ₀ hJ perm
    let U := jointBlockUnitary s V
    let κ : Fin D → Fin D → Fin D → Fin D → ℂ :=
      fun i j k l => κ_new (s i).2 (s j).2 (s k).2 (s l).2
    U * physicalFourCycleGrad κ Q * Uᴴ = physicalFourCycleGrad κ (U * Q * Uᴴ) :=
  physicalFourCycleGrad_jointBlock_conj (jointSlot D J₀ J hJ₀ hJ perm) V
    (fun u v w z => κ_new u.2 v.2 w.2 z.2) Q

/-- Joint-block unitary invariance of `projCoeff`, `projCurve` and equivariance of `projTang`,
`chartBlocks` on `Σ u, E u`. -/
theorem projCoeff_blockUnitary_conj {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] (D : ℝ)
    (V : ∀ u, Matrix.unitaryGroup (E u) ℂ)
    (Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) :
    let U := diagBlocks (fun u => (V u).val)
    projCoeff E D (U * Q * Uᴴ) (U * Z * Uᴴ) u v = projCoeff E D Q Z u v := by
  intro U
  unfold projCoeff
  split_ifs
  · congr 1
    simp only [U, diagBlocks_conjTranspose, rows_diagBlocks_conj, hsInner]
    have hVu : (V u).valᴴ * (V u).val = 1 := Matrix.mem_unitaryGroup_iff'.mp (V u).property
    have hVv : (V v).valᴴ * (V v).val = 1 := Matrix.mem_unitaryGroup_iff'.mp (V v).property
    calc Matrix.trace (((V u).val * rows Q u v * (V v).valᴴ)ᴴ * ((V u).val * rows Z u v * (V v).valᴴ))
        = ((V v).val * (rows Q u v)ᴴ * ((V u).valᴴ * (V u).val) * rows Z u v * (V v).valᴴ).trace := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = ((V v).val * ((rows Q u v)ᴴ * rows Z u v) * (V v).valᴴ).trace := by
            rw [hVu]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = ((V v).valᴴ * (V v).val * ((rows Q u v)ᴴ * rows Z u v)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = ((rows Q u v)ᴴ * rows Z u v).trace := by rw [hVv, Matrix.one_mul]
  · rfl

theorem projTang_blockUnitary_conj {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] (D : ℝ)
    (V : ∀ u, Matrix.unitaryGroup (E u) ℂ)
    (Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) :
    let U := diagBlocks (fun u => (V u).val)
    projTang E D (U * Q * Uᴴ) (U * Z * Uᴴ) = U * projTang E D Q Z * Uᴴ := by
  intro U
  ext ⟨u, i⟩ ⟨v, j⟩
  have hpc := projCoeff_blockUnitary_conj D V Q Z u v
  have h1 := congrArg (fun M : Matrix (E u) (E v) ℂ => M i j)
    (rows_diagBlocks_conj (fun w => (V w).val) (fun w => (V w).valᴴ) (projTang E D Q Z) u v)
  have h2 := congrArg (fun M : Matrix (E u) (E v) ℂ => M i j)
    (rows_diagBlocks_conj (fun w => (V w).val) (fun w => (V w).valᴴ) Z u v)
  have h3 := congrArg (fun M : Matrix (E u) (E v) ℂ => M i j)
    (rows_diagBlocks_conj (fun w => (V w).val) (fun w => (V w).valᴴ) Q u v)
  simp only [rows, Matrix.submatrix_apply] at h1 h2 h3
  dsimp only [U] at hpc ⊢
  rw [diagBlocks_conjTranspose] at hpc ⊢
  rw [h1]
  conv_lhs => unfold projTang
  simp only [Matrix.of_apply]
  by_cases hcond : u ≠ v ∧ 0 < prescribedMass E D u v
  · rw [if_pos hcond, hpc, h2, h3]
    have hrow : (projTang E D Q Z).submatrix (Sigma.mk u) (Sigma.mk v) =
        Z.submatrix (Sigma.mk u) (Sigma.mk v) -
          projCoeff E D Q Z u v • Q.submatrix (Sigma.mk u) (Sigma.mk v) := by
      ext a b
      simp [projTang, hcond]
    rw [hrow, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp [Matrix.sub_apply, Matrix.smul_apply]
  · rw [if_neg hcond]
    have hrow : (projTang E D Q Z).submatrix (Sigma.mk u) (Sigma.mk v) = 0 := by
      ext a b
      simp [projTang, hcond]
    rw [hrow, Matrix.mul_zero, Matrix.zero_mul]
    rfl

theorem projCurve_blockUnitary_conj {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] (D : ℝ)
    (V : ∀ u, Matrix.unitaryGroup (E u) ℂ)
    (Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) :
    let U := diagBlocks (fun u => (V u).val)
    projCurve E D (U * Q * Uᴴ) (U * Z * Uᴴ) u v = projCurve E D Q Z u v := by
  intro U
  unfold projCurve
  split_ifs
  · congr 1
    rw [projTang_blockUnitary_conj]
    simp only [diagBlocks_conjTranspose, mass, Joint.gram, rows_diagBlocks_conj]
    have hVu : (V u).valᴴ * (V u).val = 1 := Matrix.mem_unitaryGroup_iff'.mp (V u).property
    have hVv : (V v).valᴴ * (V v).val = 1 := Matrix.mem_unitaryGroup_iff'.mp (V v).property
    congr 1
    calc ((V u).val * rows (projTang E D Q Z) u v * (V v).valᴴ *
            ((V u).val * rows (projTang E D Q Z) u v * (V v).valᴴ)ᴴ).trace
        = ((V u).val * rows (projTang E D Q Z) u v * ((V v).valᴴ * (V v).val) *
            (rows (projTang E D Q Z) u v)ᴴ * (V u).valᴴ).trace := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = ((V u).val * (rows (projTang E D Q Z) u v * (rows (projTang E D Q Z) u v)ᴴ) *
            (V u).valᴴ).trace := by
            rw [hVv]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = ((V u).valᴴ * (V u).val *
            (rows (projTang E D Q Z) u v * (rows (projTang E D Q Z) u v)ᴴ)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (rows (projTang E D Q Z) u v * (rows (projTang E D Q Z) u v)ᴴ).trace := by
            rw [hVu, Matrix.one_mul]
  · rfl

theorem chartBlocks_blockUnitary_conj {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] (D : ℝ)
    (V : ∀ u, Matrix.unitaryGroup (E u) ℂ)
    (Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) :
    let U := diagBlocks (fun u => (V u).val)
    chartBlocks E D (U * Q * Uᴴ) (U * Z * Uᴴ) = U * chartBlocks E D Q Z * Uᴴ := by
  intro U
  ext ⟨u, i⟩ ⟨v, j⟩
  have hpc := projCurve_blockUnitary_conj D V Q Z u v
  have hpt := projTang_blockUnitary_conj D V Q Z
  have h1 := congrArg (fun M : Matrix (E u) (E v) ℂ => M i j)
    (rows_diagBlocks_conj (fun w => (V w).val) (fun w => (V w).valᴴ) (chartBlocks E D Q Z) u v)
  have h2 := congrArg (fun M : Matrix (E u) (E v) ℂ => M i j)
    (rows_diagBlocks_conj (fun w => (V w).val) (fun w => (V w).valᴴ) (Q + projTang E D Q Z) u v)
  simp only [rows, Matrix.submatrix_apply] at h1 h2
  dsimp only [U] at hpc hpt ⊢
  conv_lhs => unfold chartBlocks schurMul
  simp only [Matrix.of_apply, hpc, hpt]
  have hadd : (diagBlocks fun u => (V u).val) * Q * (diagBlocks fun u => (V u).val)ᴴ +
      (diagBlocks fun u => (V u).val) * projTang E D Q Z * (diagBlocks fun u => (V u).val)ᴴ =
      (diagBlocks fun u => (V u).val) * (Q + projTang E D Q Z) * (diagBlocks fun u => (V u).val)ᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul]
  rw [hadd, diagBlocks_conjTranspose, h1, h2]
  have hrow : (chartBlocks E D Q Z).submatrix (Sigma.mk u) (Sigma.mk v) =
      (((Real.sqrt (1 + projCurve E D Q Z u v))⁻¹ : ℝ) : ℂ) •
        (Q + projTang E D Q Z).submatrix (Sigma.mk u) (Sigma.mk v) := by
    ext a b
    simp [chartBlocks, schurMul]
  rw [hrow, Matrix.mul_smul, Matrix.smul_mul]
  simp [Matrix.smul_apply]

theorem physicalFourCycleGrad_measurable {W : Type*} [MeasurableSpace W]
    {I : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace (Matrix I I ℂ)] [BorelSpace (Matrix I I ℂ)]
    {κ : W → I → I → I → I → ℂ} (hκ : ∀ i j k l, Measurable (fun w => κ w i j k l))
    {Q : W → Matrix I I ℂ} (hQ : Measurable Q) :
    Measurable (fun w => physicalFourCycleGrad (κ w) (Q w)) := by
  have hcont_row : ∀ i : I, Continuous (fun M : Matrix I I ℂ => M i) := fun i =>
    continuous_apply i
  have hcont_entry : ∀ i j : I, Continuous (fun M : Matrix I I ℂ => M i j) := fun i j =>
    (continuous_apply j).comp (hcont_row i)
  have hQ_ent : ∀ i j : I, Measurable (fun w => Q w i j) := fun i j =>
    (hcont_entry i j).measurable.comp hQ
  have ht_ent : ∀ (f : W → I → I → I → I → ℂ) (hf : ∀ i j k l, Measurable (fun w => f w i j k l))
      (i l : I), Measurable (fun w => tensorCubicTerm (f w) (Q w) i l) := by
    intro f hf i l
    simp only [tensorCubicTerm, Matrix.of_apply]
    refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ => ?_
    exact (((hf i j k l).mul (hQ_ent i j)).mul (hQ_ent j k)).mul (hQ_ent k l)
  let e : Matrix I I ℂ ≃ₜ (I × I → ℂ) :=
    { toFun := fun A p => A p.1 p.2
      invFun := fun g => Matrix.of fun i j => g (i, j)
      left_inv := fun A => by ext i j; rfl
      right_inv := fun g => by ext ⟨i, j⟩; rfl
      continuous_toFun := continuous_pi fun p => hcont_entry p.1 p.2
      continuous_invFun := continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j) }
  have hmat : ∀ (M : W → Matrix I I ℂ), (∀ i j, Measurable (fun w => M w i j)) → Measurable M := by
    intro M hM
    have hm : Measurable fun w => fun p : I × I => M w p.1 p.2 :=
      measurable_pi_iff.mpr fun p => hM p.1 p.2
    exact e.symm.continuous.measurable.comp hm
  apply hmat
  intro i l
  unfold physicalFourCycleGrad
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.add_apply,
    Matrix.conjTranspose_apply]
  refine measurable_const.mul (Finset.measurable_sum _ fun r _ => ?_)
  have hr : ∀ a b c d, Measurable (fun w => cyclicShift4 (κ w) r a b c d) := by
    intro a b c d
    fin_cases r
    · exact hκ a b c d
    · exact hκ b c d a
    · exact hκ c d a b
    · exact hκ d a b c
  exact (ht_ent _ hr i l).add (continuous_star.measurable.comp (ht_ent _ hr l i))

end EquivarianceAndMeasurability

end SixBirdsBH.Replica.Gravitational.WallFactory
