import SixBirdsBH.Replica.Gravitational.ReplicaContinuumReturn

/-!
# Ordinary Swap Identity and Normalized First-Cap Tangent Reduction (`-4N` Coefficient)

Derives the quadratic purity-loss coefficient of the interacting two-JT thermofield double directly
through finite coordinate windows `(e₁, e₂)` on arbitrary separable complex Hilbert spaces
`(H₁, H₂, H₁₂)`, preserving the exact interacting denominator `Z₁₂(λ) = ‖X(λ)‖²` throughout:

1. `windowNormSq`, `windowAntisym`, `windowAntisymNormSq`, `windowAntisymBilin`,
   `windowAntisymBilinNormSq`: finite-window realization of `(I - S_A)(X ⊗ X)` on the ordinary
   whole-system swap `S_A`, with exact algebraic identity
   `windowAntisymNormSq X = 2 * ((windowNormSq X)² - windowCycle 1 X)` and `windowNormSq X = windowCycle 0 X`.
2. Uniform-in-`M` Bessel bounds `windowNormSq_le`, `sqrt_windowAntisymNormSq_le`,
   `sqrt_windowAntisymBilinNormSq_le`, and `subOrthonormal_parseval_proj_tendsto`.
3. `graded_even_odd_inner_zero`, `unitary_eigen_inner_zero`, and `windowAntisymBilinNormSq_tendsto`:
   earns both local orthogonalities from `(G₁, G₂)`, earns flavor-charge orthogonality from conserved
   `U(1)` flavor-charge unitaries `Q_flavor`, and proves `windowAntisymBilinNormSq (x₀ ⊗ y₀) Y → 4 ‖x₀‖² ‖y₀‖² ‖Y‖²`.
4. `purity_loss_quad_coeff_from_swap`: derives `lim_{λ → 0} (1 - P(λ)) / λ² = 2 ‖Y‖² / (Z₁ Z₂)`
   with exact interacting normalization `Z₁₂(λ)²` retained throughout.
5. `FirstCapDiracSource` & `first_cap_f22_lambda2_return`: earns the `2N` factor from conserved
   flavor-charge unitaries and charge/flavor isometries on `Bool × Fin N`, proves `‖Y_τ‖² = 2 N A_τ`,
   and derives `lim_{λ → 0} (F₂₂(λ) - 1) / λ² = -(4 N / (Z₁ Z₂)) (A_{t₁} + A_{t₂})` for all real
   times `t₁, t₂` (including `t = 0`).
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.ReplicaDirac

open Matrix Finset Filter Topology MeasureTheory
open SixBirdsBH.Replica.Gravitational.ReplicaSewing
open scoped BigOperators Matrix InnerProductSpace

/-! ### Section 1: Finite-Window Ordinary Swap Identity & Uniform Bessel Bounds -/

section WindowedSwap

variable {H₁ H₂ H₁₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₁₂] [InnerProductSpace ℂ H₁₂] [CompleteSpace H₁₂]

/-- Squared Hilbert–Schmidt norm of the finite coordinate window `windowMat T e₁ e₂ X`. -/
def windowNormSq {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂) (e₁ : Fin M → H₁) (e₂ : Fin M → H₂) (X : H₁₂) : ℝ :=
  ∑ p : Fin M, ∑ q : Fin M, ‖windowMat T e₁ e₂ X p q‖ ^ 2

/-- Ordinary whole-system two-copy antisymmetric component `((I - S_A)(A ⊗ A))_{p r q s}`. -/
def windowAntisym {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂) (e₁ : Fin M → H₁) (e₂ : Fin M → H₂) (X : H₁₂) (p r q s : Fin M) : ℂ :=
  windowMat T e₁ e₂ X p q * windowMat T e₁ e₂ X r s - windowMat T e₁ e₂ X r q * windowMat T e₁ e₂ X p s

/-- Squared Hilbert–Schmidt norm of `(I - S_A)(A ⊗ A)` in the finite window `(e₁, e₂)`. -/
def windowAntisymNormSq {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂) (e₁ : Fin M → H₁) (e₂ : Fin M → H₂) (X : H₁₂) : ℝ :=
  ∑ p : Fin M, ∑ r : Fin M, ∑ q : Fin M, ∑ s : Fin M, ‖windowAntisym T e₁ e₂ X p r q s‖ ^ 2

/-- Symmetric bilinearization `(I - S_A)(A_U ⊗ A_V + A_V ⊗ A_U)` in the finite window `(e₁, e₂)`. -/
def windowAntisymBilin {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂) (e₁ : Fin M → H₁) (e₂ : Fin M → H₂) (U V : H₁₂) (p r q s : Fin M) : ℂ :=
  (windowMat T e₁ e₂ U p q * windowMat T e₁ e₂ V r s - windowMat T e₁ e₂ U r q * windowMat T e₁ e₂ V p s) +
  (windowMat T e₁ e₂ V p q * windowMat T e₁ e₂ U r s - windowMat T e₁ e₂ V r q * windowMat T e₁ e₂ U p s)

/-- Squared Hilbert–Schmidt norm of `windowAntisymBilin T e₁ e₂ U V`. -/
def windowAntisymBilinNormSq {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂) (e₁ : Fin M → H₁) (e₂ : Fin M → H₂) (U V : H₁₂) : ℝ :=
  ∑ p : Fin M, ∑ r : Fin M, ∑ q : Fin M, ∑ s : Fin M, ‖windowAntisymBilin T e₁ e₂ U V p r q s‖ ^ 2

lemma windowNormSq_nonneg {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂) (e₁ : Fin M → H₁) (e₂ : Fin M → H₂) (X : H₁₂) :
    0 ≤ windowNormSq T e₁ e₂ X := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma windowAntisymNormSq_nonneg {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂) (e₁ : Fin M → H₁) (e₂ : Fin M → H₂) (X : H₁₂) :
    0 ≤ windowAntisymNormSq T e₁ e₂ X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma windowAntisymBilinNormSq_nonneg {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂) (e₁ : Fin M → H₁) (e₂ : Fin M → H₂) (U V : H₁₂) :
    0 ≤ windowAntisymBilinNormSq T e₁ e₂ U V :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma sum4_prod {α : Type*} [CommSemiring α] {M : ℕ} (f g : Fin M → Fin M → α) :
    (∑ p : Fin M, ∑ r : Fin M, ∑ q : Fin M, ∑ s : Fin M, f p q * g r s) =
    (∑ p : Fin M, ∑ q : Fin M, f p q) * (∑ r : Fin M, ∑ s : Fin M, g r s) := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.sum_comm]
  trans ∑ q : Fin M, f p q * ∑ r : Fin M, ∑ s : Fin M, g r s
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  · exact (Finset.sum_mul _ _ _).symm

/-- Exact identification `windowNormSq = windowCycle 0` (the 1-copy trace `Tr(A Aᴴ)`). -/
theorem windowNormSq_eq_windowCycle_zero {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂)
    (e₁ : Fin M → H₁) (e₂ : Fin M → H₂) (X : H₁₂) :
    ((windowNormSq T e₁ e₂ X : ℝ) : ℂ) = windowCycle T e₁ e₂ 0 X := by
  unfold windowNormSq windowCycle windowCycleArgs
  let eFin1 : (Fin 1 → Fin M) ≃ Fin M := Equiv.funUnique (Fin 1) (Fin M)
  rw [Complex.ofReal_sum, ← eFin1.symm.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.ofReal_sum, ← eFin1.symm.sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  change _ = ∏ i : Fin 1, windowMat T e₁ e₂ X (eFin1.symm p i) (eFin1.symm q i) *
    star (windowMat T e₁ e₂ X (eFin1.symm p (finRotate 1 i)) (eFin1.symm q i))
  rw [Fin.prod_univ_one]; simp [eFin1, Complex.ofReal_pow, Complex.mul_conj']

/-- **Exact Ordinary Two-Copy Swap Identity:**
`windowAntisymNormSq T e₁ e₂ X = 2 * ((windowNormSq T e₁ e₂ X)² - windowCycle T e₁ e₂ 1 X)`. -/
theorem windowAntisymNormSq_eq {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂)
    (e₁ : Fin M → H₁) (e₂ : Fin M → H₂) (X : H₁₂) :
    ((windowAntisymNormSq T e₁ e₂ X : ℝ) : ℂ) =
      2 * (((windowNormSq T e₁ e₂ X : ℝ) : ℂ) ^ 2 - windowCycle T e₁ e₂ 1 X) := by
  set A := windowMat T e₁ e₂ X
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hcyc : windowCycle T e₁ e₂ 1 X =
      ∑ p : Fin M, ∑ r : Fin M, ∑ q : Fin M, ∑ s : Fin M,
        A p q * star (A r q) * (A r s * star (A p s)) := by
    unfold windowCycle windowCycleArgs
    let e2 : (Fin 2 → Fin M) ≃ Fin M × Fin M := finTwoArrowEquiv (Fin M)
    rw [← e2.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    rw [← e2.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => ?_
    change (∏ i : Fin 2, A ((e2.symm (p, r)) i) ((e2.symm (q, s)) i) *
      star (A ((e2.symm (p, r)) (finRotate 2 i)) ((e2.symm (q, s)) i))) = _
    rw [Fin.prod_univ_two]; simp [e2, finRotate_succ_apply]
  have hsq : (∑ p : Fin M, ∑ r : Fin M, ∑ q : Fin M, ∑ s : Fin M, (A p q * star (A p q)) * (A r s * star (A r s))) = ((windowNormSq T e₁ e₂ X : ℝ) : ℂ) ^ 2 := by
    rw [sum4_prod]; unfold windowNormSq; rw [sq]; congr 1 <;> simp only [Complex.ofReal_sum, hnorm_sq, A]
  have hswap1 : (∑ p : Fin M, ∑ r : Fin M, ∑ q : Fin M, ∑ s : Fin M, (A r q * star (A r q)) * (A p s * star (A p s))) = ((windowNormSq T e₁ e₂ X : ℝ) : ℂ) ^ 2 := by
    rw [← hsq, Finset.sum_comm]
  have hswap2 : (∑ p : Fin M, ∑ r : Fin M, ∑ q : Fin M, ∑ s : Fin M, A r q * A p s * star (A p q * A r s)) = windowCycle T e₁ e₂ 1 X := by
    rw [hcyc, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [star_mul']; ring
  have hterm : ∀ p r q s : Fin M, ((‖windowAntisym T e₁ e₂ X p r q s‖ ^ 2 : ℝ) : ℂ) =
      (A p q * star (A p q)) * (A r s * star (A r s)) + (A r q * star (A r q)) * (A p s * star (A p s)) -
      A p q * star (A r q) * (A r s * star (A p s)) - A r q * A p s * star (A p q * A r s) := fun _ _ _ _ => by
    rw [hnorm_sq]; unfold windowAntisym; simp only [A, star_sub, star_mul']; ring
  unfold windowAntisymNormSq; simp only [Complex.ofReal_sum, hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsq, hswap1, ← hcyc, hswap2]; ring

/-- Simple tensors `T.tensor x₀ y₀` are rank-1 and annihilated identically by `windowAntisym`. -/
theorem windowAntisym_tensor_eq_zero {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂)
    (e₁ : Fin M → H₁) (e₂ : Fin M → H₂) (x₀ : H₁) (y₀ : H₂) (p r q s : Fin M) :
    windowAntisym T e₁ e₂ (T.tensor x₀ y₀) p r q s = 0 := by
  unfold windowAntisym windowMat; simp only [T.inner_tensor]; ring

/-- Exact quadratic expansion of `windowAntisym` about a product vector `X₀ = T.tensor x₀ y₀`. -/
theorem windowAntisym_expand {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂)
    (e₁ : Fin M → H₁) (e₂ : Fin M → H₂) (x₀ : H₁) (y₀ : H₂) (Y R : H₁₂) (lam : ℝ)
    (p r q s : Fin M) :
    windowAntisym T e₁ e₂ (T.tensor x₀ y₀ + (lam : ℂ) • Y + R) p r q s =
      (lam : ℂ) * windowAntisymBilin T e₁ e₂ (T.tensor x₀ y₀) Y p r q s +
      (windowAntisymBilin T e₁ e₂ (T.tensor x₀ y₀) R p r q s +
        (lam : ℂ) ^ 2 * windowAntisym T e₁ e₂ Y p r q s +
        (lam : ℂ) * windowAntisymBilin T e₁ e₂ Y R p r q s +
        windowAntisym T e₁ e₂ R p r q s) := by
  have hlin : ∀ U V : H₁₂, ∀ a b : Fin M,
      windowMat T e₁ e₂ (U + V) a b = windowMat T e₁ e₂ U a b + windowMat T e₁ e₂ V a b := fun _ _ _ _ => by simp [windowMat]
  have hsmul : ∀ (c : ℂ) (U : H₁₂) (a b : Fin M),
      windowMat T e₁ e₂ (c • U) a b = c * windowMat T e₁ e₂ U a b := fun _ _ _ _ => by simp [windowMat]
  have h0 := windowAntisym_tensor_eq_zero T e₁ e₂ x₀ y₀ p r q s
  unfold windowAntisym at h0; unfold windowAntisym windowAntisymBilin
  simp only [hlin, hsmul]; linear_combination h0

/-- Uniform-in-`M` Bessel bound `windowNormSq T e₁ e₂ X ≤ ‖X‖²`. -/
theorem windowNormSq_le {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂)
    {e₁ : Fin M → H₁} {e₂ : Fin M → H₂} (he₁ : IsSubOrthonormal e₁) (he₂ : IsSubOrthonormal e₂)
    (X : H₁₂) : windowNormSq T e₁ e₂ X ≤ ‖X‖ ^ 2 := by
  unfold windowNormSq windowMat; rw [← Fintype.sum_prod_type']
  exact subOrthonormal_bessel (subOrthonormal_standardTensor_prod T he₁ he₂) X

/-- Uniform-in-`M` bound `√(windowAntisymNormSq T e₁ e₂ X) ≤ 2 ‖X‖²`. -/
theorem sqrt_windowAntisymNormSq_le {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂)
    {e₁ : Fin M → H₁} {e₂ : Fin M → H₂} (he₁ : IsSubOrthonormal e₁) (he₂ : IsSubOrthonormal e₂)
    (X : H₁₂) : Real.sqrt (windowAntisymNormSq T e₁ e₂ X) ≤ 2 * ‖X‖ ^ 2 := by
  set A := windowMat T e₁ e₂ X
  have h1 : (∑ p : Fin M, ∑ r : Fin M, ∑ q : Fin M, ∑ s : Fin M, ‖A p q‖ ^ 2 * ‖A r s‖ ^ 2) =
      windowNormSq T e₁ e₂ X * windowNormSq T e₁ e₂ X := sum4_prod _ _
  have h2 : (∑ p : Fin M, ∑ r : Fin M, ∑ q : Fin M, ∑ s : Fin M, ‖A r q‖ ^ 2 * ‖A p s‖ ^ 2) =
      windowNormSq T e₁ e₂ X * windowNormSq T e₁ e₂ X := by rw [← h1, Finset.sum_comm]
  have hle : windowAntisymNormSq T e₁ e₂ X ≤ 4 * (windowNormSq T e₁ e₂ X) ^ 2 := by
    unfold windowAntisymNormSq
    calc _ ≤ ∑ p : Fin M, ∑ r : Fin M, ∑ q : Fin M, ∑ s : Fin M, (2 * (‖A p q‖ ^ 2 * ‖A r s‖ ^ 2) + 2 * (‖A r q‖ ^ 2 * ‖A p s‖ ^ 2)) :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun s _ => by
            unfold windowAntisym
            have ht : ‖A p q * A r s - A r q * A p s‖ ≤ ‖A p q‖ * ‖A r s‖ + ‖A r q‖ * ‖A p s‖ := by
              simpa only [norm_mul] using norm_sub_le (A p q * A r s) (A r q * A p s)
            nlinarith [sq_nonneg (‖A p q‖ * ‖A r s‖ - ‖A r q‖ * ‖A p s‖), norm_nonneg (A p q * A r s - A r q * A p s)]
      _ = 2 * (∑ p, ∑ r, ∑ q, ∑ s, ‖A p q‖ ^ 2 * ‖A r s‖ ^ 2) + 2 * (∑ p, ∑ r, ∑ q, ∑ s, ‖A r q‖ ^ 2 * ‖A p s‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 4 * (windowNormSq T e₁ e₂ X) ^ 2 := by rw [h1, h2]; ring
  have hsq : windowAntisymNormSq T e₁ e₂ X ≤ (2 * ‖X‖ ^ 2) ^ 2 :=
    hle.trans (by nlinarith [windowNormSq_le T he₁ he₂ X, windowNormSq_nonneg T e₁ e₂ X, sq_nonneg ‖X‖])
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- Uniform-in-`M` bound `√(windowAntisymBilinNormSq T e₁ e₂ U V) ≤ 4 ‖U‖ ‖V‖`. -/
theorem sqrt_windowAntisymBilinNormSq_le {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂)
    {e₁ : Fin M → H₁} {e₂ : Fin M → H₂} (he₁ : IsSubOrthonormal e₁) (he₂ : IsSubOrthonormal e₂)
    (U V : H₁₂) : Real.sqrt (windowAntisymBilinNormSq T e₁ e₂ U V) ≤ 4 * ‖U‖ * ‖V‖ := by
  set A := windowMat T e₁ e₂ U; set B := windowMat T e₁ e₂ V
  have h1 : (∑ p : Fin M, ∑ r : Fin M, ∑ q : Fin M, ∑ s : Fin M, ‖A p q‖ ^ 2 * ‖B r s‖ ^ 2) = windowNormSq T e₁ e₂ U * windowNormSq T e₁ e₂ V := sum4_prod _ _
  have h3 : (∑ p : Fin M, ∑ r : Fin M, ∑ q : Fin M, ∑ s : Fin M, ‖B p q‖ ^ 2 * ‖A r s‖ ^ 2) = windowNormSq T e₁ e₂ V * windowNormSq T e₁ e₂ U := sum4_prod _ _
  have h2 : (∑ p : Fin M, ∑ r : Fin M, ∑ q : Fin M, ∑ s : Fin M, ‖A r q‖ ^ 2 * ‖B p s‖ ^ 2) = windowNormSq T e₁ e₂ U * windowNormSq T e₁ e₂ V := by rw [← h1, Finset.sum_comm]
  have h4 : (∑ p : Fin M, ∑ r : Fin M, ∑ q : Fin M, ∑ s : Fin M, ‖B r q‖ ^ 2 * ‖A p s‖ ^ 2) = windowNormSq T e₁ e₂ V * windowNormSq T e₁ e₂ U := by rw [← h3, Finset.sum_comm]
  have hle : windowAntisymBilinNormSq T e₁ e₂ U V ≤ 16 * (windowNormSq T e₁ e₂ U * windowNormSq T e₁ e₂ V) := by
    unfold windowAntisymBilinNormSq
    calc _ ≤ ∑ p : Fin M, ∑ r : Fin M, ∑ q : Fin M, ∑ s : Fin M, 4 * (‖A p q‖ ^ 2 * ‖B r s‖ ^ 2 + ‖A r q‖ ^ 2 * ‖B p s‖ ^ 2 + ‖B p q‖ ^ 2 * ‖A r s‖ ^ 2 + ‖B r q‖ ^ 2 * ‖A p s‖ ^ 2) :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun s _ => by
            unfold windowAntisymBilin; set x₁ := ‖A p q‖ * ‖B r s‖; set x₂ := ‖A r q‖ * ‖B p s‖; set x₃ := ‖B p q‖ * ‖A r s‖; set x₄ := ‖B r q‖ * ‖A p s‖
            have ht1 : ‖A p q * B r s - A r q * B p s‖ ≤ x₁ + x₂ := by simpa only [x₁, x₂, norm_mul] using norm_sub_le (A p q * B r s) (A r q * B p s)
            have ht2 : ‖B p q * A r s - B r q * A p s‖ ≤ x₃ + x₄ := by simpa only [x₃, x₄, norm_mul] using norm_sub_le (B p q * A r s) (B r q * A p s)
            have htri : ‖(A p q * B r s - A r q * B p s) + (B p q * A r s - B r q * A p s)‖ ≤ x₁ + x₂ + x₃ + x₄ := by linarith [norm_add_le (A p q * B r s - A r q * B p s) (B p q * A r s - B r q * A p s)]
            have hcs4 : (x₁ + x₂ + x₃ + x₄) ^ 2 ≤ 4 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) := by
              nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₁ - x₃), sq_nonneg (x₁ - x₄), sq_nonneg (x₂ - x₃), sq_nonneg (x₂ - x₄), sq_nonneg (x₃ - x₄)]
            calc _ ≤ (x₁ + x₂ + x₃ + x₄) ^ 2 := by nlinarith [htri, norm_nonneg ((A p q * B r s - A r q * B p s) + (B p q * A r s - B r q * A p s))]
              _ ≤ 4 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) := hcs4
              _ = _ := by simp only [x₁, x₂, x₃, x₄, mul_pow]
      _ = 4 * ((∑ p, ∑ r, ∑ q, ∑ s, ‖A p q‖ ^ 2 * ‖B r s‖ ^ 2) + (∑ p, ∑ r, ∑ q, ∑ s, ‖A r q‖ ^ 2 * ‖B p s‖ ^ 2) +
               (∑ p, ∑ r, ∑ q, ∑ s, ‖B p q‖ ^ 2 * ‖A r s‖ ^ 2) + (∑ p, ∑ r, ∑ q, ∑ s, ‖B r q‖ ^ 2 * ‖A p s‖ ^ 2)) := by simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 16 * (windowNormSq T e₁ e₂ U * windowNormSq T e₁ e₂ V) := by rw [h1, h2, h3, h4]; ring
  have hsq : windowAntisymBilinNormSq T e₁ e₂ U V ≤ (4 * ‖U‖ * ‖V‖) ^ 2 := by
    have hm : windowNormSq T e₁ e₂ U * windowNormSq T e₁ e₂ V ≤ ‖U‖ ^ 2 * ‖V‖ ^ 2 :=
      mul_le_mul (windowNormSq_le T he₁ he₂ U) (windowNormSq_le T he₁ he₂ V) (windowNormSq_nonneg T e₁ e₂ V) (sq_nonneg _)
    linarith [hle, show (4 * ‖U‖ * ‖V‖) ^ 2 = 16 * (‖U‖ ^ 2 * ‖V‖ ^ 2) by ring]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma parseval_norm_sq_tendsto {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : ℕ → H} (hp : ∀ x y : H, HasSum (fun i : ℕ => ⟪x, e i⟫_ℂ * ⟪e i, y⟫_ℂ) ⟪x, y⟫_ℂ) (x : H) :
    Tendsto (fun M : ℕ => ∑ i ∈ Finset.range M, ‖⟪e i, x⟫_ℂ‖ ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
  have hre := Complex.continuous_re.continuousAt.tendsto.comp (hp x x).tendsto_sum_nat
  have hrew : (fun M : ℕ => (∑ i ∈ Finset.range M, ⟪x, e i⟫_ℂ * ⟪e i, x⟫_ℂ).re) =
      fun M : ℕ => ∑ i ∈ Finset.range M, ‖⟪e i, x⟫_ℂ‖ ^ 2 := funext fun M => by
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_conj_symm (e i) x, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.norm_conj]
  have hx_re : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
  simpa only [Function.comp_def, hrew, hx_re] using hre

/-- Parseval projection convergence: `‖x - ∑ i : Fin M, ⟪e i, x⟫_ℂ • e i‖ → 0` as `M → ∞`. -/
theorem subOrthonormal_parseval_proj_tendsto {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : ℕ → H} (he : IsSubOrthonormal e)
    (hparseval : ∀ x y : H, HasSum (fun i : ℕ => ⟪x, e i⟫_ℂ * ⟪e i, y⟫_ℂ) ⟪x, y⟫_ℂ) (x : H) :
    Tendsto (fun M : ℕ => ‖x - ∑ i : Fin M, ⟪e i.val, x⟫_ℂ • e i.val‖) atTop (𝓝 0) := by
  have hsq : ∀ M : ℕ, ‖x - ∑ i : Fin M, ⟪e i.val, x⟫_ℂ • e i.val‖ ^ 2 ≤ ‖x‖ ^ 2 - ∑ i ∈ Finset.range M, ‖⟪e i, x⟫_ℂ‖ ^ 2 := by
    intro M; let s : H := ∑ i : Fin M, ⟪e i.val, x⟫_ℂ • e i.val
    have heM : IsSubOrthonormal (fun i : Fin M => e i.val) := he.comp Fin.val Fin.val_injective
    have hsx : ⟪s, x⟫_ℂ = ∑ i : Fin M, ((‖⟪e i.val, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [s, sum_inner, inner_smul_left]; exact Finset.sum_congr rfl fun i _ => by rw [Complex.conj_mul', Complex.ofReal_pow]
    have hxs : ⟪x, s⟫_ℂ = ∑ i : Fin M, ((‖⟪e i.val, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm x s, hsx, map_sum]; exact Finset.sum_congr rfl fun _ _ => Complex.conj_ofReal _
    have hss : ⟪s, s⟫_ℂ = ∑ i : Fin M, ((‖⟪e i.val, x⟫_ℂ‖ ^ 2 * ‖e i.val‖ ^ 2 : ℝ) : ℂ) := by
      simp only [s, sum_inner, inner_sum, inner_smul_left, inner_smul_right]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i (fun j _ hji => by simp [heM.2 hji]) (fun h => absurd (Finset.mem_univ i) h),
        show ⟪e i.val, e i.val⟫_ℂ = ((‖e i.val‖ ^ 2 : ℝ) : ℂ) by simp [inner_self_eq_norm_sq_to_K],
        ← mul_assoc, Complex.mul_conj', Complex.ofReal_pow, Complex.ofReal_mul]; push_cast; rfl
    have hre : ‖x - s‖ ^ 2 = ‖x‖ ^ 2 - 2 * ∑ i : Fin M, ‖⟪e i.val, x⟫_ℂ‖ ^ 2 + ∑ i : Fin M, ‖⟪e i.val, x⟫_ℂ‖ ^ 2 * ‖e i.val‖ ^ 2 := by
      have hc : ((‖x - s‖ ^ 2 : ℝ) : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) - ⟪x, s⟫_ℂ - ⟪s, x⟫_ℂ + ⟪s, s⟫_ℂ := by
        rw [show ((‖x - s‖ ^ 2 : ℝ) : ℂ) = ⟪x - s, x - s⟫_ℂ by simp [inner_self_eq_norm_sq_to_K],
          show ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ by simp [inner_self_eq_norm_sq_to_K],
          inner_sub_left, inner_sub_right, inner_sub_right]; ring
      rw [hxs, hsx, hss, ← Complex.ofReal_sum, ← Complex.ofReal_sum] at hc
      have hre' := congrArg Complex.re hc; simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at hre'; linarith
    have hle : ∑ i : Fin M, ‖⟪e i.val, x⟫_ℂ‖ ^ 2 * ‖e i.val‖ ^ 2 ≤ ∑ i : Fin M, ‖⟪e i.val, x⟫_ℂ‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [he.1 i.val, norm_nonneg (e i.val)])
    rw [← Fin.sum_univ_eq_sum_range (fun i => ‖⟪e i, x⟫_ℂ‖ ^ 2) M]; linarith
  have hsub : Tendsto (fun M : ℕ => ‖x‖ ^ 2 - ∑ i ∈ Finset.range M, ‖⟪e i, x⟫_ℂ‖ ^ 2) atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := ‖x‖ ^ 2)).sub (parseval_norm_sq_tendsto hparseval x)).trans (le_of_eq (by rw [sub_self]))
  have hzero : Tendsto (fun M : ℕ => Real.sqrt (‖x‖ ^ 2 - ∑ i ∈ Finset.range M, ‖⟪e i, x⟫_ℂ‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hsub
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun M => (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt (hsq M))) hzero

end WindowedSwap

/-! ### Section 2: Earned Grading / Flavor-Charge Orthogonality & Bilinearized Swap Limit -/

section BilinearSwapLimit

variable {H₁ H₂ H₁₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₁₂] [InnerProductSpace ℂ H₁₂] [CompleteSpace H₁₂]

/-- **Earned Local Orthogonality from Parity Grading:** even and odd vectors are orthogonal. -/
theorem graded_even_odd_inner_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : GradedHilbertParity H) {x y : H} (hx : G.parity x = x) (hy : G.parity y = -y) :
    ⟪x, y⟫_ℂ = 0 := by
  have h1 : ⟪x, y⟫_ℂ = -⟪x, y⟫_ℂ := by
    calc ⟪x, y⟫_ℂ = ⟪G.parity x, G.parity y⟫_ℂ := (G.parity.inner_map_map x y).symm
      _ = ⟪x, -y⟫_ℂ := by rw [hx, hy]
      _ = -⟪x, y⟫_ℂ := inner_neg_right x y
  exact (mul_eq_zero.mp (show (2 : ℂ) * ⟪x, y⟫_ℂ = 0 by linear_combination h1)).resolve_left (by norm_num)

/-- **Earned Flavor-Charge Orthogonality from Conserved `U(1)` Unitaries:**
distinct unitary eigenvalues (`star c₁ * c₂ ≠ 1`) force `⟪x, y⟫_ℂ = 0`. -/
theorem unitary_eigen_inner_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : H ≃ₗᵢ[ℂ] H) {c₁ c₂ : ℂ} {x y : H}
    (hx : U x = c₁ • x) (hy : U y = c₂ • y) (hne : star c₁ * c₂ ≠ 1) :
    ⟪x, y⟫_ℂ = 0 := by
  have h2 : ⟪x, y⟫_ℂ = (star c₁ * c₂) * ⟪x, y⟫_ℂ := by
    calc ⟪x, y⟫_ℂ = ⟪U x, U y⟫_ℂ := (U.inner_map_map x y).symm
      _ = ⟪c₁ • x, c₂ • y⟫_ℂ := by rw [hx, hy]
      _ = (star c₁ * c₂) * ⟪x, y⟫_ℂ := by rw [inner_smul_left, inner_smul_right, Complex.star_def]; ring
  exact (mul_eq_zero.mp (show (star c₁ * c₂ - 1) * ⟪x, y⟫_ℂ = 0 by linear_combination -h2)).resolve_left
    (sub_ne_zero.mpr hne)

private lemma windowAntisymBilinNormSq_expand {M : ℕ}
    (T : StandardHilbertTensor H₁ H₂ H₁₂) (e₁ : Fin M → H₁) (e₂ : Fin M → H₂)
    (x₀ : H₁) (y₀ : H₂) (Y : H₁₂)
    (horth₁ : ∀ v : H₂, ⟪T.tensor x₀ v, Y⟫_ℂ = 0) (horth₂ : ∀ u : H₁, ⟪T.tensor u y₀, Y⟫_ℂ = 0) :
    let P₁ : H₁ := ∑ i : Fin M, ⟪e₁ i, x₀⟫_ℂ • e₁ i
    let P₂ : H₂ := ∑ j : Fin M, ⟪e₂ j, y₀⟫_ℂ • e₂ j
    let n₁ : ℝ := ∑ i : Fin M, ‖⟪e₁ i, x₀⟫_ℂ‖ ^ 2
    let n₂ : ℝ := ∑ j : Fin M, ‖⟪e₂ j, y₀⟫_ℂ‖ ^ 2
    windowAntisymBilinNormSq T e₁ e₂ (T.tensor x₀ y₀) Y =
      4 * n₁ * n₂ * windowNormSq T e₁ e₂ Y -
      4 * n₂ * (∑ s : Fin M, ‖⟪T.tensor (P₁ - x₀) (e₂ s), Y⟫_ℂ‖ ^ 2) -
      4 * n₁ * (∑ r : Fin M, ‖⟪T.tensor (e₁ r) (P₂ - y₀), Y⟫_ℂ‖ ^ 2) +
      4 * ‖⟪T.tensor (P₁ - x₀) P₂, Y⟫_ℂ‖ ^ 2 := by
  intro P₁ P₂ n₁ n₂
  set u : Fin M → ℂ := fun p => ⟪e₁ p, x₀⟫_ℂ
  set v : Fin M → ℂ := fun q => ⟪e₂ q, y₀⟫_ℂ
  set B : Fin M → Fin M → ℂ := fun p q => windowMat T e₁ e₂ Y p q
  have hnorm_c : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hS1 : ∀ s : Fin M, ∑ p : Fin M, star (u p) * B p s = ⟪T.tensor (P₁ - x₀) (e₂ s), Y⟫_ℂ := fun s => by
    rw [show T.tensor (P₁ - x₀) (e₂ s) = (∑ p : Fin M, u p • T.tensor (e₁ p) (e₂ s)) - T.tensor x₀ (e₂ s) by
      simp only [P₁, map_sub, map_sum, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, u], inner_sub_left, horth₁, sub_zero, sum_inner]
    exact Finset.sum_congr rfl fun p _ => by simp only [inner_smul_left, Complex.star_def, B, windowMat]
  have hS2 : ∀ r : Fin M, ∑ q : Fin M, star (v q) * B r q = ⟪T.tensor (e₁ r) (P₂ - y₀), Y⟫_ℂ := fun r => by
    rw [show T.tensor (e₁ r) (P₂ - y₀) = (∑ q : Fin M, v q • T.tensor (e₁ r) (e₂ q)) - T.tensor (e₁ r) y₀ by
      simp only [P₂, map_sub, map_sum, map_smul, v], inner_sub_left, horth₂, sub_zero, sum_inner]
    exact Finset.sum_congr rfl fun q _ => by simp only [inner_smul_left, Complex.star_def, B, windowMat]
  have hS12 : ∑ p : Fin M, ∑ q : Fin M, star (u p) * star (v q) * B p q = ⟪T.tensor (P₁ - x₀) P₂, Y⟫_ℂ := by
    calc _ = ∑ q : Fin M, star (v q) * ∑ p : Fin M, star (u p) * B p q := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ q : Fin M, star (v q) * ⟪T.tensor (P₁ - x₀) (e₂ q), Y⟫_ℂ := by simp_rw [hS1]
      _ = ⟪T.tensor (P₁ - x₀) P₂, Y⟫_ℂ := by simp only [P₂, map_sum, map_smul, sum_inner, inner_smul_left, Complex.star_def, v]
  have hD_eq : ∀ p r q s : Fin M, windowAntisymBilin T e₁ e₂ (T.tensor x₀ y₀) Y p r q s =
      u p * v q * B r s - u r * v q * B p s + B p q * u r * v s - B r q * u p * v s := fun p r q s => by
    unfold windowAntisymBilin; simp only [windowMat, T.inner_tensor, u, v, B]; ring
  apply Complex.ofReal_injective
  have hn1_c : ((n₁ : ℝ) : ℂ) = ∑ p : Fin M, u p * star (u p) := by simp only [n₁, Complex.ofReal_sum, hnorm_c]; rfl
  have hn2_c : ((n₂ : ℝ) : ℂ) = ∑ q : Fin M, v q * star (v q) := by simp only [n₂, Complex.ofReal_sum, hnorm_c]; rfl
  have hwn_c : ((windowNormSq T e₁ e₂ Y : ℝ) : ℂ) = ∑ r : Fin M, ∑ s : Fin M, B r s * star (B r s) := by simp only [windowNormSq, B, Complex.ofReal_sum, hnorm_c]
  have hsw_pr : ∀ f : Fin M → Fin M → Fin M → Fin M → ℂ, (∑ p, ∑ r, ∑ q, ∑ s, f r p q s) = ∑ p, ∑ r, ∑ q, ∑ s, f p r q s := fun _ => Finset.sum_comm
  have hsw_qs : ∀ f : Fin M → Fin M → Fin M → Fin M → ℂ, (∑ p, ∑ r, ∑ q, ∑ s, f p r s q) = ∑ p, ∑ r, ∑ q, ∑ s, f p r q s := fun _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hdiag : (∑ p : Fin M, ∑ r : Fin M, ∑ q : Fin M, ∑ s : Fin M, (u p * star (u p)) * (v q * star (v q)) * (B r s * star (B r s))) =
      ((n₁ : ℝ) : ℂ) * ((n₂ : ℝ) : ℂ) * ((windowNormSq T e₁ e₂ Y : ℝ) : ℂ) := by
    rw [sum4_prod (fun p q => (u p * star (u p)) * (v q * star (v q))) (fun r s => B r s * star (B r s)), ← hwn_c, hn1_c, hn2_c]
    congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum]
  have hcr1 : (∑ p : Fin M, ∑ r : Fin M, ∑ q : Fin M, ∑ s : Fin M, (u p * star (u r)) * (v q * star (v q)) * (B r s * star (B p s))) =
      ((n₂ : ℝ) : ℂ) * ∑ s : Fin M, ((‖⟪T.tensor (P₁ - x₀) (e₂ s), Y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ∀ s : Fin M, ((‖⟪T.tensor (P₁ - x₀) (e₂ s), Y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ∑ p : Fin M, ∑ r : Fin M, (u p * star (u r)) * (B r s * star (B p s)) := fun s => by
      rw [hnorm_c, ← hS1 s, star_sum, Finset.sum_mul, Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by rw [star_mul', star_star]; ring
    simp_rw [h1, hn2_c, Finset.sum_mul, Finset.mul_sum]
    calc _ = ∑ p, ∑ q, ∑ r, ∑ s, (u p * star (u r)) * (v q * star (v q)) * (B r s * star (B p s)) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ q, ∑ p, ∑ r, ∑ s, (u p * star (u r)) * (v q * star (v q)) * (B r s * star (B p s)) := Finset.sum_comm
      _ = ∑ q, ∑ p, ∑ s, ∑ r, (u p * star (u r)) * (v q * star (v q)) * (B r s * star (B p s)) := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ q, ∑ s, ∑ p, ∑ r, (u p * star (u r)) * (v q * star (v q)) * (B r s * star (B p s)) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hcr2 : (∑ p : Fin M, ∑ r : Fin M, ∑ q : Fin M, ∑ s : Fin M, (u p * star (u p)) * (v q * star (v s)) * (B r s * star (B r q))) =
      ((n₁ : ℝ) : ℂ) * ∑ r : Fin M, ((‖⟪T.tensor (e₁ r) (P₂ - y₀), Y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ∀ r : Fin M, ((‖⟪T.tensor (e₁ r) (P₂ - y₀), Y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ∑ q : Fin M, ∑ s : Fin M, (v q * star (v s)) * (B r s * star (B r q)) := fun r => by
      rw [hnorm_c, ← hS2 r, star_sum, Finset.sum_mul, Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [star_mul', star_star]; ring
    simp_rw [h1, hn1_c, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hcr3 : (∑ p : Fin M, ∑ r : Fin M, ∑ q : Fin M, ∑ s : Fin M, (u p * v q * B r s) * star (B p q * u r * v s)) =
      ((‖⟪T.tensor (P₁ - x₀) P₂, Y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hnorm_c, ← hS12, star_sum, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [star_sum, Finset.sum_mul, Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by simp only [star_mul', star_star]; ring
  have hcr3_conj : (∑ p : Fin M, ∑ r : Fin M, ∑ q : Fin M, ∑ s : Fin M, (B p q * u r * v s) * star (u p * v q * B r s)) =
      ((‖⟪T.tensor (P₁ - x₀) P₂, Y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have h := congrArg star hcr3; rw [Complex.star_def, Complex.conj_ofReal, ← Complex.star_def] at h
    rw [← h]; simp only [star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  let fD : Fin M → Fin M → Fin M → Fin M → ℂ := fun p r q s => (u p * star (u p)) * (v q * star (v q)) * (B r s * star (B r s))
  let f1 : Fin M → Fin M → Fin M → Fin M → ℂ := fun p r q s => (u p * star (u r)) * (v q * star (v q)) * (B r s * star (B p s))
  let f2 : Fin M → Fin M → Fin M → Fin M → ℂ := fun p r q s => (u p * star (u p)) * (v q * star (v s)) * (B r s * star (B r q))
  let f3 : Fin M → Fin M → Fin M → Fin M → ℂ := fun p r q s => (u p * v q * B r s) * star (B p q * u r * v s)
  let f3c : Fin M → Fin M → Fin M → Fin M → ℂ := fun p r q s => (B p q * u r * v s) * star (u p * v q * B r s)
  have hpt : ∀ p r q s : Fin M, ((‖windowAntisymBilin T e₁ e₂ (T.tensor x₀ y₀) Y p r q s‖ ^ 2 : ℝ) : ℂ) =
      (fD p r q s + fD r p q s + fD r p s q + fD p r s q) -
      (f1 p r q s + f1 r p q s + f1 r p s q + f1 p r s q) -
      (f2 p r q s + f2 p r s q + f2 r p q s + f2 r p s q) +
      (f3 p r q s + f3c p r q s + f3 r p q s + f3c r p q s) := fun p r q s => by
    rw [hnorm_c, hD_eq]; dsimp only [fD, f1, f2, f3, f3c]; simp only [star_sub, star_add, star_mul']; ring
  unfold windowAntisymBilinNormSq
  simp only [Complex.ofReal_sum, hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hsw_pr fD, hsw_qs (fun p r q s => fD r p q s), hsw_pr fD, hsw_qs fD,
    hsw_pr f1, hsw_qs (fun p r q s => f1 r p q s), hsw_pr f1, hsw_qs f1,
    hsw_qs f2, hsw_pr f2, hsw_qs (fun p r q s => f2 r p q s), hsw_pr f2,
    hsw_pr f3, hsw_pr f3c]
  dsimp only [fD, f1, f2, f3, f3c]; rw [hdiag, hcr1, hcr2, hcr3, hcr3_conj]; ring

/-- **Bilinearized Swap Norm Limit under Both Local Orthogonalities:**
`windowAntisymBilinNormSq (x₀ ⊗ y₀) Y → 4 ‖x₀‖² ‖y₀‖² ‖Y‖²`. -/
theorem windowAntisymBilinNormSq_tendsto
    (T : StandardHilbertTensor H₁ H₂ H₁₂)
    (e₁ : ℕ → H₁) (e₂ : ℕ → H₂) (he₁ : IsSubOrthonormal e₁) (he₂ : IsSubOrthonormal e₂)
    (hparseval₁ : ∀ x y : H₁, HasSum (fun i : ℕ => ⟪x, e₁ i⟫_ℂ * ⟪e₁ i, y⟫_ℂ) ⟪x, y⟫_ℂ)
    (hparseval₂ : ∀ x y : H₂, HasSum (fun j : ℕ => ⟪x, e₂ j⟫_ℂ * ⟪e₂ j, y⟫_ℂ) ⟪x, y⟫_ℂ)
    (x₀ : H₁) (y₀ : H₂) (Y : H₁₂)
    (horth₁ : ∀ v : H₂, ⟪T.tensor x₀ v, Y⟫_ℂ = 0)
    (horth₂ : ∀ u : H₁, ⟪T.tensor u y₀, Y⟫_ℂ = 0)
    (hY_norm : Tendsto (fun M : ℕ => windowNormSq T (fun i : Fin M => e₁ i.val) (fun j : Fin M => e₂ j.val) Y)
      atTop (𝓝 (‖Y‖ ^ 2))) :
    Tendsto (fun M : ℕ => windowAntisymBilinNormSq T (fun i : Fin M => e₁ i.val) (fun j : Fin M => e₂ j.val)
        (T.tensor x₀ y₀) Y)
      atTop (𝓝 (4 * ‖x₀‖ ^ 2 * ‖y₀‖ ^ 2 * ‖Y‖ ^ 2)) := by
  let P₁ : ℕ → H₁ := fun M => ∑ i : Fin M, ⟪e₁ i.val, x₀⟫_ℂ • e₁ i.val
  let P₂ : ℕ → H₂ := fun M => ∑ j : Fin M, ⟪e₂ j.val, y₀⟫_ℂ • e₂ j.val
  let n₁ : ℕ → ℝ := fun M => ∑ i : Fin M, ‖⟪e₁ i.val, x₀⟫_ℂ‖ ^ 2
  let n₂ : ℕ → ℝ := fun M => ∑ j : Fin M, ‖⟪e₂ j.val, y₀⟫_ℂ‖ ^ 2
  simp_rw [windowAntisymBilinNormSq_expand T _ _ x₀ y₀ Y horth₁ horth₂]
  have hn1_lim : Tendsto n₁ atTop (𝓝 (‖x₀‖ ^ 2)) :=
    (parseval_norm_sq_tendsto hparseval₁ x₀).congr fun M => (Fin.sum_univ_eq_sum_range (fun i => ‖⟪e₁ i, x₀⟫_ℂ‖ ^ 2) M).symm
  have hn2_lim : Tendsto n₂ atTop (𝓝 (‖y₀‖ ^ 2)) :=
    (parseval_norm_sq_tendsto hparseval₂ y₀).congr fun M => (Fin.sum_univ_eq_sum_range (fun j => ‖⟪e₂ j, y₀⟫_ℂ‖ ^ 2) M).symm
  have hP1_zero : Tendsto (fun M => ‖P₁ M - x₀‖) atTop (𝓝 0) := by
    simpa only [norm_sub_rev] using subOrthonormal_parseval_proj_tendsto he₁ hparseval₁ x₀
  have hP2_zero : Tendsto (fun M => ‖P₂ M - y₀‖) atTop (𝓝 0) := by
    simpa only [norm_sub_rev] using subOrthonormal_parseval_proj_tendsto he₂ hparseval₂ y₀
  have hP2_norm_le : ∀ M, ‖P₂ M‖ ≤ ‖y₀‖ := fun M => by
    have he2M : IsSubOrthonormal (fun j : Fin M => e₂ j.val) := he₂.comp Fin.val Fin.val_injective
    have hss : ‖P₂ M‖ ^ 2 = ∑ j : Fin M, ‖⟪e₂ j.val, y₀⟫_ℂ‖ ^ 2 * ‖e₂ j.val‖ ^ 2 := by
      apply Complex.ofReal_injective
      rw [show ((‖P₂ M‖ ^ 2 : ℝ) : ℂ) = ⟪P₂ M, P₂ M⟫_ℂ by simp [inner_self_eq_norm_sq_to_K]]
      simp only [P₂, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j (fun k _ hkj => by simp [he2M.2 hkj]) (fun h => absurd (Finset.mem_univ j) h),
        show ⟪e₂ j.val, e₂ j.val⟫_ℂ = ((‖e₂ j.val‖ ^ 2 : ℝ) : ℂ) by simp [inner_self_eq_norm_sq_to_K],
        ← mul_assoc, Complex.mul_conj', Complex.ofReal_pow, Complex.ofReal_mul]; push_cast; rfl
    have hle : ‖P₂ M‖ ^ 2 ≤ ‖y₀‖ ^ 2 := hss.le.trans <|
      (Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [he₂.1 j.val, norm_nonneg (e₂ j.val)])).trans (subOrthonormal_bessel he2M y₀)
    nlinarith [hle, norm_nonneg (P₂ M), norm_nonneg y₀]
  have hE1_zero : Tendsto (fun M => ∑ s : Fin M, ‖⟪T.tensor (P₁ M - x₀) (e₂ s.val), Y⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun M => ?_)
      (by simpa only [zero_pow two_ne_zero, zero_mul] using (hP1_zero.pow 2).mul (tendsto_const_nhds (x := ‖Y‖ ^ 2)))
    by_cases h0 : ‖P₁ M - x₀‖ = 0
    · simp [norm_eq_zero.mp h0]
    · have hpos : 0 < ‖P₁ M - x₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      let f : Fin M → H₁₂ := fun s => T.tensor (((‖P₁ M - x₀‖⁻¹ : ℝ) : ℂ) • (P₁ M - x₀)) (e₂ s.val)
      have hf : IsSubOrthonormal f := ⟨fun s => by
        simp only [f, norm_standardTensor, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne', one_mul]; exact he₂.1 s.val,
        fun _ _ hne => by simp only [f, T.inner_tensor, he₂.2 (Fin.val_ne_of_ne hne), mul_zero]⟩
      have hrew : ∀ s : Fin M, ‖⟪T.tensor (P₁ M - x₀) (e₂ s.val), Y⟫_ℂ‖ ^ 2 = ‖P₁ M - x₀‖ ^ 2 * ‖⟪f s, Y⟫_ℂ‖ ^ 2 := fun s => by
        rw [show f s = ((‖P₁ M - x₀‖⁻¹ : ℝ) : ℂ) • T.tensor (P₁ M - x₀) (e₂ s.val) by simp only [f, map_smul, ContinuousLinearMap.smul_apply],
          inner_smul_left, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), mul_pow, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hpos.ne'), one_mul]
      simp_rw [hrew, ← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (subOrthonormal_bessel hf Y) (sq_nonneg _)
  have hE2_zero : Tendsto (fun M => ∑ r : Fin M, ‖⟪T.tensor (e₁ r.val) (P₂ M - y₀), Y⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun M => ?_)
      (by simpa only [zero_pow two_ne_zero, zero_mul] using (hP2_zero.pow 2).mul (tendsto_const_nhds (x := ‖Y‖ ^ 2)))
    by_cases h0 : ‖P₂ M - y₀‖ = 0
    · simp [norm_eq_zero.mp h0]
    · have hpos : 0 < ‖P₂ M - y₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      let f : Fin M → H₁₂ := fun r => T.tensor (e₁ r.val) (((‖P₂ M - y₀‖⁻¹ : ℝ) : ℂ) • (P₂ M - y₀))
      have hf : IsSubOrthonormal f := ⟨fun r => by
        simp only [f, norm_standardTensor, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne', mul_one]; exact he₁.1 r.val,
        fun _ _ hne => by simp only [f, T.inner_tensor, he₁.2 (Fin.val_ne_of_ne hne), zero_mul]⟩
      have hrew : ∀ r : Fin M, ‖⟪T.tensor (e₁ r.val) (P₂ M - y₀), Y⟫_ℂ‖ ^ 2 = ‖P₂ M - y₀‖ ^ 2 * ‖⟪f r, Y⟫_ℂ‖ ^ 2 := fun r => by
        rw [show f r = ((‖P₂ M - y₀‖⁻¹ : ℝ) : ℂ) • T.tensor (e₁ r.val) (P₂ M - y₀) by simp only [f, map_smul],
          inner_smul_left, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), mul_pow, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hpos.ne'), one_mul]
      simp_rw [hrew, ← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (subOrthonormal_bessel hf Y) (sq_nonneg _)
  have hE3_zero : Tendsto (fun M => ‖⟪T.tensor (P₁ M - x₀) (P₂ M), Y⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun M => ?_)
      (by simpa only [zero_pow two_ne_zero, zero_mul] using (hP1_zero.pow 2).mul (tendsto_const_nhds (x := ‖y₀‖ ^ 2 * ‖Y‖ ^ 2)))
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (T.tensor (P₁ M - x₀) (P₂ M)) Y
    rw [norm_standardTensor] at hcs
    have hle : ‖⟪T.tensor (P₁ M - x₀) (P₂ M), Y⟫_ℂ‖ ≤ ‖P₁ M - x₀‖ * ‖y₀‖ * ‖Y‖ :=
      hcs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP2_norm_le M) (norm_nonneg _)) (norm_nonneg _))
    calc _ ≤ (‖P₁ M - x₀‖ * ‖y₀‖ * ‖Y‖) ^ 2 := by nlinarith [hle, norm_nonneg ⟪T.tensor (P₁ M - x₀) (P₂ M), Y⟫_ℂ]
      _ = ‖P₁ M - x₀‖ ^ 2 * (‖y₀‖ ^ 2 * ‖Y‖ ^ 2) := by ring
  have hmain := (((tendsto_const_nhds (x := (4 : ℝ))).mul hn1_lim).mul hn2_lim).mul hY_norm
  have ht1 : Tendsto (fun M => 4 * n₂ M * ∑ s : Fin M, ‖⟪T.tensor (P₁ M - x₀) (e₂ s.val), Y⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_const_nhds (x := (4 : ℝ))).mul hn2_lim).mul hE1_zero
  have ht2 : Tendsto (fun M => 4 * n₁ M * ∑ r : Fin M, ‖⟪T.tensor (e₁ r.val) (P₂ M - y₀), Y⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_const_nhds (x := (4 : ℝ))).mul hn1_lim).mul hE2_zero
  have ht3 : Tendsto (fun M => 4 * ‖⟪T.tensor (P₁ M - x₀) (P₂ M), Y⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (4 : ℝ))).mul hE3_zero
  simpa only [sub_zero, add_zero] using ((hmain.sub ht1).sub ht2).add ht3

end BilinearSwapLimit

/-! ### Section 3: Normalized First-Cap Purity-Loss Reduction (Exact Interacting Denominator) -/

section PurityLossReduction

variable {H₁ H₂ H₁₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₁₂] [InnerProductSpace ℂ H₁₂] [CompleteSpace H₁₂]

private lemma norm_sub_sqrt_windowAntisym_le {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂)
    {e₁ : Fin M → H₁} {e₂ : Fin M → H₂} (he₁ : IsSubOrthonormal e₁) (he₂ : IsSubOrthonormal e₂)
    (x₀ : H₁) (y₀ : H₂) (Y R : H₁₂) (lam : ℝ) :
    |Real.sqrt (windowAntisymNormSq T e₁ e₂ (T.tensor x₀ y₀ + (lam : ℂ) • Y + R)) -
      |lam| * Real.sqrt (windowAntisymBilinNormSq T e₁ e₂ (T.tensor x₀ y₀) Y)| ≤
      4 * ‖T.tensor x₀ y₀‖ * ‖R‖ + 2 * lam ^ 2 * ‖Y‖ ^ 2 + 4 * |lam| * ‖Y‖ * ‖R‖ + 2 * ‖R‖ ^ 2 := by
  let ι := Fin M × Fin M × Fin M × Fin M
  let mkV : (Fin M → Fin M → Fin M → Fin M → ℂ) → EuclideanSpace ℂ ι := fun f => WithLp.toLp 2 fun q : ι => f q.1 q.2.1 q.2.2.1 q.2.2.2
  have hnorm_lp : ∀ f, ‖mkV f‖ = Real.sqrt (∑ p : Fin M, ∑ r : Fin M, ∑ q : Fin M, ∑ s : Fin M, ‖f p r q s‖ ^ 2) := fun f => by
    rw [EuclideanSpace.norm_eq]; congr 1
    change ∑ q : Fin M × Fin M × Fin M × Fin M, ‖f q.1 q.2.1 q.2.2.1 q.2.2.2‖ ^ 2 = _; simp only [Fintype.sum_prod_type]
  have hsmul_lp : ∀ (c : ℂ) f, ‖mkV (fun p r q s => c * f p r q s)‖ = ‖c‖ * ‖mkV f‖ := fun c f => by
    rw [hnorm_lp (fun p r q s => c * f p r q s), hnorm_lp f]
    have h1 : ∀ p r q s : Fin M, ‖c * f p r q s‖ ^ 2 = ‖c‖ ^ 2 * ‖f p r q s‖ ^ 2 := fun _ _ _ _ => by rw [norm_mul, mul_pow]
    simp_rw [h1, ← Finset.mul_sum]; rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  let vX := mkV (windowAntisym T e₁ e₂ (T.tensor x₀ y₀ + (lam : ℂ) • Y + R))
  let vD := mkV (fun p r q s => (lam : ℂ) * windowAntisymBilin T e₁ e₂ (T.tensor x₀ y₀) Y p r q s)
  let vE1 := mkV (windowAntisymBilin T e₁ e₂ (T.tensor x₀ y₀) R)
  let vE2 := mkV (fun p r q s => (lam : ℂ) ^ 2 * windowAntisym T e₁ e₂ Y p r q s)
  let vE3 := mkV (fun p r q s => (lam : ℂ) * windowAntisymBilin T e₁ e₂ Y R p r q s)
  let vE4 := mkV (windowAntisym T e₁ e₂ R)
  have hv_eq : vX - vD = vE1 + vE2 + vE3 + vE4 := by
    ext q; simp only [vX, vD, vE1, vE2, vE3, vE4, mkV, PiLp.sub_apply, PiLp.add_apply]; rw [windowAntisym_expand]; ring
  have hE1 : ‖vE1‖ ≤ 4 * ‖T.tensor x₀ y₀‖ * ‖R‖ := (hnorm_lp _).le.trans (sqrt_windowAntisymBilinNormSq_le T he₁ he₂ _ _)
  have hE2 : ‖vE2‖ ≤ 2 * lam ^ 2 * ‖Y‖ ^ 2 := by
    rw [hsmul_lp, hnorm_lp, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (mul_le_mul_of_nonneg_left (sqrt_windowAntisymNormSq_le T he₁ he₂ Y) (sq_nonneg _)).trans_eq (by ring)
  have hE3 : ‖vE3‖ ≤ 4 * |lam| * ‖Y‖ * ‖R‖ := by
    rw [hsmul_lp, hnorm_lp, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (sqrt_windowAntisymBilinNormSq_le T he₁ he₂ Y R) (abs_nonneg _)).trans_eq (by ring)
  have hE4 : ‖vE4‖ ≤ 2 * ‖R‖ ^ 2 := (hnorm_lp _).le.trans (sqrt_windowAntisymNormSq_le T he₁ he₂ R)
  rw [← show ‖vX‖ = Real.sqrt (windowAntisymNormSq T e₁ e₂ (T.tensor x₀ y₀ + (lam : ℂ) • Y + R)) from hnorm_lp _,
    ← show ‖vD‖ = |lam| * Real.sqrt (windowAntisymBilinNormSq T e₁ e₂ (T.tensor x₀ y₀) Y) by rw [hsmul_lp, hnorm_lp, Complex.norm_real, Real.norm_eq_abs]; rfl]
  calc |‖vX‖ - ‖vD‖| ≤ ‖vX - vD‖ := abs_norm_sub_norm_le vX vD
    _ = ‖vE1 + vE2 + vE3 + vE4‖ := by rw [hv_eq]
    _ ≤ ‖vE1‖ + ‖vE2‖ + ‖vE3‖ + ‖vE4‖ := by linarith [norm_add_le (vE1 + vE2 + vE3) vE4, norm_add_le (vE1 + vE2) vE3, norm_add_le vE1 vE2]
    _ ≤ _ := by linarith

/-- **Normalized First-Cap Quadratic Purity-Loss Theorem (Exact Interacting Normalization):**
proves `lim_{λ → 0} (1 - ∑' i, (p λ i)²) / λ² = 2 ‖Y‖² / (‖x₀‖² ‖y₀‖²)`. -/
theorem purity_loss_quad_coeff_from_swap
    (T : StandardHilbertTensor H₁ H₂ H₁₂)
    (e₁ : ℕ → H₁) (e₂ : ℕ → H₂) (he₁ : IsSubOrthonormal e₁) (he₂ : IsSubOrthonormal e₂)
    (hparseval₁ : ∀ x y : H₁, HasSum (fun i : ℕ => ⟪x, e₁ i⟫_ℂ * ⟪e₁ i, y⟫_ℂ) ⟪x, y⟫_ℂ)
    (hparseval₂ : ∀ x y : H₂, HasSum (fun j : ℕ => ⟪x, e₂ j⟫_ℂ * ⟪e₂ j, y⟫_ℂ) ⟪x, y⟫_ℂ)
    (x₀ : H₁) (y₀ : H₂) (hx₀ : 0 < ‖x₀‖) (hy₀ : 0 < ‖y₀‖) (Y : H₁₂)
    (horth₁ : ∀ v : H₂, ⟪T.tensor x₀ v, Y⟫_ℂ = 0)
    (horth₂ : ∀ u : H₁, ⟪T.tensor u y₀, Y⟫_ℂ = 0)
    (hY_norm : Tendsto (fun M : ℕ => windowNormSq T (fun i : Fin M => e₁ i.val) (fun j : Fin M => e₂ j.val) Y)
      atTop (𝓝 (‖Y‖ ^ 2)))
    (X : ℝ → H₁₂) (Z₁₂ : ℝ → ℝ) (u : ℝ → ℕ → H₁) (v : ℝ → ℕ → H₂) (p : ℝ → ℕ → ℝ)
    (hZ_pos : ∀ lam, 0 < Z₁₂ lam)
    (hu : ∀ lam, IsSubOrthonormal (u lam)) (hv : ∀ lam, IsSubOrthonormal (v lam))
    (huv_unit : ∀ lam k, 0 < p lam k → ‖u lam k‖ = 1 ∧ ‖v lam k‖ = 1)
    (hp_nn : ∀ lam k, 0 ≤ p lam k) (hp_sum : ∀ lam, Summable (p lam)) (hp_one : ∀ lam, ∑' k, p lam k = 1)
    (hschmidt : ∀ lam, HasSum (fun k : ℕ => (Real.sqrt (Z₁₂ lam * p lam k) : ℂ) • T.tensor (u lam k) (v lam k)) (X lam))
    (C_R δ₀ : ℝ) (hC_R : 0 ≤ C_R) (hδ₀ : 0 < δ₀)
    (hrem : ∀ lam : ℝ, |lam| < δ₀ → ‖X lam - (T.tensor x₀ y₀ + (lam : ℂ) • Y)‖ ≤ C_R * lam ^ 2) :
    Tendsto (fun lam : ℝ => (1 - ∑' i : ℕ, (p lam i) ^ 2) / lam ^ 2)
      (𝓝[≠] 0) (𝓝 (2 * ‖Y‖ ^ 2 / (‖x₀‖ ^ 2 * ‖y₀‖ ^ 2))) := by
  have hZ_eq : ∀ lam, Z₁₂ lam = ‖X lam‖ ^ 2 := fun lam => by
    rw [(schmidt_hasSum_norm_and_inner T (u lam) (v lam) (p lam) (hu lam) (hp_nn lam) (hp_sum lam)
      (hp_one lam) (huv_unit lam) (Z₁₂ lam) (hZ_pos lam) (X lam) (hschmidt lam)).1, Real.sq_sqrt (hZ_pos lam).le]
  have hswap_lim : ∀ lam : ℝ, Tendsto (fun M : ℕ => windowAntisymNormSq T (fun i : Fin M => e₁ i.val) (fun j : Fin M => e₂ j.val) (X lam))
      atTop (𝓝 (2 * (Z₁₂ lam) ^ 2 * (1 - ∑' i : ℕ, (p lam i) ^ 2))) := by
    intro lam
    have hc := fun n => windowCycle_schmidt_tendsto T e₁ e₂ he₁ he₂ hparseval₁ hparseval₂ (u lam) (v lam) (p lam) (hu lam) (hv lam)
      (hp_nn lam) (hp_sum lam) (hp_one lam) (huv_unit lam) (Z₁₂ lam) (hZ_pos lam) (X lam) (hschmidt lam) n
    have hZ_ne : (Z₁₂ lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hZ_pos lam).ne'
    have h0_lim : Tendsto (fun M : ℕ => windowCycle T (fun i : Fin M => e₁ i.val) (fun j : Fin M => e₂ j.val) 0 (X lam)) atTop (𝓝 (Z₁₂ lam : ℂ)) := by
      have hp1 : ∑' i : ℕ, (p lam i) ^ 1 = 1 := by simp [hp_one lam]
      simpa only [hp1, Complex.ofReal_one, mul_one] using ((tendsto_const_nhds (x := (Z₁₂ lam : ℂ))).mul (hc 0)).congr
        fun M => by rw [pow_one, ← mul_assoc, mul_inv_cancel₀ hZ_ne, one_mul]
    have h1_lim : Tendsto (fun M : ℕ => windowCycle T (fun i : Fin M => e₁ i.val) (fun j : Fin M => e₂ j.val) 1 (X lam))
        atTop (𝓝 ((Z₁₂ lam : ℂ) ^ 2 * ((∑' i : ℕ, (p lam i) ^ 2 : ℝ) : ℂ))) :=
      ((tendsto_const_nhds (x := (Z₁₂ lam : ℂ) ^ 2)).mul (hc 1)).congr fun M => by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hZ_ne, one_pow, one_mul]
    have hcomb : Tendsto (fun M : ℕ => ((windowAntisymNormSq T (fun i : Fin M => e₁ i.val) (fun j : Fin M => e₂ j.val) (X lam) : ℝ) : ℂ))
        atTop (𝓝 (((2 * (Z₁₂ lam) ^ 2 * (1 - ∑' i : ℕ, (p lam i) ^ 2) : ℝ) : ℂ))) :=
      (((tendsto_const_nhds (x := (2 : ℂ))).mul ((h0_lim.pow 2).sub h1_lim)).congr
        fun M => by rw [← windowNormSq_eq_windowCycle_zero, ← windowAntisymNormSq_eq]).trans (le_of_eq (by congr 1; push_cast; ring))
    simpa only [Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.continuousAt.tendsto.comp hcomb
  have hbilin_lim := windowAntisymBilinNormSq_tendsto T e₁ e₂ he₁ he₂ hparseval₁ hparseval₂ x₀ y₀ Y horth₁ horth₂ hY_norm
  set K₀ : ℝ := 4 * ‖T.tensor x₀ y₀‖ * C_R + 2 * ‖Y‖ ^ 2 + 4 * δ₀ * ‖Y‖ * C_R + 2 * C_R ^ 2 * δ₀ ^ 2
  have hsqrt_err : ∀ lam : ℝ, |lam| < δ₀ →
      |Real.sqrt (2 * (Z₁₂ lam) ^ 2 * (1 - ∑' i : ℕ, (p lam i) ^ 2)) - |lam| * (2 * ‖x₀‖ * ‖y₀‖ * ‖Y‖)| ≤ K₀ * lam ^ 2 := by
    intro lam hlam; set R : H₁₂ := X lam - (T.tensor x₀ y₀ + (lam : ℂ) • Y); have hXR : T.tensor x₀ y₀ + (lam : ℂ) • Y + R = X lam := by simp [R]
    have hR_le : ‖R‖ ≤ C_R * lam ^ 2 := hrem lam hlam
    have hlim_l : Tendsto (fun M : ℕ => |Real.sqrt (windowAntisymNormSq T (fun i : Fin M => e₁ i.val) (fun j : Fin M => e₂ j.val) (X lam)) -
          |lam| * Real.sqrt (windowAntisymBilinNormSq T (fun i : Fin M => e₁ i.val) (fun j : Fin M => e₂ j.val) (T.tensor x₀ y₀) Y)|)
        atTop (𝓝 |Real.sqrt (2 * (Z₁₂ lam) ^ 2 * (1 - ∑' i : ℕ, (p lam i) ^ 2)) - |lam| * (2 * ‖x₀‖ * ‖y₀‖ * ‖Y‖)|) := by
      have hsq4 : Real.sqrt (4 * ‖x₀‖ ^ 2 * ‖y₀‖ ^ 2 * ‖Y‖ ^ 2) = 2 * ‖x₀‖ * ‖y₀‖ * ‖Y‖ := by
        rw [show 4 * ‖x₀‖ ^ 2 * ‖y₀‖ ^ 2 * ‖Y‖ ^ 2 = (2 * ‖x₀‖ * ‖y₀‖ * ‖Y‖) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      simpa only [Function.comp_def, hsq4] using ((Real.continuous_sqrt.continuousAt.tendsto.comp (hswap_lim lam)).sub
        ((tendsto_const_nhds (x := |lam|)).mul (Real.continuous_sqrt.continuousAt.tendsto.comp hbilin_lim))).abs
    refine le_of_tendsto hlim_l (Eventually.of_forall fun M => ?_)
    have hM := norm_sub_sqrt_windowAntisym_le T (he₁.comp (Fin.val : Fin M → ℕ) Fin.val_injective) (he₂.comp (Fin.val : Fin M → ℕ) Fin.val_injective) x₀ y₀ Y R lam
    rw [hXR] at hM; change |Real.sqrt (windowAntisymNormSq T (fun i : Fin M => e₁ i.val) (fun j : Fin M => e₂ j.val) (X lam)) -
      |lam| * Real.sqrt (windowAntisymBilinNormSq T (fun i : Fin M => e₁ i.val) (fun j : Fin M => e₂ j.val) (T.tensor x₀ y₀) Y)| ≤ _ at hM
    have hl_sq : lam ^ 2 ≤ δ₀ ^ 2 := by nlinarith [sq_abs lam, abs_nonneg lam, hlam]
    have h1 : 4 * ‖T.tensor x₀ y₀‖ * ‖R‖ ≤ (4 * ‖T.tensor x₀ y₀‖ * C_R) * lam ^ 2 := by nlinarith [hR_le, norm_nonneg (T.tensor x₀ y₀)]
    have h3 : 4 * |lam| * ‖Y‖ * ‖R‖ ≤ (4 * δ₀ * ‖Y‖ * C_R) * lam ^ 2 := by
      have h3a := mul_le_mul_of_nonneg_left hR_le (show 0 ≤ 4 * |lam| * ‖Y‖ by positivity)
      have h3b := mul_le_mul_of_nonneg_right hlam.le (show 0 ≤ 4 * ‖Y‖ * C_R * lam ^ 2 by positivity); linarith
    have h4 : 2 * ‖R‖ ^ 2 ≤ (2 * C_R ^ 2 * δ₀ ^ 2) * lam ^ 2 := by
      have hR2 : ‖R‖ ^ 2 ≤ (C_R * lam ^ 2) ^ 2 := by nlinarith [hR_le, norm_nonneg R]
      have h4b : (C_R * lam ^ 2) ^ 2 ≤ C_R ^ 2 * δ₀ ^ 2 * lam ^ 2 := by
        rw [show (C_R * lam ^ 2) ^ 2 = (C_R ^ 2 * lam ^ 2) * lam ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl_sq (sq_nonneg _)) (sq_nonneg _)
      linarith
    linarith
  have hZ_lim : Tendsto Z₁₂ (𝓝[≠] 0) (𝓝 (‖x₀‖ ^ 2 * ‖y₀‖ ^ 2)) := by
    have hX_cont : Tendsto X (𝓝 0) (𝓝 (T.tensor x₀ y₀)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by
        simpa using ((continuous_abs.tendsto 0).mul (tendsto_const_nhds (x := ‖Y‖))).add ((tendsto_const_nhds (x := C_R)).mul ((continuous_pow 2).tendsto 0)))
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₀] with lam hlam
      rw [show X lam - T.tensor x₀ y₀ = (lam : ℂ) • Y + (X lam - (T.tensor x₀ y₀ + (lam : ℂ) • Y)) by abel]
      exact (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]) (hrem lam (by simpa [Real.dist_eq] using hlam)))
    have h := (hX_cont.norm).pow 2
    rw [show (fun lam => ‖X lam‖ ^ 2) = Z₁₂ from funext fun lam => (hZ_eq lam).symm, norm_standardTensor, mul_pow] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hnum_sqrt : Tendsto (fun lam : ℝ => Real.sqrt (2 * (Z₁₂ lam) ^ 2 * (1 - ∑' i : ℕ, (p lam i) ^ 2)) / |lam|) (𝓝[≠] 0) (𝓝 (2 * ‖x₀‖ * ‖y₀‖ * ‖Y‖)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have h1 : ∀ᶠ lam : ℝ in 𝓝 (0 : ℝ), |lam| < δ₀ := by filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₀] with lam h; simpa [Real.dist_eq] using h
    have h2 : ∀ᶠ lam : ℝ in 𝓝 (0 : ℝ), K₀ * |lam| < ε :=
      (show Tendsto (fun lam : ℝ => K₀ * |lam|) (𝓝 0) (𝓝 0) by simpa using (tendsto_const_nhds (x := K₀)).mul (continuous_abs.tendsto 0)).eventually (gt_mem_nhds hε)
    filter_upwards [((h1.and h2).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin] with lam ⟨⟨hlam, hK⟩, hne⟩
    have ha_pos : 0 < |lam| := abs_pos.mpr hne
    rw [Real.dist_eq, show Real.sqrt (2 * (Z₁₂ lam) ^ 2 * (1 - ∑' i : ℕ, (p lam i) ^ 2)) / |lam| - 2 * ‖x₀‖ * ‖y₀‖ * ‖Y‖ =
        (Real.sqrt (2 * (Z₁₂ lam) ^ 2 * (1 - ∑' i : ℕ, (p lam i) ^ 2)) - |lam| * (2 * ‖x₀‖ * ‖y₀‖ * ‖Y‖)) / |lam| by field_simp [ha_pos.ne'], abs_div, abs_of_pos ha_pos]
    calc _ ≤ (K₀ * lam ^ 2) / |lam| := div_le_div_of_nonneg_right (hsqrt_err lam hlam) ha_pos.le
      _ = K₀ * |lam| := by rw [← sq_abs lam]; field_simp [ha_pos.ne']
      _ < ε := hK
  have hnum_sq : Tendsto (fun lam : ℝ => (2 * (Z₁₂ lam) ^ 2 * (1 - ∑' i : ℕ, (p lam i) ^ 2)) / lam ^ 2) (𝓝[≠] 0) (𝓝 (4 * ‖x₀‖ ^ 2 * ‖y₀‖ ^ 2 * ‖Y‖ ^ 2)) := by
    have hnn : ∀ lam, 0 ≤ 2 * (Z₁₂ lam) ^ 2 * (1 - ∑' i : ℕ, (p lam i) ^ 2) := fun lam =>
      ge_of_tendsto (hswap_lim lam) (Eventually.of_forall fun M => windowAntisymNormSq_nonneg T _ _ _)
    exact ((hnum_sqrt.pow 2).congr fun lam => by rw [div_pow, Real.sq_sqrt (hnn lam), sq_abs]).trans (le_of_eq (by congr 1; ring))
  have hdiv : Tendsto (fun lam : ℝ => (1 - ∑' i : ℕ, (p lam i) ^ 2) / lam ^ 2) (𝓝[≠] 0) (𝓝 ((4 * ‖x₀‖ ^ 2 * ‖y₀‖ ^ 2 * ‖Y‖ ^ 2) / (2 * (‖x₀‖ ^ 2 * ‖y₀‖ ^ 2) ^ 2))) :=
    (hnum_sq.div ((tendsto_const_nhds (x := (2 : ℝ))).mul (hZ_lim.pow 2)) (by positivity)).congr fun lam => by
      have hZ_ne : Z₁₂ lam ≠ 0 := (hZ_pos lam).ne'; simp only [Pi.div_apply]; field_simp [hZ_ne]
  exact hdiv.trans (le_of_eq (by congr 1; field_simp [hx₀.ne', hy₀.ne']; ring))

end PurityLossReduction

/-! ### Section 4: Physical First-Cap Specialization & `-4N` Two-Time `F₂₂` Return -/

section PhysicalFirstCap

/-- **Physical First-Cap Dirac Source (Two Times, Both Local Gradings, `N` Flavors × `2` Charges):**
fixes ONE physical two-JT dataset `(N, β, t₁, t₂, Z₁, Z₂)` with BOTH factor-1 and factor-2 parity
gradings `(G₁, G₂)`, conserved `U(1)` flavor-charge unitaries `Q_flavor` on factor 1, charge-conjugation
and flavor-permutation isometries `(sym₁, sym₂)` on `(H₁, H₂)`, even vacuum product `x₀ ⊗ y₀`, odd
integrated first-cap words `w₁, w₂`, exact interacting Schmidt expansions `(Z₁₂(λ), p_spec(λ))`, and
order-two Duhamel remainders. Both local orthogonalities and the `2N` factor are earned, not assumed. -/
structure FirstCapDiracSource
    (H₁ H₂ H₁₂ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₁₂] [InnerProductSpace ℂ H₁₂] [CompleteSpace H₁₂] where
  T : StandardHilbertTensor H₁ H₂ H₁₂
  G₁ : GradedHilbertParity H₁
  G₂ : GradedHilbertParity H₂
  e₁ : ℕ → H₁
  e₂ : ℕ → H₂
  he₁ : IsSubOrthonormal e₁
  he₂ : IsSubOrthonormal e₂
  hparseval₁ : ∀ x y : H₁, HasSum (fun i : ℕ => ⟪x, e₁ i⟫_ℂ * ⟪e₁ i, y⟫_ℂ) ⟪x, y⟫_ℂ
  hparseval₂ : ∀ x y : H₂, HasSum (fun j : ℕ => ⟪x, e₂ j⟫_ℂ * ⟪e₂ j, y⟫_ℂ) ⟪x, y⟫_ℂ
  N : ℕ
  hN : 1 ≤ N
  β : ℝ
  hβ : 0 < β
  t₁ : ℝ
  t₂ : ℝ
  Z₁ : ℝ
  Z₂ : ℝ
  hZ₁ : 0 < Z₁
  hZ₂ : 0 < Z₂
  x₀ : Bool → H₁
  y₀ : Bool → H₂
  hx₀_norm : ∀ τ, ‖x₀ τ‖ ^ 2 = Z₁
  hy₀_norm : ∀ τ, ‖y₀ τ‖ ^ 2 = Z₂
  hx₀_even : ∀ τ, G₁.parity (x₀ τ) = x₀ τ
  hy₀_even : ∀ τ, G₂.parity (y₀ τ) = y₀ τ
  w₁ : Bool → Bool × Fin N → ℝ → H₁
  w₂ : Bool → Bool × Fin N → ℝ → H₂
  hw₁_cont : ∀ τ p, Continuous (w₁ τ p)
  hw₂_cont : ∀ τ p, Continuous (w₂ τ p)
  hw₁_odd : ∀ τ p s, G₁.parity (w₁ τ p s) = -(w₁ τ p s)
  hw₂_odd : ∀ τ p s, G₂.parity (w₂ τ p s) = -(w₂ τ p s)
  Q_flavor : Fin N → H₁ ≃ₗᵢ[ℂ] H₁
  hQ_flavor : ∀ τ (f : Fin N) (p : Bool × Fin N) (s : ℝ),
    Q_flavor f (w₁ τ p s) = (if p.2 = f then (if p.1 then -Complex.I else Complex.I) else (1 : ℂ)) • w₁ τ p s
  sym₁ : Bool × Fin N → H₁ ≃ₗᵢ[ℂ] H₁
  sym₂ : Bool × Fin N → H₂ ≃ₗᵢ[ℂ] H₂
  hsym₁ : ∀ τ (p : Bool × Fin N) (s : ℝ), sym₁ p (w₁ τ (false, ⟨0, hN⟩) s) = w₁ τ p s
  hsym₂ : ∀ τ (p : Bool × Fin N) (s : ℝ), sym₂ p (w₂ τ (false, ⟨0, hN⟩) s) = w₂ τ p s
  X : Bool → ℝ → H₁₂
  Z₁₂ : ℝ → ℝ
  hZ₁₂_pos : ∀ lam, 0 < Z₁₂ lam
  u : Bool → ℝ → ℕ → H₁
  v : Bool → ℝ → ℕ → H₂
  p_spec : Bool → ℝ → ℕ → ℝ
  hu : ∀ τ lam, IsSubOrthonormal (u τ lam)
  hv : ∀ τ lam, IsSubOrthonormal (v τ lam)
  huv_unit : ∀ τ lam k, 0 < p_spec τ lam k → ‖u τ lam k‖ = 1 ∧ ‖v τ lam k‖ = 1
  hp_nn : ∀ τ lam k, 0 ≤ p_spec τ lam k
  hp_sum : ∀ τ lam, Summable (p_spec τ lam)
  hp_one : ∀ τ lam, ∑' k, p_spec τ lam k = 1
  hschmidt : ∀ τ lam, HasSum (fun k : ℕ =>
    (Real.sqrt (Z₁₂ lam * p_spec τ lam k) : ℂ) • T.tensor (u τ lam k) (v τ lam k)) (X τ lam)
  C_R : ℝ
  δ₀ : ℝ
  hC_R : 0 ≤ C_R
  hδ₀ : 0 < δ₀
  hduhamel : ∀ τ (lam : ℝ), |lam| < δ₀ →
    ‖X τ lam - (T.tensor (x₀ τ) (y₀ τ) + (lam : ℂ) •
      ∑ p : Bool × Fin N, ∫ s in (0 : ℝ)..1,
        (-(Complex.ofReal (β / 2) + Complex.I * ((if τ then t₂ else t₁) : ℂ))) •
          T.tensor (w₁ τ p s) (w₂ τ p s))‖ ≤ C_R * lam ^ 2

variable {H₁ H₂ H₁₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₁₂] [InnerProductSpace ℂ H₁₂] [CompleteSpace H₁₂]

/-- Single `(charge, flavor)` first-cap tangent vector in `H₁₂`. -/
def firstCapDirection (S : FirstCapDiracSource H₁ H₂ H₁₂) (τ : Bool) (p : Bool × Fin S.N) : H₁₂ :=
  ∫ s in (0 : ℝ)..1, (-(Complex.ofReal (S.β / 2) + Complex.I * ((if τ then S.t₂ else S.t₁) : ℂ))) •
    S.T.tensor (S.w₁ τ p s) (S.w₂ τ p s)

/-- Single-charge, single-flavor squared norm `A_τ = ‖firstCapDirection S τ (false, 0)‖²`. -/
def firstCapSectorNormSq (S : FirstCapDiracSource H₁ H₂ H₁₂) (τ : Bool) : ℝ :=
  ‖firstCapDirection S τ (false, ⟨0, S.hN⟩)‖ ^ 2

/-- Total first-cap tangent vector `Y_τ = ∑_{(b, f)} firstCapDirection S τ (b, f)`. -/
def firstCapTangent (S : FirstCapDiracSource H₁ H₂ H₁₂) (τ : Bool) : H₁₂ :=
  ∑ p : Bool × Fin S.N, firstCapDirection S τ p

/-- Exact interacting reduced purity `P_τ(λ) = ∑' i, (p_τ(λ)_i)²` at time `τ` and coupling `λ`. -/
def interactingPurity (S : FirstCapDiracSource H₁ H₂ H₁₂) (τ : Bool) (lam : ℝ) : ℝ :=
  ∑' i : ℕ, (S.p_spec τ lam i) ^ 2

/-- Exact interacting two-time purity product `F₂₂(λ) = P_{t₁}(λ) * P_{t₂}(λ)`. -/
def interactingF22 (S : FirstCapDiracSource H₁ H₂ H₁₂) (lam : ℝ) : ℝ :=
  interactingPurity S false lam * interactingPurity S true lam

private lemma continuous_firstCapIntegrand (S : FirstCapDiracSource H₁ H₂ H₁₂) (τ : Bool) (p : Bool × Fin S.N) :
    Continuous (fun s : ℝ => (-(Complex.ofReal (S.β / 2) + Complex.I * ((if τ then S.t₂ else S.t₁) : ℂ))) •
      S.T.tensor (S.w₁ τ p s) (S.w₂ τ p s)) :=
  continuous_const.smul (S.T.tensor.isBoundedBilinearMap.continuous.comp ((S.hw₁_cont τ p).prodMk (S.hw₂_cont τ p)))

/-- Earned factor-1 orthogonality across distinct `(charge, flavor)` sectors from `Q_flavor`. -/
theorem firstCapWord_flavorCharge_orth (S : FirstCapDiracSource H₁ H₂ H₁₂) (τ : Bool)
    {p q : Bool × Fin S.N} (hpq : p ≠ q) (s₁ s₂ : ℝ) :
    ⟪S.w₁ τ p s₁, S.w₁ τ q s₂⟫_ℂ = 0 := by
  refine unitary_eigen_inner_zero (S.Q_flavor p.2) (S.hQ_flavor τ p.2 p s₁) (S.hQ_flavor τ p.2 q s₂) ?_
  by_cases hf : q.2 = p.2
  · have hb : p.1 ≠ q.1 := fun h => hpq (Prod.ext h hf.symm)
    cases hbp : p.1 <;> cases hbq : q.1
    · exact absurd (hbp.trans hbq.symm) hb
    · simp [hf, Complex.I_mul_I]; norm_num
    · simp [hf, Complex.I_mul_I]; norm_num
    · exact absurd (hbp.trans hbq.symm) hb
  · cases hbp : p.1 <;> simp [hf]
    · intro h; have := congrArg Complex.im h; simp at this
    · intro h; have := congrArg Complex.im h; simp at this

private lemma conj_intervalIntegral (f : ℝ → ℂ) (hf : Continuous f) :
    star (∫ s in (0 : ℝ)..1, f s) = ∫ s in (0 : ℝ)..1, star (f s) := by
  have h := (Complex.conjCLE.toContinuousLinearMap).intervalIntegral_comp_comm (hf.intervalIntegrable (μ := volume) 0 1)
  simpa only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.star_def] using h.symm

theorem firstCapDirection_inner_eq (S : FirstCapDiracSource H₁ H₂ H₁₂) (τ : Bool)
    (p q : Bool × Fin S.N) :
    ⟪firstCapDirection S τ p, firstCapDirection S τ q⟫_ℂ =
      ((-(Complex.ofReal (S.β / 2) + Complex.I * ((if τ then S.t₂ else S.t₁) : ℂ))) *
       star (-(Complex.ofReal (S.β / 2) + Complex.I * ((if τ then S.t₂ else S.t₁) : ℂ)))) *
      ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
        ⟪S.w₁ τ p s₂, S.w₁ τ q s₁⟫_ℂ * ⟪S.w₂ τ p s₂, S.w₂ τ q s₁⟫_ℂ := by
  set z := -(Complex.ofReal (S.β / 2) + Complex.I * ((if τ then S.t₂ else S.t₁) : ℂ))
  have h1 : ⟪firstCapDirection S τ p, firstCapDirection S τ q⟫_ℂ =
      ∫ s₁ in (0 : ℝ)..1, ⟪firstCapDirection S τ p, z • S.T.tensor (S.w₁ τ q s₁) (S.w₂ τ q s₁)⟫_ℂ :=
    ((innerSL ℂ (firstCapDirection S τ p)).restrictScalars ℝ).intervalIntegral_comp_comm
      ((continuous_firstCapIntegrand S τ q).intervalIntegrable (μ := volume) 0 1) |>.symm
  rw [h1, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s₁ _ => ?_
  rw [← inner_conj_symm]
  have h2 : ⟪z • S.T.tensor (S.w₁ τ q s₁) (S.w₂ τ q s₁), firstCapDirection S τ p⟫_ℂ =
      ∫ s₂ in (0 : ℝ)..1, ⟪z • S.T.tensor (S.w₁ τ q s₁) (S.w₂ τ q s₁), z • S.T.tensor (S.w₁ τ p s₂) (S.w₂ τ p s₂)⟫_ℂ :=
    ((innerSL ℂ (z • S.T.tensor (S.w₁ τ q s₁) (S.w₂ τ q s₁))).restrictScalars ℝ).intervalIntegral_comp_comm
      ((continuous_firstCapIntegrand S τ p).intervalIntegrable (μ := volume) 0 1) |>.symm
  rw [h2, ← Complex.star_def, conj_intervalIntegral _ (Continuous.inner continuous_const (continuous_firstCapIntegrand S τ p)),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s₂ _ => ?_
  rw [Complex.star_def, inner_conj_symm, inner_smul_left, inner_smul_right, S.T.inner_tensor, ← Complex.star_def]; ring

/-- Earned equal sector squared norms from charge-conjugation & flavor-permutation isometries `(sym₁, sym₂)`. -/
theorem firstCapDirection_norm_sq_eq (S : FirstCapDiracSource H₁ H₂ H₁₂) (τ : Bool) (p : Bool × Fin S.N) :
    ‖firstCapDirection S τ p‖ ^ 2 = firstCapSectorNormSq S τ := by
  apply Complex.ofReal_injective
  have h1 : ∀ r, ((‖firstCapDirection S τ r‖ ^ 2 : ℝ) : ℂ) = ⟪firstCapDirection S τ r, firstCapDirection S τ r⟫_ℂ :=
    fun r => by simp [inner_self_eq_norm_sq_to_K]
  unfold firstCapSectorNormSq; rw [h1, h1, firstCapDirection_inner_eq, firstCapDirection_inner_eq]
  congr 1; refine intervalIntegral.integral_congr fun s₁ _ => intervalIntegral.integral_congr fun s₂ _ => ?_
  rw [← S.hsym₁ τ p s₂, ← S.hsym₁ τ p s₁, (S.sym₁ p).inner_map_map,
      ← S.hsym₂ τ p s₂, ← S.hsym₂ τ p s₁, (S.sym₂ p).inner_map_map]

/-- **Earned `2N` Squared Norm Identity:** `‖firstCapTangent S τ‖² = 2 * N * firstCapSectorNormSq S τ`. -/
theorem firstCapTangent_norm_sq (S : FirstCapDiracSource H₁ H₂ H₁₂) (τ : Bool) :
    ‖firstCapTangent S τ‖ ^ 2 = 2 * (S.N : ℝ) * firstCapSectorNormSq S τ := by
  have horth : Pairwise fun p q : Bool × Fin S.N => ⟪firstCapDirection S τ p, firstCapDirection S τ q⟫_ℂ = 0 := by
    intro p q hpq; rw [firstCapDirection_inner_eq]
    have h0 : ∀ s₁ s₂, ⟪S.w₁ τ p s₂, S.w₁ τ q s₁⟫_ℂ * ⟪S.w₂ τ p s₂, S.w₂ τ q s₁⟫_ℂ = 0 := fun s₁ s₂ => by
      rw [firstCapWord_flavorCharge_orth S τ hpq s₂ s₁, zero_mul]
    simp [h0]
  apply Complex.ofReal_injective
  have h1 : ((‖firstCapTangent S τ‖ ^ 2 : ℝ) : ℂ) = ⟪firstCapTangent S τ, firstCapTangent S τ⟫_ℂ := by
    simp [inner_self_eq_norm_sq_to_K]
  rw [h1]; unfold firstCapTangent; rw [sum_inner]
  have hsum : (∑ p : Bool × Fin S.N, ⟪firstCapDirection S τ p, ∑ q : Bool × Fin S.N, firstCapDirection S τ q⟫_ℂ) =
      ∑ p : Bool × Fin S.N, ((firstCapSectorNormSq S τ : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_sum, Finset.sum_eq_single p (fun q _ hqp => horth hqp.symm) (fun h => absurd (Finset.mem_univ p) h)]
    have hs : ⟪firstCapDirection S τ p, firstCapDirection S τ p⟫_ℂ = ((‖firstCapDirection S τ p‖ ^ 2 : ℝ) : ℂ) := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [hs, firstCapDirection_norm_sq_eq S τ p]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]

/-- **Earned Local Orthogonalities of `firstCapTangent` from `(G₁, G₂)` Grading:** -/
theorem firstCapTangent_local_orth (S : FirstCapDiracSource H₁ H₂ H₁₂) (τ : Bool) :
    (∀ v : H₂, ⟪S.T.tensor (S.x₀ τ) v, firstCapTangent S τ⟫_ℂ = 0) ∧
    (∀ u : H₁, ⟪S.T.tensor u (S.y₀ τ), firstCapTangent S τ⟫_ℂ = 0) := by
  refine ⟨fun v => ?_, fun u => ?_⟩
  · unfold firstCapTangent; rw [inner_sum]; refine Finset.sum_eq_zero fun p _ => ?_
    have hcomm := ((innerSL ℂ (S.T.tensor (S.x₀ τ) v)).restrictScalars ℝ).intervalIntegral_comp_comm ((continuous_firstCapIntegrand S τ p).intervalIntegrable (μ := volume) 0 1)
    unfold firstCapDirection; change (ContinuousLinearMap.restrictScalars ℝ (innerSL ℂ (S.T.tensor (S.x₀ τ) v))) _ = 0; rw [← hcomm]
    change (∫ s in (0 : ℝ)..1, ⟪S.T.tensor (S.x₀ τ) v, (-(Complex.ofReal (S.β / 2) + Complex.I * ((if τ then S.t₂ else S.t₁) : ℂ))) • S.T.tensor (S.w₁ τ p s) (S.w₂ τ p s)⟫_ℂ) = 0
    simp only [inner_smul_right, S.T.inner_tensor, graded_even_odd_inner_zero S.G₁ (S.hx₀_even τ) (S.hw₁_odd τ p _), zero_mul, mul_zero, intervalIntegral.integral_zero]
  · unfold firstCapTangent; rw [inner_sum]; refine Finset.sum_eq_zero fun p _ => ?_
    have hcomm := ((innerSL ℂ (S.T.tensor u (S.y₀ τ))).restrictScalars ℝ).intervalIntegral_comp_comm ((continuous_firstCapIntegrand S τ p).intervalIntegrable (μ := volume) 0 1)
    unfold firstCapDirection; change (ContinuousLinearMap.restrictScalars ℝ (innerSL ℂ (S.T.tensor u (S.y₀ τ)))) _ = 0; rw [← hcomm]
    change (∫ s in (0 : ℝ)..1, ⟪S.T.tensor u (S.y₀ τ), (-(Complex.ofReal (S.β / 2) + Complex.I * ((if τ then S.t₂ else S.t₁) : ℂ))) • S.T.tensor (S.w₁ τ p s) (S.w₂ τ p s)⟫_ℂ) = 0
    simp only [inner_smul_right, S.T.inner_tensor, graded_even_odd_inner_zero S.G₂ (S.hy₀_even τ) (S.hw₂_odd τ p _), mul_zero, intervalIntegral.integral_zero]

private lemma windowNormSq_firstCapTangent_tendsto (S : FirstCapDiracSource H₁ H₂ H₁₂) (τ : Bool) :
    Tendsto (fun M : ℕ => windowNormSq S.T (fun i : Fin M => S.e₁ i.val) (fun j : Fin M => S.e₂ j.val)
        (firstCapTangent S τ))
      atTop (𝓝 (‖firstCapTangent S τ‖ ^ 2)) := by
  set z := -(Complex.ofReal (S.β / 2) + Complex.I * ((if τ then S.t₂ else S.t₁) : ℂ))
  let F : Bool × Fin S.N → Bool × Fin S.N → ℕ → ℝ → ℝ → ℂ := fun p q M s₁ s₂ =>
    windowInner (fun i : Fin M => S.e₁ i.val) (S.w₁ τ q s₂) (S.w₁ τ p s₁) *
    windowInner (fun j : Fin M => S.e₂ j.val) (S.w₂ τ q s₂) (S.w₂ τ p s₁)
  have hF_split : ∀ (p q : Bool × Fin S.N) (M : ℕ) (s₁ : ℝ), (∫ s₂ in (0 : ℝ)..1, F p q M s₁ s₂) =
      ∑ i : Fin M, ∑ j : Fin M, (⟪S.e₁ i.val, S.w₁ τ p s₁⟫_ℂ * ⟪S.e₂ j.val, S.w₂ τ p s₁⟫_ℂ) *
        ∫ s₂ in (0 : ℝ)..1, ⟪S.w₁ τ q s₂, S.e₁ i.val⟫_ℂ * ⟪S.w₂ τ q s₂, S.e₂ j.val⟫_ℂ := fun p q M s₁ => by
    have hc : ∀ i j : Fin M, Continuous (fun s₂ : ℝ => (⟪S.e₁ i.val, S.w₁ τ p s₁⟫_ℂ * ⟪S.e₂ j.val, S.w₂ τ p s₁⟫_ℂ) *
        (⟪S.w₁ τ q s₂, S.e₁ i.val⟫_ℂ * ⟪S.w₂ τ q s₂, S.e₂ j.val⟫_ℂ)) := fun _ _ =>
      continuous_const.mul ((Continuous.inner (S.hw₁_cont τ q) continuous_const).mul (Continuous.inner (S.hw₂_cont τ q) continuous_const))
    have hp : (∫ s₂ in (0 : ℝ)..1, ∑ i : Fin M, ∑ j : Fin M, (⟪S.e₁ i.val, S.w₁ τ p s₁⟫_ℂ * ⟪S.e₂ j.val, S.w₂ τ p s₁⟫_ℂ) *
        (⟪S.w₁ τ q s₂, S.e₁ i.val⟫_ℂ * ⟪S.w₂ τ q s₂, S.e₂ j.val⟫_ℂ)) =
        ∑ i : Fin M, ∑ j : Fin M, (⟪S.e₁ i.val, S.w₁ τ p s₁⟫_ℂ * ⟪S.e₂ j.val, S.w₂ τ p s₁⟫_ℂ) *
          ∫ s₂ in (0 : ℝ)..1, ⟪S.w₁ τ q s₂, S.e₁ i.val⟫_ℂ * ⟪S.w₂ τ q s₂, S.e₂ j.val⟫_ℂ := by
      rw [intervalIntegral.integral_finset_sum fun i _ => (continuous_finset_sum _ fun j _ => hc i j).intervalIntegrable (μ := volume) 0 1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finset_sum fun j _ => (hc i j).intervalIntegrable (μ := volume) 0 1]
      exact Finset.sum_congr rfl fun _ _ => intervalIntegral.integral_const_mul _ _
    rw [← hp]; refine intervalIntegral.integral_congr fun s₂ _ => ?_
    dsimp only [F]; unfold windowInner; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hLHS : ∀ M : ℕ, ((windowNormSq S.T (fun i : Fin M => S.e₁ i.val) (fun j : Fin M => S.e₂ j.val) (firstCapTangent S τ) : ℝ) : ℂ) =
      ∑ p : Bool × Fin S.N, ∑ q : Bool × Fin S.N, (z * star z) * ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, F p q M s₁ s₂ := by
    intro M
    have hmat : ∀ (i j : Fin M), windowMat S.T (fun k : Fin M => S.e₁ k.val) (fun k : Fin M => S.e₂ k.val) (firstCapTangent S τ) i j =
        ∑ p : Bool × Fin S.N, ∫ s₁ in (0 : ℝ)..1, z * (⟪S.e₁ i.val, S.w₁ τ p s₁⟫_ℂ * ⟪S.e₂ j.val, S.w₂ τ p s₁⟫_ℂ) := fun i j => by
      unfold windowMat firstCapTangent; rw [inner_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      have hcomm := ((innerSL ℂ (S.T.tensor (S.e₁ i.val) (S.e₂ j.val))).restrictScalars ℝ).intervalIntegral_comp_comm
        ((continuous_firstCapIntegrand S τ p).intervalIntegrable (μ := volume) 0 1)
      unfold firstCapDirection; change (ContinuousLinearMap.restrictScalars ℝ (innerSL ℂ (S.T.tensor (S.e₁ i.val) (S.e₂ j.val)))) _ = _
      rw [← hcomm]; refine intervalIntegral.integral_congr fun s _ => ?_
      change ⟪S.T.tensor (S.e₁ i.val) (S.e₂ j.val), z • S.T.tensor (S.w₁ τ p s) (S.w₂ τ p s)⟫_ℂ = _; rw [inner_smul_right, S.T.inner_tensor]
    have hnorm_c : ∀ c : ℂ, ((‖c‖ ^ 2 : ℝ) : ℂ) = c * star c := fun c => by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    unfold windowNormSq; simp only [Complex.ofReal_sum, hnorm_c, hmat]
    have hprod : ∀ i j : Fin M,
        (∑ p : Bool × Fin S.N, ∫ s₁ in (0 : ℝ)..1, z * (⟪S.e₁ i.val, S.w₁ τ p s₁⟫_ℂ * ⟪S.e₂ j.val, S.w₂ τ p s₁⟫_ℂ)) *
        star (∑ q : Bool × Fin S.N, ∫ s₂ in (0 : ℝ)..1, z * (⟪S.e₁ i.val, S.w₁ τ q s₂⟫_ℂ * ⟪S.e₂ j.val, S.w₂ τ q s₂⟫_ℂ)) =
        ∑ p : Bool × Fin S.N, ∑ q : Bool × Fin S.N, (z * star z) *
          ((∫ s₁ in (0 : ℝ)..1, ⟪S.e₁ i.val, S.w₁ τ p s₁⟫_ℂ * ⟪S.e₂ j.val, S.w₂ τ p s₁⟫_ℂ) *
           (∫ s₂ in (0 : ℝ)..1, ⟪S.w₁ τ q s₂, S.e₁ i.val⟫_ℂ * ⟪S.w₂ τ q s₂, S.e₂ j.val⟫_ℂ)) := fun i j => by
      rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
      have hstar_int : star (∫ s₂ in (0 : ℝ)..1, z * (⟪S.e₁ i.val, S.w₁ τ q s₂⟫_ℂ * ⟪S.e₂ j.val, S.w₂ τ q s₂⟫_ℂ)) =
          star z * ∫ s₂ in (0 : ℝ)..1, ⟪S.w₁ τ q s₂, S.e₁ i.val⟫_ℂ * ⟪S.w₂ τ q s₂, S.e₂ j.val⟫_ℂ := by
        rw [conj_intervalIntegral (fun s₂ => z * (⟪S.e₁ i.val, S.w₁ τ q s₂⟫_ℂ * ⟪S.e₂ j.val, S.w₂ τ q s₂⟫_ℂ))
          (continuous_const.mul ((Continuous.inner continuous_const (S.hw₁_cont τ q)).mul (Continuous.inner continuous_const (S.hw₂_cont τ q)))),
          ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s₂ _ => by simp only [star_mul', Complex.star_def, inner_conj_symm]
      rw [hstar_int, intervalIntegral.integral_const_mul]; ring
    simp_rw [hprod]
    trans ∑ p : Bool × Fin S.N, ∑ q : Bool × Fin S.N, (z * star z) * ∑ i : Fin M, ∑ j : Fin M,
        ((∫ s₁ in (0 : ℝ)..1, ⟪S.e₁ i.val, S.w₁ τ p s₁⟫_ℂ * ⟪S.e₂ j.val, S.w₂ τ p s₁⟫_ℂ) *
         (∫ s₂ in (0 : ℝ)..1, ⟪S.w₁ τ q s₂, S.e₁ i.val⟫_ℂ * ⟪S.w₂ τ q s₂, S.e₂ j.val⟫_ℂ))
    · calc _ = ∑ i, ∑ p, ∑ j, ∑ q, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p, ∑ i, ∑ j, ∑ q, _ := Finset.sum_comm
        _ = ∑ p, ∑ i, ∑ q, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p, ∑ q, ∑ i, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp_rw [← Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => congrArg _ ?_
    simp_rw [hF_split p q M]
    have hci : ∀ i j : Fin M, Continuous (fun s₁ : ℝ => (⟪S.e₁ i.val, S.w₁ τ p s₁⟫_ℂ * ⟪S.e₂ j.val, S.w₂ τ p s₁⟫_ℂ) *
        ∫ s₂ in (0 : ℝ)..1, ⟪S.w₁ τ q s₂, S.e₁ i.val⟫_ℂ * ⟪S.w₂ τ q s₂, S.e₂ j.val⟫_ℂ) := fun _ _ =>
      ((Continuous.inner continuous_const (S.hw₁_cont τ p)).mul (Continuous.inner continuous_const (S.hw₂_cont τ p))).mul continuous_const
    rw [intervalIntegral.integral_finset_sum fun i _ => (continuous_finset_sum _ fun j _ => hci i j).intervalIntegrable (μ := volume) 0 1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finset_sum fun j _ => (hci i j).intervalIntegrable (μ := volume) 0 1]
    exact Finset.sum_congr rfl fun _ _ => (intervalIntegral.integral_mul_const _ _).symm
  have hterm_lim : ∀ p q : Bool × Fin S.N, Tendsto (fun M : ℕ => ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, F p q M s₁ s₂)
      atTop (𝓝 (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, ⟪S.w₁ τ q s₂, S.w₁ τ p s₁⟫_ℂ * ⟪S.w₂ τ q s₂, S.w₂ τ p s₁⟫_ℂ)) := by
    intro p q
    have hcont_wi : ∀ (M : ℕ) (s₁ : ℝ), Continuous (fun s₂ : ℝ => F p q M s₁ s₂) := fun _ _ =>
      (continuous_finset_sum _ fun _ _ => (Continuous.inner (S.hw₁_cont τ q) continuous_const).mul continuous_const).mul
      (continuous_finset_sum _ fun _ _ => (Continuous.inner (S.hw₂_cont τ q) continuous_const).mul continuous_const)
    have hpt_bd : ∀ (M : ℕ) (s₁ s₂ : ℝ), ‖F p q M s₁ s₂‖ ≤ (‖S.w₁ τ p s₁‖ * ‖S.w₂ τ p s₁‖) * (‖S.w₁ τ q s₂‖ * ‖S.w₂ τ q s₂‖) := fun M s₁ s₂ => by
      dsimp only [F]; rw [norm_mul]
      exact (mul_le_mul (norm_windowInner_le (S.he₁.comp (Fin.val : Fin M → ℕ) Fin.val_injective) (S.w₁ τ q s₂) (S.w₁ τ p s₁))
        (norm_windowInner_le (S.he₂.comp (Fin.val : Fin M → ℕ) Fin.val_injective) (S.w₂ τ q s₂) (S.w₂ τ p s₁))
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hinner_lim : ∀ s₁ : ℝ, Tendsto (fun M : ℕ => ∫ s₂ in (0 : ℝ)..1, F p q M s₁ s₂)
        atTop (𝓝 (∫ s₂ in (0 : ℝ)..1, ⟪S.w₁ τ q s₂, S.w₁ τ p s₁⟫_ℂ * ⟪S.w₂ τ q s₂, S.w₂ τ p s₁⟫_ℂ)) := fun s₁ => by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun s₂ => (‖S.w₁ τ p s₁‖ * ‖S.w₂ τ p s₁‖) * (‖S.w₁ τ q s₂‖ * ‖S.w₂ τ q s₂‖))
        (Eventually.of_forall fun M => (hcont_wi M s₁).aestronglyMeasurable)
        (Eventually.of_forall fun M => Eventually.of_forall fun s₂ _ => hpt_bd M s₁ s₂)
        ((continuous_const.mul ((S.hw₁_cont τ q).norm.mul (S.hw₂_cont τ q).norm)).intervalIntegrable (μ := volume) 0 1)
        (Eventually.of_forall fun s₂ _ => ?_)
      have h1 : Tendsto (fun M : ℕ => windowInner (fun i : Fin M => S.e₁ i.val) (S.w₁ τ q s₂) (S.w₁ τ p s₁)) atTop (𝓝 ⟪S.w₁ τ q s₂, S.w₁ τ p s₁⟫_ℂ) :=
        (S.hparseval₁ (S.w₁ τ q s₂) (S.w₁ τ p s₁)).tendsto_sum_nat.congr fun M => (Fin.sum_univ_eq_sum_range _ M).symm
      have h2 : Tendsto (fun M : ℕ => windowInner (fun j : Fin M => S.e₂ j.val) (S.w₂ τ q s₂) (S.w₂ τ p s₁)) atTop (𝓝 ⟪S.w₂ τ q s₂, S.w₂ τ p s₁⟫_ℂ) :=
        (S.hparseval₂ (S.w₂ τ q s₂) (S.w₂ τ p s₁)).tendsto_sum_nat.congr fun M => (Fin.sum_univ_eq_sum_range _ M).symm
      exact h1.mul h2
    have hcont_outer : ∀ M : ℕ, Continuous (fun s₁ : ℝ => ∫ s₂ in (0 : ℝ)..1, F p q M s₁ s₂) := fun M => by
      simp_rw [hF_split p q M]
      exact continuous_finset_sum _ fun _ _ => continuous_finset_sum _ fun _ _ =>
        ((Continuous.inner continuous_const (S.hw₁_cont τ p)).mul (Continuous.inner continuous_const (S.hw₂_cont τ p))).mul continuous_const
    let Cq : ℝ := ∫ s₂ in (0 : ℝ)..1, ‖S.w₁ τ q s₂‖ * ‖S.w₂ τ q s₂‖
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun s₁ => (‖S.w₁ τ p s₁‖ * ‖S.w₂ τ p s₁‖) * Cq)
      (Eventually.of_forall fun M => (hcont_outer M).aestronglyMeasurable)
      (Eventually.of_forall fun M => Eventually.of_forall fun s₁ _ => ?_)
      ((((S.hw₁_cont τ p).norm.mul (S.hw₂_cont τ p).norm).mul continuous_const).intervalIntegrable (μ := volume) 0 1)
      (Eventually.of_forall fun s₁ _ => hinner_lim s₁)
    simpa only [Cq, intervalIntegral.integral_const_mul] using intervalIntegral.norm_integral_le_of_norm_le (a := (0 : ℝ)) (b := 1) (by norm_num)
      (Eventually.of_forall fun s₂ _ => hpt_bd M s₁ s₂) ((continuous_const.mul ((S.hw₁_cont τ q).norm.mul (S.hw₂_cont τ q).norm)).intervalIntegrable (μ := volume) 0 1)
  have hRHS_eq : ∑ p : Bool × Fin S.N, ∑ q : Bool × Fin S.N, (z * star z) *
      (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, ⟪S.w₁ τ q s₂, S.w₁ τ p s₁⟫_ℂ * ⟪S.w₂ τ q s₂, S.w₂ τ p s₁⟫_ℂ) =
      ((‖firstCapTangent S τ‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ((‖firstCapTangent S τ‖ ^ 2 : ℝ) : ℂ) = ⟪firstCapTangent S τ, firstCapTangent S τ⟫_ℂ := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [h1]; unfold firstCapTangent; simp_rw [sum_inner, inner_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => (firstCapDirection_inner_eq S τ p q).symm
  have hC_lim : Tendsto (fun M : ℕ => ((windowNormSq S.T (fun i : Fin M => S.e₁ i.val) (fun j : Fin M => S.e₂ j.val)
      (firstCapTangent S τ) : ℝ) : ℂ)) atTop (𝓝 ((‖firstCapTangent S τ‖ ^ 2 : ℝ) : ℂ)) := by
    simp_rw [hLHS]; rw [← hRHS_eq]
    exact tendsto_finset_sum _ fun p _ => tendsto_finset_sum _ fun q _ =>
      (tendsto_const_nhds (x := z * star z)).mul (hterm_lim p q)
  simpa only [Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.continuousAt.tendsto.comp hC_lim

/-- **Master First-Cap `-4N` Return (`[λ²] F₂₂ = -(4N / (Z₁ Z₂)) (A_{t₁} + A_{t₂})`):**
for any `FirstCapDiracSource S` (arbitrary separable Hilbert spaces, both times `t₁, t₂` including
`t = 0`, exact interacting partition `Z₁₂(λ)` retained throughout, both local orthogonalities earned
from `(G₁, G₂)`, and `2N` earned from conserved `U(1)` flavor-charge unitaries and charge/flavor
isometries), proves both single-time quadratic purity-loss limits and the exact two-time `F₂₂`
quadratic coefficient. -/
theorem first_cap_f22_lambda2_return (S : FirstCapDiracSource H₁ H₂ H₁₂) :
    (∀ τ : Bool, ‖firstCapTangent S τ‖ ^ 2 = 2 * (S.N : ℝ) * firstCapSectorNormSq S τ) ∧
    (∀ τ : Bool, Tendsto (fun lam : ℝ => (1 - interactingPurity S τ lam) / lam ^ 2)
      (𝓝[≠] 0) (𝓝 (4 * (S.N : ℝ) * firstCapSectorNormSq S τ / (S.Z₁ * S.Z₂)))) ∧
    Tendsto (fun lam : ℝ => (interactingF22 S lam - 1) / lam ^ 2)
      (𝓝[≠] 0) (𝓝 (-(4 * (S.N : ℝ) / (S.Z₁ * S.Z₂)) * (firstCapSectorNormSq S false + firstCapSectorNormSq S true))) := by
  have hnorm_sq := fun τ => firstCapTangent_norm_sq S τ
  have hpur : ∀ τ : Bool, Tendsto (fun lam : ℝ => (1 - interactingPurity S τ lam) / lam ^ 2) (𝓝[≠] 0) (𝓝 (4 * (S.N : ℝ) * firstCapSectorNormSq S τ / (S.Z₁ * S.Z₂))) := by
    intro τ
    have hq := purity_loss_quad_coeff_from_swap S.T S.e₁ S.e₂ S.he₁ S.he₂ S.hparseval₁ S.hparseval₂ (S.x₀ τ) (S.y₀ τ)
      (by nlinarith [S.hx₀_norm τ, S.hZ₁, norm_nonneg (S.x₀ τ)]) (by nlinarith [S.hy₀_norm τ, S.hZ₂, norm_nonneg (S.y₀ τ)])
      (firstCapTangent S τ) (firstCapTangent_local_orth S τ).1 (firstCapTangent_local_orth S τ).2 (windowNormSq_firstCapTangent_tendsto S τ)
      (S.X τ) S.Z₁₂ (S.u τ) (S.v τ) (S.p_spec τ) S.hZ₁₂_pos (S.hu τ) (S.hv τ) (S.huv_unit τ)
      (S.hp_nn τ) (S.hp_sum τ) (S.hp_one τ) (S.hschmidt τ) S.C_R S.δ₀ S.hC_R S.hδ₀ (S.hduhamel τ)
    rw [S.hx₀_norm τ, S.hy₀_norm τ, hnorm_sq τ] at hq; exact hq.trans (le_of_eq (by congr 1; ring))
  refine ⟨hnorm_sq, hpur, ?_⟩
  have hP_lim : ∀ τ : Bool, Tendsto (interactingPurity S τ) (𝓝[≠] 0) (𝓝 1) := fun τ => by
    have h0 : Tendsto (fun lam : ℝ => ((1 - interactingPurity S τ lam) / lam ^ 2) * lam ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_pow two_ne_zero, mul_zero] using (hpur τ).mul (((continuous_pow 2).tendsto 0).mono_left nhdsWithin_le_nhds)
    have h1 : Tendsto (fun lam : ℝ => 1 - ((1 - interactingPurity S τ lam) / lam ^ 2) * lam ^ 2) (𝓝[≠] 0) (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    refine h1.congr' ?_; filter_upwards [self_mem_nhdsWithin] with lam hne; have hne' : lam ≠ 0 := hne; field_simp [hne']; ring
  have hcomb : Tendsto (fun lam : ℝ => -((1 - interactingPurity S false lam) / lam ^ 2) * interactingPurity S true lam - (1 - interactingPurity S true lam) / lam ^ 2)
      (𝓝[≠] 0) (𝓝 (-(4 * (S.N : ℝ) / (S.Z₁ * S.Z₂)) * (firstCapSectorNormSq S false + firstCapSectorNormSq S true))) :=
    ((((hpur false).neg).mul (hP_lim true)).sub (hpur true)).trans (le_of_eq (by congr 1; ring))
  refine hcomb.congr' ?_; filter_upwards [self_mem_nhdsWithin] with lam hne; have hne' : lam ≠ 0 := hne; unfold interactingF22; field_simp [hne']; ring

end PhysicalFirstCap

end SixBirdsBH.Replica.Gravitational.ReplicaDirac
