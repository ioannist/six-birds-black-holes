import SixBirdsBH.Replica.Gravitational.ReplicaDiskLimit
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Standard-Form Hilbert Tensor Product, Windowed Cycle Transport, and Simplex Dominated Convergence

Works directly on arbitrary (finite- or infinite-dimensional) complex Hilbert spaces `H₁, H₂, H₁₂`
equipped with a standard-form tensor map `tensor : H₁ →L[ℂ] H₂ →L[ℂ] H₁₂` satisfying
`⟪tensor a b, tensor c d⟫_ℂ = ⟪a, c⟫_ℂ * ⟪b, d⟫_ℂ`, requiring no finite-dimensional matrix
exhaustion of the Type-II Hamiltonians:

1. `IsSubOrthonormal`, `subOrthonormal_bessel`, `StandardHilbertTensor`, `norm_standardTensor`,
   `subOrthonormal_standardTensor_prod`, `subOrthonormal_standardTensor_diag`,
   `schmidt_simple_tensor_sum_le`, and `standardHilbertTensor_euclidean`.
2. `windowMat`, `windowInner`, `norm_windowInner_le`, `hsNorm_windowMat_le`, `windowCycleArgs`,
   `windowCycle`, `norm_windowCycleArgs_le`, `windowCycleMultilinear` (`‖·‖ ≤ 1`, uniform in `M`),
   `windowCycleArgs_simple_tensors`, `separated_windowCycle_expansion_and_tendsto`,
   `windowCycle_truncation_error`, and `schmidt_hasSum_norm_and_inner`.
3. `IsSimplexPoint`, `isSimplexPoint_mono`, `norm_iteratedSimplexIntegral_le`,
   `continuous_iteratedSimplexIntegral`, `iteratedSimplexIntegrable_of_continuous`,
   `iteratedSimplexIntegral_tendsto_of_dominated`, `continuous_multiSimplexIntegral`, and
   `multiSimplexIntegral_tendsto_of_dominated`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.ReplicaSewing

open Matrix Finset Filter Topology MeasureTheory
open SixBirdsBH.Replica SixBirdsBH.Replica.Gravitational.JtCoupledTfdReplica
open SixBirdsBH.Replica.Gravitational.JtDysonAndEnsembleReturn
open scoped BigOperators Matrix InnerProductSpace

/-! ### Section 1: Standard-Form Hilbert Tensor Product & Schmidt-Coordinate Nuclear Test -/

section StandardTensor

/-- Standard-form Hilbert tensor product structure on arbitrary complex Hilbert spaces
`H₁, H₂, H₁₂`, characterized by `⟪tensor a b, tensor c d⟫_ℂ = ⟪a, c⟫_ℂ * ⟪b, d⟫_ℂ`. -/
structure StandardHilbertTensor
    (H₁ H₂ H₁₂ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₁₂] [InnerProductSpace ℂ H₁₂] [CompleteSpace H₁₂] where
  tensor : H₁ →L[ℂ] H₂ →L[ℂ] H₁₂
  inner_tensor : ∀ (a c : H₁) (b d : H₂),
    ⟪tensor a b, tensor c d⟫_ℂ = ⟪a, c⟫_ℂ * ⟪b, d⟫_ℂ

variable {H₁ H₂ H₁₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₁₂] [InnerProductSpace ℂ H₁₂] [CompleteSpace H₁₂]

/-- Exact norm of a simple tensor `‖T.tensor a b‖ = ‖a‖ * ‖b‖`. -/
theorem norm_standardTensor (T : StandardHilbertTensor H₁ H₂ H₁₂) (a : H₁) (b : H₂) :
    ‖T.tensor a b‖ = ‖a‖ * ‖b‖ := by
  have hsq : ‖T.tensor a b‖ ^ 2 = (‖a‖ * ‖b‖) ^ 2 := by
    have hc : ((‖T.tensor a b‖ ^ 2 : ℝ) : ℂ) = (((‖a‖ * ‖b‖) ^ 2 : ℝ) : ℂ) := by
      have h1 : (‖T.tensor a b‖ ^ 2 : ℂ) = ⟪T.tensor a b, T.tensor a b⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; simp
      have h2 : (‖a‖ ^ 2 : ℂ) = ⟪a, a⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; simp
      have h3 : (‖b‖ ^ 2 : ℂ) = ⟪b, b⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; simp
      push_cast; rw [h1, T.inner_tensor, ← h2, ← h3]; ring
    exact Complex.ofReal_injective hc
  nlinarith [hsq, norm_nonneg (T.tensor a b), mul_nonneg (norm_nonneg a) (norm_nonneg b)]

/-- Pairwise-orthogonal family of vectors with norm `≤ 1` (covering both infinite orthonormal
bases and zero-padded finite orthonormal bases). -/
def IsSubOrthonormal {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : ι → H) : Prop :=
  (∀ i, ‖e i‖ ≤ 1) ∧ Pairwise fun i j => ⟪e i, e j⟫_ℂ = 0

lemma IsSubOrthonormal.comp {H ι ι' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : ι → H} (he : IsSubOrthonormal e) (f : ι' → ι) (hf : Function.Injective f) :
    IsSubOrthonormal (e ∘ f) :=
  ⟨fun i => he.1 (f i), fun _ _ hij => he.2 (hf.ne hij)⟩

/-- Bessel's inequality for any finite sub-orthonormal family `e : ι → H`. -/
theorem subOrthonormal_bessel {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] {e : ι → H} (he : IsSubOrthonormal e) (x : H) :
    ∑ i : ι, ‖⟪e i, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  let s : H := ∑ i : ι, ⟪e i, x⟫_ℂ • e i
  have hsx : ⟪s, x⟫_ℂ = ∑ i : ι, ((‖⟪e i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [s, sum_inner, inner_smul_left]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.conj_mul', Complex.ofReal_pow]
  have hxs : ⟪x, s⟫_ℂ = ∑ i : ι, ((‖⟪e i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm x s, hsx, map_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.conj_ofReal _
  have hss : ⟪s, s⟫_ℂ = ∑ i : ι, ((‖⟪e i, x⟫_ℂ‖ ^ 2 * ‖e i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [s, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [he.2 hji])
      (fun h => absurd (Finset.mem_univ i) h)]
    have hself : ⟪e i, e i⟫_ℂ = ((‖e i‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
    rw [hself, ← mul_assoc, Complex.mul_conj', Complex.ofReal_pow, Complex.ofReal_mul]; push_cast; rfl
  have hre : ‖x - s‖ ^ 2 = ‖x‖ ^ 2 - 2 * ∑ i : ι, ‖⟪e i, x⟫_ℂ‖ ^ 2 +
      ∑ i : ι, ‖⟪e i, x⟫_ℂ‖ ^ 2 * ‖e i‖ ^ 2 := by
    have hc : ((‖x - s‖ ^ 2 : ℝ) : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) - ⟪x, s⟫_ℂ - ⟪s, x⟫_ℂ + ⟪s, s⟫_ℂ := by
      have h1 : ((‖x - s‖ ^ 2 : ℝ) : ℂ) = ⟪x - s, x - s⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
      have h2 : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
      rw [h1, h2, inner_sub_left, inner_sub_right, inner_sub_right]; ring
    rw [hxs, hsx, hss, ← Complex.ofReal_sum, ← Complex.ofReal_sum] at hc
    have hre' := congrArg Complex.re hc; simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at hre'
    linarith
  have hle : ∑ i : ι, ‖⟪e i, x⟫_ℂ‖ ^ 2 * ‖e i‖ ^ 2 ≤ ∑ i : ι, ‖⟪e i, x⟫_ℂ‖ ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (sq_nonneg _)
      (by nlinarith [he.1 i, norm_nonneg (e i)])
  nlinarith [sq_nonneg ‖x - s‖, hre, hle]

/-- Product of sub-orthonormal families in `H₁` and `H₂` is sub-orthonormal in `H₁₂`. -/
theorem subOrthonormal_standardTensor_prod {ι₁ ι₂ : Type*}
    (T : StandardHilbertTensor H₁ H₂ H₁₂)
    {u : ι₁ → H₁} {v : ι₂ → H₂} (hu : IsSubOrthonormal u) (hv : IsSubOrthonormal v) :
    IsSubOrthonormal (fun p : ι₁ × ι₂ => T.tensor (u p.1) (v p.2)) := by
  refine ⟨fun p => by rw [norm_standardTensor]; exact mul_le_one₀ (hu.1 p.1) (norm_nonneg _) (hv.1 p.2), ?_⟩
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne; rw [T.inner_tensor]
  by_cases h1 : i₁ = i₂
  · rw [hv.2 (fun h2 => hne (Prod.ext h1 h2)), mul_zero]
  · rw [hu.2 h1, zero_mul]

/-- Diagonal pairing `(u j, v j)` of sub-orthonormal families is sub-orthonormal in `H₁₂`. -/
theorem subOrthonormal_standardTensor_diag {ι : Type*}
    (T : StandardHilbertTensor H₁ H₂ H₁₂)
    {u : ι → H₁} {v : ι → H₂} (hu : IsSubOrthonormal u) (hv : IsSubOrthonormal v) :
    IsSubOrthonormal (fun j : ι => T.tensor (u j) (v j)) :=
  ⟨fun j => by rw [norm_standardTensor]; exact mul_le_one₀ (hu.1 j) (norm_nonneg _) (hv.1 j),
    fun _ _ hij => by dsimp only; rw [T.inner_tensor, hu.2 hij, zero_mul]⟩

/-- **Finite Schmidt-Coordinate Simple-Tensor Nuclear Test:**
for any finite sub-orthonormal families `u : Fin L → H₁`, `v : Fin L → H₂` and any simple tensor
`T.tensor a b`, `∑ j, ‖⟪T.tensor (u j) (v j), T.tensor a b⟫_ℂ‖ ≤ ‖a‖ * ‖b‖`. -/
theorem schmidt_simple_tensor_sum_le {L : ℕ}
    (T : StandardHilbertTensor H₁ H₂ H₁₂)
    {u : Fin L → H₁} {v : Fin L → H₂} (hu : IsSubOrthonormal u) (hv : IsSubOrthonormal v)
    (a : H₁) (b : H₂) :
    ∑ j : Fin L, ‖⟪T.tensor (u j) (v j), T.tensor a b⟫_ℂ‖ ≤ ‖a‖ * ‖b‖ := by
  have hrew : ∀ j : Fin L, ‖⟪T.tensor (u j) (v j), T.tensor a b⟫_ℂ‖ =
      ‖⟪u j, a⟫_ℂ‖ * ‖⟪v j, b⟫_ℂ‖ := fun j => by rw [T.inner_tensor, norm_mul]
  simp_rw [hrew]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
    (fun j => ‖⟪u j, a⟫_ℂ‖) (fun j => ‖⟪v j, b⟫_ℂ‖)
  have hsq : (∑ j : Fin L, ‖⟪u j, a⟫_ℂ‖ * ‖⟪v j, b⟫_ℂ‖) ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 :=
    calc (∑ j : Fin L, ‖⟪u j, a⟫_ℂ‖ * ‖⟪v j, b⟫_ℂ‖) ^ 2
        ≤ (∑ j : Fin L, ‖⟪u j, a⟫_ℂ‖ ^ 2) * (∑ j : Fin L, ‖⟪v j, b⟫_ℂ‖ ^ 2) := hcs
      _ ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := mul_le_mul (subOrthonormal_bessel hu a) (subOrthonormal_bessel hv b)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      _ = (‖a‖ * ‖b‖) ^ 2 := by ring
  nlinarith [hsq, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => mul_nonneg (norm_nonneg ⟪u j, a⟫_ℂ) (norm_nonneg ⟪v j, b⟫_ℂ),
    mul_nonneg (norm_nonneg a) (norm_nonneg b)]

/-- Concrete non-vacuity realization of `StandardHilbertTensor` on finite-dimensional
`EuclideanSpace ℂ A`, `EuclideanSpace ℂ B`, and `EuclideanSpace ℂ (A × B)`. -/
def standardHilbertTensor_euclidean (A B : Type*) [Fintype A] [Fintype B] :
    StandardHilbertTensor (EuclideanSpace ℂ A) (EuclideanSpace ℂ B) (EuclideanSpace ℂ (A × B)) where
  tensor :=
    LinearMap.mkContinuous₂
      { toFun := fun a =>
          { toFun := fun b => WithLp.toLp 2 (fun p : A × B => a.ofLp p.1 * b.ofLp p.2)
            map_add' := fun b₁ b₂ => by ext ⟨i, j⟩; simp [mul_add]
            map_smul' := fun c b => by ext ⟨i, j⟩; simp [mul_left_comm] }
        map_add' := fun a₁ a₂ => by ext b ⟨i, j⟩; simp [add_mul]
        map_smul' := fun c a => by ext b ⟨i, j⟩; simp [mul_assoc] }
      1 (fun a b => by
        rw [one_mul]
        have hsq : ‖WithLp.toLp 2 (fun p : A × B => a.ofLp p.1 * b.ofLp p.2)‖ ^ 2 =
            (‖a‖ * ‖b‖) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
            EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by simp only [norm_mul, mul_pow]
        change ‖WithLp.toLp 2 (fun p : A × B => a.ofLp p.1 * b.ofLp p.2)‖ ≤ ‖a‖ * ‖b‖
        nlinarith [hsq, norm_nonneg (WithLp.toLp 2 (fun p : A × B => a.ofLp p.1 * b.ofLp p.2)),
          mul_nonneg (norm_nonneg a) (norm_nonneg b)])
  inner_tensor := fun a c b d => by
    simp only [LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.star_def, Pi.star_apply,
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring

end StandardTensor

/-! ### Section 2: Windowed Ordinary Hilbert Cycle Functional & Separated Cycle Transport -/

section WindowedCycle

variable {H₁ H₂ H₁₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₁₂] [InnerProductSpace ℂ H₁₂] [CompleteSpace H₁₂]

/-- Finite orthonormal window projection of `Y ∈ H₁₂` onto `Matrix (Fin M) (Fin M) ℂ`. -/
def windowMat {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂)
    (e₁ : Fin M → H₁) (e₂ : Fin M → H₂) (Y : H₁₂) : Matrix (Fin M) (Fin M) ℂ :=
  fun i j => ⟪T.tensor (e₁ i) (e₂ j), Y⟫_ℂ

/-- Windowed inner product `∑ i : Fin M, ⟪x, e i⟫_ℂ * ⟪e i, y⟫_ℂ`. -/
def windowInner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {M : ℕ}
    (e : Fin M → H) (x y : H) : ℂ :=
  ∑ i : Fin M, ⟪x, e i⟫_ℂ * ⟪e i, y⟫_ℂ

/-- Uniform Bessel + Cauchy–Schwarz bound `‖windowInner e x y‖ ≤ ‖x‖ * ‖y‖` independent of `M`. -/
theorem norm_windowInner_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {M : ℕ}
    {e : Fin M → H} (he : IsSubOrthonormal e) (x y : H) :
    ‖windowInner e x y‖ ≤ ‖x‖ * ‖y‖ := by
  unfold windowInner
  have htri : ‖∑ i : Fin M, ⟪x, e i⟫_ℂ * ⟪e i, y⟫_ℂ‖ ≤
      ∑ i : Fin M, ‖⟪e i, x⟫_ℂ‖ * ‖⟪e i, y⟫_ℂ‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => by
      rw [norm_mul, ← inner_conj_symm (e i) x, RCLike.norm_conj]))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
    (fun i => ‖⟪e i, x⟫_ℂ‖) (fun i => ‖⟪e i, y⟫_ℂ‖)
  have hsq : (∑ i : Fin M, ‖⟪e i, x⟫_ℂ‖ * ‖⟪e i, y⟫_ℂ‖) ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 :=
    calc (∑ i : Fin M, ‖⟪e i, x⟫_ℂ‖ * ‖⟪e i, y⟫_ℂ‖) ^ 2
        ≤ (∑ i : Fin M, ‖⟪e i, x⟫_ℂ‖ ^ 2) * (∑ i : Fin M, ‖⟪e i, y⟫_ℂ‖ ^ 2) := hcs
      _ ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := mul_le_mul (subOrthonormal_bessel he x) (subOrthonormal_bessel he y)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      _ = (‖x‖ * ‖y‖) ^ 2 := by ring
  have hnn : 0 ≤ ∑ i : Fin M, ‖⟪e i, x⟫_ℂ‖ * ‖⟪e i, y⟫_ℂ‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact htri.trans (by nlinarith [hsq, hnn, mul_nonneg (norm_nonneg x) (norm_nonneg y)])

/-- Bessel Hilbert–Schmidt contraction `hsNorm (windowMat T e₁ e₂ Y) ≤ ‖Y‖`, uniform in `M`. -/
theorem hsNorm_windowMat_le {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂)
    {e₁ : Fin M → H₁} {e₂ : Fin M → H₂} (he₁ : IsSubOrthonormal e₁) (he₂ : IsSubOrthonormal e₂)
    (Y : H₁₂) :
    hsNorm (windowMat T e₁ e₂ Y) ≤ ‖Y‖ := by
  have hbess : ∑ p : Fin M × Fin M, ‖⟪T.tensor (e₁ p.1) (e₂ p.2), Y⟫_ℂ‖ ^ 2 ≤ ‖Y‖ ^ 2 :=
    subOrthonormal_bessel (subOrthonormal_standardTensor_prod T he₁ he₂) Y
  have hhs_sq : hsNorm (windowMat T e₁ e₂ Y) ^ 2 =
      ∑ p : Fin M × Fin M, ‖⟪T.tensor (e₁ p.1) (e₂ p.2), Y⟫_ℂ‖ ^ 2 := by
    rw [hsNorm_sq, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [windowMat, Complex.normSq_eq_norm_sq]
  nlinarith [hbess, hhs_sq, hsNorm_nonneg (windowMat T e₁ e₂ Y), norm_nonneg Y]

/-- Ordinary `(n + 1)`-copy Hilbert-space windowed cycle contraction on `2(n+1)` vectors in `H₁₂`,
matching `finRotate (n + 1)` orientation on factor 1 and diagonal pairing on factor 2. -/
def windowCycleArgs {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂)
    (e₁ : Fin M → H₁) (e₂ : Fin M → H₂) (n : ℕ)
    (args : Fin (2 * (n + 1)) → H₁₂) : ℂ :=
  ∑ x : Fin (n + 1) → Fin M, ∑ y : Fin (n + 1) → Fin M,
    ∏ r : Fin (n + 1),
      windowMat T e₁ e₂ (args (cycleEvenSlot r)) (x r) (y r) *
      star (windowMat T e₁ e₂ (args (cycleOddSlot r)) (x (finRotate (n + 1) r)) (y r))

/-- Diagonal windowed `(n + 1)`-cycle on a single vector `Y ∈ H₁₂`. -/
def windowCycle {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂)
    (e₁ : Fin M → H₁) (e₂ : Fin M → H₂) (n : ℕ) (Y : H₁₂) : ℂ :=
  windowCycleArgs T e₁ e₂ n (fun _ => Y)

private def windowGramChain {M : ℕ} :
    (n : ℕ) → (Fin (n + 1) → Matrix (Fin M) (Fin M) ℂ) →
      (Fin (n + 1) → Matrix (Fin M) (Fin M) ℂ) → Matrix (Fin M) (Fin M) ℂ
  | 0, U, V => U 0 * (V 0)ᴴ
  | n + 1, U, V => (U 0 * (V 0)ᴴ) * windowGramChain n (fun r => U r.succ) (fun r => V r.succ)

private lemma windowGramChain_entry {M : ℕ} :
    ∀ (n : ℕ) (U V : Fin (n + 1) → Matrix (Fin M) (Fin M) ℂ) (a b : Fin M),
      windowGramChain n U V a b =
        ∑ x : Fin n → Fin M, ∏ r : Fin (n + 1),
          (U r * (V r)ᴴ) ((@Fin.cons _ (fun _ => Fin M) a x) r)
            ((@Fin.snoc _ (fun _ => Fin M) (@Fin.cons _ (fun _ => Fin M) a x) b) r.succ)
  | 0, U, V, a, b => by
      letI : Unique (Fin 0 → Fin M) := ⟨⟨Fin.elim0⟩, fun x => funext fun k => Fin.elim0 k⟩
      simp only [windowGramChain, Fintype.sum_unique]
      rw [Fin.prod_univ_one]
      have h1 : (Fin.succ (0 : Fin 1)) = Fin.last 1 := rfl
      rw [Fin.cons_zero, h1, Fin.snoc_last]
  | n + 1, U, V, a, b => by
      unfold windowGramChain; rw [Matrix.mul_apply]; symm
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin M).sum_comp, Fintype.sum_prod_type]; symm
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [windowGramChain_entry n (fun r => U r.succ) (fun r => V r.succ) c b, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change _ = ∏ r : Fin (n + 2),
        (U r * (V r)ᴴ) ((@Fin.cons _ (fun _ => Fin M) a (@Fin.cons _ (fun _ => Fin M) c x)) r)
          ((@Fin.snoc _ (fun _ => Fin M)
            (@Fin.cons _ (fun _ => Fin M) a (@Fin.cons _ (fun _ => Fin M) c x)) b) r.succ)
      symm; rw [Fin.prod_univ_succ]; symm
      refine congrArg₂ (· * ·) (congrArg₂ _ (by simp) ?_) (Finset.prod_congr rfl fun r _ =>
        congrArg₂ _ (by simp) ?_)
      · rw [← Fin.cons_snoc_eq_snoc_cons, Fin.cons_succ, ← Fin.castSucc_zero, Fin.snoc_castSucc,
          Fin.cons_zero]
      · rw [← Fin.cons_snoc_eq_snoc_cons, Fin.cons_succ, ← Fin.cons_snoc_eq_snoc_cons, Fin.cons_succ,
          ← Fin.cons_snoc_eq_snoc_cons, Fin.cons_succ]

private lemma windowCycle_eq_chain_trace {M : ℕ} (n : ℕ)
    (U V : Fin (n + 1) → Matrix (Fin M) (Fin M) ℂ) :
    (∑ x : Fin (n + 1) → Fin M, ∑ y : Fin (n + 1) → Fin M,
        ∏ r : Fin (n + 1), U r (x r) (y r) * star (V r (x (finRotate (n + 1) r)) (y r))) =
      (windowGramChain n U V).trace := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, windowGramChain_entry]
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin M).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  set ax : Fin (n + 1) → Fin M := @Fin.cons _ (fun _ => Fin M) a x
  have hrot : ∀ r : Fin (n + 1),
      (@Fin.snoc _ (fun _ => Fin M) ax a) r.succ = ax (finRotate (n + 1) r) := fun r => by
    by_cases hr : (r : ℕ) < n
    · have hs : r.succ = (⟨(r : ℕ) + 1, by omega⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
      rw [hs, Fin.snoc_castSucc, finRotate_of_lt hr]
    · have hrl : r = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := r.isLt; omega)
      subst hrl; rw [finRotate_last, Fin.succ_last, Fin.snoc_last]; simp [ax]
  simp_rw [hrot]
  have hentry : ∀ r : Fin (n + 1), (U r * (V r)ᴴ) (ax r) (ax (finRotate (n + 1) r)) =
      ∑ y : Fin M, U r (ax r) y * star (V r (ax (finRotate (n + 1) r)) y) := fun r => by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp_rw [hentry]
  exact (Fintype.prod_sum fun r y => U r (ax r) y * star (V r (ax (finRotate (n + 1) r)) y)).symm

/-- Exact norm bound `‖windowCycleArgs T e₁ e₂ n args‖ ≤ ∏ i, ‖args i‖`, uniform in `M`. -/
theorem norm_windowCycleArgs_le {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂)
    {e₁ : Fin M → H₁} {e₂ : Fin M → H₂} (he₁ : IsSubOrthonormal e₁) (he₂ : IsSubOrthonormal e₂)
    (n : ℕ) (args : Fin (2 * (n + 1)) → H₁₂) :
    ‖windowCycleArgs T e₁ e₂ n args‖ ≤ ∏ i : Fin (2 * (n + 1)), ‖args i‖ := by
  unfold windowCycleArgs
  rw [windowCycle_eq_chain_trace]
  have hchain_hs : ∀ (k : ℕ) (U V : Fin (k + 1) → Matrix (Fin M) (Fin M) ℂ),
      hsNorm (windowGramChain k U V) ≤ ∏ r : Fin (k + 1), hsNorm (U r) * hsNorm (V r) := by
    intro k; induction k with
    | zero =>
      intro U V; dsimp only [windowGramChain]
      rw [Fin.prod_univ_one (fun r : Fin 1 => hsNorm (U r) * hsNorm (V r))]
      simpa only [hsNorm_conjTranspose] using hsNorm_mul_le_hsNorm (U 0) (V 0)ᴴ
    | succ k ih =>
      intro U V; unfold windowGramChain; rw [Fin.prod_univ_succ]
      have h0 : hsNorm (U 0 * (V 0)ᴴ) ≤ hsNorm (U 0) * hsNorm (V 0) := by
        simpa only [hsNorm_conjTranspose] using hsNorm_mul_le_hsNorm (U 0) (V 0)ᴴ
      exact (hsNorm_mul_le_hsNorm _ _).trans (mul_le_mul h0 (ih _ _) (hsNorm_nonneg _)
        (mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _)))
  have htr : ‖(windowGramChain n (fun r => windowMat T e₁ e₂ (args (cycleEvenSlot r)))
      (fun r => windowMat T e₁ e₂ (args (cycleOddSlot r)))).trace‖ ≤
      ∏ r : Fin (n + 1), hsNorm (windowMat T e₁ e₂ (args (cycleEvenSlot r))) *
        hsNorm (windowMat T e₁ e₂ (args (cycleOddSlot r))) := by
    cases n with
    | zero =>
      dsimp only [windowGramChain]
      rw [Fin.prod_univ_one (fun r : Fin 1 => hsNorm (windowMat T e₁ e₂ (args (cycleEvenSlot r))) *
        hsNorm (windowMat T e₁ e₂ (args (cycleOddSlot r))))]
      simpa only [hsNorm_conjTranspose] using norm_trace_mul_le_hsNorm
        (windowMat T e₁ e₂ (args (cycleEvenSlot 0))) (windowMat T e₁ e₂ (args (cycleOddSlot 0)))ᴴ
    | succ m =>
      unfold windowGramChain; rw [Fin.prod_univ_succ]
      have h0 : hsNorm (windowMat T e₁ e₂ (args (cycleEvenSlot 0)) *
          (windowMat T e₁ e₂ (args (cycleOddSlot 0)))ᴴ) ≤
          hsNorm (windowMat T e₁ e₂ (args (cycleEvenSlot 0))) *
            hsNorm (windowMat T e₁ e₂ (args (cycleOddSlot 0))) := by
        simpa only [hsNorm_conjTranspose] using hsNorm_mul_le_hsNorm
          (windowMat T e₁ e₂ (args (cycleEvenSlot 0))) (windowMat T e₁ e₂ (args (cycleOddSlot 0)))ᴴ
      exact (norm_trace_mul_le_hsNorm _ _).trans (mul_le_mul h0 (hchain_hs m _ _)
        (hsNorm_nonneg _) (mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _)))
  refine htr.trans ?_
  have hslot_prod : (∏ r : Fin (n + 1), ‖args (cycleEvenSlot r)‖ * ‖args (cycleOddSlot r)‖) =
      ∏ i : Fin (2 * (n + 1)), ‖args i‖ := by
    let e : Fin (n + 1) × Fin 2 ≃ Fin (2 * (n + 1)) :=
      { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
        invFun := fun i => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
        left_inv := fun ⟨⟨r, hr⟩, ⟨b, hb⟩⟩ => by ext <;> dsimp <;> omega
        right_inv := fun ⟨i, hi⟩ => by ext; dsimp; omega }
    rw [← e.prod_comp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Fin.prod_univ_two]; rfl
  rw [← hslot_prod]
  exact Finset.prod_le_prod (fun _ _ => mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _))
    fun r _ => mul_le_mul (hsNorm_windowMat_le T he₁ he₂ _) (hsNorm_windowMat_le T he₁ he₂ _)
      (hsNorm_nonneg _) (norm_nonneg _)

private lemma windowCycle_prod_erase_update {M n : ℕ} [DecidableEq (Fin (2 * (n + 1)))]
    (T : StandardHilbertTensor H₁ H₂ H₁₂)
    (e₁ : Fin M → H₁) (e₂ : Fin M → H₂) (f : Fin (2 * (n + 1)) → H₁₂)
    (i : Fin (2 * (n + 1))) (r₀ : Fin (n + 1)) (hr₀ : r₀.val = i.val / 2)
    (z : H₁₂) (u v : Fin (n + 1) → Fin M) :
    (∏ r ∈ Finset.univ.erase r₀,
      windowMat T e₁ e₂ (Function.update f i z (cycleEvenSlot r)) (u r) (v r) *
      star (windowMat T e₁ e₂ (Function.update f i z (cycleOddSlot r)) (u (finRotate (n + 1) r)) (v r))) =
    ∏ r ∈ Finset.univ.erase r₀,
      windowMat T e₁ e₂ (f (cycleEvenSlot r)) (u r) (v r) *
      star (windowMat T e₁ e₂ (f (cycleOddSlot r)) (u (finRotate (n + 1) r)) (v r)) :=
  Finset.prod_congr rfl fun r hr => by
    have hrne : r.val ≠ i.val / 2 := fun h => Finset.ne_of_mem_erase hr (Fin.ext (h.trans hr₀.symm))
    have hev : cycleEvenSlot r ≠ i := fun h => hrne (by have := congrArg Fin.val h; simp [cycleEvenSlot] at this; omega)
    have hod : cycleOddSlot r ≠ i := fun h => hrne (by have := congrArg Fin.val h; simp [cycleOddSlot] at this; omega)
    rw [Function.update_of_ne hev, Function.update_of_ne hod]

/-- Continuous `ℝ`-multilinear functional realizing `windowCycleArgs T e₁ e₂ n` on `H₁₂`,
directly composable with `ReplicaDiskLimit.map_multiSimplexIntegral` with uniform norm `≤ 1`. -/
def windowCycleMultilinear {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂)
    {e₁ : Fin M → H₁} {e₂ : Fin M → H₂} (he₁ : IsSubOrthonormal e₁) (he₂ : IsSubOrthonormal e₂)
    (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (2 * (n + 1)) => H₁₂) ℂ :=
  MultilinearMap.mkContinuous
    { toFun := windowCycleArgs T e₁ e₂ n
      map_update_add' := fun f i x y => by
        unfold windowCycleArgs
        have hlin : ∀ a b : H₁₂, windowMat T e₁ e₂ (a + b) = windowMat T e₁ e₂ a + windowMat T e₁ e₂ b :=
          fun a b => by ext p q; simp [windowMat]
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ => ?_
        let r₀ : Fin (n + 1) := ⟨i.val / 2, by omega⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀), ← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀),
          windowCycle_prod_erase_update T e₁ e₂ f i r₀ rfl (x + y) u v,
          windowCycle_prod_erase_update T e₁ e₂ f i r₀ rfl x u v,
          windowCycle_prod_erase_update T e₁ e₂ f i r₀ rfl y u v, ← add_mul]
        congr 1; by_cases hp : i.val % 2 = 0
        · have hi : cycleEvenSlot r₀ = i := Fin.ext (by simp [cycleEvenSlot, r₀]; omega)
          have hne : cycleOddSlot r₀ ≠ i := fun h => by have := congrArg Fin.val h; simp [cycleOddSlot, r₀] at this; omega
          rw [hi, Function.update_self, Function.update_self, Function.update_self,
            Function.update_of_ne hne, Function.update_of_ne hne, Function.update_of_ne hne, hlin, Matrix.add_apply, add_mul]
        · have hi : cycleOddSlot r₀ = i := Fin.ext (by simp [cycleOddSlot, r₀]; omega)
          have hne : cycleEvenSlot r₀ ≠ i := fun h => by have := congrArg Fin.val h; simp [cycleEvenSlot, r₀] at this; omega
          rw [hi, Function.update_self, Function.update_self, Function.update_self,
            Function.update_of_ne hne, Function.update_of_ne hne, Function.update_of_ne hne, hlin, Matrix.add_apply, star_add, mul_add]
      map_update_smul' := fun f i c x => by
        unfold windowCycleArgs
        have hsmul : ∀ a : H₁₂, windowMat T e₁ e₂ (c • a) = (c : ℂ) • windowMat T e₁ e₂ a := fun a => by
          ext p q; simp [windowMat, Complex.real_smul]
        rw [Complex.real_smul, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
        let r₀ : Fin (n + 1) := ⟨i.val / 2, by omega⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀), ← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀),
          windowCycle_prod_erase_update T e₁ e₂ f i r₀ rfl (c • x) u v,
          windowCycle_prod_erase_update T e₁ e₂ f i r₀ rfl x u v, ← mul_assoc]
        congr 1; by_cases hp : i.val % 2 = 0
        · have hi : cycleEvenSlot r₀ = i := Fin.ext (by simp [cycleEvenSlot, r₀]; omega)
          have hne : cycleOddSlot r₀ ≠ i := fun h => by have := congrArg Fin.val h; simp [cycleOddSlot, r₀] at this; omega
          rw [hi, Function.update_self, Function.update_self, Function.update_of_ne hne, Function.update_of_ne hne,
            hsmul, Matrix.smul_apply, smul_eq_mul, mul_assoc]
        · have hi : cycleOddSlot r₀ = i := Fin.ext (by simp [cycleOddSlot, r₀]; omega)
          have hne : cycleEvenSlot r₀ ≠ i := fun h => by have := congrArg Fin.val h; simp [cycleEvenSlot, r₀] at this; omega
          rw [hi, Function.update_self, Function.update_self, Function.update_of_ne hne, Function.update_of_ne hne,
            hsmul, Matrix.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]; ring }
    1 (fun f => by simpa only [one_mul] using norm_windowCycleArgs_le T he₁ he₂ n f)

/-- Uniform operator-norm bound `‖windowCycleMultilinear T he₁ he₂ n‖ ≤ 1`, independent of `M`. -/
theorem norm_windowCycleMultilinear_le_one {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂)
    {e₁ : Fin M → H₁} {e₂ : Fin M → H₂} (he₁ : IsSubOrthonormal e₁) (he₂ : IsSubOrthonormal e₂)
    (n : ℕ) :
    ‖windowCycleMultilinear T he₁ he₂ n‖ ≤ 1 :=
  MultilinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Exact evaluation of `windowCycleArgs` on pure simple tensors `T.tensor (a_r) (b_r)` in terms of
`windowInner e₁` and `windowInner e₂` with `finRotate (n + 1)` orientation. -/
theorem windowCycleArgs_simple_tensors {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂)
    (e₁ : Fin M → H₁) (e₂ : Fin M → H₂) (n : ℕ)
    (a_even a_odd : Fin (n + 1) → H₁) (b_even b_odd : Fin (n + 1) → H₂) :
    windowCycleArgs T e₁ e₂ n (fun i =>
      if i.val % 2 = 0 then T.tensor (a_even ⟨i.val / 2, by omega⟩) (b_even ⟨i.val / 2, by omega⟩)
      else T.tensor (a_odd ⟨i.val / 2, by omega⟩) (b_odd ⟨i.val / 2, by omega⟩)) =
    ∏ r : Fin (n + 1),
      windowInner e₁ (a_odd r) (a_even (finRotate (n + 1) r)) *
      windowInner e₂ (b_odd r) (b_even r) := by
  unfold windowCycleArgs
  have hterm : ∀ (x y : Fin (n + 1) → Fin M),
      (∏ r : Fin (n + 1),
        windowMat T e₁ e₂ (if (cycleEvenSlot r).val % 2 = 0 then
            T.tensor (a_even ⟨(cycleEvenSlot r).val / 2, by omega⟩) (b_even ⟨(cycleEvenSlot r).val / 2, by omega⟩)
          else T.tensor (a_odd ⟨(cycleEvenSlot r).val / 2, by omega⟩) (b_odd ⟨(cycleEvenSlot r).val / 2, by omega⟩))
          (x r) (y r) *
        star (windowMat T e₁ e₂ (if (cycleOddSlot r).val % 2 = 0 then
            T.tensor (a_even ⟨(cycleOddSlot r).val / 2, by omega⟩) (b_even ⟨(cycleOddSlot r).val / 2, by omega⟩)
          else T.tensor (a_odd ⟨(cycleOddSlot r).val / 2, by omega⟩) (b_odd ⟨(cycleOddSlot r).val / 2, by omega⟩))
          (x (finRotate (n + 1) r)) (y r))) =
      (∏ r : Fin (n + 1), ⟪a_odd r, e₁ (x (finRotate (n + 1) r))⟫_ℂ *
        ⟪e₁ (x (finRotate (n + 1) r)), a_even (finRotate (n + 1) r)⟫_ℂ) *
      (∏ r : Fin (n + 1), ⟪b_odd r, e₂ (y r)⟫_ℂ * ⟪e₂ (y r), b_even r⟫_ℂ) := fun x y => by
    have hpt : ∀ r : Fin (n + 1),
        windowMat T e₁ e₂ (if (cycleEvenSlot r).val % 2 = 0 then
            T.tensor (a_even ⟨(cycleEvenSlot r).val / 2, by omega⟩) (b_even ⟨(cycleEvenSlot r).val / 2, by omega⟩)
          else T.tensor (a_odd ⟨(cycleEvenSlot r).val / 2, by omega⟩) (b_odd ⟨(cycleEvenSlot r).val / 2, by omega⟩))
          (x r) (y r) *
        star (windowMat T e₁ e₂ (if (cycleOddSlot r).val % 2 = 0 then
            T.tensor (a_even ⟨(cycleOddSlot r).val / 2, by omega⟩) (b_even ⟨(cycleOddSlot r).val / 2, by omega⟩)
          else T.tensor (a_odd ⟨(cycleOddSlot r).val / 2, by omega⟩) (b_odd ⟨(cycleOddSlot r).val / 2, by omega⟩))
          (x (finRotate (n + 1) r)) (y r)) =
        (⟪e₁ (x r), a_even r⟫_ℂ * ⟪a_odd r, e₁ (x (finRotate (n + 1) r))⟫_ℂ) *
        (⟪b_odd r, e₂ (y r)⟫_ℂ * ⟪e₂ (y r), b_even r⟫_ℂ) := fun r => by
      have hev : (cycleEvenSlot r).val % 2 = 0 := by simp [cycleEvenSlot]
      have hdv : (⟨(cycleEvenSlot r).val / 2, by omega⟩ : Fin (n + 1)) = r := Fin.ext (by simp [cycleEvenSlot])
      have hod : ¬ ((cycleOddSlot r).val % 2 = 0) := by simp [cycleOddSlot]
      have hdo : (⟨(cycleOddSlot r).val / 2, by omega⟩ : Fin (n + 1)) = r := Fin.ext (by simp [cycleOddSlot]; omega)
      simp only [hev, hod, ↓reduceIte, hdv, hdo, windowMat, T.inner_tensor, Complex.star_def, map_mul,
        inner_conj_symm]; ring
    simp_rw [hpt, Finset.prod_mul_distrib]
    congr 1
    have hrot := (Equiv.prod_comp (finRotate (n + 1)) (fun r => ⟪e₁ (x r), a_even r⟫_ℂ)).symm
    rw [hrot, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ => mul_comm _ _
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  let rotX : (Fin (n + 1) → Fin M) ≃ (Fin (n + 1) → Fin M) :=
    Equiv.arrowCongr (finRotate (n + 1)) (Equiv.refl (Fin M))
  have hxsum : (∑ x : Fin (n + 1) → Fin M, ∏ r : Fin (n + 1),
      ⟪a_odd r, e₁ (x (finRotate (n + 1) r))⟫_ℂ *
        ⟪e₁ (x (finRotate (n + 1) r)), a_even (finRotate (n + 1) r)⟫_ℂ) =
      ∏ r : Fin (n + 1), windowInner e₁ (a_odd r) (a_even (finRotate (n + 1) r)) := by
    have hchg : (∑ x : Fin (n + 1) → Fin M, ∏ r : Fin (n + 1),
        ⟪a_odd r, e₁ (x (finRotate (n + 1) r))⟫_ℂ *
          ⟪e₁ (x (finRotate (n + 1) r)), a_even (finRotate (n + 1) r)⟫_ℂ) =
        ∑ x' : Fin (n + 1) → Fin M, ∏ r : Fin (n + 1),
          ⟪a_odd r, e₁ (x' r)⟫_ℂ * ⟪e₁ (x' r), a_even (finRotate (n + 1) r)⟫_ℂ := by
      rw [← rotX.sum_comp]
      exact Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun _ _ => by simp [rotX]
    rw [hchg]
    exact (Fintype.prod_sum fun r u => ⟪a_odd r, e₁ u⟫_ℂ * ⟪e₁ u, a_even (finRotate (n + 1) r)⟫_ℂ).symm
  have hysum : (∑ y : Fin (n + 1) → Fin M, ∏ r : Fin (n + 1),
      ⟪b_odd r, e₂ (y r)⟫_ℂ * ⟪e₂ (y r), b_even r⟫_ℂ) =
      ∏ r : Fin (n + 1), windowInner e₂ (b_odd r) (b_even r) :=
    (Fintype.prod_sum fun r v => ⟪b_odd r, e₂ v⟫_ℂ * ⟪e₂ v, b_even r⟫_ℂ).symm
  rw [hxsum, hysum, ← Finset.prod_mul_distrib]

/-- **Finite Separated Cycle Contraction on Arbitrary Hilbert Word Vectors:**
for ANY finite collection of standard-Hilbert word vectors `a : ι → H₁`, `b : ι → H₂`
and coefficients `c : ι → ℂ`, `windowCycle` expands into the exact `finRotate (n + 1)` cycle sum
of `windowInner` entries, and under Parseval completeness converges as `M → ∞` to the exact
individual inner-product cycle sum. -/
theorem separated_windowCycle_expansion_and_tendsto {ι : Type*} [Fintype ι]
    (T : StandardHilbertTensor H₁ H₂ H₁₂)
    (e₁ : ℕ → H₁) (e₂ : ℕ → H₂)
    (hparseval₁ : ∀ x y : H₁, HasSum (fun i : ℕ => ⟪x, e₁ i⟫_ℂ * ⟪e₁ i, y⟫_ℂ) ⟪x, y⟫_ℂ)
    (hparseval₂ : ∀ x y : H₂, HasSum (fun j : ℕ => ⟪x, e₂ j⟫_ℂ * ⟪e₂ j, y⟫_ℂ) ⟪x, y⟫_ℂ)
    (c : ι → ℂ) (a : ι → H₁) (b : ι → H₂) (n : ℕ) :
    let Y : H₁₂ := ∑ α : ι, c α • T.tensor (a α) (b α)
    (∀ M : ℕ,
      windowCycle T (fun i : Fin M => e₁ i.val) (fun j : Fin M => e₂ j.val) n Y =
        ∑ α : Fin (n + 1) → ι, ∑ γ : Fin (n + 1) → ι,
          (∏ r : Fin (n + 1), c (α r) * star (c (γ r))) *
            ∏ r : Fin (n + 1),
              windowInner (fun i : Fin M => e₁ i.val) (a (γ r)) (a (α (finRotate (n + 1) r))) *
              windowInner (fun j : Fin M => e₂ j.val) (b (γ r)) (b (α r))) ∧
    Tendsto (fun M : ℕ => windowCycle T (fun i : Fin M => e₁ i.val) (fun j : Fin M => e₂ j.val) n Y)
      atTop (𝓝 (∑ α : Fin (n + 1) → ι, ∑ γ : Fin (n + 1) → ι,
        (∏ r : Fin (n + 1), c (α r) * star (c (γ r))) *
          ∏ r : Fin (n + 1), ⟪a (γ r), a (α (finRotate (n + 1) r))⟫_ℂ * ⟪b (γ r), b (α r)⟫_ℂ)) := by
  dsimp only
  set Y : H₁₂ := ∑ α : ι, c α • T.tensor (a α) (b α)
  have hexp : ∀ M : ℕ,
      windowCycle T (fun i : Fin M => e₁ i.val) (fun j : Fin M => e₂ j.val) n Y =
        ∑ α : Fin (n + 1) → ι, ∑ γ : Fin (n + 1) → ι,
          (∏ r : Fin (n + 1), c (α r) * star (c (γ r))) *
            ∏ r : Fin (n + 1),
              windowInner (fun i : Fin M => e₁ i.val) (a (γ r)) (a (α (finRotate (n + 1) r))) *
              windowInner (fun j : Fin M => e₂ j.val) (b (γ r)) (b (α r)) := by
    intro M; unfold windowCycle windowCycleArgs
    set f₁ : Fin M → H₁ := fun i => e₁ i.val
    set f₂ : Fin M → H₂ := fun j => e₂ j.val
    have hY : ∀ u v : Fin M, windowMat T f₁ f₂ Y u v =
        ∑ α : ι, c α * windowMat T f₁ f₂ (T.tensor (a α) (b α)) u v := fun u v => by
      simp only [windowMat, Y, inner_sum, inner_smul_right]
    have hprod : ∀ x y : Fin (n + 1) → Fin M,
        (∏ r : Fin (n + 1), windowMat T f₁ f₂ Y (x r) (y r) *
          star (windowMat T f₁ f₂ Y (x (finRotate (n + 1) r)) (y r))) =
        ∑ α : Fin (n + 1) → ι, ∑ γ : Fin (n + 1) → ι,
          (∏ r : Fin (n + 1), c (α r) * star (c (γ r))) *
          ∏ r : Fin (n + 1),
            windowMat T f₁ f₂ (T.tensor (a (α r)) (b (α r))) (x r) (y r) *
            star (windowMat T f₁ f₂ (T.tensor (a (γ r)) (b (γ r))) (x (finRotate (n + 1) r)) (y r)) := by
      intro x y
      have hfac : ∀ r : Fin (n + 1),
          windowMat T f₁ f₂ Y (x r) (y r) * star (windowMat T f₁ f₂ Y (x (finRotate (n + 1) r)) (y r)) =
          ∑ p : ι × ι, (c p.1 * star (c p.2)) *
            (windowMat T f₁ f₂ (T.tensor (a p.1) (b p.1)) (x r) (y r) *
              star (windowMat T f₁ f₂ (T.tensor (a p.2) (b p.2)) (x (finRotate (n + 1) r)) (y r))) := fun r => by
        rw [hY, hY, star_sum, Finset.sum_mul, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun α₀ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun γ₀ _ => by rw [star_mul']; ring
      simp_rw [hfac]; rw [Fintype.prod_sum]
      let eP : (Fin (n + 1) → ι × ι) ≃ (Fin (n + 1) → ι) × (Fin (n + 1) → ι) :=
        Equiv.arrowProdEquivProdArrow _ _ _
      rw [← eP.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.prod_mul_distrib]; rfl
    simp_rw [hprod]
    trans ∑ α : Fin (n + 1) → ι, ∑ γ : Fin (n + 1) → ι,
        (∏ r : Fin (n + 1), c (α r) * star (c (γ r))) *
        ∑ x : Fin (n + 1) → Fin M, ∑ y : Fin (n + 1) → Fin M,
          ∏ r : Fin (n + 1),
            windowMat T f₁ f₂ (T.tensor (a (α r)) (b (α r))) (x r) (y r) *
            star (windowMat T f₁ f₂ (T.tensor (a (γ r)) (b (γ r))) (x (finRotate (n + 1) r)) (y r))
    · calc _ = ∑ x, ∑ α, ∑ y, ∑ γ, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ α, ∑ x, ∑ y, ∑ γ, _ := Finset.sum_comm
        _ = ∑ α, ∑ x, ∑ γ, ∑ y, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ α, ∑ γ, ∑ x, ∑ y, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp_rw [← Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => congrArg _ ?_
    have hst := windowCycleArgs_simple_tensors T f₁ f₂ n (fun r => a (α r)) (fun r => a (γ r))
      (fun r => b (α r)) (fun r => b (γ r))
    rw [← hst]; unfold windowCycleArgs
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.prod_congr rfl fun r _ => ?_
    have hev : (cycleEvenSlot r).val % 2 = 0 := by simp [cycleEvenSlot]
    have hdv : (⟨(cycleEvenSlot r).val / 2, by omega⟩ : Fin (n + 1)) = r := Fin.ext (by simp [cycleEvenSlot])
    have hod : ¬ ((cycleOddSlot r).val % 2 = 0) := by simp [cycleOddSlot]
    have hdo : (⟨(cycleOddSlot r).val / 2, by omega⟩ : Fin (n + 1)) = r := Fin.ext (by simp [cycleOddSlot]; omega)
    simp only [hev, hod, ↓reduceIte, hdv, hdo]
  refine ⟨hexp, ?_⟩
  simp_rw [hexp]
  have hwin₁ : ∀ x y : H₁,
      Tendsto (fun M : ℕ => windowInner (fun i : Fin M => e₁ i.val) x y) atTop (𝓝 ⟪x, y⟫_ℂ) := fun x y => by
    have h := (hparseval₁ x y).tendsto_sum_nat
    have heq : (fun M : ℕ => windowInner (fun i : Fin M => e₁ i.val) x y) =
        fun M : ℕ => ∑ i ∈ Finset.range M, ⟪x, e₁ i⟫_ℂ * ⟪e₁ i, y⟫_ℂ := funext fun M =>
      Fin.sum_univ_eq_sum_range (fun i => ⟪x, e₁ i⟫_ℂ * ⟪e₁ i, y⟫_ℂ) M
    rwa [heq]
  have hwin₂ : ∀ x y : H₂,
      Tendsto (fun M : ℕ => windowInner (fun j : Fin M => e₂ j.val) x y) atTop (𝓝 ⟪x, y⟫_ℂ) := fun x y => by
    have h := (hparseval₂ x y).tendsto_sum_nat
    have heq : (fun M : ℕ => windowInner (fun j : Fin M => e₂ j.val) x y) =
        fun M : ℕ => ∑ j ∈ Finset.range M, ⟪x, e₂ j⟫_ℂ * ⟪e₂ j, y⟫_ℂ := funext fun M =>
      Fin.sum_univ_eq_sum_range (fun j => ⟪x, e₂ j⟫_ℂ * ⟪e₂ j, y⟫_ℂ) M
    rwa [heq]
  exact tendsto_finset_sum _ fun _ _ => tendsto_finset_sum _ fun _ _ =>
    tendsto_const_nhds.mul (tendsto_finset_prod _ fun _ _ => (hwin₁ _ _).mul (hwin₂ _ _))

/-- **Uniform-in-`M` Multilinear Truncation Bound for `windowCycle`:**
if `‖X‖ ≤ √Z₁₂` and `‖X - X_trunc‖ ≤ √Z₁₂ * ε` (`0 < Z₁₂`, `0 ≤ ε`), then
`‖((Z₁₂ : ℂ)⁻¹)^(n+1) * windowCycle T e₁ e₂ n X_trunc - ((Z₁₂ : ℂ)⁻¹)^(n+1) * windowCycle T e₁ e₂ n X‖ ≤ (1 + ε)^(2*(n+1)) - 1`
uniformly for every finite orthonormal window `(e₁, e₂)`. -/
theorem windowCycle_truncation_error {M : ℕ} (T : StandardHilbertTensor H₁ H₂ H₁₂)
    {e₁ : Fin M → H₁} {e₂ : Fin M → H₂} (he₁ : IsSubOrthonormal e₁) (he₂ : IsSubOrthonormal e₂)
    (n : ℕ) (Z₁₂ ε : ℝ) (hZ : 0 < Z₁₂) (hε : 0 ≤ ε) (X X_trunc : H₁₂)
    (hX : ‖X‖ ≤ Real.sqrt Z₁₂) (hdiff : ‖X - X_trunc‖ ≤ Real.sqrt Z₁₂ * ε) :
    ‖((Z₁₂ : ℂ)⁻¹) ^ (n + 1) * windowCycle T e₁ e₂ n X_trunc -
      ((Z₁₂ : ℂ)⁻¹) ^ (n + 1) * windowCycle T e₁ e₂ n X‖ ≤ (1 + ε) ^ (2 * (n + 1)) - 1 := by
  let Φ := windowCycleMultilinear T he₁ he₂ n
  let a : H₁₂ := ((Real.sqrt Z₁₂)⁻¹ : ℝ) • X
  let b : H₁₂ := ((Real.sqrt Z₁₂)⁻¹ : ℝ) • X_trunc
  have hsqrt_pos : 0 < Real.sqrt Z₁₂ := Real.sqrt_pos.mpr hZ
  have hscale : ∀ Y : H₁₂, Φ (fun _ => ((Real.sqrt Z₁₂)⁻¹ : ℝ) • Y) =
      ((Z₁₂ : ℂ)⁻¹) ^ (n + 1) * windowCycle T e₁ e₂ n Y := fun Y => by
    rw [Φ.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.real_smul]
    have hpow_r : ((Real.sqrt Z₁₂)⁻¹ : ℝ) ^ (2 * (n + 1)) = (Z₁₂⁻¹) ^ (n + 1) := by
      rw [pow_mul, inv_pow, Real.sq_sqrt hZ.le]
    have hpow : (((Real.sqrt Z₁₂)⁻¹ : ℝ) ^ (2 * (n + 1)) : ℂ) = ((Z₁₂ : ℂ)⁻¹) ^ (n + 1) := by
      rw [← Complex.ofReal_pow, hpow_r, Complex.ofReal_pow, Complex.ofReal_inv]
    simpa only [Complex.ofReal_pow] using congrArg (· * windowCycle T e₁ e₂ n Y) hpow
  rw [← hscale X_trunc, ← hscale X]
  have ha : ‖a‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos)]
    exact (inv_mul_le_iff₀ hsqrt_pos).mpr (by simpa using hX)
  have hba : ‖b - a‖ ≤ ε := by
    rw [show b - a = ((Real.sqrt Z₁₂)⁻¹ : ℝ) • (X_trunc - X) by simp [a, b, smul_sub],
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos), norm_sub_rev]
    exact (inv_mul_le_iff₀ hsqrt_pos).mpr hdiff
  have hb_le : ‖b‖ ≤ 1 + ε :=
    calc ‖b‖ = ‖(b - a) + a‖ := by abel_nf
      _ ≤ ‖b - a‖ + ‖a‖ := norm_add_le _ _
      _ ≤ 1 + ε := by linarith
  let seq : ℕ → (Fin (2 * (n + 1)) → H₁₂) := fun k i => if i.val < k then b else a
  have htel : Φ (fun _ => b) - Φ (fun _ => a) =
      ∑ k ∈ Finset.range (2 * (n + 1)), (Φ (seq (k + 1)) - Φ (seq k)) := by
    rw [Finset.sum_range_sub (fun k => Φ (seq k))]
    have h0 : seq 0 = fun _ => a := by funext i; simp [seq]
    have hN : seq (2 * (n + 1)) = fun _ => b := by funext i; simp [seq, i.isLt]
    rw [h0, hN]
  have hstep : ∀ k ∈ Finset.range (2 * (n + 1)),
      ‖Φ (seq (k + 1)) - Φ (seq k)‖ ≤ ‖Φ‖ * (ε * (1 + ε) ^ k) := by
    intro k hk; have hk_lt : k < 2 * (n + 1) := Finset.mem_range.mp hk
    let idx : Fin (2 * (n + 1)) := ⟨k, hk_lt⟩
    have hupd : seq (k + 1) = Function.update (seq k) idx b := by
      funext i; by_cases h : i = idx
      · subst h; simp [seq, idx]
      · rw [Function.update_of_ne h]
        have hne : i.val ≠ k := fun he => h (Fin.ext he)
        have hlt : (i.val < k + 1) ↔ (i.val < k) := by omega
        simp [seq, hlt]
    have hupda : seq k = Function.update (seq k) idx a := by
      funext i; by_cases h : i = idx
      · subst h; simp [seq, idx]
      · rw [Function.update_of_ne h]
    have hsub : Φ (seq (k + 1)) - Φ (seq k) = Φ (Function.update (seq k) idx (b - a)) := by
      rw [Φ.map_update_sub, ← hupd, ← hupda]
    rw [hsub]
    refine (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ idx), Function.update_self]
    refine mul_le_mul hba ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) hε
    calc ∏ i ∈ Finset.univ.erase idx, ‖Function.update (seq k) idx (b - a) i‖
        ≤ ∏ i ∈ Finset.univ.erase idx, if i.val < k then (1 + ε) else 1 :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]; dsimp [seq]; split_ifs <;> assumption
      _ = (1 + ε) ^ ((Finset.univ.erase idx).filter (fun i : Fin (2 * (n + 1)) => i.val < k)).card := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      _ = (1 + ε) ^ k := by
          congr 1
          have hfilt : (Finset.univ.erase idx).filter (fun i : Fin (2 * (n + 1)) => i.val < k) =
              Finset.univ.filter (fun i : Fin (2 * (n + 1)) => i.val < k) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
            exact ⟨fun h => h.2, fun hlt => ⟨fun he => by subst he; exact lt_irrefl k hlt, hlt⟩⟩
          have hcard : (Finset.univ.filter (fun i : Fin (2 * (n + 1)) => i.val < k)).card =
              (Finset.range k).card :=
            Finset.card_bij (fun i _ => i.val) (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
              (fun _ _ _ _ h => Fin.ext h) (fun j hj => ⟨⟨j, lt_trans (Finset.mem_range.mp hj) hk_lt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
          rw [hfilt, hcard, Finset.card_range]
  have hbound : ‖Φ (fun _ => b) - Φ (fun _ => a)‖ ≤ ‖Φ‖ * ((1 + ε) ^ (2 * (n + 1)) - 1) := by
    rw [htel]
    calc ‖∑ k ∈ Finset.range (2 * (n + 1)), (Φ (seq (k + 1)) - Φ (seq k))‖
        ≤ ∑ k ∈ Finset.range (2 * (n + 1)), ‖Φ (seq (k + 1)) - Φ (seq k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (2 * (n + 1)), ‖Φ‖ * (ε * (1 + ε) ^ k) := Finset.sum_le_sum hstep
      _ = ‖Φ‖ * ∑ k ∈ Finset.range (2 * (n + 1)), ((1 + ε) ^ (k + 1) - (1 + ε) ^ k) := by
          rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ‖Φ‖ * ((1 + ε) ^ (2 * (n + 1)) - 1) := by rw [Finset.sum_range_sub (fun k => (1 + ε) ^ k), pow_zero]
  have hpow_ge : 0 ≤ (1 + ε) ^ (2 * (n + 1)) - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  exact hbound.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (norm_windowCycleMultilinear_le_one T he₁ he₂ n) hpow_ge)

/-- **Derived Norm, Diagonal Inner Products, and Tail Bound from Textbook Schmidt `HasSum`:**
for any sub-orthonormal Schmidt families `(u, v)` with unit vectors on `{k | 0 < p k}` and
`HasSum (fun k => √(Z₁₂ * p k) • T.tensor (u k) (v k)) X` (requiring no completeness of `u, v` and
no kernel-index equality), derives `‖X‖ = √Z₁₂`, `⟪T.tensor (u k) (v k), X⟫_ℂ = √(Z₁₂ * p k)`,
and the exact tail norm `‖X - X_N‖ ^ 2 = Z₁₂ * (1 - ∑ k ∈ range N, p k)`. -/
theorem schmidt_hasSum_norm_and_inner (T : StandardHilbertTensor H₁ H₂ H₁₂)
    (u : ℕ → H₁) (v : ℕ → H₂) (p : ℕ → ℝ) (hu : IsSubOrthonormal u)
    (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : Summable p) (hp_one : ∑' k, p k = 1)
    (huv_unit : ∀ k, 0 < p k → ‖u k‖ = 1 ∧ ‖v k‖ = 1)
    (Z₁₂ : ℝ) (hZ : 0 < Z₁₂) (X : H₁₂)
    (hschmidt : HasSum (fun k : ℕ => (Real.sqrt (Z₁₂ * p k) : ℂ) • T.tensor (u k) (v k)) X) :
    ‖X‖ = Real.sqrt Z₁₂ ∧
    (∀ k : ℕ, ⟪T.tensor (u k) (v k), X⟫_ℂ = (Real.sqrt (Z₁₂ * p k) : ℂ)) ∧
    (∀ N : ℕ, ‖X - ∑ k ∈ Finset.range N, (Real.sqrt (Z₁₂ * p k) : ℂ) • T.tensor (u k) (v k)‖ ^ 2 =
      Z₁₂ * (1 - ∑ k ∈ Finset.range N, p k)) := by
  let g : ℕ → H₁₂ := fun k => (Real.sqrt (Z₁₂ * p k) : ℂ) • T.tensor (u k) (v k)
  have hg_orth : Pairwise fun i j => ⟪g i, g j⟫_ℂ = 0 := fun i j hij => by
    simp only [g, inner_smul_left, inner_smul_right, T.inner_tensor, hu.2 hij, zero_mul, mul_zero]
  have hg_norm_sq : ∀ k, ‖g k‖ ^ 2 = Z₁₂ * p k := fun k => by
    dsimp only [g]; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), norm_standardTensor, mul_pow,
      Real.sq_sqrt (mul_nonneg hZ.le (hp_nn k))]
    by_cases hpk : p k = 0
    · simp [hpk]
    · have hp_pos : 0 < p k := lt_of_le_of_ne (hp_nn k) (Ne.symm hpk)
      rw [(huv_unit k hp_pos).1, (huv_unit k hp_pos).2]; ring
  have hsum_orth_sq : ∀ s : Finset ℕ, ‖∑ k ∈ s, g k‖ ^ 2 = ∑ k ∈ s, Z₁₂ * p k := fun s => by
    have hc : ((‖∑ k ∈ s, g k‖ ^ 2 : ℝ) : ℂ) = ((∑ k ∈ s, Z₁₂ * p k : ℝ) : ℂ) := by
      have h1 : ((‖∑ k ∈ s, g k‖ ^ 2 : ℝ) : ℂ) = ⟪∑ k ∈ s, g k, ∑ k ∈ s, g k⟫_ℂ := by
        simp [inner_self_eq_norm_sq_to_K]
      rw [h1, sum_inner, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [inner_sum, Finset.sum_eq_single i (fun j _ hji => hg_orth hji.symm) (fun h => absurd hi h)]
      have hself : ⟪g i, g i⟫_ℂ = ((‖g i‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
      rw [hself, hg_norm_sq i]
    exact Complex.ofReal_injective hc
  have htail : ∀ N : ℕ, ‖X - ∑ k ∈ Finset.range N, g k‖ ^ 2 = Z₁₂ * (1 - ∑ k ∈ Finset.range N, p k) := by
    intro N
    have hlim_l : Tendsto (fun M : ℕ => ‖(∑ k ∈ Finset.range (M + N), g k) - ∑ k ∈ Finset.range N, g k‖ ^ 2)
        atTop (𝓝 (‖X - ∑ k ∈ Finset.range N, g k‖ ^ 2)) :=
      (((hschmidt.tendsto_sum_nat.comp (tendsto_add_atTop_nat N)).sub tendsto_const_nhds).norm).pow 2
    have hlim_p : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (M + N), p k) atTop (𝓝 1) := by
      rw [← hp_one]; exact hp_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat N)
    have hlim_r : Tendsto (fun M : ℕ => Z₁₂ * ((∑ k ∈ Finset.range (M + N), p k) - ∑ k ∈ Finset.range N, p k))
        atTop (𝓝 (Z₁₂ * (1 - ∑ k ∈ Finset.range N, p k))) :=
      tendsto_const_nhds.mul (hlim_p.sub tendsto_const_nhds)
    have heq : (fun M : ℕ => ‖(∑ k ∈ Finset.range (M + N), g k) - ∑ k ∈ Finset.range N, g k‖ ^ 2) =
        fun M : ℕ => Z₁₂ * ((∑ k ∈ Finset.range (M + N), p k) - ∑ k ∈ Finset.range N, p k) := funext fun M => by
      have hsub : (∑ k ∈ Finset.range (M + N), g k) - ∑ k ∈ Finset.range N, g k = ∑ k ∈ Finset.Ico N (M + N), g k := by
        rw [sub_eq_iff_eq_add, add_comm (∑ k ∈ Finset.Ico N (M + N), g k), Finset.sum_range_add_sum_Ico _ (Nat.le_add_left N M)]
      have hsub_p : (∑ k ∈ Finset.range (M + N), p k) - ∑ k ∈ Finset.range N, p k = ∑ k ∈ Finset.Ico N (M + N), p k := by
        rw [sub_eq_iff_eq_add, add_comm (∑ k ∈ Finset.Ico N (M + N), p k), Finset.sum_range_add_sum_Ico _ (Nat.le_add_left N M)]
      rw [hsub, hsum_orth_sq, ← Finset.mul_sum, hsub_p]
    rw [heq] at hlim_l; exact tendsto_nhds_unique hlim_l hlim_r
  have hX_norm : ‖X‖ = Real.sqrt Z₁₂ := by
    have h0 := htail 0; simp only [Finset.range_zero, Finset.sum_empty, sub_zero, mul_one] at h0
    nlinarith [h0, Real.sq_sqrt hZ.le, norm_nonneg X, Real.sqrt_nonneg Z₁₂]
  have hinner : ∀ k : ℕ, ⟪T.tensor (u k) (v k), X⟫_ℂ = (Real.sqrt (Z₁₂ * p k) : ℂ) := by
    intro k
    have hlim : Tendsto (fun M : ℕ => ⟪T.tensor (u k) (v k), ∑ j ∈ Finset.range M, g j⟫_ℂ)
        atTop (𝓝 ⟪T.tensor (u k) (v k), X⟫_ℂ) :=
      ((innerSL ℂ (T.tensor (u k) (v k))).continuous.tendsto X).comp hschmidt.tendsto_sum_nat
    have hev : ∀ᶠ M : ℕ in atTop, ⟪T.tensor (u k) (v k), ∑ j ∈ Finset.range M, g j⟫_ℂ =
        (Real.sqrt (Z₁₂ * p k) : ℂ) := Filter.eventually_atTop.mpr ⟨k + 1, fun M hM => by
      rw [inner_sum, Finset.sum_eq_single k
        (fun j _ hjk => by simp only [g, inner_smul_right, T.inner_tensor, hu.2 hjk.symm, zero_mul, mul_zero])
        (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
      simp only [g, inner_smul_right, T.inner_tensor]
      by_cases hpk : p k = 0
      · simp [hpk]
      · have hp_pos : 0 < p k := lt_of_le_of_ne (hp_nn k) (Ne.symm hpk)
        have h1 : ⟪u k, u k⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, (huv_unit k hp_pos).1]
        have h2 : ⟪v k, v k⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, (huv_unit k hp_pos).2]
        rw [h1, h2, mul_one, mul_one]⟩
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  exact ⟨hX_norm, hinner, htail⟩

end WindowedCycle

/-! ### Section 3: Simplex Volume Bounds, Continuity, and Dominated Convergence -/

section SimplexDominated

/-- Positive-gap `k`-simplex predicate `0 ≤ s (k - 1) ≤ ... ≤ s 0 ≤ u`. -/
def IsSimplexPoint : (k : ℕ) → ℝ → (Fin k → ℝ) → Prop
  | 0, u, _ => 0 ≤ u
  | k + 1, u, s => 0 ≤ s 0 ∧ s 0 ≤ u ∧ IsSimplexPoint k (s 0) (fun i => s i.succ)

theorem isSimplexPoint_mono : ∀ {k : ℕ} {u v : ℝ} {s : Fin k → ℝ},
    u ≤ v → IsSimplexPoint k u s → IsSimplexPoint k v s
  | 0, _, _, _, huv, hu => le_trans hu huv
  | _ + 1, _, _, _, huv, ⟨h0, h1, hrest⟩ => ⟨h0, le_trans h1 huv, hrest⟩

/-- **Exact Simplex-Volume Norm Bound:** if `‖f s‖ ≤ C` on `IsSimplexPoint k u` (`0 ≤ u`, `0 ≤ C`),
then `‖iteratedSimplexIntegral k u f‖ ≤ C * (u ^ k / k!)`. -/
theorem norm_iteratedSimplexIntegral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (k : ℕ) (u C : ℝ) (f : (Fin k → ℝ) → E),
      0 ≤ u → 0 ≤ C → (∀ s, IsSimplexPoint k u s → ‖f s‖ ≤ C) →
      ‖iteratedSimplexIntegral k u f‖ ≤ C * (u ^ k / (k.factorial : ℝ))
  | 0, u, C, f, hu, _, hbd => by
      simpa only [iteratedSimplexIntegral, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        mul_one] using hbd Fin.elim0 hu
  | k + 1, u, C, f, hu, hC, hbd => by
      dsimp only [iteratedSimplexIntegral]
      have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) u,
          ‖iteratedSimplexIntegral k s (fun rest => f (Fin.cons s rest))‖ ≤
            C * (s ^ k / (k.factorial : ℝ)) := fun s hs =>
        norm_iteratedSimplexIntegral_le k s C _ hs.1.le hC fun rest hrest =>
          hbd (Fin.cons s rest) ⟨hs.1.le, hs.2, hrest⟩
      have hle := intervalIntegral.norm_integral_le_of_norm_le hu (Eventually.of_forall hpt)
        ((continuous_const.mul ((continuous_pow k).div_const _)).intervalIntegrable (μ := volume) 0 u)
      refine hle.trans (le_of_eq ?_)
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_pow,
        zero_pow (Nat.succ_ne_zero k), sub_zero, div_div, Nat.factorial_succ]
      push_cast; ring

private lemma continuous_parametric_intervalIntegral {X E : Type*}
    [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : X × ℝ → E) (hg : Continuous g) :
    Continuous (fun p : X × ℝ => ∫ s in (0 : ℝ)..p.2, g (p.1, s)) := by
  refine continuous_iff_seqContinuous.mpr fun p p₀ hp => ?_
  have hx : Tendsto (fun n => (p n).1) atTop (𝓝 p₀.1) := (continuous_fst.tendsto p₀).comp hp
  have hu : Tendsto (fun n => (p n).2) atTop (𝓝 p₀.2) := (continuous_snd.tendsto p₀).comp hp
  let a : ℝ := min 0 p₀.2 - 1; let b : ℝ := max 0 p₀.2 + 1
  have hK : IsCompact ((insert p₀.1 (Set.range fun n => (p n).1)) ×ˢ Set.Icc a b) :=
    hx.isCompact_insert_range.prod isCompact_Icc
  obtain ⟨M, hM⟩ := (hK.image hg).isBounded.subset_closedBall 0
  have hbd : ∀ n s, s ∈ Set.Icc a b → ‖g ((p n).1, s)‖ ≤ M := fun n s hs => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨((p n).1, s), ⟨Or.inr ⟨n, rfl⟩, hs⟩, rfl⟩
  have h1 : Tendsto (fun n => ∫ s in (0 : ℝ)..p₀.2, g ((p n).1, s)) atTop (𝓝 (∫ s in (0 : ℝ)..p₀.2, g (p₀.1, s))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (Eventually.of_forall fun n => (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun s hs => hbd n s (by have h := Set.Ioc_subset_Icc_self hs; exact ⟨by linarith [h.1], by linarith [h.2]⟩))
      intervalIntegrable_const
      (Eventually.of_forall fun s _ => (hg.tendsto (p₀.1, s)).comp (hx.prodMk_nhds tendsto_const_nhds))
  have h2 : Tendsto (fun n => ∫ s in p₀.2..(p n).2, g ((p n).1, s)) atTop (𝓝 0) := by
    have hzero : Tendsto (fun n => M * |(p n).2 - p₀.2|) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := M)).mul (hu.sub (tendsto_const_nhds (x := p₀.2))).abs
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [hu.eventually (Metric.ball_mem_nhds p₀.2 zero_lt_one)] with n hn
    have habs : -1 < (p n).2 - p₀.2 ∧ (p n).2 - p₀.2 < 1 := abs_lt.mp (by simpa [Real.dist_eq] using hn)
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => hbd n s (by
      have h := Set.Ioc_subset_Icc_self hs
      have hmin : a ≤ min p₀.2 (p n).2 := by simp only [a]; apply le_min <;> linarith [min_le_right (0 : ℝ) p₀.2]
      have hmax : max p₀.2 (p n).2 ≤ b := by simp only [b]; apply max_le <;> linarith [le_max_right (0 : ℝ) p₀.2]
      exact ⟨le_trans hmin h.1, le_trans h.2 hmax⟩)
  have hsplit : ∀ n, (∫ s in (0 : ℝ)..(p n).2, g ((p n).1, s)) =
      (∫ s in (0 : ℝ)..p₀.2, g ((p n).1, s)) + ∫ s in p₀.2..(p n).2, g ((p n).1, s) := fun n =>
    (intervalIntegral.integral_add_adjacent_intervals
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 p₀.2)
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable p₀.2 (p n).2)).symm
  have hadd : Tendsto (fun n => (∫ s in (0 : ℝ)..p₀.2, g ((p n).1, s)) + ∫ s in p₀.2..(p n).2, g ((p n).1, s))
      atTop (𝓝 (∫ s in (0 : ℝ)..p₀.2, g (p₀.1, s))) := by simpa only [add_zero] using h1.add h2
  exact hadd.congr fun n => (hsplit n).symm

/-- Joint continuity and `IteratedSimplexIntegrable` for every continuous parametric integrand. -/
theorem continuous_iteratedSimplexIntegral {X E : Type*}
    [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    ∀ (k : ℕ) (F : X → (Fin k → ℝ) → E), Continuous (Function.uncurry F) →
      Continuous (fun p : X × ℝ => iteratedSimplexIntegral k p.2 (F p.1)) ∧
      ∀ x u, IteratedSimplexIntegrable k u (F x)
  | 0, F, hF => ⟨hF.comp (continuous_fst.prodMk continuous_const), fun _ _ => trivial⟩
  | k + 1, F, hF => by
      let F' : (X × ℝ) → (Fin k → ℝ) → E := fun p rest => F p.1 (Fin.cons p.2 rest)
      have hF' : Continuous (Function.uncurry F') := hF.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_pi fun i => by cases i using Fin.cases with | zero => exact continuous_snd.comp continuous_fst | succ j => exact (continuous_apply j).comp continuous_snd))
      obtain ⟨hcont', hint'⟩ := continuous_iteratedSimplexIntegral k F' hF'
      have hg : Continuous (fun p : X × ℝ => iteratedSimplexIntegral k p.2 (F' p)) := hcont'.comp (continuous_id.prodMk continuous_snd)
      exact ⟨continuous_parametric_intervalIntegral _ hg, fun x u => ⟨fun s => hint' (x, s) s,
        (hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 u⟩⟩

theorem iteratedSimplexIntegrable_of_continuous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : ℕ) (u : ℝ) (f : (Fin k → ℝ) → E) (hf : Continuous f) :
    IteratedSimplexIntegrable k u f :=
  (continuous_iteratedSimplexIntegral k (fun (_ : Unit) s => f s) (hf.comp continuous_snd)).2 () u

/-- **Iterated Simplex Dominated Convergence:** for continuous `F M, f` with uniform bound `C`
and pointwise convergence on `IsSimplexPoint k v`, `iteratedSimplexIntegral k u (F M) →
iteratedSimplexIntegral k u f` for every `0 ≤ u ≤ v`. -/
theorem iteratedSimplexIntegral_tendsto_of_dominated {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    ∀ (k : ℕ) (v C : ℝ) (F : ℕ → (Fin k → ℝ) → E) (f : (Fin k → ℝ) → E),
      0 ≤ v → 0 ≤ C → (∀ M, Continuous (F M)) → Continuous f →
      (∀ M s, IsSimplexPoint k v s → ‖F M s‖ ≤ C) →
      (∀ s, IsSimplexPoint k v s → Tendsto (fun M => F M s) atTop (𝓝 (f s))) →
      ∀ u, 0 ≤ u → u ≤ v →
        Tendsto (fun M => iteratedSimplexIntegral k u (F M)) atTop
          (𝓝 (iteratedSimplexIntegral k u f))
  | 0, v, _, F, f, hv, _, _, _, _, hlim, _, _, _ => hlim Fin.elim0 hv
  | k + 1, v, C, F, f, hv, hC, hFc, hfc, hbd, hlim, u, hu0, huv => by
      dsimp only [iteratedSimplexIntegral]
      have hcont_inner : ∀ (G : (Fin (k + 1) → ℝ) → E), Continuous G →
          Continuous (fun s : ℝ => iteratedSimplexIntegral k s (fun rest => G (Fin.cons s rest))) := fun G hG =>
        ((continuous_iteratedSimplexIntegral k (fun (s : ℝ) rest => G (Fin.cons s rest))
          (hG.comp (continuous_pi fun i => by cases i using Fin.cases with | zero => exact continuous_fst | succ j => exact (continuous_apply j).comp continuous_snd))).1).comp (continuous_id.prodMk continuous_id)
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C * (v ^ k / (k.factorial : ℝ)))
        (Eventually.of_forall fun M => (hcont_inner (F M) (hFc M)).aestronglyMeasurable)
        (Eventually.of_forall fun M => Eventually.of_forall fun s hs => ?_) intervalIntegrable_const
        (Eventually.of_forall fun s hs => ?_)
      · rw [Set.uIoc_of_le hu0] at hs
        have hle := norm_iteratedSimplexIntegral_le k s C (fun rest => F M (Fin.cons s rest))
          hs.1.le hC fun rest hrest => hbd M (Fin.cons s rest) ⟨hs.1.le, hs.2.trans huv, hrest⟩
        exact hle.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs.1.le (hs.2.trans huv) k) (Nat.cast_nonneg _)) hC)
      · rw [Set.uIoc_of_le hu0] at hs
        exact iteratedSimplexIntegral_tendsto_of_dominated k s C (fun M rest => F M (Fin.cons s rest)) (fun rest => f (Fin.cons s rest)) hs.1.le hC
          (fun M => (hFc M).comp (continuous_pi fun i => by cases i using Fin.cases with | zero => exact continuous_const | succ j => exact continuous_apply j))
          (hfc.comp (continuous_pi fun i => by cases i using Fin.cases with | zero => exact continuous_const | succ j => exact continuous_apply j))
          (fun M rest hrest => hbd M (Fin.cons s rest) ⟨hs.1.le, hs.2.trans huv, hrest⟩)
          (fun rest hrest => hlim (Fin.cons s rest) ⟨hs.1.le, hs.2.trans huv, hrest⟩) s hs.1.le le_rfl

theorem continuous_multiSimplexIntegral {X E : Type*}
    [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    ∀ (m : ℕ) (k : Fin m → ℕ) (u : ℝ) (F : X → (∀ j : Fin m, Fin (k j) → ℝ) → E),
      Continuous (Function.uncurry F) →
      Continuous (fun x : X => multiSimplexIntegral m k u (F x))
  | 0, _, _, F, hF => hF.comp (continuous_id.prodMk continuous_const)
  | m + 1, k, u, F, hF => by
      let G : (X × (Fin (k 0) → ℝ)) → (∀ j : Fin m, Fin (k j.succ) → ℝ) → E :=
        fun p rest => F p.1 (Fin.cases p.2 rest)
      have hcases : Continuous (fun q : (X × (Fin (k 0) → ℝ)) × (∀ j : Fin m, Fin (k j.succ) → ℝ) =>
          (q.1.1, (Fin.cases q.1.2 q.2 : ∀ j : Fin (m + 1), Fin (k j) → ℝ))) := by
        refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun j => ?_)
        cases j using Fin.cases with
        | zero => exact continuous_snd.comp continuous_fst
        | succ i => exact (continuous_apply i).comp continuous_snd
      have hmid : Continuous (fun p : X × (Fin (k 0) → ℝ) =>
          multiSimplexIntegral m (fun j => k j.succ) u (G p)) :=
        continuous_multiSimplexIntegral m (fun j => k j.succ) u G (hF.comp hcases)
      exact ((continuous_iteratedSimplexIntegral (k 0)
        (fun x s₀ => multiSimplexIntegral m (fun j => k j.succ) u (G (x, s₀))) hmid).1).comp
          (continuous_id.prodMk continuous_const)

private lemma norm_multiSimplexIntegral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (m : ℕ) (k : Fin m → ℕ) (u C : ℝ) (f : (∀ j : Fin m, Fin (k j) → ℝ) → E),
      0 ≤ u → 0 ≤ C → (∀ s, (∀ j, IsSimplexPoint (k j) u (s j)) → ‖f s‖ ≤ C) →
      ‖multiSimplexIntegral m k u f‖ ≤ C * ∏ j : Fin m, (u ^ (k j) / ((k j).factorial : ℝ))
  | 0, _, _, _, f, _, _, hbd => by simpa [multiSimplexIntegral] using hbd _ (fun j => Fin.elim0 j)
  | m + 1, k, u, C, f, hu, hC, hbd => by
      dsimp only [multiSimplexIntegral]
      rw [Fin.prod_univ_succ, ← mul_assoc, mul_comm C, mul_assoc]
      have hprod_nn : 0 ≤ C * ∏ j : Fin m, (u ^ (k j.succ) / ((k j.succ).factorial : ℝ)) :=
        mul_nonneg hC (Finset.prod_nonneg fun _ _ => div_nonneg (pow_nonneg hu _) (Nat.cast_nonneg _))
      have hle := norm_iteratedSimplexIntegral_le (k 0) u
        (C * ∏ j : Fin m, (u ^ (k j.succ) / ((k j.succ).factorial : ℝ))) _ hu hprod_nn
        fun s₀ hs₀ => norm_multiSimplexIntegral_le m (fun j => k j.succ) u C _ hu hC fun rest hrest =>
          hbd (Fin.cases s₀ rest) (fun j => Fin.cases hs₀ hrest j)
      simpa [mul_assoc, mul_left_comm, mul_comm] using hle

/-- **Multi-Slot Simplex Dominated Convergence:** for continuous `F M, f` uniformly bounded by `C`
and converging pointwise on `∀ j, IsSimplexPoint (k j) u (s j)`,
`multiSimplexIntegral m k u (F M) → multiSimplexIntegral m k u f`. -/
theorem multiSimplexIntegral_tendsto_of_dominated {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    ∀ (m : ℕ) (k : Fin m → ℕ) (u C : ℝ)
      (F : ℕ → (∀ j : Fin m, Fin (k j) → ℝ) → E)
      (f : (∀ j : Fin m, Fin (k j) → ℝ) → E),
      0 ≤ u → 0 ≤ C → (∀ M, Continuous (F M)) → Continuous f →
      (∀ M s, (∀ j, IsSimplexPoint (k j) u (s j)) → ‖F M s‖ ≤ C) →
      (∀ s, (∀ j, IsSimplexPoint (k j) u (s j)) → Tendsto (fun M => F M s) atTop (𝓝 (f s))) →
      Tendsto (fun M => multiSimplexIntegral m k u (F M)) atTop (𝓝 (multiSimplexIntegral m k u f))
  | 0, _, _, _, F, f, _, _, _, _, _, hlim => hlim _ (fun j => Fin.elim0 j)
  | m + 1, k, u, C, F, f, hu, hC, hFc, hfc, hbd, hlim => by
      dsimp only [multiSimplexIntegral]
      let C' : ℝ := C * ∏ j : Fin m, (u ^ (k j.succ) / ((k j.succ).factorial : ℝ))
      have hC' : 0 ≤ C' := mul_nonneg hC (Finset.prod_nonneg fun _ _ => div_nonneg (pow_nonneg hu _) (Nat.cast_nonneg _))
      have hcases_cont : ∀ (G : (∀ j : Fin (m + 1), Fin (k j) → ℝ) → E), Continuous G →
          Continuous (fun s₀ : Fin (k 0) → ℝ => multiSimplexIntegral m (fun j => k j.succ) u (fun rest => G (Fin.cases s₀ rest))) := fun G hG =>
        continuous_multiSimplexIntegral m (fun j => k j.succ) u (fun s₀ rest => G (Fin.cases s₀ rest))
          (hG.comp (continuous_pi fun j => by cases j using Fin.cases with | zero => exact continuous_fst | succ i => exact (continuous_apply i).comp continuous_snd))
      refine iteratedSimplexIntegral_tendsto_of_dominated (k 0) u C' _ _ hu hC'
        (fun M => hcases_cont (F M) (hFc M)) (hcases_cont f hfc)
        (fun M s₀ hs₀ => norm_multiSimplexIntegral_le m (fun j => k j.succ) u C _ hu hC fun rest hrest =>
          hbd M (Fin.cases s₀ rest) (fun j => Fin.cases hs₀ hrest j))
        (fun s₀ hs₀ => multiSimplexIntegral_tendsto_of_dominated m (fun j => k j.succ) u C _ _ hu hC
          (fun M => (hFc M).comp (continuous_pi fun j => by cases j using Fin.cases with | zero => exact continuous_const | succ i => exact continuous_apply i))
          (hfc.comp (continuous_pi fun j => by cases j using Fin.cases with | zero => exact continuous_const | succ i => exact continuous_apply i))
          (fun M rest hrest => hbd M (Fin.cases s₀ rest) (fun j => Fin.cases hs₀ hrest j))
          (fun rest hrest => hlim (Fin.cases s₀ rest) (fun j => Fin.cases hs₀ hrest j))) u hu le_rfl

end SimplexDominated

end SixBirdsBH.Replica.Gravitational.ReplicaSewing
