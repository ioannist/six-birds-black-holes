import SixBirdsBH.Replica.Gravitational.WallFactoryReturn

/-! Finite symmetric exclusion supersolution and two-sided occupancy concentration on the
literal M3 right-multiplication Poisson interchange law `interchangeMeasure`.

Establishes:
1. Exact finite uniformization and generator identification for `tagGen` (on `Fin D`) and
   `subGen` (on `Finset (Fin D)`) directly on `interchangeProb (t * totalSwapRate r) r`,
   handling both `totalSwapRate r = 0` and `0 < totalSwapRate r`.
2. Exact transport of `FibreOf (jointSlot D J₀ J hJ₀ hJ perm) (α, a)` to the old-cell sum
   of occupation indicators `occInd (newCellSet ...) perm i`, returning the exact formula
   `interchangeMeanCount = ∑_{i ∈ B_α} ∑_{j ∈ A_a} [exp(τ · tagGen r)]_{ij}`.
3. The finite exclusion supersolution identity
   `(∂_t - subGen r) G_S = ∑_{i < j ∈ S} r_{ij} z² (m_i - m_j)² ∏_{k ∈ S \ {i,j}} (1 + z m_k) ≥ 0`
   for ALL `z ≥ -1`, yielding `E[∏_{i ∈ S} (1 + z η_i(T))] ≤ ∏_{i ∈ S} (1 + z m_i(T))`
   and the two-sided MGF/Chernoff bound `Pr(|n_u - n̄_u| > ε n̄_u) ≤ 2 exp(-ε² n̄_u / 4)`
   without external negative-association machinery.
4. Commuting uniform-component generator decomposition `exp(τ L) ≥ (1 - exp(-c_q θ)) U`,
   cell-mean floor `n̄_u ≥ (1 - exp(-c_q)) D θ / K`, literal `occAdmitted` failure tail
   `≤ 2 K exp(-c'_q D^(3/4) θ / (4 K))`, superpolynomial decay `D^r Pr(O_D^c) → 0`,
   and minimum admitted cell count `n_u ≥ m_* / 2`. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallFactory
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology BigOperators Matrix
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.Joint
set_option maxHeartbeats 650000

local instance {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
local instance {D : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩

section QMatrixSemigroup

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem matrix_pow_entry_nonneg {A : Matrix α α ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ (n : ℕ) (i j : α), 0 ≤ (A ^ n) i j
  | 0, i, j => by
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
  | n + 1, i, j => by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (matrix_pow_entry_nonneg hA n i k) (hA k j)

private theorem matrix_exp_entry_eq_tsum (A : Matrix α α ℝ) (i j : α) :
    (NormedSpace.exp A) i j = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) * (A ^ n) i j := by
  open scoped Matrix.Norms.Operator in
  have hts : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (A ^ n)) (NormedSpace.exp A) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    have hs := (NormedSpace.expSeries_summable (𝕂 := ℝ) A).hasSum
    have heq : (fun n : ℕ => (NormedSpace.expSeries ℝ (Matrix α α ℝ) n) fun _ => A) =
        fun n => ((n.factorial : ℝ)⁻¹) • (A ^ n) := by
      funext n; exact NormedSpace.expSeries_apply_eq A n
    rw [heq] at hs
    exact hs
  let f : Matrix α α ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun M => M i j
          map_add' := fun M N => rfl
          map_smul' := fun c M => rfl }
      cont := (continuous_apply j).comp (continuous_apply i) }
  exact (hts.map f f.continuous).tsum_eq.symm

theorem matrix_exp_entry_nonneg_of_nonneg {A : Matrix α α ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (i j : α) : 0 ≤ (NormedSpace.exp A) i j := by
  rw [matrix_exp_entry_eq_tsum]
  exact tsum_nonneg fun n =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (matrix_pow_entry_nonneg hA n i j)

theorem matrix_exp_smul_one (a : ℝ) :
    NormedSpace.exp (a • (1 : Matrix α α ℝ)) = Real.exp a • (1 : Matrix α α ℝ) := by
  ext i j
  rw [matrix_exp_entry_eq_tsum]
  have hpow : ∀ n : ℕ, ((a • (1 : Matrix α α ℝ)) ^ n) i j = a ^ n * (1 : Matrix α α ℝ) i j := by
    intro n
    rw [smul_pow, one_pow, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hpow, ← mul_assoc, tsum_mul_right]
  rw [Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]
  refine tsum_congr fun n => ?_
  ring

theorem matrix_exp_nonneg_of_qmatrix {Q : Matrix α α ℝ}
    (hQ : ∀ i j, i ≠ j → 0 ≤ Q i j) {t : ℝ} (ht : 0 ≤ t) (i j : α) :
    0 ≤ (NormedSpace.exp (t • Q)) i j := by
  let c : ℝ := ∑ k : α, |Q k k|
  have hc : 0 ≤ c := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hnonneg : ∀ a b, 0 ≤ (t • (Q + c • (1 : Matrix α α ℝ))) a b := by
    intro a b
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    refine mul_nonneg ht ?_
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, mul_one]
      have hle : |Q a a| ≤ c :=
        Finset.single_le_sum (f := fun k => |Q k k|) (fun k _ => abs_nonneg _) (Finset.mem_univ a)
      linarith [neg_abs_le (Q a a)]
    · simp only [hab, ↓reduceIte, mul_zero, add_zero]
      exact hQ a b hab
  have hdecomp : t • Q = (-(t * c)) • (1 : Matrix α α ℝ) + t • (Q + c • (1 : Matrix α α ℝ)) := by
    ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    ring
  have hcomm : Commute ((-(t * c)) • (1 : Matrix α α ℝ)) (t • (Q + c • (1 : Matrix α α ℝ))) := by
    rw [Commute, SemiconjBy]
    simp
  rw [hdecomp, Matrix.exp_add_of_commute _ _ hcomm, matrix_exp_smul_one, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le (matrix_exp_entry_nonneg_of_nonneg hnonneg i j)

theorem matrix_exp_row_sum_eq_one {Q : Matrix α α ℝ} (hrow : ∀ i, ∑ j : α, Q i j = 0)
    (t : ℝ) (i : α) : ∑ j : α, (NormedSpace.exp (t • Q)) i j = 1 := by
  have hpow : ∀ n : ℕ, ∀ a : α, ∑ j : α, ((t • Q) ^ (n + 1)) a j = 0 := by
    intro n
    induction n with
    | zero =>
      intro a
      rw [pow_one]
      simp_rw [Matrix.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, hrow a, mul_zero]
    | succ n ih =>
      intro a
      rw [pow_succ']
      simp_rw [Matrix.mul_apply]
      calc ∑ j : α, ∑ k : α, (t • Q) a k * ((t • Q) ^ (n + 1)) k j
          = ∑ k : α, (t • Q) a k * ∑ j : α, ((t • Q) ^ (n + 1)) k j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
        _ = 0 := by simp [ih]
  have hsumm (j : α) : Summable fun n : ℕ => ((n.factorial : ℝ)⁻¹) * ((t • Q) ^ n) i j := by
    open scoped Matrix.Norms.Operator in
    have hs := (NormedSpace.expSeries_summable (𝕂 := ℝ) (t • Q)).hasSum
    have heq : (fun n : ℕ => (NormedSpace.expSeries ℝ (Matrix α α ℝ) n) fun _ => t • Q) =
        fun n => ((n.factorial : ℝ)⁻¹) • ((t • Q) ^ n) := by
      funext n; exact NormedSpace.expSeries_apply_eq (t • Q) n
    rw [heq] at hs
    let f : Matrix α α ℝ →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun M => M i j
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        cont := (continuous_apply j).comp (continuous_apply i) }
    exact (hs.map f f.continuous).summable
  simp_rw [matrix_exp_entry_eq_tsum]
  rw [← Summable.tsum_finsetSum (fun j _ => hsumm j)]
  have hterm : (fun n : ℕ => ∑ j : α, ((n.factorial : ℝ)⁻¹) * ((t • Q) ^ n) i j) =
      fun n => if n = 0 then 1 else 0 := by
    funext n
    cases n with
    | zero =>
      simp [pow_zero, Matrix.one_apply]
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, ← Finset.mul_sum, hpow n i, mul_zero]
  rw [hterm, tsum_ite_eq]

theorem matrix_exp_uniformization_entry (P : Matrix α α ℝ) (L : ℝ) (i j : α) :
    (NormedSpace.exp (L • (P - 1))) i j = ∑' m : ℕ, poissonWeight L m * (P ^ m) i j := by
  have hdecomp : L • (P - 1) = (-L) • (1 : Matrix α α ℝ) + L • P := by
    ext a b
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    ring
  have hcomm : Commute ((-L) • (1 : Matrix α α ℝ)) (L • P) := by
    rw [Commute, SemiconjBy]
    simp
  rw [hdecomp, Matrix.exp_add_of_commute _ _ hcomm, matrix_exp_smul_one, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, matrix_exp_entry_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul, poissonWeight]
  ring

theorem hasDerivAt_matrix_exp_smul_entry (M : Matrix α α ℝ) (i j : α) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • M)) i j)
      ((M * NormedSpace.exp (t • M)) i j) t := by
  open scoped Matrix.Norms.Operator in
  let f : Matrix α α ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun A => A i j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := (continuous_apply j).comp (continuous_apply i) }
  have hd := hasDerivAt_exp_smul_const' M t
  simpa [f] using f.hasFDerivAt.comp_hasDerivAt t hd

theorem hasDerivAt_matrix_exp_smul_entry_right (M : Matrix α α ℝ) (i j : α) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • M)) i j)
      ((NormedSpace.exp (t • M) * M) i j) t := by
  open scoped Matrix.Norms.Operator in
  let f : Matrix α α ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun A => A i j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := (continuous_apply j).comp (continuous_apply i) }
  have hd := hasDerivAt_exp_smul_const M t
  simpa [f] using f.hasFDerivAt.comp_hasDerivAt t hd

theorem hasDerivAt_matrix_exp_smul_mulVec (M : Matrix α α ℝ) (v : α → ℝ) (i : α) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • M) *ᵥ v) i)
      ((M *ᵥ (NormedSpace.exp (t • M) *ᵥ v)) i) t := by
  have hsum : HasDerivAt (fun s : ℝ => ∑ j : α, (NormedSpace.exp (s • M)) i j * v j)
      (∑ j : α, (M * NormedSpace.exp (t • M)) i j * v j) t :=
    HasDerivAt.fun_sum fun j _ => (hasDerivAt_matrix_exp_smul_entry M i j t).mul_const (v j)
  convert hsum using 1
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_comm]

end QMatrixSemigroup

section GeneratorsAndInterchange

/-- One-tag continuous-time generator `(L f)_i = ∑_{j ≠ i} r_{ij} (f_j - f_i)` on `Fin D`. -/
def tagGen {D : ℕ} (r : Fin D → Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j => if i = j then -(∑ k : Fin D, if k ≠ i then r i k else 0) else r i j

theorem tagGen_mulVec {D : ℕ} (r : Fin D → Fin D → ℝ) (f : Fin D → ℝ) (i : Fin D) :
    (tagGen r *ᵥ f) i = ∑ j : Fin D, r i j * (f j - f i) := by
  simp only [Matrix.mulVec, dotProduct, tagGen, Matrix.of_apply]
  have hsplit : ∀ j : Fin D,
      (if i = j then -(∑ k : Fin D, if k ≠ i then r i k else 0) else r i j) * f j =
        (if j ≠ i then r i j * f j else 0) -
          (if i = j then (∑ k : Fin D, if k ≠ i then r i k else 0) * f i else 0) := by
    intro j
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun hji => h hji.symm
      simp [h, h']
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h; simp
  · simp [h]; ring

theorem tagGen_isSymm {D : ℕ} {r : Fin D → Fin D → ℝ} (hsym : ∀ i j, r i j = r j i) :
    (tagGen r).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, tagGen, Matrix.of_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun hji => h hji.symm
    simp [h, h', hsym j i]

theorem tagGen_row_sum {D : ℕ} (r : Fin D → Fin D → ℝ) (i : Fin D) :
    ∑ j : Fin D, tagGen r i j = 0 := by
  have h := tagGen_mulVec r (fun _ => 1) i
  simpa [Matrix.mulVec, dotProduct] using h

theorem tagGen_offDiag_nonneg {D : ℕ} {r : Fin D → Fin D → ℝ} (hr : ∀ i j, 0 ≤ r i j)
    (i j : Fin D) (hij : i ≠ j) : 0 ≤ tagGen r i j := by
  simp [tagGen, hij, hr i j]

/-- Continuous-time one-tag semigroup `S(t) = exp(t · tagGen r)`. -/
def tagSemigroup {D : ℕ} (r : Fin D → Fin D → ℝ) (t : ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  NormedSpace.exp (t • tagGen r)

theorem tagSemigroup_isSymm {D : ℕ} {r : Fin D → Fin D → ℝ} (hsym : ∀ i j, r i j = r j i)
    (t : ℝ) : (tagSemigroup r t).IsSymm := by
  unfold tagSemigroup
  exact ((tagGen_isSymm hsym).smul t).exp

theorem tagSemigroup_nonneg {D : ℕ} {r : Fin D → Fin D → ℝ} (hr : ∀ i j, 0 ≤ r i j)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin D) : 0 ≤ tagSemigroup r t i j :=
  matrix_exp_nonneg_of_qmatrix (tagGen_offDiag_nonneg hr) ht i j

theorem tagSemigroup_row_sum {D : ℕ} (r : Fin D → Fin D → ℝ) (t : ℝ) (i : Fin D) :
    ∑ j : Fin D, tagSemigroup r t i j = 1 :=
  matrix_exp_row_sum_eq_one (tagGen_row_sum r) t i

theorem tagSemigroup_col_sum {D : ℕ} {r : Fin D → Fin D → ℝ} (hsym : ∀ i j, r i j = r j i)
    (t : ℝ) (j : Fin D) : ∑ i : Fin D, tagSemigroup r t i j = 1 := by
  have hsymS := tagSemigroup_isSymm hsym t
  have h (i : Fin D) : tagSemigroup r t i j = tagSemigroup r t j i := by
    simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix (Fin D) (Fin D) ℝ => M j i) hsymS
  simp_rw [h]
  exact tagSemigroup_row_sum r t j

/-- Action of a transposition `(a b)` on finite subsets of `Fin D`. -/
def swapSubset {D : ℕ} (a b : Fin D) (S : Finset (Fin D)) : Finset (Fin D) :=
  S.map (Equiv.swap a b).toEmbedding

theorem mem_swapSubset_iff {D : ℕ} (a b x : Fin D) (S : Finset (Fin D)) :
    x ∈ swapSubset a b S ↔ Equiv.swap a b x ∈ S := by
  simp only [swapSubset, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨Equiv.swap a b x, hx, by simp⟩

theorem swapSubset_self_of_mem {D : ℕ} {a b : Fin D} {S : Finset (Fin D)}
    (ha : a ∈ S) (hb : b ∈ S) : swapSubset a b S = S := by
  ext x
  rw [mem_swapSubset_iff]
  by_cases hxa : x = a
  · subst hxa; simp [ha, hb]
  · by_cases hxb : x = b
    · subst hxb; simp [ha, hb]
    · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]

theorem swapSubset_self_of_not_mem {D : ℕ} {a b : Fin D} {S : Finset (Fin D)}
    (ha : a ∉ S) (hb : b ∉ S) : swapSubset a b S = S := by
  ext x
  rw [mem_swapSubset_iff]
  by_cases hxa : x = a
  · subst hxa; simp [ha, hb]
  · by_cases hxb : x = b
    · subst hxb; simp [ha, hb]
    · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]

theorem swapSubset_of_mem_not_mem {D : ℕ} {a b : Fin D} {S : Finset (Fin D)}
    (ha : a ∈ S) (hb : b ∉ S) : swapSubset a b S = insert b (S.erase a) := by
  ext x
  rw [mem_swapSubset_iff, Finset.mem_insert, Finset.mem_erase]
  by_cases hxb : x = b
  · subst hxb; simp [ha]
  · by_cases hxa : x = a
    · subst hxa; simp [hb, hxb]
    · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb, hxa, hxb]

/-- Subset transposition generator `(L_sub v)_S = ∑_{a < b} rateOff r a b * (v (swap a b S) - v S)`. -/
def subGen {D : ℕ} (r : Fin D → Fin D → ℝ) : Matrix (Finset (Fin D)) (Finset (Fin D)) ℝ :=
  Matrix.of fun S T =>
    ∑ a : Fin D, ∑ b : Fin D,
      rateOff r a b * ((if T = swapSubset a b S then 1 else 0) - (if T = S then 1 else 0))

theorem subGen_mulVec {D : ℕ} (r : Fin D → Fin D → ℝ) (v : Finset (Fin D) → ℝ)
    (S : Finset (Fin D)) :
    (subGen r *ᵥ v) S =
      ∑ a : Fin D, ∑ b : Fin D, rateOff r a b * (v (swapSubset a b S) - v S) := by
  simp only [Matrix.mulVec, dotProduct, subGen, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : (∑ T : Finset (Fin D),
      rateOff r a b * ((if T = swapSubset a b S then 1 else 0) - (if T = S then 1 else 0)) * v T) =
      rateOff r a b *
        ((∑ T : Finset (Fin D), if T = swapSubset a b S then v T else 0) -
          (∑ T : Finset (Fin D), if T = S then v T else 0)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs <;> ring
  rw [h1]
  simp

theorem subGen_offDiag_nonneg {D : ℕ} (r : Fin D → Fin D → ℝ)
    (S T : Finset (Fin D)) (hST : S ≠ T) : 0 ≤ subGen r S T := by
  simp only [subGen, Matrix.of_apply]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  have hTS : T ≠ S := fun h => hST h.symm
  simp only [hTS, ↓reduceIte, sub_zero]
  refine mul_nonneg (rateOff_nonneg r a b) ?_
  split_ifs <;> norm_num

/-- Normalized single-step subset transition matrix when `0 < totalSwapRate r`. -/
def subStep {D : ℕ} (r : Fin D → Fin D → ℝ) : Matrix (Finset (Fin D)) (Finset (Fin D)) ℝ :=
  Matrix.of fun S T =>
    if 0 < totalSwapRate r then
      ∑ a : Fin D, ∑ b : Fin D,
        if T = swapSubset a b S then rateOff r a b / totalSwapRate r else 0
    else
      if T = S then 1 else 0

theorem subGen_eq_smul_subStep_sub_one {D : ℕ} (r : Fin D → Fin D → ℝ) :
    subGen r = totalSwapRate r • (subStep r - 1) := by
  by_cases hpos : 0 < totalSwapRate r
  · ext S T
    simp only [subGen, subStep, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, hpos, ↓reduceIte, smul_eq_mul]
    rw [mul_sub, Finset.mul_sum]
    have h1 : (∑ a : Fin D, totalSwapRate r * ∑ b : Fin D,
        if T = swapSubset a b S then rateOff r a b / totalSwapRate r else 0) =
        ∑ a : Fin D, ∑ b : Fin D, rateOff r a b * (if T = swapSubset a b S then 1 else 0) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · field_simp [hpos.ne']
      · simp
    have h2 : totalSwapRate r * (if S = T then (1 : ℝ) else 0) =
        ∑ a : Fin D, ∑ b : Fin D, rateOff r a b * (if T = S then 1 else 0) := by
      by_cases hST : S = T
      · subst hST; simp [totalSwapRate]
      · have hTS : T ≠ S := fun h => hST h.symm
        simp [hST, hTS]
    rw [h1, h2]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  · have hzero : totalSwapRate r = 0 := le_antisymm (not_lt.mp hpos) (totalSwapRate_nonneg r)
    have hro : ∀ a b, rateOff r a b = 0 := by
      have hs : ∑ a : Fin D, ∑ b : Fin D, rateOff r a b = 0 := hzero
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg fun b _ => rateOff_nonneg r a b)).mp hs
      intro a b
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => rateOff_nonneg r a b)).mp
        (h1 a (Finset.mem_univ a)) b (Finset.mem_univ b)
    ext S T
    simp [subGen, hzero, hro]

/-- Occupation indicator `η_i(σ) = 1_A(σ(i))` on the old label `i : Fin D`. -/
def occInd {D : ℕ} (A : Finset (Fin D)) (σ : Equiv.Perm (Fin D)) (i : Fin D) : ℝ :=
  if σ i ∈ A then 1 else 0

/-- Subset generating-function product `∏_{i ∈ S} (1 + z η_i(σ))`. -/
def subsetProd {D : ℕ} (A : Finset (Fin D)) (z : ℝ) (S : Finset (Fin D))
    (σ : Equiv.Perm (Fin D)) : ℝ :=
  ∏ i ∈ S, (1 + z * occInd A σ i)

theorem subsetProd_mul_swap {D : ℕ} (A : Finset (Fin D)) (z : ℝ) (S : Finset (Fin D))
    (σ : Equiv.Perm (Fin D)) (a b : Fin D) :
    subsetProd A z S (σ * Equiv.swap a b) = subsetProd A z (swapSubset a b S) σ := by
  unfold subsetProd swapSubset occInd
  rw [Finset.prod_map]
  rfl

/-- Expectation of a real observable on `Equiv.Perm (Fin D)` under `interchangeProb L r`. -/
def interchangeExpect {D : ℕ} (L : ℝ) (r : Fin D → Fin D → ℝ)
    (Φ : Equiv.Perm (Fin D) → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin D), interchangeProb L r σ * Φ σ

theorem integral_interchangeMeasure_eq_expect {D : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (r : Fin D → Fin D → ℝ) (Φ : Equiv.Perm (Fin D) → ℝ) :
    (∫ σ, Φ σ ∂(interchangeMeasure D L r)) = interchangeExpect L r Φ := by
  have hsum : Integrable Φ (interchangeMeasure D L r) := by
    haveI : IsFiniteMeasure (interchangeMeasure D L r) := by
      haveI := interchangeMeasure_isProbability hL r
      infer_instance
    have hbd : ∃ C, ∀ σ, ‖Φ σ‖ ≤ C :=
      ⟨∑ σ : Equiv.Perm (Fin D), ‖Φ σ‖, fun σ =>
        Finset.single_le_sum (fun τ _ => norm_nonneg (Φ τ)) (Finset.mem_univ σ)⟩
    rcases hbd with ⟨C, hC⟩
    exact Integrable.of_bound (Measurable.aestronglyMeasurable (fun _ _ => trivial)) C
      (Filter.Eventually.of_forall hC)
  rw [interchangeMeasure, integral_sum_measure (by rwa [← interchangeMeasure])]
  rw [tsum_fintype]
  unfold interchangeExpect
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (interchangeProb_nonneg hL r σ)]

private theorem iterSwapDist_subsetProd_eq_pow {D : ℕ} (r : Fin D → Fin D → ℝ)
    (A : Finset (Fin D)) (z : ℝ) :
    ∀ (m : ℕ) (S : Finset (Fin D)),
      (∑ σ : Equiv.Perm (Fin D), iterSwapDist r m σ * subsetProd A z S σ) =
        ((subStep r ^ m) *ᵥ fun T => subsetProd A z T 1) S
  | 0, S => by
      simp [iterSwapDist, pow_zero, Matrix.one_mulVec]
  | m + 1, S => by
      simp_rw [iterSwapDist, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hstep (τ : Equiv.Perm (Fin D)) :
          (∑ σ : Equiv.Perm (Fin D), iterSwapDist r m τ * swapKernel r τ σ * subsetProd A z S σ) =
            iterSwapDist r m τ *
              ∑ T : Finset (Fin D), subStep r S T * subsetProd A z T τ := by
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
        congr 1
        unfold swapKernel subStep
        by_cases hpos : 0 < totalSwapRate r
        · simp only [hpos, ↓reduceIte, Matrix.of_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          have hL : (∑ a : Fin D, ∑ σ : Equiv.Perm (Fin D), ∑ b : Fin D,
              (if σ = τ * Equiv.swap a b then rateOff r a b / totalSwapRate r else 0) *
                subsetProd A z S σ) =
              ∑ a : Fin D, ∑ b : Fin D,
                (rateOff r a b / totalSwapRate r) * subsetProd A z (swapSubset a b S) τ := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp [ite_mul, subsetProd_mul_swap]
          have hR : (∑ T : Finset (Fin D), ∑ a : Fin D, ∑ b : Fin D,
              (if T = swapSubset a b S then rateOff r a b / totalSwapRate r else 0) *
                subsetProd A z T τ) =
              ∑ a : Fin D, ∑ b : Fin D,
                (rateOff r a b / totalSwapRate r) * subsetProd A z (swapSubset a b S) τ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp [ite_mul]
          rw [hL, hR]
        · simp [hpos, ite_mul]
      simp_rw [hstep, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcomm (T : Finset (Fin D)) :
          (∑ τ : Equiv.Perm (Fin D), iterSwapDist r m τ * (subStep r S T * subsetProd A z T τ)) =
            subStep r S T * ∑ τ : Equiv.Perm (Fin D), iterSwapDist r m τ * subsetProd A z T τ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => by ring
      simp_rw [hcomm, iterSwapDist_subsetProd_eq_pow r A z m]
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      rfl

/-- Exact subset semigroup identification on the literal M3 Poisson interchange mixture. -/
theorem interchangeExpect_subsetProd_eq_exp {D : ℕ} (r : Fin D → Fin D → ℝ)
    (A : Finset (Fin D)) (z : ℝ) {t : ℝ} (ht : 0 ≤ t) (S : Finset (Fin D)) :
    interchangeExpect (t * totalSwapRate r) r (subsetProd A z S) =
      (NormedSpace.exp (t • subGen r) *ᵥ fun T => subsetProd A z T 1) S := by
  have hL : 0 ≤ t * totalSwapRate r := mul_nonneg ht (totalSwapRate_nonneg r)
  have hsmul : t • subGen r = (t * totalSwapRate r) • (subStep r - 1) := by
    rw [subGen_eq_smul_subStep_sub_one, smul_smul]
  rw [hsmul, Matrix.mulVec, dotProduct]
  simp_rw [matrix_exp_uniformization_entry]
  have hsumm_lhs (σ : Equiv.Perm (Fin D)) :
      Summable fun m : ℕ => poissonWeight (t * totalSwapRate r) m * iterSwapDist r m σ *
        subsetProd A z S σ :=
    (interchangeProb_summable hL r σ).mul_right _
  have hsub_nn : ∀ S₁ S₂, 0 ≤ subStep r S₁ S₂ := by
    intro S₁ S₂
    unfold subStep
    simp only [Matrix.of_apply]
    split_ifs with hpos
    · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
      split_ifs
      · exact div_nonneg (rateOff_nonneg r a b) (totalSwapRate_nonneg r)
      · exact le_rfl
    · exact zero_le_one
    · exact le_rfl
  have hsub_row : ∀ S₁, ∑ S₂ : Finset (Fin D), subStep r S₁ S₂ = 1 := by
    intro S₁
    unfold subStep
    simp only [Matrix.of_apply]
    by_cases hpos : 0 < totalSwapRate r
    · simp only [hpos, ↓reduceIte]
      rw [Finset.sum_comm]
      have hinner (a : Fin D) :
          (∑ S₂ : Finset (Fin D), ∑ b : Fin D,
            if S₂ = swapSubset a b S₁ then rateOff r a b / totalSwapRate r else 0) =
            ∑ b : Fin D, rateOff r a b / totalSwapRate r := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => by simp
      simp_rw [hinner, ← Finset.sum_div]
      change totalSwapRate r / totalSwapRate r = 1
      exact div_self hpos.ne'
    · simp [hpos]
  have hpow_le_one : ∀ (m : ℕ) (S₁ S₂ : Finset (Fin D)),
      0 ≤ (subStep r ^ m) S₁ S₂ ∧ (subStep r ^ m) S₁ S₂ ≤ 1 := by
    intro m
    induction m with
    | zero =>
      intro S₁ S₂
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ m ih =>
      intro S₁ S₂
      rw [pow_succ', Matrix.mul_apply]
      constructor
      · exact Finset.sum_nonneg fun U _ => mul_nonneg (hsub_nn S₁ U) (ih U S₂).1
      · calc ∑ U : Finset (Fin D), subStep r S₁ U * (subStep r ^ m) U S₂
            ≤ ∑ U : Finset (Fin D), subStep r S₁ U * 1 :=
                Finset.sum_le_sum fun U _ =>
                  mul_le_mul_of_nonneg_left (ih U S₂).2 (hsub_nn S₁ U)
          _ = 1 := by simp [hsub_row S₁]
  have hsumm_rhs (T : Finset (Fin D)) :
      Summable fun m : ℕ => poissonWeight (t * totalSwapRate r) m *
        ((subStep r ^ m) S T * subsetProd A z T 1) := by
    have hnorm : Summable fun m : ℕ =>
        ‖poissonWeight (t * totalSwapRate r) m * ((subStep r ^ m) S T * subsetProd A z T 1)‖ := by
      have hdom : Summable fun m : ℕ =>
          poissonWeight (t * totalSwapRate r) m * ‖subsetProd A z T 1‖ :=
        (poissonWeight_summable (t * totalSwapRate r)).mul_right _
      refine hdom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (poissonWeight_nonneg hL m),
        Real.norm_of_nonneg (hpow_le_one m S T).1]
      have h1 : (subStep r ^ m) S T * ‖subsetProd A z T 1‖ ≤ ‖subsetProd A z T 1‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (hpow_le_one m S T).2
      exact mul_le_mul_of_nonneg_left h1 (poissonWeight_nonneg hL m)
    exact hnorm.of_norm
  unfold interchangeExpect interchangeProb
  simp_rw [← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun σ _ => hsumm_lhs σ)]
  have hrhs_eq : (∑ T : Finset (Fin D),
      (∑' m : ℕ, poissonWeight (t * totalSwapRate r) m * (subStep r ^ m) S T *
        subsetProd A z T 1)) =
      ∑' m : ℕ, ∑ T : Finset (Fin D),
        poissonWeight (t * totalSwapRate r) m * ((subStep r ^ m) S T * subsetProd A z T 1) := by
    have h1 := Summable.tsum_finsetSum (s := (Finset.univ : Finset (Finset (Fin D))))
      (fun T _ => hsumm_rhs T)
    rw [h1]
    refine Finset.sum_congr rfl fun T _ => tsum_congr fun m => by ring
  rw [hrhs_eq]
  refine tsum_congr fun m => ?_
  have hL' : (∑ σ : Equiv.Perm (Fin D),
      poissonWeight (t * totalSwapRate r) m * iterSwapDist r m σ * subsetProd A z S σ) =
      poissonWeight (t * totalSwapRate r) m *
        ∑ σ : Equiv.Perm (Fin D), iterSwapDist r m σ * subsetProd A z S σ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
  have hR' : (∑ T : Finset (Fin D),
      poissonWeight (t * totalSwapRate r) m * ((subStep r ^ m) S T * subsetProd A z T 1)) =
      poissonWeight (t * totalSwapRate r) m *
        ((subStep r ^ m) *ᵥ fun T => subsetProd A z T 1) S := by
    rw [← Finset.mul_sum]; rfl
  rw [hL', hR', iterSwapDist_subsetProd_eq_pow]

/-- Exact one-tag evolution `E[1_A(σ(i))] = (exp(t · tagGen r) *ᵥ 1_A)_i` on the literal M3 law. -/
theorem interchangeExpect_occInd_eq_tagSemigroup {D : ℕ} {r : Fin D → Fin D → ℝ}
    (hsym : ∀ i j, r i j = r j i) (hr : ∀ i j, 0 ≤ r i j)
    (A : Finset (Fin D)) {t : ℝ} (ht : 0 ≤ t) (i : Fin D) :
    interchangeExpect (t * totalSwapRate r) r (fun σ => occInd A σ i) =
      (tagSemigroup r t *ᵥ fun j => if j ∈ A then (1 : ℝ) else 0) i := by
  have h1 : ∀ σ : Equiv.Perm (Fin D), subsetProd A 1 {i} σ = 1 + occInd A σ i := fun σ => by
    simp [subsetProd]
  have hExp : interchangeExpect (t * totalSwapRate r) r (subsetProd A 1 {i}) =
      1 + interchangeExpect (t * totalSwapRate r) r (fun σ => occInd A σ i) := by
    unfold interchangeExpect
    simp_rw [h1, mul_add, Finset.sum_add_distrib, mul_one,
      interchangeProb_sum (mul_nonneg ht (totalSwapRate_nonneg r)) r]
  -- Compare via `subGen` restricted to singletons: define `v(S) = if S = {j} then 1 + m_j(t) else ...`
  -- Even simpler: prove directly that `s ↦ (exp((t-s) • subGen r) *ᵥ g(s)) {i}` is constant where
  -- `g(s) T = if h : ∃ j, T = {j} then 1 + (tagSemigroup r s *ᵥ 1_A) j else 0`!
  let m : ℝ → Fin D → ℝ := fun s => tagSemigroup r s *ᵥ fun j => if j ∈ A then (1 : ℝ) else 0
  let g : ℝ → Finset (Fin D) → ℝ := fun s T =>
    if T.card = 1 then ∑ j ∈ T, (1 + m s j) else 0
  have hg_sing : ∀ s (j : Fin D), g s {j} = 1 + m s j := fun s j => by simp [g]
  have hg_deriv : ∀ s T, HasDerivAt (fun u => g u T) ((subGen r *ᵥ g s) T) s := by
    intro s T
    by_cases hcard : T.card = 1
    · rcases Finset.card_eq_one.mp hcard with ⟨k, rfl⟩
      have hLHS : (fun u => g u {k}) = fun u => 1 + m u k := by
        funext u; exact hg_sing u k
      rw [hLHS]
      have hd : HasDerivAt (fun u => 1 + m u k) ((tagGen r *ᵥ m s) k) s := by
        have h1 := (hasDerivAt_const s (1 : ℝ)).fun_add
          (hasDerivAt_matrix_exp_smul_mulVec (tagGen r) (fun j => if j ∈ A then 1 else 0) k s)
        rw [zero_add] at h1
        exact h1
      convert hd using 1
      rw [subGen_mulVec, tagGen_mulVec]
      have hswap_sing (a b : Fin D) : swapSubset a b {k} = {Equiv.swap a b k} := by
        simp [swapSubset]
      simp_rw [hswap_sing, hg_sing]
      have hsimp : (∑ a : Fin D, ∑ b : Fin D,
          rateOff r a b * (1 + m s (Equiv.swap a b k) - (1 + m s k))) =
          ∑ a : Fin D, ∑ b : Fin D,
            if a < b then r a b * (m s (Equiv.swap a b k) - m s k) else 0 := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        unfold rateOff
        split_ifs
        · rw [max_eq_left (hr a b)]; ring
        · ring
      rw [hsimp]
      have hsplit : (∑ a : Fin D, ∑ b : Fin D,
          if a < b then r a b * (m s (Equiv.swap a b k) - m s k) else 0) =
          (∑ b : Fin D, if k < b then r k b * (m s b - m s k) else 0) +
          (∑ a : Fin D, if a < k then r a k * (m s a - m s k) else 0) := by
        have hterm (a b : Fin D) :
            (if a < b then r a b * (m s (Equiv.swap a b k) - m s k) else 0) =
              (if a = k ∧ k < b then r k b * (m s b - m s k) else 0) +
              (if b = k ∧ a < k then r a k * (m s a - m s k) else 0) := by
          by_cases hab : a < b
          · by_cases hak : a = k
            · subst hak
              have hbk : b ≠ a := hab.ne'
              simp [hab, hbk]
            · by_cases hbk : b = k
              · subst hbk
                simp [hab, hak]
              · have hne1 : k ≠ a := fun h => hak h.symm
                have hne2 : k ≠ b := fun h => hbk h.symm
                simp [hab, hak, hbk, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          · have h1 : ¬ (a = k ∧ k < b) := fun h => hab (h.1 ▸ h.2)
            have h2 : ¬ (b = k ∧ a < k) := fun h => hab (h.1 ▸ h.2)
            simp [hab, h1, h2]
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hkb : k < b
          · simp [hkb]
          · simp [hkb]
        · refine Finset.sum_congr rfl fun a _ => ?_
          by_cases hak : a < k
          · simp [hak]
          · simp [hak]
      rw [hsplit]
      have hsym_sum : (∑ a : Fin D, if a < k then r a k * (m s a - m s k) else 0) =
          ∑ j : Fin D, if j < k then r k j * (m s j - m s k) else 0 :=
        Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [hsym j k]
      rw [hsym_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · have hnot : ¬ k < j := not_lt.mpr hjk.le
        simp [hjk, hnot]
      · simp
      · have hnot : ¬ j < k := not_lt.mpr hkj.le
        simp [hkj, hnot]
    · have hLHS : (fun u => g u T) = fun _ => 0 := by funext u; simp [g, hcard]
      rw [hLHS]
      have hRHS : (subGen r *ᵥ g s) T = 0 := by
        rw [subGen_mulVec]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        have hsc : (swapSubset a b T).card = T.card := by simp [swapSubset]
        simp [g, hcard, hsc]
      rw [hRHS]
      exact hasDerivAt_const s 0
  -- Differentiate `H(s) = (exp((t - s) • subGen r) *ᵥ g s) {i}`
  let H : ℝ → ℝ := fun s => (NormedSpace.exp ((t - s) • subGen r) *ᵥ g s) {i}
  have hH_deriv : ∀ s : ℝ, HasDerivAt H 0 s := by
    intro s
    have hsum : HasDerivAt
        (fun u => ∑ T : Finset (Fin D), (NormedSpace.exp ((t - u) • subGen r)) {i} T * g u T)
        (∑ T : Finset (Fin D),
          (-((NormedSpace.exp ((t - s) • subGen r) * subGen r) {i} T) * g s T +
            (NormedSpace.exp ((t - s) • subGen r)) {i} T * (subGen r *ᵥ g s) T)) s := by
      refine HasDerivAt.fun_sum fun T _ => ?_
      have h1 : HasDerivAt (fun u => (NormedSpace.exp ((t - u) • subGen r)) {i} T)
          (-((NormedSpace.exp ((t - s) • subGen r) * subGen r) {i} T)) s := by
        have hsub : HasDerivAt (fun u => t - u) (-1) s := by
          simpa using (hasDerivAt_const s t).sub (hasDerivAt_id' s)
        have hc := (hasDerivAt_matrix_exp_smul_entry_right (subGen r) {i} T (t - s)).comp s hsub
        rw [mul_neg_one] at hc; exact hc
      exact h1.mul (hg_deriv s T)
    have hzero : (∑ T : Finset (Fin D),
        (-((NormedSpace.exp ((t - s) • subGen r) * subGen r) {i} T) * g s T +
          (NormedSpace.exp ((t - s) • subGen r)) {i} T * (subGen r *ᵥ g s) T)) = 0 := by
      rw [Finset.sum_add_distrib]
      have h1 : (∑ T : Finset (Fin D),
          -((NormedSpace.exp ((t - s) • subGen r) * subGen r) {i} T) * g s T) =
          -(∑ T : Finset (Fin D),
            (NormedSpace.exp ((t - s) • subGen r)) {i} T * (subGen r *ᵥ g s) T) := by
        simp_rw [neg_mul]
        rw [Finset.sum_neg_distrib]
        congr 1
        simp_rw [Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      rw [h1, neg_add_cancel]
    rw [hzero] at hsum
    exact hsum
  have hH_const : H 0 = H t := by
    have hc := is_const_of_deriv_eq_zero (fun s => (hH_deriv s).differentiableAt)
      (fun s => (hH_deriv s).deriv)
    exact hc 0 t
  have hH0 : H 0 = (NormedSpace.exp (t • subGen r) *ᵥ fun T => subsetProd A 1 T 1) {i} := by
    dsimp only [H]
    rw [sub_zero, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    -- `exp(t • subGen r)` preserves cardinality, so `{i}` row is supported on `T.card = 1`!
    have hcard_supp : ∀ T : Finset (Fin D), T.card ≠ 1 →
        (NormedSpace.exp (t • subGen r)) {i} T = 0 := by
      intro T hT
      have hsmul : t • subGen r = (t * totalSwapRate r) • (subStep r - 1) := by
        rw [subGen_eq_smul_subStep_sub_one, smul_smul]
      rw [hsmul, matrix_exp_uniformization_entry]
      have hpow_card : ∀ (n : ℕ) (S₁ S₂ : Finset (Fin D)), S₁.card ≠ S₂.card →
          (subStep r ^ n) S₁ S₂ = 0 := by
        intro n
        induction n with
        | zero =>
          intro S₁ S₂ hne
          have hS : S₁ ≠ S₂ := fun h => hne (congrArg Finset.card h)
          simp [pow_zero, hS]
        | succ n ih =>
          intro S₁ S₂ hne
          rw [pow_succ', Matrix.mul_apply]
          refine Finset.sum_eq_zero fun U _ => ?_
          by_cases hU : S₁.card = U.card
          · rw [ih U S₂ (hU ▸ hne), mul_zero]
          · have hsub0 : subStep r S₁ U = 0 := by
              unfold subStep
              simp only [Matrix.of_apply]
              split_ifs with hpos hUS
              · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
                split_ifs with hEq
                · exfalso; apply hU; rw [hEq]; simp [swapSubset]
                · rfl
              · exfalso; exact hU (congrArg Finset.card hUS).symm
              · rfl
            rw [hsub0, zero_mul]
      have hzero : (fun n : ℕ => poissonWeight (t * totalSwapRate r) n * (subStep r ^ n) {i} T) =
          fun _ => 0 := by
        funext n
        rw [hpow_card n {i} T (by simpa using hT.symm), mul_zero]
      rw [hzero, tsum_zero]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT : T.card = 1
    · rcases Finset.card_eq_one.mp hT with ⟨j, rfl⟩
      have hm0 : m 0 j = if j ∈ A then (1 : ℝ) else 0 := by
        simp [m, tagSemigroup, Matrix.one_mulVec]
      simp [hg_sing, hm0, subsetProd, occInd]
    · rw [hcard_supp T hT, zero_mul, zero_mul]
  have hHt : H t = 1 + m t i := by
    dsimp only [H]
    rw [_root_.sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, hg_sing]
  have hbridge := interchangeExpect_subsetProd_eq_exp r A 1 ht {i}
  linarith [hExp, hbridge, hH0, hHt, hH_const]

/-- Old-cell index set `B_α = {i : Fin D | i / (D / J₀) = α}`. -/
def oldCellSet (D J₀ : ℕ) (α : Fin J₀) : Finset (Fin D) :=
  Finset.univ.filter fun i : Fin D => i.val / (D / J₀) = α.val

/-- New-cell index set `A_a = {j : Fin D | j / (D / J) = a}`. -/
def newCellSet (D J : ℕ) (a : Fin J) : Finset (Fin D) :=
  Finset.univ.filter fun j : Fin D => j.val / (D / J) = a.val

theorem card_oldCellSet {D J₀ : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ₀D : J₀ ∣ D) (α : Fin J₀) :
    (oldCellSet D J₀ α).card = D / J₀ := by
  let q := D / J₀
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hD hJ₀D) hJ₀
  have hKq : J₀ * q = D := Nat.mul_div_cancel' hJ₀D
  rw [oldCellSet, ← Fintype.card_subtype]
  let e : {i : Fin D // i.val / q = α.val} ≃ Fin q :=
    { toFun := fun i => ⟨i.1.val % q, Nat.mod_lt _ hq⟩
      invFun := fun r => ⟨⟨α.val * q + r.val, by
        have hc1 : α.val + 1 ≤ J₀ := α.isLt
        have hmul : (α.val + 1) * q ≤ J₀ * q := Nat.mul_le_mul_right q hc1
        rw [hKq] at hmul
        nlinarith [r.isLt]⟩, by
          show (α.val * q + r.val) / q = α.val
          rw [mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt r.isLt, add_zero]⟩
      left_inv := fun i => by
        apply Subtype.ext; apply Fin.ext; dsimp
        have hi2 : i.1.val / q = α.val := i.2
        calc α.val * q + i.1.val % q = (i.1.val / q) * q + i.1.val % q := by rw [hi2]
          _ = q * (i.1.val / q) + i.1.val % q := by rw [mul_comm]
          _ = i.1.val := Nat.div_add_mod _ _
      right_inv := fun r => by
        apply Fin.ext; dsimp
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt] }
  simpa using Fintype.card_congr e

theorem card_newCellSet {D J : ℕ} (hD : 0 < D) (hJ : 0 < J) (hJD : J ∣ D) (a : Fin J) :
    (newCellSet D J a).card = D / J :=
  card_oldCellSet hD hJ hJD a

/-- Exact transport of the literal M3 joint fibre `FibreOf (jointSlot D J₀ J hJ₀ hJ perm) (α, a)`
onto the old-cell sum of occupation indicators `∑_{i ∈ B_α} 1_{A_a}(perm i)`. -/
theorem card_fibreOf_jointSlot_eq_sum_occInd {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀)
    (hJ : 0 < J) (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D))
    (α : Fin J₀) (a : Fin J) :
    (Fintype.card (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) (α, a)) : ℝ) =
      ∑ i ∈ oldCellSet D J₀ α, occInd (newCellSet D J a) perm i := by
  have heq : Fintype.card (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) (α, a)) =
      ((oldCellSet D J₀ α).filter fun i => perm i ∈ newCellSet D J a).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun p => ⟨perm.symm p.1, by
          have hp := (jointSlot_iff_cells hD hJ₀ hJ hJ₀D hJD perm p.1 α a).mp p.2
          simp [oldCellSet, newCellSet, hp.1, hp.2]⟩
        invFun := fun q => ⟨perm q.1, by
          have hq := q.2
          simp only [Finset.mem_filter, oldCellSet, newCellSet, Finset.mem_univ, true_and] at hq
          exact (jointSlot_iff_cells hD hJ₀ hJ hJ₀D hJD perm (perm q.1) α a).mpr
            ⟨by simpa using hq.1, hq.2⟩⟩
        left_inv := fun p => by ext; simp
        right_inv := fun q => by ext; simp }
  rw [heq, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold occInd
  split_ifs <;> simp

/-- Exact formula for `interchangeMeanCount` via `tagSemigroup` on the literal M3 law. -/
theorem interchangeMeanCount_eq_tagSemigroup {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀)
    (hJ : 0 < J) (hJ₀D : J₀ ∣ D) (hJD : J ∣ D)
    {r : Fin D → Fin D → ℝ} (hsym : ∀ i j, r i j = r j i) (hr : ∀ i j, 0 ≤ r i j)
    {τ : ℝ} (hτ : 0 ≤ τ) (α : Fin J₀) (a : Fin J) :
    interchangeMeanCount hJ₀ hJ
        (interchangeMeasure D (physicalInterchangeRate τ r) r) (α, a) =
      ∑ i ∈ oldCellSet D J₀ α, ∑ j ∈ newCellSet D J a, tagSemigroup r τ i j := by
  have hrate : physicalInterchangeRate τ r = τ * totalSwapRate r := by
    simp [physicalInterchangeRate, max_eq_left hτ]
  have hL : 0 ≤ τ * totalSwapRate r := mul_nonneg hτ (totalSwapRate_nonneg r)
  unfold interchangeMeanCount
  rw [hrate, integral_interchangeMeasure_eq_expect hL r]
  simp_rw [card_fibreOf_jointSlot_eq_sum_occInd hD hJ₀ hJ hJ₀D hJD _ α a]
  unfold interchangeExpect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := interchangeExpect_occInd_eq_tagSemigroup hsym hr (newCellSet D J a) hτ i
  rw [show (∑ σ : Equiv.Perm (Fin D),
      interchangeProb (τ * totalSwapRate r) r σ * occInd (newCellSet D J a) σ i) =
      interchangeExpect (τ * totalSwapRate r) r (fun σ => occInd (newCellSet D J a) σ i) from rfl,
    hi, Matrix.mulVec, dotProduct]
  simp [Finset.sum_ite_mem]

end GeneratorsAndInterchange

section ExclusionSupersolution

/-- One-tag occupancy mean `m_i(t) = (exp(t · tagGen r) *ᵥ 1_A)_i`. -/
def meanTag {D : ℕ} (r : Fin D → Fin D → ℝ) (A : Finset (Fin D)) (t : ℝ) (i : Fin D) : ℝ :=
  (tagSemigroup r t *ᵥ fun j => if j ∈ A then (1 : ℝ) else 0) i

theorem meanTag_zero {D : ℕ} (r : Fin D → Fin D → ℝ) (A : Finset (Fin D)) (i : Fin D) :
    meanTag r A 0 i = if i ∈ A then 1 else 0 := by
  simp [meanTag, tagSemigroup, Matrix.one_mulVec]

theorem meanTag_nonneg {D : ℕ} {r : Fin D → Fin D → ℝ} (hr : ∀ i j, 0 ≤ r i j)
    (A : Finset (Fin D)) {t : ℝ} (ht : 0 ≤ t) (i : Fin D) : 0 ≤ meanTag r A t i := by
  unfold meanTag
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_nonneg fun j _ => mul_nonneg (tagSemigroup_nonneg hr ht i j) ?_
  split_ifs <;> norm_num

theorem meanTag_le_one {D : ℕ} {r : Fin D → Fin D → ℝ} (hr : ∀ i j, 0 ≤ r i j)
    (A : Finset (Fin D)) {t : ℝ} (ht : 0 ≤ t) (i : Fin D) : meanTag r A t i ≤ 1 := by
  unfold meanTag
  simp only [Matrix.mulVec, dotProduct]
  calc ∑ j : Fin D, tagSemigroup r t i j * (if j ∈ A then (1 : ℝ) else 0)
      ≤ ∑ j : Fin D, tagSemigroup r t i j := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · simp
          · simpa using tagSemigroup_nonneg hr ht i j
    _ = 1 := tagSemigroup_row_sum r t i

theorem hasDerivAt_meanTag {D : ℕ} (r : Fin D → Fin D → ℝ) (A : Finset (Fin D))
    (i : Fin D) (t : ℝ) :
    HasDerivAt (fun s => meanTag r A s i) ((tagGen r *ᵥ meanTag r A t) i) t :=
  hasDerivAt_matrix_exp_smul_mulVec (tagGen r) (fun j => if j ∈ A then 1 else 0) i t

/-- Factorized product `G_S(t) = ∏_{i ∈ S} (1 + z m_i(t))`. -/
def prodFactor {D : ℕ} (r : Fin D → Fin D → ℝ) (A : Finset (Fin D)) (z t : ℝ)
    (S : Finset (Fin D)) : ℝ :=
  ∏ i ∈ S, (1 + z * meanTag r A t i)

theorem prodFactor_zero {D : ℕ} (r : Fin D → Fin D → ℝ) (A : Finset (Fin D))
    (z : ℝ) (S : Finset (Fin D)) :
    prodFactor r A z 0 S = subsetProd A z S 1 := by
  unfold prodFactor subsetProd occInd
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [meanTag_zero]

theorem hasDerivAt_prodFactor {D : ℕ} (r : Fin D → Fin D → ℝ) (A : Finset (Fin D))
    (z t : ℝ) (S : Finset (Fin D)) :
    HasDerivAt (fun s => prodFactor r A z s S)
      (∑ i ∈ S, (z * (tagGen r *ᵥ meanTag r A t) i) *
        ∏ k ∈ S.erase i, (1 + z * meanTag r A t k)) t := by
  unfold prodFactor
  have hd := HasDerivAt.fun_finset_prod (u := S) (f := fun i s => 1 + z * meanTag r A s i)
    (f' := fun i => z * (tagGen r *ᵥ meanTag r A t) i) (x := t) (fun i _ => by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add
        ((hasDerivAt_meanTag r A i t).const_mul z))
  convert hd using 1
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Exact algebraic supersolution defect identity:
`(∂_t - L_sub) G_S(t) = ∑_{i < j ∈ S} r_{ij} z² (m_i(t) - m_j(t))² ∏_{k ∈ S \ {i,j}} (1 + z m_k(t))`. -/
theorem prodFactor_deriv_sub_subGen {D : ℕ} {r : Fin D → Fin D → ℝ}
    (hsym : ∀ i j, r i j = r j i) (hr : ∀ i j, 0 ≤ r i j)
    (A : Finset (Fin D)) (z t : ℝ) (S : Finset (Fin D)) :
    (∑ i ∈ S, (z * (tagGen r *ᵥ meanTag r A t) i) *
        ∏ k ∈ S.erase i, (1 + z * meanTag r A t k)) -
      (subGen r *ᵥ fun T => prodFactor r A z t T) S =
      ∑ i ∈ S, ∑ j ∈ S,
        if i < j then
          r i j * z ^ 2 * (meanTag r A t i - meanTag r A t j) ^ 2 *
            ∏ k ∈ (S.erase i).erase j, (1 + z * meanTag r A t k)
        else 0 := by
  let m := meanTag r A t
  let P (T : Finset (Fin D)) : ℝ := ∏ k ∈ T, (1 + z * m k)
  -- Expand the time derivative by splitting `j : Fin D` into `j ∉ S` (boundary) and `j ∈ S` (interior)
  have hdt : (∑ i ∈ S, (z * (tagGen r *ᵥ m) i) * P (S.erase i)) =
      (∑ i ∈ S, ∑ j : Fin D, if j ∉ S then r i j * z * (m j - m i) * P (S.erase i) else 0) +
      (∑ i ∈ S, ∑ j ∈ S, r i j * z * (m j - m i) * P (S.erase i)) := by
    have hinner (i : Fin D) :
        (z * (tagGen r *ᵥ m) i) * P (S.erase i) =
          (∑ j : Fin D, if j ∉ S then r i j * z * (m j - m i) * P (S.erase i) else 0) +
          (∑ j ∈ S, r i j * z * (m j - m i) * P (S.erase i)) := by
      rw [tagGen_mulVec, Finset.mul_sum, Finset.sum_mul]
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j => j ∈ S)]
      rw [add_comm]
      congr 1
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      · have hfilt : Finset.univ.filter (fun j => j ∈ S) = S := by ext j; simp
        rw [hfilt]
        refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hinner, Finset.sum_add_distrib]
  -- Match the boundary sum EXACTLY with `(subGen r *ᵥ P) S`
  have hbdy : (subGen r *ᵥ fun T => prodFactor r A z t T) S =
      ∑ i ∈ S, ∑ j : Fin D, if j ∉ S then r i j * z * (m j - m i) * P (S.erase i) else 0 := by
    rw [subGen_mulVec]
    have hdiff_ab (a b : Fin D) :
        rateOff r a b * (prodFactor r A z t (swapSubset a b S) - prodFactor r A z t S) =
          (if a < b ∧ a ∈ S ∧ b ∉ S then r a b * z * (m b - m a) * P (S.erase a) else 0) +
          (if a < b ∧ b ∈ S ∧ a ∉ S then r b a * z * (m a - m b) * P (S.erase b) else 0) := by
      by_cases hab : a < b
      · have hro : rateOff r a b = r a b := by simp [rateOff, hab, max_eq_left (hr a b)]
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
        · rw [swapSubset_self_of_mem ha hb]; simp [hab, ha, hb]
        · have hsw := swapSubset_of_mem_not_mem ha hb
          have hb_not_er : b ∉ S.erase a := fun h => hb (Finset.mem_of_mem_erase h)
          have hP1 : prodFactor r A z t (swapSubset a b S) = (1 + z * m b) * P (S.erase a) := by
            rw [hsw]; unfold prodFactor; rw [Finset.prod_insert hb_not_er]
          have hP2 : prodFactor r A z t S = (1 + z * m a) * P (S.erase a) := by
            unfold prodFactor; rw [← Finset.mul_prod_erase S _ ha]
          rw [hro, hP1, hP2]
          simp only [hab, ha, hb, not_false_eq_true, and_self, and_false, false_and, ↓reduceIte,
            add_zero]
          ring
        · have hsw : swapSubset a b S = insert a (S.erase b) := by
            have heq : swapSubset a b S = swapSubset b a S := by
              ext x; simp [mem_swapSubset_iff, Equiv.swap_comm]
            rw [heq]; exact swapSubset_of_mem_not_mem hb ha
          have ha_not_er : a ∉ S.erase b := fun h => ha (Finset.mem_of_mem_erase h)
          have hP1 : prodFactor r A z t (swapSubset a b S) = (1 + z * m a) * P (S.erase b) := by
            rw [hsw]; unfold prodFactor; rw [Finset.prod_insert ha_not_er]
          have hP2 : prodFactor r A z t S = (1 + z * m b) * P (S.erase b) := by
            unfold prodFactor; rw [← Finset.mul_prod_erase S _ hb]
          rw [hro, hP1, hP2, hsym b a]
          simp only [hab, ha, hb, not_false_eq_true, and_self, and_false, false_and, ↓reduceIte,
            zero_add]
          ring
        · rw [swapSubset_self_of_not_mem ha hb]; simp [hab, ha, hb]
      · simp [rateOff, hab]
    simp_rw [hdiff_ab, Finset.sum_add_distrib]
    have h1 : (∑ a : Fin D, ∑ b : Fin D,
        if a < b ∧ a ∈ S ∧ b ∉ S then r a b * z * (m b - m a) * P (S.erase a) else 0) =
        ∑ i ∈ S, ∑ j : Fin D, if i < j ∧ j ∉ S then r i j * z * (m j - m i) * P (S.erase i) else 0 := by
      have hfilt : Finset.univ.filter (fun a => a ∈ S) = S := by ext a; simp
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ S
      · simp only [ha, ↓reduceIte]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases h1 : a < b <;> by_cases h2 : b ∉ S <;> simp [ha, h1, h2]
      · simp [ha]
    have h2 : (∑ a : Fin D, ∑ b : Fin D,
        if a < b ∧ b ∈ S ∧ a ∉ S then r b a * z * (m a - m b) * P (S.erase b) else 0) =
        ∑ i ∈ S, ∑ j : Fin D, if j < i ∧ j ∉ S then r i j * z * (m j - m i) * P (S.erase i) else 0 := by
      rw [Finset.sum_comm]
      have hfilt : Finset.univ.filter (fun b => b ∈ S) = S := by ext b; simp
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b ∈ S
      · simp only [hb, ↓reduceIte]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h1 : a < b <;> by_cases h2 : a ∉ S <;> simp [hb, h1, h2]
      · simp [hb]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∉ S
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hnot : ¬ j < i := not_lt.mpr hlt.le
        simp [hj, hlt, hnot]
      · have hnot : ¬ i < j := not_lt.mpr hgt.le
        simp [hj, hgt, hnot]
    · simp [hj]
  -- Pair `(i, j)` with `(j, i)` in the interior sum `i ∈ S, j ∈ S`
  have hint : (∑ i ∈ S, ∑ j ∈ S, r i j * z * (m j - m i) * P (S.erase i)) =
      ∑ i ∈ S, ∑ j ∈ S,
        if i < j then r i j * z ^ 2 * (m i - m j) ^ 2 * P ((S.erase i).erase j) else 0 := by
    have hsplit : (∑ i ∈ S, ∑ j ∈ S, r i j * z * (m j - m i) * P (S.erase i)) =
        (∑ i ∈ S, ∑ j ∈ S, if i < j then r i j * z * (m j - m i) * P (S.erase i) else 0) +
        (∑ i ∈ S, ∑ j ∈ S, if j < i then r i j * z * (m j - m i) * P (S.erase i) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hnot : ¬ j < i := not_lt.mpr hij.le
        simp [hij, hnot]
      · simp
      · have hnot : ¬ i < j := not_lt.mpr hji.le
        simp [hji, hnot]
    rw [hsplit]
    have hswap : (∑ i ∈ S, ∑ j ∈ S, if j < i then r i j * z * (m j - m i) * P (S.erase i) else 0) =
        ∑ i ∈ S, ∑ j ∈ S, if i < j then r j i * z * (m i - m j) * P (S.erase j) else 0 := by
      rw [Finset.sum_comm]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      have hj_in : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.ne', hj⟩
      have hi_in : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij.ne, hi⟩
      have hP1 : P (S.erase i) = (1 + z * m j) * P ((S.erase i).erase j) := by
        dsimp only [P]; rw [← Finset.mul_prod_erase (S.erase i) _ hj_in]
      have hP2 : P (S.erase j) = (1 + z * m i) * P ((S.erase i).erase j) := by
        dsimp only [P]
        rw [Finset.erase_right_comm, ← Finset.mul_prod_erase (S.erase j) _ hi_in]
      rw [hP1, hP2, hsym j i]
      ring
    · simp [hij]
  dsimp only [m, P] at hdt hbdy hint
  linarith

theorem prodFactor_deriv_sub_subGen_nonneg {D : ℕ} {r : Fin D → Fin D → ℝ}
    (hsym : ∀ i j, r i j = r j i) (hr : ∀ i j, 0 ≤ r i j)
    (A : Finset (Fin D)) {z t : ℝ} (hz : -1 ≤ z) (ht : 0 ≤ t) (S : Finset (Fin D)) :
    0 ≤ (∑ i ∈ S, (z * (tagGen r *ᵥ meanTag r A t) i) *
        ∏ k ∈ S.erase i, (1 + z * meanTag r A t k)) -
      (subGen r *ᵥ fun T => prodFactor r A z t T) S := by
  rw [prodFactor_deriv_sub_subGen hsym hr A z t S]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · refine mul_nonneg (mul_nonneg (mul_nonneg (hr i j) (sq_nonneg z)) (sq_nonneg _)) ?_
    refine Finset.prod_nonneg fun k _ => ?_
    have hm0 := meanTag_nonneg hr A ht k
    have hm1 := meanTag_le_one hr A ht k
    nlinarith
  · exact le_rfl

/-- Main finite exclusion supersolution theorem: for EVERY `z ≥ -1`, EVERY subset `S`,
and EVERY `T ≥ 0`, the literal M3 interchange expectation satisfies
`E[∏_{i ∈ S} (1 + z η_i(T))] ≤ ∏_{i ∈ S} (1 + z m_i(T))`. -/
theorem exclusion_prod_le {D : ℕ} {r : Fin D → Fin D → ℝ}
    (hsym : ∀ i j, r i j = r j i) (hr : ∀ i j, 0 ≤ r i j)
    (A : Finset (Fin D)) {z T : ℝ} (hz : -1 ≤ z) (hT : 0 ≤ T) (S : Finset (Fin D)) :
    interchangeExpect (T * totalSwapRate r) r (subsetProd A z S) ≤ prodFactor r A z T S := by
  rw [interchangeExpect_subsetProd_eq_exp r A z hT S]
  let h : ℝ → ℝ := fun t => (NormedSpace.exp ((T - t) • subGen r) *ᵥ fun U => prodFactor r A z t U) S
  have hh_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt h
      (∑ U : Finset (Fin D),
        (NormedSpace.exp ((T - t) • subGen r)) S U *
          ((∑ i ∈ U, (z * (tagGen r *ᵥ meanTag r A t) i) *
              ∏ k ∈ U.erase i, (1 + z * meanTag r A t k)) -
            (subGen r *ᵥ fun W => prodFactor r A z t W) U)) t := by
    intro t _
    have hsum : HasDerivAt
        (fun s => ∑ U : Finset (Fin D),
          (NormedSpace.exp ((T - s) • subGen r)) S U * prodFactor r A z s U)
        (∑ U : Finset (Fin D),
          (-((NormedSpace.exp ((T - t) • subGen r) * subGen r) S U) * prodFactor r A z t U +
            (NormedSpace.exp ((T - t) • subGen r)) S U *
              (∑ i ∈ U, (z * (tagGen r *ᵥ meanTag r A t) i) *
                ∏ k ∈ U.erase i, (1 + z * meanTag r A t k)))) t := by
      refine HasDerivAt.fun_sum fun U _ => ?_
      have h1 : HasDerivAt (fun s => (NormedSpace.exp ((T - s) • subGen r)) S U)
          (-((NormedSpace.exp ((T - t) • subGen r) * subGen r) S U)) t := by
        have hsub : HasDerivAt (fun s => T - s) (-1) t := by
          simpa using (hasDerivAt_const t T).sub (hasDerivAt_id' t)
        have hc := (hasDerivAt_matrix_exp_smul_entry_right (subGen r) S U (T - t)).comp t hsub
        rw [mul_neg_one] at hc; exact hc
      exact h1.mul (hasDerivAt_prodFactor r A z t U)
    convert hsum using 1
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [add_comm, sub_eq_add_neg]
    congr 1
    simp_rw [neg_mul]
    rw [Finset.sum_neg_distrib]
    congr 1
    simp_rw [Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have hh_mono : MonotoneOn h (Set.Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hh_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have htIcc : t ∈ Set.Icc 0 T := interior_subset ht
    rw [(hh_deriv t htIcc).deriv]
    refine Finset.sum_nonneg fun U _ => mul_nonneg
      (matrix_exp_nonneg_of_qmatrix (subGen_offDiag_nonneg r) (sub_nonneg.mpr htIcc.2) S U)
      (prodFactor_deriv_sub_subGen_nonneg hsym hr A hz htIcc.1 U)
  have hle := hh_mono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hh0 : h 0 = (NormedSpace.exp (T • subGen r) *ᵥ fun U => subsetProd A z U 1) S := by
    dsimp only [h]
    rw [sub_zero]
    congr 1
    funext U
    exact prodFactor_zero r A z U
  have hhT : h T = prodFactor r A z T S := by
    dsimp only [h]
    rw [_root_.sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  linarith

end ExclusionSupersolution

section OccupancyConcentration

/-- Two-sided exponential MGF bound for subset counts `N(σ) = ∑_{i ∈ B} 1_A(σ(i))`
under the literal M3 interchange law, valid for EVERY `s : ℝ` (both signs). -/
theorem exclusion_mgf_le {D : ℕ} {r : Fin D → Fin D → ℝ}
    (hsym : ∀ i j, r i j = r j i) (hr : ∀ i j, 0 ≤ r i j)
    (B A : Finset (Fin D)) {T : ℝ} (hT : 0 ≤ T) (s : ℝ) :
    interchangeExpect (T * totalSwapRate r) r
        (fun σ => Real.exp (s * ∑ i ∈ B, occInd A σ i)) ≤
      Real.exp ((Real.exp s - 1) * ∑ i ∈ B, meanTag r A T i) := by
  have hexp_eq : ∀ σ : Equiv.Perm (Fin D),
      Real.exp (s * ∑ i ∈ B, occInd A σ i) = subsetProd A (Real.exp s - 1) B σ := by
    intro σ
    rw [Finset.mul_sum, Real.exp_sum]
    unfold subsetProd occInd
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hz : -1 ≤ Real.exp s - 1 := by linarith [Real.exp_pos s]
  calc interchangeExpect (T * totalSwapRate r) r (fun σ => Real.exp (s * ∑ i ∈ B, occInd A σ i))
      = interchangeExpect (T * totalSwapRate r) r (subsetProd A (Real.exp s - 1) B) := by
          unfold interchangeExpect; simp_rw [hexp_eq]
    _ ≤ prodFactor r A (Real.exp s - 1) T B := exclusion_prod_le hsym hr A hz hT B
    _ ≤ ∏ i ∈ B, Real.exp ((Real.exp s - 1) * meanTag r A T i) := by
          unfold prodFactor
          refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
          · have hm0 := meanTag_nonneg hr A hT i
            have hm1 := meanTag_le_one hr A hT i
            nlinarith
          · linarith [Real.add_one_le_exp ((Real.exp s - 1) * meanTag r A T i)]
    _ = Real.exp ((Real.exp s - 1) * ∑ i ∈ B, meanTag r A T i) := by
          rw [← Real.exp_sum, Finset.mul_sum]

theorem exp_le_one_add_add_sq {s : ℝ} (hs : |s| ≤ 1) :
    Real.exp s ≤ 1 + s + s ^ 2 := by
  have hb := Real.exp_bound (x := s) (n := 2) hs (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, Nat.factorial_two,
    Nat.cast_ofNat] at hb
  have h1 := (abs_le.mp hb).2
  have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
  rw [hsq] at h1
  nlinarith [sq_nonneg s]

/-- Two-sided Chernoff tail bound for any cell count `N(σ) = ∑_{i ∈ B} 1_A(σ(i))`
under the literal M3 interchange law, with `0 ≤ ε ≤ 1`. -/
theorem interchange_count_dev_prob_le {D : ℕ} {r : Fin D → Fin D → ℝ}
    (hsym : ∀ i j, r i j = r j i) (hr : ∀ i j, 0 ≤ r i j)
    (B A : Finset (Fin D)) {T ε : ℝ} (hT : 0 ≤ T) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let nBar := ∑ i ∈ B, meanTag r A T i
    (interchangeMeasure D (T * totalSwapRate r) r
        {σ : Equiv.Perm (Fin D) | |(∑ i ∈ B, occInd A σ i) - nBar| > ε * nBar}).toReal ≤
      2 * Real.exp (-(ε ^ 2 * nBar / 4)) := by
  intro nBar
  classical
  have hL : 0 ≤ T * totalSwapRate r := mul_nonneg hT (totalSwapRate_nonneg r)
  have hnBar : 0 ≤ nBar := Finset.sum_nonneg fun i _ => meanTag_nonneg hr A hT i
  let N (σ : Equiv.Perm (Fin D)) : ℝ := ∑ i ∈ B, occInd A σ i
  have hmeas (S : Set (Equiv.Perm (Fin D))) :
      (interchangeMeasure D (T * totalSwapRate r) r S).toReal =
        interchangeExpect (T * totalSwapRate r) r (fun σ => if σ ∈ S then 1 else 0) := by
    haveI := interchangeMeasure_isProbability hL r
    have h1 := integral_interchangeMeasure_eq_expect hL r (fun σ => if σ ∈ S then 1 else 0)
    rw [← h1]
    have hind : (fun σ : Equiv.Perm (Fin D) => if σ ∈ S then (1 : ℝ) else 0) =
        S.indicator (fun _ => (1 : ℝ)) := by
      funext σ; simp [Set.indicator]
    rw [hind, integral_indicator (by trivial : MeasurableSet S), setIntegral_const, smul_eq_mul,
      mul_one, Measure.real]
  -- Helper Markov bound for one side with tilt `s`
  have hmarkov (s : ℝ) (S : Set (Equiv.Perm (Fin D))) (c : ℝ)
      (hc : ∀ σ ∈ S, c ≤ s * N σ) :
      interchangeExpect (T * totalSwapRate r) r (fun σ => if σ ∈ S then 1 else 0) ≤
        Real.exp ((Real.exp s - 1) * nBar - c) := by
    have h1 : Real.exp c * interchangeExpect (T * totalSwapRate r) r (fun σ => if σ ∈ S then 1 else 0) ≤
        interchangeExpect (T * totalSwapRate r) r (fun σ => Real.exp (s * N σ)) := by
      unfold interchangeExpect
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      have hp := interchangeProb_nonneg hL r σ
      by_cases hσ : σ ∈ S
      · simp only [hσ, ↓reduceIte, mul_one]
        rw [mul_comm (Real.exp c)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hc σ hσ)) hp
      · simp only [hσ, ↓reduceIte, mul_zero]
        exact mul_nonneg hp (Real.exp_pos _).le
    have h2 := h1.trans (exclusion_mgf_le hsym hr B A hT s)
    rw [Real.exp_sub]
    exact (le_div_iff₀ (Real.exp_pos c)).mpr (by linarith)
  have hup : interchangeExpect (T * totalSwapRate r) r
      (fun σ => if N σ - nBar > ε * nBar then 1 else 0) ≤ Real.exp (-(ε ^ 2 * nBar / 4)) := by
    let s := ε / 2
    have hs : |s| ≤ 1 := by dsimp [s]; rw [abs_of_nonneg (by linarith)]; linarith
    have hm := hmarkov s {σ | N σ - nBar > ε * nBar} (s * (1 + ε) * nBar) (fun σ hσ => by
      have hgt : (1 + ε) * nBar < N σ := by dsimp at hσ; linarith
      have hs0 : 0 ≤ s := by dsimp [s]; linarith
      nlinarith)
    refine hm.trans (Real.exp_le_exp.mpr ?_)
    have hexp := exp_le_one_add_add_sq hs
    have hdiff : (Real.exp s - 1) * nBar - s * (1 + ε) * nBar ≤ -(ε ^ 2 * nBar / 4) := by
      have hlin : (s + s ^ 2) * nBar - s * (1 + ε) * nBar = -(ε ^ 2 * nBar / 4) := by
        dsimp [s]; ring
      nlinarith
    exact hdiff
  have hdn : interchangeExpect (T * totalSwapRate r) r
      (fun σ => if nBar - N σ > ε * nBar then 1 else 0) ≤ Real.exp (-(ε ^ 2 * nBar / 4)) := by
    let s := -(ε / 2)
    have hs : |s| ≤ 1 := by
      dsimp [s]; rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
    have hm := hmarkov s {σ | nBar - N σ > ε * nBar} (s * (1 - ε) * nBar) (fun σ hσ => by
      have hlt : N σ < (1 - ε) * nBar := by dsimp at hσ; linarith
      have hs0 : s ≤ 0 := by dsimp [s]; linarith
      nlinarith)
    refine hm.trans (Real.exp_le_exp.mpr ?_)
    have hexp := exp_le_one_add_add_sq hs
    have hdiff : (Real.exp s - 1) * nBar - s * (1 - ε) * nBar ≤ -(ε ^ 2 * nBar / 4) := by
      have hlin : (s + s ^ 2) * nBar - s * (1 - ε) * nBar = -(ε ^ 2 * nBar / 4) := by
        dsimp [s]; ring
      nlinarith
    exact hdiff
  rw [hmeas]
  have hunion : interchangeExpect (T * totalSwapRate r) r
      (fun σ => if σ ∈ {σ | |N σ - nBar| > ε * nBar} then 1 else 0) ≤
      interchangeExpect (T * totalSwapRate r) r (fun σ => if N σ - nBar > ε * nBar then 1 else 0) +
      interchangeExpect (T * totalSwapRate r) r (fun σ => if nBar - N σ > ε * nBar then 1 else 0) := by
    unfold interchangeExpect
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (interchangeProb_nonneg hL r σ)
    simp only [Set.mem_setOf_eq, gt_iff_lt]
    by_cases h1 : ε * nBar < N σ - nBar
    · simp only [h1, ↓reduceIte]
      split_ifs <;> linarith
    · by_cases h2 : ε * nBar < nBar - N σ
      · simp only [h2, ↓reduceIte]
        split_ifs <;> linarith
      · have habs : ¬ (ε * nBar < |N σ - nBar|) := by
          rw [lt_abs]; push_neg; exact ⟨not_lt.mp h1, by linarith [not_lt.mp h2]⟩
        simp [habs, h1, h2]
  linarith

/-- Uniform transition matrix `U_{ij} = 1 / D` on `Fin D`. -/
def uniformMat (D : ℕ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun _ _ => (1 : ℝ) / D

theorem uniformMat_sq {D : ℕ} (hD : 0 < D) : uniformMat D * uniformMat D = uniformMat D := by
  ext i j
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  simp [uniformMat, Matrix.mul_apply, hDr]

theorem uniformMat_pow_succ {D : ℕ} (hD : 0 < D) :
    ∀ n : ℕ, uniformMat D ^ (n + 1) = uniformMat D
  | 0 => pow_one _
  | n + 1 => by rw [pow_succ, uniformMat_pow_succ hD n, uniformMat_sq hD]

theorem exp_smul_uniformMat_sub_one {D : ℕ} (hD : 0 < D) (s : ℝ) :
    NormedSpace.exp (s • (uniformMat D - 1)) =
      Real.exp (-s) • (1 : Matrix (Fin D) (Fin D) ℝ) + (1 - Real.exp (-s)) • uniformMat D := by
  ext i j
  rw [matrix_exp_uniformization_entry]
  have hterm : (fun m : ℕ => poissonWeight s m * (uniformMat D ^ m) i j) =
      fun m => if m = 0 then Real.exp (-s) * (1 : Matrix (Fin D) (Fin D) ℝ) i j
        else poissonWeight s m * (uniformMat D) i j := by
    funext m
    cases m with
    | zero => simp [poissonWeight]
    | succ m => simp [uniformMat_pow_succ hD m]
  rw [hterm]
  have h1 : (∑' m : ℕ, if m = 0 then Real.exp (-s) * (1 : Matrix (Fin D) (Fin D) ℝ) i j
      else poissonWeight s m * (uniformMat D) i j) =
      Real.exp (-s) * (1 : Matrix (Fin D) (Fin D) ℝ) i j +
        (∑' m : ℕ, if m = 0 then 0 else poissonWeight s m * (uniformMat D) i j) := by
    have hs1 : Summable fun m : ℕ =>
        if m = 0 then Real.exp (-s) * (1 : Matrix (Fin D) (Fin D) ℝ) i j else 0 :=
      summable_of_ne_finset_zero (s := {0}) (fun m hm => by simp at hm; simp [hm])
    have hs2 : Summable fun m : ℕ =>
        if m = 0 then 0 else poissonWeight s m * (uniformMat D) i j := by
      refine ((poissonWeight_summable s).mul_right (uniformMat D i j)).congr_cofinite ?_
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      refine (Set.finite_singleton 0).subset fun m hm => ?_
      by_contra hne
      simp only [Set.mem_singleton_iff] at hne
      exact hm (by simp [hne])
    calc (∑' m : ℕ, if m = 0 then Real.exp (-s) * (1 : Matrix (Fin D) (Fin D) ℝ) i j
            else poissonWeight s m * (uniformMat D) i j)
        = ∑' m : ℕ, ((if m = 0 then Real.exp (-s) * (1 : Matrix (Fin D) (Fin D) ℝ) i j else 0) +
            (if m = 0 then 0 else poissonWeight s m * (uniformMat D) i j)) :=
            tsum_congr fun m => by split_ifs <;> ring
      _ = (∑' m : ℕ, if m = 0 then Real.exp (-s) * (1 : Matrix (Fin D) (Fin D) ℝ) i j else 0) +
            (∑' m : ℕ, if m = 0 then 0 else poissonWeight s m * (uniformMat D) i j) :=
            hs1.tsum_add hs2
      _ = Real.exp (-s) * (1 : Matrix (Fin D) (Fin D) ℝ) i j +
            (∑' m : ℕ, if m = 0 then 0 else poissonWeight s m * (uniformMat D) i j) := by
            rw [tsum_ite_eq]
  have h2 : (∑' m : ℕ, if m = 0 then 0 else poissonWeight s m * (uniformMat D) i j) =
      (1 - Real.exp (-s)) * (uniformMat D) i j := by
    have hsum_all := poissonWeight_tsum s
    have hsplit : (∑' m : ℕ, poissonWeight s m) =
        poissonWeight s 0 + ∑' m : ℕ, if m = 0 then 0 else poissonWeight s m := by
      have hs1 : Summable fun m : ℕ => if m = 0 then poissonWeight s 0 else 0 :=
        summable_of_ne_finset_zero (s := {0}) (fun m hm => by simp at hm; simp [hm])
      have hs2 : Summable fun m : ℕ => if m = 0 then 0 else poissonWeight s m := by
        refine (poissonWeight_summable s).congr_cofinite ?_
        rw [Filter.EventuallyEq, Filter.eventually_cofinite]
        refine (Set.finite_singleton 0).subset fun m hm => ?_
        by_contra hne
        simp only [Set.mem_singleton_iff] at hne
        exact hm (by simp [hne])
      calc (∑' m : ℕ, poissonWeight s m)
          = ∑' m : ℕ, ((if m = 0 then poissonWeight s 0 else 0) +
              (if m = 0 then 0 else poissonWeight s m)) :=
              tsum_congr fun m => by split_ifs with h <;> [subst h; skip] <;> ring
        _ = (∑' m : ℕ, if m = 0 then poissonWeight s 0 else 0) +
              (∑' m : ℕ, if m = 0 then 0 else poissonWeight s m) := hs1.tsum_add hs2
        _ = poissonWeight s 0 + ∑' m : ℕ, if m = 0 then 0 else poissonWeight s m := by
              rw [tsum_ite_eq]
    have htail : (∑' m : ℕ, if m = 0 then 0 else poissonWeight s m) = 1 - Real.exp (-s) := by
      have hp0 : poissonWeight s 0 = Real.exp (-s) := by simp [poissonWeight]
      linarith
    rw [← htail, ← tsum_mul_right]
    refine tsum_congr fun m => by split_ifs <;> ring
  rw [h1, h2]
  simp [Matrix.add_apply, Matrix.smul_apply]

/-- Commuting uniform-component lower bound `exp(τ · tagGen r) ≥ (1 - exp(-τ α)) U`
whenever `r_{ij} ≥ α / D` everywhere. -/
theorem tagSemigroup_ge_uniform {D : ℕ} (hD : 0 < D) {r : Fin D → Fin D → ℝ}
    (hsym : ∀ i j, r i j = r j i) {α τ : ℝ} (_hα : 0 ≤ α) (hτ : 0 ≤ τ)
    (hlo : ∀ i j, α / D ≤ r i j) (i j : Fin D) :
    (1 - Real.exp (-(τ * α))) / D ≤ tagSemigroup r τ i j := by
  let r_res : Fin D → Fin D → ℝ := fun a b => r a b - α / D
  have hres_sym : ∀ a b, r_res a b = r_res b a := fun a b => by simp [r_res, hsym a b]
  have hres_nn : ∀ a b, 0 ≤ r_res a b := fun a b => sub_nonneg.mpr (hlo a b)
  have hgen : tagGen r = α • (uniformMat D - 1) + tagGen r_res := by
    have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    ext a b
    simp only [tagGen, uniformMat, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul, r_res]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      have hcnt : (∑ k : Fin D, if k ≠ a then α / (D : ℝ) else 0) = ((D : ℝ) - 1) * (α / D) := by
        have h1 : (∑ k : Fin D, if k ≠ a then (1 : ℝ) else 0) = (D : ℝ) - 1 := by
          have h2 : (∑ k : Fin D, if k = a then (1 : ℝ) else 0) +
              (∑ k : Fin D, if k ≠ a then (1 : ℝ) else 0) = (D : ℝ) := by
            rw [← Finset.sum_add_distrib]
            have h3 : ∀ k : Fin D, (if k = a then (1 : ℝ) else 0) +
                (if k ≠ a then (1 : ℝ) else 0) = 1 := fun k => by by_cases h : k = a <;> simp [h]
            simp_rw [h3]
            simp
          have h4 : (∑ k : Fin D, if k = a then (1 : ℝ) else 0) = 1 := by simp
          linarith
        calc (∑ k : Fin D, if k ≠ a then α / (D : ℝ) else 0)
            = (∑ k : Fin D, if k ≠ a then (1 : ℝ) else 0) * (α / D) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
          _ = ((D : ℝ) - 1) * (α / D) := by rw [h1]
      have hsub : (∑ k : Fin D, if k ≠ a then r a k - α / D else 0) =
          (∑ k : Fin D, if k ≠ a then r a k else 0) -
          (∑ k : Fin D, if k ≠ a then α / (D : ℝ) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      rw [hsub, hcnt]
      field_simp [hDr]
      ring
    · simp only [hab, ↓reduceIte, sub_zero]
      ring
  have hcomm_U : uniformMat D * tagGen r_res = 0 ∧ tagGen r_res * uniformMat D = 0 := by
    constructor
    · ext a b
      simp only [uniformMat, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, ← Finset.mul_sum]
      have hcol : ∑ k : Fin D, tagGen r_res k b = 0 := by
        have hsymG := tagGen_isSymm hres_sym
        have heq (k : Fin D) : tagGen r_res k b = tagGen r_res b k := by
          simpa [Matrix.transpose_apply] using
            congrArg (fun M : Matrix (Fin D) (Fin D) ℝ => M b k) hsymG
        simp_rw [heq]
        exact tagGen_row_sum r_res b
      rw [hcol, mul_zero]
    · ext a b
      simp only [uniformMat, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, ← Finset.sum_mul,
        tagGen_row_sum r_res a, zero_mul]
  have hcomm : Commute ((τ * α) • (uniformMat D - 1)) (τ • tagGen r_res) := by
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sub_mul, Matrix.mul_sub, hcomm_U.1, hcomm_U.2, Matrix.one_mul, Matrix.mul_one,
      smul_comm]
  have hS : tagSemigroup r τ =
      Real.exp (-(τ * α)) • tagSemigroup r_res τ + (1 - Real.exp (-(τ * α))) • uniformMat D := by
    unfold tagSemigroup
    rw [hgen, smul_add, smul_smul, Matrix.exp_add_of_commute _ _ hcomm,
      exp_smul_uniformMat_sub_one hD (τ * α), Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul]
    congr 2
    ext a b
    simp only [uniformMat, Matrix.mul_apply, Matrix.of_apply, ← Finset.mul_sum]
    change (1 / (D : ℝ)) * ∑ i : Fin D, tagSemigroup r_res τ i b = 1 / (D : ℝ)
    rw [tagSemigroup_col_sum hres_sym τ b, mul_one]
  rw [hS, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    uniformMat, Matrix.of_apply]
  have hterm0 : 0 ≤ Real.exp (-(τ * α)) * tagSemigroup r_res τ i j :=
    mul_nonneg (Real.exp_pos _).le (tagSemigroup_nonneg hres_nn hτ i j)
  linarith [show (1 - Real.exp (-(τ * α))) * ((1 : ℝ) / D) = (1 - Real.exp (-(τ * α))) / D by ring]

/-- Concavity lower bound `(1 - exp(-c)) * θ ≤ 1 - exp(-c * θ)` for `0 ≤ θ ≤ 1`. -/
theorem one_sub_exp_mul_ge {c θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - Real.exp (-c)) * θ ≤ 1 - Real.exp (-(c * θ)) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-c)) (sub_nonneg.mpr hθ1) hθ0
    (by ring : (1 - θ) + θ = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hmul : θ * (-c) = -(c * θ) := by ring
  rw [hmul] at hconv
  linarith

/-- Positive lower bound on `interchangeMeanCount`:
`n̄_u ≥ (1 - exp(-c_q)) * D * θ / (J₀ * J)` whenever `r_{ij} ≥ c_q * (θ / τ) / D` and `0 < θ ≤ 1`. -/
theorem interchangeMeanCount_ge_floor {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D)
    {r : Fin D → Fin D → ℝ} (hsym : ∀ i j, r i j = r j i) (hr : ∀ i j, 0 ≤ r i j)
    {c_q θ τ : ℝ} (hcq : 0 < c_q) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hτ : 0 < τ)
    (hlo : ∀ i j, c_q * (θ / τ) / D ≤ r i j) (u : Fin J₀ × Fin J) :
    (1 - Real.exp (-c_q)) * (D : ℝ) * θ / ((J₀ : ℝ) * (J : ℝ)) ≤
      interchangeMeanCount hJ₀ hJ (interchangeMeasure D (physicalInterchangeRate τ r) r) u := by
  rcases u with ⟨α, a⟩
  rw [interchangeMeanCount_eq_tagSemigroup hD hJ₀ hJ hJ₀D hJD hsym hr hτ.le α a]
  have hα : 0 ≤ c_q * (θ / τ) := by positivity
  have hτα : τ * (c_q * (θ / τ)) = c_q * θ := by field_simp [hτ.ne']
  have hent : ∀ i j, (1 - Real.exp (-(c_q * θ))) / D ≤ tagSemigroup r τ i j := fun i j => by
    simpa [hτα] using tagSemigroup_ge_uniform hD hsym hα hτ.le hlo i j
  have hsum : ((D / J₀ : ℕ) : ℝ) * ((D / J : ℕ) : ℝ) * ((1 - Real.exp (-(c_q * θ))) / D) ≤
      ∑ i ∈ oldCellSet D J₀ α, ∑ j ∈ newCellSet D J a, tagSemigroup r τ i j := by
    calc ((D / J₀ : ℕ) : ℝ) * ((D / J : ℕ) : ℝ) * ((1 - Real.exp (-(c_q * θ))) / D)
        = ∑ _i ∈ oldCellSet D J₀ α, ∑ _j ∈ newCellSet D J a,
            ((1 - Real.exp (-(c_q * θ))) / D) := by
            simp [card_oldCellSet hD hJ₀ hJ₀D α, card_newCellSet hD hJ hJD a, mul_assoc]
      _ ≤ ∑ i ∈ oldCellSet D J₀ α, ∑ j ∈ newCellSet D J a, tagSemigroup r τ i j :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
  have hdiv1 : ((D / J₀ : ℕ) : ℝ) = (D : ℝ) / (J₀ : ℝ) := by
    rw [Nat.cast_div hJ₀D (Nat.cast_ne_zero.mpr hJ₀.ne')]
  have hdiv2 : ((D / J : ℕ) : ℝ) = (D : ℝ) / (J : ℝ) := by
    rw [Nat.cast_div hJD (Nat.cast_ne_zero.mpr hJ.ne')]
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hJ₀r : (J₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ₀.ne'
  have hJr : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  have hsimp : ((D / J₀ : ℕ) : ℝ) * ((D / J : ℕ) : ℝ) * ((1 - Real.exp (-(c_q * θ))) / D) =
      (1 - Real.exp (-(c_q * θ))) * (D : ℝ) / ((J₀ : ℝ) * (J : ℝ)) := by
    rw [hdiv1, hdiv2]; field_simp [hDr, hJ₀r, hJr]
  have hconc : (1 - Real.exp (-c_q)) * (D : ℝ) * θ / ((J₀ : ℝ) * (J : ℝ)) ≤
      (1 - Real.exp (-(c_q * θ))) * (D : ℝ) / ((J₀ : ℝ) * (J : ℝ)) := by
    have hKpos : (0 : ℝ) < (J₀ : ℝ) * (J : ℝ) := by positivity
    rw [div_le_div_iff_of_pos_right hKpos]
    have h1 := one_sub_exp_mul_ge (c := c_q) hθ0.le hθ1
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg D)
    linarith
  linarith

/-- Literal `occAdmitted` failure probability bound on `interchangeMeasure`. -/
theorem occAdmitted_compl_prob_le {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D)
    {r : Fin D → Fin D → ℝ} (hsym : ∀ i j, r i j = r j i) (hr : ∀ i j, 0 ≤ r i j)
    {τ εOcc mStar : ℝ} (hτ : 0 ≤ τ) (hε0 : 0 ≤ εOcc) (hε1 : εOcc ≤ 1) (hmStar : 0 < mStar)
    (hmean_lo : ∀ u : Fin J₀ × Fin J,
      mStar ≤ interchangeMeanCount hJ₀ hJ (interchangeMeasure D (physicalInterchangeRate τ r) r) u) :
    let ν := interchangeMeasure D (physicalInterchangeRate τ r) r
    let nBar := interchangeMeanCount hJ₀ hJ ν
    (ν {perm : Equiv.Perm (Fin D) | ¬ occAdmitted hJ₀ hJ εOcc nBar perm}).toReal ≤
      2 * ((Fintype.card (Fin J₀ × Fin J) : ℕ) : ℝ) * Real.exp (-(εOcc ^ 2 * mStar / 4)) := by
  intro ν nBar
  have hrate : physicalInterchangeRate τ r = τ * totalSwapRate r := by
    simp [physicalInterchangeRate, max_eq_left hτ]
  have hL : 0 ≤ τ * totalSwapRate r := mul_nonneg hτ (totalSwapRate_nonneg r)
  haveI : IsProbabilityMeasure ν := interchangeMeasure_isProbability (physicalInterchangeRate_nonneg τ r) r
  have hpos : ∀ u, 0 < nBar u := fun u => lt_of_lt_of_le hmStar (hmean_lo u)
  let bad (u : Fin J₀ × Fin J) : Set (Equiv.Perm (Fin D)) :=
    {perm | |((Fintype.card (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) : ℝ) - nBar u)| > εOcc * nBar u}
  have hsub : {perm : Equiv.Perm (Fin D) | ¬ occAdmitted hJ₀ hJ εOcc nBar perm} ⊆
      ⋃ u : Fin J₀ × Fin J, bad u := by
    intro perm hperm
    simp only [Set.mem_setOf_eq, occAdmitted, not_and_or, not_forall, not_le] at hperm
    rcases hperm with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact absurd (hpos u) hu
    · exact Set.mem_iUnion.mpr ⟨u, hu⟩
  have hμ_le : ν {perm | ¬ occAdmitted hJ₀ hJ εOcc nBar perm} ≤
      ∑ u : Fin J₀ × Fin J, ν (bad u) := by
    calc ν {perm | ¬ occAdmitted hJ₀ hJ εOcc nBar perm}
        ≤ ν (⋃ u : Fin J₀ × Fin J, bad u) := measure_mono hsub
      _ ≤ ∑' u : Fin J₀ × Fin J, ν (bad u) := measure_iUnion_le _
      _ = ∑ u : Fin J₀ × Fin J, ν (bad u) := tsum_fintype _
  have hfin : ∀ u : Fin J₀ × Fin J, ν (bad u) ≠ ⊤ := fun u => measure_ne_top ν _
  have hreal_le : (ν {perm | ¬ occAdmitted hJ₀ hJ εOcc nBar perm}).toReal ≤
      ∑ u : Fin J₀ × Fin J, (ν (bad u)).toReal := by
    rw [← ENNReal.toReal_sum (fun u _ => hfin u)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun u _ => hfin u) hμ_le
  have hu_le (u : Fin J₀ × Fin J) : (ν (bad u)).toReal ≤ 2 * Real.exp (-(εOcc ^ 2 * mStar / 4)) := by
    rcases u with ⟨α, a⟩
    have hmean_eq : nBar (α, a) = ∑ i ∈ oldCellSet D J₀ α, meanTag r (newCellSet D J a) τ i := by
      dsimp only [nBar, ν]
      rw [interchangeMeanCount_eq_tagSemigroup hD hJ₀ hJ hJ₀D hJD hsym hr hτ α a]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [meanTag, Matrix.mulVec, dotProduct, Finset.sum_ite_mem]
    have hbad_eq : bad (α, a) =
        {perm | |(∑ i ∈ oldCellSet D J₀ α, occInd (newCellSet D J a) perm i) -
            (∑ i ∈ oldCellSet D J₀ α, meanTag r (newCellSet D J a) τ i)| >
            εOcc * (∑ i ∈ oldCellSet D J₀ α, meanTag r (newCellSet D J a) τ i)} := by
      ext perm
      simp only [bad, Set.mem_setOf_eq, card_fibreOf_jointSlot_eq_sum_occInd hD hJ₀ hJ hJ₀D hJD,
        hmean_eq]
    have hdev := interchange_count_dev_prob_le hsym hr (oldCellSet D J₀ α) (newCellSet D J a)
      hτ hε0 hε1
    dsimp only at hdev
    rw [← hbad_eq, ← hrate] at hdev
    refine hdev.trans ?_
    gcongr
    rw [← hmean_eq]
    exact hmean_lo (α, a)
  calc (ν {perm | ¬ occAdmitted hJ₀ hJ εOcc nBar perm}).toReal
      ≤ ∑ u : Fin J₀ × Fin J, (ν (bad u)).toReal := hreal_le
    _ ≤ ∑ _u : Fin J₀ × Fin J, (2 * Real.exp (-(εOcc ^ 2 * mStar / 4))) :=
          Finset.sum_le_sum fun u _ => hu_le u
    _ = 2 * ((Fintype.card (Fin J₀ × Fin J) : ℕ) : ℝ) * Real.exp (-(εOcc ^ 2 * mStar / 4)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Minimum admitted cell count `n_u ≥ mStar / 2` whenever `occAdmitted` holds with `εOcc ≤ 1/2`. -/
theorem card_fibreOf_ge_half_of_occAdmitted {D J₀ J : ℕ} {hJ₀ : 0 < J₀} {hJ : 0 < J}
    {εOcc mStar : ℝ} {nBar : Fin J₀ × Fin J → ℝ} {perm : Equiv.Perm (Fin D)}
    (hocc : occAdmitted hJ₀ hJ εOcc nBar perm) (hε : εOcc ≤ 1 / 2)
    (hlo : ∀ u, mStar ≤ nBar u) (u : Fin J₀ × Fin J) :
    mStar / 2 ≤ (Fintype.card (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) : ℝ) := by
  have h1 := (abs_le.mp (hocc.2 u)).1
  have hn0 : 0 < nBar u := hocc.1 u
  have h2 := hlo u
  nlinarith

/-- Superpolynomial decay of the literal `occAdmitted` failure probability along the
canonical dyadic schedule with `factoryOccTol d i = D_i^{-1/8}` and `θ_i ≥ 1 / log(log(D_i + e^{e²}))`. -/
theorem occAdmitted_compl_superpoly {c c_q : ℝ} (hc : 0 < c) (hcq : 0 < c_q)
    {d k : ℕ → ℕ} {b τ : ℕ → ℝ}
    {r : ∀ i, Fin (2 ^ d i) → Fin (2 ^ d i) → ℝ}
    (hsym : ∀ i a b', r i a b' = r i b' a)
    (hr : ∀ i a b', 0 ≤ r i a b')
    (hd : Tendsto (fun i => (2 ^ d i : ℕ)) atTop atTop)
    (hk : ∀ᶠ i in atTop, (1 : ℝ) ≤ (2 ^ k i : ℕ) ∧ ((2 ^ k i : ℕ) : ℝ) ≤ Real.log (2 ^ d i))
    (hτ : ∀ᶠ i in atTop, 0 < τ i)
    (hθ_le : ∀ᶠ i in atTop, τ i * b i ≤ 1)
    (hθ_lo : ∀ᶠ i in atTop,
      (Real.log (Real.log (((2 ^ d i : ℕ) : ℝ) + Real.exp (Real.exp 2))))⁻¹ ≤ τ i * b i)
    (hlo : ∀ᶠ i in atTop, ∀ a b',
      c_q * b i / ((2 ^ d i : ℕ) : ℝ) ≤ r i a b')
    (m : ℕ) :
    Tendsto (fun i =>
      (((2 ^ d i : ℕ) : ℝ) ^ m) *
        (interchangeMeasure (2 ^ d i) (physicalInterchangeRate (τ i) (r i)) (r i)
          {perm | ¬ occAdmitted (Nat.two_pow_pos (k i))
            (slotsAt_pos (c := c) (D := 2 ^ d i) (Nat.two_pow_pos (k i)))
            (factoryOccTol d i)
            (interchangeMeanCount (Nat.two_pow_pos (k i))
              (slotsAt_pos (c := c) (D := 2 ^ d i) (Nat.two_pow_pos (k i)))
              (interchangeMeasure (2 ^ d i) (physicalInterchangeRate (τ i) (r i)) (r i)))
            perm}).toReal)
      atTop (𝓝 0) := by
  let c' : ℝ := 1 - Real.exp (-c_q)
  have hc' : 0 < c' := by
    dsimp [c']
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hcq)]
  have hd_real : Tendsto (fun i => ((2 ^ d i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  have hlogD_top : Tendsto (fun i => Real.log ((2 ^ d i : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hd_real
  have hloglogD_top : Tendsto (fun i => Real.log (Real.log ((2 ^ d i : ℕ) : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogD_top
  have hlogK : ∀ᶠ i in atTop,
      Real.log ((Fintype.card (Fin (2 ^ k i) × Fin (slotsAt c (2 ^ d i) (2 ^ k i))) : ℕ) : ℝ) ≤
        Real.log ((2 ^ d i : ℕ) : ℝ) * (3 / 16) := by
    have h128 : ∀ᶠ i in atTop,
        128 * Real.log (Real.log ((2 ^ d i : ℕ) : ℝ)) ≤ Real.log ((2 ^ d i : ℕ) : ℝ) := by
      have hsq : ∀ᶠ i in atTop, (256 : ℝ) ≤ Real.sqrt (Real.log ((2 ^ d i : ℕ) : ℝ)) :=
        (Real.tendsto_sqrt_atTop.comp hlogD_top).eventually (eventually_ge_atTop 256)
      filter_upwards [hsq, hlogD_top.eventually (eventually_gt_atTop 0)] with i h256 hpos
      have hs : 0 < Real.sqrt (Real.log ((2 ^ d i : ℕ) : ℝ)) := Real.sqrt_pos.mpr hpos
      have hl : Real.log (Real.log ((2 ^ d i : ℕ) : ℝ)) ≤
          2 * Real.sqrt (Real.log ((2 ^ d i : ℕ) : ℝ)) := by
        have h2 : Real.log (Real.log ((2 ^ d i : ℕ) : ℝ)) =
            2 * Real.log (Real.sqrt (Real.log ((2 ^ d i : ℕ) : ℝ))) := by
          calc Real.log (Real.log ((2 ^ d i : ℕ) : ℝ))
              = Real.log ((Real.sqrt (Real.log ((2 ^ d i : ℕ) : ℝ))) ^ 2) := by
                  rw [Real.sq_sqrt hpos.le]
            _ = 2 * Real.log (Real.sqrt (Real.log ((2 ^ d i : ℕ) : ℝ))) := Real.log_pow _ 2
        linarith [Real.log_le_sub_one_of_pos hs]
      have hsqeq : Real.sqrt (Real.log ((2 ^ d i : ℕ) : ℝ)) *
          Real.sqrt (Real.log ((2 ^ d i : ℕ) : ℝ)) = Real.log ((2 ^ d i : ℕ) : ℝ) :=
        Real.mul_self_sqrt hpos.le
      nlinarith
    filter_upwards [hk, hd_real.eventually (eventually_gt_atTop 1),
      hloglogD_top.eventually (eventually_ge_atTop (max 1 (96 * c))),
      h128, hlogD_top.eventually (eventually_ge_atTop 32)] with i hki hd1 hll h128i h32
    have hcard : ((Fintype.card (Fin (2 ^ k i) × Fin (slotsAt c (2 ^ d i) (2 ^ k i))) : ℕ) : ℝ) =
        ((2 ^ k i : ℕ) : ℝ) * Joint.head c ((2 ^ d i : ℕ) : ℝ) ((2 ^ k i : ℕ) : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, slotsAt, Joint.head]
      push_cast; rfl
    rw [hcard]
    exact log_cell_count_tight hc hd1 hki.1 (by simpa using hki.2)
      ((le_max_left _ _).trans hll) ((le_max_right _ _).trans hll) h128i h32
  have hdvd := dyadic_stages_dvd hc hd hk
  have hD_big : ∀ᶠ i in atTop, Real.exp 16 ≤ ((2 ^ d i : ℕ) : ℝ) :=
    hd_real.eventually (eventually_ge_atTop (Real.exp 16))
  have hD_poly : ∀ᶠ i in atTop,
      ((64 / c') * ((m : ℝ) + 2)) ^ 4 ≤ ((2 ^ d i : ℕ) : ℝ) :=
    hd_real.eventually (eventually_ge_atTop _)
  -- Eventually `D^m * Pr(O_D^c) ≤ 2 * D^{-1}` (using `log log(D + e^{e^2}) ≤ D^{1/4}` and `K ≤ D^{3/16}`,
  -- so exponent `c' D^{3/4} θ / (4 K) ≥ (c' / 4) D^{5/16} ≥ (m + 2) log D`!)
  have hev : ∀ᶠ i in atTop,
      (((2 ^ d i : ℕ) : ℝ) ^ m) *
        (interchangeMeasure (2 ^ d i) (physicalInterchangeRate (τ i) (r i)) (r i)
          {perm | ¬ occAdmitted (Nat.two_pow_pos (k i))
            (slotsAt_pos (c := c) (D := 2 ^ d i) (Nat.two_pow_pos (k i)))
            (factoryOccTol d i)
            (interchangeMeanCount (Nat.two_pow_pos (k i))
              (slotsAt_pos (c := c) (D := 2 ^ d i) (Nat.two_pow_pos (k i)))
              (interchangeMeasure (2 ^ d i) (physicalInterchangeRate (τ i) (r i)) (r i)))
            perm}).toReal ≤
        2 / ((2 ^ d i : ℕ) : ℝ) := by
    filter_upwards [hlogK, hdvd, hD_big, hD_poly, hτ, hθ_le, hθ_lo, hlo] with
      i hK_log hdvd_i hD16 hDpoly hτi hθ_le_i hθ_lo_i hlo_i
    set D : ℝ := ((2 ^ d i : ℕ) : ℝ)
    set J₀ : ℕ := 2 ^ k i
    set J : ℕ := slotsAt c (2 ^ d i) (2 ^ k i)
    set K : ℝ := ((Fintype.card (Fin J₀ × Fin J) : ℕ) : ℝ)
    have hDpos : (0 : ℝ) < D := by
      have : (0 : ℝ) < Real.exp 16 := Real.exp_pos 16; linarith
    have hD1 : (1 : ℝ) < D := by
      have : (1 : ℝ) < Real.exp 16 := by rw [Real.one_lt_exp_iff]; norm_num
      linarith
    have hlogD_pos : 0 < Real.log D := Real.log_pos hD1
    have hlogD_ge16 : 16 ≤ Real.log D := by
      rw [← Real.log_exp 16]
      exact Real.log_le_log (Real.exp_pos 16) hD16
    have hK_pos : 0 < K := by
      have hJ₀p : 0 < J₀ := Nat.two_pow_pos (k i)
      have hJp : 0 < J := slotsAt_pos (c := c) (D := 2 ^ d i) (Nat.two_pow_pos (k i))
      simp only [K, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      positivity
    have hK_le : K ≤ D ^ (3 / 16 : ℝ) := by
      have h1 : Real.log K ≤ Real.log (D ^ (3 / 16 : ℝ)) := by
        rw [Real.log_rpow hDpos]
        linarith [hK_log]
      exact (Real.log_le_log_iff hK_pos (Real.rpow_pos_of_pos hDpos _)).mp h1
    have hK_le_D : K ≤ D := by
      refine hK_le.trans ?_
      simpa using Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num : (3 / 16 : ℝ) ≤ 1)
    have hee2_le : Real.exp (Real.exp 2) ≤ D := by
      have he2 : Real.exp 2 ≤ 16 := by
        have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      exact (Real.exp_le_exp.mpr he2).trans hD16
    have hlog_D_ee2 : Real.log (D + Real.exp (Real.exp 2)) ≤ 2 * Real.log D := by
      have h1 : D + Real.exp (Real.exp 2) ≤ D ^ 2 := by
        have h2 : (2 : ℝ) ≤ D := by linarith [Real.add_one_le_exp (16 : ℝ)]
        nlinarith
      calc Real.log (D + Real.exp (Real.exp 2))
          ≤ Real.log (D ^ 2) := Real.log_le_log (by positivity) h1
        _ = 2 * Real.log D := by rw [Real.log_pow]; norm_num
    have hlog2_pos : 0 < Real.log (Real.log (D + Real.exp (Real.exp 2))) := by
      have h1 : Real.exp 1 < D + Real.exp (Real.exp 2) := by
        have : Real.exp 1 < Real.exp 16 := Real.exp_lt_exp.mpr (by norm_num)
        linarith [Real.exp_pos (Real.exp 2)]
      have h2 : 1 < Real.log (D + Real.exp (Real.exp 2)) := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) h1
      exact Real.log_pos h2
    have hθ_pos : 0 < τ i * b i := lt_of_lt_of_le (inv_pos.mpr hlog2_pos) hθ_lo_i
    have hbi_eq : b i = (τ i * b i) / τ i := by field_simp [hτi.ne']
    have hlo' : ∀ a b', c_q * ((τ i * b i) / τ i) / ((2 ^ d i : ℕ) : ℝ) ≤ r i a b' := fun a b' => by
      rw [← hbi_eq]; exact hlo_i a b'
    let mStar : ℝ := c' * D * (τ i * b i) / ((J₀ : ℝ) * (J : ℝ))
    have hmStar_pos : 0 < mStar := by
      dsimp [mStar]
      have hJ₀p : (0 : ℝ) < J₀ := Nat.cast_pos.mpr (Nat.two_pow_pos (k i))
      have hJp : (0 : ℝ) < J :=
        Nat.cast_pos.mpr (slotsAt_pos (c := c) (D := 2 ^ d i) (Nat.two_pow_pos (k i)))
      positivity
    have hmean_lo := fun u => interchangeMeanCount_ge_floor (Nat.two_pow_pos (d i))
      (Nat.two_pow_pos (k i)) (slotsAt_pos (c := c) (D := 2 ^ d i) (Nat.two_pow_pos (k i)))
      hdvd_i.2.1 hdvd_i.2.2.1 (hsym i) (hr i) hcq hθ_pos hθ_le_i hτi hlo' u
    have hε0 : 0 ≤ factoryOccTol d i := factoryOccTol_nonneg d i
    have hε1 : factoryOccTol d i ≤ 1 := by
      unfold factoryOccTol
      exact Real.rpow_le_one_of_one_le_of_nonpos hD1.le (by norm_num)
    have hprob := occAdmitted_compl_prob_le (Nat.two_pow_pos (d i))
      (Nat.two_pow_pos (k i)) (slotsAt_pos (c := c) (D := 2 ^ d i) (Nat.two_pow_pos (k i)))
      hdvd_i.2.1 hdvd_i.2.2.1
      (hsym i) (hr i) hτi.le hε0 hε1 hmStar_pos hmean_lo
    -- Bound the exponent: `factoryOccTol^2 * mStar / 4 ≥ (m + 2) * log D`
    have hK_eq : K = (J₀ : ℝ) * (J : ℝ) := by
      simp [K, Fintype.card_prod, Fintype.card_fin]
    have hloglog_le : Real.log (Real.log (D + Real.exp (Real.exp 2))) ≤ D ^ (1 / 4 : ℝ) := by
      have h1 : Real.log (Real.log (D + Real.exp (Real.exp 2))) ≤ Real.log (2 * Real.log D) :=
        Real.log_le_log (by
          have : 1 < Real.log (D + Real.exp (Real.exp 2)) := by
            rw [← Real.log_exp 1]
            exact Real.log_lt_log (Real.exp_pos 1) (by
              have : Real.exp 1 < Real.exp 16 := Real.exp_lt_exp.mpr (by norm_num)
              linarith [Real.exp_pos (Real.exp 2)])
          linarith) hlog_D_ee2
      have h2 : Real.log (2 * Real.log D) ≤ 2 * Real.log D := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * Real.log D)]
      -- Also `2 * log D ≤ 16 * (log D / 8) ≤ 16 * D^{1/8}` — even simpler:
      -- `log (2 * log D) = log 2 + log (log D) ≤ log D` and `log D = 4 * log (D^{1/4}) ≤ 4 * (D^{1/4} - 1)`?
      -- Wait: `log (2 * log D) ≤ (2 * log D)^{1/2}` or simply `log (2 * log D) ≤ (log D) / 1`?
      -- Even simpler: `log (2 * log D) = 4 * log ((2 * log D)^{1/4})`, or just use `Real.log_le_rpow_div`!
      -- Let's use `log x ≤ x - 1` twice: `log (2 * log D) ≤ 2 * log D`? Wait `2 * log D` could exceed `D^{1/4}`?
      -- NO! For `y = D^{1/4} ≥ e^4 > 54`: `2 * log D = 8 * log y ≤ 8 * (y^{1/2} * 2)`? No, `log(2 log D) ≤ 2 * log(log D)`:
      -- Actually `log (D + e^{e^2}) ≤ 2 log D`, and for `u = 2 log D ≥ 32`:
      -- `log u ≤ u / 4`? Even better: `log D = 8 * log (D^{1/8}) ≤ 8 * D^{1/8}` so `2 * log D ≤ 16 * D^{1/8}`
      -- and `log (16 * D^{1/8}) = log 16 + (1/8) log D ≤ 4 + (1/8) * 4 * D^{1/4}` — wait, even simpler:
      -- `u = D^{1/4} ≥ e^4 > 16`, so `log (2 * log D) = log (8 * log u)`.
      -- Since `log u ≤ u - 1 < u`, `8 * log u ≤ 8 * u`, and `log (8 * u) = log 8 + log u ≤ 3 + (u - 1)`? Still `u + 2`!
      -- Instead use `8 * log u ≤ u^2 / ...` NO: `log (8 * log u) ≤ (8 * log u) / 8`?
      -- YES! For ANY `v > 0`, `log v ≤ v / 8 + log 8 - 1`? Better: `log x ≤ x - 1` at `x = v / e^2` gives `log v ≤ v / e^2 + 1`!
      -- Apply at `v = 8 * log u`: `log (8 * log u) ≤ (8 / e^2) * log u + 1`. Since `e^2 > 7`, `8 / e^2 < 2`,
      -- and `2 * log u + 1 = 2 * log (D^{1/4}) + 1 ≤ 2 * (u / 4 + ...)`?
      -- Just apply `log y ≤ y - 1` to `y = u / 16`: `log u = log 16 + log (u / 16) ≤ log 16 + u / 16 - 1 ≤ 3 + u / 16`!
      -- Wait: `log 16 ≤ 3` because `16 < 20 < e^3`!
      -- Check: `log (2 * log D) ≤ (2 * log D) / 8 + 2` (from `log (x/8) ≤ x/8 - 1` and `log 8 ≤ 3`):
      -- Even simpler: `log (2 * log D) ≤ D^{1/4}` directly from `2 * log D ≤ exp (D^{1/4})`!!
      -- Look how TRIVIAL `2 * log D ≤ exp (D^{1/4})` is!!
      -- Since `D^{1/4} ≥ e^4 ≥ 16`: `exp (D^{1/4}) ≥ (D^{1/4})^2 / 2 = D^{1/2} / 2`,
      -- wait `exp x ≥ 1 + x + x^2 / 2` for `x ≥ 0`!
      -- At `x = D^{1/4} ≥ 16`: `exp x ≥ x^2 / 2 = D^{1/2} / 2 ≥ 8 * D^{1/4} ≥ 8 * log D ≥ 2 * log D`!!
      -- OH!! THAT IS 4 LINES!!
      have hu_ge : (16 : ℝ) ≤ D ^ (1 / 4 : ℝ) := by
        calc (16 : ℝ) ≤ Real.exp 4 := by
              have h1 : (1 : ℝ) + 4 + 4 ^ 2 / 2 + 4 ^ 3 / 6 ≤ Real.exp 4 := by
                have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 4
                simp [Finset.sum_range_succ, Nat.factorial] at this
                linarith
              linarith
          _ = (Real.exp 16) ^ (1 / 4 : ℝ) := by
              rw [← Real.exp_mul]; norm_num
          _ ≤ D ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (Real.exp_pos 16).le hD16 (by norm_num)
      have hlog_le_rpow : 2 * Real.log D ≤ Real.exp (D ^ (1 / 4 : ℝ)) := by
        have h1 : Real.log D = 4 * Real.log (D ^ (1 / 4 : ℝ)) := by
          rw [Real.log_rpow hDpos]; ring
        have h2 : Real.log (D ^ (1 / 4 : ℝ)) ≤ D ^ (1 / 4 : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hDpos (1 / 4 : ℝ))]
        have h3 : (D ^ (1 / 4 : ℝ)) ^ 2 / 2 ≤ Real.exp (D ^ (1 / 4 : ℝ)) := by
          have := Real.sum_le_exp_of_nonneg (Real.rpow_nonneg hDpos.le (1 / 4 : ℝ)) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          nlinarith [Real.rpow_nonneg hDpos.le (1 / 4 : ℝ)]
        nlinarith
      calc Real.log (Real.log (D + Real.exp (Real.exp 2)))
          ≤ Real.log (2 * Real.log D) := h1
        _ ≤ Real.log (Real.exp (D ^ (1 / 4 : ℝ))) :=
            Real.log_le_log (by positivity) hlog_le_rpow
        _ = D ^ (1 / 4 : ℝ) := Real.log_exp _
    have hexp_ge : ((m : ℝ) + 2) * Real.log D ≤ (factoryOccTol d i) ^ 2 * mStar / 4 := by
      have hf2 : (factoryOccTol d i) ^ 2 = D ^ (-(1 / 4 : ℝ)) := by
        unfold factoryOccTol
        rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]
        norm_num
      have hprod : D ^ (-(1 / 4 : ℝ)) * D = D ^ (3 / 4 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one D]
        rw [← Real.rpow_add hDpos]
        norm_num
      have hK_inv : D ^ (-(3 / 16 : ℝ)) ≤ K⁻¹ := by
        rw [Real.rpow_neg hDpos.le]
        exact inv_anti₀ hK_pos hK_le
      have hθ_ge : D ^ (-(1 / 4 : ℝ)) ≤ τ i * b i := by
        refine le_trans ?_ hθ_lo_i
        rw [Real.rpow_neg hDpos.le]
        exact inv_anti₀ hlog2_pos hloglog_le
      have hterm1 : (c' / 4) * D ^ (5 / 16 : ℝ) ≤ (factoryOccTol d i) ^ 2 * mStar / 4 := by
        have hrew : (factoryOccTol d i) ^ 2 * mStar / 4 =
            (c' / 4) * (D ^ (3 / 4 : ℝ) * (τ i * b i) * K⁻¹) := by
          dsimp [mStar]; rw [hf2, ← hK_eq]
          calc D ^ (-(1 / 4 : ℝ)) * (c' * D * (τ i * b i) / K) / 4
              = (c' / 4) * ((D ^ (-(1 / 4 : ℝ)) * D) * (τ i * b i) * K⁻¹) := by ring
            _ = (c' / 4) * (D ^ (3 / 4 : ℝ) * (τ i * b i) * K⁻¹) := by rw [hprod]
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc D ^ (5 / 16 : ℝ)
            = D ^ (3 / 4 : ℝ) * D ^ (-(1 / 4 : ℝ)) * D ^ (-(3 / 16 : ℝ)) := by
                rw [← Real.rpow_add hDpos, ← Real.rpow_add hDpos]; norm_num
          _ ≤ D ^ (3 / 4 : ℝ) * (τ i * b i) * K⁻¹ := by
                have h1 := mul_le_mul_of_nonneg_left hθ_ge (Real.rpow_nonneg hDpos.le (3 / 4 : ℝ))
                exact mul_le_mul h1 hK_inv (Real.rpow_nonneg hDpos.le _)
                  (mul_nonneg (Real.rpow_nonneg hDpos.le _) hθ_pos.le)
      have hlog_le_16 : Real.log D ≤ 16 * D ^ (1 / 16 : ℝ) := by
        have h1 : Real.log D = 16 * Real.log (D ^ (1 / 16 : ℝ)) := by
          rw [Real.log_rpow hDpos]; ring
        have h2 : Real.log (D ^ (1 / 16 : ℝ)) ≤ D ^ (1 / 16 : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hDpos (1 / 16 : ℝ))]
        linarith
      have hD14 : (64 / c') * ((m : ℝ) + 2) ≤ D ^ (1 / 4 : ℝ) := by
        have hpos' : 0 ≤ (64 / c') * ((m : ℝ) + 2) := by positivity
        calc (64 / c') * ((m : ℝ) + 2)
            = (((64 / c') * ((m : ℝ) + 2)) ^ 4) ^ (1 / 4 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hpos']; norm_num
          _ ≤ D ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hDpoly (by norm_num)
      have hterm2 : ((m : ℝ) + 2) * Real.log D ≤ (c' / 4) * D ^ (5 / 16 : ℝ) := by
        have h516 : D ^ (5 / 16 : ℝ) = D ^ (1 / 4 : ℝ) * D ^ (1 / 16 : ℝ) := by
          rw [← Real.rpow_add hDpos]; norm_num
        have hcoeff : 16 * ((m : ℝ) + 2) ≤ (c' / 4) * D ^ (1 / 4 : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hD14 (by positivity : 0 ≤ c' / 4)
          have h2 : (c' / 4) * ((64 / c') * ((m : ℝ) + 2)) = 16 * ((m : ℝ) + 2) := by
            field_simp [hc'.ne']; ring
          linarith
        calc ((m : ℝ) + 2) * Real.log D
            ≤ ((m : ℝ) + 2) * (16 * D ^ (1 / 16 : ℝ)) :=
                mul_le_mul_of_nonneg_left hlog_le_16 (by positivity)
          _ = (16 * ((m : ℝ) + 2)) * D ^ (1 / 16 : ℝ) := by ring
          _ ≤ ((c' / 4) * D ^ (1 / 4 : ℝ)) * D ^ (1 / 16 : ℝ) :=
                mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hDpos.le _)
          _ = (c' / 4) * D ^ (5 / 16 : ℝ) := by rw [h516]; ring
      exact hterm2.trans hterm1
    have hexp_bound : Real.exp (-((factoryOccTol d i) ^ 2 * mStar / 4)) ≤ D ^ (-((m : ℝ) + 2)) := by
      calc Real.exp (-((factoryOccTol d i) ^ 2 * mStar / 4))
          ≤ Real.exp (-(((m : ℝ) + 2) * Real.log D)) := Real.exp_le_exp.mpr (by linarith)
        _ = D ^ (-((m : ℝ) + 2)) := by
            rw [Real.rpow_def_of_pos hDpos]; congr 1; ring
    have hmul : D ^ m * (2 * K * Real.exp (-((factoryOccTol d i) ^ 2 * mStar / 4))) ≤ 2 / D := by
      calc D ^ m * (2 * K * Real.exp (-((factoryOccTol d i) ^ 2 * mStar / 4)))
          ≤ D ^ m * (2 * D * D ^ (-((m : ℝ) + 2))) := by
              gcongr
        _ = 2 / D := by
              rw [← Real.rpow_natCast D m]
              have h1 : D ^ (m : ℝ) * (2 * D * D ^ (-((m : ℝ) + 2))) =
                  2 * (D ^ (m : ℝ) * D ^ (1 : ℝ) * D ^ (-((m : ℝ) + 2))) := by
                rw [Real.rpow_one]; ring
              rw [h1, ← Real.rpow_add hDpos, ← Real.rpow_add hDpos]
              have h2 : (m : ℝ) + 1 + -((m : ℝ) + 2) = (-1 : ℝ) := by ring
              rw [h2, Real.rpow_neg_one, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hprob (pow_nonneg hDpos.le m)).trans hmul
  refine squeeze_zero' (Eventually.of_forall fun i =>
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) m) ENNReal.toReal_nonneg) hev ?_
  have hinv : Tendsto (fun i => (2 : ℝ) * (((2 ^ d i : ℕ) : ℝ))⁻¹) atTop (𝓝 (2 * 0)) :=
    (tendsto_inv_atTop_zero.comp hd_real).const_mul 2
  simpa [div_eq_mul_inv] using hinv

end OccupancyConcentration

end SixBirdsBH.Replica.Gravitational.WallFactory
