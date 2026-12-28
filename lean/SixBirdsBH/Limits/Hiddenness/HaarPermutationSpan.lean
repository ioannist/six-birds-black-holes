import SixBirdsBH.Limits.Hiddenness.HaarFreshLabel

/-!
# Complex Copy-Permutation Commutant Span and Actual `frameHaar` Bridge (A3.3a Module 3)

Completes A3.3a by proving, for arbitrary finite `I` with `k ≤ Fintype.card I` (without any
imported commutant dimension, Schur–Weyl theorem, or fixed numeric ambient dimension):
1. Copy-permutation matrices `(copyPermMatrix σ)_{i, j} = 1_{i = j ∘ σ⁻¹}` satisfy
   `copyPermMatrix σ * copyPermMatrix π = copyPermMatrix (σ * π)`,
   `(copyPermMatrix σ)ᴴ = copyPermMatrix σ⁻¹`, and `CommutesTensorPower k (copyPermMatrix σ)`.
2. Every `M : CMatrix (Fin k → I) (Fin k → I)` with `CommutesTensorPower k M` has a UNIQUE
   expansion `M = ∑ σ : Equiv.Perm (Fin k), c σ • copyPermMatrix σ` via reverse induction on
   `k - (Finset.univ.image i).card` using `fresh_label_splitting`.
3. **Actual `frameHaar` bridge:** translates `v ∈ haarInvariant (W := W) k` into
   `CommutesTensorPower k (HS.toMatrix v)` in complex matrix space (never placing non-Hermitian
   copy-permutation matrices inside `HS.HermitianSpace`), exporting the exact complex
   copy-permutation expansion of `HS.toMatrix (haarAverage (W := W) k v)` for arbitrary
   `k ≤ Fintype.card (Basis W)`, together with the explicit `k = 2` and `k = 4` (including
   `densityPower4s 1 ρ`) specializations consumed by A3.3b.
-/

noncomputable section

namespace SixBirdsBH.Limits.Hiddenness.HaarCommutant

open Matrix SixBirdsQGGR SixBirdsBH.Evaporation
open SixBirdsBH.Limits.Hiddenness.NativeGapMomentReturn
open scoped Matrix BigOperators

section CopyPermutations

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Copy-permutation matrix `(P_σ)_{i, j} = 1_{i = j ∘ σ⁻¹}` acting on `Fin k → I`.
Strictly distinct from basis-label permutations `π : Equiv.Perm I`. -/
def copyPermMatrix {k : ℕ} (σ : Equiv.Perm (Fin k)) : CMatrix (Fin k → I) (Fin k → I) :=
  fun i j => if i = j ∘ σ.symm then 1 else 0

omit [Fintype I] in
theorem copyPermMatrix_one (k : ℕ) :
    copyPermMatrix (I := I) (1 : Equiv.Perm (Fin k)) = 1 := by
  ext i j
  simp [copyPermMatrix, Matrix.one_apply]

theorem copyPermMatrix_mul {k : ℕ} (σ π : Equiv.Perm (Fin k)) :
    copyPermMatrix (I := I) σ * copyPermMatrix π = copyPermMatrix (σ * π) := by
  ext i j
  simp only [Matrix.mul_apply, copyPermMatrix]
  have hcond : ∀ r : Fin k → I, (i = r ∘ σ.symm) ↔ r = i ∘ σ := fun r => by
    constructor
    · intro h; ext a; have := congrFun h (σ a); simpa using this.symm
    · intro h; ext a; rw [h]; simp
  simp_rw [hcond, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte]
  have hiff : (i ∘ σ = j ∘ π.symm) ↔ i = j ∘ (σ * π).symm := by
    constructor
    · intro h; ext a; have := congrFun h (σ.symm a); simpa [Equiv.Perm.mul_apply] using this
    · intro h; ext a; rw [h]
      have hsym : (σ * π).symm (σ a) = π.symm a := by
        apply (σ * π).injective
        simp [Equiv.Perm.mul_apply]
      simp [hsym]
  by_cases h : i ∘ σ = j ∘ π.symm
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

omit [Fintype I] in
theorem copyPermMatrix_conjTranspose {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (copyPermMatrix (I := I) σ)ᴴ = copyPermMatrix σ⁻¹ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, copyPermMatrix]
  have hiff : (j = i ∘ σ.symm) ↔ i = j ∘ σ⁻¹.symm := by
    constructor
    · intro h; ext a; rw [h]; simp [Equiv.Perm.inv_def]
    · intro h; ext a; rw [h]; simp [Equiv.Perm.inv_def]
  by_cases h : j = i ∘ σ.symm
  · rw [if_pos h, if_pos (hiff.mp h)]; simp
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]; simp

theorem copyPermMatrix_commutesTensorPower {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    CommutesTensorPower (I := I) k (copyPermMatrix σ) := fun U => by
  ext i j
  simp only [Matrix.mul_apply, copyPermMatrix]
  have hlhs : (∑ r : Fin k → I, tensorPower k U.val i r * (if r = j ∘ σ.symm then 1 else 0)) =
      tensorPower k U.val i (j ∘ σ.symm) := by
    simp [Finset.sum_ite_eq']
  have hcond : ∀ r : Fin k → I, (i = r ∘ σ.symm) ↔ r = i ∘ σ := fun r => by
    constructor
    · intro h; ext a; have := congrFun h (σ a); simpa using this.symm
    · intro h; ext a; rw [h]; simp
  have hrhs : (∑ r : Fin k → I, (if i = r ∘ σ.symm then (1 : ℂ) else 0) * tensorPower k U.val r j) =
      tensorPower k U.val (i ∘ σ) j := by
    simp_rw [hcond]
    simp [Finset.sum_ite_eq']
  rw [hlhs, hrhs]
  unfold tensorPower
  simpa [Function.comp_apply] using
    (Equiv.prod_comp σ (fun a : Fin k => U.val (i a) (j (σ.symm a)))).symm

/-! ### Section 2: Injective-Tuple Extensions and Basis Relabelling Reduction -/

/-- Any two injective `k`-tuples in a finite type `I` are related by a basis permutation `π ∈ Perm I`. -/
theorem exists_basisPerm_of_injective {k : ℕ} {u j : Fin k → I}
    (hu : Function.Injective u) (hj : Function.Injective j) :
    ∃ π : Equiv.Perm I, π ∘ u = j := by
  let Su : Finset I := Finset.univ.image u
  let Sj : Finset I := Finset.univ.image j
  have hcard_u : Su.card = k := by
    simpa [Su] using Finset.card_image_of_injective Finset.univ hu
  have hcard_j : Sj.card = k := by
    simpa [Sj] using Finset.card_image_of_injective Finset.univ hj
  let eu : Fin k ≃ {x : I // x ∈ Su} :=
    Equiv.ofBijective (fun a => ⟨u a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩)
      ⟨fun a b h => hu (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨a, rfl⟩⟩
  let ej : Fin k ≃ {y : I // y ∈ Sj} :=
    Equiv.ofBijective (fun a => ⟨j a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩)
      ⟨fun a b h => hj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨a, rfl⟩⟩
  let ein : {x : I // x ∈ Su} ≃ {y : I // y ∈ Sj} := eu.symm.trans ej
  have hcard_compl : Fintype.card {x : I // ¬ x ∈ Su} = Fintype.card {y : I // ¬ y ∈ Sj} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_coe, hcard_u, hcard_j]
  let eout : {x : I // ¬ x ∈ Su} ≃ {y : I // ¬ y ∈ Sj} := Fintype.equivOfCardEq hcard_compl
  let π : Equiv.Perm I :=
    (Equiv.sumCompl (· ∈ Su)).symm.trans ((Equiv.sumCongr ein eout).trans (Equiv.sumCompl (· ∈ Sj)))
  refine ⟨π, funext fun a => ?_⟩
  have hmem : u a ∈ Su := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
  have hsym : (Equiv.sumCompl (· ∈ Su)).symm (u a) = Sum.inl ⟨u a, hmem⟩ := by
    apply (Equiv.sumCompl (· ∈ Su)).injective
    simp
  have heu_sym : eu.symm ⟨u a, hmem⟩ = a := by
    apply eu.injective
    simp [eu]
  simp only [Function.comp_apply, π, Equiv.trans_apply, hsym, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.sumCompl_apply_inl, ein, heu_sym, ej, Equiv.ofBijective_apply]

omit [Fintype I] in
/-- A tuple balanced with an injective tuple `i` is itself injective and equals `i` up to
a unique copy permutation `σ : Equiv.Perm (Fin k)`. -/
theorem balanced_injective_exists_perm {k : ℕ} {i j : Fin k → I}
    (hbal : Balanced i j) (hi : Function.Injective i) :
    Function.Injective j ∧ ∃ σ : Equiv.Perm (Fin k), i = j ∘ σ.symm := by
  have hmi : ∀ a : Fin k, tupleMult i (i a) = 1 := fun a => by
    unfold tupleMult
    have hfilt : Finset.univ.filter (fun x : Fin k => i x = i a) = {a} := by
      ext x; simp [hi.eq_iff]
    rw [hfilt, Finset.card_singleton]
  have hmj : ∀ a : Fin k, (Finset.univ.filter (fun x : Fin k => j x = i a)).card = 1 :=
    fun a => (hbal (i a)).symm.trans (hmi a)
  have hex : ∀ a : Fin k, ∃ b : Fin k, j b = i a := fun a => by
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (hmj a)
    have hmem : b ∈ Finset.univ.filter (fun x : Fin k => j x = i a) := by rw [hb]; simp
    exact ⟨b, (Finset.mem_filter.mp hmem).2⟩
  choose τ hτ using hex
  have hτ_inj : Function.Injective τ := fun a b hab =>
    hi (by rw [← hτ a, ← hτ b, hab])
  have hτ_bij : Function.Bijective τ := Finite.injective_iff_bijective.mp hτ_inj
  let σ : Equiv.Perm (Fin k) := (Equiv.ofBijective τ hτ_bij).symm
  have hrel : i = j ∘ σ.symm := funext fun a => by
    simp only [Function.comp_apply, σ, Equiv.symm_symm, Equiv.ofBijective_apply]
    exact (hτ a).symm
  have hj_inj : Function.Injective j := by
    intro a b hab
    have h1 : i (σ a) = i (σ b) := by rw [hrel]; simpa using hab
    exact σ.injective (hi h1)
  exact ⟨hj_inj, σ, hrel⟩

omit [Fintype I] in
/-- On an injective reference tuple `u`, the copy-permutation matrix entry `(P_π)_{u ∘ σ⁻¹, u}`
is the Kronecker delta `1_{π = σ}`. -/
theorem copyPermMatrix_injective_eval {k : ℕ} {u : Fin k → I} (hu : Function.Injective u)
    (σ π : Equiv.Perm (Fin k)) :
    copyPermMatrix π (u ∘ σ.symm) u = if π = σ then 1 else 0 := by
  unfold copyPermMatrix
  have hiff : (u ∘ σ.symm = u ∘ π.symm) ↔ π = σ := by
    constructor
    · intro h
      ext a
      have h1 : σ.symm a = π.symm a := hu (congrFun h a)
      have hsym : σ.symm = π.symm := Equiv.ext fun x => hu (congrFun h x)
      exact (Equiv.symm_bijective.injective hsym).symm ▸ rfl
    · intro h; rw [h]
  by_cases h : π = σ
  · rw [if_pos h, if_pos (hiff.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]

/-! ### Section 3: Reverse Induction on Distinct Label Count & Complex Commutant Span -/

omit [Fintype I] in
/-- If `i : Fin k → I` has a repeated label `p` (`2 ≤ tupleMult i p`) and `q` is fresh
(`q ∉ Finset.univ.image i`), then replacing any single occurrence `ℓ` of `p` by `q` strictly
increases the number of distinct labels in `i` by `1`. -/
theorem card_image_update_fresh {k : ℕ} {i : Fin k → I} {p q : I}
    (hm : 2 ≤ tupleMult i p) (hq : q ∉ Finset.univ.image i) {ℓ : Fin k} (hℓ : i ℓ = p) :
    (Finset.univ.image (Function.update i ℓ q)).card = (Finset.univ.image i).card + 1 := by
  have hother : ∃ ℓ' : Fin k, ℓ' ≠ ℓ ∧ i ℓ' = p := by
    have hgt : 1 < (Finset.univ.filter (fun a : Fin k => i a = p)).card := by
      unfold tupleMult at hm; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    by_cases haℓ : a = ℓ
    · exact ⟨b, fun h => hab (haℓ.trans h.symm), (Finset.mem_filter.mp hb).2⟩
    · exact ⟨a, haℓ, (Finset.mem_filter.mp ha).2⟩
  obtain ⟨ℓ', hℓ'ne, hℓ'p⟩ := hother
  have himg : Finset.univ.image (Function.update i ℓ q) = insert q (Finset.univ.image i) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨a, rfl⟩
      by_cases haℓ : a = ℓ
      · subst haℓ; left; simp
      · right; exact ⟨a, (Function.update_of_ne haℓ q i).symm⟩
    · rintro (hqx | ⟨a, rfl⟩)
      · exact ⟨ℓ, by rw [Function.update_self, hqx]⟩
      · by_cases haℓ : a = ℓ
        · subst haℓ; exact ⟨ℓ', by rw [Function.update_of_ne hℓ'ne, hℓ'p, hℓ]⟩
        · exact ⟨a, Function.update_of_ne haℓ q i⟩
  rw [himg, Finset.card_insert_of_notMem hq]

/-- Any matrix commuting with all `k`-copy unitary tensor powers that vanishes on every
injective balanced pair vanishes identically when `k ≤ Fintype.card I`. -/
theorem commutesTensorPower_eq_zero_of_vanishes_on_injective {k : ℕ} (hk : k ≤ Fintype.card I)
    {A : CMatrix (Fin k → I) (Fin k → I)} (hA : CommutesTensorPower k A)
    (hinj : ∀ i j : Fin k → I, Function.Injective i → Balanced i j → A i j = 0) :
    A = 0 := by
  have hmain : ∀ d : ℕ, ∀ i j : Fin k → I, k - (Finset.univ.image i).card = d → A i j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i j hd
      have hcard_le : (Finset.univ.image i).card ≤ k := by
        simpa using Finset.card_image_le (f := i) (s := (Finset.univ : Finset (Fin k)))
      by_cases hbal : Balanced i j
      · by_cases hd0 : d = 0
        · have hcard_eq : (Finset.univ.image i).card = Fintype.card (Fin k) := by
            rw [Fintype.card_fin]; omega
          have hi_inj : Function.Injective i := by
            have h1 : (Finset.univ.image i).card = (Finset.univ : Finset (Fin k)).card := by
              simpa using hcard_eq
            have h2 : Set.InjOn i Set.univ := by simpa using Finset.card_image_iff.mp h1
            exact Set.injOn_univ.mp h2
          exact hinj i j hi_inj hbal
        · have hcard_lt : (Finset.univ.image i).card < k := by omega
          have hnot_inj : ¬ Function.Injective i := fun hi_inj => by
            have := Finset.card_image_of_injective Finset.univ hi_inj
            rw [Finset.card_univ, Fintype.card_fin] at this
            omega
          unfold Function.Injective at hnot_inj
          push_neg at hnot_inj
          obtain ⟨a₁, a₂, heq_a, hne_a⟩ := hnot_inj
          set p : I := i a₁
          have hmp : 2 ≤ tupleMult i p := by
            have hsub : ({a₁, a₂} : Finset (Fin k)) ⊆ Finset.univ.filter (fun a : Fin k => i a = p) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq_a.symm⟩
            have h2 : ({a₁, a₂} : Finset (Fin k)).card = 2 := Finset.card_pair hne_a
            unfold tupleMult
            exact h2 ▸ Finset.card_le_card hsub
          -- Fresh label `q ∉ Finset.univ.image i` exists since `|image i| < k ≤ |I|`
          have hex_q : ∃ q : I, q ∉ Finset.univ.image i := by
            by_contra hall; push_neg at hall
            have huniv : Finset.univ ⊆ Finset.univ.image i := fun x _ => hall x
            have hle := Finset.card_le_card huniv
            rw [Finset.card_univ] at hle
            omega
          obtain ⟨q, hq_not⟩ := hex_q
          have hp_mem : p ∈ Finset.univ.image i := Finset.mem_image.mpr ⟨a₁, Finset.mem_univ _, rfl⟩
          have hpq : p ≠ q := fun h => hq_not (h ▸ hp_mem)
          have hq0 : tupleMult i q = 0 := (tupleMult_eq_zero_iff i q).mpr fun a ha =>
            hq_not (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
          -- Position `b` with `j b = p` exists by balance
          have hjp_pos : 0 < (Finset.univ.filter (fun a : Fin k => j a = p)).card := by
            have : tupleMult j p = tupleMult i p := (hbal p).symm
            unfold tupleMult at this hmp; omega
          obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp hjp_pos
          have hb : j b = p := (Finset.mem_filter.mp hb_mem).2
          rw [fresh_label_splitting hA hbal hpq hq0 hb]
          refine Finset.sum_eq_zero fun ℓ hℓ => ?_
          have hiℓ : i ℓ = p := (Finset.mem_filter.mp hℓ).2
          have hinc := card_image_update_fresh hmp hq_not hiℓ
          have hlt_d : k - (Finset.univ.image (Function.update i ℓ q)).card < d := by omega
          exact ih _ hlt_d (Function.update i ℓ q) (Function.update j b q) rfl
      · exact commutesTensorPower_eq_zero_of_not_balanced hA hbal
  ext i j
  exact hmain (k - (Finset.univ.image i).card) i j rfl

/-- **Main Complex Commutant Span Theorem (arbitrary finite `I`, `k ≤ |I|`):**
Every complex matrix `M` on `Fin k → I` commuting with all `k`-copy unitary tensor powers
has a UNIQUE expansion `M = ∑ σ : Equiv.Perm (Fin k), c σ • copyPermMatrix σ`. -/
theorem commutesTensorPower_eq_sum_copyPerm {k : ℕ} (hk : k ≤ Fintype.card I)
    {M : CMatrix (Fin k → I) (Fin k → I)} (hM : CommutesTensorPower k M) :
    ∃! c : Equiv.Perm (Fin k) → ℂ,
      M = ∑ σ : Equiv.Perm (Fin k), c σ • copyPermMatrix (I := I) σ := by
  have hk' : Fintype.card (Fin k) ≤ Fintype.card I := by simpa using hk
  obtain ⟨uEmb⟩ := Function.Embedding.nonempty_of_card_le hk'
  let u : Fin k → I := uEmb
  have hu : Function.Injective u := uEmb.injective
  let c₀ : Equiv.Perm (Fin k) → ℂ := fun σ => M (u ∘ σ.symm) u
  let A : CMatrix (Fin k → I) (Fin k → I) :=
    M - ∑ σ : Equiv.Perm (Fin k), c₀ σ • copyPermMatrix (I := I) σ
  have hA_comm : CommutesTensorPower k A :=
    commutesTensorPower_sub hM
      (commutesTensorPower_sum Finset.univ _ fun σ _ =>
        commutesTensorPower_smul (c₀ σ) (copyPermMatrix_commutesTensorPower σ))
  have hA_ref : ∀ σ : Equiv.Perm (Fin k), A (u ∘ σ.symm) u = 0 := fun σ => by
    simp only [A, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      copyPermMatrix_injective_eval hu σ]
    simp [c₀, Finset.sum_ite_eq']
  have hA_zero : A = 0 := commutesTensorPower_eq_zero_of_vanishes_on_injective hk hA_comm
    fun i j hi_inj hbal => by
      obtain ⟨hj_inj, σ, hrel⟩ := balanced_injective_exists_perm hbal hi_inj
      obtain ⟨π, hπ⟩ := exists_basisPerm_of_injective hu hj_inj
      have hi_eq : i = π ∘ (u ∘ σ.symm) := by rw [hrel, ← hπ]; rfl
      rw [hi_eq, ← hπ, commutesTensorPower_comp_basisPerm hA_comm π (u ∘ σ.symm) u]
      exact hA_ref σ
  have hM_eq : M = ∑ σ : Equiv.Perm (Fin k), c₀ σ • copyPermMatrix (I := I) σ :=
    sub_eq_zero.mp hA_zero
  refine ⟨c₀, hM_eq, fun c hc => funext fun σ => ?_⟩
  have h1 := congrFun (congrFun hc (u ∘ σ.symm)) u
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    copyPermMatrix_injective_eval hu σ] at h1
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
  exact h1.symm

end CopyPermutations

/-! ### Section 4: Actual `frameHaar` Bridge and `k = 2, 4` Specializations -/

section HaarInvariantBridge

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Any element `v` in the real Hermitian `haarInvariant k` submodule has a complex matrix
`HS.toMatrix v` commuting with all `k`-copy unitary tensor powers (leaving non-Hermitian
copy-permutation matrices strictly in the complex matrix space). -/
theorem haarInvariant_toMatrix_commutesTensorPower {k : ℕ}
    {v : KMomentSpace W k} (hv : v ∈ haarInvariant (W := W) k) :
    CommutesTensorPower k (HS.toMatrix v) := fun U => by
  have hU_iso : IsEncoding U.val := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hfix : HS.toMatrix (kCopyAction k U.val hU_iso v) = HS.toMatrix v :=
    congrArg HS.toMatrix (hv U)
  rw [toMatrix_kCopyAction] at hfix
  have htp_unit : tensorPower k U.valᴴ * tensorPower k U.val = 1 := by
    rw [← tensorPower_mul, hU_iso, tensorPower_one]
  calc tensorPower k U.val * HS.toMatrix v
      = tensorPower k U.val * HS.toMatrix v * 1 := (Matrix.mul_one _).symm
    _ = tensorPower k U.val * HS.toMatrix v * (tensorPower k U.valᴴ * tensorPower k U.val) := by
          rw [htp_unit]
    _ = (tensorPower k U.val * HS.toMatrix v * tensorPower k U.valᴴ) * tensorPower k U.val := by
          simp only [Matrix.mul_assoc]
    _ = HS.toMatrix v * tensorPower k U.val := by rw [hfix]

/-- **Actual `frameHaar` Copy-Permutation Expansion (arbitrary `k ≤ |Basis W|`):**
For any `v : KMomentSpace W k`, `HS.toMatrix (haarAverage (W := W) k v)` lies uniquely in the
complex span of `{copyPermMatrix σ : σ ∈ Equiv.Perm (Fin k)}`. -/
theorem haarAverage_toMatrix_eq_sum_copyPerm {k : ℕ} (hk : k ≤ Fintype.card (Basis W))
    (v : KMomentSpace W k) :
    ∃! c : Equiv.Perm (Fin k) → ℂ,
      HS.toMatrix (haarAverage (W := W) k v) =
        ∑ σ : Equiv.Perm (Fin k), c σ • copyPermMatrix (I := Basis W) σ :=
  commutesTensorPower_eq_sum_copyPerm hk
    (haarInvariant_toMatrix_commutesTensorPower (haarAverage_mem_invariant (W := W) k v))

/-- Explicit `k = 2` Haar-twirl copy-permutation expansion on `Basis W` (`2 ≤ |Basis W|`). -/
theorem haarAverage_two_toMatrix_eq_sum_copyPerm (h2 : 2 ≤ Fintype.card (Basis W))
    (v : KMomentSpace W 2) :
    ∃! c : Equiv.Perm (Fin 2) → ℂ,
      HS.toMatrix (haarAverage (W := W) 2 v) =
        ∑ σ : Equiv.Perm (Fin 2), c σ • copyPermMatrix (I := Basis W) σ :=
  haarAverage_toMatrix_eq_sum_copyPerm h2 v

/-- Explicit `k = 4` Haar-twirl copy-permutation expansion on `Basis W` (`4 ≤ |Basis W|`). -/
theorem haarAverage_four_toMatrix_eq_sum_copyPerm (h4 : 4 ≤ Fintype.card (Basis W))
    (v : KMomentSpace W 4) :
    ∃! c : Equiv.Perm (Fin 4) → ℂ,
      HS.toMatrix (haarAverage (W := W) 4 v) =
        ∑ σ : Equiv.Perm (Fin 4), c σ • copyPermMatrix (I := Basis W) σ :=
  haarAverage_toMatrix_eq_sum_copyPerm h4 v

/-- Adjacent-copy identification of `densityPower4s 1 ρ` with `tensorPower 4 ρ.matrix` via
`tensorPower_eq_pairFactorMatrix`, preserving `pairIndexEquiv` ordering `(0,1)` and `(2,3)`. -/
theorem toMatrix_densityPower4s_one (ρ : Density (Basis W)) :
    HS.toMatrix (densityPower4s 1 ρ) = tensorPower 4 ρ.matrix := by
  rw [tensorPower_eq_pairFactorMatrix 1 ρ.matrix]
  rfl

/-- Exact four-copy density-power Haar twirl specialization directly feeding A3.3b
(`densityPower4s 1 ρ` has `4 * 1 = 4` copies with adjacent-copy `pairIndexEquiv` pairing). -/
theorem haarAverage_densityPower4s_one_toMatrix_eq_sum_copyPerm
    (h4 : 4 ≤ Fintype.card (Basis W)) (ρ : Density (Basis W)) :
    ∃! c : Equiv.Perm (Fin 4) → ℂ,
      HS.toMatrix (haarAverage (W := W) 4 (densityPower4s 1 ρ)) =
        ∑ σ : Equiv.Perm (Fin 4), c σ • copyPermMatrix (I := Basis W) σ :=
  haarAverage_four_toMatrix_eq_sum_copyPerm h4 (densityPower4s 1 ρ)

/-- Exact two-copy density tensor specialization (`tensorPower 2 ρ.matrix`) feeding A3.3b's
first-moment / mean-purity calculation alongside the four-copy specialization. -/
theorem haarAverage_density_two_toMatrix_eq_sum_copyPerm
    (h2 : 2 ≤ Fintype.card (Basis W)) (ρ : Density (Basis W)) :
    let v2 : KMomentSpace W 2 :=
      SixBirdsBH.Limits.NativeMomentRepresentation.ofMatrix (tensorPower 2 ρ.matrix) (by
        rw [tensorPower_conjTranspose, ρ.positive.1.eq])
    ∃! c : Equiv.Perm (Fin 2) → ℂ,
      HS.toMatrix (haarAverage (W := W) 2 v2) =
        ∑ σ : Equiv.Perm (Fin 2), c σ • copyPermMatrix (I := Basis W) σ :=
  haarAverage_two_toMatrix_eq_sum_copyPerm h2 _

end HaarInvariantBridge

end SixBirdsBH.Limits.Hiddenness.HaarCommutant
