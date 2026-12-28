import SixBirdsBH.Limits.Hiddenness.HaarTensorBalance

/-!
# Fresh-Label Two-Label Hadamard Splitting Identity (A3.3a Module 2)

First discriminating checkpoint of A3.3a: for any complex matrix `A` on `Fin k → I`
commuting with all `k`-copy unitary tensor powers, any balanced pair `(i, j)`, any label
`p` occurring in `i` (hence in `j`, at some position `b`), and any fresh label `q ≠ p`
occurring zero times in `i`:
```
  A i j = ∑ ℓ ∈ Finset.univ.filter (fun a => i a = p),
            A (Function.update i ℓ q) (Function.update j b q)
```
Evaluates `(H^{\otimes k} A)_{i, j'} = (A H^{\otimes k})_{i, j'}` directly via support
and multiplicity constraints (avoiding binary replacement enumeration), confirming every
surviving entry avoids the negative `H_{q,q}` sign and carries the identical nonzero factor
`(1 / √2)^m`. Also exports the `3+1`, `2+2`, and `4`-equal discriminating controls at `k = 4`
for arbitrary finite `I`.
-/

noncomputable section

namespace SixBirdsBH.Limits.Hiddenness.HaarCommutant

open Matrix SixBirdsQGGR SixBirdsBH.Limits.Hiddenness.NativeGapMomentReturn
open scoped Matrix BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

/-! ### Section 1: Two-Label Hadamard Unitary -/

/-- Real scalar `1 / √2` in `ℂ`. -/
def invSqrt2C : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem invSqrt2C_ne_zero : invSqrt2C ≠ 0 := by
  unfold invSqrt2C
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')

theorem invSqrt2C_star : star invSqrt2C = invSqrt2C := by
  unfold invSqrt2C; simp

theorem invSqrt2C_mul_self : invSqrt2C * invSqrt2C = (2⁻¹ : ℂ) := by
  unfold invSqrt2C
  have h : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) = (2⁻¹ : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      = ((((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    _ = ((2⁻¹ : ℝ) : ℂ) := by rw [h]
    _ = (2⁻¹ : ℂ) := by push_cast; rfl

/-- Raw matrix of the two-label Hadamard acting on `{p, q}` and as identity elsewhere. -/
def twoLabelHadamardMat (p q : I) : CMatrix I I :=
  Matrix.of fun x y =>
    if x = p ∧ y = p then invSqrt2C
    else if x = p ∧ y = q then invSqrt2C
    else if x = q ∧ y = p then invSqrt2C
    else if x = q ∧ y = q then -invSqrt2C
    else if x = y then 1 else 0

omit [Fintype I] in
theorem twoLabelHadamardMat_conjTranspose (p q : I) (hpq : p ≠ q) :
    (twoLabelHadamardMat p q)ᴴ = twoLabelHadamardMat p q := by
  ext x y
  simp only [Matrix.conjTranspose_apply, twoLabelHadamardMat, Matrix.of_apply]
  by_cases hxp : x = p <;> by_cases hxq : x = q <;>
    by_cases hyp : y = p <;> by_cases hyq : y = q <;>
    simp_all [invSqrt2C, eq_comm]

/-- Two-label Hadamard unitary `H_{p,q}` acting on the span of `{p, q}` (`p ≠ q`). -/
def twoLabelHadamard (p q : I) (hpq : p ≠ q) : Matrix.unitaryGroup I ℂ :=
  ⟨twoLabelHadamardMat p q, by
    rw [Matrix.mem_unitaryGroup_iff']
    change (twoLabelHadamardMat p q)ᴴ * twoLabelHadamardMat p q = 1
    rw [twoLabelHadamardMat_conjTranspose p q hpq]
    ext x y
    simp only [Matrix.mul_apply, Matrix.one_apply]
    by_cases hxp : x = p
    · subst hxp
      have hsum : (∑ z : I, twoLabelHadamardMat x q x z * twoLabelHadamardMat x q z y) =
          twoLabelHadamardMat x q x x * twoLabelHadamardMat x q x y +
          twoLabelHadamardMat x q x q * twoLabelHadamardMat x q q y := by
        rw [← Finset.sum_subset (Finset.subset_univ ({x, q} : Finset I))]
        · rw [Finset.sum_pair hpq]
        · intro z _ hz
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          simp [twoLabelHadamardMat, hz.1, hz.2, Ne.symm hz.1]
      rw [hsum]
      by_cases hyx : y = x
      · subst hyx
        simp [twoLabelHadamardMat, hpq, hpq.symm, invSqrt2C_mul_self]; norm_num
      · by_cases hyq : y = q
        · subst hyq
          simp [twoLabelHadamardMat, hpq, hpq.symm]
        · simp [twoLabelHadamardMat, hpq, hpq.symm, hyx, hyq, Ne.symm hyx, Ne.symm hyq]
    · by_cases hxq : x = q
      · subst hxq
        have hsum : (∑ z : I, twoLabelHadamardMat p x x z * twoLabelHadamardMat p x z y) =
            twoLabelHadamardMat p x x p * twoLabelHadamardMat p x p y +
            twoLabelHadamardMat p x x x * twoLabelHadamardMat p x x y := by
          rw [← Finset.sum_subset (Finset.subset_univ ({p, x} : Finset I))]
          · rw [Finset.sum_pair hpq]
          · intro z _ hz
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
            simp [twoLabelHadamardMat, hz.1, hz.2, Ne.symm hz.2]
        rw [hsum]
        by_cases hyp : y = p
        · subst hyp
          simp [twoLabelHadamardMat, hpq, hpq.symm]
        · by_cases hyx : y = x
          · subst hyx
            simp [twoLabelHadamardMat, hpq, hpq.symm, invSqrt2C_mul_self]; norm_num
          · simp [twoLabelHadamardMat, hpq, hpq.symm, hyp, hyx, Ne.symm hyp, Ne.symm hyx]
      · have hsum : (∑ z : I, twoLabelHadamardMat p q x z * twoLabelHadamardMat p q z y) =
            twoLabelHadamardMat p q x x * twoLabelHadamardMat p q x y := by
          refine Finset.sum_eq_single x (fun z _ hzx => ?_) (fun h => absurd (Finset.mem_univ x) h)
          simp [twoLabelHadamardMat, hxp, hxq, Ne.symm hzx]
        rw [hsum]
        by_cases hxy : x = y
        · subst hxy; simp [twoLabelHadamardMat, hxp, hxq]
        · simp [twoLabelHadamardMat, hxp, hxq, hxy]⟩

omit [Fintype I] in
theorem twoLabelHadamard_support {p q x y : I} (hpq : p ≠ q)
    (h : twoLabelHadamardMat p q x y ≠ 0) :
    (x = p ∧ (y = p ∨ y = q)) ∨ (x = q ∧ (y = p ∨ y = q)) ∨ (x ≠ p ∧ x ≠ q ∧ x = y) := by
  unfold twoLabelHadamardMat at h
  simp only [Matrix.of_apply] at h
  by_cases hxp : x = p
  · by_cases hyp : y = p
    · exact Or.inl ⟨hxp, Or.inl hyp⟩
    · by_cases hyq : y = q
      · exact Or.inl ⟨hxp, Or.inr hyq⟩
      · simp [hxp, hpq, hyp, hyq, Ne.symm hyp] at h
  · by_cases hxq : x = q
    · by_cases hyp : y = p
      · exact Or.inr (Or.inl ⟨hxq, Or.inl hyp⟩)
      · by_cases hyq : y = q
        · exact Or.inr (Or.inl ⟨hxq, Or.inr hyq⟩)
        · simp [hxq, hpq.symm, hyp, hyq, Ne.symm hyq] at h
    · by_cases hxy : x = y
      · exact Or.inr (Or.inr ⟨hxp, hxq, hxy⟩)
      · simp [hxp, hxq, hxy] at h

/-! ### Section 2: Multiplicity Under Single-Position Fresh-Label Replacement -/

omit [Fintype I] in
theorem tupleMult_eq_zero_iff {k : ℕ} (i : Fin k → I) (q : I) :
    tupleMult i q = 0 ↔ ∀ a : Fin k, i a ≠ q := by
  unfold tupleMult
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

omit [Fintype I] in
theorem tupleMult_update_fresh {k : ℕ} {i : Fin k → I} {q : I}
    (hq : tupleMult i q = 0) (b : Fin k) :
    tupleMult (Function.update i b q) q = 1 := by
  have hnoq : ∀ a : Fin k, i a ≠ q := (tupleMult_eq_zero_iff i q).mp hq
  have hfilt : Finset.univ.filter (fun a : Fin k => Function.update i b q a = q) = {b} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hnoq a, hab]
  unfold tupleMult
  rw [hfilt, Finset.card_singleton]

theorem tensorPower_twoLabelHadamard_update {k : ℕ} {i : Fin k → I} {p q : I} (hpq : p ≠ q)
    (hq : tupleMult i q = 0) {ℓ : Fin k} (hℓ : i ℓ = p) :
    tensorPower k (twoLabelHadamard p q hpq).val i (Function.update i ℓ q) =
      invSqrt2C ^ (tupleMult i p) := by
  have hnoq : ∀ a : Fin k, i a ≠ q := (tupleMult_eq_zero_iff i q).mp hq
  change ∏ a : Fin k, twoLabelHadamardMat p q (i a) (Function.update i ℓ q a) =
    invSqrt2C ^ (tupleMult i p)
  have hfactor : ∀ a : Fin k,
      twoLabelHadamardMat p q (i a) (Function.update i ℓ q a) =
        if i a = p then invSqrt2C else 1 := fun a => by
    by_cases haℓ : a = ℓ
    · subst haℓ
      simp [twoLabelHadamardMat, hℓ]
    · rw [Function.update_of_ne haℓ]
      by_cases hap : i a = p
      · simp [twoLabelHadamardMat, hap]
      · simp [twoLabelHadamardMat, hap, hnoq a]
  simp_rw [hfactor]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : Fin k => i a = p)]
  have h1 : ∏ a ∈ Finset.univ.filter (fun a : Fin k => i a = p),
      (if i a = p then invSqrt2C else (1 : ℂ)) = invSqrt2C ^ (tupleMult i p) := by
    rw [Finset.prod_congr rfl fun a ha => if_pos (Finset.mem_filter.mp ha).2, Finset.prod_const]
    rfl
  have h2 : ∏ a ∈ Finset.univ.filter (fun a : Fin k => ¬ i a = p),
      (if i a = p then invSqrt2C else (1 : ℂ)) = 1 :=
    Finset.prod_eq_one fun a ha => if_neg (Finset.mem_filter.mp ha).2
  rw [h1, h2, mul_one]

/-! ### Section 3: Direct Support Characterization & Fresh-Label Splitting Identity -/

/-- **Discriminating Fresh-Label Identity:**
For any `A` commuting with all `k`-copy unitary tensor powers, any balanced `(i, j)`,
any `p ≠ q` with `tupleMult i q = 0`, and any position `b` with `j b = p`:
`A i j = ∑ ℓ ∈ Finset.univ.filter (fun a => i a = p), A (update i ℓ q) (update j b q)`. -/
theorem fresh_label_splitting {k : ℕ} {A : CMatrix (Fin k → I) (Fin k → I)}
    (hA : CommutesTensorPower k A) {i j : Fin k → I} (hbal : Balanced i j)
    {p q : I} (hpq : p ≠ q) (hq : tupleMult i q = 0) {b : Fin k} (hb : j b = p) :
    A i j = ∑ ℓ ∈ Finset.univ.filter (fun a : Fin k => i a = p),
      A (Function.update i ℓ q) (Function.update j b q) := by
  let H := twoLabelHadamard p q hpq
  let j' := Function.update j b q
  have hqj : tupleMult j q = 0 := (hbal q).symm.trans hq
  have hnoqi : ∀ a : Fin k, i a ≠ q := (tupleMult_eq_zero_iff i q).mp hq
  have hnoqj : ∀ a : Fin k, j a ≠ q := (tupleMult_eq_zero_iff j q).mp hqj
  have hj'q : tupleMult j' q = 1 := tupleMult_update_fresh hqj b
  have hcomm := congrFun (congrFun (hA H) i) j'
  simp only [Matrix.mul_apply] at hcomm
  -- Right-hand side: only `r = j` survives
  have hrhs_only : ∀ r : Fin k → I, r ≠ j → A i r * tensorPower k H.val r j' = 0 := fun r hrj => by
    by_cases hbr : Balanced i r
    · have hqr : tupleMult r q = 0 := (hbr q).symm.trans hq
      have hnoqr : ∀ a : Fin k, r a ≠ q := (tupleMult_eq_zero_iff r q).mp hqr
      have hneq : ∃ a : Fin k, r a ≠ j a := by
        by_contra hall; push_neg at hall; exact hrj (funext hall)
      obtain ⟨a, ha⟩ := hneq
      have hzero : H.val (r a) (j' a) = 0 := by
        by_contra hnz
        have hsup := twoLabelHadamard_support hpq hnz
        by_cases hab : a = b
        · subst hab
          have hj'b : j' a = q := Function.update_self a q j
          rw [hj'b] at hsup
          rcases hsup with ⟨hrp, _⟩ | ⟨hrq, _⟩ | ⟨_, hrq, hreq⟩
          · exact ha (hrp.trans hb.symm)
          · exact hnoqr a hrq
          · exact hrq hreq
        · have hj'a : j' a = j a := Function.update_of_ne hab q j
          rw [hj'a] at hsup
          rcases hsup with ⟨hrp, hjp | hjq⟩ | ⟨hrq, _⟩ | ⟨_, _, hreq⟩
          · exact ha (hrp.trans hjp.symm)
          · exact hnoqj a hjq
          · exact hnoqr a hrq
          · exact ha hreq
      have htp : tensorPower k H.val r j' = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a) hzero
      rw [htp, mul_zero]
    · rw [commutesTensorPower_eq_zero_of_not_balanced hA hbr, zero_mul]
  have hrhs : (∑ r : Fin k → I, A i r * tensorPower k H.val r j') =
      A i j * invSqrt2C ^ (tupleMult i p) := by
    rw [Finset.sum_eq_single j (fun r _ hrj => hrhs_only r hrj) (fun h => absurd (Finset.mem_univ j) h)]
    rw [tensorPower_twoLabelHadamard_update hpq hqj hb, hbal p]
  -- Left-hand side: surviving `r` are precisely `Function.update i ℓ q` for `i ℓ = p`
  let S : Finset (Fin k) := Finset.univ.filter (fun a : Fin k => i a = p)
  have hlhs_only : ∀ r : Fin k → I,
      (∀ ℓ ∈ S, r ≠ Function.update i ℓ q) → tensorPower k H.val i r * A r j' = 0 := fun r hrnot => by
    by_cases hbr : Balanced r j'
    · have hqr : tupleMult r q = 1 := (hbr q).trans hj'q
      have hcard1 : (Finset.univ.filter fun a : Fin k => r a = q).card = 1 := hqr
      obtain ⟨ℓ, hℓeq⟩ := Finset.card_eq_one.mp hcard1
      have hrℓ : r ℓ = q := by
        have hmem : ℓ ∈ Finset.univ.filter (fun a : Fin k => r a = q) := by rw [hℓeq]; simp
        exact (Finset.mem_filter.mp hmem).2
      have hrother : ∀ a : Fin k, a ≠ ℓ → r a ≠ q := fun a haℓ hreq => by
        have hmem : a ∈ Finset.univ.filter (fun x : Fin k => r x = q) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, hreq⟩
        rw [hℓeq, Finset.mem_singleton] at hmem
        exact haℓ hmem
      by_cases hiℓ : i ℓ = p
      · have hℓS : ℓ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hiℓ⟩
        have hneq : ∃ a : Fin k, r a ≠ Function.update i ℓ q a := by
          by_contra hall; push_neg at hall; exact hrnot ℓ hℓS (funext hall)
        obtain ⟨a, ha⟩ := hneq
        have haℓ : a ≠ ℓ := fun heq => by subst heq; exact ha (hrℓ.trans (Function.update_self a q i).symm)
        rw [Function.update_of_ne haℓ] at ha
        have hzero : H.val (i a) (r a) = 0 := by
          by_contra hnz
          rcases twoLabelHadamard_support hpq hnz with ⟨hip, hrp | hrq⟩ | ⟨hiq, _⟩ | ⟨_, _, hreq⟩
          · exact ha (hrp.trans hip.symm)
          · exact hrother a haℓ hrq
          · exact hnoqi a hiq
          · exact ha hreq.symm
        have htp : tensorPower k H.val i r = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a) hzero
        rw [htp, zero_mul]
      · have hzero : H.val (i ℓ) (r ℓ) = 0 := by
          rw [hrℓ]
          by_contra hnz
          rcases twoLabelHadamard_support hpq hnz with ⟨hip, _⟩ | ⟨hiq, _⟩ | ⟨_, _, hreq⟩
          · exact hiℓ hip
          · exact hnoqi ℓ hiq
          · exact hnoqi ℓ hreq
        have htp : tensorPower k H.val i r = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ ℓ) hzero
        rw [htp, zero_mul]
    · rw [commutesTensorPower_eq_zero_of_not_balanced hA hbr, mul_zero]
  have hinj : Set.InjOn (fun ℓ : Fin k => Function.update i ℓ q) (S : Set (Fin k)) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
    by_contra hne
    have h1 := congrFun heq ℓ₁
    dsimp only at h1
    rw [Function.update_self, Function.update_of_ne hne] at h1
    exact hnoqi ℓ₁ h1.symm
  have hlhs : (∑ r : Fin k → I, tensorPower k H.val i r * A r j') =
      invSqrt2C ^ (tupleMult i p) * ∑ ℓ ∈ S, A (Function.update i ℓ q) j' := by
    have hsub : S.image (fun ℓ => Function.update i ℓ q) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hiℓ : i ℓ = p := (Finset.mem_filter.mp hℓ).2
      rw [tensorPower_twoLabelHadamard_update hpq hq hiℓ]
    · intro r _ hrnot
      refine hlhs_only r fun ℓ hℓ heq => hrnot ?_
      exact Finset.mem_image.mpr ⟨ℓ, hℓ, heq.symm⟩
  rw [hlhs, hrhs] at hcomm
  have hpow_ne : invSqrt2C ^ (tupleMult i p) ≠ 0 := pow_ne_zero _ invSqrt2C_ne_zero
  rw [mul_comm (A i j)] at hcomm
  exact (mul_left_cancel₀ hpow_ne hcomm).symm

/-! ### Section 4: Discriminating Controls at `k = 4` (`3+1`, `2+2`, `4`-Equal Patterns) -/

omit [Fintype I] in
private theorem tupleMult_fin4 (f : Fin 4 → I) (x : I) :
    tupleMult f x =
      (if f 0 = x then 1 else 0) + (if f 1 = x then 1 else 0) +
      (if f 2 = x then 1 else 0) + (if f 3 = x then 1 else 0) := by
  unfold tupleMult
  rw [Finset.card_filter, Fin.sum_univ_four]

/-- Control 1 (`3+1` pattern at `k = 4`): splitting the triple label `p` into fresh `q`
yields the exact sum of `3` terms with `+1` signs. -/
theorem control_four_copy_three_one {A : CMatrix (Fin 4 → I) (Fin 4 → I)}
    (hA : CommutesTensorPower 4 A) {p r q : I} (hpr : p ≠ r) (hpq : p ≠ q) (hrq : r ≠ q) :
    let i : Fin 4 → I := ![p, p, p, r]
    let j : Fin 4 → I := ![p, p, r, p]
    A i j = A ![q, p, p, r] ![q, p, r, p] + A ![p, q, p, r] ![q, p, r, p] +
            A ![p, p, q, r] ![q, p, r, p] := by
  intro i j
  have hbal : Balanced i j := by
    intro x
    rw [tupleMult_fin4, tupleMult_fin4]
    by_cases hxp : x = p
    · subst hxp; simp [i, j, hpr.symm]
    · by_cases hxr : x = r
      · subst hxr; simp [i, j, hpr]
      · simp [i, j, Ne.symm hxp, Ne.symm hxr]
  have hq : tupleMult i q = 0 := (tupleMult_eq_zero_iff i q).mpr fun a => by
    fin_cases a <;> simp [i, hpq, hrq]
  have hsp := fresh_label_splitting hA hbal hpq hq (b := 0) (by simp [j])
  have hfilt : Finset.univ.filter (fun a : Fin 4 => i a = p) = {0, 1, 2} := by
    ext a; fin_cases a <;> simp [i, hpr.symm]
  rw [hfilt] at hsp
  have h01 : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
  have h12 : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
  rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton] at hsp
  have hu0 : Function.update i 0 q = ![q, p, p, r] := by ext a; fin_cases a <;> simp [i]
  have hu1 : Function.update i 1 q = ![p, q, p, r] := by ext a; fin_cases a <;> simp [i]
  have hu2 : Function.update i 2 q = ![p, p, q, r] := by ext a; fin_cases a <;> simp [i]
  have hj0 : Function.update j 0 q = ![q, p, r, p] := by ext a; fin_cases a <;> simp [j]
  rw [hu0, hu1, hu2, hj0] at hsp
  rw [hsp]; ring

/-- Control 2 (`2+2` pattern at `k = 4`): splitting one pair label `p` into fresh `q`
yields the exact sum of `2` terms with `+1` signs. -/
theorem control_four_copy_two_two {A : CMatrix (Fin 4 → I) (Fin 4 → I)}
    (hA : CommutesTensorPower 4 A) {p r q : I} (hpr : p ≠ r) (hpq : p ≠ q) (hrq : r ≠ q) :
    let i : Fin 4 → I := ![p, p, r, r]
    let j : Fin 4 → I := ![p, r, p, r]
    A i j = A ![q, p, r, r] ![q, r, p, r] + A ![p, q, r, r] ![q, r, p, r] := by
  intro i j
  have hbal : Balanced i j := by
    intro x
    rw [tupleMult_fin4, tupleMult_fin4]
    by_cases hxp : x = p
    · subst hxp; simp [i, j, hpr.symm]
    · by_cases hxr : x = r
      · subst hxr; simp [i, j, hpr]
      · simp [i, j, Ne.symm hxp, Ne.symm hxr]
  have hq : tupleMult i q = 0 := (tupleMult_eq_zero_iff i q).mpr fun a => by
    fin_cases a <;> simp [i, hpq, hrq]
  have hsp := fresh_label_splitting hA hbal hpq hq (b := 0) (by simp [j])
  have hfilt : Finset.univ.filter (fun a : Fin 4 => i a = p) = {0, 1} := by
    ext a; fin_cases a <;> simp [i, hpr.symm]
  rw [hfilt] at hsp
  have h01 : (0 : Fin 4) ∉ ({1} : Finset (Fin 4)) := by decide
  rw [Finset.sum_insert h01, Finset.sum_singleton] at hsp
  have hu0 : Function.update i 0 q = ![q, p, r, r] := by ext a; fin_cases a <;> simp [i]
  have hu1 : Function.update i 1 q = ![p, q, r, r] := by ext a; fin_cases a <;> simp [i]
  have hj0 : Function.update j 0 q = ![q, r, p, r] := by ext a; fin_cases a <;> simp [j]
  rw [hu0, hu1, hj0] at hsp
  exact hsp

/-- Control 3 (`4`-equal pattern at `k = 4`): splitting `p` into fresh `q`
yields the exact sum of `4` terms with `+1` signs. -/
theorem control_four_copy_all_equal {A : CMatrix (Fin 4 → I) (Fin 4 → I)}
    (hA : CommutesTensorPower 4 A) {p q : I} (hpq : p ≠ q) :
    let i : Fin 4 → I := ![p, p, p, p]
    A i i = A ![q, p, p, p] ![q, p, p, p] + A ![p, q, p, p] ![q, p, p, p] +
            A ![p, p, q, p] ![q, p, p, p] + A ![p, p, p, q] ![q, p, p, p] := by
  intro i
  have hq : tupleMult i q = 0 := (tupleMult_eq_zero_iff i q).mpr fun a => by
    fin_cases a <;> simp [i, hpq]
  have hsp := fresh_label_splitting hA (balanced_refl i) hpq hq (b := 0) (by simp [i])
  have hfilt : Finset.univ.filter (fun a : Fin 4 => i a = p) = {0, 1, 2, 3} := by
    ext a; fin_cases a <;> simp [i]
  rw [hfilt] at hsp
  have h0 : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)) := by decide
  have h1 : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
  have h2 : (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
  rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton] at hsp
  have hu0 : Function.update i 0 q = ![q, p, p, p] := by ext a; fin_cases a <;> simp [i]
  have hu1 : Function.update i 1 q = ![p, q, p, p] := by ext a; fin_cases a <;> simp [i]
  have hu2 : Function.update i 2 q = ![p, p, q, p] := by ext a; fin_cases a <;> simp [i]
  have hu3 : Function.update i 3 q = ![p, p, p, q] := by ext a; fin_cases a <;> simp [i]
  rw [hu0, hu1, hu2, hu3] at hsp
  rw [hsp]; ring

end SixBirdsBH.Limits.Hiddenness.HaarCommutant
