import SixBirdsBH.Limits.Hiddenness.NativeGapMomentReturn

/-!
# Tensor-Power Commutant: Multiplicity Balance and Basis Relabelling (A3.3a Module 1)

Establishes the first two structural invariants of any complex matrix `M` on `Fin k → I`
commuting with all `k`-copy unitary tensor powers `tensorPower k U.val`:
1. **Multiplicity balance (`commutesTensorPower_eq_zero_of_not_balanced`):**
   Conjugating by a single-label diagonal phase unitary with a primitive `(k + 1)`-st root
   of unity forces `M i j = 0` unless every basis label `p : I` occurs with the exact same
   multiplicity in `i` and `j`.
2. **Simultaneous basis relabelling (`commutesTensorPower_comp_basisPerm`):**
   Conjugating by the tensor power of any basis-label permutation `π : Equiv.Perm I`
   gives `M (π ∘ i) (π ∘ j) = M i j` (strictly separating basis permutations on `I` from
   copy permutations on `Fin k`).
-/

noncomputable section

namespace SixBirdsBH.Limits.Hiddenness.HaarCommutant

open Matrix SixBirdsQGGR SixBirdsBH.Limits.Hiddenness.NativeGapMomentReturn
open scoped Matrix BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

/-! ### Section 1: Tensor-Power Commutant Predicate and Linear Closure -/

/-- A complex matrix on `Fin k → I` commutes with all `k`-copy unitary tensor powers. -/
def CommutesTensorPower (k : ℕ) (M : CMatrix (Fin k → I) (Fin k → I)) : Prop :=
  ∀ U : Matrix.unitaryGroup I ℂ, tensorPower k U.val * M = M * tensorPower k U.val

theorem commutesTensorPower_zero (k : ℕ) :
    CommutesTensorPower (I := I) k 0 := fun _ => by simp

theorem commutesTensorPower_add {k : ℕ} {M N : CMatrix (Fin k → I) (Fin k → I)}
    (hM : CommutesTensorPower k M) (hN : CommutesTensorPower k N) :
    CommutesTensorPower k (M + N) := fun U => by
  rw [Matrix.mul_add, Matrix.add_mul, hM U, hN U]

theorem commutesTensorPower_sub {k : ℕ} {M N : CMatrix (Fin k → I) (Fin k → I)}
    (hM : CommutesTensorPower k M) (hN : CommutesTensorPower k N) :
    CommutesTensorPower k (M - N) := fun U => by
  rw [Matrix.mul_sub, Matrix.sub_mul, hM U, hN U]

theorem commutesTensorPower_smul {k : ℕ} (c : ℂ) {M : CMatrix (Fin k → I) (Fin k → I)}
    (hM : CommutesTensorPower k M) :
    CommutesTensorPower k (c • M) := fun U => by
  rw [Matrix.mul_smul, Matrix.smul_mul, hM U]

theorem commutesTensorPower_sum {k : ℕ} {α : Type*} (s : Finset α)
    (f : α → CMatrix (Fin k → I) (Fin k → I)) (hf : ∀ a ∈ s, CommutesTensorPower k (f a)) :
    CommutesTensorPower k (∑ a ∈ s, f a) := fun U => by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun a ha => hf a ha U

/-! ### Section 2: Tuple Multiplicity and Diagonal Phase Unitaries -/

/-- Multiplicity of basis label `p : I` in the `k`-tuple `i : Fin k → I`. -/
def tupleMult {k : ℕ} (i : Fin k → I) (p : I) : ℕ :=
  (Finset.univ.filter fun a : Fin k => i a = p).card

omit [Fintype I] in
theorem tupleMult_le {k : ℕ} (i : Fin k → I) (p : I) : tupleMult i p ≤ k := by
  unfold tupleMult
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Two `k`-tuples are balanced iff every basis label occurs equally often in both. -/
def Balanced {k : ℕ} (i j : Fin k → I) : Prop :=
  ∀ p : I, tupleMult i p = tupleMult j p

omit [Fintype I] in
theorem balanced_refl {k : ℕ} (i : Fin k → I) : Balanced i i := fun _ => rfl

omit [Fintype I] in
theorem balanced_symm {k : ℕ} {i j : Fin k → I} (h : Balanced i j) : Balanced j i :=
  fun p => (h p).symm

omit [Fintype I] in
theorem balanced_trans {k : ℕ} {i j l : Fin k → I} (hij : Balanced i j) (hjl : Balanced j l) :
    Balanced i l := fun p => (hij p).trans (hjl p)

/-- Diagonal unitary multiplying basis label `p` by a unit complex phase `ζ` and fixing all others. -/
def phaseDiagUnitary (p : I) (ζ : ℂ) (hζ : ‖ζ‖ = 1) : Matrix.unitaryGroup I ℂ :=
  ⟨Matrix.diagonal (fun x => if x = p then ζ else 1), by
    rw [Matrix.mem_unitaryGroup_iff']
    change (Matrix.diagonal (fun x => if x = p then ζ else 1))ᴴ *
      Matrix.diagonal (fun x => if x = p then ζ else 1) = 1
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      by_cases hxp : x = p
      · subst hxp
        simp only [↓reduceIte, Pi.star_apply, Complex.star_def, Complex.conj_mul']
        rw [hζ]; norm_num
      · simp [hxp]
    · simp [hxy]⟩

theorem tensorPower_phaseDiagUnitary (k : ℕ) (p : I) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (i j : Fin k → I) :
    tensorPower k (phaseDiagUnitary p ζ hζ).val i j =
      if i = j then ζ ^ (tupleMult i p) else 0 := by
  simp only [tensorPower, phaseDiagUnitary, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hprod : (∏ a : Fin k, if i a = p then ζ else (1 : ℂ)) =
        ∏ a ∈ Finset.univ.filter (fun a : Fin k => i a = p), ζ := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : Fin k => i a = p)]
      have h1 : ∏ a ∈ Finset.univ.filter (fun a : Fin k => i a = p),
          (if i a = p then ζ else (1 : ℂ)) =
          ∏ a ∈ Finset.univ.filter (fun a : Fin k => i a = p), ζ :=
        Finset.prod_congr rfl fun a ha => if_pos (Finset.mem_filter.mp ha).2
      have h2 : ∏ a ∈ Finset.univ.filter (fun a : Fin k => ¬ i a = p),
          (if i a = p then ζ else (1 : ℂ)) = 1 :=
        Finset.prod_eq_one fun a ha => if_neg (Finset.mem_filter.mp ha).2
      rw [h1, h2, mul_one]
    rw [hprod, Finset.prod_const]
    rfl
  · rw [if_neg hij]
    have hex : ∃ a : Fin k, i a ≠ j a := by
      by_contra hall; push_neg at hall; exact hij (funext hall)
    obtain ⟨a, ha⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)

/-- Primitive `(k + 1)`-st root of unity `exp(2π i / (k + 1))`. -/
def primRoot (k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / ((k : ℂ) + 1))

theorem norm_primRoot (k : ℕ) : ‖primRoot k‖ = 1 := by
  unfold primRoot
  have h : (2 * Real.pi * Complex.I / ((k : ℂ) + 1)) =
      ((2 * Real.pi / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Distinct exponents in `[0, k]` give distinct powers of `primRoot k`. -/
theorem primRoot_pow_inj {k a b : ℕ} (ha : a ≤ k) (hb : b ≤ k)
    (heq : primRoot k ^ a = primRoot k ^ b) : a = b := by
  unfold primRoot at heq
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨m, hm⟩ := heq
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hre : ((a : ℝ) - (b : ℝ)) = (m : ℝ) * ((k : ℝ) + 1) := by
    have h1 : (2 * (Real.pi : ℂ) * Complex.I) * ((a : ℂ) / ((k : ℂ) + 1)) =
        (2 * (Real.pi : ℂ) * Complex.I) * ((b : ℂ) / ((k : ℂ) + 1) + (m : ℂ)) := by
      calc (2 * (Real.pi : ℂ) * Complex.I) * ((a : ℂ) / ((k : ℂ) + 1))
          = (a : ℂ) * (2 * Real.pi * Complex.I / ((k : ℂ) + 1)) := by ring
        _ = (b : ℂ) * (2 * Real.pi * Complex.I / ((k : ℂ) + 1)) + (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        _ = (2 * (Real.pi : ℂ) * Complex.I) * ((b : ℂ) / ((k : ℂ) + 1) + (m : ℂ)) := by ring
    have hmul : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (mul_ne_zero h2 hpi) hI
    have hdiv : (a : ℂ) / ((k : ℂ) + 1) = (b : ℂ) / ((k : ℂ) + 1) + (m : ℂ) :=
      mul_left_cancel₀ hmul h1
    have hclear : (a : ℂ) - (b : ℂ) = (m : ℂ) * ((k : ℂ) + 1) := by
      have := congrArg (fun z : ℂ => z * ((k : ℂ) + 1)) hdiv
      simp only [div_mul_cancel₀ _ hk1, add_mul] at this
      linear_combination this
    exact_mod_cast congrArg Complex.re hclear
  have hz : (a : ℤ) - (b : ℤ) = m * ((k : ℤ) + 1) := by exact_mod_cast hre
  have hlt : -((k : ℤ) + 1) < (a : ℤ) - (b : ℤ) ∧ (a : ℤ) - (b : ℤ) < (k : ℤ) + 1 := by omega
  have hm0 : m = 0 := by
    by_cases h1 : 1 ≤ m
    · nlinarith
    · by_cases h2 : m ≤ -1
      · nlinarith
      · omega
  subst hm0; omega

/-- **Multiplicity Balance Theorem:** any matrix commuting with all `k`-copy unitary tensor
powers vanishes on every unbalanced entry `(i, j)`. -/
theorem commutesTensorPower_eq_zero_of_not_balanced {k : ℕ}
    {M : CMatrix (Fin k → I) (Fin k → I)} (hM : CommutesTensorPower k M)
    {i j : Fin k → I} (hnb : ¬ Balanced i j) : M i j = 0 := by
  unfold Balanced at hnb
  push_neg at hnb
  obtain ⟨p, hp⟩ := hnb
  let U := phaseDiagUnitary p (primRoot k) (norm_primRoot k)
  have hcomm := congrFun (congrFun (hM U) i) j
  simp only [Matrix.mul_apply, U, tensorPower_phaseDiagUnitary] at hcomm
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at hcomm
  have hsub : (primRoot k ^ tupleMult i p - primRoot k ^ tupleMult j p) * M i j = 0 := by
    linear_combination hcomm
  have hne : primRoot k ^ tupleMult i p - primRoot k ^ tupleMult j p ≠ 0 := by
    intro h0
    exact hp (primRoot_pow_inj (tupleMult_le i p) (tupleMult_le j p) (sub_eq_zero.mp h0))
  exact (mul_eq_zero.mp hsub).resolve_left hne

/-! ### Section 3: Simultaneous Basis-Label Relabelling -/

/-- Unitary permutation matrix on the single-copy basis `I` induced by `π : Equiv.Perm I`. -/
def basisPermUnitary (π : Equiv.Perm I) : Matrix.unitaryGroup I ℂ :=
  ⟨Matrix.of fun x y => if x = π y then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    change (Matrix.of fun x y => if x = π y then (1 : ℂ) else 0)ᴴ *
      (Matrix.of fun x y => if x = π y then (1 : ℂ) else 0) = 1
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have hterm : ∀ z : I,
        star (if z = π x then (1 : ℂ) else 0) * (if z = π y then (1 : ℂ) else 0) =
          if z = π x then (if π x = π y then 1 else 0) else 0 := fun z => by
      by_cases h1 : z = π x
      · subst h1; simp
      · simp [h1]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : π x ≠ π y := fun h => hxy (π.injective h)
      simp [hxy, hne]⟩

theorem tensorPower_basisPermUnitary (k : ℕ) (π : Equiv.Perm I) (i j : Fin k → I) :
    tensorPower k (basisPermUnitary π).val i j = if i = π ∘ j then 1 else 0 := by
  simp only [tensorPower, basisPermUnitary, Matrix.of_apply]
  by_cases hij : i = π ∘ j
  · subst hij
    simp only [↓reduceIte, Function.comp_apply]
    simp
  · rw [if_neg hij]
    have hex : ∃ a : Fin k, i a ≠ π (j a) := by
      by_contra hall; push_neg at hall; exact hij (funext hall)
    obtain ⟨a, ha⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)

/-- **Simultaneous Basis Relabelling Theorem:** any matrix commuting with all `k`-copy unitary
tensor powers is invariant under simultaneous relabelling of basis labels `π : Equiv.Perm I`. -/
theorem commutesTensorPower_comp_basisPerm {k : ℕ}
    {M : CMatrix (Fin k → I) (Fin k → I)} (hM : CommutesTensorPower k M)
    (π : Equiv.Perm I) (i j : Fin k → I) :
    M (π ∘ i) (π ∘ j) = M i j := by
  have hcomm := congrFun (congrFun (hM (basisPermUnitary π)) (π ∘ i)) j
  simp only [Matrix.mul_apply, tensorPower_basisPermUnitary] at hcomm
  have hlhs : (∑ r : Fin k → I, (if π ∘ i = π ∘ r then (1 : ℂ) else 0) * M r j) = M i j := by
    have hcond : ∀ r : Fin k → I, (π ∘ i = π ∘ r) ↔ i = r := fun r =>
      ⟨fun h => funext fun a => π.injective (congrFun h a), fun h => h ▸ rfl⟩
    simp_rw [hcond]
    simp [Finset.sum_ite_eq]
  have hrhs : (∑ r : Fin k → I, M (π ∘ i) r * (if r = π ∘ j then (1 : ℂ) else 0)) =
      M (π ∘ i) (π ∘ j) := by
    simp [Finset.sum_ite_eq']
  rw [hlhs, hrhs] at hcomm
  exact hcomm.symm

end SixBirdsBH.Limits.Hiddenness.HaarCommutant
