import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Data.Complex.Basic

/-! Exact Gray-path reduction for a two-level operation on the charged
binary register. The permutation path leaves the second endpoint fixed. -/
noncomputable section
open Finset Matrix
open scoped Matrix BigOperators

namespace SixBirdsBH.Replica.Gravitational

abbrev BohrBitWord (q : ℕ) := Fin q → Bool

def bohrGrayDifference {q : ℕ} (x y : BohrBitWord q) : Finset (Fin q) :=
  univ.filter (fun i => x i ≠ y i)

def bohrGrayPermutation {q : ℕ} : List (BohrBitWord q × BohrBitWord q) → Equiv.Perm (BohrBitWord q)
  | [] => Equiv.refl _
  | p :: path => (Equiv.swap p.1 p.2).trans (bohrGrayPermutation path)

private theorem bohr_gray_difference_nonempty {q : ℕ} {x y : BohrBitWord q} (h : x ≠ y) :
    (bohrGrayDifference x y).Nonempty := by
  by_contra hn
  apply h
  funext i
  by_contra hi
  exact hn ⟨i, by simp [bohrGrayDifference, hi]⟩

private theorem bohr_gray_update {q : ℕ} (x y : BohrBitWord q) (i : Fin q)
    (hi : i ∈ bohrGrayDifference x y) :
    bohrGrayDifference (Function.update x i (y i)) y = (bohrGrayDifference x y).erase i ∧
      bohrGrayDifference x (Function.update x i (y i)) = {i} := by
  have hxy : x i ≠ y i := by simpa [bohrGrayDifference] using hi
  constructor
  · ext j
    by_cases hj : j = i
    · subst j
      simp [bohrGrayDifference]
    · simp [bohrGrayDifference, hj]
  · ext j
    by_cases hj : j = i
    · subst j
      simp [bohrGrayDifference, hxy]
    · simp [bohrGrayDifference, hj]

/-- For every pair of unequal basis words, the forward swaps leaving the
second fixed move the first next to it in exactly one fewer move than
the number of differing bits. Every swap acts on one differing bit. -/
theorem bohr_gray_path_to_adjacent {q : ℕ} (x y : BohrBitWord q) (hxy : x ≠ y) :
    ∃ path : List (BohrBitWord q × BohrBitWord q),
      path.length + 1 = (bohrGrayDifference x y).card ∧
      (∀ p ∈ path, (bohrGrayDifference p.1 p.2).card = 1 ∧ p.1 ≠ y ∧ p.2 ≠ y) ∧
      bohrGrayPermutation path y = y ∧
      (bohrGrayDifference (bohrGrayPermutation path x) y).card = 1 := by
  suffices H : ∀ n : ℕ, ∀ x : BohrBitWord q, x ≠ y → (bohrGrayDifference x y).card = n →
      ∃ path : List (BohrBitWord q × BohrBitWord q),
        path.length + 1 = n ∧
        (∀ p ∈ path, (bohrGrayDifference p.1 p.2).card = 1 ∧ p.1 ≠ y ∧ p.2 ≠ y) ∧
        bohrGrayPermutation path y = y ∧
        (bohrGrayDifference (bohrGrayPermutation path x) y).card = 1 by
    exact H _ x hxy rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hxy hn
    have hpos : 0 < n := hn ▸ card_pos.mpr (bohr_gray_difference_nonempty hxy)
    by_cases hone : n = 1
    · refine ⟨[], by simp [hone], ?_, rfl, ?_⟩
      · simp
      · simpa only [bohrGrayPermutation, Equiv.refl_apply] using hn.trans hone
    · obtain ⟨i, hi⟩ := bohr_gray_difference_nonempty hxy
      let x' := Function.update x i (y i)
      have hupdate := bohr_gray_update x y i hi
      have hn' : (bohrGrayDifference x' y).card = n - 1 := by
        rw [show bohrGrayDifference x' y = _ from hupdate.1, card_erase_of_mem hi, hn]
      have hx'y : x' ≠ y := by
        intro he
        rw [he] at hn'
        simp [bohrGrayDifference] at hn'
        omega
      obtain ⟨path, hlen, hvert, hfix, hfinal⟩ := ih (n - 1) (by omega) x' hx'y hn'
      refine ⟨(x, x') :: path, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with he | hp
        · subst p
          exact ⟨by rw [show bohrGrayDifference x x' = _ from hupdate.2, card_singleton], hxy, hx'y⟩
        · exact hvert p hp
      · simp [bohrGrayPermutation, Equiv.swap_apply_of_ne_of_ne hxy.symm hx'y.symm, hfix]
      · simpa [bohrGrayPermutation] using hfinal

def bohrGrayTwoLevel {B : Type*} [DecidableEq B]
    (x y : B) (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix B B ℂ :=
  fun i j =>
    if i = x then
      if j = x then U 0 0 else if j = y then U 0 1 else 0
    else if i = y then
      if j = x then U 1 0 else if j = y then U 1 1 else 0
    else if i = j then 1 else 0

theorem bohr_gray_two_level_relabel {B C : Type*} [DecidableEq B] [DecidableEq C]
    (p : B ≃ C) (x y : B) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (bohrGrayTwoLevel (p x) (p y) U).submatrix p p = bohrGrayTwoLevel x y U := by
  ext i j
  simp [bohrGrayTwoLevel, p.injective.eq_iff]

theorem bohr_gray_permutation_conjugate {B : Type*} [Fintype B] [DecidableEq B]
    (p : Equiv.Perm B) (U : Matrix B B ℂ) :
    p.permMatrix ℂ * U * (p.permMatrix ℂ)ᴴ = U.submatrix p p := by
  have hl (i j : B) : (p.permMatrix ℂ * U) i j = U (p i) j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (p i)]
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    · intro k _ h
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Ne.symm h]
    · simp
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (p j)]
  · simp [hl, Matrix.conjTranspose_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro k _ h
    simp [Matrix.conjTranspose_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Ne.symm h]
  · simp

/-- Every two-level block on the whole charged bit register is an
adjacent-basis block conjugated by its Gray swaps. Counting the return
path and the adjacent operation gives at most (2q-1) blocks. -/
theorem bohr_gray_two_level_reduction {q : ℕ} (x y : BohrBitWord q) (hxy : x ≠ y)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ path : List (BohrBitWord q × BohrBitWord q),
      (∀ p ∈ path, (bohrGrayDifference p.1 p.2).card = 1) ∧
      (bohrGrayDifference (bohrGrayPermutation path x) y).card = 1 ∧
      (bohrGrayPermutation path).permMatrix ℂ *
        bohrGrayTwoLevel (bohrGrayPermutation path x) y U *
        ((bohrGrayPermutation path).permMatrix ℂ)ᴴ = bohrGrayTwoLevel x y U ∧
      2 * path.length + 1 ≤ 2 * q - 1 := by
  obtain ⟨path, hlen, hvert, hfix, hfinal⟩ := bohr_gray_path_to_adjacent x y hxy
  refine ⟨path, fun p hp => (hvert p hp).1, hfinal, ?_, ?_⟩
  · have h := bohr_gray_two_level_relabel (bohrGrayPermutation path) x y U
    rw [hfix] at h
    rw [bohr_gray_permutation_conjugate, h]
  · have hc : (bohrGrayDifference x y).card ≤ q := by
      simpa using card_le_univ (s := bohrGrayDifference x y)
    omega

def bohrGrayFullyControlled {q : ℕ} (k : Fin q) (controls : BohrBitWord q)
    (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (BohrBitWord q) (BohrBitWord q) ℂ :=
  fun i j =>
    if (∀ l ≠ k, i l = controls l) ∧ (∀ l ≠ k, j l = controls l) then
      U (if i k = controls k then 0 else 1) (if j k = controls k then 0 else 1)
    else if i = j then 1 else 0

/-- Every adjacent-basis operation is a single fully controlled U(2).
The local basis is oriented by the input endpoint, so it pays no
additional target-wire swaps. -/
theorem bohr_gray_adjacent_is_controlled {q : ℕ} (x y : BohrBitWord q)
    (hxy : (bohrGrayDifference x y).card = 1) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ k : Fin q, bohrGrayTwoLevel x y U = bohrGrayFullyControlled k x U := by
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hxy
  have hne : x k ≠ y k := by
    have hmem : k ∈ bohrGrayDifference x y := by rw [hk]; simp
    simpa [bohrGrayDifference] using hmem
  have heq (l : Fin q) (hl : l ≠ k) : x l = y l := by
    by_contra h
    have hmem : l ∈ bohrGrayDifference x y := by simp [bohrGrayDifference, h]
    rw [hk] at hmem
    exact hl (mem_singleton.mp hmem)
  have hwindow (i : BohrBitWord q) : (∀ l ≠ k, i l = x l) ↔ i = x ∨ i = y := by
    constructor
    · intro hi
      by_cases h : i k = x k
      · left
        funext l
        by_cases hl : l = k
        · simpa [hl] using h
        · exact hi l hl
      · right
        funext l
        by_cases hl : l = k
        · subst l
          cases hi' : i k <;> cases hx' : x k <;> cases hy' : y k <;> simp_all
        · exact (hi l hl).trans (heq l hl)
    · rintro (rfl | rfl) l hl
      · rfl
      · exact (heq l hl).symm
  have hword : x ≠ y := fun h => hne (congrArg (fun w : BohrBitWord q => w k) h)
  refine ⟨k, ?_⟩
  ext i j
  simp only [bohrGrayFullyControlled, hwindow, bohrGrayTwoLevel]
  by_cases hi : i = x
  · subst i
    by_cases hj : j = x
    · subst j; simp
    · by_cases hj' : j = y
      · subst j; simp [hword, hword.symm, Ne.symm hne]
      · simp [hj, hj', Ne.symm hj]
  · by_cases hi' : i = y
    · subst i
      by_cases hj : j = x
      · subst j; simp [hword, hword.symm, Ne.symm hne]
      · by_cases hj' : j = y
        · subst j; simp [hword.symm, Ne.symm hne]
        · simp [hword.symm, hj, hj', Ne.symm hj']
    · simp [hi, hi']

/-- The mixed-alphabet bill of the specified Gray stage. Each control
block charges its forward and reverse Toffolis, polarity flips, four
single-qubit slots and two CX gates. -/
theorem bohr_gray_mixed_alphabet_bill (q pairs : ℕ) (hq : 0 < q) (hp : pairs ≤ 4 ^ q) :
    let m := pairs * (2 * q - 1)
    m * (if q = 1 then 1 else 2 * (q - 2) * 19 + 2 * (q - 1) + 6) ≤ 92 * q ^ 2 * 4 ^ q ∧
      m * (if q = 1 then 1 else 4) ≤ 8 * q * 4 ^ q ∧
      m * (2 * (q - 2) * 7) ≤ 28 * q ^ 2 * 4 ^ q := by
  dsimp only
  have hm : pairs * (2 * q - 1) ≤ 4 ^ q * (2 * q) :=
    Nat.mul_le_mul hp (Nat.sub_le _ _)
  have hslots : (if q = 1 then 1 else 2 * (q - 2) * 19 + 2 * (q - 1) + 6) ≤ 46 * q := by
    split_ifs <;> omega
  have hsingle : (if q = 1 then 1 else 4) ≤ 4 := by split_ifs <;> omega
  have ht : 2 * (q - 2) * 7 ≤ 14 * q := by omega
  exact ⟨(Nat.mul_le_mul hm hslots).trans_eq (by ring),
    (Nat.mul_le_mul hm hsingle).trans_eq (by ring), (Nat.mul_le_mul hm ht).trans_eq (by ring)⟩

#print axioms bohr_gray_path_to_adjacent
#print axioms bohr_gray_permutation_conjugate
#print axioms bohr_gray_two_level_reduction
#print axioms bohr_gray_adjacent_is_controlled
#print axioms bohr_gray_mixed_alphabet_bill

end SixBirdsBH.Replica.Gravitational
