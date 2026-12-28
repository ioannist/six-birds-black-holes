import SixBirdsBH.Replica.Gravitational.BohrStreamingQR
import SixBirdsBH.Replica.Gravitational.BohrStreamingControls

/-! The exact mixed-alphabet program before the arbitrary one-qubit
slots are approximated by native words. -/
noncomputable section
open Matrix Finset
open scoped BigOperators Matrix

namespace SixBirdsBH.Replica.Gravitational

abbrev BohrControlledInstruction (q : ℕ) := Fin q × BohrBitWord q × Matrix (Fin 2) (Fin 2) ℂ

def bohrControlledOperator {q : ℕ} (L : BohrControlledInstruction q) :
    Matrix (BohrBitWord q) (BohrBitWord q) ℂ :=
  bohrGrayFullyControlled L.1 L.2.1 L.2.2

def bohrControlledProgram {q : ℕ} (word : List (BohrControlledInstruction q))
    (A : Matrix (BohrBitWord q) (BohrBitWord q) ℂ) :
    Matrix (BohrBitWord q) (BohrBitWord q) ℂ :=
  word.foldl (fun X L => bohrControlledOperator L * X) A

private theorem bohr_gray_swap_matrix {B : Type*} [DecidableEq B] (x y : B) (hxy : x ≠ y) :
    bohrGrayTwoLevel x y (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
      (Equiv.swap x y).permMatrix ℂ := by
  ext i j
  by_cases hi : i = x
  · subst i
    by_cases hj : j = x
    · subst j; simp [bohrGrayTwoLevel, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply, hxy.symm]
    · simp [bohrGrayTwoLevel, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply, hj, eq_comm]
  · by_cases hi' : i = y
    · subst i
      by_cases hj : j = x
      · subst j; simp [bohrGrayTwoLevel, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hxy.symm]
      · by_cases hj' : j = y
        · subst j; simp [bohrGrayTwoLevel, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
            Equiv.toPEquiv_apply, hxy, hxy.symm]
        · simp [bohrGrayTwoLevel, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
            Equiv.toPEquiv_apply, hxy.symm, hj, hj', Ne.symm hj]
    · simp [bohrGrayTwoLevel, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Equiv.swap_apply_of_ne_of_ne hi hi', hi, hi']

private theorem bohr_gray_perm_append {q : ℕ} (path rest : List (BohrBitWord q × BohrBitWord q)) :
    bohrGrayPermutation (path ++ rest) = (bohrGrayPermutation path).trans (bohrGrayPermutation rest) := by
  induction path with
  | nil => simp [bohrGrayPermutation]
  | cons p path ih => simp [bohrGrayPermutation, ih, Equiv.trans_assoc]

private theorem bohr_gray_perm_reverse {q : ℕ} (path : List (BohrBitWord q × BohrBitWord q)) :
    bohrGrayPermutation path.reverse = (bohrGrayPermutation path).symm := by
  induction path with
  | nil => rfl
  | cons p path ih =>
    simp only [List.reverse_cons, bohr_gray_perm_append, ih, bohrGrayPermutation, Equiv.trans_refl]
    ext x
    simp [Equiv.symm_trans_apply]

private theorem bohr_gray_forward_controls {q : ℕ} (path : List (BohrBitWord q × BohrBitWord q))
    (hp : ∀ p ∈ path, (bohrGrayDifference p.1 p.2).card = 1) :
    ∃ word : List (BohrControlledInstruction q), word.length = path.length ∧
      ∀ X, bohrControlledProgram word X = ((bohrGrayPermutation path).permMatrix ℂ)ᴴ * X := by
  induction path with
  | nil => exact ⟨[], rfl, fun X => by simp [bohrControlledProgram, bohrGrayPermutation]⟩
  | cons p rest ih =>
    let U : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    have hadj := hp p List.mem_cons_self
    have hne : p.1 ≠ p.2 := by
      intro he
      rw [he] at hadj
      simp [bohrGrayDifference] at hadj
    obtain ⟨k, hk⟩ := bohr_gray_adjacent_is_controlled p.1 p.2 hadj U
    obtain ⟨word, hlen, hw⟩ := ih (fun p h => hp p (List.mem_cons_of_mem _ h))
    let L : BohrControlledInstruction q := (k, p.1, U)
    refine ⟨L :: word, by simp [hlen], fun X => ?_⟩
    have hL : bohrControlledOperator L = (Equiv.swap p.1 p.2).permMatrix ℂ :=
      hk.symm.trans (bohr_gray_swap_matrix p.1 p.2 hne)
    change bohrControlledProgram word (bohrControlledOperator L * X) = _
    rw [hw, hL]
    have he : bohrGrayPermutation (p :: rest) = bohrGrayPermutation rest * Equiv.swap p.1 p.2 := rfl
    rw [he, Matrix.permMatrix_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_permMatrix]
    simp [Matrix.mul_assoc]

/-- Every exact two-level gate has a literal list of adjacent-basis,
fully controlled U(2) blocks with the original (2q-1) count. -/
theorem bohr_gray_two_level_control_word {q : ℕ} (x y : BohrBitWord q) (hxy : x ≠ y)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ word : List (BohrControlledInstruction q), word.length ≤ 2*q - 1 ∧
      ∀ X, bohrControlledProgram word X = bohrGrayTwoLevel x y U * X := by
  obtain ⟨path, hp, hadj, hblock, hcount⟩ := bohr_gray_two_level_reduction x y hxy U
  obtain ⟨front, hf, hfront⟩ := bohr_gray_forward_controls path hp
  obtain ⟨back, hb, hback⟩ := bohr_gray_forward_controls path.reverse (fun p h =>
    hp p (List.mem_reverse.mp h))
  obtain ⟨k, hk⟩ := bohr_gray_adjacent_is_controlled (bohrGrayPermutation path x) y hadj U
  let mid : BohrControlledInstruction q := (k, bohrGrayPermutation path x, U)
  refine ⟨front ++ mid :: back, ?_, ?_⟩
  · rw [List.length_append, List.length_cons, hf, hb, List.length_reverse]
    omega
  · intro X
    have hm : bohrControlledOperator mid = bohrGrayTwoLevel (bohrGrayPermutation path x) y U :=
      hk.symm
    have hback' (X) : bohrControlledProgram back X = (bohrGrayPermutation path).permMatrix ℂ * X := by
      rw [hback, bohr_gray_perm_reverse, Matrix.conjTranspose_permMatrix]
      rfl
    rw [show bohrControlledProgram (front ++ mid :: back) X =
        bohrControlledProgram back (bohrControlledOperator mid * bohrControlledProgram front X) by
        simp only [bohrControlledProgram, List.foldl_append, List.foldl_cons]]
    rw [hback', hm, hfront, ← hblock]
    simp only [Matrix.mul_assoc]

private theorem bohr_mixed_from_two_level {q : ℕ} (word : List (BohrTwoLevelInstruction (BohrBitWord q)))
    (hw : ∀ L ∈ word, L.1 ≠ L.2.1) :
    ∃ controls : List (BohrControlledInstruction q), controls.length ≤ word.length * (2*q - 1) ∧
      ∀ X, bohrControlledProgram controls X = bohrTwoLevelProgram word X := by
  induction word with
  | nil => exact ⟨[], by simp, fun _ => rfl⟩
  | cons L rest ih =>
    obtain ⟨head, hh, hhead⟩ := bohr_gray_two_level_control_word L.1 L.2.1
      (hw L List.mem_cons_self) L.2.2
    obtain ⟨tail, ht, htail⟩ := ih (fun L hm => hw L (List.mem_cons_of_mem _ hm))
    refine ⟨head ++ tail, ?_, ?_⟩
    · calc
        (head ++ tail).length = head.length + tail.length := List.length_append
        _ ≤ (2*q - 1) + rest.length * (2*q - 1) := Nat.add_le_add hh ht
        _ = (L :: rest).length * (2*q - 1) := by
          rw [List.length_cons, Nat.add_mul, one_mul, Nat.add_comm]
    · intro X
      rw [show bohrControlledProgram (head ++ tail) X =
          bohrControlledProgram tail (bohrControlledProgram head X) by
            simp only [bohrControlledProgram, List.foldl_append]]
      rw [htail, hhead]
      rfl

/-- The arbitrary data block in the streaming decoder has an exact
mixed program, and the number of its charged controlled blocks is
bounded by the QR and Gray bills on that same register. -/
theorem bohr_streaming_mixed_control_word {q : ℕ} (hq : 0 < q)
    (A : Matrix (BohrBitWord q) (BohrBitWord q) ℂ) (hA : Aᴴ * A = 1) :
    ∃ word : List (BohrControlledInstruction q), word.length ≤ 4^q * (2*q - 1) ∧
      bohrControlledProgram word 1 = A := by
  obtain ⟨word, hlen, hword, hret⟩ := bohr_streaming_bit_word hq A hA
  obtain ⟨cs, hc, hcs⟩ := bohr_mixed_from_two_level word (fun L hL => (hword L hL).1)
  exact ⟨cs, hc.trans (Nat.mul_le_mul_right _ hlen), (hcs 1).trans hret⟩

#print axioms bohr_gray_two_level_control_word
#print axioms bohr_streaming_mixed_control_word

end SixBirdsBH.Replica.Gravitational
