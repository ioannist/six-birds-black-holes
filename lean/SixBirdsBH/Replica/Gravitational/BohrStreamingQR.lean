import SixBirdsBH.Replica.Gravitational.BohrStreamingGivens

/-! Literal diagonalization program for a unitary on the charged data
register. Only the displayed two-level operations are used. -/
noncomputable section
open Matrix Finset
open scoped BigOperators Matrix

namespace SixBirdsBH.Replica.Gravitational

private theorem bohr_two_level_program_gram {B J : Type*} [Fintype B] [DecidableEq B]
    (word : List (BohrTwoLevelInstruction B))
    (hw : ∀ L ∈ word, (bohrTwoLevelOperator L)ᴴ * bohrTwoLevelOperator L = 1) (A : Matrix B J ℂ) :
    (bohrTwoLevelProgram word A)ᴴ * bohrTwoLevelProgram word A = Aᴴ * A := by
  induction word generalizing A with
  | nil => rfl
  | cons L rest ih =>
    let M := bohrTwoLevelOperator L
    change (bohrTwoLevelProgram rest (M * A))ᴴ * bohrTwoLevelProgram rest (M * A) = Aᴴ * A
    rw [ih (fun L hL => hw L (List.mem_cons_of_mem _ hL)), Matrix.conjTranspose_mul]
    have hM : Mᴴ * M = 1 := hw L List.mem_cons_self
    calc
      _ = Aᴴ * (Mᴴ * M) * A := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hM, Matrix.mul_one]

private theorem bohr_qr_prior_row_zero {B : Type*} [Fintype B] [DecidableEq B]
    (A : Matrix B B ℂ) (hA : Aᴴ * A = 1) {i j : B} (hij : i ≠ j)
    (hcol : ∀ k, k ≠ i → A k i = 0) : A i j = 0 := by
  have hnorm := congrArg (fun M : Matrix B B ℂ => M i i) hA
  change (Aᴴ * A) i i = (1 : Matrix B B ℂ) i i at hnorm
  rw [Matrix.mul_apply, Finset.sum_eq_single i, Matrix.one_apply_eq] at hnorm
  · have horth := congrArg (fun M : Matrix B B ℂ => M i j) hA
    change (Aᴴ * A) i j = (1 : Matrix B B ℂ) i j at horth
    rw [Matrix.mul_apply, Finset.sum_eq_single i, Matrix.one_apply_ne hij] at horth
    · have hne : Aᴴ i i ≠ 0 := fun h => by
        simp only [Matrix.conjTranspose_apply, Complex.star_def] at h hnorm
        rw [h, zero_mul] at hnorm
        exact zero_ne_one hnorm
      exact (mul_eq_zero.mp horth).resolve_left hne
    · intro k _ hk
      simp [Matrix.conjTranspose_apply, hcol k hk]
    · simp
  · intro k _ hk
    simp [hcol k hk]
  · simp

def bohrGivensQRPrefix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ℕ → List (BohrTwoLevelInstruction (Fin N))
  | 0 => []
  | count + 1 =>
    let start := bohrGivensQRPrefix A count
    if h : count < N then
      let pivot : Fin N := ⟨count, h⟩
      let rows := (univ.filter (fun i : Fin N => pivot < i)).toList
      start ++ bohrGivensColumn pivot pivot rows (bohrTwoLevelProgram start A)
    else start

private theorem bohr_qr_prefix_invariant {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : Aᴴ * A = 1) (count : ℕ) (hcount : count ≤ N) :
    let W := bohrGivensQRPrefix A count
    let R := bohrTwoLevelProgram W A
    (∀ L ∈ W, (bohrTwoLevelOperator L)ᴴ * bohrTwoLevelOperator L = 1) ∧
      (∀ j : Fin N, j.val < count → ∀ i, i ≠ j → R i j = 0) ∧
      W.length ≤ count * (N - 1) := by
  induction count with
  | zero => simp [bohrGivensQRPrefix]
  | succ count ih =>
    have hlt : count < N := by omega
    let x : Fin N := ⟨count, hlt⟩
    let W := bohrGivensQRPrefix A count
    let R := bohrTwoLevelProgram W A
    let rows := (univ.filter (fun i : Fin N => x < i)).toList
    let trail := bohrGivensColumn x x rows R
    obtain ⟨hWu, hWdone, hWlen⟩ := ih (by omega)
    change (∀ L ∈ W, (bohrTwoLevelOperator L)ᴴ * bohrTwoLevelOperator L = 1) at hWu
    change (∀ j : Fin N, j.val < count → ∀ i, i ≠ j → R i j = 0) at hWdone
    change W.length ≤ count * (N - 1) at hWlen
    have hx : x ∉ rows := by simp [rows]
    have hr (i : Fin N) : i ∈ rows ↔ x < i := by simp [rows]
    obtain ⟨hlen, hu, hbelow, hout, hprevious⟩ := bohr_givens_column_program x x rows hx R
    have he : bohrGivensQRPrefix A (count + 1) = W ++ trail := by
      simp only [bohrGivensQRPrefix, dif_pos hlt]
      rfl
    rw [he]
    have hexec : bohrTwoLevelProgram (W ++ trail) A = bohrTwoLevelProgram trail R := by
      simp only [bohrTwoLevelProgram, List.foldl_append, R]
    refine ⟨?_, ?_, ?_⟩
    · intro L hL
      exact (List.mem_append.mp hL).elim (hWu L) (hu L)
    · rw [hexec]
      intro j hj i hij
      by_cases hjx : j = x
      · subst j
        by_cases hi : x < i
        · exact hbelow i ((hr i).mpr hi)
        · have hil : i.val < count := by
            change ¬x.val < i.val at hi
            have hv : i.val ≠ x.val := fun he => hij (Fin.ext he)
            have hxv : x.val = count := rfl
            omega
          rw [hout i hij (fun h => hi ((hr i).mp h)) x]
          have hRu : Rᴴ * R = 1 := (bohr_two_level_program_gram W hWu A).trans hA
          exact bohr_qr_prior_row_zero R hRu hij (hWdone i hil)
      · have hjlt : j.val < count := by
          have hv : j.val ≠ x.val := fun he => hjx (Fin.ext he)
          have hxv : x.val = count := rfl
          omega
        have hprevRows (r : Fin N) (hr' : r ∈ rows) : R r j = 0 := by
          apply hWdone j hjlt r
          intro he
          subst r
          have hv : x.val < j.val := (hr j).mp hr'
          have hxv : x.val = count := rfl
          omega
        rw [hprevious j (hWdone j hjlt x (Ne.symm hjx)) hprevRows i]
        exact hWdone j hjlt i hij
    · have hrows : rows.length ≤ N - 1 := by
        have hsubset : univ.filter (fun i : Fin N => x < i) ⊆ univ.erase x := by
          intro i hi
          have hi' := (Finset.mem_filter.mp hi).2
          simp [ne_of_gt hi']
        have hc := Finset.card_le_card hsubset
        simpa [rows, Finset.card_erase_of_mem (Finset.mem_univ x)] using hc
      change trail.length = rows.length at hlen
      rw [List.length_append, hlen, Nat.succ_mul]
      omega

/-- Every data-register unitary reaches an exact diagonal by at most
(N(N-1)) literal two-level Givens instructions. Up to (N) one-state
phases therefore fit the (N^2) budget used by the native receiver. -/
theorem bohr_streaming_qr_diagonal {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : Aᴴ * A = 1) :
    let W := bohrGivensQRPrefix A N
    let R := bohrTwoLevelProgram W A
    (∀ L ∈ W, (bohrTwoLevelOperator L)ᴴ * bohrTwoLevelOperator L = 1) ∧
      R = diagonal (fun i => R i i) ∧ Rᴴ * R = 1 ∧ W.length + N ≤ N ^ 2 := by
  intro W R
  obtain ⟨hu, hd, hlen⟩ := bohr_qr_prefix_invariant A hA N le_rfl
  refine ⟨hu, ?_, (bohr_two_level_program_gram W hu A).trans hA, ?_⟩
  · ext i j
    by_cases h : i = j
    · subst j; simp
    · rw [Matrix.diagonal_apply_ne _ h]
      exact hd j j.isLt i h
  · change W.length ≤ N * (N - 1) at hlen
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [W, bohrGivensQRPrefix]
    · have he : N - 1 + 1 = N := by omega
      calc
        _ ≤ N * (N - 1) + N := Nat.add_le_add_right hlen _
        _ = N * (N - 1 + 1) := by ring
        _ = _ := by rw [he, pow_two]

private theorem bohr_givens_column_instructions {B J : Type*} [Fintype B] [DecidableEq B]
    (x : B) (j : J) (rows : List B) (hx : x ∉ rows) (A : Matrix B J ℂ) :
    ∀ L ∈ bohrGivensColumn x j rows A, L.1 ≠ L.2.1 ∧ L.2.2ᴴ * L.2.2 = 1 := by
  induction rows generalizing A with
  | nil => simp [bohrGivensColumn]
  | cons y ys ih =>
    intro L hL
    rw [bohrGivensColumn] at hL
    rcases List.mem_cons.mp hL with rfl | hL
    · exact ⟨fun h => hx (List.mem_cons.mpr (Or.inl h)), (bohr_givens_annihilation _ _).1⟩
    · exact ih (fun h => hx (List.mem_cons_of_mem _ h)) _ L hL

private theorem bohr_givens_qr_blocks {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) :
    ∀ L ∈ bohrGivensQRPrefix A k, L.1 ≠ L.2.1 ∧ L.2.2ᴴ * L.2.2 = 1 := by
  induction k with
  | zero => simp [bohrGivensQRPrefix]
  | succ k ih =>
    intro L hL
    rw [bohrGivensQRPrefix] at hL
    split at hL
    · rcases List.mem_append.mp hL with hL | hL
      · exact ih L hL
      · exact bohr_givens_column_instructions _ _ _ (by simp) _ L hL
    · exact ih L hL

private def bohrTwoLevelAdjoint {B : Type*} (L : BohrTwoLevelInstruction B) :
    BohrTwoLevelInstruction B := (L.1, L.2.1, L.2.2ᴴ)

private theorem bohr_inverse_program {B J : Type*} [Fintype B] [DecidableEq B]
    (word : List (BohrTwoLevelInstruction B)) (hpair : ∀ L ∈ word, L.1 ≠ L.2.1)
    (hu : ∀ L ∈ word, (bohrTwoLevelOperator L)ᴴ * bohrTwoLevelOperator L = 1)
    (A : Matrix B J ℂ) :
    bohrTwoLevelProgram (word.reverse.map bohrTwoLevelAdjoint) (bohrTwoLevelProgram word A) = A := by
  induction word generalizing A with
  | nil => rfl
  | cons L rest ih =>
    have hL : bohrTwoLevelOperator (bohrTwoLevelAdjoint L) = (bohrTwoLevelOperator L)ᴴ :=
      (bohr_two_level_adjoint _ _ (hpair L List.mem_cons_self) _).symm
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    rw [show ∀ (start finish : List (BohrTwoLevelInstruction B)) (M : Matrix B J ℂ),
        bohrTwoLevelProgram (start ++ finish) M =
          bohrTwoLevelProgram finish (bohrTwoLevelProgram start M) by
        intro start finish M
        simp only [bohrTwoLevelProgram, List.foldl_append]]
    change bohrTwoLevelOperator (bohrTwoLevelAdjoint L) *
      bohrTwoLevelProgram (rest.reverse.map bohrTwoLevelAdjoint)
        (bohrTwoLevelProgram rest (bohrTwoLevelOperator L * A)) = A
    rw [ih (fun M hm => hpair M (List.mem_cons_of_mem _ hm))
      (fun M hm => hu M (List.mem_cons_of_mem _ hm)), hL, ← Matrix.mul_assoc,
      hu L List.mem_cons_self, Matrix.one_mul]

private def bohrPhaseCompanion {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : Fin N :=
  if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

private theorem bohr_phase_companion_ne {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    i ≠ bohrPhaseCompanion hN i := by
  intro h
  have hv := congrArg Fin.val h
  by_cases hi : i.val = 0 <;> simp [bohrPhaseCompanion, hi] at hv

private def bohrOnePhase {N : ℕ} (hN : 2 ≤ N) (phase : Fin N → ℂ) (i : Fin N) :
    BohrTwoLevelInstruction (Fin N) :=
  (i, bohrPhaseCompanion hN i, diagonal (fun k : Fin 2 => if k = 0 then phase i else 1))

private theorem bohr_one_phase_operator {N : ℕ} (hN : 2 ≤ N) (phase : Fin N → ℂ) (i : Fin N) :
    bohrTwoLevelOperator (bohrOnePhase hN phase i) =
      diagonal (fun j => if j = i then phase i else 1) := by
  have hi := bohr_phase_companion_ne hN i
  ext r s
  by_cases hr : r = i
  · subst r
    by_cases hs : s = i
    · subst s; simp [bohrTwoLevelOperator, bohrOnePhase, bohrGrayTwoLevel]
    · simp [bohrTwoLevelOperator, bohrOnePhase, bohrGrayTwoLevel, hs, Ne.symm hs]
  · by_cases hr' : r = bohrPhaseCompanion hN i
    · subst r
      by_cases hs : s = bohrPhaseCompanion hN i
      · subst s; simp [bohrTwoLevelOperator, bohrOnePhase, bohrGrayTwoLevel, Ne.symm hi]
      · simp [bohrTwoLevelOperator, bohrOnePhase, bohrGrayTwoLevel, hs, Ne.symm hi, Ne.symm hs]
    · simp [bohrTwoLevelOperator, bohrOnePhase, bohrGrayTwoLevel, hr, hr', Matrix.diagonal]

private theorem bohr_phases_on_diagonal {N : ℕ} (hN : 2 ≤ N) (phase : Fin N → ℂ)
    (rows : List (Fin N)) (hrows : rows.Nodup) (input : Fin N → ℂ) :
    bohrTwoLevelProgram (rows.map (bohrOnePhase hN phase)) (diagonal input) =
      diagonal (fun i => (if i ∈ rows then phase i else 1) * input i) := by
  induction rows generalizing input with
  | nil => simp [bohrTwoLevelProgram]
  | cons i rows ih =>
    obtain ⟨hi, hrows⟩ := List.nodup_cons.mp hrows
    change bohrTwoLevelProgram (rows.map (bohrOnePhase hN phase))
      (bohrTwoLevelOperator (bohrOnePhase hN phase i) * diagonal input) = _
    rw [bohr_one_phase_operator, Matrix.diagonal_mul_diagonal, ih hrows]
    congr 1
    funext j
    by_cases hj : j = i
    · subst j; simp [hi]
    · by_cases hm : j ∈ rows <;> simp [hm, hj]

/-- Every full data-register unitary is the exact chronological action
of at most (N^2) two-level instructions, with its one-state phases
included. The output is a concrete word on the original basis. -/
theorem bohr_streaming_two_level_word {N : ℕ} (hN : 2 ≤ N) (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : Aᴴ * A = 1) :
    ∃ word : List (BohrTwoLevelInstruction (Fin N)), word.length ≤ N ^ 2 ∧
      (∀ L ∈ word, L.1 ≠ L.2.1 ∧ L.2.2ᴴ * L.2.2 = 1) ∧
      bohrTwoLevelProgram word (1 : Matrix (Fin N) (Fin N) ℂ) = A := by
  let W := bohrGivensQRPrefix A N
  let R := bohrTwoLevelProgram W A
  let phase (i : Fin N) := R i i
  let P := (univ.toList : List (Fin N)).map (bohrOnePhase hN phase)
  let undo := W.reverse.map bohrTwoLevelAdjoint
  obtain ⟨hu, hd, hRu, hlen⟩ := bohr_streaming_qr_diagonal A hA
  have hblocks := bohr_givens_qr_blocks A N
  have hphase : bohrTwoLevelProgram P (1 : Matrix (Fin N) (Fin N) ℂ) = R := by
    dsimp only [P]
    rw [← Matrix.diagonal_one, bohr_phases_on_diagonal hN phase _ (Finset.nodup_toList _)]
    simpa [phase] using hd.symm
  have hlength : P.length = N := by simp [P]
  refine ⟨P ++ undo, ?_, ?_, ?_⟩
  · change W.length + N ≤ _ at hlen
    simpa [undo, hlength, Nat.add_comm] using hlen
  · intro L hL
    rcases List.mem_append.mp hL with hL | hL
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hL
      have hRdiag : (diagonal phase)ᴴ * diagonal phase = 1 := by
        have hR : Rᴴ * R = 1 := hRu
        rw [show R = diagonal phase from hd] at hR
        exact hR
      have hh := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) hRdiag
      have hi : star (phase i) * phase i = 1 := by
        simpa [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Pi.star_apply] using hh
      simp only [Complex.star_def] at hi
      refine ⟨bohr_phase_companion_ne hN i, ?_⟩
      simp only [bohrOnePhase, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext r s
      by_cases hr : r = s
      · subst s
        by_cases he : r = 0 <;> simp [he, hi, Pi.star_apply]
      · simp [Matrix.diagonal_apply_ne _ hr, Matrix.one_apply_ne hr]
    · obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hL
      have hm : M ∈ W := List.mem_reverse.mp hM
      obtain ⟨hneq, hM⟩ := hblocks M hm
      exact ⟨hneq, by simpa [bohrTwoLevelAdjoint] using mul_eq_one_comm.mp hM⟩
  · rw [show bohrTwoLevelProgram (P ++ undo) (1 : Matrix (Fin N) (Fin N) ℂ) =
      bohrTwoLevelProgram undo (bohrTwoLevelProgram P 1) by
        simp only [bohrTwoLevelProgram, List.foldl_append]]
    rw [hphase]
    exact bohr_inverse_program W (fun L hL => (hblocks L hL).1) hu A

private def bohrRelabelInstruction {B C : Type*} (e : B ≃ C) (L : BohrTwoLevelInstruction B) :
    BohrTwoLevelInstruction C := (e L.1, e L.2.1, L.2.2)

private theorem bohr_program_relabel {B C : Type*} [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C] (e : B ≃ C) (word : List (BohrTwoLevelInstruction B))
    (A : Matrix B B ℂ) :
    (bohrTwoLevelProgram (word.map (bohrRelabelInstruction e)) (A.submatrix e.symm e.symm)).submatrix e e =
      bohrTwoLevelProgram word A := by
  have hr (M : Matrix C C ℂ) (N : Matrix B B ℂ) (h : M.submatrix e e = N) :
      M = N.submatrix e.symm e.symm := by
    rw [← h, Matrix.submatrix_submatrix]
    simp
  induction word generalizing A with
  | nil => simp [bohrTwoLevelProgram, Matrix.submatrix_submatrix]
  | cons L rest ih =>
    have hL : bohrTwoLevelOperator (bohrRelabelInstruction e L) =
        (bohrTwoLevelOperator L).submatrix e.symm e.symm :=
      hr _ _ (bohr_gray_two_level_relabel e L.1 L.2.1 L.2.2)
    change (bohrTwoLevelProgram (rest.map (bohrRelabelInstruction e))
      (bohrTwoLevelOperator (bohrRelabelInstruction e L) * A.submatrix e.symm e.symm)).submatrix e e =
        bohrTwoLevelProgram rest (bohrTwoLevelOperator L * A)
    rw [hL, Matrix.submatrix_mul_equiv _ _ _ e.symm, ih]

/-- Assemble the exact two-level word on the binary packet register
itself, with (4^q) slots including phases. -/
theorem bohr_streaming_bit_word {q : ℕ} (hq : 0 < q)
    (A : Matrix (BohrBitWord q) (BohrBitWord q) ℂ) (hA : Aᴴ * A = 1) :
    ∃ word : List (BohrTwoLevelInstruction (BohrBitWord q)), word.length ≤ 4 ^ q ∧
      (∀ L ∈ word, L.1 ≠ L.2.1 ∧ L.2.2ᴴ * L.2.2 = 1) ∧
      bohrTwoLevelProgram word (1 : Matrix (BohrBitWord q) (BohrBitWord q) ℂ) = A := by
  have hcard : Fintype.card (BohrBitWord q) = 2 ^ q := by simp [BohrBitWord]
  let e : Fin (2 ^ q) ≃ BohrBitWord q := ((Fintype.equivFin _).trans (finCongr hcard)).symm
  let M := A.submatrix e e
  have hM : Mᴴ * M = 1 := by
    change (A.submatrix e e)ᴴ * A.submatrix e e = _
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e, hA,
      Matrix.submatrix_one_equiv]
  have hN : 2 ≤ 2 ^ q := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show (1 : ℕ) ≤ q from hq)
  obtain ⟨word, hlen, hops, hexec⟩ := bohr_streaming_two_level_word hN M hM
  refine ⟨word.map (bohrRelabelInstruction e), ?_, ?_, ?_⟩
  · rw [List.length_map]
    calc
      _ ≤ (2 ^ q) ^ 2 := hlen
      _ = 4 ^ q := by rw [← pow_mul, Nat.mul_comm q 2, pow_mul]; rfl
  · intro L hL
    obtain ⟨M, hM, he⟩ := List.mem_map.mp hL
    subst L
    have h := hops M hM
    exact ⟨fun he => h.1 (e.injective he), h.2⟩
  · have h := bohr_program_relabel e word (1 : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ)
    rw [Matrix.submatrix_one_equiv, hexec] at h
    ext i j
    have h' := congrArg (fun T : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ =>
      T (e.symm i) (e.symm j)) h
    simpa [M] using h'

#print axioms bohr_streaming_qr_diagonal
#print axioms bohr_streaming_two_level_word
#print axioms bohr_streaming_bit_word

end SixBirdsBH.Replica.Gravitational
