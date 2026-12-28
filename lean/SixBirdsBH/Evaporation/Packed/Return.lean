import SixBirdsBH.Evaporation.Packed.Conjugation
import SixBirdsBH.Evaporation.PreparedEntropy

/-! UNCOMPILED P86 continuation. No compiler invocation or PASS is claimed.
The target is a numerical entropy return for the literal packed-update model,
not an entropy field or a caller-provided row-recognition predicate. The
original source can prepend any actual preparation; joining the CANONICAL
Python Bell preparation order remains a distinct subsequent source adapter.
-/
namespace SixBirdsBH.Evaporation.PackedConjugation
open SixBirdsBH.Evaporation SixBirdsBH.Certificates SixBirdsQGGR
open scoped BigOperators Matrix

/-- The valid production register invariant; phase normalization is handled
separately and does not require a Hermitian-input premise. -/
def Bounded (n : ℕ) (p : PackedPauli) : Prop := p.x < 2^n ∧ p.z < 2^n

theorem shifted_lowBit_bound (n x a b : ℕ) (hb : b < n) :
    lowBit x a <<< b < 2^n := by
  rw [lowBit_eq]
  cases h : x.testBit a
  · simp [h]
  · simpa [h, Nat.shiftLeft_eq] using Nat.pow_lt_pow_right (by decide : 1 < 2) hb

theorem singleRaw_bounded {n : ℕ} (g : SingleClifford) (a : Fin n) (p : PackedPauli)
    (hp : Bounded n p) : Bounded n (singleRaw g a.val p) := by
  have hmask : 1 <<< a.val < 2^n := by
    simpa [Nat.shiftLeft_eq] using Nat.pow_lt_pow_right (by decide : 1 < 2) a.isLt
  have hshift := shifted_lowBit_bound n p.x a.val a.val a.isLt
  cases g with
  | h =>
    change (if lowBit p.x a.val ≠ lowBit p.z a.val then p.x ^^^ (1 <<< a.val) else p.x) < 2^n ∧
      (if lowBit p.x a.val ≠ lowBit p.z a.val then p.z ^^^ (1 <<< a.val) else p.z) < 2^n
    split
    · exact ⟨Nat.xor_lt_two_pow hp.1 hmask, Nat.xor_lt_two_pow hp.2 hmask⟩
    · exact hp
  | s => exact ⟨hp.1, Nat.xor_lt_two_pow hp.2 hshift⟩
  | sdg => exact ⟨hp.1, Nat.xor_lt_two_pow hp.2 hshift⟩
  | x => exact hp
  | z => exact hp

theorem conjugate_bounded {n : ℕ} (g : CliffordGate (Fin n)) (p : PackedPauli)
    (hp : Bounded n p) : Bounded n (conjugate g p) := by
  cases g with
  | single sg a => exact singleRaw_bounded sg a p hp
  | cx c t h =>
    exact ⟨Nat.xor_lt_two_pow hp.1 (shifted_lowBit_bound n p.x c.val t.val t.isLt),
      Nat.xor_lt_two_pow hp.2 (shifted_lowBit_bound n p.z t.val c.val c.isLt)⟩

theorem after_bounded {n : ℕ} (word : List (CliffordGate (Fin n))) (p : PackedPauli)
    (hp : Bounded n p) : Bounded n (after word p) := by
  induction word generalizing p with
  | nil => exact hp
  | cons g gs ih => exact ih _ (conjugate_bounded g p hp)

theorem initialZ_bounded {n : ℕ} (q : Fin n) : Bounded n (initialZ q) := by
  constructor
  · exact Nat.two_pow_pos n
  · simpa [initialZ, Nat.shiftLeft_eq] using Nat.pow_lt_pow_right (by decide : 1 < 2) q.isLt

noncomputable section
variable {R B : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

/-- At a cut, the computed original physical rows are reindexed, not replaced
by ideal signedTableau rows. Their full phases survive this operation. -/
def cutRows {n : ℕ} (cut : Fin n ≃ (R ⊕ B))
    (word : List (CliffordGate (Fin n))) (w : R ⊕ B) : Pauli (R ⊕ B) :=
  (rows word (cut.symm w)).relabel cut

theorem zGenerator_relabel {W V : Type*} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (e : W ≃ V) (w : W) :
    (zGenerator w).relabel e = zGenerator (e w) := by
  apply Pauli.ext_labels
  · rfl
  · intro q; rfl
  · intro q
    by_cases h : e.symm q = w
    · have hq : q = e w := (e.symm_apply_eq).mp h
      subst q
      simp [zGenerator, zPauli, coefficientEquiv, Pauli.relabel]
    · have hq : q ≠ e w := fun he => h (by simp [he])
      simp [zGenerator, zPauli, coefficientEquiv, Pauli.relabel, h, hq]

theorem cutRows_recognized {n : ℕ} (cut : Fin n ≃ (R ⊕ B))
    (word : List (CliffordGate (Fin n))) (w : R ⊕ B) :
    cliffordCircuitMatrix (word.map (CliffordGate.map cut.toEmbedding)) *
      (zGenerator w).matrix *
      (cliffordCircuitMatrix (word.map (CliffordGate.map cut.toEmbedding)))ᴴ =
        (cutRows cut word w).matrix := by
  rw [cliffordWord_map_equiv]
  apply conjugate_relabel cut
  rw [zGenerator_relabel]
  have h := after_matrix word (initialZ (cut.symm w))
  rw [initialZ_decode] at h
  exact h

/-- Already returns the actual quantum reduced density, not an abstract
entropy label, for every source word and named physical cut. -/
theorem cut_entropy_finrank {n : ℕ} (cut : Fin n ≃ (R ⊕ B))
    (word : List (CliffordGate (Fin n))) :
    renyiTwoBits (evolvedAtCut cut word (basisState (zeroWord (Fin n)))).marginalRight =
      (Fintype.card R - (n - Module.finrank (ZMod 2) (generatorRowSpan (cutRows cut word))) : ℕ) := by
  have h := stabilizerRadiation_generator_rank
    (word.map (CliffordGate.map cut.toEmbedding)) (cutRows cut word) (cutRows_recognized cut word)
  rw [stabilizerRadiation_at_cut] at h
  have hn : Fintype.card (R ⊕ B) = n := (Fintype.card_congr cut).symm.trans (Fintype.card_fin n)
  simpa [hn] using h

/-- Literal production complement restriction: n X positions, then n Z
positions, with radiation bits zeroed rather than silently compacted. -/
def physicalRows {n : ℕ} (mask : ℕ) (word : List (CliffordGate (Fin n))) (q : Fin n) : ℕ :=
  let p := after word (initialZ q)
  physicalRestriction n mask p.x p.z

/-- Full-matrix recognition above yields equality of typed and computed
binary labels without assuming any claimed state or entropy. -/
theorem cutRows_bits {n : ℕ} (cut : Fin n ≃ (R ⊕ B))
    (word : List (CliffordGate (Fin n))) (w : R ⊕ B) :
    (signedTableau (word.map (CliffordGate.map cut.toEmbedding)) w).x = (cutRows cut word w).x ∧
    (signedTableau (word.map (CliffordGate.map cut.toEmbedding)) w).z = (cutRows cut word w).z := by
  apply Pauli.bits_of_matrix_eq
  rw [← signedTableau_recognized, cutRows_recognized]

/-- Actual raw restriction rows supply the checker's bit equalities.
No bit, row-span, matrix or desired entropy premise appears in this lemma. -/
theorem physicalRows_bits {n : ℕ} (mask : ℕ)
    (word : List (CliffordGate (Fin n))) (i j : Fin n) :
    (physicalRows mask word i).testBit j.val =
      paddedX (physicalOrder n mask)
        (signedTableau (word.map (CliffordGate.map (physicalOrder n mask).symm.toEmbedding))
          ((physicalOrder n mask).symm i)) j ∧
    (physicalRows mask word i).testBit (n + j.val) =
      paddedZ (physicalOrder n mask)
        (signedTableau (word.map (CliffordGate.map (physicalOrder n mask).symm.toEmbedding))
          ((physicalOrder n mask).symm i)) j := by
  let cut := (physicalOrder n mask).symm
  have hbits := cutRows_bits cut word (cut i)
  have hp := after_bounded word (initialZ i) (initialZ_bounded i)
  constructor
  · rw [physicalRows, physicalRestriction_x]
    unfold paddedX
    rw [hbits.1]
    cases hm : mask.testBit j.val <;> cases hi : mask.testBit i.val <;>
      simp [cutRows, rows, decode, Pauli.relabel, cut, physicalOrder,
        Equiv.sumCompl, hm, hi]
  · rw [physicalRows, physicalRestriction_z n mask _ _ hp.1]
    unfold paddedZ
    rw [hbits.2]
    cases hm : mask.testBit j.val <;> cases hi : mask.testBit i.val <;>
      simp [cutRows, rows, decode, Pauli.relabel, cut, physicalOrder,
        Equiv.sumCompl, hm, hi]

theorem physicalRows_bound {n : ℕ} (mask : ℕ)
    (word : List (CliffordGate (Fin n))) (q : Fin n) :
    physicalRows mask word q < 2^(n+n) := by
  have hp := after_bounded word (initialZ q) (initialZ_bounded q)
  exact physicalRestriction_bound n mask _ _ hp.1 hp.2

/-- Desired original simulator readout, obtained through the proved integer
rank routine, actual mask bits, and the actual signed source word. The mask
may have high bits: cuts depend only on its n low bits; external certificates
separately reject high mask bits as already proved in PhysicalInput. -/
theorem physical_entropy_packedRank {n : ℕ} (mask : ℕ)
    (word : List (CliffordGate (Fin n))) :
    renyiTwoBits (physicalRadiation mask word) =
      (Fintype.card (RadiationWires n mask) -
        (n - packedRank (n+n) (List.ofFn (physicalRows mask word))) : ℕ) := by
  let order := physicalOrder n mask
  let moved := word.map (CliffordGate.map order.symm.toEmbedding)
  have hcheck : checkPaddedCut order moved (physicalRows mask word)
      (Fintype.card (RadiationWires n mask) -
        (n - packedRank (n+n) (List.ofFn (physicalRows mask word)))) = true := by
    apply decide_eq_true
    exact ⟨physicalRows_bound mask word, physicalRows_bits mask word, rfl⟩
  have h := checkPaddedCut_sound order moved _ _ hcheck
  rw [stabilizerRadiation_at_cut] at h
  exact h

#print axioms conjugate_bounded
#print axioms after_bounded
#print axioms cutRows_recognized
#print axioms cut_entropy_finrank
#print axioms physicalRows_bits
#print axioms physical_entropy_packedRank
end
end SixBirdsBH.Evaporation.PackedConjugation
