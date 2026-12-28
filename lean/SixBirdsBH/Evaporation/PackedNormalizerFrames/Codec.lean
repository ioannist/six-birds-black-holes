import SixBirdsBH.Evaporation.Packed.Return
import SixBirdsBH.Evaporation.UniformNormalizerChannels.Injectivity
import Mathlib.Data.BitVec

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Evaporation.PackedNormalizerFrames
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Certificates
open SixBirdsBH.Evaporation.PackedConjugation
open SixBirdsBH.Evaporation.UniformNormalizerChannels

def encodeBits {n : ℕ} (f : Fin n→Bool) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn f)).toNat

theorem encodeBits_bound {n : ℕ} (f : Fin n→Bool) : encodeBits f<2^n := by
  simpa [encodeBits] using (BitVec.ofBoolListLE (List.ofFn f)).isLt

theorem encodeBits_testBit {n : ℕ} (f : Fin n→Bool) (q : Fin n) :
    (encodeBits f).testBit q.val=f q := by
  change (BitVec.ofBoolListLE (List.ofFn f)).toNat.testBit q.val=f q
  rw [BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem (List.ofFn f) false (by simpa using q.isLt)]
  simp

theorem encodeBits_decode_bounded {n row : ℕ} (hr:row<2^n) :
    encodeBits (fun q : Fin n=>row.testBit q.val)=row := by
  apply packedVector_injective_bounded (encodeBits_bound _) hr
  funext q
  change bitValue ((encodeBits _).testBit q.val)=bitValue (row.testBit q.val)
  rw [encodeBits_testBit]

structure CanonicalRow (n : ℕ) where
  x : Fin (2^n)
  z : Fin (2^n)
  phase : Fin 4
  deriving DecidableEq, Fintype

def toRaw {n : ℕ} (p : CanonicalRow n) : PackedPauli :=
  ⟨p.x.val,p.z.val,(p.phase.val : ℤ)⟩

def decodeRow {n : ℕ} (p : CanonicalRow n) : Pauli (Fin n) := decode n (toRaw p)

def encodeRow {n : ℕ} (p : Pauli (Fin n)) : CanonicalRow n :=
  ⟨⟨encodeBits p.x,encodeBits_bound _⟩,⟨encodeBits p.z,encodeBits_bound _⟩,p.phaseIndex⟩

theorem phaseOfInt_canonical (r : Fin 4) : phaseOfInt (r.val : ℤ)=r := by
  apply Fin.ext
  simp only [phaseOfInt]
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast r.isLt)]
  simp

theorem decode_encodeRow {n : ℕ} (p : Pauli (Fin n)) : decodeRow (encodeRow p)=p := by
  apply Pauli.ext_labels
  · exact phaseOfInt_canonical p.phaseIndex
  · intro q; exact encodeBits_testBit p.x q
  · intro q; exact encodeBits_testBit p.z q

theorem encode_decodeRow {n : ℕ} (p : CanonicalRow n) : encodeRow (decodeRow p)=p := by
  cases p with
  | mk x z r =>
    simp only [encodeRow,decodeRow,decode,toRaw,phaseOfInt_canonical]
    have hx := encodeBits_decode_bounded x.isLt
    have hz := encodeBits_decode_bounded z.isLt
    simp only [hx,hz]

/-- Canonical bounded masks AND the full phase correspond bijectively to the
actual signed Pauli, including four scalar phases when n=0. -/
def canonicalRowEquiv (n : ℕ) : CanonicalRow n ≃ Pauli (Fin n) where
  toFun := decodeRow
  invFun := encodeRow
  left_inv := encode_decodeRow
  right_inv := decode_encodeRow

theorem canonicalRow_matrix_injective (n : ℕ) :
    Function.Injective (fun p : CanonicalRow n=>(decodeRow p).matrix) := by
  intro p q h
  exact (canonicalRowEquiv n).injective (pauli_matrix_injective h)

/-- n=0 has four ROW phases, not four valid empty frames or channels. -/
theorem zero_row_phase_distinct (r s : Fin 4) (h:r≠s) :
    (decodeRow (CanonicalRow.mk (0 : Fin (2^0)) 0 r)).matrix≠
      (decodeRow (CanonicalRow.mk (0 : Fin (2^0)) 0 s)).matrix := by
  intro he
  have hp := canonicalRow_matrix_injective 0 he
  exact h (congrArg CanonicalRow.phase hp)

#print axioms encodeBits_testBit
#print axioms encodeBits_decode_bounded
#print axioms decode_encodeRow
#print axioms encode_decodeRow
#print axioms canonicalRow_matrix_injective
#print axioms zero_row_phase_distinct
end SixBirdsBH.Evaporation.PackedNormalizerFrames
