import SixBirdsBH.Evaporation.PackedNormalizerFrames.Order
import Mathlib.Data.Nat.Size
import Mathlib.Data.List.Count

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Evaporation.PackedNormalizerFrames
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Certificates
open SixBirdsBH.Evaporation.PackedConjugation
open SixBirdsBH.Evaporation.NormalizerFrames
open SixBirdsBH.Decoding.PartialCut

/-- Raw population count of a natural binary representation, independent of
Pauli decode, matrix recognition, or the target validity predicate. -/
def popCount (r : ℕ) : ℕ := r.bits.count true

theorem popCount_bit (b : Bool) (r : ℕ) :
    popCount (Nat.bit b r)=popCount r+b.toNat := by
  by_cases hr:r=0
  · subst r; cases b <;> simp [popCount,Nat.bit]
  · rw [popCount,Nat.bits_append_bit r b (by intro h;exact (hr h).elim)]
    cases b <;> simp [popCount,Nat.add_comm]

/-- Exact all-width bit-count law; high bits are excluded by the actual bound. -/
theorem popCount_bounded_sum {n r : ℕ} (hr:r<2^n) :
    popCount r=∑q : Fin n,(r.testBit q.val).toNat := by
  induction n generalizing r with
  | zero =>
    have h:r=0 := by simpa using hr
    subst r; simp [popCount]
  | succ n ih =>
    cases r using Nat.bitCasesOn with
    | bit b r =>
      have hrr:r<2^n := by
        cases b <;> simp only [Nat.bit_val,Bool.toNat_false,Bool.toNat_true,Nat.pow_succ] at hr <;> omega
      rw [popCount_bit,ih hrr,Fin.sum_univ_succ]
      simp only [Fin.val_zero,Fin.val_succ,Nat.testBit_bit_zero,Nat.testBit_bit_succ]
      omega

theorem decodeRow_phase {n : ℕ} (p : CanonicalRow n) : (decodeRow p).phaseIndex=p.phase :=
  phaseOfInt_canonical p.phase

theorem overlap_decodeRow {n : ℕ} (p : CanonicalRow n) :
    overlapCount (decodeRow p)=popCount (p.x.val &&& p.z.val) := by
  have hb : p.x.val &&& p.z.val<2^n := lt_of_le_of_lt Nat.and_le_left p.x.isLt
  rw [popCount_bounded_sum hb]
  simp only [overlapCount,Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  simp only [decodeRow,decode,toRaw,Nat.testBit_and]
  have hh (b : Bool) : (if b=true then 1 else 0 : ℕ)=b.toNat := by cases b <;> rfl
  exact hh _

def packedPairing {n : ℕ} (p q : CanonicalRow n) : ℕ :=
  (popCount (p.x.val &&& q.z.val)+popCount (p.z.val &&& q.x.val))%2

theorem bitValue_and (b c : Bool) :
    bitValue b*bitValue c=((b && c).toNat : ZMod 2) := by
  cases b <;> cases c <;> rfl

theorem pairing_decodeRow_cast {n : ℕ} (p q : CanonicalRow n) :
    labelPairing (decodeRow p).binary (decodeRow q).binary=
      ((popCount (p.x.val &&& q.z.val)+popCount (p.z.val &&& q.x.val)) : ZMod 2) := by
  have hb1 : p.x.val &&& q.z.val<2^n := lt_of_le_of_lt Nat.and_le_left p.x.isLt
  have hb2 : p.z.val &&& q.x.val<2^n := lt_of_le_of_lt Nat.and_le_left p.z.isLt
  rw [popCount_bounded_sum hb1,popCount_bounded_sum hb2]
  simp only [labelPairing_apply,dotProduct,Pauli.binary,decodeRow,decode,toRaw,
    Nat.cast_add,Nat.cast_sum,Nat.testBit_and,bitValue_and]

theorem pairing_decodeRow {n : ℕ} (p q : CanonicalRow n) :
    (labelPairing (decodeRow p).binary (decodeRow q).binary).val=packedPairing p q := by
  rw [pairing_decodeRow_cast,←Nat.cast_add]
  exact ZMod.val_natCast _ _

/-- P92's sign-lift formula gives exactly one sign bit for each canonical
Hermitian phase. This is stronger than merely choosing some parity witness. -/
theorem phase_lift_iff_parity (c : ℕ) (r : Fin 4) :
    r.val%2=c%2 ↔ ∃!s : Fin 2,r.val=(c+2*s.val)%4 := by
  have hc:c%4<4 := Nat.mod_lt _ (by decide)
  constructor
  · intro h
    have hr := r.isLt
    have hh : r.val=c%4 ∨ r.val=(c+2)%4 := by omega
    have hs : ∃s : Fin 2,r.val=(c+2*s.val)%4 := by
      rcases hh with hh|hh
      · exact ⟨0,by simpa using hh⟩
      · exact ⟨1,by simpa using hh⟩
    obtain ⟨s,hs⟩ := hs
    refine ⟨s,hs,?_⟩
    intro t ht
    apply Fin.ext
    have hslt := s.isLt
    have htlt := t.isLt
    omega
  · rintro ⟨s,hs,hu⟩
    omega

#print axioms popCount_bit
#print axioms popCount_bounded_sum
#print axioms overlap_decodeRow
#print axioms pairing_decodeRow
#print axioms phase_lift_iff_parity
end SixBirdsBH.Evaporation.PackedNormalizerFrames
