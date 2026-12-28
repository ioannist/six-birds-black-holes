import SixBirdsBH.Evaporation.PackedNormalizerFrames.Codec

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Evaporation.PackedNormalizerFrames
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Certificates
open SixBirdsBH.Evaporation.PackedConjugation
open SixBirdsBH.Evaporation.NormalizerFrames SixBirdsBH.Evaporation.GeneratorFaithfulness

/-- Explicit P92 interleaving; NOT a Fintype/equivFin enumeration. -/
def interleavedIndex (n : ℕ) : FrameIndex (Fin n) ≃ Fin (2*n) :=
  ((Equiv.prodComm Bool (Fin n)).trans
    (Equiv.prodCongr (Equiv.refl (Fin n)) finTwoEquiv.symm)).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)))

theorem interleavedIndex_value (n : ℕ) (i : FrameIndex (Fin n)) :
    (interleavedIndex n i).val=2*i.2.val+i.1.toNat := by
  rcases i with ⟨b,q⟩
  cases b <;> simp [interleavedIndex,finProdFinEquiv,finTwoEquiv,Nat.add_comm]

theorem interleavedIndex_wire (n : ℕ) (j : Fin (2*n)) :
    ((interleavedIndex n).symm j).2.val=j.val/2 := by
  have h := interleavedIndex_value n ((interleavedIndex n).symm j)
  rw [Equiv.apply_symm_apply] at h
  cases hb:((interleavedIndex n).symm j).1 <;> simp [hb] at h <;> omega

theorem interleavedIndex_axis (n : ℕ) (j : Fin (2*n)) :
    ((interleavedIndex n).symm j).1.toNat=j.val%2 := by
  have h := interleavedIndex_value n ((interleavedIndex n).symm j)
  rw [Equiv.apply_symm_apply] at h
  cases hb:((interleavedIndex n).symm j).1 <;> simp [hb] at h ⊢ <;> omega

def PackedFrame (n : ℕ) := Fin (2*n)→CanonicalRow n

def decodeFrame {n : ℕ} (F : PackedFrame n) : FrameIndex (Fin n)→Pauli (Fin n) :=
  fun i=>decodeRow (F (interleavedIndex n i))
def encodeFrame {n : ℕ} (rows : FrameIndex (Fin n)→Pauli (Fin n)) : PackedFrame n :=
  fun j=>encodeRow (rows ((interleavedIndex n).symm j))

def packedFrameEquiv (n : ℕ) : PackedFrame n ≃ (FrameIndex (Fin n)→Pauli (Fin n)) where
  toFun := decodeFrame
  invFun := encodeFrame
  left_inv F := by funext j; simp [encodeFrame,decodeFrame,encode_decodeRow]
  right_inv rows := by funext i; simp [encodeFrame,decodeFrame,decode_encodeRow]

def oneMask {n : ℕ} (q : Fin n) : Fin (2^n) :=
  ⟨1 <<< q.val,by simpa [Nat.shiftLeft_eq] using Nat.pow_lt_pow_right (by decide : 1<2) q.isLt⟩

def packedInputAxis {n : ℕ} (i : FrameIndex (Fin n)) : CanonicalRow n :=
  if i.1 then ⟨0,oneMask i.2,0⟩ else ⟨oneMask i.2,0,0⟩

def initialPackedFrame (n : ℕ) : PackedFrame n :=
  fun j=>packedInputAxis ((interleavedIndex n).symm j)

theorem packedInputAxis_decode {n : ℕ} (i : FrameIndex (Fin n)) :
    decodeRow (packedInputAxis i)=inputAxis i := by
  rcases i with ⟨b,q⟩
  cases b <;> apply Pauli.ext_labels
  all_goals try {exact phaseOfInt_canonical 0}
  all_goals intro w; by_cases hw:w=q
  all_goals simp [packedInputAxis,decodeRow,decode,toRaw,oneMask,inputAxis,inputX,inputZ,
    Nat.shiftLeft_eq,Nat.testBit_two_pow,hw,Fin.val_inj,eq_comm]

theorem decode_initialPackedFrame (n : ℕ) : decodeFrame (initialPackedFrame n)=inputAxis := by
  funext i
  simp [decodeFrame,initialPackedFrame,packedInputAxis_decode]

theorem empty_packedFrame_subsingleton : Subsingleton (PackedFrame 0) := by
  constructor
  intro F G
  funext i
  exact i.elim0

#print axioms interleavedIndex_value
#print axioms interleavedIndex_wire
#print axioms interleavedIndex_axis
#print axioms packedInputAxis_decode
#print axioms decode_initialPackedFrame
#print axioms empty_packedFrame_subsingleton
end SixBirdsBH.Evaporation.PackedNormalizerFrames
