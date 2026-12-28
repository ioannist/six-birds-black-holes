import SixBirdsBH.Evaporation.PackedNormalizerFrames.Popcount

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Evaporation.PackedNormalizerFrames
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Certificates
open SixBirdsBH.Evaporation.PackedConjugation
open SixBirdsBH.Evaporation.NormalizerFrames
open SixBirdsBH.Decoding.PartialCut

def rawGram {n : ℕ} (i j : Fin (2*n)) : ℕ :=
  if i.val/2=j.val/2 ∧ i.val%2≠j.val%2 then 1 else 0

/-- Literal P92 construction predicate: nonzero integer rows, raw popcount
phase parity, and the strictly earlier-prefix Gram tests. -/
def PackedValid {n : ℕ} (F : PackedFrame n) : Prop :=
  (∀i,(F i).x.val≠0 ∨ (F i).z.val≠0) ∧
  (∀i,(F i).phase.val%2=popCount ((F i).x.val &&& (F i).z.val)%2) ∧
  ∀i j,j.val < i.val → packedPairing (F i) (F j)=(if i.val/2=j.val/2 then 1 else 0)

/-- Independently defined full raw matrix version of the same Gram test. -/
def PackedFullValid {n : ℕ} (F : PackedFrame n) : Prop :=
  (∀i,(F i).x.val≠0 ∨ (F i).z.val≠0) ∧
  (∀i,(F i).phase.val%2=popCount ((F i).x.val &&& (F i).z.val)%2) ∧
  ∀i j,packedPairing (F i) (F j)=rawGram i j

theorem packedPairing_self {n : ℕ} (p : CanonicalRow n) : packedPairing p p=0 := by
  simp only [packedPairing,Nat.and_comm p.z.val p.x.val]
  omega

theorem packedPairing_symm {n : ℕ} (p q : CanonicalRow n) : packedPairing p q=packedPairing q p := by
  simp [packedPairing,Nat.and_comm,Nat.add_comm]

theorem rawGram_symm {n : ℕ} (i j : Fin (2*n)) : rawGram i j=rawGram j i := by
  simp [rawGram,eq_comm,ne_comm]

theorem rawGram_distinct {n : ℕ} (i j : Fin (2*n)) (h:i≠j) :
    rawGram i j=(if i.val/2=j.val/2 then 1 else 0) := by
  have hv:i.val≠j.val := fun he=>h (Fin.ext he)
  by_cases he:i.val/2=j.val/2
  · have hm:i.val%2≠j.val%2 := by omega
    simp [rawGram,he,hm]
  · simp [rawGram,he]

theorem packedValid_iff_full {n : ℕ} (F : PackedFrame n) : PackedValid F ↔ PackedFullValid F := by
  constructor
  · rintro ⟨hn,hp,hg⟩
    refine ⟨hn,hp,?_⟩
    intro i j
    by_cases he:i=j
    · subst j; simp [packedPairing_self,rawGram]
    · rw [rawGram_distinct i j he]
      by_cases hl:j.val < i.val
      · exact hg i j hl
      · have hl':i.val < j.val := by have hv:i.val≠j.val := fun hv=>he (Fin.ext hv);omega
        rw [packedPairing_symm,hg j i hl']
        simp [eq_comm]
  · rintro ⟨hn,hp,hg⟩
    refine ⟨hn,hp,?_⟩
    intro i j hj
    rw [hg,rawGram_distinct i j (by intro he; subst j; omega)]

theorem rawGram_interleaved (n : ℕ) (i j : FrameIndex (Fin n)) :
    (axisGram i j).val=rawGram (interleavedIndex n i) (interleavedIndex n j) := by
  have hiw := interleavedIndex_wire n (interleavedIndex n i)
  have hjw := interleavedIndex_wire n (interleavedIndex n j)
  have hia := interleavedIndex_axis n (interleavedIndex n i)
  have hja := interleavedIndex_axis n (interleavedIndex n j)
  simp only [Equiv.symm_apply_apply] at hiw hjw hia hja
  have h1:(1 : ZMod 2).val=1 := by decide
  rw [rawGram,←hiw,←hjw,←hia,←hja]
  have hw:(i.2.val=j.2.val) ↔ i.2=j.2 := Fin.val_inj
  have hb:(i.1.toNat=j.1.toNat) ↔ i.1=j.1 := by cases i.1 <;> cases j.1 <;> simp
  simp only [axisGram,hw,hb]
  split_ifs <;> simp_all [h1]

theorem decodeRow_binary_zero {n : ℕ} (p : CanonicalRow n) :
    (decodeRow p).binary=0 ↔ p.x.val=0 ∧ p.z.val=0 := by
  constructor
  · intro h
    have hx : packedVector n p.x.val=0 := congrArg Prod.fst h
    have hz : packedVector n p.z.val=0 := congrArg Prod.snd h
    constructor
    · exact packedVector_injective_bounded p.x.isLt (Nat.two_pow_pos n) (by simpa using hx)
    · exact packedVector_injective_bounded p.z.isLt (Nat.two_pow_pos n) (by simpa using hz)
  · rintro ⟨hx,hz⟩
    apply Prod.ext <;> funext w <;> simp [decodeRow,decode,toRaw,Pauli.binary,hx,hz,bitValue]

/-- Literal raw phase/popcount/Gram tests are equivalent to the independently
proved typed signed symplectic predicate; they were not defined as its pullback. -/
theorem packedFullValid_iff_decoded {n : ℕ} (F : PackedFrame n) :
    PackedFullValid F ↔ ValidSignedFrame (decodeFrame F) := by
  constructor
  · rintro ⟨hn,hp,hg⟩
    constructor
    · intro i
      change (decodeRow (F (interleavedIndex n i))).phaseIndex.val%2=
        overlapCount (decodeRow (F (interleavedIndex n i)))%2
      rw [decodeRow_phase,overlap_decodeRow]
      exact hp (interleavedIndex n i)
    · intro i j
      apply ZMod.val_injective 2
      change (labelPairing (decodeRow (F (interleavedIndex n i))).binary
        (decodeRow (F (interleavedIndex n j))).binary).val=(axisGram i j).val
      rw [pairing_decodeRow,hg,←rawGram_interleaved]
  · intro hv
    refine ⟨?_,?_,?_⟩
    · intro j
      by_contra! hz
      have hh : (decodeRow (F j)).binary=0 := (decodeRow_binary_zero (F j)).mpr hz
      have hn := gram_nonzero (decodeFrame F) hv.2 ((interleavedIndex n).symm j)
      apply hn
      simpa [decodeFrame] using hh
    · intro j
      have h := hv.1 ((interleavedIndex n).symm j)
      simp only [decodeFrame,Equiv.apply_symm_apply] at h
      rw [decodeRow_phase,overlap_decodeRow] at h
      exact h
    · intro i j
      have h := congrArg ZMod.val (hv.2 ((interleavedIndex n).symm i) ((interleavedIndex n).symm j))
      simpa [decodeFrame,pairing_decodeRow,rawGram_interleaved] using h

theorem packedValid_iff_decoded {n : ℕ} (F : PackedFrame n) :
    PackedValid F ↔ ValidSignedFrame (decodeFrame F) :=
  (packedValid_iff_full F).trans (packedFullValid_iff_decoded F)

#print axioms packedValid_iff_full
#print axioms rawGram_interleaved
#print axioms decodeRow_binary_zero
#print axioms packedFullValid_iff_decoded
#print axioms packedValid_iff_decoded
end SixBirdsBH.Evaporation.PackedNormalizerFrames
