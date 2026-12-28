import SixBirdsBH.Evaporation.PackedNormalizerFrames.Validity

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Evaporation.PackedNormalizerFrames
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Certificates
open SixBirdsBH.Evaporation.PackedConjugation
open SixBirdsBH.Evaporation.NormalizerFrames SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.FrameSynthesis

/-- Exact P92 ordering: H block, S block, then control-major/target-minor CX.
These positions are NOT RawGate.code values. -/
def p92Alphabet (n : ℕ) : List (CliffordGate (Fin n)) :=
  List.ofFn (fun q=>CliffordGate.single .h q)++
  List.ofFn (fun q=>CliffordGate.single .s q)++
  (List.finRange n).flatMap (fun c=>(List.finRange n).filterMap
    (fun t=>if h:c≠t then some (CliffordGate.cx c t h) else none))

def decodeP92Word (n : ℕ) (indices : List ℕ) : Option (List (CliffordGate (Fin n))) :=
  indices.mapM (fun i=>(p92Alphabet n)[i]?)

theorem p92Alphabet_h (n : ℕ) (q : Fin n) :
    (p92Alphabet n)[q.val]?=some (.single .h q) := by
  simp [p92Alphabet,List.getElem?_append,q.isLt]

theorem p92Alphabet_s (n : ℕ) (q : Fin n) :
    (p92Alphabet n)[n+q.val]?=some (.single .s q) := by
  simp [p92Alphabet,List.getElem?_append,q.isLt]

theorem p92Alphabet_syntax (n : ℕ) : ∀g∈p92Alphabet n,HSCX g := by
  intro g hg
  simp only [p92Alphabet,List.mem_append,List.mem_ofFn,List.mem_flatMap,List.mem_filterMap] at hg
  rcases hg with (⟨q,rfl⟩|⟨q,rfl⟩)|⟨c,hc,t,ht,hg⟩
  · trivial
  · trivial
  · split at hg
    · cases hg; trivial
    · cases hg

theorem p92Alphabet_complete {n : ℕ} (g : CliffordGate (Fin n)) (hg:HSCX g) :
    g∈p92Alphabet n := by
  cases g with
  | single g q =>
    cases g <;> simp_all [HSCX,p92Alphabet,List.mem_append,List.mem_ofFn]
  | cx c t hct =>
    simp only [p92Alphabet,List.mem_append,List.mem_ofFn,List.mem_flatMap,List.mem_filterMap]
    right
    refine ⟨c,by simp,t,by simp,?_⟩
    simp [hct]

theorem p92_indexed_word_exists {n : ℕ} (word : List (CliffordGate (Fin n)))
    (hw:∀g∈word,HSCX g) : ∃indices,decodeP92Word n indices=some word := by
  induction word with
  | nil => exact ⟨[],rfl⟩
  | cons g gs ih =>
    obtain ⟨indices,hi⟩ := ih (fun a ha=>hw a (by simp [ha]))
    obtain ⟨i,hidx,he⟩ := List.getElem_of_mem (p92Alphabet_complete g (hw g (by simp)))
    refine ⟨i::indices,?_⟩
    have hh : (p92Alphabet n)[i]?=some g := by rw [List.getElem?_eq_getElem hidx,he]
    simp only [decodeP92Word,List.mapM_cons,hh,Option.bind_some,Option.map_some] at hi ⊢
    rw [hi]
    rfl

def fromRaw {n : ℕ} (p : PackedPauli) (hb:Bounded n p)
    (hp:0≤p.phase ∧ p.phase<4) : CanonicalRow n :=
  ⟨⟨p.x,hb.1⟩,⟨p.z,hb.2⟩,⟨p.phase.toNat,by omega⟩⟩

theorem toRaw_fromRaw {n : ℕ} (p : PackedPauli) (hb:Bounded n p)
    (hp:0≤p.phase ∧ p.phase<4) : toRaw (fromRaw p hb hp)=p := by
  cases p
  simp [toRaw,fromRaw,Int.toNat_of_nonneg hp.1]

theorem normalized_phase_range (p : PackedPauli) :
    0≤(normalize p).phase ∧ (normalize p).phase<4 :=
  ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩

theorem conjugate_phase_range {n : ℕ} (g : CliffordGate (Fin n)) (p : PackedPauli) :
    0≤(PackedConjugation.conjugate g p).phase ∧ (PackedConjugation.conjugate g p).phase<4 := by
  cases g <;> exact normalized_phase_range _

theorem after_phase_range {n : ℕ} (word : List (CliffordGate (Fin n))) (p : PackedPauli)
    (hp:0≤p.phase ∧ p.phase<4) : 0≤(after word p).phase ∧ (after word p).phase<4 := by
  induction word generalizing p with
  | nil => exact hp
  | cons g gs ih => exact ih _ (conjugate_phase_range g p)

def canonicalAfter {n : ℕ} (word : List (CliffordGate (Fin n))) (p : CanonicalRow n) : CanonicalRow n :=
  fromRaw (after word (toRaw p)) (after_bounded word _ ⟨p.x.isLt,p.z.isLt⟩)
    (after_phase_range word _ ⟨by simp [toRaw],by simpa [toRaw] using (Int.ofNat_lt.mpr p.phase.isLt)⟩)

theorem canonicalAfter_toRaw {n : ℕ} (word : List (CliffordGate (Fin n))) (p : CanonicalRow n) :
    toRaw (canonicalAfter word p)=after word (toRaw p) := toRaw_fromRaw _ _ _

theorem canonicalAfter_decode {n : ℕ} (word : List (CliffordGate (Fin n))) (p : CanonicalRow n) :
    decodeRow (canonicalAfter word p)=pauliAfter word (decodeRow p) := by
  rw [decodeRow,canonicalAfter_toRaw,after_decode]
  rfl

theorem canonicalAfter_matrix {n : ℕ} (word : List (CliffordGate (Fin n))) (p : CanonicalRow n) :
    cliffordCircuitMatrix word*(decodeRow p).matrix*(cliffordCircuitMatrix word)ᴴ=
      (decodeRow (canonicalAfter word p)).matrix := by
  rw [canonicalAfter_decode]
  exact pauliAfter_matrix word _

def afterFrame {n : ℕ} (word : List (CliffordGate (Fin n))) (F : PackedFrame n) : PackedFrame n :=
  fun j=>canonicalAfter word (F j)

/-- ONE actual chronological word acts on every original generator. -/
theorem initial_frame_word_return {n : ℕ} (word : List (CliffordGate (Fin n)))
    (i : FrameIndex (Fin n)) :
    conjugate (cliffordCircuitMatrix word) (inputAxis i).matrix=
      (decodeFrame (afterFrame word (initialPackedFrame n)) i).matrix := by
  have h := canonicalAfter_matrix word (initialPackedFrame n (interleavedIndex n i))
  simpa [decodeFrame,afterFrame,initialPackedFrame,packedInputAxis_decode,SixBirdsBH.Evaporation.GeneratorFaithfulness.conjugate] using h

theorem initial_afterFrame_valid {n : ℕ} (word : List (CliffordGate (Fin n))) :
    PackedValid (afterFrame word (initialPackedFrame n)) := by
  apply (packedValid_iff_decoded _).mpr
  exact actual_images_valid_frame _ (cliffordCircuit_isClifford word).1 _ (initial_frame_word_return word)

/-- Syntax decode is the only premise: full signed matrix return is derived,
not supplied as a row-recognition or desired-state field. -/
theorem indexed_word_return {n : ℕ} (indices : List ℕ) (word : List (CliffordGate (Fin n)))
    (_hd:decodeP92Word n indices=some word) (i : FrameIndex (Fin n)) :
    conjugate (cliffordCircuitMatrix word) (inputAxis i).matrix=
      (decodeFrame (afterFrame word (initialPackedFrame n)) i).matrix :=
  initial_frame_word_return word i

#print axioms p92Alphabet_h
#print axioms p92Alphabet_s
#print axioms p92Alphabet_syntax
#print axioms p92Alphabet_complete
#print axioms p92_indexed_word_exists
#print axioms canonicalAfter_decode
#print axioms canonicalAfter_matrix
#print axioms initial_frame_word_return
#print axioms initial_afterFrame_valid
#print axioms indexed_word_return
end SixBirdsBH.Evaporation.PackedNormalizerFrames
