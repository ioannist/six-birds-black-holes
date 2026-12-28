import SixBirdsBH.Certificates.CutRank

namespace SixBirdsBH.Certificates
open SixBirdsBH.Evaporation SixBirdsQGGR

/-- Owned numeric format: codes 0..4 are H,S,Sdg,X,Z; code 5 is CX.
Singles require second=0. Wires are radiation first, then complement. -/
structure RawGate where
  code : ℕ
  first : ℕ
  second : ℕ
  deriving DecidableEq, Repr

def wireIndex {r b : ℕ} : Fin r ⊕ Fin b → ℕ
  | .inl q => q.val
  | .inr q => r+q.val

def decodeWire (r b q : ℕ) : Option (Fin r ⊕ Fin b) :=
  if hr : q<r then some (.inl ⟨q,hr⟩)
  else if hb : q<r+b then some (.inr ⟨q-r,by omega⟩) else none

theorem decodeWire_index {r b : ℕ} (w : Fin r ⊕ Fin b) : decodeWire r b (wireIndex w)=some w := by
  rcases w with q | q
  · simp [decodeWire,wireIndex,q.isLt]
  · simp [decodeWire,wireIndex,show ¬r+q.val<r by omega,show r+q.val<r+b by omega]

theorem decodeWire_sound {r b q : ℕ} {w : Fin r ⊕ Fin b}
    (h : decodeWire r b q=some w) : wireIndex w=q ∧ q<r+b := by
  unfold decodeWire at h
  split at h
  · cases h
    exact ⟨rfl,by omega⟩
  · split at h
    · cases h
      exact ⟨by simp [wireIndex]; omega,by omega⟩
    · contradiction

def singleCode : SingleClifford → ℕ
  | .h => 0 | .s => 1 | .sdg => 2 | .x => 3 | .z => 4

def decodeSingle : ℕ → Option SingleClifford
  | 0 => some .h | 1 => some .s | 2 => some .sdg | 3 => some .x | 4 => some .z | _ => none

theorem decodeSingle_code (g : SingleClifford) : decodeSingle (singleCode g)=some g := by
  cases g <;> rfl

theorem decodeSingle_sound {code : ℕ} {g : SingleClifford} (h : decodeSingle code=some g) :
    singleCode g=code := by
  cases g <;> rcases code with (_|_|_|_|_|code) <;> simp_all [decodeSingle,singleCode]

def encodeGate {r b : ℕ} : CliffordGate (Fin r ⊕ Fin b) → RawGate
  | .single g q => ⟨singleCode g,wireIndex q,0⟩
  | .cx c t _ => ⟨5,wireIndex c,wireIndex t⟩

def decodeGate (r b : ℕ) (raw : RawGate) : Option (CliffordGate (Fin r ⊕ Fin b)) := do
  let a ← decodeWire r b raw.first
  if raw.code=5 then
    let t ← decodeWire r b raw.second
    if h : a≠t then some (.cx a t h) else none
  else
    if raw.second=0 then
      let g ← decodeSingle raw.code
      some (.single g a)
    else none

theorem decodeGate_encode {r b : ℕ} (g : CliffordGate (Fin r ⊕ Fin b)) :
    decodeGate r b (encodeGate g)=some g := by
  cases g with
  | single g q =>
    have hc : singleCode g ≠ 5 := by cases g <;> decide
    simp [decodeGate,encodeGate,decodeWire_index,hc,decodeSingle_code]
  | cx c t h => simp [decodeGate,encodeGate,decodeWire_index,h]

theorem decodeGate_sound {r b : ℕ} {raw : RawGate} {g : CliffordGate (Fin r ⊕ Fin b)}
    (h : decodeGate r b raw=some g) : encodeGate g=raw := by
  cases raw with
  | mk code first second =>
    unfold decodeGate at h
    cases ha : decodeWire r b first with
    | none => simp [ha] at h
    | some a =>
      simp only [ha] at h
      dsimp only [Bind.bind,Option.bind] at h
      by_cases hc : code=5
      · simp only [hc,↓reduceIte] at h
        cases ht : decodeWire r b second with
        | none => simp [ht] at h
        | some t =>
          simp only [ht] at h
          split at h
          · cases h
            simp only [encodeGate]
            rw [(decodeWire_sound ha).1,(decodeWire_sound ht).1,hc]
          · contradiction
      · simp only [hc,↓reduceIte] at h
        split at h
        · rename_i hs
          cases hg : decodeSingle code with
          | none => simp [hg] at h
          | some sg =>
            simp only [hg] at h
            rw [Option.some.injEq] at h
            subst g
            simp only [encodeGate]
            rw [decodeSingle_sound hg,(decodeWire_sound ha).1,hs]
        · contradiction

def decodeWord (r b : ℕ) : List RawGate → Option (List (CliffordGate (Fin r ⊕ Fin b)))
  | [] => some []
  | g::gs => do
    let h ← decodeGate r b g
    let hs ← decodeWord r b gs
    some (h::hs)

theorem decodeWord_encode {r b : ℕ} (word : List (CliffordGate (Fin r ⊕ Fin b))) :
    decodeWord r b (word.map encodeGate)=some word := by
  induction word with
  | nil => rfl
  | cons g gs ih => simp [decodeWord,decodeGate_encode,ih]

theorem decodeWord_sound {r b : ℕ} {raw : List RawGate}
    {word : List (CliffordGate (Fin r ⊕ Fin b))} (h : decodeWord r b raw=some word) :
    word.map encodeGate=raw := by
  induction raw generalizing word with
  | nil => simpa [decodeWord] using h.symm
  | cons g gs ih =>
    cases hg : decodeGate r b g with
    | none => simp [decodeWord,hg] at h
    | some tg =>
      cases hs : decodeWord r b gs with
      | none => simp [decodeWord,hg,hs] at h
      | some ts =>
        simp [decodeWord,hg,hs] at h
        subst word
        simp only [List.map_cons,decodeGate_sound hg,ih hs]

def canonicalSlots (r b : ℕ) : List (Fin r ⊕ Fin b) :=
  (List.finRange r).map Sum.inl ++ (List.finRange b).map Sum.inr

/-- Raw rows use the same canonical input-generator order as the wire
numbers. Each row uses compact complement X bits, then complement Z bits. -/
structure RankInput where
  gates : List RawGate
  rows : List ℕ
  claimed : ℕ
  deriving DecidableEq, Repr

def inputRows {r b : ℕ} (input : RankInput) (w : Fin r ⊕ Fin b) : ℕ :=
  input.rows[wireIndex w]?.getD 0

def checkRankInput (r b : ℕ) (input : RankInput) : Bool :=
  match decodeWord r b input.gates with
  | none => false
  | some word => decide (input.rows.length=r+b) &&
    checkCutRank word (canonicalSlots r b) (inputRows input) input.claimed

/-- Accepted numeric data have an actually decoded typed source word, and
the claimed number is its actual reduced quantum entropy. No conclusion,
rank, row recognition, or valid circuit is supplied as a hypothesis. -/
theorem checkRankInput_sound (r b : ℕ) (input : RankInput) (h : checkRankInput r b input=true) :
    ∃ word,decodeWord r b input.gates=some word ∧
      renyiTwoBits (stabilizerRadiation word)=input.claimed := by
  unfold checkRankInput at h
  cases hd : decodeWord r b input.gates with
  | none => simp [hd] at h
  | some word =>
    rw [hd,Bool.and_eq_true] at h
    exact ⟨word,rfl,checkCutRank_sound _ _ _ _ h.2⟩

end SixBirdsBH.Certificates
