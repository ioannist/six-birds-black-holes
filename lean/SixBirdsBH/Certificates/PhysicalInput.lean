import SixBirdsBH.Certificates.PaddedCut
import SixBirdsBH.Certificates.RankInput

namespace SixBirdsBH.Certificates
open SixBirdsBH.Evaporation SixBirdsQGGR

def physicalWire (n : ℕ) : (Fin 0 ⊕ Fin n) ≃ Fin n where
  toFun := Sum.elim Fin.elim0 id
  invFun := Sum.inr
  left_inv w := by rcases w with w | w; exact w.elim0; rfl
  right_inv _ := rfl

/-- The same raw gate numbers as RankInput, now in original physical order. -/
def decodePhysicalWord (n : ℕ) (raw : List RawGate) : Option (List (CliffordGate (Fin n))) :=
  (decodeWord 0 n raw).map (List.map (CliffordGate.map (physicalWire n).toEmbedding))

def encodePhysicalGate {n : ℕ} : CliffordGate (Fin n) → RawGate
  | .single g q => ⟨singleCode g,q.val,0⟩
  | .cx c t _ => ⟨5,c.val,t.val⟩

theorem encodePhysicalGate_map {n : ℕ} (g : CliffordGate (Fin 0 ⊕ Fin n)) :
    encodePhysicalGate (g.map (physicalWire n).toEmbedding)=encodeGate g := by
  cases g with
  | single g q =>
    rcases q with q | q
    · exact q.elim0
    · simp [encodePhysicalGate,CliffordGate.map,physicalWire,encodeGate,wireIndex]
  | cx c t h =>
    rcases c with c | c
    · exact c.elim0
    · rcases t with t | t
      · exact t.elim0
      · simp [encodePhysicalGate,CliffordGate.map,physicalWire,encodeGate,wireIndex]

theorem decodePhysicalWord_sound {n : ℕ} {raw : List RawGate} {word : List (CliffordGate (Fin n))}
    (h : decodePhysicalWord n raw=some word) : word.map encodePhysicalGate=raw := by
  unfold decodePhysicalWord at h
  cases hd : decodeWord 0 n raw with
  | none => simp [hd] at h
  | some source =>
    simp only [hd,Option.map_some,Option.some.injEq] at h
    subst word
    rw [List.map_map]
    simpa only [Function.comp_def,encodePhysicalGate_map] using decodeWord_sound hd

abbrev RadiationWires (n mask : ℕ) := {q : Fin n // mask.testBit q.val=true}
abbrev ComplementWires (n mask : ℕ) := {q : Fin n // ¬mask.testBit q.val=true}

def physicalOrder (n mask : ℕ) : (RadiationWires n mask ⊕ ComplementWires n mask) ≃ Fin n :=
  Equiv.sumCompl (fun q : Fin n => mask.testBit q.val=true)

noncomputable def physicalRadiation {n : ℕ} (mask : ℕ) (word : List (CliffordGate (Fin n))) :=
  (evolvedAtCut (physicalOrder n mask).symm word (basisState (zeroWord (Fin n)))).marginalRight

/-- Original physical row format: low n X bits and high n Z bits, radiation
positions zeroed. Ref and E_F retain their physical indices in the complement. -/
structure PhysicalRankInput where
  gates : List RawGate
  radiationMask : ℕ
  rows : List ℕ
  claimed : ℕ
  deriving DecidableEq, Repr

def physicalRows (n : ℕ) (input : PhysicalRankInput) (q : Fin n) : ℕ :=
  input.rows[q.val]?.getD 0

def checkPhysicalInput (n : ℕ) (input : PhysicalRankInput) : Bool :=
  match decodePhysicalWord n input.gates with
  | none => false
  | some word => decide (input.radiationMask<2^n ∧ input.rows.length=n) &&
      checkPaddedCut (physicalOrder n input.radiationMask)
        (word.map (CliffordGate.map (physicalOrder n input.radiationMask).symm.toEmbedding))
        (physicalRows n input) input.claimed

/-- Numeric physical-word/mask data return to the original source density
and original physical-wire cut, without a permutation or row premise supplied
by the caller. This does not assume a quantum/formation preparation adapter. -/
theorem checkPhysicalInput_sound (n : ℕ) (input : PhysicalRankInput)
    (h : checkPhysicalInput n input=true) :
    ∃ word,decodePhysicalWord n input.gates=some word ∧
      word.map encodePhysicalGate=input.gates ∧
      renyiTwoBits (physicalRadiation input.radiationMask word)=input.claimed := by
  unfold checkPhysicalInput at h
  cases hd : decodePhysicalWord n input.gates with
  | none => simp [hd] at h
  | some word =>
    rw [hd,Bool.and_eq_true] at h
    have hs := checkPaddedCut_sound _ _ _ _ h.2
    rw [stabilizerRadiation_at_cut] at hs
    exact ⟨word,rfl,decodePhysicalWord_sound hd,hs⟩

end SixBirdsBH.Certificates
