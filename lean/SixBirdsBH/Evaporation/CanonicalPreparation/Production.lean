import SixBirdsBH.Evaporation.CanonicalPreparation.Indices

/-! Literal Nat.range producer loops and their actual physical decoder return.
Gate triples use the existing owned codes: H=0, X=3, CX=5. Classical d and f
are read by their exact low bits; no bits of Ref or E_F are emitted/aliased.
-/
noncomputable section
namespace SixBirdsBH.Evaporation.CanonicalPreparation
open SixBirdsBH.Evaporation SixBirdsBH.Certificates SixBirdsQGGR

def rangeBasis (m offset label : ℕ) : List RawGate :=
  (List.range m).flatMap (fun q => if label.testBit q then [⟨3,offset+q,0⟩] else [])
def rangeBell (m left right : ℕ) : List RawGate :=
  (List.range m).flatMap (fun q => [⟨0,left+q,0⟩,⟨5,left+q,right+q⟩])

theorem rawBasis_range (m offset label : ℕ) :
    rawBasis m offset (fun q => label.testBit q.val) = rangeBasis m offset label := by
  unfold rawBasis rangeBasis
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

theorem rawBell_range (m left right : ℕ) : rawBell m left right = rangeBell m left right := by
  unfold rawBell rangeBell
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

/-- Exact order/offsets of circuits.preparation_word: diary increasing loop,
then formation increasing loop. Each Bell pair contributes H THEN CX. -/
def productionWord (n m k diary formation : ℕ) (quantum purify : Bool) : List RawGate :=
  (if quantum then rangeBell m 0 n else rangeBasis m 0 diary) ++
    (if purify then rangeBell k m (n + if quantum then m else 0) else rangeBasis k m formation)

theorem production_classical_word (n m k diary formation : ℕ) (h : m+k ≤ n) :
    (numericClassical n m k h (fun q => diary.testBit q.val) (fun q => formation.testBit q.val)).map encodePhysicalGate =
      productionWord n m k diary formation false false := by
  rw [numericClassical_raw, rawBasis_range, rawBasis_range]
  rfl

theorem production_quantum_word (n m k formation : ℕ) (h : m+k ≤ n) :
    (numericQuantum n m k h (fun q => formation.testBit q.val)).map encodePhysicalGate =
      productionWord n m k 0 formation true false := by
  rw [numericQuantum_raw, rawBell_range, rawBasis_range]
  rfl

theorem production_classical_purified_word (n m k diary : ℕ) (h : m+k ≤ n) :
    (numericClassicalPurified n m k h (fun q => diary.testBit q.val)).map encodePhysicalGate =
      productionWord n m k diary 0 false true := by
  rw [numericClassicalPurified_raw, rawBasis_range, rawBell_range]
  simp [productionWord]

theorem production_quantum_purified_word (n m k : ℕ) (h : m+k ≤ n) :
    (numericQuantumPurified n m k h).map encodePhysicalGate =
      productionWord n m k 0 0 true true := by
  rw [numericQuantumPurified_raw, rawBell_range, rawBell_range]
  rfl

theorem encode_physical_unmap {n : ℕ} (g : CliffordGate (Fin n)) :
    encodeGate (g.map (physicalWire n).symm.toEmbedding) = encodePhysicalGate g := by
  cases g <;> simp [encodeGate,encodePhysicalGate,CliffordGate.map,physicalWire,wireIndex]

/-- The actual numeric decoder accepts the concrete physical word, not just
an abstract wire action with the same entropy. No decoder existence premise. -/
theorem decodePhysicalWord_encode {n : ℕ} (word : List (CliffordGate (Fin n))) :
    decodePhysicalWord n (word.map encodePhysicalGate) = some word := by
  let lifted := word.map (CliffordGate.map (physicalWire n).symm.toEmbedding)
  have he : lifted.map encodeGate = word.map encodePhysicalGate := by
    simp [lifted,List.map_map,Function.comp_def,encode_physical_unmap]
  unfold decodePhysicalWord
  rw [← he,decodeWord_encode]
  simp only [Option.map_some]
  congr 1
  simp only [lifted,List.map_map]
  have hg : (fun g : CliffordGate (Fin n) =>
      (g.map (physicalWire n).symm.toEmbedding).map (physicalWire n).toEmbedding) = id := by
    funext g
    cases g <;> rfl
  change List.map (fun g : CliffordGate (Fin n) =>
      (g.map (physicalWire n).symm.toEmbedding).map (physicalWire n).toEmbedding) word = word
  rw [hg,List.map_id]

theorem production_classical_decodes (n m k diary formation : ℕ) (h : m+k ≤ n) :
    decodePhysicalWord n (productionWord n m k diary formation false false) =
      some (numericClassical n m k h (fun q => diary.testBit q.val) (fun q => formation.testBit q.val)) := by
  rw [← production_classical_word n m k diary formation h]
  exact decodePhysicalWord_encode _

theorem production_quantum_decodes (n m k formation : ℕ) (h : m+k ≤ n) :
    decodePhysicalWord (n+m) (productionWord n m k 0 formation true false) =
      some (numericQuantum n m k h (fun q => formation.testBit q.val)) := by
  rw [← production_quantum_word n m k formation h]
  exact decodePhysicalWord_encode _

theorem production_classical_purified_decodes (n m k diary : ℕ) (h : m+k ≤ n) :
    decodePhysicalWord (n+k) (productionWord n m k diary 0 false true) =
      some (numericClassicalPurified n m k h (fun q => diary.testBit q.val)) := by
  rw [← production_classical_purified_word n m k diary h]
  exact decodePhysicalWord_encode _

theorem production_quantum_purified_decodes (n m k : ℕ) (h : m+k ≤ n) :
    decodePhysicalWord (n+m+k) (productionWord n m k 0 0 true true) =
      some (numericQuantumPurified n m k h) := by
  rw [← production_quantum_purified_word n m k h]
  exact decodePhysicalWord_encode _

#print axioms rawBasis_range
#print axioms rawBell_range
#print axioms production_classical_word
#print axioms production_quantum_word
#print axioms production_classical_purified_word
#print axioms production_quantum_purified_word
#print axioms decodePhysicalWord_encode
#print axioms production_classical_decodes
#print axioms production_quantum_decodes
#print axioms production_classical_purified_decodes
#print axioms production_quantum_purified_decodes
end SixBirdsBH.Evaporation.CanonicalPreparation
