import SixBirdsBH.Evaporation.CanonicalPreparation.Sources
import SixBirdsBH.Certificates.PhysicalInput

/-! Original producer register numbering, for every valid n,m,k. The charts
are source-coordinate identifications, not free decoder operations. Typed words
are explicitly mapped, then their actual RawGate triples are compared with the
literal increasing loops. Ref and E_F have disjoint, stated numeric offsets.
-/
noncomputable section
namespace SixBirdsBH.Evaporation.CanonicalPreparation
open SixBirdsBH.Evaporation SixBirdsBH.Certificates SixBirdsQGGR

abbrev ZCount (n m k : ℕ) := n-m-k

def resizeFin {a b : ℕ} (h : a = b) : Fin a ≃ Fin b where
  toFun q := ⟨q.val, by omega⟩
  invFun q := ⟨q.val, by omega⟩
  left_inv q := by apply Fin.ext; rfl
  right_inv q := by apply Fin.ext; rfl

@[simp] theorem listMap_if {A B : Type*} (p : Prop) [Decidable p]
    (xs ys : List A) (f : A → B) :
    (if p then xs else ys).map f = if p then xs.map f else ys.map f := by
  by_cases h : p <;> simp [h]

def physicalChart (n m k : ℕ) (h : m+k ≤ n) :
    ClassicalWires (Fin m) (Fin k) (Fin (ZCount n m k)) ≃ Fin n :=
  (Equiv.sumAssoc _ _ _).symm.trans
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans
      (finSumFinEquiv.trans (resizeFin (by dsimp [ZCount]; omega))))

def quantumChart (n m k : ℕ) (h : m+k ≤ n) :
    QuantumWires (Fin m) (Fin k) (Fin (ZCount n m k)) ≃ Fin (n+m) :=
  quantumPhysicalSplit.trans ((Equiv.sumCongr (physicalChart n m k h) (Equiv.refl _)).trans finSumFinEquiv)

def classicalPurifiedChart (n m k : ℕ) (h : m+k ≤ n) :
    (ClassicalWires (Fin m) (Fin k) (Fin (ZCount n m k)) ⊕ Fin k) ≃ Fin (n+k) :=
  (Equiv.sumCongr (physicalChart n m k h) (Equiv.refl _)).trans finSumFinEquiv

def quantumPurifiedChart (n m k : ℕ) (h : m+k ≤ n) :
    (QuantumWires (Fin m) (Fin k) (Fin (ZCount n m k)) ⊕ Fin k) ≃ Fin (n+m+k) :=
  (Equiv.sumCongr (quantumChart n m k h) (Equiv.refl _)).trans finSumFinEquiv

@[simp] theorem physicalChart_diary (n m k : ℕ) (h : m+k ≤ n) (q : Fin m) :
    (physicalChart n m k h (.inl q)).val = q.val := rfl
@[simp] theorem physicalChart_formation (n m k : ℕ) (h : m+k ≤ n) (q : Fin k) :
    (physicalChart n m k h (.inr (.inl q))).val = m+q.val := rfl
@[simp] theorem quantumChart_ref (n m k : ℕ) (h : m+k ≤ n) (q : Fin m) :
    (quantumChart n m k h (.inl (.inr q))).val = n+q.val := rfl
@[simp] theorem classicalPurifiedChart_EF (n m k : ℕ) (h : m+k ≤ n) (q : Fin k) :
    (classicalPurifiedChart n m k h (.inr q)).val = n+q.val := rfl
@[simp] theorem quantumPurifiedChart_EF (n m k : ℕ) (h : m+k ≤ n) (q : Fin k) :
    (quantumPurifiedChart n m k h (.inr q)).val = n+m+q.val := rfl

def rawBasis (m offset : ℕ) (flags : Fin m → Bool) : List RawGate :=
  (List.finRange m).flatMap (fun q => if flags q then [⟨3,offset+q.val,0⟩] else [])
def rawBell (m left right : ℕ) : List RawGate :=
  (List.finRange m).flatMap (fun q => [⟨0,left+q.val,0⟩,⟨5,left+q.val,right+q.val⟩])

theorem encode_basis_block {N m : ℕ} (e : Fin m ↪ Fin N) (offset : ℕ)
    (flags : Fin m → Bool) (he : ∀ q, (e q).val = offset+q.val) :
    ((canonicalBasis m flags).map (CliffordGate.map e)).map encodePhysicalGate = rawBasis m offset flags := by
  simp only [canonicalBasis, rawBasis, List.map_flatMap]
  apply congrArg (fun f => List.flatMap f (List.finRange m))
  funext q
  by_cases hf : flags q = true <;> simp [hf, CliffordGate.map, encodePhysicalGate, he, singleCode]

theorem encode_bell_block {N m : ℕ} (e : (Fin m ⊕ Fin m) ↪ Fin N) (left right : ℕ)
    (hl : ∀ q, (e (.inl q)).val = left+q.val) (hr : ∀ q, (e (.inr q)).val = right+q.val) :
    ((canonicalBell m).map (CliffordGate.map e)).map encodePhysicalGate = rawBell m left right := by
  simp [canonicalBell,rawBell,List.map_flatMap,CliffordGate.map,encodePhysicalGate,hl,hr,singleCode]

def numericClassical (n m k : ℕ) (h : m+k ≤ n) (d : Fin m → Bool) (f : Fin k → Bool) :=
  (classicalWord m k (ZCount n m k) d f).map (CliffordGate.map (physicalChart n m k h).toEmbedding)
def numericQuantum (n m k : ℕ) (h : m+k ≤ n) (f : Fin k → Bool) :=
  (quantumWord m k (ZCount n m k) f).map (CliffordGate.map (quantumChart n m k h).toEmbedding)
def numericClassicalPurified (n m k : ℕ) (h : m+k ≤ n) (d : Fin m → Bool) :=
  (classicalPurifiedWord m k (ZCount n m k) d).map (CliffordGate.map (classicalPurifiedChart n m k h).toEmbedding)
def numericQuantumPurified (n m k : ℕ) (h : m+k ≤ n) :=
  (quantumPurifiedWord m k (ZCount n m k)).map (CliffordGate.map (quantumPurifiedChart n m k h).toEmbedding)

theorem numericClassical_density (n m k : ℕ) (h : m+k ≤ n) (d : Fin m → Bool) (f : Fin k → Bool) :
    circuitZeroDensity (numericClassical n m k h d f) =
      (classicalConditioned (Z:=Fin (ZCount n m k)) d f).reindex (wireBasisEquiv (physicalChart n m k h)) := by
  rw [numericClassical,circuitZeroDensity_map,classicalWord_density]

theorem numericQuantum_density (n m k : ℕ) (h : m+k ≤ n) (f : Fin k → Bool) :
    circuitZeroDensity (numericQuantum n m k h f) =
      (quantumConditioned (D:=Fin m) (Z:=Fin (ZCount n m k)) f).reindex (wireBasisEquiv (quantumChart n m k h)) := by
  rw [numericQuantum,circuitZeroDensity_map,quantumWord_density]

theorem numericClassicalPurified_density (n m k : ℕ) (h : m+k ≤ n) (d : Fin m → Bool) :
    circuitZeroDensity (numericClassicalPurified n m k h d) =
      ((classicalFormationPurified (F:=Fin k) (Z:=Fin (ZCount n m k)) d).reindex
        (sumBasisEquiv (ClassicalWires (Fin m) (Fin k) (Fin (ZCount n m k))) (Fin k)).symm).reindex
          (wireBasisEquiv (classicalPurifiedChart n m k h)) := by
  rw [numericClassicalPurified,circuitZeroDensity_map,classicalPurifiedWord_density]

theorem numericQuantumPurified_density (n m k : ℕ) (h : m+k ≤ n) :
    circuitZeroDensity (numericQuantumPurified n m k h) =
      ((quantumFormationPurified (D:=Fin m) (F:=Fin k) (Z:=Fin (ZCount n m k))).reindex
        (sumBasisEquiv (QuantumWires (Fin m) (Fin k) (Fin (ZCount n m k))) (Fin k)).symm).reindex
          (wireBasisEquiv (quantumPurifiedChart n m k h)) := by
  rw [numericQuantumPurified,circuitZeroDensity_map,quantumPurifiedWord_density]

/-- Exact numeric producer gate triples; these are equalities of words,
not a claim that differently ordered preparations have the same state. -/
theorem numericClassical_raw (n m k : ℕ) (h : m+k ≤ n) (d : Fin m → Bool) (f : Fin k → Bool) :
    (numericClassical n m k h d f).map encodePhysicalGate = rawBasis m 0 d ++ rawBasis k m f := by
  simp [numericClassical,classicalWord,formationWord,zeroSuffix,canonicalBasis,rawBasis,
    List.map_append,List.map_flatMap,List.map_map,Function.comp_def,CliffordGate.map,
    encodePhysicalGate,singleCode,physicalChart,finSumFinEquiv,resizeFin]

theorem numericQuantum_raw (n m k : ℕ) (h : m+k ≤ n) (f : Fin k → Bool) :
    (numericQuantum n m k h f).map encodePhysicalGate = rawBell m 0 n ++ rawBasis k m f := by
  simp [numericQuantum,quantumWord,formationWord,zeroSuffix,canonicalBasis,canonicalBell,rawBasis,rawBell,
    List.map_append,List.map_flatMap,List.map_map,Function.comp_def,CliffordGate.map,
    encodePhysicalGate,singleCode,quantumChart,physicalChart,quantumPhysicalSplit,finSumFinEquiv,resizeFin]

theorem numericClassicalPurified_raw (n m k : ℕ) (h : m+k ≤ n) (d : Fin m → Bool) :
    (numericClassicalPurified n m k h d).map encodePhysicalGate = rawBasis m 0 d ++ rawBell k m n := by
  simp [numericClassicalPurified,classicalPurifiedWord,zeroSuffix,canonicalBasis,canonicalBell,rawBasis,rawBell,
    List.map_append,List.map_flatMap,List.map_map,Function.comp_def,CliffordGate.map,
    encodePhysicalGate,singleCode,classicalPurifiedChart,physicalChart,classicalPurificationRegroup,finSumFinEquiv,resizeFin]

theorem numericQuantumPurified_raw (n m k : ℕ) (h : m+k ≤ n) :
    (numericQuantumPurified n m k h).map encodePhysicalGate = rawBell m 0 n ++ rawBell k m (n+m) := by
  simp [numericQuantumPurified,quantumPurifiedWord,zeroSuffix,canonicalBell,rawBell,
    List.map_append,List.map_flatMap,List.map_map,Function.comp_def,CliffordGate.map,
    encodePhysicalGate,singleCode,quantumPurifiedChart,quantumChart,physicalChart,
    quantumPurificationRegroup,quantumPhysicalSplit,finSumFinEquiv,resizeFin]

#print axioms physicalChart_diary
#print axioms quantumChart_ref
#print axioms quantumPurifiedChart_EF
#print axioms numericClassical_density
#print axioms numericQuantum_density
#print axioms numericClassicalPurified_density
#print axioms numericQuantumPurified_density
#print axioms numericClassical_raw
#print axioms numericQuantum_raw
#print axioms numericClassicalPurified_raw
#print axioms numericQuantumPurified_raw
end SixBirdsBH.Evaporation.CanonicalPreparation
