import SixBirdsBH.Evaporation.CanonicalPreparation.Basis
import SixBirdsBH.Evaporation.ConditionedPreparation

noncomputable section
namespace SixBirdsBH.Evaporation.CanonicalPreparation
open SixBirdsBH.Evaporation SixBirdsQGGR
open scoped Matrix Kronecker

theorem empty_word_density (W : Type*) [Fintype W] [DecidableEq W] :
    circuitZeroDensity ([] : List (CliffordGate W)) = basisState (zeroWord W) := by
  unfold circuitZeroDensity
  exact density_encode_identity _ _

def zeroSuffix {W V : Type*} (word : List (CliffordGate W)) : List (CliffordGate (W ⊕ V)) :=
  word.map (CliffordGate.map Function.Embedding.inl)

theorem zeroSuffix_density {W V : Type*} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (word : List (CliffordGate W)) :
    circuitZeroDensity (zeroSuffix (V:=V) word) =
      wireTensor (circuitZeroDensity word) (basisState (zeroWord V)) := by
  have h := circuitZeroDensity_tensor word ([] : List (CliffordGate V))
  simpa [zeroSuffix,empty_word_density] using h

def formationWord (k z : ℕ) (f : Fin k → Bool) : List (CliffordGate (Fin k ⊕ Fin z)) :=
  zeroSuffix (canonicalBasis k f)

theorem formationWord_density (k z : ℕ) (f : Fin k → Bool) :
    circuitZeroDensity (formationWord k z f) = basisState (flagWord (formationFlags (Z:=Fin z) f)) := by
  rw [formationWord,zeroSuffix_density,canonicalBasis_density,wireTensor_basis]
  congr 1
  funext q
  rcases q with q | q <;> rfl

def classicalWord (m k z : ℕ) (d : Fin m → Bool) (f : Fin k → Bool) :
    List (CliffordGate (ClassicalWires (Fin m) (Fin k) (Fin z))) :=
  (canonicalBasis m d).map (CliffordGate.map Function.Embedding.inl) ++
    (formationWord k z f).map (CliffordGate.map Function.Embedding.inr)

def quantumWord (m k z : ℕ) (f : Fin k → Bool) :
    List (CliffordGate (QuantumWires (Fin m) (Fin k) (Fin z))) :=
  (canonicalBell m).map (CliffordGate.map Function.Embedding.inl) ++
    (formationWord k z f).map (CliffordGate.map Function.Embedding.inr)

theorem classicalWord_density (m k z : ℕ) (d : Fin m → Bool) (f : Fin k → Bool) :
    circuitZeroDensity (classicalWord m k z d f) = classicalConditioned (Z:=Fin z) d f := by
  rw [classicalWord,circuitZeroDensity_tensor,canonicalBasis_density,formationWord_density,wireTensor_basis]
  unfold classicalConditioned
  congr 1
  funext q
  rcases q with q | (q | q) <;> rfl

theorem quantumWord_density (m k z : ℕ) (f : Fin k → Bool) :
    circuitZeroDensity (quantumWord m k z f) = quantumConditioned (D:=Fin m) (Z:=Fin z) f := by
  rw [quantumWord,circuitZeroDensity_tensor,canonicalBell_density,formationWord_density]
  rfl

/-- Diary block first, formation block second. The map retains the original
separate physical, Ref and E_F tags; spectator zero requires no instruction. -/
def classicalPurifiedWord (m k z : ℕ) (d : Fin m → Bool) :
    List (CliffordGate (ClassicalWires (Fin m) (Fin k) (Fin z) ⊕ Fin k)) :=
  (((zeroSuffix (V:=Fin z) (canonicalBasis m d)).map (CliffordGate.map Function.Embedding.inl)) ++
    ((canonicalBell k).map (CliffordGate.map Function.Embedding.inr))).map
      (CliffordGate.map (classicalPurificationRegroup (Fin m) (Fin k) (Fin z)).toEmbedding)

def quantumPurifiedWord (m k z : ℕ) :
    List (CliffordGate (QuantumWires (Fin m) (Fin k) (Fin z) ⊕ Fin k)) :=
  (((zeroSuffix (V:=Fin z) (canonicalBell m)).map (CliffordGate.map Function.Embedding.inl)) ++
    ((canonicalBell k).map (CliffordGate.map Function.Embedding.inr))).map
      (CliffordGate.map (quantumPurificationRegroup (Fin m) (Fin k) (Fin z)).toEmbedding)

theorem classicalPurifiedWord_density (m k z : ℕ) (d : Fin m → Bool) :
    circuitZeroDensity (classicalPurifiedWord m k z d) =
      (classicalFormationPurified (F:=Fin k) (Z:=Fin z) d).reindex
        (sumBasisEquiv (ClassicalWires (Fin m) (Fin k) (Fin z)) (Fin k)).symm := by
  rw [classicalPurifiedWord,circuitZeroDensity_map,circuitZeroDensity_tensor,
    zeroSuffix_density,canonicalBasis_density,canonicalBell_density]
  unfold classicalFormationPurified formationPurified
  rw [← basisState_tensor]
  apply density_ext
  ext a b
  rfl

theorem quantumPurifiedWord_density (m k z : ℕ) :
    circuitZeroDensity (quantumPurifiedWord m k z) =
      (quantumFormationPurified (D:=Fin m) (F:=Fin k) (Z:=Fin z)).reindex
        (sumBasisEquiv (QuantumWires (Fin m) (Fin k) (Fin z)) (Fin k)).symm := by
  rw [quantumPurifiedWord,circuitZeroDensity_map,circuitZeroDensity_tensor,
    zeroSuffix_density,canonicalBell_density,canonicalBell_density]
  apply density_ext
  ext a b
  rfl

#print axioms classicalWord_density
#print axioms quantumWord_density
#print axioms classicalPurifiedWord_density
#print axioms quantumPurifiedWord_density
end SixBirdsBH.Evaporation.CanonicalPreparation
