import SixBirdsBH.Evaporation.BellPreparation
import Mathlib.Data.List.FinRange

/-! Literal ordered Bell preparation, not bellPreparationWord/Classical.choose.
The list is precisely q=0,...,m-1 with H(left q), CX(left q,right q).
Nat induction proves a word equation through an explicit head/tail chart;
full tensor density identities then return the actual original Bell density.
-/
noncomputable section
namespace SixBirdsBH.Evaporation.CanonicalPreparation
open SixBirdsBH.Evaporation SixBirdsQGGR
open scoped Matrix Kronecker

def headFin (m : ℕ) : (Unit ⊕ Fin m) ≃ Fin (m+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl ()) Sum.inr
  left_inv w := by rcases w with u | q; cases u; rfl; rfl
  right_inv q := by refine Fin.cases ?_ (fun q => ?_) q <;> rfl

def pairMerge (m : ℕ) : ((Unit ⊕ Unit) ⊕ (Fin m ⊕ Fin m)) ≃ (Fin (m+1) ⊕ Fin (m+1)) :=
  (bellPairRegroup Unit (Fin m)).symm.trans (Equiv.sumCongr (headFin m) (headFin m))

def unitBellWord : List (CliffordGate (Unit ⊕ Unit)) :=
  [.single .h (.inl ()), .cx (.inl ()) (.inr ()) (by simp)]

def canonicalBell (m : ℕ) : List (CliffordGate (Fin m ⊕ Fin m)) :=
  (List.finRange m).flatMap (fun q =>
    [.single .h (.inl q), .cx (.inl q) (.inr q) (by simp)])

/-- The literal increasing-order loop is the tensor-recursion word, with
the FIRST pair q=0 before all shifted tail pairs. No permutation of gates
or uncharged basis change is silently identified with the original word. -/
theorem canonicalBell_succ (m : ℕ) :
    canonicalBell (m+1) =
      ((unitBellWord.map (CliffordGate.map Function.Embedding.inl) ++
        (canonicalBell m).map (CliffordGate.map Function.Embedding.inr)).map
          (CliffordGate.map (pairMerge m).toEmbedding)) := by
  simp [canonicalBell, List.finRange_succ, List.flatMap_map, List.map_flatMap,
    List.map_map, Function.comp_def, unitBellWord, CliffordGate.map,
    pairMerge, bellPairRegroup, headFin]

theorem unitBellWord_density : circuitZeroDensity unitBellWord = bellWireDensity Unit := by
  change circuitZeroDensity SixBirdsBH.Examples.bellCutWord = _
  apply density_reindex_injective (sumBasisEquiv Unit Unit)
  apply density_reindex_injective (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)
  rw [SixBirdsBH.Examples.bellCut_full_density, bellCircuitDensity_eq_bell]
  unfold bellWireDensity
  rw [density_reindex_trans]
  change bellDensity Qubit = (bellDensity (Basis Unit)).reindex (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)
  exact (bellDensity_reindex unitBasisEquiv).symm

/-- Full original Bell density at every finite size, including m=0, for the
literal H/CX loop. This theorem has no preparation/existence/phase premise. -/
theorem canonicalBell_density (m : ℕ) : circuitZeroDensity (canonicalBell m) = bellWireDensity (Fin m) := by
  induction m with
  | zero =>
    rw [bellWire_empty]
    rw [show canonicalBell 0 = [] from rfl]
    unfold circuitZeroDensity
    exact density_encode_identity _ _
  | succ m ih =>
    rw [canonicalBell_succ, circuitZeroDensity_map, circuitZeroDensity_tensor,
      unitBellWord_density, ih]
    have hsplit := bellWire_sum (W:=Unit) (V:=Fin m)
    rw [← hsplit, density_reindex_trans]
    have he : (wireBasisEquiv (bellPairRegroup Unit (Fin m))).trans
        (wireBasisEquiv (pairMerge m)) = wireBasisEquiv (Equiv.sumCongr (headFin m) (headFin m)) := by
      apply Equiv.ext
      intro b
      funext q
      rcases q with q | q <;> refine Fin.cases ?_ (fun q => ?_) q <;> rfl
    rw [he]
    exact bellWire_relabel (headFin m)

/-- The returned word itself has exactly the two gate kinds in exactly the
producer's per-pair order; length, unlike existence alone, is constructive. -/
theorem canonicalBell_length (m : ℕ) : (canonicalBell m).length = 2*m := by
  simp [canonicalBell, List.length_flatMap, List.length_finRange, Nat.mul_comm]

#print axioms canonicalBell_succ
#print axioms canonicalBell_density
#print axioms canonicalBell_length
end SixBirdsBH.Evaporation.CanonicalPreparation
