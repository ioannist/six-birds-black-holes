import SixBirdsBH.Certificates.NativeVacuum.FirstColumn
import SixBirdsBH.Decoding.LiteralChart.Readout
import SixBirdsBH.Evaporation.PauliArithmetic

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Certificates.NativeVacuum
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding
open SixBirdsBH.Decoding.ControlledPauli SixBirdsBH.Decoding.LiteralNative
open SixBirdsBH.Decoding.LiteralChart
set_option maxHeartbeats 2400000

def vacuumInput {a : ℕ} (b : Basis (Fin a)) : Basis (Fin a ⊕ Unit) :=
  Sum.elim b (fun _ => 0)

def lowTail {a : ℕ} (r : Fin (2^(a+1))) : Basis (Fin a) :=
  fun q => readBit r q.val

/-- Literal ascending local numeric word, acting on a fresh zero HIGH wire.
The rectangular columns are constructed from that actual circuit matrix,
not taken from a claimed sparse matrix or a supplied isometry record. -/
def numericVacuumMatrix {a : ℕ} (word : List (CliffordGate (Fin a ⊕ Unit))) :
    CMatrix (Fin (2^(a+1))) (Fin (2^a)) :=
  fun i j => cliffordCircuitMatrix
    (word.map (CliffordGate.map (localNumericChart a).toEmbedding))
      (lowBasis (a+1) i)
      (wireBasisEquiv (localNumericChart a) (vacuumInput (lowBasis a j)))

theorem low_control_chart (a : ℕ) (i : Fin (2^(a+1))) :
    controlChart ((wireBasisEquiv (localNumericChart a)).symm (lowBasis (a+1) i)) =
      (readBit i a, lowTail i) := by
  apply Prod.ext
  · rfl
  · rfl

theorem vacuum_control_chart {a : ℕ} (j : Fin (2^a)) :
    controlChart (vacuumInput (lowBasis a j)) = (0,lowBasis a j) := rfl

/-- Whole arbitrary-word coordinate return, including every complex column. -/
theorem numeric_vacuum_named {a : ℕ} (word : List (CliffordGate (Fin a ⊕ Unit)))
    (i : Fin (2^(a+1))) (j : Fin (2^a)) :
    numericVacuumMatrix word i j =
      (relocate controlChart (cliffordCircuitMatrix word))
        (readBit i a, lowTail i) (0,lowBasis a j) := by
  unfold numericVacuumMatrix
  rw [cliffordWord_map_equiv]
  simp only [relocate,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  rw [← low_control_chart a i,← vacuum_control_chart j]
  simp only [Equiv.symm_apply_apply]

theorem numeric_kickback_entry {a : ℕ} (p : Pauli (Fin a)) (qs : List (Fin a))
    (hn : qs.Nodup) (hall : qs.toFinset=Finset.univ)
    (i : Fin (2^(a+1))) (j : Fin (2^a)) :
    numericVacuumMatrix (orderedKickback p qs) i j =
      (1/2 : ℂ) * ((1 : CMatrix (Basis (Fin a)) _) (lowTail i) (lowBasis a j) +
        (if readBit i a=0 then 1 else -1) * p.matrix (lowTail i) (lowBasis a j)) := by
  rw [numeric_vacuum_named]
  exact ordered_kickback_vacuum_entry p qs hn hall _ _ _

/-- Signed Pauli multiplication replaces an exponential matrix summation.
The P*Q order is earned from the chronological word, never commuted away. -/
theorem numeric_swap_entry {a : ℕ} (p q : Pauli (Fin a)) (qs : List (Fin a))
    (hn : qs.Nodup) (hall : qs.toFinset=Finset.univ)
    (i : Fin (2^(a+1))) (j : Fin (2^a)) :
    numericVacuumMatrix (orderedSwap p q qs) i j =
      (1/2 : ℂ) *
        (if readBit i a=0 then (1 : CMatrix (Basis (Fin a)) _) (lowTail i) (lowBasis a j) +
            q.matrix (lowTail i) (lowBasis a j)
          else p.matrix (lowTail i) (lowBasis a j) - (p.multiply q).matrix (lowTail i) (lowBasis a j)) := by
  rw [numeric_vacuum_named,ordered_swap_vacuum_entry p q qs hn hall]
  rw [Pauli.multiply_matrix]

#print axioms low_control_chart
#print axioms vacuum_control_chart
#print axioms numeric_vacuum_named
#print axioms numeric_kickback_entry
#print axioms numeric_swap_entry
end SixBirdsBH.Certificates.NativeVacuum
