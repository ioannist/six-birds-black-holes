import SixBirdsBH.Evaporation.ReferenceReturn
import SixBirdsBH.Evaporation.FormationPurification
import SixBirdsBH.Prediction.Saturation

noncomputable section
open scoped Matrix Kronecker

namespace SixBirdsBH.Examples
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction

def emptyRadiationCut (W : Type*) : W ≃ (Fin 0 ⊕ W) where
  toFun := Sum.inr
  invFun := Sum.elim Fin.elim0 id
  left_inv _ := rfl
  right_inv p := by cases p with
    | inl i => exact Fin.elim0 i
    | inr w => rfl

def oneBellState := quantumConditioned (D:=Unit) (F:=Fin 0) (Z:=Fin 0) (fun _ => false)

def oneBellCurrentEntropy : ℝ := renyiTwoBits
  (evolvedAtCut (emptyRadiationCut _) [] oneBellState).marginalRight

def oneBellTerminalEntropy : ℝ := renyiTwoBits
  ((interiorEvolution (oneBellState.reindex quantumReferenceEquiv) 1 (by simp [IsEncoding])).reindex
    (Equiv.prodComm (Basis Unit) (Basis Unit × Basis (Fin 0 ⊕ Fin 0)))).marginalRight

theorem oneBell_current_zero : oneBellCurrentEntropy = 0 := by
  apply le_antisymm
  · simpa [oneBellCurrentEntropy] using renyiTwoBits_le_qubits
      (evolvedAtCut (emptyRadiationCut _) [] oneBellState).marginalRight
  · exact renyiTwoBits_nonneg _

theorem oneBell_terminal_one : oneBellTerminalEntropy = 1 := by
  have h := quantum_full_emission_entropy (D:=Unit) (F:=Fin 0) (Z:=Fin 0)
    (fun _ => false) 1 (by simp [IsEncoding])
  simpa only [Fintype.card_unique, Nat.cast_one] using h

def oneBellEntropy (t : ℕ) : ℝ := if t=0 then oneBellCurrentEntropy else oneBellTerminalEntropy

/-- Actual n=m=1 quantum boundary: no saturated emission step exists.
The only Hawking step agrees; the post-saturation emission interval is empty. -/
theorem oneBell_saturation_boundary :
    ¬Saturated 1 1 oneBellEntropy 0 ∧ Saturated 1 1 oneBellEntropy 1 ∧
      oneBellEntropy 1 = min (oneBellEntropy 0 + 1) 1 ∧
      ¬∃ t : ℕ, 1 ≤ t ∧ t < 1 := by
  simp [Saturated, oneBellEntropy, oneBell_current_zero, oneBell_terminal_one]

/-- A one-bit formation environment changes the actual terminal entropy:
conditioned formation is pure, while tracing its purification gives entropy 1. -/
theorem formation_conditioning_control :
    renyiTwoBits (basisState (zeroWord Unit)) = 0 ∧
      renyiTwoBits (bellDensity (Basis Unit)).marginalRight = 1 := by
  constructor
  · exact (basisState_hasPureKet _).entropy_zero
  · rw [bellDensity_marginal, maximallyMixed_qubits_entropy]
    simp

theorem formation_conditioning_entropy_ne :
    renyiTwoBits (basisState (zeroWord Unit)) ≠
      renyiTwoBits (bellDensity (Basis Unit)).marginalRight := by
  rw [formation_conditioning_control.1, formation_conditioning_control.2]
  norm_num

end SixBirdsBH.Examples
