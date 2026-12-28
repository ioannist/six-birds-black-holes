import SixBirdsBH.Evaporation.StabilizerRank
import SixBirdsBH.Evaporation.GateTransport

noncomputable section
open scoped Matrix

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable {W V R B : Type*} [Fintype W] [DecidableEq W]
  [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

theorem circuitZeroDensity_map (e : W ≃ V) (word : List (CliffordGate W)) :
    circuitZeroDensity (word.map (CliffordGate.map e.toEmbedding)) =
      (circuitZeroDensity word).reindex (wireBasisEquiv e) := by
  unfold circuitZeroDensity
  rw [density_reindex_encode,basisState_reindex]
  have hz : wireBasisEquiv e (zeroWord W) = zeroWord V := rfl
  rw [hz]
  apply density_ext
  change cliffordCircuitMatrix (word.map (CliffordGate.map e.toEmbedding)) * _ *
    (cliffordCircuitMatrix (word.map (CliffordGate.map e.toEmbedding)))ᴴ = _
  rw [cliffordWord_map_equiv]
  rfl

theorem stabilizerRadiation_at_cut (cut : W ≃ (R ⊕ B)) (word : List (CliffordGate W)) :
    stabilizerRadiation (word.map (CliffordGate.map cut.toEmbedding)) =
      (evolvedAtCut cut word (basisState (zeroWord W))).marginalRight := by
  unfold stabilizerRadiation
  rw [circuitZeroDensity_map,density_reindex_trans]
  rfl

/-- Actual circuit entropy on any named-wire cut is an integer number of
bits. The source is a zero input followed by an actual typed Clifford word. -/
theorem evolved_zero_entropy_integral (cut : W ≃ (R ⊕ B)) (word : List (CliffordGate W)) :
    ∃ s : ℕ, s ≤ Fintype.card R ∧
      renyiTwoBits (evolvedAtCut cut word (basisState (zeroWord W))).marginalRight = s := by
  have h := stabilizerRadiation_integral (word.map (CliffordGate.map cut.toEmbedding))
  rwa [stabilizerRadiation_at_cut] at h

theorem evolved_zero_entropy_rank (cut : W ≃ (R ⊕ B)) (word : List (CliffordGate W)) :
    renyiTwoBits (evolvedAtCut cut word (basisState (zeroWord W))).marginalRight =
      (Fintype.card R : ℝ) - Module.finrank (ZMod 2)
        (coefficientSupport (word.map (CliffordGate.map cut.toEmbedding))) := by
  have h := stabilizerRadiation_entropy_rank (word.map (CliffordGate.map cut.toEmbedding))
  rwa [stabilizerRadiation_at_cut] at h

end SixBirdsBH.Evaporation
