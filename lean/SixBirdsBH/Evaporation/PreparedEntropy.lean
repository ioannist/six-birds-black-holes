import SixBirdsBH.Evaporation.ConditionedPreparation
import SixBirdsBH.Evaporation.SignedTableau

noncomputable section
open scoped Matrix

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable {W R B : Type*} [Fintype W] [DecidableEq W]
  [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

/-- Full-state preparation/evolution composition, before any entropy readout. -/
theorem evolvedAtCut_prepend (cut : W ≃ (R ⊕ B))
    (prep word : List (CliffordGate W)) :
    evolvedAtCut cut word (circuitZeroDensity prep) =
      evolvedAtCut cut (prep++word) (basisState (zeroWord W)) := by
  apply density_ext
  change relocate (cutBasisEquiv cut)
    (cliffordCircuitMatrix word * (cliffordCircuitMatrix prep *
      (basisState (zeroWord W)).matrix * (cliffordCircuitMatrix prep)ᴴ) * (cliffordCircuitMatrix word)ᴴ) =
      relocate (cutBasisEquiv cut) (cliffordCircuitMatrix (prep++word) *
        (basisState (zeroWord W)).matrix * (cliffordCircuitMatrix (prep++word))ᴴ)
  simp only [cliffordCircuit_append,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem HasCliffordPreparation.entropy_integral {ρ : Density (Basis W)}
    (hρ : HasCliffordPreparation ρ) (cut : W ≃ (R ⊕ B)) (word : List (CliffordGate W)) :
    ∃ s : ℕ,s ≤ Fintype.card R ∧ renyiTwoBits (evolvedAtCut cut word ρ).marginalRight=s := by
  obtain ⟨prep,hprep⟩ := hρ
  rw [← hprep,evolvedAtCut_prepend]
  exact evolved_zero_entropy_integral cut (prep++word)

/-- Actual signed-row rank return, including the constructed preparation
word. Its existential word comes from a proved source preparation, not from
the desired rank or entropy. -/
theorem HasCliffordPreparation.entropy_rank {ρ : Density (Basis W)}
    (hρ : HasCliffordPreparation ρ) (cut : W ≃ (R ⊕ B)) (word : List (CliffordGate W)) :
    ∃ prep : List (CliffordGate W),circuitZeroDensity prep=ρ ∧
      renyiTwoBits (evolvedAtCut cut word ρ).marginalRight =
        (Fintype.card R-(Fintype.card W-Module.finrank (ZMod 2)
          (generatorRowSpan (signedTableau ((prep++word).map (CliffordGate.map cut.toEmbedding))))) : ℕ) := by
  obtain ⟨prep,hprep⟩ := hρ
  refine ⟨prep,hprep,?_⟩
  rw [← hprep,evolvedAtCut_prepend]
  have h := stabilizerRadiation_signedTableau_rank
    ((prep++word).map (CliffordGate.map cut.toEmbedding))
  rw [stabilizerRadiation_at_cut] at h
  rwa [Fintype.card_congr cut] at ⊢

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

theorem quantumConditioned_entropy_integral (f : F → Bool)
    (cut : QuantumWires D F Z ≃ (R ⊕ B)) (word : List (CliffordGate (QuantumWires D F Z))) :
    ∃ s : ℕ,s ≤ Fintype.card R ∧
      renyiTwoBits (evolvedAtCut cut word (quantumConditioned f)).marginalRight=s :=
  (quantumConditioned_prepared f).entropy_integral cut word

theorem quantumConditioned_entropy_rank (f : F → Bool)
    (cut : QuantumWires D F Z ≃ (R ⊕ B)) (word : List (CliffordGate (QuantumWires D F Z))) :
    ∃ prep : List (CliffordGate (QuantumWires D F Z)),circuitZeroDensity prep=quantumConditioned f ∧
      renyiTwoBits (evolvedAtCut cut word (quantumConditioned f)).marginalRight =
        (Fintype.card R-(Fintype.card (QuantumWires D F Z)-Module.finrank (ZMod 2)
          (generatorRowSpan (signedTableau ((prep++word).map (CliffordGate.map cut.toEmbedding))))) : ℕ) :=
  (quantumConditioned_prepared f).entropy_rank cut word

theorem quantumPurified_entropy_integral
    (cut : (QuantumWires D F Z ⊕ F) ≃ (R ⊕ B))
    (word : List (CliffordGate (QuantumWires D F Z ⊕ F))) :
    ∃ s : ℕ,s ≤ Fintype.card R ∧ renyiTwoBits (evolvedAtCut cut word
      ((quantumFormationPurified (D:=D) (F:=F) (Z:=Z)).reindex
        (sumBasisEquiv (QuantumWires D F Z) F).symm)).marginalRight=s :=
  quantumFormationPurified_prepared.entropy_integral cut word

theorem classicalPurified_entropy_integral (d : D → Bool)
    (cut : (ClassicalWires D F Z ⊕ F) ≃ (R ⊕ B))
    (word : List (CliffordGate (ClassicalWires D F Z ⊕ F))) :
    ∃ s : ℕ,s ≤ Fintype.card R ∧ renyiTwoBits (evolvedAtCut cut word
      ((classicalFormationPurified (F:=F) (Z:=Z) d).reindex
        (sumBasisEquiv (ClassicalWires D F Z) F).symm)).marginalRight=s :=
  (classicalFormationPurified_prepared d).entropy_integral cut word

end SixBirdsBH.Evaporation
