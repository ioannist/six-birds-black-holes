import SixBirdsBH.Evaporation.CliffordCircuit
import SixBirdsBH.Prediction.PauliDeficit

noncomputable section
open scoped ENNReal

namespace SixBirdsBH.Prediction
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Information

variable {X Y Z W R B : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
  [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

/-- The physical next entropy readout now obtains its normalizer proof from
the actual H/S/Sdg/X/Z/CX gate word. The catalog hypothesis is still explicit. -/
theorem cliffordCircuit_intrinsic_zero (μ : FiniteLaw X) (current : X → Y)
    (rounding : ℝ → Z) (ρ : Density (JointBasis R B))
    (cut : W ≃ (R ⊕ B)) (word : List (CliffordGate W)) (frames : X → CutPauli R B) :
    intrinsicDeficit μ current (fun x => FiniteLaw.point
      (pauliEntropyReadout rounding ρ (cliffordCutMatrix cut word)
        (cliffordCut_isClifford cut word) frames x)) = 0 :=
  pauli_entropy_intrinsic_zero μ current rounding ρ _ (cliffordCut_isClifford cut word) frames

theorem cliffordCircuit_loss_is_misspecification (μ : FiniteLaw X) (current : X → Y)
    (rounding : ℝ → Z) (ρ : Density (JointBasis R B))
    (cut : W ≃ (R ⊕ B)) (word : List (CliffordGate W))
    (frames : X → CutPauli R B) (K : Y → FiniteLaw Z) :
    predictiveLoss μ current (fun x => FiniteLaw.point
      (pauliEntropyReadout rounding ρ (cliffordCutMatrix cut word)
        (cliffordCut_isClifford cut word) frames x)) K =
      misspecification μ current (fun x => FiniteLaw.point
        (pauliEntropyReadout rounding ρ (cliffordCutMatrix cut word)
          (cliffordCut_isClifford cut word) frames x)) K :=
  pauli_entropy_loss_is_misspecification μ current rounding ρ _
    (cliffordCut_isClifford cut word) frames K

end SixBirdsBH.Prediction
