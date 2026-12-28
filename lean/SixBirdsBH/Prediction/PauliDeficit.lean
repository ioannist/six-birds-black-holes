import SixBirdsBH.Evaporation.PauliSpectral

noncomputable section
open scoped ENNReal

namespace SixBirdsBH.Prediction
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Information

variable {X Y Z R B : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]
  [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

def pauliEntropyReadout (rounding : ℝ → Z) (ρ : Density (JointBasis R B))
    (U : CMatrix (JointBasis R B) (JointBasis R B)) (hU : IsClifford U)
    (frames : X → CutPauli R B) (x : X) : Z :=
  rounding (renyiTwoBits (evolvedCatalog ρ U hU.1 (frames x)).marginalRight)

/-- A derived physical input to the probability calculus: all positive-mass
catalog elements have the same next entropy readout under a fixed Clifford.
Current observations may be any finite lens; the dynamics is not averaged. -/
theorem pauli_entropy_intrinsic_zero (μ : FiniteLaw X) (current : X → Y)
    (rounding : ℝ → Z) (ρ : Density (JointBasis R B))
    (U : CMatrix (JointBasis R B) (JointBasis R B)) (hU : IsClifford U)
    (frames : X → CutPauli R B) :
    intrinsicDeficit μ current
      (fun x => FiniteLaw.point (pauliEntropyReadout rounding ρ U hU frames x)) = 0 := by
  apply (intrinsicDeficit_zero_iff_fiber_constant _ _ _).mpr
  intro x x' _ _ _
  apply congrArg FiniteLaw.point
  unfold pauliEntropyReadout
  rw [pauli_catalog_rounded rounding ρ U hU (frames x),
    pauli_catalog_rounded rounding ρ U hU (frames x')]

/-- Hawking or any other macro kernel is charged entirely on the law-error
coordinate for this declared physical family, at each fixed dynamics/cut. -/
theorem pauli_entropy_loss_is_misspecification (μ : FiniteLaw X) (current : X → Y)
    (rounding : ℝ → Z) (ρ : Density (JointBasis R B))
    (U : CMatrix (JointBasis R B) (JointBasis R B)) (hU : IsClifford U)
    (frames : X → CutPauli R B) (K : Y → FiniteLaw Z) :
    predictiveLoss μ current
        (fun x => FiniteLaw.point (pauliEntropyReadout rounding ρ U hU frames x)) K =
      misspecification μ current
        (fun x => FiniteLaw.point (pauliEntropyReadout rounding ρ U hU frames x)) K := by
  rw [markov_kl_decomposition, pauli_entropy_intrinsic_zero, zero_add]

end SixBirdsBH.Prediction
