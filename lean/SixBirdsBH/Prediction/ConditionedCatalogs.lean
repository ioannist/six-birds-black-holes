import SixBirdsBH.Evaporation.ConditionedStates
import SixBirdsBH.Information.MarkovDecomposition

noncomputable section
open scoped ENNReal

namespace SixBirdsBH.Prediction
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Information

variable {D F Z R B Y A : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
  [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]

def classicalCatalogReadout (rounding : ℝ → A)
    (cut : ClassicalWires D F Z ≃ (R ⊕ B))
    (word : List (CliffordGate (ClassicalWires D F Z)))
    (label : (D → Bool) × (F → Bool)) : A :=
  rounding (renyiTwoBits (evolvedAtCut cut word (classicalConditioned label.1 label.2)).marginalRight)

def quantumCatalogReadout (rounding : ℝ → A)
    (cut : QuantumWires D F Z ≃ (R ⊕ B))
    (word : List (CliffordGate (QuantumWires D F Z))) (formation : F → Bool) : A :=
  rounding (renyiTwoBits (evolvedAtCut cut word (quantumConditioned formation)).marginalRight)

/-- No frame-recognition or state-preparation hypothesis remains: both the
classical state and its Pauli relation are constructed. Dynamics is fixed. -/
theorem classicalCatalog_intrinsic_zero (μ : FiniteLaw ((D → Bool) × (F → Bool)))
    (current : ((D → Bool) × (F → Bool)) → Y) (rounding : ℝ → A)
    (cut : ClassicalWires D F Z ≃ (R ⊕ B))
    (word : List (CliffordGate (ClassicalWires D F Z))) :
    intrinsicDeficit μ current (fun x => FiniteLaw.point (classicalCatalogReadout rounding cut word x)) = 0 := by
  apply (intrinsicDeficit_zero_iff_fiber_constant _ _ _).mpr
  intro x x' _ _ _
  apply congrArg FiniteLaw.point
  unfold classicalCatalogReadout
  rw [classical_catalog_entropy, classical_catalog_entropy]

/-- Quantum diary labels are absent: only formation varies, and the full
input density retains the inaccessible Bell reference on a distinct sum tag. -/
theorem quantumCatalog_intrinsic_zero (μ : FiniteLaw (F → Bool))
    (current : (F → Bool) → Y) (rounding : ℝ → A)
    (cut : QuantumWires D F Z ≃ (R ⊕ B))
    (word : List (CliffordGate (QuantumWires D F Z))) :
    intrinsicDeficit μ current (fun x => FiniteLaw.point (quantumCatalogReadout rounding cut word x)) = 0 := by
  apply (intrinsicDeficit_zero_iff_fiber_constant _ _ _).mpr
  intro x x' _ _ _
  apply congrArg FiniteLaw.point
  unfold quantumCatalogReadout
  rw [quantum_catalog_entropy, quantum_catalog_entropy]

theorem classicalCatalog_loss_is_misspecification
    (μ : FiniteLaw ((D → Bool) × (F → Bool)))
    (current : ((D → Bool) × (F → Bool)) → Y) (rounding : ℝ → A)
    (cut : ClassicalWires D F Z ≃ (R ⊕ B))
    (word : List (CliffordGate (ClassicalWires D F Z))) (K : Y → FiniteLaw A) :
    predictiveLoss μ current (fun x => FiniteLaw.point (classicalCatalogReadout rounding cut word x)) K =
      misspecification μ current (fun x => FiniteLaw.point (classicalCatalogReadout rounding cut word x)) K := by
  rw [markov_kl_decomposition, classicalCatalog_intrinsic_zero, zero_add]

theorem quantumCatalog_loss_is_misspecification (μ : FiniteLaw (F → Bool))
    (current : (F → Bool) → Y) (rounding : ℝ → A)
    (cut : QuantumWires D F Z ≃ (R ⊕ B))
    (word : List (CliffordGate (QuantumWires D F Z))) (K : Y → FiniteLaw A) :
    predictiveLoss μ current (fun x => FiniteLaw.point (quantumCatalogReadout rounding cut word x)) K =
      misspecification μ current (fun x => FiniteLaw.point (quantumCatalogReadout rounding cut word x)) K := by
  rw [markov_kl_decomposition, quantumCatalog_intrinsic_zero, zero_add]

end SixBirdsBH.Prediction
