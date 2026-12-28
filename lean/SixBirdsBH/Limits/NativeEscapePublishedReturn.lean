import SixBirdsBH.Limits.NativeEscapeBeckerBreuillard
import SixBirdsBH.Limits.Depth.NativeDepthReturn
import SixBirdsBH.Limits.NativeJointProfile

/-! Endpoints on the original retained history, using one published
quartic-escape application for the three exact consumers. -/

noncomputable section
namespace SixBirdsBH.Limits.NativeEscapePublishedReturn
open SixBirdsBH.Evaporation SixBirdsBH.Decoding
open NativeEscapeBeckerBreuillard NativeEscapeProjectiveDegree NativeEscapeLength
open NativeEscapeBudget EarlyClassical NativeWordSource NativeJointProfile NativeSaturationProfile
open Depth.NativeDepthReturn Depth.NativeDepthThreshold
open Filter
open scoped Topology

variable {D F Z : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
variable {n : ℕ} (order : ClassicalWires D F Z ≃ Fin (n+1))
local notation "W" => ClassicalWires D F Z

theorem native_history_failure {L : ℕ} {depth : Fin n → ℕ} (p : D)
    (hW : 4 ≤ Fintype.card W) {ε' : ℝ} (hε' : 0 < ε')
    (bb : BeckerBreuillard13 (Basis W) ε') (geometry : AffineBezout (Basis W))
    (hL : sufficientLength (n+1) (B W) (decay (Basis W) ε') ≤ L) :
    eventMass (nativeHistoryLaw order L depth) (fun h => ¬PhysicalReturn order h) ≤
      Real.exp (-((n+1 : ℕ) : ℝ)) :=
  native_failure_at_sufficient_length order p hW _ _ (zero_lt_one.trans_le (B_ge_one W))
    (div_pos hε' (by positivity)) (quartic_from_beckerBreuillard hW L hε' bb geometry) hL

theorem native_decoder_failure (L : ℕ) (depth : Fin n → ℕ) (cap : ℕ)
    (p : D) (hW : 4 ≤ Fintype.card W) {ε' : ℝ} (hε' : 0 < ε')
    (bb : BeckerBreuillard13 (Basis W) ε') (geometry : AffineBezout (Basis W))
    (hL : requiredDecoderDepth W D cap (B W) (decay (Basis W) ε') ≤ L) :
    eventMass (nativeHistoryLaw order L depth)
      (fun h => ∃ c : CoherentCircuit.Code W D cap (scramblingBudget W), TerminalSuccess order h c) ≤
      Real.exp (-(Fintype.card W : ℝ)) :=
  terminal_scrambling_budget_probability order L depth cap p hW _ _ (B_ge_one W)
    (div_pos hε' (by positivity)) hL (quartic_from_beckerBreuillard hW L hε' bb geometry)

theorem native_catalogue_joint (j : ℕ) (hj : 0 < j) (depth : Fin n → ℕ) (p : D) (w : ℕ)
    (hN : 4 ≤ n+1) {ε' : ℝ} (hε' : 0 < ε')
    (bb : BeckerBreuillard13 (Basis W) ε') (geometry : AffineBezout (Basis W)) :
    catalogueJointFailureProbability j hj order (B W) (decay (Basis W) ε') depth
      (profileRadius (n+1) (Fintype.card D) w) ≤ jointFailureBill j (n+1) w := by
  have hW : 4 ≤ Fintype.card W := by
    rw [Fintype.card_congr order, Fintype.card_fin]
    exact hN
  exact catalogue_joint_finite_radius j hj order _ _ depth p w hN (B_ge_one W)
    (div_pos hε' (by positivity)) (quartic_from_beckerBreuillard hW _ hε' bb geometry)

section GrowingFamilies

variable {Formation Padding : ℕ → Type} [∀ r, Fintype (Formation r)] [∀ r, DecidableEq (Formation r)]
  [∀ r, Fintype (Padding r)] [∀ r, DecidableEq (Padding r)]

/-- The imported escape law pays the growing-family premise at each native
width on the same sequence of catalogue laws. -/
theorem native_catalogue_joint_convergence (j : ℕ) (hj : 0 < j) (sizes : ℕ → ℕ)
    (orders : ∀ r, ClassicalWires D (Formation r) (Padding r) ≃ Fin (sizes r+1))
    (depth : ∀ r, Fin (sizes r) → ℕ) (p : D)
    (hN : Tendsto (fun r => sizes r+1) atTop atTop)
    (ε' : ℕ → ℝ) (hε' : ∀ r, 0 < ε' r)
    (bb : ∀ r, BeckerBreuillard13 (Basis (ClassicalWires D (Formation r) (Padding r))) (ε' r))
    (geometry : ∀ r, AffineBezout (Basis (ClassicalWires D (Formation r) (Padding r))))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun r => catalogueJointFailureProbability j hj (orders r)
      (B (ClassicalWires D (Formation r) (Padding r)))
      (decay (Basis (ClassicalWires D (Formation r) (Padding r))) (ε' r)) (depth r) ε) atTop (𝓝 0) := by
  refine catalogue_joint_failure_convergence j hj sizes orders depth _ _ p hN
    (fun r => B_ge_one (ClassicalWires D (Formation r) (Padding r)))
    (fun r => div_pos (hε' r) (by positivity)) (fun r hr => ?_) ε hε
  have hr' : 4 ≤ Fintype.card (ClassicalWires D (Formation r) (Padding r)) := by
    rw [Fintype.card_congr (orders r), Fintype.card_fin]
    exact hr
  exact quartic_from_beckerBreuillard hr' _ (hε' r) (bb r) (geometry r)

end GrowingFamilies

#print axioms native_history_failure
#print axioms native_decoder_failure
#print axioms native_catalogue_joint
#print axioms native_catalogue_joint_convergence

end SixBirdsBH.Limits.NativeEscapePublishedReturn
