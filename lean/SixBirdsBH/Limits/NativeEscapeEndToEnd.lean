import SixBirdsBH.Limits.NativeDegreeReturn
import SixBirdsBH.Limits.NativeEscapePublishedReturn

/-! The three consumers of the native quartic estimate. The imported
statements concern arbitrary real matrix groups and geometric degrees.
Every width uses the same dimension-only function of BB, with the
Corollary 1.2 conversion and the exponent from (1.2). -/
noncomputable section
namespace SixBirdsBH.Limits.NativeEscapeEndToEnd
open SixBirdsBH.Evaporation SixBirdsBH.Decoding
open NativeEscapeBeckerBreuillard NativeEscapeLength NativeEscapeSource NativeDegree
open NativeEscapeBudget EarlyClassical NativeWordSource NativeJointProfile NativeSaturationProfile
open NativeEscapeRealApplication NativeEscapePublishedReturn
open Depth.NativeDepthReturn Depth.NativeDepthThreshold
open Filter
open scoped Topology

/-- Becker–Breuillard arXiv:2512.15364v1, Thm 1.3 and Cor 1.2, §3 and
(7.1). The positive gap constant of Thm 1.1 is dimension-only. -/
structure Published where
  gap : ℕ → ℝ
  positive : ∀ d, 0 < d → 0 < gap d
  law : ∀ (d : Type) [Fintype d] [DecidableEq d], 0 < Fintype.card d →
    BB13 d ((gap (Fintype.card d))^2 / 2)
  degrees : SectionThree
  bezout : BB71

def epsilon (bb : Published) (W : Type) [Fintype W] :=
  (bb.gap (2 * 2^Fintype.card W))^2 / 2

theorem epsilon_pos (bb : Published) (W : Type) [Fintype W] : 0 < epsilon bb W :=
  div_pos (sq_pos_of_pos (bb.positive _ (by positivity))) (by norm_num)

variable (bb : Published)

theorem specialized (W : Type) [Fintype W] [DecidableEq W] :
    BeckerBreuillard13 (Basis W) (epsilon bb W) := by
  apply source_specialization
  have he : Fintype.card (Basis W ⊕ Basis W) = 2 * 2^Fintype.card W := by
    simp [Basis, two_mul]
  unfold epsilon
  rw [← he]
  intro J G R _ _ _ _ x z V E
  exact bb.law (Basis W ⊕ Basis W) (by rw [he]; positivity) x z V E

theorem quartic (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
    (hW : 4 ≤ Fintype.card W) (L : ℕ) :
    QuarticEscapeInput W L (B W) (decay (Basis W) (epsilon bb W)) :=
  quartic_from_beckerBreuillard hW L (epsilon_pos bb W) (specialized bb W)
    (nativeGeometry _ bb.degrees bb.bezout)

variable {D F Z : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
variable {n : ℕ} (order : ClassicalWires D F Z ≃ Fin (n+1))
local notation "W" => ClassicalWires D F Z

theorem clocks {L : ℕ} {depth : Fin n → ℕ} (p : D) (hW : 4 ≤ Fintype.card W)
    (hL : sufficientLength (n+1) (B W) (decay (Basis W) (epsilon bb W)) ≤ L) :
    eventMass (nativeHistoryLaw order L depth) (fun h => ¬PhysicalReturn order h) ≤
      Real.exp (-((n+1 : ℕ) : ℝ)) :=
  native_history_failure order p hW (epsilon_pos bb W) (specialized bb W)
    (nativeGeometry _ bb.degrees bb.bezout) hL

theorem decoder (L : ℕ) (depth : Fin n → ℕ) (cap : ℕ)
    (p : D) (hW : 4 ≤ Fintype.card W)
    (hL : requiredDecoderDepth W D cap (B W) (decay (Basis W) (epsilon bb W)) ≤ L) :
    eventMass (nativeHistoryLaw order L depth)
      (fun h => ∃ c : CoherentCircuit.Code W D cap (scramblingBudget W), TerminalSuccess order h c) ≤
      Real.exp (-(Fintype.card W : ℝ)) :=
  native_decoder_failure order L depth cap p hW (epsilon_pos bb W) (specialized bb W)
    (nativeGeometry _ bb.degrees bb.bezout) hL

theorem joint (j : ℕ) (hj : 0 < j) (depth : Fin n → ℕ) (p : D) (w : ℕ)
    (hN : 4 ≤ n+1) :
    catalogueJointFailureProbability j hj order (B W) (decay (Basis W) (epsilon bb W)) depth
      (profileRadius (n+1) (Fintype.card D) w) ≤ jointFailureBill j (n+1) w :=
  native_catalogue_joint order j hj depth p w hN (epsilon_pos bb W) (specialized bb W)
    (nativeGeometry _ bb.degrees bb.bezout)

section GrowingFamilies

variable {Formation Padding : ℕ → Type} [∀ r, Fintype (Formation r)] [∀ r, DecidableEq (Formation r)]
  [∀ r, Fintype (Padding r)] [∀ r, DecidableEq (Padding r)]

theorem joint_convergence (j : ℕ) (hj : 0 < j) (sizes : ℕ → ℕ)
    (orders : ∀ r, ClassicalWires D (Formation r) (Padding r) ≃ Fin (sizes r+1))
    (depth : ∀ r, Fin (sizes r) → ℕ) (p : D)
    (hN : Tendsto (fun r => sizes r+1) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun r => catalogueJointFailureProbability j hj (orders r)
      (B (ClassicalWires D (Formation r) (Padding r)))
      (decay (Basis (ClassicalWires D (Formation r) (Padding r)))
        (epsilon bb (ClassicalWires D (Formation r) (Padding r)))) (depth r) ε) atTop (𝓝 0) :=
  native_catalogue_joint_convergence j hj sizes orders depth p hN
    (fun r => epsilon bb (ClassicalWires D (Formation r) (Padding r)))
    (fun _ => epsilon_pos bb _) (fun _ => specialized bb _)
    (fun _ => nativeGeometry _ bb.degrees bb.bezout) ε hε

end GrowingFamilies

#print axioms specialized
#print axioms quartic
#print axioms clocks
#print axioms decoder
#print axioms joint
#print axioms joint_convergence
end SixBirdsBH.Limits.NativeEscapeEndToEnd
