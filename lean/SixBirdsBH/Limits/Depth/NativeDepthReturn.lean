import SixBirdsBH.Limits.Depth.NativeDecoderReadout
import SixBirdsBH.Limits.Depth.NativePolynomialPool
import SixBirdsBH.Limits.Depth.NativeDepthThreshold

/-!
Actual finite-code exclusion at full radiation under the original retained
native-history law. The universal polynomial escape theorem is an explicit
mathematical import; the decoder polynomial, its properness, and its necessity
for coherent success are constructed from the actual code channel.

Only exact recovery and predeclared finite ancilla caps are covered. The adopted
scrambling coordinate is the source's sufficient two-copy mixing-step budget.
No lower bound relative to sampled word length or minimum operator depth follows.
-/

noncomputable section
open scoped BigOperators Matrix

namespace SixBirdsBH.Limits.Depth.NativeDepthReturn

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeEscapeBudget
open SixBirdsBH.Limits.EarlyClassical
open NativeDecoderExistence NativeDecoderReadout NativeDecoderPolynomial
open NativePolynomialPool NativeDepthThreshold

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ}

/-- Success on the original full-radiation marginal, retaining the original
formation purification in the inaccessible complement before this marginal. -/
def TerminalSuccess (order : ClassicalWires D F Z ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} {cap budget : ℕ}
    (h : NativeHistory order L depth)
    (c : CoherentCircuit.Code (ClassicalWires D F Z) D cap budget) : Prop :=
  CoherentCircuit.ExactSuccess c (terminalSource (nativeSampledSchedule order h))

/-- Literal union over actual coherent codes; no classical-function surrogate
or design-to-hardness implication is used. -/
theorem terminal_exact_code_probability
    (order : ClassicalWires D F Z ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (cap budget : ℕ)
    (diaryWire : D) (hW : 4 ≤ Fintype.card (ClassicalWires D F Z))
    (B decay : ℝ)
    (hEscape : QuarticEscapeInput (ClassicalWires D F Z) L B decay) :
    eventMass (nativeHistoryLaw order L depth)
      (fun h => ∃ c : CoherentCircuit.Code (ClassicalWires D F Z) D cap budget,
        TerminalSuccess order h c) ≤
      (literalCodeCount (ClassicalWires D F Z) D cap budget : ℝ) *
        escapeRate (ClassicalWires D F Z) L B decay := by
  apply native_success_pool_bound order L depth (n+1) (Nat.succ_pos n)
    hW B decay (fun c => originalDecoderPolynomial (decoderEffect c) diaryWire)
    (fun c => (originalDecoderPolynomial_degree (decoderEffect c) diaryWire).trans
      (by decide : 2 ≤ 4))
    (fun c => originalDecoderPolynomial_proper_SU (decoderEffect c) diaryWire hW)
    (TerminalSuccess order) _ hEscape
  intro h c hs
  exact exact_success_original_polynomial_zero c
    ((nativeSampledSchedule order h).prefixMatrix (n+1))
    ((nativeSampledSchedule order h).prefix_isometry (n+1)) hs diaryWire

/-- Every initial length above the constructed literal-code bill has actual
exact shallow-recovery probability at most exp(-N). -/
theorem terminal_scrambling_budget_probability
    (order : ClassicalWires D F Z ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (cap : ℕ)
    (diaryWire : D) (hW : 4 ≤ Fintype.card (ClassicalWires D F Z))
    (B decay : ℝ) (hB : 1 ≤ B) (hd : 0 < decay)
    (hL : requiredDecoderDepth (ClassicalWires D F Z) D cap B decay ≤ L)
    (hEscape : QuarticEscapeInput (ClassicalWires D F Z) L B decay) :
    eventMass (nativeHistoryLaw order L depth)
      (fun h => ∃ c : CoherentCircuit.Code (ClassicalWires D F Z) D cap
          (scramblingBudget (ClassicalWires D F Z)), TerminalSuccess order h c) ≤
      Real.exp (-(Fintype.card (ClassicalWires D F Z) : ℝ)) := by
  apply (terminal_exact_code_probability order L depth cap
    (scramblingBudget (ClassicalWires D F Z)) diaryWire hW B decay hEscape).trans
  simpa only [escapeRate, NativeEscapeDepth.alphabetSize, mul_assoc] using
    requiredDecoderDepth_failure_bound (ClassicalWires D F Z) D cap L B decay hB hd hL

/-- Taking a maximum with prior source-length requirements preserves the
same-history exclusion bound and all previous sufficient-length requirements. -/
theorem terminal_joint_length_probability
    (order : ClassicalWires D F Z ≃ Fin (n+1))
    (L prior : ℕ) (depth : Fin n → ℕ) (cap : ℕ)
    (diaryWire : D) (hW : 4 ≤ Fintype.card (ClassicalWires D F Z))
    (B decay : ℝ) (hB : 1 ≤ B) (hd : 0 < decay)
    (hL : max prior (requiredDecoderDepth (ClassicalWires D F Z) D cap B decay) ≤ L)
    (hEscape : QuarticEscapeInput (ClassicalWires D F Z) L B decay) :
    eventMass (nativeHistoryLaw order L depth)
      (fun h => ∃ c : CoherentCircuit.Code (ClassicalWires D F Z) D cap
          (scramblingBudget (ClassicalWires D F Z)), TerminalSuccess order h c) ≤
      Real.exp (-(Fintype.card (ClassicalWires D F Z) : ℝ)) :=
  terminal_scrambling_budget_probability order L depth cap diaryWire hW B decay hB hd
    ((le_max_right _ _).trans hL) hEscape

#print axioms TerminalSuccess
#print axioms terminal_exact_code_probability
#print axioms terminal_scrambling_budget_probability
#print axioms terminal_joint_length_probability

end SixBirdsBH.Limits.Depth.NativeDepthReturn
