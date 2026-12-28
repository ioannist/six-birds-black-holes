import SixBirdsBH.Limits.Depth.NativeDecoderExistence
import SixBirdsBH.Limits.Depth.NativeDecoderPolynomial

/-!
SOURCE CONSTRUCTION ONLY; the primary agent owns compiler checking.

Actual coherent Code -> same physical channel -> actual pulled-back POVM ->
the quadratic zero locus. Success is tested on NativeDecoderExistence's
fullSource, namely the original E_F-retaining purification followed by the
actual reference/full-access marginal and its full-selected-wire renaming.
Bell extremality earns one decoder uniform over all formation members;
the actual Choi diagonal then earns its action on every diary/formation
basis preparation. No code-dependent response or desired effect is a field.

No native-source probability, code count, convergence, or final coherent
depth lower bound is asserted here.
-/

noncomputable section
set_option maxHeartbeats 1000000
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Limits.Depth.NativeDecoderReadout
attribute [local instance] Classical.propDecidable

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding SixBirdsBH.Decoding.CoherentCircuit
open SixBirdsBH.Limits.NativeCoherentClassical
open SixBirdsBH.Limits.NativeEscapeBudget
open NativeDecoderExistence NativeDecoderPolynomial

local instance decoderHistoryFintype {W : Type*} [Fintype W] [DecidableEq W]
    (w : List (MultiInstruction W)) : Fintype (MultiHistory w) :=
  SixBirdsBH.Instruments.programHistoryFintype _

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {cap depth : ℕ}

/-- Only the original full-selected wire chart is placed before the actual
code family. No fresh measurement or success-selected channel is introduced. -/
def selectedDecoder (c : Code (ClassicalWires D F Z) D cap depth) :=
  (reindexFamily (wireBasisEquiv (fullSelectedEquiv (P:=ClassicalWires D F Z)))).comp
    (quantumCodeFamily c.val)

private theorem reindex_apply {I O : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (e : I ≃ O) (ρ : Density I) :
    (reindexFamily e).apply ρ = ρ.reindex e := by
  apply density_ext
  ext i j
  simp [KrausFamily.apply,krausMap,reindexFamily,traceFamily,attachUnit,
    Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Equiv.apply_eq_iff_eq_symm_apply,Density.reindex]

theorem selectedDecoder_exact (c : Code (ClassicalWires D F Z) D cap depth)
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (hs : ExactSuccess c (fullSource U hU)) :
    ((selectedDecoder c).withReference (Basis D)).apply
      (referenceAccess (coherentState U hU Finset.univ))=bellDensity (Basis D) := by
  have hc := KrausFamily.comp_reference_apply (R:=Basis D)
    (reindexFamily (wireBasisEquiv (fullSelectedEquiv (P:=ClassicalWires D F Z))))
    (quantumCodeFamily c.val) (referenceAccess (coherentState U hU Finset.univ))
  have hr := reindexFamily_reference
    (wireBasisEquiv (fullSelectedEquiv (P:=ClassicalWires D F Z)))
    (referenceAccess (coherentState U hU Finset.univ))
  exact hc.trans ((congrArg ((quantumCodeFamily c.val).withReference (Basis D)).apply hr).trans
    ((quantumCodeFamily_run c.val (fullSource U hU)).trans hs))

/-- The SAME native decoder works on every unknown formation-conditioned
Bell input, earned from the original purification and Bell extremality. -/
theorem selectedDecoder_uniform_formation (c : Code (ClassicalWires D F Z) D cap depth)
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (hs : ExactSuccess c (fullSource U hU)) :
    ∀ f : F → Bool, ((selectedDecoder c).withReference (Basis D)).apply
      (conditionedBellAccess U hU Finset.univ f)=bellDensity (Basis D) :=
  recovery_uniform_formation U hU Finset.univ (selectedDecoder c)
    (selectedDecoder_exact c U hU hs)

/-- Actual physical code family, uniformly for ALL original classical diary
and formation inputs after the same arbitrary physical encoding U. -/
theorem code_uniform_classical_return (c : Code (ClassicalWires D F Z) D cap depth)
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (hs : ExactSuccess c (fullSource U hU)) (d : D → Bool) (f : F → Bool) :
    (quantumCodeFamily c.val).apply ((classicalConditioned (Z:=Z) d f).encode U hU)=
      basisState (flagWord d) := by
  have hh := uniform_decoder_classical_density U hU Finset.univ (selectedDecoder c)
    (selectedDecoder_uniform_formation c U hU hs) d f
  have hc := KrausFamily.comp_apply
    (reindexFamily (wireBasisEquiv (fullSelectedEquiv (P:=ClassicalWires D F Z))))
    (quantumCodeFamily c.val) (classicalCut U hU Finset.univ d f)
  have hr := (reindex_apply
    (wireBasisEquiv (fullSelectedEquiv (P:=ClassicalWires D F Z)))
    (classicalCut U hU Finset.univ d f)).trans
      (NativeBudgetReturn.full_classical_cut_reindex U hU d f)
  exact (hc.trans (congrArg (quantumCodeFamily c.val).apply hr)).symm.trans hh

/-- Complete physical-input POVM obtained from the very same code channel. -/
def decoderPOVM (c : Code (ClassicalWires D F Z) D cap depth) :
    FinitePOVM (Physical D F Z) (Option (D → Bool)) :=
  pullbackPOVM (quantumCodeFamily c.val) (flagReadoutPOVM D)

theorem decoderPOVM_probability (c : Code (ClassicalWires D F Z) D cap depth)
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (hs : ExactSuccess c (fullSource U hU))
    (d : D → Bool) (f : F → Bool) (a : D → Bool) :
    outcomeProbability (decoderPOVM c) (some a)
      ((classicalConditioned (Z:=Z) d f).encode U hU)=if d=a then 1 else 0 := by
  rw [decoderPOVM,pullback_probability,code_uniform_classical_return c U hU hs d f,
    flagReadout_basis_probability]

/-- One fixed diary-zero effect, independent of the encoded source U. -/
def decoderEffect (c : Code (ClassicalWires D F Z) D cap depth) :
    CMatrix (Physical D F Z) (Physical D F Z) :=
  (decoderPOVM c).effect (some (zeroFlags D))

theorem decoderEffect_positive (c : Code (ClassicalWires D F Z) D cap depth) :
    (decoderEffect c).PosSemidef := (decoderPOVM c).positive _

theorem decoderEffect_response (c : Code (ClassicalWires D F Z) D cap depth)
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (hs : ExactSuccess c (fullSource U hU)) (d : D → Bool) (f : F → Bool) :
    (Matrix.trace (decoderEffect c*((classicalConditioned (Z:=Z) d f).encode U hU).matrix)).re=
      if d=zeroFlags D then 1 else 0 := by
  change outcomeProbability (decoderPOVM c) (some (zeroFlags D))
    ((classicalConditioned (Z:=Z) d f).encode U hU)=_
  exact decoderPOVM_probability c U hU hs d f (zeroFlags D)

theorem decoderEffect_zero_input (c : Code (ClassicalWires D F Z) D cap depth)
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (hs : ExactSuccess c (fullSource U hU)) :
    (Matrix.trace (decoderEffect c*
      ((basisState (originalZeroInput (D:=D) (F:=F) (Z:=Z))).encode U hU).matrix)).re=1 := by
  simpa [classicalConditioned,originalZeroInput] using
    decoderEffect_response c U hU hs (zeroFlags D) (zeroFlags F)

theorem decoderEffect_one_input (c : Code (ClassicalWires D F Z) D cap depth)
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (hs : ExactSuccess c (fullSource U hU)) (p : D) :
    (Matrix.trace (decoderEffect c*
      ((basisState (originalOneInput (F:=F) (Z:=Z) p)).encode U hU).matrix)).re=0 := by
  have hn : oneDiaryBit p≠zeroFlags D := Ne.symm (canonical_diary_ne p)
  simpa [classicalConditioned,originalOneInput,hn] using
    decoderEffect_response c U hU hs (oneDiaryBit p) (zeroFlags F)

/-- Exact coherent success of the actual bounded native code forces its
concrete physical-effect quadratic to vanish on the ACTUAL physical U. -/
theorem exact_success_original_polynomial_zero
    (c : Code (ClassicalWires D F Z) D cap depth)
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (hs : ExactSuccess c (fullSource U hU)) (p : D) :
    MvPolynomial.eval (NativeCutPolynomials.coordinates U)
      (originalDecoderPolynomial (decoderEffect c) p)=0 := by
  unfold originalDecoderPolynomial
  exact decoderPolynomial_zero_of_encoded_responses (decoderEffect c) U hU _ _
    (decoderEffect_zero_input c U hU hs) (decoderEffect_one_input c U hU hs p)

#print axioms selectedDecoder
#print axioms selectedDecoder_exact
#print axioms selectedDecoder_uniform_formation
#print axioms code_uniform_classical_return
#print axioms decoderPOVM
#print axioms decoderPOVM_probability
#print axioms decoderEffect
#print axioms decoderEffect_positive
#print axioms decoderEffect_response
#print axioms decoderEffect_zero_input
#print axioms decoderEffect_one_input
#print axioms exact_success_original_polynomial_zero

end SixBirdsBH.Limits.Depth.NativeDecoderReadout
