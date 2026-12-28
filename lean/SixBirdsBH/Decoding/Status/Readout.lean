import SixBirdsBH.Access.BellRecords
import SixBirdsBH.Recovery.MeasurePrepare
import SixBirdsBH.Decoding.AncillasOutputs
import SixBirdsBH.Decoding.Status.Nonorthogonal

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Decoding.Status.Readout
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access

variable {I O Ω K B : Type*} [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] [Fintype Ω] [DecidableEq Ω]
  [Fintype K] [Fintype B] [DecidableEq B]

/-- Complete channel representation of a fixed free classical handler.
This denotational construction adds no claim about the program's resource bill. -/
def readoutFamily (M : Instrument I O Ω K) (decode : Ω → B) :=
  M.recorded.comp (measurePrepareFamily (basisPOVM (Ω × O))
    basis_povm_projective (fun p => decode p.1))

theorem basis_handler_probability {A : Type*} [Fintype A] [DecidableEq A]
    (q : Density A) (f : A → B) (b : B) :
    outcomeProbability (basisPOVM B) b
      ((measurePrepareFamily (basisPOVM A) basis_povm_projective f).apply q)=
      ∑ a, if f a=b then (q.matrix a a).re else 0 := by
  rw [basis_probability]
  change (krausMap (measurePrepareFamily (basisPOVM A) basis_povm_projective f).op
    q.matrix b b).re=_
  rw [measurePrepare_map]
  simp_rw [trace_effect_real, basis_probability]
  simp [Matrix.sum_apply,Matrix.smul_apply,basisState,Density.pure,Matrix.vecMulVec,
    Complex.re_sum,apply_ite,eq_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : b=f a <;> simp [h]

theorem readout_probability (M : Instrument I O Ω K) (decode : Ω → B)
    (ρ : Density I) (b : B) :
    outcomeProbability (basisPOVM B) b ((readoutFamily M decode).apply ρ)=
      ((M.outcomeLaw ρ).push decode).mass b := by
  rw [readoutFamily,KrausFamily.comp_apply,basis_handler_probability]
  simp only [Fintype.sum_prod_type, M.recorded_entry,ite_true]
  change (∑ ω,∑ o,if decode ω=b then (M.branch ω ρ.matrix o o).re else 0)=
    ∑ ω,if decode ω=b then M.probability ω ρ else 0
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : decode ω=b
  · simp [h,Instrument.probability,Matrix.trace,Matrix.diag,Complex.re_sum]
  · simp [h]

variable {W : Type} [Fintype W] [DecidableEq W]

def nativeReadoutFamily {cap depth : ℕ} (c : MultiCode W B cap depth) :=
  readoutFamily (realizedProgram c.1.val c.2.1.val c.2.2.1)
    (fun h => c.2.2.2 h.1.2)

theorem native_readout_probability {cap depth : ℕ} (c : MultiCode W B cap depth)
    (ρ : Density (Basis W)) (b : B) :
    outcomeProbability (basisPOVM B) b ((nativeReadoutFamily c).apply ρ)=
      (codeReadout c ρ).mass b :=
  readout_probability _ _ _ _

/-- Soundness in the native input chart, uniformly over ancillary caps,
finite depths, output choices, and every free classical map. -/
theorem native_exact_separation {cap depth : ℕ} (c : MultiCode W Bool cap depth)
    (ρ σ : Density (Basis W))
    (hzero : (codeReadout c ρ).mass true=0)
    (hone : (codeReadout c σ).mass true=1) : ρ.matrix*σ.matrix=0 := by
  apply Memory.actual_continuation_separation (nativeReadoutFamily c) (basisPOVM Bool) ρ σ
  · simpa only [native_readout_probability] using hzero
  · simpa only [native_readout_probability] using hone

/-- Every finite complete instrument and every fixed free handler is excluded;
there is no depth, finite ancillary width, or record-cardinality bound here. -/
theorem nonorthogonal_no_instrument (M : Instrument Qubit O Ω K) (decode : Ω → Bool) :
    ¬ (((M.outcomeLaw (SixBirdsBH.Decoding.Status.Nonorthogonal.rows false)).push decode).mass true=0 ∧
       ((M.outcomeLaw (SixBirdsBH.Decoding.Status.Nonorthogonal.rows true)).push decode).mass true=1) := by
  intro h
  apply SixBirdsBH.Decoding.Status.Nonorthogonal.no_exact_complete_readout (readoutFamily M decode) (basisPOVM Bool)
  simpa only [readout_probability] using h

#print axioms basis_handler_probability
#print axioms readout_probability
#print axioms native_readout_probability
#print axioms native_exact_separation
#print axioms nonorthogonal_no_instrument
end SixBirdsBH.Decoding.Status.Readout
