import SixBirdsBH.Decoding.RuntimeOutput.Return
import SixBirdsBH.Decoding.LiteralNative.Terminal

noncomputable section
set_option maxHeartbeats 2400000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.RuntimeRecord
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Decoding.Status.Readout
open SixBirdsBH.Decoding.LiteralNative SixBirdsBH.Decoding.LiteralChart
open SixBirdsBH.Decoding.RuntimeInput SixBirdsBH.Decoding.RuntimeOutput

section Matrix
variable {I : Type} [Fintype I] [DecidableEq I]
/-- Arbitrary complex block, not a reference block assumed positive. -/
theorem basis_sandwich_trace (M : CMatrix I I) (a : I) :
    Matrix.trace ((basisState a).matrix*M*(basisState a).matrix)=M a a := by
  calc
    _=Matrix.trace ((basisState a).matrix*((basisState a).matrix*M)) :=
      Matrix.trace_mul_comm _ _
    _=Matrix.trace (((basisState a).matrix*(basisState a).matrix)*M) := by
      rw [Matrix.mul_assoc]
    _=M a a := by rw [(basisState_hasPureKet a).idempotent,trace_basis_matrix]
end Matrix

variable {W R B : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]
  [Nonempty R] [Fintype B] [DecidableEq B]

def fullZReadoutFamily (q : W) (decode : Basis W→B) :=
  readoutFamily (allZInstruction q).instrument decode

/-- Actual all-Z primitive/free handler; all measured quantum outputs discarded. -/
theorem fullZ_reference_entry (q : W) (decode : Basis W→B)
    (ρ : Density (R×Basis W)) (r s : R) (b c : B) :
    (((fullZReadoutFamily q decode).withReference R).apply ρ).matrix (r,b) (s,c)=
      if b=c then ∑h : Basis W,if decode h=b then ρ.matrix (r,h) (s,h) else 0 else 0 := by
  rw [fullZReadoutFamily,readout_reference_entry]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  congr 1
  change Matrix.trace (krausMap ((allZInstruction q).instrument.op h) (referenceBlock ρ r s))=_
  have hop (k : Unit) : (allZInstruction q).instrument.op h k=(basisState h).matrix := by
    cases k
    exact allZ_operator q h
  simp only [krausMap,Fintype.sum_unique,hop,
    (basisState h).positive.isHermitian.eq,basis_sandwich_trace,referenceBlock]

#print axioms basis_sandwich_trace
#print axioms fullZ_reference_entry
end SixBirdsBH.Decoding.RuntimeRecord
