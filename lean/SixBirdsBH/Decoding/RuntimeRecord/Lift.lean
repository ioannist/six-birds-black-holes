import SixBirdsBH.Decoding.RuntimeRecord.Native

noncomputable section
set_option maxHeartbeats 2600000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.RuntimeRecord
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Decoding.Status.Readout
open SixBirdsBH.Decoding.NativeOutput SixBirdsBH.Decoding.NativeClassicalOutput
open SixBirdsBH.Decoding.LiteralNative SixBirdsBH.Decoding.LiteralChart
open SixBirdsBH.Decoding.RuntimeInput SixBirdsBH.Decoding.RuntimeOutput

section Trace
variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
theorem trace_spectator_projector (M : CMatrix (U×I) _) (h : I) :
    Matrix.trace (((1 : CMatrix U U) ⊗ₖ (basisState h).matrix)*M*
      (((1 : CMatrix U U) ⊗ₖ (basisState h).matrix))ᴴ)=∑u,M (u,h) (u,h) := by
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,Matrix.kronecker_apply,basisState,Density.pure,
    Matrix.vecMulVec,Matrix.one_apply,apply_ite]
end Trace

variable {P E : Type} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]

def spectatorChart (A : Finset P) : Basis ((P ⊕ E) ⊕ Unit) ≃
    (Basis E × (Basis (Unselected A) × Basis (Selected A ⊕ Fin 1))) :=
  (fullAccessChart (E:=E) A).trans
    { toFun := fun x=>(x.1.1,(x.2,x.1.2))
      invFun := fun x=>((x.1,x.2.2),x.2.1)
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }

/-- The actual primitive is local fullZ; unselected physical is identity, NOT measured. -/
theorem lifted_Z_operator (A : Finset P) (h : Basis (Selected A ⊕ Fin 1)) :
    (((allZInstruction (Sum.inr (0 : Fin 1) : Selected A ⊕ Fin 1)).instrument).withReference (Basis (Unselected A))).op h ()=
      (1 : CMatrix (Basis (Unselected A)) _) ⊗ₖ (basisState h).matrix := by
  change (1 : CMatrix (Basis (Unselected A)) _) ⊗ₖ
    (allZInstruction (Sum.inr (0 : Fin 1) : Selected A ⊕ Fin 1)).instrument.op h ()=_
  rw [allZ_operator]

/-- Actual local allZ/free handler, lifted by identity and with original E retained.
Every quantum output of the measured physical instrument is discarded. -/
def liftedRecord (A : Finset P) (σ : Density (Basis ((P ⊕ E) ⊕ Unit))) :
    Density (Basis E × (Fin 1→Bool)) :=
  ((readoutFamily
    (((allZInstruction (Sum.inr (0 : Fin 1) : Selected A ⊕ Fin 1)).instrument).withReference (Basis (Unselected A)))
    (fun h : Basis (Selected A ⊕ Fin 1)=>readBits (namedOutputChart h).1)).withReference (Basis E)).apply
      (σ.reindex (spectatorChart A))

theorem lifted_record_entry (A : Finset P) (σ : Density (Basis ((P ⊕ E) ⊕ Unit)))
    (e f : Basis E) (b c : Fin 1→Bool) :
    (liftedRecord A σ).matrix (e,b) (f,c)=
      if b=c then ∑h : Basis (Selected A ⊕ Fin 1),if readBits (namedOutputChart h).1=b then
        ∑u : Basis (Unselected A),(σ.reindex (fullAccessChart A)).matrix ((e,h),u) ((f,h),u)
      else 0 else 0 := by
  rw [liftedRecord,readout_reference_entry]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  congr 1
  change Matrix.trace (krausMap
    ((((allZInstruction (Sum.inr (0 : Fin 1) : Selected A ⊕ Fin 1)).instrument).withReference (Basis (Unselected A))).op h)
    (referenceBlock (σ.reindex (spectatorChart A)) e f))=_
  have hop (k : Unit) :
      (((allZInstruction (Sum.inr (0 : Fin 1) : Selected A ⊕ Fin 1)).instrument).withReference (Basis (Unselected A))).op h k=
        (1 : CMatrix (Basis (Unselected A)) _) ⊗ₖ (basisState h).matrix := by
    cases k;exact lifted_Z_operator A h
  simp only [krausMap,Fintype.sum_unique,hop,trace_spectator_projector]
  rfl

theorem lifted_record_local (A : Finset P) (σ : Density (Basis ((P ⊕ E) ⊕ Unit))) :
    liftedRecord A σ=
      ((fullZReadoutFamily (.inr (0 : Fin 1))
        (fun h : Basis (Selected A ⊕ Fin 1)=>readBits (namedOutputChart h).1)).withReference (Basis E)).apply
        ((σ.reindex (fullAccessChart A)).marginalRight) := by
  apply density_ext
  ext ⟨e,b⟩ ⟨f,c⟩
  rw [lifted_record_entry,fullZ_reference_entry]
  rfl

/-- Same actual full decoder, primitive measurement, handler, and native cq record. -/
theorem full_classical_record (A : Finset P)
    (word : List (CliffordGate (Selected A ⊕ Unit))) (ρ : Density (Basis P×Basis E)) :
    liftedRecord A (fullDecoded A word ρ)=
      actualNativeClassicalRecord
        (SixBirdsBH.Decoding.MultiAncilla.liftPairWord (0 : Fin 1) word) (jointAccess A ρ) := by
  rw [lifted_record_local,full_evolved,←native_record_fullZ]

#print axioms trace_spectator_projector
#print axioms lifted_Z_operator
#print axioms lifted_record_entry
#print axioms lifted_record_local
#print axioms full_classical_record
end SixBirdsBH.Decoding.RuntimeRecord
