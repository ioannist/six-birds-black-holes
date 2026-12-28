import SixBirdsBH.Closure.SourceIndependence.ZeroCodeScope
import SixBirdsBH.Decoding.QuantumUnitGate

/-! Actual one-H layer on a named physical wire, with its charged native
constructor, zero fresh count, full reference and singleton output.
The physical gate precedes output trace; no discard-then-free-H oracle
is added to the language. Source-specific minimum assembly is separate. -/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Closure.SourceIndependence.OneGateScope
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding
open SixBirdsBH.Closure.SourceIndependence.ZeroCodeScope

set_option maxHeartbeats 2400000
attribute [local instance] Classical.propDecidable

variable {W R : Type*} [Fintype W] [DecidableEq W]
  [Fintype R] [DecidableEq R]

/-- Literal physical singleton chart, not an arbitrary quantum basis chart. -/
def oneWireChart (q : W) : Basis W ≃
    (Basis Unit × Basis (Unselected ({q} : Finset W))) :=
  (outputChart {q}).trans
    (Equiv.prodCongr (wireBasisEquiv (singletonWireEquiv q)) (Equiv.refl _))

theorem physical_output_trace (q : W) (rho : Density (R × Basis W)) :
    physicalOutput q rho=
      (rho.reindex (referenceTraceChart R (oneWireChart q))).marginalRight := by
  rw [physicalOutput,output_reference]
  rw [← density_marginal_reindex_prod _
    (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv (singletonWireEquiv q)))
    (Equiv.refl (Basis (Unselected ({q} : Finset W))))]
  rw [density_reindex_trans]
  rfl

private theorem single_entry (g : OneGate) (q : W) (a b : Basis W) :
    embedSingle g q a b=g.matrix (a q) (b q)*
      (if (fun w : {w : W // w≠q}=>a w.val)=
        (fun w=>b w.val) then 1 else 0) := by
  simp [embedSingle,relocate,wireBasisEquiv,singleSplit,tensorOnSum,
    sumBasisEquiv,unitBasisEquiv,Matrix.kronecker_apply,Matrix.one_apply]

private theorem unit_single_entry (g : OneGate) (a b : Basis Unit) :
    (PlacedGate.single g ()).matrix a b=g.matrix (a ()) (b ()) := by
  change embedSingle g () a b=_
  rw [single_entry]
  have he : (fun w : {w : Unit // w≠()}=>a w.val)=
      (fun w=>b w.val) := by
    funext w
    exact (w.property (Subsingleton.elim _ _)).elim
  rw [if_pos he,mul_one]

private theorem physical_gate_chart (g : OneGate) (q : W) :
    relocate (oneWireChart q) (PlacedGate.single g q).matrix=
      (PlacedGate.single g ()).matrix ⊗ₖ
        (1 : CMatrix (Basis (Unselected ({q} : Finset W))) _) := by
  ext ⟨a,u⟩ ⟨b,v⟩
  have hq (a : Basis Unit) (u : Basis (Unselected ({q} : Finset W))) :
      (oneWireChart q).symm (a,u) q=a () := by
    simp [oneWireChart,outputChart,wireBasisEquiv,singletonWireEquiv]
  have hr : ((fun w : {w : W // w≠q}=>(oneWireChart q).symm (a,u) w.val)=
      (fun w=>(oneWireChart q).symm (b,v) w.val)) ↔ u=v := by
    constructor
    · intro h
      funext p
      have hp : p.val≠q := by simpa using p.property
      have hh := congrFun h ⟨p.val,hp⟩
      simpa [oneWireChart,outputChart,wireBasisEquiv,singletonWireEquiv,hp] using hh
    · intro h
      subst v
      funext p
      simp [oneWireChart,outputChart,wireBasisEquiv,singletonWireEquiv,p.property]
  change embedSingle g q ((oneWireChart q).symm (a,u))
      ((oneWireChart q).symm (b,v))=_
  rw [single_entry,hq,hq]
  simp only [hr,Matrix.kronecker_apply,Matrix.one_apply,unit_single_entry]

private theorem reference_gate_chart (g : OneGate) (q : W) :
    relocate (referenceTraceChart R (oneWireChart q))
      ((1 : CMatrix R R) ⊗ₖ (PlacedGate.single g q).matrix)=
      ((1 : CMatrix R R) ⊗ₖ (PlacedGate.single g ()).matrix) ⊗ₖ
        (1 : CMatrix (Basis (Unselected ({q} : Finset W))) _) := by
  ext ⟨⟨r,a⟩,u⟩ ⟨⟨s,b⟩,v⟩
  have hh := congrArg (fun M : CMatrix
    (Basis Unit × Basis (Unselected ({q} : Finset W))) _ => M (a,u) (b,v))
      (physical_gate_chart g q)
  change (PlacedGate.single g q).matrix ((oneWireChart q).symm (a,u))
      ((oneWireChart q).symm (b,v))=
    (PlacedGate.single g ()).matrix a b *
      (1 : CMatrix (Basis (Unselected ({q} : Finset W))) _) u v at hh
  change (1 : CMatrix R R) r s *
    (PlacedGate.single g q).matrix ((oneWireChart q).symm (a,u))
      ((oneWireChart q).symm (b,v))=
    ((1 : CMatrix R R) r s * (PlacedGate.single g ()).matrix a b) *
      (1 : CMatrix (Basis (Unselected ({q} : Finset W))) _) u v
  rw [hh]
  ring

/-- Exact full-reference local-gate/trace intertwining, before any source condition. -/
theorem physical_single_gate_return (g : OneGate) (q : W)
    (rho : Density (R × Basis W)) :
    physicalOutput q
      (((isometryFamily (PlacedGate.single g q).matrix
        (PlacedGate.single g q).isometry).withReference R).apply rho)=
      ((isometryFamily (PlacedGate.single g ()).matrix
        (PlacedGate.single g ()).isometry).withReference R).apply
          (physicalOutput q rho) := by
  simp only [physical_output_trace,isometryFamily_reference,density_reindex_encode]
  apply density_ext
  change partialTraceRight
    (relocate (referenceTraceChart R (oneWireChart q))
        ((1 : CMatrix R R) ⊗ₖ (PlacedGate.single g q).matrix) *
      (rho.reindex (referenceTraceChart R (oneWireChart q))).matrix *
      (relocate (referenceTraceChart R (oneWireChart q))
        ((1 : CMatrix R R) ⊗ₖ (PlacedGate.single g q).matrix))ᴴ) =
    ((1 : CMatrix R R) ⊗ₖ (PlacedGate.single g ()).matrix) *
      partialTraceRight (rho.reindex (referenceTraceChart R (oneWireChart q))).matrix *
        ((1 : CMatrix R R) ⊗ₖ (PlacedGate.single g ()).matrix)ᴴ
  rw [reference_gate_chart]
  exact partialTraceRight_local_isometry _ _ (by simp [IsEncoding]) _

/-- Literal native coherent code: one H layer, no fresh ancillas, actual output q. -/
def oneHCode (cap : ℕ) (q : W) : CoherentCircuit.Code W Unit cap 1 :=
  CoherentCircuit.ofLayers ⟨0,by omega⟩
    [singletonLayer (.single .h q)] (by simp) {q} (singletonWireEquiv q)

theorem one_H_bill (cap : ℕ) (q : W) :
    (oneHCode cap q).val.1.1.val=0 ∧
    multiDepth (oneHCode cap q).val.1.2.1.val=1 ∧
    multiGateDepth (oneHCode cap q).val.1.2.1.val=1 ∧
    multiMeasurementRounds (oneHCode cap q).val.1.2.1.val=0 ∧
    multiGateCount (oneHCode cap q).val.1.2.1.val=1 ∧
    multiTCount (oneHCode cap q).val.1.2.1.val=0 := by
  simp [oneHCode,CoherentCircuit.ofLayers,layerInstructions,multiDepth,
    multiGateDepth,multiMeasurementRounds,multiGateCount,multiTCount,
    MultiInstruction.isGate,MultiInstruction.gateCount,MultiInstruction.tCount,
    singletonLayer,PlacedGate.tCost]

/-- This SAME paid native code applies H physically before tracing other wires. -/
theorem one_H_reference_return (cap : ℕ) (q : W)
    (rho : Density (R × Basis W)) :
    CoherentCircuit.run (oneHCode cap q) rho=
      ((isometryFamily (PlacedGate.single .h ()).matrix
        (PlacedGate.single .h ()).isometry).withReference R).apply
          (physicalOutput q rho) := by
  change (realizedQuantum 0
    (layerInstructions [singletonLayer (.single .h q)]) {q} rho).reindex
      (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv (singletonWireEquiv q))) = _
  rw [realized_quantum_zero_ancilla,CoherentCircuit.layer_reference_return]
  have hm : layerWordMatrix [singletonLayer (.single .h q)]=
      (PlacedGate.single .h q).matrix := by
    simp [layerWordMatrix,gateLayerMatrix,singletonLayer_word,placedWordMatrix]
  simp only [hm]
  exact physical_single_gate_return .h q rho

theorem unit_H_recovers :
    ((isometryFamily (PlacedGate.single .h ()).matrix
      (PlacedGate.single .h ()).isometry).withReference (Basis Unit)).apply
        unitQuantumSource=bellDensity (Basis Unit) := by
  apply density_reindex_injective (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)
  rw [unit_gate_reference_chart,unit_source_chart,bellDensity_reindex]
  exact one_hadamard_decoder_success

/-- Actual-source hypothesis is a physical one-wire marginal, not an installed decoder. -/
theorem one_H_exact {cap : ℕ} (q : W) (rho : Density (Basis Unit × Basis W))
    (hsource : physicalOutput q rho=unitQuantumSource) :
    CoherentCircuit.ExactSuccess (oneHCode cap q) rho := by
  change CoherentCircuit.run (oneHCode cap q) rho=bellDensity (Basis Unit)
  rw [one_H_reference_return,hsource,unit_H_recovers]

theorem native_one_H_exists (cap : ℕ) (q : W)
    (rho : Density (Basis Unit × Basis W))
    (hsource : physicalOutput q rho=unitQuantumSource) : QuantumExactAt rho cap 1 :=
  ⟨(oneHCode cap q).val,one_H_exact q rho hsource⟩

/-- Immediate actual n3 cut2 consumer, using the ORIGINAL emitted D marginal. -/
theorem rainbow_one_H_exact (cap : ℕ) :
    CoherentCircuit.ExactSuccess (oneHCode cap false) rainbowRadiation :=
  one_H_exact false rainbowRadiation rainbow_D_output

theorem rainbow_native_one_H_exists (cap : ℕ) :
    QuantumExactAt rainbowRadiation cap 1 :=
  native_one_H_exists cap false rainbowRadiation rainbow_D_output

#print axioms physical_output_trace
#print axioms physical_single_gate_return
#print axioms one_H_bill
#print axioms one_H_reference_return
#print axioms unit_H_recovers
#print axioms one_H_exact
#print axioms native_one_H_exists
#print axioms rainbow_one_H_exact
#print axioms rainbow_native_one_H_exists

end SixBirdsBH.Closure.SourceIndependence.OneGateScope
