import SixBirdsBH.Decoding.RuntimeOutput.Channel
import SixBirdsBH.Decoding.LiteralNative.EF
import SixBirdsBH.Decoding.LiteralChart.Readout

noncomputable section
set_option maxHeartbeats 2800000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.RuntimeOutput
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.LiteralNative SixBirdsBH.Decoding.LiteralChart
open SixBirdsBH.Decoding.RuntimeInput SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsBH.Prediction
variable {E : Type} [Fintype E] [DecidableEq E] {e : ℕ}

def numericRun (S : LegalSchedule originalOrder5) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (theta : E ≃ Fin e)
    (word : List (CliffordGate (Selected (accessSet (order:=originalOrder5) c J) ⊕ Unit)))
    (ρ : Density (Basis OriginalP5 × Basis E)) :=
  ((freshSource ((S.state ρ c.val).reindex
    (Equiv.prodCongr (wireBasisEquiv originalOrder5) (wireBasisEquiv theta)))).reindex
    (wireBasisEquiv (runtimeNumericChart 5 e))).encode
    (cliffordCircuitMatrix (numericRuntimeWord
      (mappedSet originalOrder5 (accessSet (order:=originalOrder5) c J)) e
      (word.map (CliffordGate.map
        (original5LocalNumeric (accessSet (order:=originalOrder5) c J)).toEmbedding))))
    (cliffordCircuit_isClifford _).1

/-- The actual runtime keep(E,fresh)/discardALLphysical basis, via explicit roles. -/
def numericOutputChart (theta : E ≃ Fin e) : Basis (Fin (5+e+1)) ≃
    ((Basis E × Basis (Fin 1)) × Basis OriginalP5) :=
  (wireBasisEquiv (original5RuntimeChart theta)).symm.trans fullOutputChart

def numericOutput (S : LegalSchedule originalOrder5) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (theta : E ≃ Fin e)
    (word : List (CliffordGate (Selected (accessSet (order:=originalOrder5) c J) ⊕ Unit)))
    (ρ : Density (Basis OriginalP5 × Basis E)) :=
  ((numericRun S c J theta word ρ).reindex (numericOutputChart theta)).marginalRight

/-- Actual numeric runtime output equals the SAME native code family on original source. -/
theorem numeric_output_native (S : LegalSchedule originalOrder5) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (theta : E ≃ Fin e)
    (word : List (CliffordGate (Selected (accessSet (order:=originalOrder5) c J) ⊕ Unit)))
    (ρ : Density (Basis OriginalP5 × Basis E)) :
    numericOutput S c J theta word ρ=
      actualNativeReferenceOutput (SixBirdsBH.Decoding.MultiAncilla.liftPairWord (0 : Fin 1) word)
        (jointAccess (accessSet (order:=originalOrder5) c J) (S.state ρ c.val)) := by
  unfold numericOutput numericRun
  rw [←original5_numeric_runtime]
  change ((((fullDecoded _ word (S.state ρ c.val)).reindex
    (wireBasisEquiv (original5RuntimeChart theta))).reindex
    (numericOutputChart theta)).marginalRight)=_
  have h : (wireBasisEquiv (original5RuntimeChart theta)).trans (numericOutputChart theta)=
      fullOutputChart := by
    apply Equiv.ext
    intro x
    simp [numericOutputChart]
  rw [density_reindex_trans,h,actual_full_output]

def quantumUnitWord (S : LegalSchedule originalOrder5) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (sX sZ : BinaryLabel OriginalP5) :=
  orderedSwap (suppliedAccess (S.compiled c.val) (accessSet (order:=originalOrder5) c J) false 0 sX)
    (suppliedAccess (S.compiled c.val) (accessSet (order:=originalOrder5) c J) true 0 sZ)
    (original5List c J)

def classicalUnitWord (S : LegalSchedule originalOrder5) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (sZ : BinaryLabel OriginalP5) :=
  orderedKickback (suppliedAccess (S.compiled c.val) (accessSet (order:=originalOrder5) c J) true 0 sZ)
    (original5List c J)

theorem numeric_coherent_EF_return (S : LegalSchedule originalOrder5) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (sX sZ : BinaryLabel OriginalP5)
    (hsX:sX∈SixBirdsBH.Decoding.PartialCut.blankLabels)
    (hsZ:sZ∈SixBirdsBH.Decoding.PartialCut.blankLabels)
    (hpX:(suppliedPhysical (S.compiled c.val) false 0 sX).binary∈
      SixBirdsBH.Decoding.PartialCut.supportedOn (accessSet (order:=originalOrder5) c J))
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈
      SixBirdsBH.Decoding.PartialCut.supportedOn (accessSet (order:=originalOrder5) c J)) :
    (numericOutput S c J (finSumFinEquiv : OriginalD5 ⊕ OriginalF5 ≃ Fin 2)
      (quantumUnitWord S c J sX sZ)
      (coherentInitial (D:=OriginalD5) (F:=OriginalF5) (Z:=OriginalZ5))).reindex efBellChart=
      (originalCoherentEF S c).tensor (bellDensity (Basis (Fin 1))) := by
  rw [numeric_output_native]
  change (coherentNativeOutput S c J sX sZ (original5List c J)).reindex efBellChart=_
  exact coherent_native_EF_return S c J sX sZ hsX hsZ hpX hpZ _
    (originalAscending_nodup _ _) (originalAscending_complete _ _)

theorem numeric_classical_EF_return (S : LegalSchedule originalOrder5) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (sZ : BinaryLabel OriginalP5)
    (hsZ:sZ∈SixBirdsBH.Decoding.PartialCut.blankLabels)
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈
      SixBirdsBH.Decoding.PartialCut.supportedOn (accessSet (order:=originalOrder5) c J))
    (diary : OriginalD5→Bool) :
    numericOutput S c J (Equiv.refl OriginalF5) (classicalUnitWord S c J sZ)
      (classicalFormationPurified (F:=OriginalF5) (Z:=OriginalZ5) diary)=
    ((S.state (classicalFormationPurified (F:=OriginalF5) (Z:=OriginalZ5) diary) c.val).reindex
      (Equiv.prodComm _ _)).marginalRight.tensor (basisState (flagWord diary)) := by
  rw [numeric_output_native]
  change classicalPurifiedNativeOutput S c J sZ (original5List c J) diary=_
  exact classical_purified_native_EF_return S c J sZ hsZ hpZ _
    (originalAscending_nodup _ _) (originalAscending_complete _ _) diary

/-- Literal LOW-first Ref,fresh,EF entries, from actual source and same runtime channel. -/
theorem numeric_coherent_LOW_entry (S : LegalSchedule originalOrder5) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (sX sZ : BinaryLabel OriginalP5)
    (hsX:sX∈SixBirdsBH.Decoding.PartialCut.blankLabels)
    (hsZ:sZ∈SixBirdsBH.Decoding.PartialCut.blankLabels)
    (hpX:(suppliedPhysical (S.compiled c.val) false 0 sX).binary∈
      SixBirdsBH.Decoding.PartialCut.supportedOn (accessSet (order:=originalOrder5) c J))
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈
      SixBirdsBH.Decoding.PartialCut.supportedOn (accessSet (order:=originalOrder5) c J))
    (i j : Fin (2^(1+2))) :
    relocate (coherentReadoutChart (Equiv.refl OriginalF5)).symm
      (numericOutput S c J (finSumFinEquiv : OriginalD5 ⊕ OriginalF5 ≃ Fin 2)
        (quantumUnitWord S c J sX sZ)
        (coherentInitial (D:=OriginalD5) (F:=OriginalF5) (Z:=OriginalZ5))).matrix i j=
    (originalCoherentEF S c).matrix (fun v=>readBit i (2+v.val)) (fun v=>readBit j (2+v.val))*
      (bellDensity (Basis (Fin 1))).matrix
        ((fun _=>readBit i 0),(fun _=>readBit i 1))
        ((fun _=>readBit j 0),(fun _=>readBit j 1)) := by
  apply coherent_bell_readout
  exact congrArg Density.matrix (numeric_coherent_EF_return S c J sX sZ hsX hsZ hpX hpZ)

/-- Separate actual final full-Z/free-handler law, no postmeasurement-state claim. -/
theorem original5_actual_classical_record (S : LegalSchedule originalOrder5) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (sZ : BinaryLabel OriginalP5)
    (hsZ:sZ∈SixBirdsBH.Decoding.PartialCut.blankLabels)
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈
      SixBirdsBH.Decoding.PartialCut.supportedOn (accessSet (order:=originalOrder5) c J))
    (diary : OriginalD5→Bool) (formation : OriginalF5→Bool) :
    codeReadout (SixBirdsBH.Decoding.NativeClassicalOutput.nativeClassicalCode
      (suppliedClassicalWord S c J sZ (original5List c J)))
      (classicalAccessDensity S c J diary formation)=FiniteLaw.point diary :=
  original5_native_classical S c J sZ hsZ hpZ diary formation

#print axioms numeric_output_native
#print axioms numeric_coherent_EF_return
#print axioms numeric_classical_EF_return
#print axioms numeric_coherent_LOW_entry
#print axioms original5_actual_classical_record
end SixBirdsBH.Decoding.RuntimeOutput
