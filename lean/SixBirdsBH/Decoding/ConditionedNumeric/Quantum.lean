import SixBirdsBH.Decoding.RuntimeOutput.Return

noncomputable section
set_option maxHeartbeats 2400000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.ConditionedNumeric
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Prediction
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsBH.Decoding.LiteralNative SixBirdsBH.Decoding.LiteralChart
open SixBirdsBH.Decoding.RuntimeInput SixBirdsBH.Decoding.RuntimeOutput
open SixBirdsBH.Decoding.NativeOutput

theorem joint_conditioned_access (S : LegalSchedule originalOrder5)
    (c : EvaporationClock 5) (J : Finset OriginalP5) (formation : OriginalF5→Bool) :
    jointAccess (accessSet (order:=originalOrder5) c J)
      (S.state (quantumScheduleInitial (D:=OriginalD5) (Z:=OriginalZ5) formation) c.val)=
      conditionedReferenceAccess S c J formation := by
  rfl

/-- SAME supplied word for every formation, in the actual numeric runtime. -/
theorem numeric_conditioned_quantum (S : LegalSchedule originalOrder5)
    (c : EvaporationClock 5) (J : Finset OriginalP5) (sX sZ : BinaryLabel OriginalP5)
    (hsX:sX∈blankLabels) (hsZ:sZ∈blankLabels)
    (hpX:(suppliedPhysical (S.compiled c.val) false 0 sX).binary∈
      supportedOn (accessSet (order:=originalOrder5) c J))
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈
      supportedOn (accessSet (order:=originalOrder5) c J))
    (formation : OriginalF5→Bool) :
    numericOutput S c J (Equiv.refl OriginalD5) (quantumUnitWord S c J sX sZ)
      (quantumScheduleInitial (D:=OriginalD5) (Z:=OriginalZ5) formation)=
        bellDensity (Basis OriginalD5) := by
  rw [numeric_output_native,joint_conditioned_access,actualNativeReferenceOutput_eq_named]
  change namedOutput (suppliedQuantumWord S c J sX sZ (original5List c J))
    (conditionedReferenceAccess S c J formation)=_
  rw [←native_quantum_code_run]
  exact supplied_quantum_uniform_formation S c J sX sZ hsX hsZ hpX hpZ _
    (originalAscending_nodup _ _) (originalAscending_complete _ _) formation

/-- Literal [Ref,fresh], with the first declared wire as LOW bit. -/
def pairReadoutChart : Fin 4 ≃ (Basis (Fin 1)×Basis (Fin 1)) :=
  ((lowBasis 2).trans (wireBasisEquiv (finSumFinEquiv : Fin 1⊕Fin 1≃Fin 2).symm)).trans
    (sumBasisEquiv (Fin 1) (Fin 1))

theorem pairReadout_roles (i : Fin 4) :
    (pairReadoutChart i).1=(fun _=>readBit (k:=2) i 0) ∧
    (pairReadoutChart i).2=(fun _=>readBit (k:=2) i 1) := by
  constructor <;> funext q
  · have h:q=0:=Subsingleton.elim _ _
    subst q
    rfl
  · have h:q=0:=Subsingleton.elim _ _
    subst q
    rfl

theorem numeric_conditioned_quantum_LOW_entry (S : LegalSchedule originalOrder5)
    (c : EvaporationClock 5) (J : Finset OriginalP5) (sX sZ : BinaryLabel OriginalP5)
    (hsX:sX∈blankLabels) (hsZ:sZ∈blankLabels)
    (hpX:(suppliedPhysical (S.compiled c.val) false 0 sX).binary∈
      supportedOn (accessSet (order:=originalOrder5) c J))
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈
      supportedOn (accessSet (order:=originalOrder5) c J))
    (formation : OriginalF5→Bool) (i j : Fin 4) :
    relocate pairReadoutChart.symm
      (numericOutput S c J (Equiv.refl OriginalD5) (quantumUnitWord S c J sX sZ)
        (quantumScheduleInitial (D:=OriginalD5) (Z:=OriginalZ5) formation)).matrix i j=
      (bellDensity (Basis (Fin 1))).matrix
        ((fun _=>readBit (k:=2) i 0),(fun _=>readBit (k:=2) i 1))
        ((fun _=>readBit (k:=2) j 0),(fun _=>readBit (k:=2) j 1)) := by
  rw [numeric_conditioned_quantum S c J sX sZ hsX hsZ hpX hpZ formation]
  change (bellDensity (Basis (Fin 1))).matrix (pairReadoutChart i) (pairReadoutChart j)=_
  have h (r : Fin 4) : pairReadoutChart r=((fun _=>readBit (k:=2) r 0),(fun _=>readBit (k:=2) r 1)) :=
    Prod.ext (pairReadout_roles r).1 (pairReadout_roles r).2
  rw [h i,h j]

#print axioms joint_conditioned_access
#print axioms numeric_conditioned_quantum
#print axioms pairReadout_roles
#print axioms numeric_conditioned_quantum_LOW_entry
end SixBirdsBH.Decoding.ConditionedNumeric
