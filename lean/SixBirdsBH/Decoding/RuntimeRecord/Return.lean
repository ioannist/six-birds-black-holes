import SixBirdsBH.Decoding.RuntimeRecord.Lift

noncomputable section
set_option maxHeartbeats 2800000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.RuntimeRecord
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.LiteralNative SixBirdsBH.Decoding.LiteralChart
open SixBirdsBH.Decoding.RuntimeInput SixBirdsBH.Decoding.RuntimeOutput
open SixBirdsBH.Evaporation.GeometricFrontier SixBirdsBH.Decoding.PartialCut
variable {E : Type} [Fintype E] [DecidableEq E] {e : ℕ}

/-- Actual numeric prefix followed by selected+fresh literal Z, identity on Hole/E. -/
def numericRecord (S : LegalSchedule originalOrder5) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (theta : E ≃ Fin e)
    (word : List (CliffordGate (Selected (accessSet (order:=originalOrder5) c J) ⊕ Unit)))
    (ρ : Density (Basis OriginalP5×Basis E)) :=
  liftedRecord (accessSet (order:=originalOrder5) c J)
    ((numericRun S c J theta word ρ).reindex (wireBasisEquiv (original5RuntimeChart theta)).symm)

/-- Whole actual numeric-runtime readout = SAME local native classical code channel. -/
theorem numeric_record_native (S : LegalSchedule originalOrder5) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (theta : E ≃ Fin e)
    (word : List (CliffordGate (Selected (accessSet (order:=originalOrder5) c J) ⊕ Unit)))
    (ρ : Density (Basis OriginalP5×Basis E)) :
    numericRecord S c J theta word ρ=
      actualNativeClassicalRecord (SixBirdsBH.Decoding.MultiAncilla.liftPairWord (0 : Fin 1) word)
        (jointAccess (accessSet (order:=originalOrder5) c J) (S.state ρ c.val)) := by
  unfold numericRecord numericRun
  rw [←original5_numeric_runtime,density_reindex_symm,full_classical_record]

def originalClassicalEF (S : LegalSchedule originalOrder5) (c : EvaporationClock 5)
    (diary : OriginalD5→Bool) :=
  ((S.state (classicalFormationPurified (F:=OriginalF5) (Z:=OriginalZ5) diary) c.val).reindex
    (Equiv.prodComm _ _)).marginalRight

/-- Original CF-purified source: actual numerical record and unchanged EF. -/
theorem numeric_original_record (S : LegalSchedule originalOrder5) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (sZ : BinaryLabel OriginalP5) (hsZ:sZ∈blankLabels)
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈
      supportedOn (accessSet (order:=originalOrder5) c J)) (diary : OriginalD5→Bool) :
    numericRecord S c J (Equiv.refl OriginalF5) (classicalUnitWord S c J sZ)
      (classicalFormationPurified (F:=OriginalF5) (Z:=OriginalZ5) diary)=
      (originalClassicalEF S c diary).tensor (basisState diary) := by
  rw [numeric_record_native]
  change actualNativeClassicalRecord (suppliedClassicalWord S c J sZ (original5List c J))
    (jointAccess (accessSet (order:=originalOrder5) c J)
      (S.state (classicalFormationPurified (F:=OriginalF5) (Z:=OriginalZ5) diary) c.val))=_
  exact original_classical_purified_record S c J sZ hsZ hpZ _
    (originalAscending_nodup _ _) (originalAscending_complete _ _) diary

/-- The classical bit string is reindexed, not confused with an unmeasured output. -/
def recordBasisChart (F : Type) : (Basis F×(Fin 1→Bool)) ≃ (Basis F×Basis (Fin 1)) :=
  Equiv.prodCongr (Equiv.refl _) (flagWordEquiv (Fin 1))

theorem numeric_original_record_basis (S : LegalSchedule originalOrder5) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (sZ : BinaryLabel OriginalP5) (hsZ:sZ∈blankLabels)
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈
      supportedOn (accessSet (order:=originalOrder5) c J)) (diary : OriginalD5→Bool) :
    (numericRecord S c J (Equiv.refl OriginalF5) (classicalUnitWord S c J sZ)
      (classicalFormationPurified (F:=OriginalF5) (Z:=OriginalZ5) diary)).reindex
      (recordBasisChart OriginalF5)=
      (originalClassicalEF S c diary).tensor (basisState (flagWord diary)) := by
  rw [numeric_original_record S c J sZ hsZ hpZ diary]
  apply density_ext
  change relocate (recordBasisChart OriginalF5)
    ((originalClassicalEF S c diary).matrix ⊗ₖ (basisState diary).matrix)=_
  rw [recordBasisChart,relocate_tensor]
  have h := congrArg Density.matrix (basisState_reindex diary (flagWordEquiv (Fin 1)))
  change relocate (flagWordEquiv (Fin 1)) (basisState diary).matrix=_ at h
  rw [h,flagWordEquiv_apply]
  rfl

/-- Explicit literal LOW-first EF,CLASSICAL-RECORD entries, after all quantum discard. -/
theorem numeric_original_record_LOW_entry (S : LegalSchedule originalOrder5) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (sZ : BinaryLabel OriginalP5) (hsZ:sZ∈blankLabels)
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈
      supportedOn (accessSet (order:=originalOrder5) c J)) (diary : OriginalD5→Bool)
    (i j : Fin (2^(1+1))) :
    relocate (classicalReadoutChart (Equiv.refl OriginalF5)).symm
      ((numericRecord S c J (Equiv.refl OriginalF5) (classicalUnitWord S c J sZ)
        (classicalFormationPurified (F:=OriginalF5) (Z:=OriginalZ5) diary)).reindex
        (recordBasisChart OriginalF5)).matrix i j=
      (originalClassicalEF S c diary).matrix (fun v=>readBit i v.val) (fun v=>readBit j v.val)*
        (basisState (flagWord diary)).matrix (fun _=>readBit i 1) (fun _=>readBit j 1) := by
  rw [numeric_original_record_basis S c J sZ hsZ hpZ diary]
  exact classical_product_readout _ _ _ _ _

#print axioms numeric_record_native
#print axioms numeric_original_record
#print axioms numeric_original_record_basis
#print axioms numeric_original_record_LOW_entry
end SixBirdsBH.Decoding.RuntimeRecord
