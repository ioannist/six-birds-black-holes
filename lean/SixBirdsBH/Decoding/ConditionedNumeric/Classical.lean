import SixBirdsBH.Decoding.RuntimeRecord.Return

noncomputable section
set_option maxHeartbeats 2800000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.ConditionedNumeric
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Prediction SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Recovery.InputKernel
open SixBirdsBH.Decoding.LiteralNative SixBirdsBH.Decoding.LiteralChart
open SixBirdsBH.Decoding.RuntimeInput SixBirdsBH.Decoding.RuntimeOutput SixBirdsBH.Decoding.RuntimeRecord
open SixBirdsBH.Decoding.NativeOutput SixBirdsBH.Decoding.NativeClassicalOutput
open SixBirdsBH.Decoding.PartialCutCoherentCompiler SixBirdsBH.Decoding.MultiAncilla

section Local
variable {P E I : Type} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I]

/-- The actual two discarded factors can be traced in either order. -/
theorem joint_local_density (A : Finset P) (ρ : Density (Basis P×Basis E)) :
    ((jointAccess A ρ).reindex (Equiv.prodComm _ _)).marginalRight=selectedDensity A ρ := by
  classical
  apply density_ext
  ext a b
  change (∑e,∑u,ρ.matrix ((physicalSelectionChart A).symm (a,u),e)
    ((physicalSelectionChart A).symm (b,u),e))=
    ∑ue : Basis (Unselected A)×Basis E,
      ρ.matrix ((physicalSelectionChart A).symm (a,ue.1),ue.2)
        ((physicalSelectionChart A).symm (b,ue.1),ue.2)
  rw [Fintype.sum_prod_type,Finset.sum_comm]

theorem empty_reference_local_entry (ρ : Density (Basis (Fin 0)×I))
    (r s : Basis (Fin 0)) (a b : I) :
    ((ρ.reindex (Equiv.prodComm _ _)).marginalRight).matrix a b=ρ.matrix (r,a) (s,b) := by
  change (∑e : Basis (Fin 0),ρ.matrix (e,a) (e,b))=_
  rw [Fintype.sum_subsingleton _ r]
  have hs:s=r:=Subsingleton.elim _ _
  rw [hs]

/-- A trivial external register adds no unproved source-eigenstate premise. -/
theorem empty_reference_eigen (ρ : Density (Basis (Fin 0)×I)) (P : CMatrix I I) (ell : ℂ)
    (hp:P*((ρ.reindex (Equiv.prodComm _ _)).marginalRight).matrix=
      ell • ((ρ.reindex (Equiv.prodComm _ _)).marginalRight).matrix) :
    ((1 : CMatrix (Basis (Fin 0)) _) ⊗ₖ P)*ρ.matrix=ell • ρ.matrix := by
  classical
  ext ⟨r,a⟩ ⟨s,b⟩
  have h:=congrArg (fun M=>M a b) hp
  change (∑i,P a i*((ρ.reindex (Equiv.prodComm _ _)).marginalRight).matrix i b)=
    ell*((ρ.reindex (Equiv.prodComm _ _)).marginalRight).matrix a b at h
  simp_rw [empty_reference_local_entry ρ r s] at h
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,
    Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  simpa only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] using h

theorem empty_density_entry (ρ : Density (Basis (Fin 0))) (r s : Basis (Fin 0)) :
    ρ.matrix r s=1 := by
  have h:=ρ.trace_one
  change (∑e : Basis (Fin 0),ρ.matrix e e)=1 at h
  rw [Fintype.sum_subsingleton _ r] at h
  have hs:s=r:=Subsingleton.elim _ _
  simpa only [hs] using h
end Local

def conditionedClassicalEnvironment (S : LegalSchedule originalOrder5) (c : EvaporationClock 5)
    (diary : OriginalD5→Bool) (formation : OriginalF5→Bool) :=
  ((S.state (classicalScheduleInitial (Z:=OriginalZ5) diary formation) c.val).reindex
    (Equiv.prodComm _ _)).marginalRight

theorem numeric_conditioned_classical (S : LegalSchedule originalOrder5)
    (c : EvaporationClock 5) (J : Finset OriginalP5) (sZ : BinaryLabel OriginalP5)
    (hsZ:sZ∈blankLabels)
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈
      supportedOn (accessSet (order:=originalOrder5) c J))
    (diary : OriginalD5→Bool) (formation : OriginalF5→Bool) :
    numericOutput S c J (Equiv.refl (Fin 0)) (classicalUnitWord S c J sZ)
      (classicalScheduleInitial (Z:=OriginalZ5) diary formation)=
      (conditionedClassicalEnvironment S c diary formation).tensor (basisState (flagWord diary)) := by
  classical
  let A:=accessSet (order:=originalOrder5) c J
  let γ:=jointAccess A (S.state (classicalScheduleInitial (Z:=OriginalZ5) diary formation) c.val)
  let Q:=suppliedAccess (S.compiled c.val) A true 0 sZ
  let word:=suppliedClassicalWord S c J sZ (original5List c J)
  let Z0:=(registerPauli true (0 : Fin 1)).matrix
  let K:=globalRadiation (D:=Fin 1) Q.matrix*globalAxis true (0 : Fin 1)
  have hlocal:Q.matrix*((γ.reindex (Equiv.prodComm _ _)).marginalRight).matrix=
      (if diary 0 then (-1 : ℂ) else 1) • ((γ.reindex (Equiv.prodComm _ _)).marginalRight).matrix := by
    dsimp only [γ]
    rw [joint_local_density]
    exact supplied_classical_source_eigen S c J 0 sZ hsZ hpZ diary formation
  have hγ:=empty_reference_eigen γ Q.matrix (if diary 0 then (-1 : ℂ) else 1) hlocal
  have hK:K=tensorOnSum Q.matrix Z0 := by
    dsimp only [K,globalRadiation,Z0]
    rw [globalAxis_register,←tensorOnSum_mul,Matrix.mul_one,Matrix.one_mul]
  have hz:Z0*(basisState (zeroWord (Fin 1))).matrix=(basisState (zeroWord (Fin 1))).matrix := by
    dsimp only [Z0]
    rw [registerPauli_single_matrix]
    exact singletonZ_vacuum_left_fixed 0
  have hp:=reference_prepared_product_eigen γ Q.matrix Z0 (if diary 0 then (-1 : ℂ) else 1) hγ hz
  rw [←hK] at hp
  have hw:cliffordCircuitMatrix word*K=tensorOnSum (1 : CMatrix (Basis (Selected A)) _) Z0*cliffordCircuitMatrix word := by
    calc
      _=globalAxis true (0 : Fin 1)*cliffordCircuitMatrix word :=
        kickbackOnOne_Z Q (original5List c J) (originalAscending_nodup _ _) (originalAscending_complete _ _)
          (suppliedAccess_hermitian _ _ true 0 sZ hsZ hpZ)
      _=_ := by rw [globalAxis_register]
  have he:=actualNativeReferenceOutput_prepared_eigen word γ K Z0 (if diary 0 then (-1 : ℂ) else 1) hp hw
  have ht:=one_bit_reference_product (actualNativeReferenceOutput word γ) (diary 0) he
  have hd:(fun _ : Fin 1=>diary 0)=diary := by funext d;fin_cases d;rfl
  rw [hd,actualNativeReferenceOutput_reference,jointAccess_environment] at ht
  rw [numeric_output_native]
  exact ht

/-- Actual selected+fresh Z round and fresh-bit handler; quantum outputs discarded. -/
theorem numeric_conditioned_record (S : LegalSchedule originalOrder5)
    (c : EvaporationClock 5) (J : Finset OriginalP5) (sZ : BinaryLabel OriginalP5)
    (hsZ:sZ∈blankLabels)
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈
      supportedOn (accessSet (order:=originalOrder5) c J))
    (diary : OriginalD5→Bool) (formation : OriginalF5→Bool) :
    numericRecord S c J (Equiv.refl (Fin 0)) (classicalUnitWord S c J sZ)
      (classicalScheduleInitial (Z:=OriginalZ5) diary formation)=
      (conditionedClassicalEnvironment S c diary formation).tensor (basisState diary) := by
  classical
  rw [numeric_record_native]
  change actualNativeClassicalRecord (suppliedClassicalWord S c J sZ (original5List c J))
    (jointAccess (accessSet (order:=originalOrder5) c J)
      (S.state (classicalScheduleInitial (Z:=OriginalZ5) diary formation) c.val))=_
  rw [actualNativeClassicalRecord_point]
  · rw [jointAccess_environment]
    rfl
  · rw [joint_local_density]
    exact supplied_classical_return S c J sZ hsZ hpZ _ (originalAscending_nodup _ _)
      (originalAscending_complete _ _) diary formation

theorem numeric_conditioned_classical_LOW_entry (S : LegalSchedule originalOrder5)
    (c : EvaporationClock 5) (J : Finset OriginalP5) (sZ : BinaryLabel OriginalP5)
    (hsZ:sZ∈blankLabels)
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈
      supportedOn (accessSet (order:=originalOrder5) c J))
    (diary : OriginalD5→Bool) (formation : OriginalF5→Bool) (i j : Fin 2) :
    relocate (classicalReadoutChart (Equiv.refl (Fin 0))).symm
      (numericOutput S c J (Equiv.refl (Fin 0)) (classicalUnitWord S c J sZ)
        (classicalScheduleInitial (Z:=OriginalZ5) diary formation)).matrix i j=
      (basisState (flagWord diary)).matrix (fun _=>readBit (k:=1) i 0) (fun _=>readBit (k:=1) j 0) := by
  rw [numeric_conditioned_classical S c J sZ hsZ hpZ diary formation]
  change relocate (classicalReadoutChart (Equiv.refl (Fin 0))).symm
    ((conditionedClassicalEnvironment S c diary formation).matrix ⊗ₖ
      (basisState (flagWord diary)).matrix) i j=_
  rw [classical_product_readout,empty_density_entry,one_mul]

theorem numeric_conditioned_record_entry (S : LegalSchedule originalOrder5)
    (c : EvaporationClock 5) (J : Finset OriginalP5) (sZ : BinaryLabel OriginalP5)
    (hsZ:sZ∈blankLabels)
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈
      supportedOn (accessSet (order:=originalOrder5) c J))
    (diary : OriginalD5→Bool) (formation : OriginalF5→Bool)
    (r s : Basis (Fin 0)) (b d : Fin 1→Bool) :
    (numericRecord S c J (Equiv.refl (Fin 0)) (classicalUnitWord S c J sZ)
      (classicalScheduleInitial (Z:=OriginalZ5) diary formation)).matrix (r,b) (s,d)=
        (basisState diary).matrix b d := by
  rw [numeric_conditioned_record S c J sZ hsZ hpZ diary formation]
  change (conditionedClassicalEnvironment S c diary formation).matrix r s*(basisState diary).matrix b d=_
  rw [empty_density_entry,one_mul]

#print axioms joint_local_density
#print axioms empty_reference_local_entry
#print axioms empty_reference_eigen
#print axioms empty_density_entry
#print axioms numeric_conditioned_classical
#print axioms numeric_conditioned_record
#print axioms numeric_conditioned_classical_LOW_entry
#print axioms numeric_conditioned_record_entry
end SixBirdsBH.Decoding.ConditionedNumeric
