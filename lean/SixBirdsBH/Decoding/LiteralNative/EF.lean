import SixBirdsBH.Decoding.LiteralNative.Output

noncomputable section
set_option maxHeartbeats 2600000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.LiteralNative
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Access SixBirdsBH.Decoding.PartialCut SixBirdsBH.Recovery.InputKernel
open SixBirdsBH.Decoding.NativeOutput SixBirdsBH.Decoding.NativeLeftReturn
open SixBirdsBH.Decoding.NativeClassicalOutput SixBirdsBH.Decoding.BellReturn
open SixBirdsBH.Decoding.PartialCutCoherentCompiler SixBirdsBH.Decoding.MultiAncilla
variable {F Z : Type} [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires (Fin 1) F Z≃Fin n}

def classicalPurifiedNativeOutput (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires (Fin 1) F Z)) (sZ : BinaryLabel (ClassicalWires (Fin 1) F Z))
    (qs : List (Selected (accessSet (order:=order) c J))) (diary : Fin 1→Bool) :=
  actualNativeReferenceOutput (suppliedClassicalWord S c J sZ qs)
    (jointAccess (accessSet (order:=order) c J)
      (S.state (classicalFormationPurified (F:=F) (Z:=Z) diary) c.val))

/-- The actual paid native gate prefix returns the diary AND the original EF,
including every off-diagonal EF entry. The final full-Z law is a later readout. -/
theorem classical_purified_native_EF_return (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires (Fin 1) F Z)) (sZ : BinaryLabel (ClassicalWires (Fin 1) F Z))
    (hsZ:sZ∈blankLabels)
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈supportedOn (accessSet (order:=order) c J))
    (qs : List (Selected (accessSet (order:=order) c J))) (hn:qs.Nodup) (hall:qs.toFinset=Finset.univ)
    (diary : Fin 1→Bool) :
    classicalPurifiedNativeOutput S c J sZ qs diary=
      ((S.state (classicalFormationPurified (F:=F) (Z:=Z) diary) c.val).reindex
        (Equiv.prodComm _ _)).marginalRight.tensor (basisState (flagWord diary)) := by
  classical
  let A:=accessSet (order:=order) c J
  let γ:=jointAccess A (S.state (classicalFormationPurified (F:=F) (Z:=Z) diary) c.val)
  let Q:=suppliedAccess (S.compiled c.val) A true 0 sZ
  let word:=suppliedClassicalWord S c J sZ qs
  let Z0:=(registerPauli true (0 : Fin 1)).matrix
  let K:=globalRadiation (D:=Fin 1) Q.matrix*globalAxis true (0 : Fin 1)
  have hK:K=tensorOnSum Q.matrix Z0 := by
    dsimp only [K,globalRadiation,Z0]
    rw [globalAxis_register,←tensorOnSum_mul,Matrix.mul_one,Matrix.one_mul]
  have hz:Z0*(basisState (zeroWord (Fin 1))).matrix=(basisState (zeroWord (Fin 1))).matrix := by
    dsimp only [Z0]
    rw [registerPauli_single_matrix]
    exact singletonZ_vacuum_left_fixed 0
  have hp:=reference_prepared_product_eigen γ Q.matrix Z0 (if diary 0 then (-1 : ℂ) else 1)
    (supplied_joint_classical_purified_axis S c A 0 sZ hsZ hpZ diary) hz
  rw [←hK] at hp
  have hw:cliffordCircuitMatrix word*K=tensorOnSum (1 : CMatrix (Basis (Selected A)) _) Z0*cliffordCircuitMatrix word := by
    calc
      _=globalAxis true (0 : Fin 1)*cliffordCircuitMatrix word :=
        kickbackOnOne_Z Q qs hn hall (suppliedAccess_hermitian _ _ true 0 sZ hsZ hpZ)
      _=_ := by rw [globalAxis_register]
  have he:=actualNativeReferenceOutput_prepared_eigen word γ K Z0 (if diary 0 then (-1 : ℂ) else 1) hp hw
  have ht:=one_bit_reference_product
    (actualNativeReferenceOutput word γ) (diary 0) he
  have hd:(fun _ : Fin 1=>diary 0)=diary := by funext d;fin_cases d;rfl
  rw [hd,actualNativeReferenceOutput_reference,jointAccess_environment] at ht
  exact ht

def coherentNativeOutput (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires (Fin 1) F Z))
    (sX sZ : BinaryLabel (ClassicalWires (Fin 1) F Z))
    (qs : List (Selected (accessSet (order:=order) c J))) :=
  actualNativeReferenceOutput (suppliedQuantumWord S c J sX sZ qs)
    (jointAccess (accessSet (order:=order) c J)
      (S.state (coherentInitial (D:=Fin 1) (F:=F) (Z:=Z)) c.val))

theorem coherent_native_EF_generator (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires (Fin 1) F Z))
    (sX sZ : BinaryLabel (ClassicalWires (Fin 1) F Z)) (hsX:sX∈blankLabels) (hsZ:sZ∈blankLabels)
    (hpX:(suppliedPhysical (S.compiled c.val) false 0 sX).binary∈supportedOn (accessSet (order:=order) c J))
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈supportedOn (accessSet (order:=order) c J))
    (qs : List (Selected (accessSet (order:=order) c J))) (hn:qs.Nodup) (hall:qs.toFinset=Finset.univ)
    (b : Bool) :
    (tensorOnSum (registerPauli b (0 : Fin 1)).matrix (1 : CMatrix (Basis F) _) ⊗ₖ
      (registerPauli b (0 : Fin 1)).matrix)*(coherentNativeOutput S c J sX sZ qs).matrix=
      (coherentNativeOutput S c J sX sZ qs).matrix := by
  classical
  let A:=accessSet (order:=order) c J
  let γ:=jointAccess A (S.state (coherentInitial (D:=Fin 1) (F:=F) (Z:=Z)) c.val)
  let P:=suppliedAccess (S.compiled c.val) A false 0 sX
  let Q:=suppliedAccess (S.compiled c.val) A true 0 sZ
  let word:=suppliedQuantumWord S c J sX sZ qs
  have hP:=suppliedAccess_hermitian (S.compiled c.val) A false 0 sX hsX hpX
  have hQ:=suppliedAccess_hermitian (S.compiled c.val) A true 0 sZ hsZ hpZ
  have hPQ:=suppliedAccess_anticommute (S.compiled c.val) A 0 sX sZ hsX hsZ hpX
  cases b with
  | false =>
    apply actualNativeReferenceOutput_left_fixed word γ
      (tensorOnSum (registerPauli false (0 : Fin 1)).matrix (1 : CMatrix (Basis F) _)) P.matrix
      (registerPauli false (0 : Fin 1)).matrix
    · exact supplied_joint_coherent_axis S c A false 0 sX hsX hpX
    · rw [←globalAxis_register]
      exact swapOnOne_X P Q qs hn hall hP hPQ
  | true =>
    apply actualNativeReferenceOutput_left_fixed word γ
      (tensorOnSum (registerPauli true (0 : Fin 1)).matrix (1 : CMatrix (Basis F) _)) Q.matrix
      (registerPauli true (0 : Fin 1)).matrix
    · exact supplied_joint_coherent_axis S c A true 0 sZ hsZ hpZ
    · rw [←globalAxis_register]
      exact swapOnOne_Z P Q qs hn hall hQ hPQ

def originalCoherentEF (S : LegalSchedule order) (c : EvaporationClock n) : Density (Basis F) :=
  let ρ:=S.state (coherentInitial (D:=Fin 1) (F:=F) (Z:=Z)) c.val
  let env:=(ρ.reindex (Equiv.prodComm _ _)).marginalRight
  (env.reindex environmentEFChart).marginalRight

/-- Ref/output Bell times the UNCHANGED original EF marginal for this same
literal paid code. No diagonal or merely conjugation-symmetric criterion. -/
theorem coherent_native_EF_return (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires (Fin 1) F Z))
    (sX sZ : BinaryLabel (ClassicalWires (Fin 1) F Z)) (hsX:sX∈blankLabels) (hsZ:sZ∈blankLabels)
    (hpX:(suppliedPhysical (S.compiled c.val) false 0 sX).binary∈supportedOn (accessSet (order:=order) c J))
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈supportedOn (accessSet (order:=order) c J))
    (qs : List (Selected (accessSet (order:=order) c J))) (hn:qs.Nodup) (hall:qs.toFinset=Finset.univ) :
    (coherentNativeOutput S c J sX sZ qs).reindex efBellChart=
      (originalCoherentEF S c).tensor (bellDensity (Basis (Fin 1))) := by
  classical
  let A:=accessSet (order:=order) c J
  let γ:=jointAccess A (S.state (coherentInitial (D:=Fin 1) (F:=F) (Z:=Z)) c.val)
  let word:=suppliedQuantumWord S c J sX sZ qs
  have he:∀b d,((1 : CMatrix (Basis F) _) ⊗ₖ
      ((registerPauli b d).matrix ⊗ₖ (registerPauli b d).matrix))*
        ((coherentNativeOutput S c J sX sZ qs).reindex efBellChart).matrix=
        ((coherentNativeOutput S c J sX sZ qs).reindex efBellChart).matrix := by
    intro b d
    fin_cases d
    have h:=congrArg (relocate efBellChart) (coherent_native_EF_generator S c J sX sZ hsX hsZ hpX hpZ qs hn hall b)
    rwa [relocate_mul,efBell_operator] at h
  have ht:=external_bell_product ((coherentNativeOutput S c J sX sZ qs).reindex efBellChart) he
  have hm:=actualNativeReferenceOutput_EF word γ
  rw [jointAccess_environment] at hm
  have hm0:((coherentNativeOutput S c J sX sZ qs).reindex efBellChart).marginalRight=originalCoherentEF S c := by
    simpa only [coherentNativeOutput,word,γ,A,originalCoherentEF] using hm
  rw [hm0] at ht
  exact ht

#print axioms classical_purified_native_EF_return
#print axioms coherent_native_EF_generator
#print axioms coherent_native_EF_return
end SixBirdsBH.Decoding.LiteralNative
