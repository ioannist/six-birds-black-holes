import SixBirdsBH.Access.BellRecords
import SixBirdsBH.Access.JointOriginal

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments SixBirdsBH.Decoding
open SixBirdsBH.Prediction

/-- C is early radiation, B the newly emitted outgoing mode, and A is still
interior at clock two. These are physical labels of the original source. -/
def bellPartnerOrder : PhaseWires ≃ Fin 3 where
  toFun := Sum.elim (fun _ => 2) (Sum.elim Fin.elim0 (fun b => if b then 0 else 1))
  invFun i := ![phaseC,phaseB,phaseA] i
  left_inv p := by
    rcases p with u | f | b
    · cases u; rfl
    · exact Fin.elim0 f
    · cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

def bellPartnerSplit : Fin 3 ≃ Unit ⊕ Bool where
  toFun i := if i=0 then .inl () else .inr (decide (i=2))
  invFun := Sum.elim (fun _ => 0) (fun b => if b then 2 else 1)
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by rcases p with u | b; cases u; rfl; cases b <;> rfl

def bellPartnerWord : List (CliffordGate (Fin 3)) :=
  (bellWord.map (CliffordGate.map (Function.Embedding.inr : Bool ↪ Unit ⊕ Bool))).map
    (CliffordGate.map bellPartnerSplit.symm.toEmbedding)
def bellPartnerOriginalWord := bellPartnerWord.map (CliffordGate.map jointWire.symm.toEmbedding)
def bellPartnerSchedule : LegalSchedule bellPartnerOrder := firstSchedule bellPartnerOrder bellPartnerOriginalWord

def bellPartnerPrepared : Density ThreeQubits := (circuitZeroDensity bellPartnerWord).reindex jointBasis

theorem bell_pair_circuit_return : (circuitZeroDensity bellWord).reindex twoBasisEquiv=bellDensity Qubit := by
  unfold circuitZeroDensity
  rw [density_reindex_encode,basisState_reindex]
  exact bellCircuitDensity_eq_bell

theorem tensor_reindex_pair {I J K L : Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    (ρ : Density I) (σ : Density J) (e : I ≃ K) (f : J ≃ L) :
    (ρ.tensor σ).reindex (Equiv.prodCongr e f)=(ρ.reindex e).tensor (σ.reindex f) := by
  apply density_ext
  rfl

theorem bell_partner_prepared_return : bellPartnerPrepared=(basisState (0 : Qubit)).tensor (bellDensity Qubit) := by
  have hz : circuitZeroDensity ([] : List (CliffordGate Unit))=basisState (zeroWord Unit) := by
    unfold circuitZeroDensity
    exact density_encode_identity _ _
  have ht : circuitZeroDensity (bellWord.map (CliffordGate.map (Function.Embedding.inr : Bool ↪ Unit ⊕ Bool)))=
      wireTensor (basisState (zeroWord Unit)) (circuitZeroDensity bellWord) := by
    simpa only [List.map_nil,List.nil_append,hz] using
      circuitZeroDensity_tensor ([] : List (CliffordGate Unit)) bellWord
  have hc : (sumBasisEquiv Unit Bool).symm.trans ((wireBasisEquiv bellPartnerSplit.symm).trans jointBasis)=
      Equiv.prodCongr unitBasisEquiv twoBasisEquiv := by
    apply Equiv.ext
    intro ⟨a,b⟩
    rfl
  unfold bellPartnerPrepared bellPartnerWord
  rw [circuitZeroDensity_map,ht,wireTensor,density_reindex_trans,density_reindex_trans,hc,
    tensor_reindex_pair,basisState_reindex,bell_pair_circuit_return]
  rfl

/-- Full state return from one original zero-input legal schedule, at the
actual preterminal cut. No density is installed as arbitrary source data. -/
theorem bell_partner_original_source (t : ℕ) (ht : 1≤t) :
    ((bellPartnerSchedule.state (phaseInitial false) t).marginalRight).reindex phasePhysicalChart=bellPartnerPrepared := by
  have hm : relocate (wireBasisEquiv jointWire) (bellPartnerSchedule.cumulative t)=cliffordCircuitMatrix bellPartnerWord := by
    rw [← LegalSchedule.compiled_matrix]
    change relocate _ (cliffordCircuitMatrix ((firstSchedule bellPartnerOrder bellPartnerOriginalWord).compiled t))=_
    rw [first_schedule_compiled_positive bellPartnerOrder _ (by decide) t ht]
    unfold bellPartnerOriginalWord
    rw [cliffordWord_map_equiv]
    exact relocate_inverse _ _
  rw [← joint_physical_chart,← density_reindex_trans]
  unfold phaseInitial
  rw [LegalSchedule.state_physical_marginal,classicalScheduleInitial,density_tensor_marginal,
    density_reindex_encode,joint_initial_return]
  apply density_ext
  have hi : jointInput false=basisState (zeroWord (Fin 3)) := by
    unfold jointInput
    congr 1
    funext i
    fin_cases i <;> rfl
  change relocate jointBasis (relocate (wireBasisEquiv jointWire) (bellPartnerSchedule.cumulative t)*
    (jointInput false).matrix*(relocate (wireBasisEquiv jointWire) (bellPartnerSchedule.cumulative t))ᴴ)=_
  rw [hm,hi]
  rfl

theorem bell_partner_wire_times :
    (bellPartnerOrder phaseC).val=0 ∧ (bellPartnerOrder phaseB).val=1 ∧ (bellPartnerOrder phaseA).val=2 :=
  ⟨rfl,rfl,rfl⟩

/-- Exact quantum partner identification: outgoing B and early C have a Bell
density. This is stronger than substituting an arbitrary recoverable diary. -/
theorem native_early_partner_bell :
    (bellPartnerPrepared.reindex (Equiv.prodComm Qubit (Qubit × Qubit))).marginalRight=bellDensity Qubit := by
  rw [bell_partner_prepared_return]
  apply density_ext
  ext p q
  simp [Density.reindex,Density.marginalRight,partialTraceRight,Density.tensor,
    Matrix.kronecker_apply,basisState,Density.pure,Matrix.vecMulVec]

def bellPartnerGrouped : Density ((Qubit × Qubit) × Qubit) :=
  bellPartnerPrepared.reindex (Equiv.prodAssoc Qubit Qubit Qubit).symm

theorem native_binary_bell_partner_probability (b : Bool) (c : Qubit) :
    binaryBellPartnerInstrument.probability (b,c) bellPartnerGrouped=
      if c=0 then 1/4 else if b then 0 else 1/2 := by
  rw [binaryBellPartnerInstrument,disjoint_record_probability]
  unfold bellPartnerGrouped
  rw [bell_partner_prepared_return]
  cases b <;> fin_cases c <;>
    norm_num [binaryBellPOVM,bell_zero_effect,zPOVM,outcomeProbability,Matrix.trace,
      Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit,Matrix.kronecker_apply,
      Matrix.one_apply,Density.reindex,Density.tensor,basisState,Density.pure,Matrix.vecMulVec,
      bell_density_entry]

/-- Same measured probability law, returned to the actual original legal
evaporation source at the preterminal clock. -/
theorem native_binary_bell_partner_original (b : Bool) (c : Qubit) :
    binaryBellPartnerInstrument.probability (b,c)
      ((((bellPartnerSchedule.state (phaseInitial false) 2).marginalRight).reindex
        phasePhysicalChart).reindex (Equiv.prodAssoc Qubit Qubit Qubit).symm)=
      if c=0 then 1/4 else if b then 0 else 1/2 := by
  rw [bell_partner_original_source 2 (by omega)]
  exact native_binary_bell_partner_probability b c

end SixBirdsBH.Access
