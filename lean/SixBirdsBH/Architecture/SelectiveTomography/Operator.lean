import SixBirdsBH.Architecture.NativeTomography.Return
import SixBirdsBH.Decoding.SelectiveZ

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Architecture.SelectiveTomography
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Access SixBirdsBH.Architecture
open SixBirdsBH.Architecture.NativeTomography
set_option maxHeartbeats 2400000
variable {P : Type*} [Fintype P] [DecidableEq P]

/-- General tensor selection, including every offdiagonal spectator entry. -/
theorem tensor_selection (A : Finset P) (f : P → CMatrix Qubit Qubit) :
    relocate (outputChart A) (FiniteTensor.matrix f)=
      FiniteTensor.matrix (fun q : Selected A => f q.val) ⊗ₖ
        FiniteTensor.matrix (fun q : Unselected A => f q.val) := by
  ext ⟨a,u⟩ ⟨b,v⟩
  change (∏ q : P,f q ((outputChart A).symm (a,u) q) ((outputChart A).symm (b,v) q))=
    (∏ q : Selected A,f q.val (a q) (b q))*(∏ q : Unselected A,f q.val (u q) (v q))
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun q : P => q∈A)]
  congr 1
  · apply Finset.prod_congr (by ext q; simp)
    intro q _
    simp [outputChart,q.property]
  · apply Finset.prod_congr (by ext q; simp)
    intro q _
    simp [outputChart,q.property]

/-- Dependent idle outcome elimination without rewriting through an argument. -/
theorem idle_local_operator (a : Option MeasurementAxis) (ha : a=none) (h : LocalOutcome a) :
    (localMeasurement a).op h ()=1 := by
  subst a
  rfl

theorem z_local_operator (a : Option MeasurementAxis) (ha : a=some .z) (h : LocalOutcome a) :
    (localMeasurement a).op h ()=(basisState (cast (congrArg LocalOutcome ha) h)).matrix := by
  subst a
  rfl

def selectiveZRound (A : Finset P) (hA : A.Nonempty) : PauliRound P :=
  ⟨fun q => if q∈A then some .z else none,by
    obtain ⟨q,hq⟩:=hA
    exact ⟨q,by simp [hq]⟩⟩

def selectiveZInstruction (A : Finset P) (hA : A.Nonempty) : MultiInstruction P :=
  .measure (selectiveZRound A hA)

def selectiveZOutcome (A : Finset P) (hA : A.Nonempty) :
    (selectiveZInstruction A hA).Outcome ≃ Basis (Selected A) where
  toFun h q := by simpa [selectiveZInstruction,selectiveZRound,q.property] using h q.val
  invFun b q := by
    by_cases hq : q∈A
    · simpa [selectiveZInstruction,selectiveZRound,hq] using b ⟨q,hq⟩
    · simpa [selectiveZInstruction,selectiveZRound,hq] using (() : Unit)
  left_inv h := by
    funext q
    by_cases hq : q∈A
    · simp [selectiveZInstruction,selectiveZRound,hq]
    · haveI : Subsingleton (LocalOutcome ((selectiveZRound A hA).val q)) := by
        simp only [selectiveZRound,if_neg hq,LocalOutcome]
        infer_instance
      exact Subsingleton.elim _ _
  right_inv b := by funext q; simp [selectiveZInstruction,selectiveZRound,q.property]

/-- Actual primitive Kraus: spectators are identity, not measured-and-forgotten. -/
theorem selective_z_operator (A : Finset P) (hA : A.Nonempty) (b : Basis (Selected A)) :
    relocate (outputChart A) ((selectiveZInstruction A hA).instrument.op
      ((selectiveZOutcome A hA).symm b) ())=
      (basisState b).matrix ⊗ₖ (1 : CMatrix (Basis (Unselected A)) _) := by
  change relocate (outputChart A) (FiniteTensor.matrix (fun q : P =>
    (localMeasurement ((selectiveZRound A hA).val q)).op
      ((selectiveZOutcome A hA).symm b q) ()))=_
  rw [tensor_selection]
  have hs : FiniteTensor.matrix (fun q : Selected A =>
      (localMeasurement ((selectiveZRound A hA).val q.val)).op
        ((selectiveZOutcome A hA).symm b q.val) ())=(basisState b).matrix := by
    rw [← tensor_basis_projector]
    congr 1
    funext q
    rw [z_local_operator _ (show (selectiveZRound A hA).val q.val=some .z by
      simp [selectiveZRound,q.property])]
    have hb := congrFun ((selectiveZOutcome A hA).apply_symm_apply b) q
    exact congrArg (fun t : Qubit => (basisState t).matrix) hb
  have hu : (fun q : Unselected A =>
      (localMeasurement ((selectiveZRound A hA).val q.val)).op
        ((selectiveZOutcome A hA).symm b q.val) ())=(fun _ => (1 : CMatrix Qubit Qubit)) := by
    funext q
    exact idle_local_operator _ (by simp [selectiveZRound,q.property]) _
  rw [hs,hu,FiniteTensor.matrix_one]

theorem selective_rotation_tensor (A : Finset P) (s : Selected A → Fin 4) :
    relocate (outputChart A) (layerWordMatrix (layers (extendSetting A s)))=
      layerWordMatrix (layers s) ⊗ₖ (1 : CMatrix (Basis (Unselected A)) _) := by
  rw [layers_tensor,tensor_selection,layers_tensor]
  have hs : (fun q : Selected A =>
      (if extendSetting A s q.val=1 ∨ extendSetting A s q.val=2 then OneGate.h.matrix else 1)*
        localFrame (extendSetting A s q.val))=
      (fun q => (if s q=1 ∨ s q=2 then OneGate.h.matrix else 1)*localFrame (s q)) := by
    funext q
    simp [extendSetting,q.property]
  have hu : (fun q : Unselected A =>
      (if extendSetting A s q.val=1 ∨ extendSetting A s q.val=2 then OneGate.h.matrix else 1)*
        localFrame (extendSetting A s q.val))=(fun _ => (1 : CMatrix Qubit Qubit)) := by
    funext q
    simp [extendSetting,q.property,localFrame]
  rw [hs,hu,FiniteTensor.matrix_one]

#print axioms tensor_selection
#print axioms selective_z_operator
#print axioms selective_rotation_tensor
end SixBirdsBH.Architecture.SelectiveTomography
