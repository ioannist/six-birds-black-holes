import SixBirdsBH.Access.Partner.InfallerRecognition

/-! Canonical calibration obstruction, authored by /root/named_native_review.
Checked before adoption; the source candidate was independently reviewed. A is the independent formation qubit; B is the outgoing
qubit. The local operation measures Z_B, retaining r, then full Bell_AB,
retaining c. The exterior remains the prescribed zero-prefix full-Z readout.
This disproves inferring Bell-FIRST calibration from a later Bell tag or a
source-only output-law match. It does not settle original JD admission or
refute the original disjunctive F37 assertion. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3CalibrationCounterexample
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory SixBirdsBH.P3InfallerRecognition

/-- AB-local Z_B, followed by Bell_AB; CD is untouched by localLift. -/
def localN : Instrument BellOutcome BellOutcome
    (Qubit × BellOutcome) (Unit × Unit) :=
  (luders (rightPOVM (I:=Qubit) zPOVM)
    (rightPOVM_projective zPOVM zPOVM_projective)).comp
      (luders bellPOVM bell_povm_projective)

def readBell (h : (Qubit × BellOutcome) × EarlyZOutcome) : BellOutcome := h.1.2

def wholeRecord (h : (BellOutcome × EarlyZOutcome) × (Qubit × BellOutcome)) :
    (Qubit × BellOutcome) × EarlyZOutcome := (h.2,h.1.2)

/-- The Kraus word is Q_c (I_A tensor Z_r), with the actual retained (r,c). -/
theorem localN_operator (r : Qubit) (c : BellOutcome) :
    localN.op (r,c) ((),())=
      bellPOVM.effect c*((1 : CMatrix Qubit Qubit) ⊗ₖ zPOVM.effect r) := rfl

private theorem bell_phase_entry (u : Qubit) (i j : BellOutcome) :
    bellPOVM.effect (u,0) i j=
      if i.1=i.2 ∧ j.1=j.2 then
        (if i.1=j.1 then (1/2 : ℂ) else if u=0 then 1/2 else -(1/2))
      else 0 := by
  have hs : (starRingEnd ℂ) hadamardCoefficient=hadamardCoefficient :=
    hadamardCoefficient_star
  have hh : hadamardCoefficient*hadamardCoefficient=(1/2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,e⟩
  fin_cases u <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    norm_num [bellPOVM,rotatePOVM,basisPOVM,basisState,Density.pure,
      Matrix.vecMulVec,bellBasisUnitary,bellWord_matrix,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.one_apply,
      SingleClifford.matrix,cxMatrix,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit,hs,hh]

/-- Both phase labels lead to the SAME retained r=0,c=(1,0) quantum branch. -/
theorem localN_phase_branch (u : Qubit) :
    localN.branch (0,((1,0):BellOutcome)) (bellState (u,0)).matrix=
      (1/4 : ℂ) • bellPOVM.effect (1,0) := by
  rw [localN,Instrument.comp_branch,luders_branch,luders_branch,bellState_matrix]
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases u <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [rightPOVM,zPOVM,basisState,Density.pure,Matrix.vecMulVec,
      Matrix.mul_apply,Matrix.kronecker_apply,Matrix.one_apply,Matrix.smul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit,bell_phase_entry]

theorem localN_phase_probability (u : Qubit) :
    localN.probability (0,((1,0):BellOutcome)) (bellState (u,0))=1/4 := by
  unfold Instrument.probability
  rw [localN_phase_branch,Matrix.trace_smul]
  have ht : Matrix.trace (bellPOVM.effect ((1,0):BellOutcome))=1 :=
    (bellState ((1,0):BellOutcome)).trace_one
  rw [ht]
  norm_num

/-- An actual original-source Bell-FIRST probability, uniform over BOTH d. -/
theorem earlier_bell_calibration (d : Bool) (u : Qubit) :
    (bellFirstLocal localN).probability
      (((u,0),((0,0):EarlyZOutcome)),(0,((1,0):BellOutcome)))
        (preparedPhysical d)=1/32 := by
  rw [positive_slice_probability,localN_phase_probability]
  norm_num

/-- The later Bell tag c is wrong with strictly positive calibration mass. -/
theorem wrong_later_tag (d : Bool) :
    ((0,0):BellOutcome)≠readBell ((0,((1,0):BellOutcome)),((0,0):EarlyZOutcome)) ∧
    (bellFirstLocal localN).probability
      ((((0,0):BellOutcome),((0,0):EarlyZOutcome)),(0,((1,0):BellOutcome)))
        (preparedPhysical d)=1/32 := by
  constructor
  · decide
  · exact earlier_bell_calibration d 0

/-- Same ENTIRE local/exterior record, distinct earlier Bell values, both
strictly positive in the actual Bell-FIRST experiment. No added oracle bit. -/
theorem earlier_bell_actual_split (d : Bool) :
    let h0 := ((((0,0):BellOutcome),((0,0):EarlyZOutcome)),(0,((1,0):BellOutcome)))
    let h1 := ((((1,0):BellOutcome),((0,0):EarlyZOutcome)),(0,((1,0):BellOutcome)))
    wholeRecord h0=wholeRecord h1 ∧ h0.1.1≠h1.1.1 ∧
      0<(bellFirstLocal localN).probability h0 (preparedPhysical d) ∧
      0<(bellFirstLocal localN).probability h1 (preparedPhysical d) := by
  dsimp only
  refine ⟨rfl,by decide,?_,?_⟩
  · rw [earlier_bell_calibration]
    norm_num
  · rw [earlier_bell_calibration]
    norm_num

/-- No free whole-record handler can reconstruct the earlier Bell label. -/
theorem no_bellFirst_handler (d : Bool)
    (read : (Qubit × BellOutcome) × EarlyZOutcome → BellOutcome) :
    ¬ (∀ (b : BellOutcome) (z : EarlyZOutcome) (a : Qubit × BellOutcome),
      b≠read (a,z) →
        (bellFirstLocal localN).probability ((b,z),a) (preparedPhysical d)=0) := by
  intro hp
  by_cases h : ((0,0):BellOutcome)=read ((0,((1,0):BellOutcome)),((0,0):EarlyZOutcome))
  · have hn : ((1,0):BellOutcome)≠
        read ((0,((1,0):BellOutcome)),((0,0):EarlyZOutcome)) := by
      rw [← h]
      decide
    have hz := hp (1,0) (0,0) (0,(1,0)) hn
    rw [earlier_bell_calibration] at hz
    norm_num at hz
  · have hz := hp (0,0) (0,0) (0,(1,0)) h
    rw [earlier_bell_calibration] at hz
    norm_num at hz

end SixBirdsBH.P3CalibrationCounterexample
