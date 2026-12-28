import SixBirdsBH.Access.BellRecords
import SixBirdsBH.Access.JointMarginals
import SixBirdsBH.Access.JointOriginal
import SixBirdsBH.Examples.InstrumentControls

noncomputable section
set_option maxHeartbeats 4000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Access
open SixBirdsBH.Recovery SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Instruments SixBirdsBH.Decoding

/-- Genuine binary Bell observation on A/B and X observation on C. The
target is the original diary; no early quantum-partner adapter is claimed. -/
def bellDiaryInstrument :=
  disjointRecorded binaryBellPOVM xPOVM binary_bell_projective xPOVM_projective

def bellDiarySource (d : Bool) : Density ((Qubit × Qubit) × Qubit) :=
  (jointDensity d).reindex (Equiv.prodAssoc Qubit Qubit Qubit).symm

def bellDiaryDecode (b : Bool) (c : Qubit) : Bool := xor (decide (c=1)) (!b)

theorem bell_diary_joint_probability (d b : Bool) (c : Qubit) :
    bellDiaryInstrument.probability (b,c) (bellDiarySource d)=
      if d=bellDiaryDecode b c then 1/2 else 0 := by
  rw [bellDiaryInstrument,disjoint_record_probability]
  cases d <;> cases b <;> fin_cases c <;>
    norm_num [bellDiarySource,bellDiaryDecode,binaryBellPOVM,bell_zero_effect,
      SixBirdsBH.Examples.xPOVM_entry,
      Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,
      Fin.sum_univ_succ,Qubit,Matrix.kronecker_apply,Matrix.one_apply,Density.reindex,
      bell_density_entry,joint_density_entry,jointWeight,jointMask,jointOutputPauli,
      jointBits,phase,qubitPauli,xMatrix,zMatrix,Complex.I_sq,
      Matrix.vecHead,Matrix.vecTail,hadamardCoefficient]

theorem bell_diary_marginals_uniform (d : Bool) :
    (∀ b,∑ c,bellDiaryInstrument.probability (b,c) (bellDiarySource d)=1/2) ∧
    (∀ c,∑ b,bellDiaryInstrument.probability (b,c) (bellDiarySource d)=1/2) := by
  constructor
  · intro b
    cases d <;> cases b <;>
      norm_num [bell_diary_joint_probability,bellDiaryDecode,Fin.sum_univ_succ,Qubit]
  · intro c
    cases d <;> fin_cases c <;>
      norm_num [bell_diary_joint_probability,bellDiaryDecode,Fintype.sum_bool]

theorem bell_diary_readout (d : Bool) :
    ((bellDiaryInstrument.outcomeLaw (bellDiarySource d)).push
      (fun h => bellDiaryDecode h.1 h.2))=FiniteLaw.point d := by
  apply FiniteLaw.ext
  intro r
  change (∑ h : Bool × Qubit,if bellDiaryDecode h.1 h.2=r then
    bellDiaryInstrument.probability h (bellDiarySource d) else 0)=_
  rw [Fintype.sum_prod_type]
  simp_rw [bell_diary_joint_probability]
  cases d <;> cases r <;>
    norm_num [bellDiaryDecode,FiniteLaw.point,Fintype.sum_prod_type,Fintype.sum_bool,
      Fin.sum_univ_succ,Qubit]

/-- The Bell-specific leakage law is on the original fourteen-gate source.
This does not turn the diary readout into a quantum early-partner readout. -/
theorem bell_diary_original_probability (d b : Bool) (c : Qubit) :
    bellDiaryInstrument.probability (b,c)
      ((((jointSchedule.state (phaseInitial d) 2).marginalRight).reindex
        phasePhysicalChart).reindex (Equiv.prodAssoc Qubit Qubit Qubit).symm)=
      if d=bellDiaryDecode b c then 1/2 else 0 := by
  rw [joint_original_source_return d 2 (by omega)]
  exact bell_diary_joint_probability d b c

end SixBirdsBH.Access
