import SixBirdsBH.Access.PreparedSchedules
import SixBirdsBH.Examples.InstrumentControls

noncomputable section
set_option maxHeartbeats 800000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments SixBirdsBH.Decoding

def diaryBit (d : Bool) : Qubit := if d then 1 else 0

def phaseBell (d : Bool) : Density (Qubit × Qubit) :=
  (basisState (diaryBit d,0)).encode (relocate twoBasisEquiv (cliffordCircuitMatrix bellWord))
    (relocate_isometry _ _ (cliffordCircuit_isClifford bellWord).1)

theorem phase_bell_entry (d : Bool) (a b c e : Qubit) :
    (phaseBell d).matrix (a,b) (c,e)=
      if a=b ∧ c=e then (if d && decide (a≠c) then -(1/2 : ℂ) else 1/2) else 0 := by
  change ((basisState _).encode _ _).matrix _ _=_
  rw [SixBirdsBH.Examples.basis_encoded_matrix]
  rw [bellWord_matrix]
  have hs : (starRingEnd ℂ) hadamardCoefficient=hadamardCoefficient := hadamardCoefficient_star
  have hh : hadamardCoefficient*hadamardCoefficient=(1/2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  cases d <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    norm_num [diaryBit,Matrix.mul_apply,Matrix.kronecker_apply,cxMatrix,SingleClifford.matrix,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit,Matrix.one_apply,hs,hh]

def phaseTriple (d : Bool) : Density ThreeQubits :=
  ((phaseBell d).tensor (basisState (0 : Qubit))).reindex (Equiv.prodAssoc Qubit Qubit Qubit)

theorem phase_exterior_equal (d : Bool) :
    exteriorView (phaseTriple d)=(maximallyMixed Qubit).tensor (basisState (0 : Qubit)) := by
  apply density_ext
  ext ⟨b,c⟩ ⟨e,f⟩
  cases d <;> fin_cases b <;> fin_cases c <;> fin_cases e <;> fin_cases f <;>
    norm_num [exteriorView,phaseTriple,Density.reindex,Density.marginalRight,partialTraceRight,
      Density.tensor,Matrix.kronecker_apply,phase_bell_entry,maximallyMixed,Matrix.diagonal_apply,
      basisState,Density.pure,Matrix.vecMulVec,Fin.sum_univ_succ,Qubit]

theorem phase_infall_pair (d : Bool) : infallView (phaseTriple d)=phaseBell d := by
  unfold infallView referenceAccess phaseTriple
  rw [density_reindex_symm]
  exact density_tensor_marginal _ _

theorem phase_infall_overlap (d : Bool) : bellOverlap (infallView (phaseTriple d))=if d then 0 else 1 := by
  rw [phase_infall_pair]
  cases d <;>
    norm_num [bellOverlap,Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,
      Fin.sum_univ_succ,Qubit,bell_density_entry,phase_bell_entry]

theorem phase_full_split : phaseTriple false≠phaseTriple true := by
  intro h
  have he := congrArg (fun ρ => bellOverlap (infallView ρ)) h
  dsimp only at he
  rw [phase_infall_overlap,phase_infall_overlap] at he
  norm_num at he

def pairX : Instrument (Qubit × Qubit) (Qubit × Qubit) (Qubit × Qubit) (Unit × Unit) :=
  (luders (leftPOVM xPOVM) (leftPOVM_projective xPOVM xPOVM_projective)).comp
    (luders (rightPOVM xPOVM) (rightPOVM_projective xPOVM xPOVM_projective))

theorem phase_joint_x_probability (d : Bool) (a b : Qubit) :
    pairX.probability (a,b) (phaseBell d)=if decide (a≠b)=d then 1/2 else 0 := by
  unfold Instrument.probability pairX
  rw [disjoint_joint_branch xPOVM xPOVM xPOVM_projective xPOVM_projective]
  cases d <;> fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.trace,Matrix.mul_apply,Matrix.kronecker_apply,Fintype.sum_prod_type,
      Fin.sum_univ_succ,Qubit,SixBirdsBH.Examples.xPOVM_entry,phase_bell_entry]

theorem phase_joint_x_returns_diary (d : Bool) :
    (pairX.outcomeLaw (phaseBell d)).push (fun p => decide (p.1≠p.2))=FiniteLaw.point d := by
  apply FiniteLaw.ext
  intro b
  cases d <;> cases b <;>
    norm_num [FiniteLaw.push,FiniteLaw.point,Instrument.outcomeLaw,phase_joint_x_probability,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit] <;> decide

theorem phase_x_marginals_uniform (d : Bool) (a : Qubit) :
    (∑ b,pairX.probability (a,b) (phaseBell d))=1/2 ∧
    (∑ b,pairX.probability (b,a) (phaseBell d))=1/2 := by
  cases d <;> fin_cases a <;>
    norm_num [phase_joint_x_probability,Fin.sum_univ_succ,Qubit]

end SixBirdsBH.Access
