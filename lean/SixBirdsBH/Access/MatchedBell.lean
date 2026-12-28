import SixBirdsBH.Access.BellRecords
import SixBirdsBH.Instruments.MatchedHistories
import SixBirdsBH.Instruments.ReferenceProjective

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Instruments

variable {A : Type*} [Fintype A] [DecidableEq A]

def encodedBell (U : CMatrix Qubit Qubit) (hU : IsEncoding U) : Density (Qubit × Qubit) :=
  (bellDensity Qubit).encode (1 ⊗ₖ U) (local_product_isometry (1 : CMatrix Qubit Qubit) U (by simp [IsEncoding]) hU)

def earlyTarget (U : CMatrix Qubit Qubit) (hU : IsEncoding U) :=
  rightPOVM (I:=Qubit) (rotatePOVM zPOVM U hU)
def outgoingRecord := leftPOVM (J:=Qubit) zPOVM

theorem early_target_projective (U : CMatrix Qubit Qubit) (hU : IsEncoding U) (t : Qubit) :
    (earlyTarget U hU).effect t*(earlyTarget U hU).effect t=(earlyTarget U hU).effect t :=
  rightPOVM_projective _ (rotatePOVM_projective zPOVM zPOVM_projective U hU) t

theorem outgoing_record_projective (z : Qubit) : outgoingRecord.effect z*outgoingRecord.effect z=outgoingRecord.effect z :=
  leftPOVM_projective zPOVM zPOVM_projective z

theorem early_outgoing_commute (U : CMatrix Qubit Qubit) (hU : IsEncoding U) (t z : Qubit) :
    Commute ((earlyTarget U hU).effect t) (outgoingRecord.effect z) :=
  (disjoint_effects_commute zPOVM (rotatePOVM zPOVM U hU) z t).symm

theorem encoded_bell_joint_probability (U : CMatrix Qubit Qubit) (hU : IsEncoding U) (t z : Qubit) :
    ((luders (earlyTarget U hU) (early_target_projective U hU)).comp
      (luders outgoingRecord outgoing_record_projective)).probability (t,z) (encodedBell U hU)=
      if t=z then 1/2 else 0 := by
  let V : CMatrix (Qubit × Qubit) (Qubit × Qubit) := (1 : CMatrix Qubit Qubit) ⊗ₖ U
  have hV : IsEncoding V := local_product_isometry (1 : CMatrix Qubit Qubit) U (by simp [IsEncoding]) hU
  have hbranch := luders_commuting_branches (earlyTarget U hU) outgoingRecord
    (early_target_projective U hU) outgoing_record_projective (early_outgoing_commute U hU) t z
    (encodedBell U hU).matrix
  unfold Instrument.probability
  rw [hbranch]
  unfold outgoingRecord earlyTarget
  rw [disjoint_joint_branch zPOVM (rotatePOVM zPOVM U hU) zPOVM_projective
    (rotatePOVM_projective zPOVM zPOVM_projective U hU) z t (encodedBell U hU).matrix,Matrix.trace_mul_cycle,
    ← Matrix.mul_kronecker_mul,zPOVM_projective,rotatePOVM_projective zPOVM zPOVM_projective U hU t]
  have he : zPOVM.effect z ⊗ₖ (rotatePOVM zPOVM U hU).effect t=
      V*(zPOVM.effect z ⊗ₖ zPOVM.effect t)*Vᴴ := by
    simp only [V,rotatePOVM,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  change (Matrix.trace ((zPOVM.effect z ⊗ₖ (rotatePOVM zPOVM U hU).effect t)*
    (V*(bellDensity Qubit).matrix*Vᴴ))).re=_
  rw [he]
  have ht : Matrix.trace ((V*(zPOVM.effect z ⊗ₖ zPOVM.effect t)*Vᴴ)*
      (V*(bellDensity Qubit).matrix*Vᴴ))=
        Matrix.trace ((zPOVM.effect z ⊗ₖ zPOVM.effect t)*(bellDensity Qubit).matrix) := by
    calc
      _=Matrix.trace (V*((zPOVM.effect z ⊗ₖ zPOVM.effect t)*(Vᴴ*V)*(bellDensity Qubit).matrix)*Vᴴ) := by congr 1; noncomm_ring
      _=_ := by rw [hV,Matrix.mul_one,Matrix.trace_mul_cycle,hV,Matrix.one_mul]
  rw [ht]
  fin_cases t <;> fin_cases z <;>
    norm_num [zPOVM,basisState,Density.pure,Matrix.vecMulVec,Matrix.trace,Matrix.mul_apply,
      Matrix.kronecker_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit,bell_density_entry]

/-- Any complement state is permitted, including a state retaining inaccessible
references. The matched Bell factor itself is pure. -/
def matchedBellSource (σ : Density A) (U : CMatrix Qubit Qubit) (hU : IsEncoding U) :=
  σ.tensor (encodedBell U hU)

end SixBirdsBH.Access
