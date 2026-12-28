import SixBirdsBH.Access.Partner.SourceTransport
import SixBirdsBH.Access.Partner.Target

/-! STAGED, NOT KERNEL-CHECKED. Source block calculations are conclusions of the
original constructor/signed-word expansion. No desired density or block is a
record field or an assumption. Calculations separate the4×4 Bell and early
factors rather than expand a16×16 four-gate product. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Exploration.PartnerHistory
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access

/-- A basis sandwich reads the actual matrix entry, with no trace convention. -/
theorem computational_sandwich {I : Type*} [Fintype I] [DecidableEq I]
    (z : I) (M : CMatrix I I) :
    (basisState z).matrix*M*(basisState z).matrix=M z z • (basisState z).matrix := by
  ext i j
  simp [basisState,Density.pure,Matrix.vecMulVec,Matrix.mul_apply,Matrix.smul_apply,
    ite_mul,mul_ite]

/-- Bell rank-one factorization reduces the sandwich to ONE diagonal
matrix entry of the actual inverse Bell conjugate, rather than256 entries. -/
theorem bell_local_pauli_sandwich (b : Qubit × Qubit) (x z : Bool) :
    bellPOVM.effect b*((1 : CMatrix Qubit Qubit) ⊗ₖ qubitPauli x z)*bellPOVM.effect b=
      if x=false ∧ z=false then bellPOVM.effect b else 0 := by
  have hs : (starRingEnd ℂ) hadamardCoefficient=hadamardCoefficient := hadamardCoefficient_star
  have hh : hadamardCoefficient*hadamardCoefficient=(1/2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  have hd : (bellBasisUnitaryᴴ*((1 : CMatrix Qubit Qubit) ⊗ₖ qubitPauli x z)*bellBasisUnitary) b b=
      if x=false ∧ z=false then (1 : ℂ) else 0 := by
    rcases b with ⟨u,v⟩
    cases x <;> cases z <;> fin_cases u <;> fin_cases v <;>
      norm_num [bellBasisUnitary,bellWord_matrix,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Matrix.kronecker_apply,Matrix.one_apply,qubitPauli,xMatrix,zMatrix,
        SingleClifford.matrix,cxMatrix,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit,hs,hh]
  change (bellBasisUnitary*(basisState b).matrix*bellBasisUnitaryᴴ)*
    ((1 : CMatrix Qubit Qubit) ⊗ₖ qubitPauli x z)*
    (bellBasisUnitary*(basisState b).matrix*bellBasisUnitaryᴴ)=_
  calc
    _=bellBasisUnitary*((basisState b).matrix*
      (bellBasisUnitaryᴴ*((1 : CMatrix Qubit Qubit) ⊗ₖ qubitPauli x z)*bellBasisUnitary)*
        (basisState b).matrix)*bellBasisUnitaryᴴ := by noncomm_ring
    _=bellBasisUnitary*(((if x=false ∧ z=false then (1 : ℂ) else 0)) •
        (basisState b).matrix)*bellBasisUnitaryᴴ := by rw [computational_sandwich,hd]
    _=_ := by
      rw [Matrix.mul_smul,Matrix.smul_mul]
      by_cases h : x=false ∧ z=false <;> simp [h]
      rfl

/-- Explicit tensor chart of the actual transported Pauli, including sign. -/
theorem output_pauli_factor (m : Fin 8) :
    relocate physicalChart (outputPauli m).matrix=
      phase (outputPauli m).phaseIndex •
        (((1 : CMatrix Qubit Qubit) ⊗ₖ qubitPauli (inputBit m 0) (inputBit m 1)) ⊗ₖ
          (qubitPauli (inputBit m 1) (Bool.xor (inputBit m 0) (inputBit m 2)) ⊗ₖ
            qubitPauli (inputBit m 1) (inputBit m 2))) := by
  ext ⟨⟨a,b⟩,⟨c,e⟩⟩ ⟨⟨f,g⟩,⟨h,i⟩⟩
  change phase (outputPauli m).phaseIndex *
    (∏ w,qubitPauli ((outputPauli m).x w) ((outputPauli m).z w)
      (physicalChart.symm ((a,b),(c,e)) w) (physicalChart.symm ((f,g),(h,i)) w))=_
  simp only [Fintype.prod_sum_type,Fintype.prod_unique,Fintype.prod_bool]
  change phase (outputPauli m).phaseIndex *
      (qubitPauli (inputBit m 0) (inputBit m 1) b g *
        (qubitPauli false false a f *
          (qubitPauli (inputBit m 1) (inputBit m 2) e i *
            qubitPauli (inputBit m 1) (Bool.xor (inputBit m 0) (inputBit m 2)) c h)))=
    phase (outputPauli m).phaseIndex *
      (((1 : CMatrix Qubit Qubit) a f*qubitPauli (inputBit m 0) (inputBit m 1) b g)*
        (qubitPauli (inputBit m 1) (Bool.xor (inputBit m 0) (inputBit m 2)) c h*
          qubitPauli (inputBit m 1) (inputBit m 2) e i))
  rw [show qubitPauli false false=(1 : CMatrix Qubit Qubit) by simp [qubitPauli]]
  ring

def zParitySign (z : Qubit × Qubit) : ℂ := if z.1=z.2 then 1 else -1

theorem base_actual_pauli_block (b z : Qubit × Qubit) (m : Fin 8) :
    baseEffect b z*relocate physicalChart (outputPauli m).matrix*baseEffect b z=
      if m=0 then baseEffect b z else if m=4 then zParitySign z • baseEffect b z else 0 := by
  rw [output_pauli_factor]
  unfold baseEffect
  rw [Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    bell_local_pauli_sandwich]
  have hb (v : Qubit × Qubit) : (basisState v).matrix*(basisState v).matrix=(basisState v).matrix :=
    (basisState_hasPureKet v).idempotent
  fin_cases m <;>
    norm_num [Fin.ext_iff,inputBit,outputPauli,phase,basisPOVM,computational_sandwich,hb,
      zParitySign,qubitPauli,xMatrix,zMatrix,Matrix.kronecker_apply,
      Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_succ,Qubit,Matrix.kronecker_smul,Matrix.smul_kronecker]
  all_goals
    rcases z with ⟨u,v⟩
    fin_cases u <;> fin_cases v <;> ext i j <;>
      norm_num [zParitySign,zMatrix,Matrix.kronecker_apply,Matrix.one_apply,Matrix.smul_apply,Matrix.neg_apply]

/-- Only the two ACTUAL source terms survive the sharp block. Collapse their
indices abstractly before scalar normalization, without expanding Fin8. -/
theorem source_weight_two_support (d : Bool) (A B : CMatrix Quad Quad) :
    (∑ m : Fin 8,sourceWeight d m • (if m=0 then A else if m=4 then B else 0))=A+B := by
  have ht (m : Fin 8) : sourceWeight d m • (if m=0 then A else if m=4 then B else 0)=
      (if m=0 then A else 0)+(if m=4 then B else 0) := by
    by_cases h0 : m=0
    · subst m
      simp [sourceWeight,inputBit,show (0 : Fin 8)≠4 by decide]
    · by_cases h4 : m=4
      · subst m
        simp [sourceWeight,inputBit,show (4 : Fin 8)≠0 by decide]
      · simp [h0,h4]
  simp only [ht,Finset.sum_add_distrib]
  simp

/-- Actual original-source block; both diary values return to the same record. -/
theorem original_base_source_block (d : Bool) (b z : Qubit × Qubit) :
    baseEffect b z*(preparedPhysical d).matrix*baseEffect b z=
      (if z.1=z.2 then (1/8 : ℂ) else 0) • baseEffect b z := by
  rw [original_source_pauli_expansion,relocate_smul,relocate_sum,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  simp only [relocate_smul,Matrix.mul_smul,Matrix.smul_mul,base_actual_pauli_block]
  rw [source_weight_two_support]
  by_cases hz : z.1=z.2 <;>
    simp [hz,zParitySign,smul_add,smul_smul,←add_smul] <;> norm_num


/-- Physical lift of the actual early target, with AB untouched. -/
def globalTarget (t : Qubit) : CMatrix Quad Quad :=
  (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) ⊗ₖ partnerPOVM.effect t

/-- Actual early target's diagonal sandwich, including the surviving parity
operator. This is a finite calculation from the decoded target effect. -/
theorem early_target_zparity_sandwich (t : Qubit) (z : Qubit × Qubit) (w : Bool) :
    (basisState z).matrix*partnerPOVM.effect t*
      (qubitPauli false w ⊗ₖ qubitPauli false w)*partnerPOVM.effect t*(basisState z).matrix=
        ((if w then zParitySign z else 1)/2) • (basisState z).matrix := by
  have ha : (basisState z).matrix*partnerPOVM.effect t*
      (qubitPauli false w ⊗ₖ qubitPauli false w)*partnerPOVM.effect t*(basisState z).matrix=
        (basisState z).matrix*(partnerPOVM.effect t*
          (qubitPauli false w ⊗ₖ qubitPauli false w)*partnerPOVM.effect t)*(basisState z).matrix := by
    simp only [Matrix.mul_assoc]
  rw [ha,computational_sandwich]
  have hv : (partnerPOVM.effect t*(qubitPauli false w ⊗ₖ qubitPauli false w)*
      partnerPOVM.effect t) z z=(if w then zParitySign z else 1)/2 := by
    rw [actual_target_XX]
    rcases z with ⟨u,v⟩
    cases w <;> fin_cases t <;> fin_cases u <;> fin_cases v <;>
      norm_num [zParitySign,Matrix.mul_apply,Matrix.smul_apply,Matrix.add_apply,
        Matrix.kronecker_apply,Matrix.one_apply,qubitPauli,xMatrix,zMatrix,
        Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]
  rw [hv]

/-- Same actual eight transported Paulis, now with the actual target inserted. -/
theorem targeted_base_pauli_block (t : Qubit) (b z : Qubit × Qubit) (m : Fin 8) :
    (baseEffect b z*globalTarget t)*relocate physicalChart (outputPauli m).matrix*
      (globalTarget t*baseEffect b z)=
        if m=0 then (1/2 : ℂ) • baseEffect b z
        else if m=4 then (zParitySign z/2) • baseEffect b z else 0 := by
  rw [output_pauli_factor]
  unfold baseEffect globalTarget
  simp only [Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]
  rw [bell_local_pauli_sandwich]
  have ht (w : Bool) :
      (basisState z).matrix*partnerPOVM.effect t*
        (qubitPauli false w ⊗ₖ qubitPauli false w)*
          (partnerPOVM.effect t*(basisState z).matrix)=
            ((if w then zParitySign z else 1)/2) • (basisState z).matrix := by
    simpa only [Matrix.mul_assoc] using early_target_zparity_sandwich t z w
  fin_cases m <;>
    norm_num [Fin.ext_iff,inputBit,outputPauli,phase,basisPOVM,ht,
      Matrix.kronecker_smul,Matrix.smul_kronecker,smul_smul]

/-- ACTUAL original-source target block, with no target/source formula assumed. -/
theorem original_target_source_block (d : Bool) (t : Qubit) (b z : Qubit × Qubit) :
    (baseEffect b z*globalTarget t)*(preparedPhysical d).matrix*(globalTarget t*baseEffect b z)=
      (if z.1=z.2 then (1/16 : ℂ) else 0) • baseEffect b z := by
  rw [original_source_pauli_expansion,relocate_smul,relocate_sum,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  simp only [relocate_smul,Matrix.mul_smul,Matrix.smul_mul,targeted_base_pauli_block]
  rw [source_weight_two_support]
  by_cases hz : z.1=z.2 <;>
    simp [hz,zParitySign,smul_add,smul_smul,←add_smul] <;> norm_num


theorem actual_base_trace (b z : Qubit × Qubit) : Matrix.trace (baseEffect b z)=1 := by
  have hb : bellPOVM.effect b=((basisState b).encode bellBasisUnitary bell_basis_isometry).matrix := rfl
  unfold baseEffect basisPOVM
  rw [hb,Matrix.trace_kronecker,((basisState b).encode bellBasisUnitary bell_basis_isometry).trace_one,
    (basisState z).trace_one]
  norm_num

#print axioms bell_local_pauli_sandwich
#print axioms computational_sandwich
#print axioms output_pauli_factor
#print axioms base_actual_pauli_block
#print axioms source_weight_two_support
#print axioms original_base_source_block
#print axioms early_target_zparity_sandwich
#print axioms targeted_base_pauli_block
#print axioms original_target_source_block
#print axioms actual_base_trace
end SixBirdsBH.Exploration.PartnerHistory
