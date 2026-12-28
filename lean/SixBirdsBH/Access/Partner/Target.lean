import SixBirdsBH.Access.Partner.Source

/-! STAGED, NOT KERNEL-CHECKED. The target's Heisenberg return is derived from
actual decoder Kraus operators, not a diary-label or equal-law substitution. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 2048
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Exploration.PartnerHistory
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access

/-- Tracing unused D after a decoded-C readout retains exactly C's effect. -/
theorem trace_decoded_readout_effect (t : Qubit) :
    (pullbackPOVM (traceFamily (Equiv.refl (Qubit × Qubit))) zPOVM).effect t=
      zPOVM.effect t ⊗ₖ (1 : CMatrix Qubit Qubit) := by
  ext ⟨a,u⟩ ⟨b,v⟩
  fin_cases t <;> fin_cases a <;> fin_cases u <;> fin_cases b <;> fin_cases v <;>
    norm_num [pullbackPOVM,traceFamily,zPOVM,basisState,Density.pure,Matrix.vecMulVec,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.one_apply,
      Matrix.sum_apply,Fin.sum_univ_succ,Qubit]

/-- Exact channel/source target chart: the projectors used for histories ARE
those of decoded early-C's Z through the complete destructive decoder. -/
theorem actual_decoder_target_effect (t : Qubit) :
    (pullbackPOVM earlyDecoder zPOVM).effect t=partnerPOVM.effect t := by
  change (∑ k : Unit × Qubit,
    (((traceFamily (Equiv.refl (Qubit × Qubit))).op k.2*bellBasisUnitaryᴴ)ᴴ)*
      zPOVM.effect t*((traceFamily (Equiv.refl (Qubit × Qubit))).op k.2*bellBasisUnitaryᴴ))=_
  simp only [Fintype.sum_prod_type,Fintype.sum_unique,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  calc
    _=bellBasisUnitary*
      (∑ k : Qubit,((traceFamily (Equiv.refl (Qubit × Qubit))).op k)ᴴ*
        zPOVM.effect t*(traceFamily (Equiv.refl (Qubit × Qubit))).op k)*bellBasisUnitaryᴴ := by
      simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
    _=bellBasisUnitary*(zPOVM.effect t ⊗ₖ (1 : CMatrix Qubit Qubit))*bellBasisUnitaryᴴ := by
      rw [show (∑ k : Qubit,((traceFamily (Equiv.refl (Qubit × Qubit))).op k)ᴴ*
        zPOVM.effect t*(traceFamily (Equiv.refl (Qubit × Qubit))).op k)=
        zPOVM.effect t ⊗ₖ (1 : CMatrix Qubit Qubit) from trace_decoded_readout_effect t]
    _=_ := rfl

theorem actual_decoder_target_probability (t : Qubit) (ρ : Density (Qubit × Qubit)) :
    outcomeProbability partnerPOVM t ρ=outcomeProbability zPOVM t (earlyDecoder.apply ρ) := by
  rw [← pullback_probability]
  change (Matrix.trace (partnerPOVM.effect t*ρ.matrix)).re=
    (Matrix.trace ((pullbackPOVM earlyDecoder zPOVM).effect t*ρ.matrix)).re
  rw [actual_decoder_target_effect]

/-- The pulled-back measurement is XX phase, with no physical diary label. -/
theorem actual_target_XX (t : Qubit) : partnerPOVM.effect t=
    (1/2 : ℂ) • ((1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))+
      (if t=0 then (1 : ℂ) else -1) • (xMatrix ⊗ₖ xMatrix)) := by
  have hs : (starRingEnd ℂ) hadamardCoefficient=hadamardCoefficient := hadamardCoefficient_star
  have hh : hadamardCoefficient*hadamardCoefficient=(1/2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  ext ⟨a,b⟩ ⟨c,e⟩
  fin_cases t <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    norm_num [partnerPOVM,rotatePOVM,leftPOVM,zPOVM,basisState,Density.pure,
      Matrix.vecMulVec,bellBasisUnitary,bellWord_matrix,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.one_apply,
      Matrix.smul_apply,Matrix.add_apply,SingleClifford.matrix,cxMatrix,xMatrix,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit,hs,hh]

#print axioms trace_decoded_readout_effect
#print axioms actual_decoder_target_effect
#print axioms actual_decoder_target_probability
#print axioms actual_target_XX
end SixBirdsBH.Exploration.PartnerHistory
