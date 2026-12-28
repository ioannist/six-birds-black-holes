import SixBirdsBH.Access.MatchedBell
import SixBirdsBH.Access.NativeBellPartner

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Prediction

def phasePartnerUnitary : CMatrix Qubit Qubit := OneGate.s.matrix*OneGate.h.matrix

theorem phase_partner_isometry : IsEncoding phasePartnerUnitary := by
  change (OneGate.s.matrix*OneGate.h.matrix)ᴴ*(OneGate.s.matrix*OneGate.h.matrix)=1
  rw [Matrix.conjTranspose_mul]
  calc
    _=OneGate.h.matrixᴴ*(OneGate.s.matrixᴴ*OneGate.s.matrix)*OneGate.h.matrix := by noncomm_ring
    _=1 := by rw [OneGate.s.isometry,Matrix.mul_one]; exact OneGate.h.isometry

def phasePartnerSuffix : List (CliffordGate (Fin 3)) := [.single .h 2,.single .s 2]
def encodedPartnerWord := bellPartnerWord++phasePartnerSuffix
def encodedPartnerOriginalWord := encodedPartnerWord.map (CliffordGate.map jointWire.symm.toEmbedding)
def encodedPartnerSchedule : LegalSchedule bellPartnerOrder := firstSchedule bellPartnerOrder encodedPartnerOriginalWord

def encodedPartnerPrepared : Density ThreeQubits := (circuitZeroDensity encodedPartnerWord).reindex jointBasis

theorem joint_single_c_matrix (g : SingleClifford) :
    relocate jointBasis (CliffordGate.single g 2).matrix=
      (1 : CMatrix Qubit Qubit) ⊗ₖ ((1 : CMatrix Qubit Qubit) ⊗ₖ g.matrix hadamardCoefficient) := by
  ext ⟨a,b,c⟩ ⟨d,e,f⟩
  have he : ((fun w : {w : Fin 3 // w≠2} => jointBasis.symm (a,b,c) w.val)=
      (fun w => jointBasis.symm (d,e,f) w.val)) ↔ a=d ∧ b=e := by
    constructor
    · intro h
      exact ⟨congrFun h ⟨0,by decide⟩,congrFun h ⟨1,by decide⟩⟩
    · rintro ⟨rfl,rfl⟩
      funext w
      have hw : w.val=0 ∨ w.val=1 := by omega
      rcases hw with hw | hw <;> simp [hw,jointBasis]
  change (CliffordGate.single g 2).matrix (jointBasis.symm (a,b,c)) (jointBasis.symm (d,e,f))=_
  rw [singleGate_matrix_apply]
  simp only [he]
  simp only [jointBasis,Matrix.kronecker_apply,Matrix.one_apply]
  by_cases ha : a=d <;> by_cases hb : b=e <;> simp [ha,hb]

theorem phase_partner_suffix_matrix : relocate jointBasis (cliffordCircuitMatrix phasePartnerSuffix)=
    (1 : CMatrix Qubit Qubit) ⊗ₖ ((1 : CMatrix Qubit Qubit) ⊗ₖ phasePartnerUnitary) := by
  simp only [phasePartnerSuffix,cliffordCircuitMatrix,Matrix.one_mul,relocate_mul,
    joint_single_c_matrix,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rfl

theorem zero_preparation_append {W : Type*} [Fintype W] [DecidableEq W]
    (u v : List (CliffordGate W)) : circuitZeroDensity (u++v)=
      (circuitZeroDensity u).encode (cliffordCircuitMatrix v) (cliffordCircuit_isClifford v).1 := by
  unfold circuitZeroDensity
  apply density_ext
  simp only [Density.encode,cliffordCircuit_append,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem encoded_partner_prepared_return :
    encodedPartnerPrepared=matchedBellSource (basisState (0 : Qubit)) phasePartnerUnitary phase_partner_isometry := by
  unfold encodedPartnerPrepared encodedPartnerWord
  rw [zero_preparation_append,density_reindex_encode]
  change (bellPartnerPrepared.encode _ _)=_
  rw [bell_partner_prepared_return]
  apply density_ext
  simp only [Density.encode,phase_partner_suffix_matrix]
  change (1 ⊗ₖ (1 ⊗ₖ phasePartnerUnitary))*((basisState (0 : Qubit)).matrix ⊗ₖ (bellDensity Qubit).matrix)*
    (1 ⊗ₖ (1 ⊗ₖ phasePartnerUnitary))ᴴ=
      (basisState (0 : Qubit)).matrix ⊗ₖ ((1 ⊗ₖ phasePartnerUnitary)*(bellDensity Qubit).matrix*(1 ⊗ₖ phasePartnerUnitary)ᴴ)
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp

theorem encoded_partner_original_source (t : ℕ) (ht : 1≤t) :
    ((encodedPartnerSchedule.state (phaseInitial false) t).marginalRight).reindex phasePhysicalChart=encodedPartnerPrepared := by
  have hm : relocate (wireBasisEquiv jointWire) (encodedPartnerSchedule.cumulative t)=cliffordCircuitMatrix encodedPartnerWord := by
    rw [← LegalSchedule.compiled_matrix]
    change relocate _ (cliffordCircuitMatrix ((firstSchedule bellPartnerOrder encodedPartnerOriginalWord).compiled t))=_
    rw [first_schedule_compiled_positive bellPartnerOrder _ (by decide) t ht]
    unfold encodedPartnerOriginalWord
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
  change relocate jointBasis (relocate (wireBasisEquiv jointWire) (encodedPartnerSchedule.cumulative t)*
    (jointInput false).matrix*(relocate (wireBasisEquiv jointWire) (encodedPartnerSchedule.cumulative t))ᴴ)=_
  rw [hm,hi]
  rfl

end SixBirdsBH.Access
