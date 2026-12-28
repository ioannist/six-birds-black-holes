import SixBirdsBH.Instruments.Parallel
import SixBirdsBH.Decoding.TerminalZ
import SixBirdsBH.Evaporation.BellPreparation

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments SixBirdsBH.Decoding

def basisPOVM (I : Type*) [Fintype I] [DecidableEq I] : FinitePOVM I I where
  effect r := (basisState r).matrix
  positive r := (basisState r).positive
  complete := by
    ext a b
    by_cases he : a=b <;>
      simp [Matrix.sum_apply,basisState,Density.pure,Matrix.vecMulVec,Matrix.one_apply,he,eq_comm]

theorem basis_povm_projective {I : Type*} [Fintype I] [DecidableEq I] (r : I) :
    (basisPOVM I).effect r*(basisPOVM I).effect r=(basisPOVM I).effect r :=
  (basisState_hasPureKet r).idempotent

def bellBasisUnitary : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  relocate twoBasisEquiv (cliffordCircuitMatrix bellWord)

theorem bell_basis_isometry : IsEncoding bellBasisUnitary :=
  relocate_isometry _ _ (cliffordCircuit_isClifford bellWord).1

def bellPOVM : FinitePOVM (Qubit × Qubit) (Qubit × Qubit) :=
  rotatePOVM (basisPOVM _) bellBasisUnitary bell_basis_isometry

theorem bell_povm_projective (r : Qubit × Qubit) :
    bellPOVM.effect r*bellPOVM.effect r=bellPOVM.effect r :=
  rotatePOVM_projective _ basis_povm_projective _ _ r

/-- The zero Bell outcome is the actual Bell/monogamy projector used earlier. -/
theorem bell_zero_effect : bellPOVM.effect (0,0)=(bellDensity Qubit).matrix := by
  have he := congrArg Density.matrix bellCircuitDensity_eq_bell
  exact he

def bellReadoutWord : List (CliffordGate Bool) :=
  [.cx false true (by decide),.single .h false]

theorem bell_readout_word_return :
    relocate twoBasisEquiv (cliffordCircuitMatrix bellReadoutWord)=bellBasisUnitaryᴴ := by
  have hH : (SingleClifford.h.matrix hadamardCoefficient)ᴴ=SingleClifford.h.matrix hadamardCoefficient := by
    simpa only [OneGate.inverse,OneGate.matrix] using (OneGate.inverse_matrix OneGate.h).symm
  simp only [bellReadoutWord,cliffordCircuitMatrix,Matrix.one_mul,relocate_mul,
    twoWire_cx,twoWire_single_control,bellBasisUnitary,bellWord_matrix,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,hH,cxMatrix_adjoint]

theorem bell_readout_word_length : bellReadoutWord.length=2 := rfl

theorem bell_readout_isometry : IsEncoding bellBasisUnitaryᴴ := by
  change bellBasisUnitaryᴴᴴ*bellBasisUnitaryᴴ=1
  rw [Matrix.conjTranspose_conjTranspose]
  exact mul_eq_one_comm.mp bell_basis_isometry

theorem basis_probability {I : Type*} [Fintype I] [DecidableEq I]
    (r : I) (ρ : Density I) : outcomeProbability (basisPOVM I) r ρ=(ρ.matrix r r).re := by
  simp [outcomeProbability,basisPOVM,basisState,Density.pure,Matrix.vecMulVec,Matrix.trace,Matrix.mul_apply]

/-- Actual computational-basis readout after the inverse Bell word. -/
theorem bell_circuit_probability (r : Qubit × Qubit) (ρ : Density (Qubit × Qubit)) :
    outcomeProbability bellPOVM r ρ=
      ((ρ.encode bellBasisUnitaryᴴ bell_readout_isometry).matrix r r).re := by
  have ht (P Q : CMatrix (Qubit × Qubit) (Qubit × Qubit)) : Matrix.trace (P*Q)=Matrix.trace (Q*P) := Matrix.trace_mul_comm P Q
  rw [← basis_probability r]
  unfold outcomeProbability bellPOVM rotatePOVM
  simp only [basisPOVM,Density.encode,Matrix.conjTranspose_conjTranspose]
  change (Matrix.trace ((bellBasisUnitary*(basisState r).matrix*bellBasisUnitaryᴴ)*ρ.matrix)).re=
    (Matrix.trace ((basisState r).matrix*(bellBasisUnitaryᴴ*ρ.matrix*bellBasisUnitary))).re
  congr 1
  calc
    _=Matrix.trace (bellBasisUnitary*((basisState r).matrix*bellBasisUnitaryᴴ*ρ.matrix)) := by congr 1; noncomm_ring
    _=Matrix.trace (((basisState r).matrix*bellBasisUnitaryᴴ*ρ.matrix)*bellBasisUnitary) := ht _ _
    _=_ := by congr 1; noncomm_ring

variable {I J Ω Ψ : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype Ω] [DecidableEq Ω] [Fintype Ψ] [DecidableEq Ψ]

def disjointRecorded (M : FinitePOVM I Ω) (N : FinitePOVM J Ψ)
    (hM : ∀ r,M.effect r*M.effect r=M.effect r) (hN : ∀ r,N.effect r*N.effect r=N.effect r) :=
  (luders (leftPOVM (J:=J) M) (leftPOVM_projective M hM)).comp
    (luders (rightPOVM (I:=I) N) (rightPOVM_projective N hN))

theorem disjoint_record_probability (M : FinitePOVM I Ω) (N : FinitePOVM J Ψ)
    (hM : ∀ r,M.effect r*M.effect r=M.effect r) (hN : ∀ r,N.effect r*N.effect r=N.effect r)
    (r : Ω) (s : Ψ) (ρ : Density (I × J)) :
    (disjointRecorded M N hM hN).probability (r,s) ρ=
      (Matrix.trace ((M.effect r ⊗ₖ N.effect s)*ρ.matrix)).re := by
  unfold disjointRecorded Instrument.probability
  rw [disjoint_joint_branch M N hM hN r s ρ.matrix,Matrix.trace_mul_cycle]
  rw [← Matrix.mul_kronecker_mul,hM,hN]

theorem disjoint_record_first (M : FinitePOVM I Ω) (N : FinitePOVM J Ψ)
    (hM : ∀ r,M.effect r*M.effect r=M.effect r) (hN : ∀ r,N.effect r*N.effect r=N.effect r)
    (r : Ω) (ρ : Density (I × J)) :
    ∑ s,(disjointRecorded M N hM hN).probability (r,s) ρ=outcomeProbability (leftPOVM M) r ρ := by
  rw [disjointRecorded,Instrument.comp_probability_first,luders_probability]

theorem disjoint_record_second (M : FinitePOVM I Ω) (N : FinitePOVM J Ψ)
    (hM : ∀ r,M.effect r*M.effect r=M.effect r) (hN : ∀ r,N.effect r*N.effect r=N.effect r)
    (s : Ψ) (ρ : Density (I × J)) :
    ∑ r,(disjointRecorded M N hM hN).probability (r,s) ρ=outcomeProbability (rightPOVM N) s ρ := by
  have he (r : Ω) : (disjointRecorded M N hM hN).probability (r,s) ρ=
      ((luders (rightPOVM N) (rightPOVM_projective N hN)).comp
        (luders (leftPOVM M) (leftPOVM_projective M hM))).probability (s,r) ρ := by
    apply congrArg (fun P : CMatrix (I × J) (I × J) => (Matrix.trace P).re)
      (luders_commuting_branches _ _ _ _ (disjoint_effects_commute M N) r s ρ.matrix)
  simp_rw [he]
  rw [Instrument.comp_probability_first,luders_probability]

/-- A complete sampled Bell/infalling record and an early partner Z record,
with both marginals returned on every joint input, not only one fixture. -/
def bellPartnerInstrument :=
  disjointRecorded bellPOVM zPOVM bell_povm_projective zPOVM_projective

/-- Binary Bell overlap has fewer retained outcomes than a full Bell-basis
measurement. A full Bell record must not be silently substituted for it. -/
def binaryBellPOVM : FinitePOVM (Qubit × Qubit) Bool where
  effect b := if b then bellPOVM.effect (0,0) else 1-bellPOVM.effect (0,0)
  positive b := by
    cases b
    · let P := bellPOVM.effect (0,0)
      have hp : P*P=P := bell_povm_projective (0,0)
      have hh : Pᴴ=P := (bellPOVM.positive (0,0)).isHermitian.eq
      have he : (1-P)ᴴ*(1-P)=1-P := by
        rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hh]
        calc
          _=1-P-P+P*P := by noncomm_ring
          _=_ := by rw [hp]; noncomm_ring
      change (1-P).PosSemidef
      rw [← he]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    · exact bellPOVM.positive (0,0)
  complete := by simp [Fintype.sum_bool]

theorem binary_bell_projective (b : Bool) :
    binaryBellPOVM.effect b*binaryBellPOVM.effect b=binaryBellPOVM.effect b := by
  cases b
  · change (1-bellPOVM.effect (0,0))*(1-bellPOVM.effect (0,0))=1-bellPOVM.effect (0,0)
    calc
      _=1-bellPOVM.effect (0,0)-bellPOVM.effect (0,0)+bellPOVM.effect (0,0)*bellPOVM.effect (0,0) := by noncomm_ring
      _=_ := by rw [bell_povm_projective]; noncomm_ring
  · exact bell_povm_projective (0,0)

theorem binary_bell_true_effect : binaryBellPOVM.effect true=(bellDensity Qubit).matrix := bell_zero_effect

def binaryBellPartnerInstrument :=
  disjointRecorded binaryBellPOVM zPOVM binary_bell_projective zPOVM_projective

theorem binary_bell_partner_marginals (ρ : Density ((Qubit × Qubit) × Qubit)) :
    (∀ b,∑ c,binaryBellPartnerInstrument.probability (b,c) ρ=outcomeProbability (leftPOVM binaryBellPOVM) b ρ) ∧
    (∀ c,∑ b,binaryBellPartnerInstrument.probability (b,c) ρ=outcomeProbability (rightPOVM zPOVM) c ρ) :=
  ⟨fun b => disjoint_record_first _ _ _ _ b ρ,fun c => disjoint_record_second _ _ _ _ c ρ⟩

end SixBirdsBH.Access
