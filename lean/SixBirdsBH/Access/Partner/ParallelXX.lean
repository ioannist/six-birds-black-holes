import SixBirdsBH.Access.Partner.NativeZero
import SixBirdsBH.Access.Partner.Target
import SixBirdsBH.Decoding.PartialCut.TerminalBit.Layer

noncomputable section
set_option maxHeartbeats 4000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Exploration.PartnerHistory.ParallelXX
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Decoding.PartialCut.TerminalBit

/-- One legal layer, with disjoint H gates on BOTH actual early wires. -/
def layers : List (GateLayer Bool) := [parallelLayer .h Finset.univ (by simp)]
def U : CMatrix (Qubit × Qubit) (Qubit × Qubit) := OneGate.h.matrix ⊗ₖ OneGate.h.matrix

theorem U_isometry : IsEncoding U :=
  local_product_isometry _ _ OneGate.h.isometry OneGate.h.isometry

theorem actual_layer_matrix : relocate twoBasisEquiv (layerWordMatrix layers)=U := by
  simp only [layers,layerWordMatrix,Matrix.one_mul,parallelLayer_matrix,Finset.mem_univ,ite_true]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [relocate,twoBasisEquiv,FiniteTensor.matrix,Fintype.prod_bool,U,Matrix.kronecker_apply,mul_comm]

/-- XOR as a Qubit value; it is a free function of the two actual readout bits. -/
def parity (z : EarlyZOutcome) : Qubit := if z.1=z.2 then 0 else 1
abbrev History := MultiHistory (terminalZProgram false layers)
def chart : History ≃ EarlyZOutcome := (terminalZOutcome false layers).trans twoBasisEquiv

theorem actual_program_operator (h : History) :
    relocate twoBasisEquiv
      (programWord MultiInstruction.instrument (terminalZProgram false layers) h)=
        (basisState (chart h)).matrix*U := by
  change relocate twoBasisEquiv (programWord MultiInstruction.instrument
    (layerInstructions layers++[allZInstruction false]) h)=_
  rw [layer_final_word,allZ_operator,relocate_mul,actual_layer_matrix]
  rw [relocate_basis_projector]
  rfl

/-- This is the selective operator statement, stronger than equality of effects.
It holds on ALL inputs and fixes the target label from the native outcome. -/
theorem row_refines_target (z : EarlyZOutcome) (t : Qubit) :
    ((basisState z).matrix*U)*partnerPOVM.effect t=
      if t=parity z then (basisState z).matrix*U else 0 := by
  rw [actual_target_XX]
  have hc : hadamardCoefficient*hadamardCoefficient=(1/2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  ext ⟨a,b⟩ ⟨c,d⟩
  rcases z with ⟨e,f⟩
  fin_cases t <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases d <;> fin_cases e <;> fin_cases f <;>
    norm_num [U,parity,OneGate.matrix,SingleClifford.matrix,xMatrix,basisState,
      Density.pure,Matrix.vecMulVec,Matrix.mul_apply,Matrix.kronecker_apply,
      Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply,Fintype.sum_prod_type,
      Fin.sum_univ_succ] <;> ring

/-- Arbitrary WHOLE Bell/native handlers use exactly the same prefix. -/
def code {K : Type*} (f : (BellOutcome × Basis Bool) → K) : GatePrefixJointCode K :=
  ⟨layers,f⟩

theorem exact_bill {K : Type*} (f : (BellOutcome × Basis Bool) → K) :
    (code f).gateDepth=1 ∧ multiGateDepth (code f).exteriorProgram=1 ∧
      multiMeasurementRounds (code f).exteriorProgram=1 ∧ multiDepth (code f).exteriorProgram=2 := by
  have h : (code f).gateDepth=1 := rfl
  exact ⟨h,by simpa only [h] using (code f).resource_return⟩

/-- The same selected-bit handler, with the full original Bell outcome kept. -/
def jointCode : GatePrefixJointCode (BellOutcome × Qubit) :=
  code (fun h => (h.1,parity (twoBasisEquiv h.2)))

def V : CMatrix Quad Quad := (1 : CMatrix (Qubit × Qubit) _) ⊗ₖ U

theorem V_isometry : IsEncoding V :=
  local_product_isometry _ _ (by simp [IsEncoding]) U_isometry

/-- Actual H/H prefix followed by the SAME full Bell_AB/full Z_CD instrument.
Outcome z retains BOTH terminal bits; no source or recovery condition in admission. -/
def joint : Instrument Quad Quad (BellOutcome × EarlyZOutcome) (Unit × Unit) where
  op r k := baseInstrument.op r k*V
  complete := by
    simp only [Matrix.conjTranspose_mul]
    calc
      _=Vᴴ*(∑ r,∑ k,(baseInstrument.op r k)ᴴ*baseInstrument.op r k)*V := by
        simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
      _=1 := by rw [baseInstrument.complete,Matrix.mul_one]; exact V_isometry

theorem joint_operator (b : BellOutcome) (z : EarlyZOutcome) :
    joint.op (b,z) ((),())=bellPOVM.effect b ⊗ₖ ((basisState z).matrix*U) := by
  change (((1 : CMatrix (Qubit × Qubit) _) ⊗ₖ (basisState z).matrix)*
    (bellPOVM.effect b ⊗ₖ (1 : CMatrix (Qubit × Qubit) _)))*V=_
  simp only [V,←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

/-- The raw native history is changed only by its explicit terminal-outcome
bijection, including the forced Unit gate-history coordinates. -/
theorem actual_joint_operator (b : BellOutcome) (h : History) :
    joint.op (b,chart h) ((),())=bellPOVM.effect b ⊗ₖ relocate twoBasisEquiv
      (programWord MultiInstruction.instrument (terminalZProgram false layers) h) := by
  rw [joint_operator,actual_program_operator]

theorem joint_refines_target (r : BellOutcome × EarlyZOutcome) (t : Qubit)
    (k : Unit × Unit) : joint.op r k*
      ((1 : CMatrix (Qubit × Qubit) _) ⊗ₖ partnerPOVM.effect t)=
        if t=parity r.2 then joint.op r k else 0 := by
  rcases r with ⟨b,z⟩; rcases k with ⟨⟨⟩,⟨⟩⟩
  rw [joint_operator,←Matrix.mul_kronecker_mul,Matrix.mul_one,row_refines_target]
  split <;> simp_all

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Reference includes any inaccessible E_F; no reference density is traced. -/
theorem reference_refines_target (r : BellOutcome × EarlyZOutcome) (t : Qubit)
    (k : Unit × Unit) : (joint.withReference R).op r k*
      ((1 : CMatrix R R) ⊗ₖ ((1 : CMatrix (Qubit × Qubit) _) ⊗ₖ partnerPOVM.effect t))=
        if t=parity r.2 then (joint.withReference R).op r k else 0 := by
  change ((1 : CMatrix R R) ⊗ₖ joint.op r k)*_= _
  rw [←Matrix.mul_kronecker_mul,Matrix.one_mul,joint_refines_target]
  split <;> simp_all [Instrument.withReference]

/-- Target-first record is a redundant tag of actual native FULL recorded
quantum output; this does not equate destructive FULL-Z and target Lüders outputs. -/
theorem target_first_branch (ρ : Density (R × Quad)) (t : Qubit)
    (r : BellOutcome × EarlyZOutcome) :
    (((partnerLuders.withReference (Qubit × Qubit)).withReference R).comp
      (joint.withReference R)).branch (t,r) ρ.matrix=
        if t=parity r.2 then (joint.withReference R).branch r ρ.matrix else 0 := by
  simp only [Instrument.branch,krausMap,Instrument.comp,Fintype.sum_prod_type,Fintype.sum_unique]
  change (((joint.withReference R).op r ((),())*
    ((1 : CMatrix R R) ⊗ₖ ((1 : CMatrix (Qubit × Qubit) _) ⊗ₖ partnerPOVM.effect t)))*
      ρ.matrix)*(((joint.withReference R).op r ((),())*
    ((1 : CMatrix R R) ⊗ₖ ((1 : CMatrix (Qubit × Qubit) _) ⊗ₖ partnerPOVM.effect t)))ᴴ)=_
  rw [reference_refines_target]
  split <;> simp_all [Instrument.withReference,Instrument.branch,krausMap,
    Fintype.sum_prod_type,Fintype.sum_unique]

/-- Every target/native raw record and every quantum output cell, all Ref/E_F
correlations included. No postselection or marginal-only substitute. -/
theorem target_first_recorded_entry (ρ : Density (R × Quad)) (t s : Qubit)
    (r q : BellOutcome × EarlyZOutcome) (i j : R × Quad) :
    ((((partnerLuders.withReference (Qubit × Qubit)).withReference R).comp
      (joint.withReference R)).recorded.apply ρ).matrix ((t,r),i) ((s,q),j)=
        if (t,r)=(s,q) then
          if t=parity r.2 then ((joint.withReference R).recorded.apply ρ).matrix (r,i) (q,j)
          else 0 else 0 := by
  rw [Instrument.recorded_entry,target_first_branch]
  by_cases h : (t,r)=(s,q)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    by_cases ht : t=parity r.2 <;> simp [ht,Instrument.recorded_entry]
  · simp [h]

/-- Literal original purified source, with only a chart permutation: all of
E_F is now in R and all A/B/C/D remain in Quad. -/
def originalReferenceSource (d : Bool) : Density (Basis Unit × Quad) :=
  (originalFull d 2).reindex ((Equiv.prodCongr physicalChart (Equiv.refl (Basis Unit))).trans
    (Equiv.prodComm Quad (Basis Unit)))

theorem original_whole_pair_return (d : Bool) (t s : Qubit)
    (r q : BellOutcome × EarlyZOutcome) (i j : Basis Unit × Quad) :
    ((((partnerLuders.withReference (Qubit × Qubit)).withReference (Basis Unit)).comp
      (joint.withReference (Basis Unit))).recorded.apply (originalReferenceSource d)).matrix
        ((t,r),i) ((s,q),j)=
      if (t,r)=(s,q) then
        if t=parity r.2 then ((joint.withReference (Basis Unit)).recorded.apply
          (originalReferenceSource d)).matrix (r,i) (q,j) else 0 else 0 :=
  target_first_recorded_entry _ _ _ _ _ _ _

end SixBirdsBH.Exploration.PartnerHistory.ParallelXX
