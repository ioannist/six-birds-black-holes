import SixBirdsBH.Access.RecoveredHistories
import SixBirdsBH.Access.NativeEncodedPartner
import SixBirdsBH.Recovery.PullbackPOVM

/-! P56 STAGED, NOT KERNEL-CHECKED. Original purified source and target instrument.
The next-to-emitted B is in Hole at cut2. Full Bell qA is a declared observation;
its binary monogamy indicator does not silently change its refinement class.
No source block identity is assumed or installed as a structure field here. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Exploration.PartnerHistory
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access

abbrev NativeWires := ClassicalWires Unit Unit Bool
def wireB : NativeWires := .inl ()
def wireA : NativeWires := .inr (.inl ())
def wireC : NativeWires := .inr (.inr false)
def wireD : NativeWires := .inr (.inr true)

def nativeOrder : NativeWires ≃ Fin 4 where
  toFun := Sum.elim (fun _ => 2) (Sum.elim (fun _ => 3) (fun b => if b then 1 else 0))
  invFun i := ![wireC,wireD,wireB,wireA] i
  left_inv p := by
    rcases p with u | (u | b)
    · cases u; rfl
    · cases u; rfl
    · cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

def sourceWord : List (CliffordGate NativeWires) :=
  [.single .h wireB,.cx wireB wireC (by decide),
   .single .h wireC,.cx wireC wireD (by decide)]

def nativeSchedule : LegalSchedule nativeOrder := firstSchedule nativeOrder sourceWord

def originalInitial (d : Bool) : Density (Basis NativeWires × Basis Unit) :=
  classicalFormationPurified (Z:=Bool) (fun _ : Unit => d)

abbrev Quad := (Qubit × Qubit) × (Qubit × Qubit)
/-- AB first, CD second; the formation purifier is not in this chart. -/
def physicalChart : Basis NativeWires ≃ Quad where
  toFun b := ((b wireA,b wireB),(b wireC,b wireD))
  invFun p := Sum.elim (fun _ => p.1.2)
    (Sum.elim (fun _ => p.1.1) (fun b => if b then p.2.2 else p.2.1))
  left_inv b := by funext w; rcases w with u | (u | b); cases u; rfl; cases u; rfl; cases b <;> rfl
  right_inv _ := rfl

/-- The full original state retains the inaccessible E_F factor. -/
def originalFull (d : Bool) (t : ℕ) := nativeSchedule.state (originalInitial d) t

def preparedFull (d : Bool) : Density (Basis NativeWires × Basis Unit) :=
  (originalInitial d).encode
    (cliffordCircuitMatrix sourceWord ⊗ₖ (1 : CMatrix (Basis Unit) (Basis Unit)))
    (local_product_isometry _ 1 (cliffordCircuit_isClifford _).1 (by simp [IsEncoding]))

/-- Actual firstSchedule compiler return, uniform over BOTH original diary inputs.
No environment operation or arbitrarily supplied physical density is used. -/
theorem original_full_word_return (d : Bool) (t : ℕ) (ht : 1≤t) :
    originalFull d t=preparedFull d := by
  have hm : nativeSchedule.cumulative t=cliffordCircuitMatrix sourceWord := by
    rw [← LegalSchedule.compiled_matrix]
    exact congrArg cliffordCircuitMatrix
      (first_schedule_compiled_positive nativeOrder sourceWord (by decide) t ht)
  unfold originalFull LegalSchedule.state preparedFull
  apply density_ext
  simp only [Density.encode,hm]

def preparedPhysical (d : Bool) : Density Quad :=
  (((classicalFormationAverage (F:=Unit) (Z:=Bool) (fun _ : Unit => d)).encode
    (cliffordCircuitMatrix sourceWord) (cliffordCircuit_isClifford _).1)).reindex physicalChart

/-- Physical partial trace is derived from the ACTUAL purified original source. -/
theorem original_physical_return (d : Bool) (t : ℕ) (ht : 1≤t) :
    ((originalFull d t).marginalRight).reindex physicalChart=preparedPhysical d := by
  rw [original_full_word_return d t ht]
  unfold preparedFull originalInitial preparedPhysical
  rw [classicalFormationPurified_evolved_marginal]

/-- This is an ORIGINAL pre-emission cut, not an exterior chart that includes B. -/
theorem actual_cut_registers :
    (nativeOrder wireC).val=0 ∧ (nativeOrder wireD).val=1 ∧
    (nativeOrder wireB).val=2 ∧ (nativeOrder wireA).val=3 ∧
    wireC∈{w | (nativeOrder w).val<2} ∧ wireD∈{w | (nativeOrder w).val<2} ∧
    ¬wireB∈{w | (nativeOrder w).val<2} ∧ ¬wireA∈{w | (nativeOrder w).val<2} := by
  decide

theorem next_emitted_is_B : emitted nativeOrder 2 (by decide)=wireB := rfl

/-- Actual early inverse, followed by tracing ONLY its unused D output. -/
def earlyDecoder : KrausFamily (Qubit × Qubit) Qubit (Unit × Qubit) :=
  (isometryFamily bellBasisUnitaryᴴ bell_readout_isometry).comp
    (traceFamily (Equiv.refl (Qubit × Qubit)))

/-- The declared target is decoded-C's Z, not the original diary d. -/
def partnerPOVM : FinitePOVM (Qubit × Qubit) Qubit :=
  rotatePOVM (leftPOVM (J:=Qubit) zPOVM) bellBasisUnitary bell_basis_isometry

theorem partner_projective (t : Qubit) :
    partnerPOVM.effect t*partnerPOVM.effect t=partnerPOVM.effect t :=
  rotatePOVM_projective _ (leftPOVM_projective zPOVM zPOVM_projective) _ _ t

def partnerLuders := luders partnerPOVM partner_projective

/-- Decode, measure ONLY logical C's Z (not all early wires), then reencode.
This is a branch identity on ALL input matrices. The destructive full-X readout
is a separate classical outcome witness, not equated to this instrument. -/
theorem target_luders_decode_measure_reencode (t : Qubit)
    (P : CMatrix (Qubit × Qubit) (Qubit × Qubit)) :
    partnerLuders.branch t P=bellBasisUnitary*
      ((zPOVM.effect t ⊗ₖ (1 : CMatrix Qubit Qubit))*
        (bellBasisUnitaryᴴ*P*bellBasisUnitary)*
        (zPOVM.effect t ⊗ₖ (1 : CMatrix Qubit Qubit)))*bellBasisUnitaryᴴ := by
  rw [partnerLuders,luders_branch]
  change (bellBasisUnitary*(zPOVM.effect t ⊗ₖ (1 : CMatrix Qubit Qubit))*bellBasisUnitaryᴴ)*P*
    (bellBasisUnitary*(zPOVM.effect t ⊗ₖ (1 : CMatrix Qubit Qubit))*bellBasisUnitaryᴴ)=_
  noncomm_ring

/-- Full sharp Bell and full computational early record, with actual operators. -/
def baseEffect (b z : Qubit × Qubit) : CMatrix Quad Quad :=
  bellPOVM.effect b ⊗ₖ (basisPOVM (Qubit × Qubit)).effect z

def baseInstrument := disjointRecorded bellPOVM (basisPOVM (Qubit × Qubit))
  bell_povm_projective basis_povm_projective

def jointPartnerInstrument := disjointRecorded bellPOVM partnerPOVM
  bell_povm_projective partner_projective

/-- The unbounded actual Bell/partner instruments are compatible on disjoint
registers. This positive return is NOT a quantum non-joint-access theorem. -/
theorem actual_bell_partner_compatibility (b : Qubit × Qubit) (t : Qubit) :
    Commute ((leftPOVM (J:=Qubit × Qubit) bellPOVM).effect b)
      ((rightPOVM (I:=Qubit × Qubit) partnerPOVM).effect t) :=
  disjoint_effects_commute bellPOVM partnerPOVM b t

#print axioms original_full_word_return
#print axioms original_physical_return
#print axioms actual_cut_registers
#print axioms next_emitted_is_B
#print axioms target_luders_decode_measure_reencode
#print axioms actual_bell_partner_compatibility

/- Remaining SOURCE constructions, deliberately NOT declared as assumptions:
1. explicit earlyDecoder pullbackPOVM equality to partnerPOVM;
2. the actual 8-dimensional active-word column calculation, giving physical
   matrix entries from preparedPhysical (and the retained-purifier formula);
3. source block baseEffect*rho*baseEffect = indicator(z.1=z.2)/8 • baseEffect;
4. target-conditioned block with denominator16;
5. actual atCut radiation chart and ORIGINAL gate-prefix/full-Z syntax return.
No numerical assertion from JSON is used as an axiom or proof input. -/
end SixBirdsBH.Exploration.PartnerHistory
