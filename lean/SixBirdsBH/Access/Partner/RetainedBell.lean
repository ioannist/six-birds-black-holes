import SixBirdsBH.Access.Partner.NamedXX
import SixBirdsBH.Decoding.QuantumInverse
import SixBirdsBH.Decoding.TerminalCosts

noncomputable section
set_option maxHeartbeats 4000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Exploration.PartnerHistory.RetainedBell
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Decoding.NativeClassicalOutput

def readLayers : List (GateLayer Bool) :=
  (bellReadoutWord.map ofCliffordGate).map singletonLayer

def measure := terminalZProgram false readLayers
def prepare := gateInstructions (bellWord.map ofCliffordGate)
def nativeWord := measure++prepare
abbrev History := MultiHistory nativeWord

/-- Forced gate-history coordinates are removed by a BIJECTION, not a raw-record coarsening. -/
def chart : History ≃ BellOutcome := by
  letI : Unique (MultiHistory prepare) := gateHistoryUnique (bellWord.map ofCliffordGate)
  let e : (MultiHistory measure × MultiHistory prepare) ≃ MultiHistory measure :=
    { toFun := Prod.fst,invFun := fun p => (p,default)
      left_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  exact (historyAppend (Ω:=MultiInstruction.Outcome) measure prepare).symm.trans
    (e.trans ((terminalZOutcome false readLayers).trans twoBasisEquiv))

theorem read_matrix : relocate twoBasisEquiv (layerWordMatrix readLayers)=bellBasisUnitaryᴴ := by
  rw [readLayers,singletonLayers_matrix,ofCliffordWord_matrix,bell_readout_word_return]

theorem prepare_matrix :
    relocate twoBasisEquiv (placedWordMatrix (bellWord.map ofCliffordGate))=bellBasisUnitary := by
  rw [ofCliffordWord_matrix]
  rfl

private theorem read_operator (h : MultiHistory measure) :
    relocate twoBasisEquiv (programWord MultiInstruction.instrument measure h)=
      (basisState (twoBasisEquiv (terminalZOutcome false readLayers h))).matrix*bellBasisUnitaryᴴ := by
  change relocate twoBasisEquiv (programWord MultiInstruction.instrument
    (layerInstructions readLayers++[allZInstruction false]) h)=_
  rw [layer_final_word,allZ_operator,relocate_mul,read_matrix,
    relocate_basis_projector]
  rfl

/-- Inverse Bell, actual FULL-Z, then reencoding gives the RETAINED Bell projector.
This is the selective operator, not merely the old destructive outcome-law return. -/
theorem actual_selective_operator (h : History) :
    relocate twoBasisEquiv (programWord MultiInstruction.instrument nativeWord h)=
      bellPOVM.effect (chart h) := by
  obtain ⟨⟨p,q⟩,rfl⟩ := (historyAppend (Ω:=MultiInstruction.Outcome) measure prepare).surjective h
  change relocate twoBasisEquiv (programWord MultiInstruction.instrument
    (measure++prepare) (historyAppend (Ω:=MultiInstruction.Outcome) measure prepare (p,q)))=_
  rw [programWord_append]
  change relocate twoBasisEquiv
    (programWord MultiInstruction.instrument (gateInstructions (bellWord.map ofCliffordGate)) q*
      programWord MultiInstruction.instrument measure p)=_
  rw [gate_program_word,relocate_mul,prepare_matrix,read_operator]
  have hc : chart (historyAppend (Ω:=MultiInstruction.Outcome) measure prepare (p,q))=
      twoBasisEquiv (terminalZOutcome false readLayers p) := by
    change twoBasisEquiv (terminalZOutcome false readLayers
      ((historyAppend (Ω:=MultiInstruction.Outcome) measure prepare).symm
        (historyAppend (Ω:=MultiInstruction.Outcome) measure prepare (p,q))).1)=_
    rw [Equiv.symm_apply_apply]
  rw [hc]
  change bellBasisUnitary*((basisState _).matrix*bellBasisUnitaryᴴ)=
    bellBasisUnitary*(basisState _).matrix*bellBasisUnitaryᴴ
  exact (Matrix.mul_assoc _ _ _).symm

/-- Meaningful negative control: dropping reencoding gives a DIFFERENT selective operator. -/
theorem destructive_operator_is_not_retained :
    (basisState ((0 : Qubit),0)).matrix*bellBasisUnitaryᴴ≠bellPOVM.effect (0,0) := by
  intro h
  have he := congrFun (congrFun h ((1 : Qubit),1)) ((0 : Qubit),0)
  rw [bell_zero_effect] at he
  norm_num [basisState,Density.pure,Matrix.vecMulVec,Matrix.mul_apply,
    Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit,bellDensity_matrix] at he

/-- Honest nonminimal standalone infaller bill. Exterior gate1/native2 is separate. -/
theorem exact_infaller_bill : multiGateDepth nativeWord=4 ∧
    multiMeasurementRounds nativeWord=1 ∧ multiDepth nativeWord=5 := by
  norm_num [nativeWord,measure,prepare,readLayers,terminalZProgram,layerInstructions,
    gateInstructions,bellWord,bellReadoutWord,multiGateDepth,multiMeasurementRounds,
    multiDepth,MultiInstruction.isGate,allZInstruction]

/-- An actual named old-language infaller code, with no new physical wire and ALL outputs retained. -/
def code (cap : ℕ) : MultiCode Bool BellOutcome cap 5 :=
  ⟨⟨0,by omega⟩,⟨nativeWord,(mem_multiBoundedWords _ _).mpr exact_infaller_bill.2.2.le⟩,
    Finset.univ,chart⟩

def capZeroCode : MultiCode Bool BellOutcome 0 5 := code 0

theorem same_code_bill (cap : ℕ) : (code cap).1.val=0 ∧
    multiGateDepth (code cap).2.1.val=4 ∧ multiMeasurementRounds (code cap).2.1.val=1 ∧
      multiDepth (code cap).2.1.val=5 ∧ (code cap).2.2.1=Finset.univ :=
  ⟨rfl,exact_infaller_bill.1,exact_infaller_bill.2.1,exact_infaller_bill.2.2,rfl⟩

variable {R : Type*} [Fintype R] [DecidableEq R]

private theorem reference_word_transport (h : History) :
    relocate (Equiv.prodCongr (Equiv.refl R) twoBasisEquiv)
      ((1 : CMatrix R R) ⊗ₖ programWord MultiInstruction.instrument nativeWord h)=
        (1 : CMatrix R R) ⊗ₖ bellPOVM.effect (chart h) := by
  ext ⟨r,x⟩ ⟨s,y⟩
  change (1 : CMatrix R R) r s*
    (programWord MultiInstruction.instrument nativeWord h) (twoBasisEquiv.symm x) (twoBasisEquiv.symm y)=
      (1 : CMatrix R R) r s*(bellPOVM.effect (chart h)) x y
  congr 1
  exact congrFun (congrFun (actual_selective_operator h) x) y

/-- Every complex input block, with arbitrary correlated reference untouched. -/
theorem actual_reference_branch (h : History) (P : CMatrix (R × Basis Bool) (R × Basis Bool)) :
    relocate (Equiv.prodCongr (Equiv.refl R) twoBasisEquiv)
      (((multiProgram nativeWord).withReference R).branch h P)=
        ((luders bellPOVM bell_povm_projective).withReference R).branch (chart h)
          (relocate (Equiv.prodCongr (Equiv.refl R) twoBasisEquiv) P) := by
  simp only [Instrument.branch,krausMap,Fintype.sum_unique,multiProgram,program,
    Instrument.withReference,luders]
  simp only [relocate_mul,relocate_adjoint,reference_word_transport]

/-- Named actual MultiCode, SAME full Bell record and FULL retained quantum output.
All inverse/full-Z/reencode work is included, all reference/environment correlations survive. -/
theorem code_retained_recorded_entry (cap : ℕ) (ρ : Density (R × Basis Bool))
    (h g : History) (r s : R) (x y : Basis Bool) :
    (((realizedProgram (code cap).1.val (code cap).2.1.val (code cap).2.2.1).withReference R).recorded.apply ρ).matrix ((((),h),()),(r,NamedXX.selectAll x))
        ((((),g),()),(s,NamedXX.selectAll y))=
      (((luders bellPOVM bell_povm_projective).withReference R).recorded.apply
        (ρ.reindex (Equiv.prodCongr (Equiv.refl R) twoBasisEquiv))).matrix
          (chart h,(r,twoBasisEquiv x)) (chart g,(s,twoBasisEquiv y)) := by
  change (((realizedProgram 0 nativeWord Finset.univ).withReference R).recorded.apply ρ).matrix
    ((((),h),()),(r,NamedXX.selectAll x)) ((((),g),()),(s,NamedXX.selectAll y))=_
  rw [NamedXX.realized_all_recorded_entry,Instrument.recorded_entry,Instrument.recorded_entry]
  by_cases hh : h=g
  · subst g
    simp only [ite_true]
    have ht := congrFun (congrFun (actual_reference_branch h ρ.matrix) (r,twoBasisEquiv x))
      (s,twoBasisEquiv y)
    simpa only [relocate,Matrix.submatrix_apply,Equiv.prodCongr_symm,Equiv.prodCongr_apply,
      Prod.map_apply,Equiv.refl_symm,Equiv.refl_apply,Equiv.symm_apply_apply] using ht
  · have hc : chart h≠chart g := fun hcg => hh (chart.injective hcg)
    simp [hh,hc]

/-- The original full source, with early C/D and E_F untouched while Bell acts on A/B. -/
def originalInput (d : Bool) : Density ((Basis Unit × (Qubit × Qubit)) × Basis Bool) :=
  (ParallelXX.originalReferenceSource d).reindex
    (((Equiv.prodCongr (Equiv.refl (Basis Unit))
        (Equiv.prodComm (Qubit × Qubit) (Qubit × Qubit))).trans
      (Equiv.prodAssoc (Basis Unit) (Qubit × Qubit) (Qubit × Qubit)).symm).trans
        (Equiv.prodCongr (Equiv.refl _) twoBasisEquiv.symm))

theorem original_retained_Bell_return (cap : ℕ) (d : Bool) (h g : History)
    (r s : Basis Unit × (Qubit × Qubit)) (x y : Basis Bool) :
    (((realizedProgram (code cap).1.val (code cap).2.1.val (code cap).2.2.1).withReference (Basis Unit × (Qubit × Qubit))).recorded.apply (originalInput d)).matrix
        ((((),h),()),(r,NamedXX.selectAll x)) ((((),g),()),(s,NamedXX.selectAll y))=
      (((luders bellPOVM bell_povm_projective).withReference (Basis Unit × (Qubit × Qubit))).recorded.apply ((originalInput d).reindex (Equiv.prodCongr (Equiv.refl _) twoBasisEquiv))).matrix
          (chart h,(r,twoBasisEquiv x)) (chart g,(s,twoBasisEquiv y)) :=
  code_retained_recorded_entry _ _ _ _ _ _ _ _

end SixBirdsBH.Exploration.PartnerHistory.RetainedBell
