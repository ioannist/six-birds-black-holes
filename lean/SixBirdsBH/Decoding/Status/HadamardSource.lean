import SixBirdsBH.Decoding.Status.NativeLanguage
import SixBirdsBH.Decoding.ClassicalReadout

noncomputable section
set_option maxHeartbeats 800000
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Decoding.Status.Native
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
open SixBirdsBH.Decoding

/-- Original one-diary legal H source, at its actual terminal radiation,
renamed to the common one-wire native chart. Original diary is the Bool d. -/
def hRadiation (d : Bool) : Density (Basis Unit) :=
  (oneClassicalRadiation (if d then 1 else 0)).reindex unitBasisEquiv.symm

theorem h_source_return (d : Bool) :
    hRadiation d=(hadamardDiary (if d then 1 else 0)).reindex unitBasisEquiv.symm := by
  unfold hRadiation
  rw [one_classical_radiation_return]

def xRound : PauliRound Unit := ⟨fun _ => some .x,⟨(),by simp⟩⟩
def xInstruction : MultiInstruction Unit := .measure xRound
def xWord : List (MultiInstruction Unit) := [xInstruction]
def xDecode (h : MultiHistory xWord) : Bool := decide ((show Qubit from h.1 ())=1)

theorem x_layer_operator (h : xInstruction.Outcome) :
    xInstruction.instrument.op h ()=relocate unitBasisEquiv.symm (xPOVM.effect (h ())) := by
  ext a b
  simp [xInstruction,MultiInstruction.instrument,pauliLayerUnit,pauliLayer,Instrument.product,
    FiniteTensor.matrix_apply,xRound,localMeasurement,MeasurementAxis.instrument,luders,
    relocate,unitBasisEquiv,MeasurementAxis.povm]

theorem x_single_probability (h : xInstruction.Outcome) (r : PUnit) (ρ : Density Qubit) :
    (multiProgram xWord).probability (h,r) (ρ.reindex unitBasisEquiv.symm)=
      outcomeProbability xPOVM (h ()) ρ := by
  cases r
  have hop : programWord MultiInstruction.instrument xWord (h,PUnit.unit)=
      relocate unitBasisEquiv.symm (xPOVM.effect (h ())) := by
    simpa only [xWord,programWord,Matrix.one_mul] using x_layer_operator h
  change (Matrix.trace (krausMap (fun _ : Unit =>
    programWord MultiInstruction.instrument xWord (h,PUnit.unit))
      (ρ.reindex unitBasisEquiv.symm).matrix)).re=_
  simp only [krausMap,Fintype.sum_unique,hop]
  change (Matrix.trace (relocate unitBasisEquiv.symm (xPOVM.effect (h ()))*
    relocate unitBasisEquiv.symm ρ.matrix*
    (relocate unitBasisEquiv.symm (xPOVM.effect (h ())))ᴴ)).re=_
  rw [← relocate_adjoint,← relocate_mul,← relocate_mul,relocate_trace,
    (xPOVM.positive (h ())).isHermitian.eq,Matrix.trace_mul_cycle,xPOVM_projective]
  rfl

theorem x_readout_return (d : Bool) :
    multiReadout xWord xDecode (hRadiation d)=FiniteLaw.point d := by
  apply FiniteLaw.ext
  intro b
  rw [h_source_return]
  change (∑ h : (Unit → Qubit) × PUnit,
    if decide (h.1 ()=1)=b then (multiProgram xWord).probability h
      ((hadamardDiary (if d then 1 else 0)).reindex unitBasisEquiv.symm) else 0)=_
  have he : (∑ h : (Unit → Qubit) × PUnit,
      if decide (h.1 ()=1)=b then (multiProgram xWord).probability h
        ((hadamardDiary (if d then 1 else 0)).reindex unitBasisEquiv.symm) else 0)=
      ∑ h : Unit → Qubit,
        if decide (h ()=1)=b then (if h ()=(if d then 1 else 0) then 1 else 0) else 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro h _
    calc
      _ = ∑ r : PUnit,if decide (h ()=1)=b then
          (if h ()=(if d then 1 else 0) then (1:ℝ) else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro r _
        by_cases hb : decide (h ()=1)=b
        · rw [if_pos hb,if_pos hb]
          exact (x_single_probability h r _).trans (xPOVM_hadamard_probability _ _)
        · rw [if_neg hb,if_neg hb]
      _ = _ := by simp
  rw [he]
  rw [← unitBasisEquiv.symm.sum_comp (fun h : Unit → Qubit =>
    if decide (h ()=1)=b then (if h ()=(if d then 1 else 0) then (1:ℝ) else 0) else 0)]
  cases d <;> cases b <;>
    norm_num [unitBasisEquiv,FiniteLaw.point,Fin.sum_univ_succ,Qubit]

/-- Concrete zero-ancilla native classical code, with no retained quantum
output required and the entire free handler explicitly supplied. -/
def xNativeCode : MultiCode Unit Bool 0 1 :=
  ⟨⟨0,by omega⟩,⟨xWord,(mem_multiBoundedWords _ _).mpr (by simp [multiDepth,xWord])⟩,
    ∅,xDecode⟩

def xCode : Code := ⟨0,1,xNativeCode⟩

theorem x_code_correct : Correct hRadiation xCode := by
  intro d
  change realizedReadout 0 xWord ∅ xDecode (hRadiation d)=_
  rw [zero_ancilla_readout,x_readout_return]

theorem x_code_bill : actualAncillas xCode=0 ∧ actualDepth xCode=1 := by
  constructor <;> rfl

theorem h_has_code : SixBirdsBH.Decoding.Status.Core.HasCode (Correct hRadiation) := ⟨xCode,x_code_correct⟩
theorem h_semantic : Semantic hRadiation := correct_implies_semantic _ _ x_code_correct

theorem h_at_budget_iff (ancillas depth : ℕ) :
    SixBirdsBH.Decoding.Status.Core.AtBudget (Correct hRadiation) (Fits ancillas depth) ↔ 1≤depth := by
  constructor
  · rintro ⟨c,hc,hfit⟩
    by_contra h
    have hd : actualDepth c≤depth := hfit.2
    have hz : actualDepth c=0 := by omega
    exact zero_depth_no_correct hRadiation c hz hc
  · intro hd
    exact ⟨xCode,x_code_correct,by constructor; exact Nat.zero_le _; exact hd⟩

#print axioms h_source_return
#print axioms x_layer_operator
#print axioms x_single_probability
#print axioms x_readout_return
#print axioms x_code_correct
#print axioms x_code_bill
#print axioms h_at_budget_iff
end SixBirdsBH.Decoding.Status.Native
