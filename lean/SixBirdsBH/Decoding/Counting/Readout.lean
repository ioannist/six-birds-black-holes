import SixBirdsBH.Decoding.Counting.Source
import SixBirdsBH.Decoding.TerminalZ

/-! Actual cheap classical branch, with its FULL resource bill: a single
parallel Z round, zero gates/ancillas, and free postprocessing of the entire
record. It computes every target on this basis carrier. This is a different
class from native coherent zero-instruction wire outputs. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix
namespace SixBirdsBH.Decoding.Counting.Readout
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Decoding.Counting.Core
open SixBirdsBH.Decoding.Counting.NativeZero SixBirdsBH.Decoding.Counting.Source

section Generic
variable {W B : Type*} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]

theorem actual_parallel_z_basis_law (q : W) (b : Basis W) :
    (multiProgram (terminalZProgram q [])).outcomeLaw (basisState b)=
      FiniteLaw.point ((terminalZOutcome q []).symm b) := by
  apply FiniteLaw.ext
  intro h
  change (multiProgram (terminalZProgram q [])).probability h (basisState b)=
    if h=(terminalZOutcome q []).symm b then 1 else 0
  rw [terminal_z_probability]
  have hi : (basisState b).encode (layerWordMatrix ([] : List (GateLayer W)))
      (layer_word_isometry [])=basisState b := by
    apply density_ext
    simp [Density.encode,layerWordMatrix]
  rw [hi]
  by_cases he : terminalZOutcome q [] h=b
  · rw [if_pos ((terminalZOutcome q []).apply_eq_iff_eq_symm_apply.mp he)]
    simp [he,basisState,Density.pure,Matrix.vecMulVec]
  · rw [if_neg (fun hh => he ((terminalZOutcome q []).apply_eq_iff_eq_symm_apply.mpr hh))]
    simp [basisState,Density.pure,Matrix.vecMulVec,he]

theorem actual_parallel_z_free_function (q : W) (decode : Basis W → B) (b : Basis W) :
    terminalZReadout q [] decode (basisState b)=FiniteLaw.point (decode b) := by
  change ((multiProgram (terminalZProgram q [])).outcomeLaw (basisState b)).push
    (decode ∘ terminalZOutcome q [])=_
  rw [actual_parallel_z_basis_law,law_push_point]
  simp
end Generic

/-- An actual existing MultiCode, not an abstract truth-table oracle. The
postprocessor consumes the ACTUAL whole Z history, including both bits. -/
theorem original_classical_every_function (f : Fin 4 → Bool) :
    ∃ c : MultiCode Bool Bool 0 1, ∀ x : Fin 4,
      codeReadout c (radiation x)=FiniteLaw.point (f x) := by
  let decode : Basis Bool → Bool := fun b => f (catalogChart.symm b)
  obtain ⟨c,hc⟩ := terminal_z_code_coverage false [] 0 0 (by simp) decode
  refine ⟨c,?_⟩
  intro x
  rw [hc,original_source_basis_return,actual_parallel_z_free_function]
  simp [decode,catalogChart]

/-- Every p-inverse prepared source has a cheap actual classical diary
readout; no artificial wire-only restriction is imposed on classical codes. -/
theorem original_all_labels_classically_cheap (p : Label) :
    ∃ c : MultiCode Bool Bool 0 1, ∀ z : Fin 4,
      codeReadout c (encodedRadiation p z)=FiniteLaw.point (bit0 z) := by
  let decode : Basis Bool → Bool := fun b => permTarget p (catalogChart.symm b)
  obtain ⟨c,hc⟩ := terminal_z_code_coverage false [] 0 0 (by simp) decode
  refine ⟨c,?_⟩
  intro z
  rw [hc,actual_encoded_source_return,actual_parallel_z_free_function]
  simp [decode,catalogChart,permTarget]

theorem actual_parallel_z_resource_bill :
    multiGateCount (terminalZProgram false ([] : List (GateLayer Bool)))=0 ∧
    multiGateDepth (terminalZProgram false ([] : List (GateLayer Bool)))=0 ∧
    multiMeasurementRounds (terminalZProgram false ([] : List (GateLayer Bool)))=1 ∧
    multiDepth (terminalZProgram false ([] : List (GateLayer Bool)))=1 := by
  have hc := terminal_z_cost false ([] : List (GateLayer Bool))
  refine ⟨?_,hc.1,hc.2.1,hc.2.2⟩
  simp [terminalZProgram,layerInstructions,multiGateCount,MultiInstruction.gateCount,allZInstruction]

theorem actual_classical_full_function_count : Fintype.card (Fin 4 → Bool)=16 := by norm_num

/-- Count ACTUAL existing-language codes. Distinct output functions require
unequal codes even when the overall language contains stochastic programs. -/
theorem actual_classical_code_count_lower : 16≤Fintype.card (MultiCode Bool Bool 0 1) := by
  let chooseCode : (Fin 4 → Bool) → MultiCode Bool Bool 0 1 :=
    fun f => Classical.choose (original_classical_every_function f)
  have hcorrect (f : Fin 4 → Bool) (x : Fin 4) :
      codeReadout (chooseCode f) (radiation x)=FiniteLaw.point (f x) :=
    Classical.choose_spec (original_classical_every_function f) x
  have hi : Function.Injective chooseCode := by
    intro f g he
    funext x
    have hh := congrArg (fun c : MultiCode Bool Bool 0 1 => codeReadout c (radiation x)) he
    change codeReadout (chooseCode f) (radiation x)=codeReadout (chooseCode g) (radiation x) at hh
    rw [hcorrect,hcorrect] at hh
    by_contra hn
    have hm := congrArg (fun mu : FiniteLaw Bool => mu.mass (f x)) hh
    simp [FiniteLaw.point,hn,Ne.symm hn] at hm
  have hc := Fintype.card_le_of_injective chooseCode hi
  rw [actual_classical_full_function_count] at hc
  exact hc

theorem actual_classical_count_vacuous :
    allTargets.card≤Fintype.card (MultiCode Bool Bool 0 1) := by
  rw [actual_distinct_targets_count]
  exact (by decide : 6≤16).trans actual_classical_code_count_lower

#print axioms actual_parallel_z_basis_law
#print axioms actual_parallel_z_free_function
#print axioms original_classical_every_function
#print axioms original_all_labels_classically_cheap
#print axioms actual_parallel_z_resource_bill
#print axioms actual_classical_full_function_count
#print axioms actual_classical_code_count_lower
#print axioms actual_classical_count_vacuous
end SixBirdsBH.Decoding.Counting.Readout
