import SixBirdsBH.Decoding.TerminalDecoder

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments SixBirdsBH.Prediction
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem terminal_decoder_law (S : LegalSchedule order) (q : ClassicalWires D F Z)
    (d : D → Bool) (f : F → Bool) :
    (multiProgram (terminalDecoder S q)).outcomeLaw (terminalClassicalRadiation S d f)=
      FiniteLaw.point ((finalOutcome (terminalInverseWord S) (allZInstruction q)).symm
        (flagWord (classicalFlags (Z:=Z) d f))) := by
  apply FiniteLaw.ext
  intro h
  change (Matrix.trace ((multiProgram (terminalDecoder S q)).branch h
    (terminalClassicalRadiation S d f).matrix)).re=_
  rw [terminal_decoder_branch]
  let e := finalOutcome (terminalInverseWord S) (allZInstruction q)
  let b := flagWord (classicalFlags (Z:=Z) d f)
  change (Matrix.trace (if e h=b then (classicalConditioned (Z:=Z) d f).matrix else 0)).re=
    if h=e.symm b then 1 else 0
  by_cases he : e h=b
  · rw [if_pos he,if_pos (e.apply_eq_iff_eq_symm_apply.mp he),(classicalConditioned d f).trace_one]
    rfl
  · rw [if_neg he,if_neg (fun h => he (e.apply_eq_iff_eq_symm_apply.mpr h))]
    simp

def terminalDiaryReadout (S : LegalSchedule order) (q : ClassicalWires D F Z)
    (h : MultiHistory (terminalDecoder S q)) : D → Bool :=
  fun d => decide ((show Basis (ClassicalWires D F Z) from
    finalOutcome (terminalInverseWord S) (allZInstruction q) h) (.inl d)=(1 : Qubit))

theorem terminal_diary_readout_label (S : LegalSchedule order) (q : ClassicalWires D F Z)
    (d : D → Bool) (f : F → Bool) :
    terminalDiaryReadout S q ((finalOutcome (terminalInverseWord S) (allZInstruction q)).symm
      (flagWord (classicalFlags (Z:=Z) d f)))=d := by
  funext p
  simp only [terminalDiaryReadout,Equiv.apply_symm_apply]
  cases hd : d p <;> simp [flagWord,classicalFlags,hd]

theorem terminal_classical_readout (S : LegalSchedule order) (q : ClassicalWires D F Z)
    (d : D → Bool) (f : F → Bool) :
    multiReadout (terminalDecoder S q) (terminalDiaryReadout S q) (terminalClassicalRadiation S d f)=
      FiniteLaw.point d := by
  change ((multiProgram (terminalDecoder S q)).outcomeLaw (terminalClassicalRadiation S d f)).push
    (terminalDiaryReadout S q)=_
  rw [terminal_decoder_law,law_push_point,terminal_diary_readout_label]

theorem terminal_decoder_depth (S : LegalSchedule order) (q : ClassicalWires D F Z) :
    multiDepth (terminalDecoder S q)=(S.compiled n).length+1 := by
  simp [multiDepth,terminalDecoder,gateInstructions,terminalInverseWord,placedInverseWord]

/-- One original-source decoder in the same finite language, with zero fresh
ancillas and no retained quantum output required for the classical target. -/
theorem terminal_classical_code (S : LegalSchedule order) (q : ClassicalWires D F Z) :
    ∃ c : MultiCode (ClassicalWires D F Z) (D → Bool) 0 ((S.compiled n).length+1),
      ∀ (d : D → Bool) (f : F → Bool),codeReadout c (terminalClassicalRadiation S d f)=FiniteLaw.point d := by
  let c : MultiCode (ClassicalWires D F Z) (D → Bool) 0 ((S.compiled n).length+1) :=
    ⟨⟨0,by omega⟩,⟨terminalDecoder S q,
      (mem_multiBoundedWords _ _).mpr (le_of_eq (terminal_decoder_depth S q))⟩,∅,terminalDiaryReadout S q⟩
  refine ⟨c,?_⟩
  intro d f
  change realizedReadout 0 (terminalDecoder S q) ∅ (terminalDiaryReadout S q)
    (terminalClassicalRadiation S d f)=_
  rw [zero_ancilla_readout,terminal_classical_readout]

/-- The plan's n>=1 supplies the sole witness needed to charge a nonempty
final parallel measurement round. No diary/formation input selects the code. -/
theorem original_terminal_classical_code (S : LegalSchedule order) (hn : 0<n) :
    ∃ c : MultiCode (ClassicalWires D F Z) (D → Bool) 0 ((S.compiled n).length+1),
      ∀ (d : D → Bool) (f : F → Bool),codeReadout c (terminalClassicalRadiation S d f)=FiniteLaw.point d :=
  terminal_classical_code S (order.symm ⟨0,hn⟩)

end SixBirdsBH.Decoding
