import SixBirdsBH.Architecture.ExteriorRecordSplit.View
import SixBirdsBH.Architecture.ExteriorRecordSplit.Record

noncomputable section
namespace SixBirdsBH.Architecture.ExteriorRecordSplit
open SixBirdsQGGR SixBirdsBH.Access SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Architecture SixBirdsBH.Decoding SixBirdsBH.Instruments

/-- Both probabilities are earned by the SAME actual original-source program. -/
theorem original_record_laws_ne : recordLaw false≠recordLaw true := by
  intro h
  have he:=congrArg (fun μ : FiniteLaw Bool => μ.mass false) h
  rw [record_source_return,record_source_return] at he
  norm_num [FiniteLaw.point] at he

/-- Complete lower clock/spectrum/all-one-body bins do not determine this
actual native record law, even when the classical function is unrestricted. -/
theorem record_law_not_lower_factor (N : ℕ) :
    ¬∃ f : ExteriorView (EvaporationClock 3) (ReachedSpectrum terminalSource) W 1 N →
      FiniteLaw Bool,∀ d,f (lowerView N d)=recordLaw d := by
  rintro ⟨f,hf⟩
  apply original_record_laws_ne
  rw [← hf false,← hf true,whole_lower_view_equal N]

/-- Same exact native code is chosen before every unknown diary input. -/
theorem original_source_uniform_code : ∃ c : MultiCode W Bool 0 2,∀ d,
    codeReadout c (terminalSource d)=FiniteLaw.point d := by
  obtain ⟨c,hc⟩:=actual_same_word_code
  refine ⟨c,fun d => ?_⟩
  rw [hc]
  exact record_source_return d

/-- Original G-gatePrefix/full-Z/free-handler class contains this separating
member at gate depth1. This is NOT a claim of classical over-budget hardness. -/
theorem original_native_record_separates_lower (N : ℕ) :
    lowerView N false=lowerView N true ∧
      ∃ q : W,∃ G : List (GateLayer W),G.length≤1 ∧
        ∃ f : Basis W → Bool,
          terminalZReadout q G f (terminalSource false)≠
            terminalZReadout q G f (terminalSource true) := by
  refine ⟨whole_lower_view_equal N,radiationA,gatePrefix,?_,parity,original_record_laws_ne⟩
  rw [prefix_literal]
  simp

/-- Even arbitrary law-coordinate classical programs cannot supply the
unknown diary from the lower view; the actual native record does. -/
theorem no_lower_diary_function (N : ℕ) :
    ¬∃ f : ExteriorView (EvaporationClock 3) (ReachedSpectrum terminalSource) W 1 N → Bool,
      ∀ d,f (lowerView N d)=d := by
  rintro ⟨f,hf⟩
  have he:=congrArg f (whole_lower_view_equal N)
  rw [hf false,hf true] at he
  cases he

#print axioms original_record_laws_ne
#print axioms record_law_not_lower_factor
#print axioms original_source_uniform_code
#print axioms original_native_record_separates_lower
#print axioms no_lower_diary_function
end SixBirdsBH.Architecture.ExteriorRecordSplit
