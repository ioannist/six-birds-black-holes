import SixBirdsBH.Decoding.Status.NativeLanguage
import SixBirdsBH.Decoding.Status.SourceWord

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Decoding.Status.Native
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.Status.Source

/-- Same original diary input |d,0>, now with the common three-CX SWAP source.
All source gates occur before emitting A. B stays inaccessible at this cut. -/
def hiddenPair (d : Bool) : Density (Qubit × Qubit) :=
  (originalState d).encode (relocate twoBasisEquiv (placedWordMatrix swapWord))
    (relocate_isometry _ _ (placedWord_isometry swapWord))

theorem hidden_pair_return (d : Bool) :
    hiddenPair d=basisState (0,if d then 1 else 0) := by
  apply density_ext
  ext ⟨i,j⟩ ⟨k,l⟩
  unfold hiddenPair originalState
  rw [SixBirdsBH.Examples.basis_encoded_matrix,swap_word_pair]
  cases d <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [basisState,Density.pure,Matrix.vecMulVec]

/-- Actual single-wire current radiation in the SAME native input chart used
for all four statuses; it is not a table installed after choosing the target. -/
def hiddenRadiation (d : Bool) : Density (Basis Unit) :=
  (hiddenPair d).marginalRight.reindex unitBasisEquiv.symm

theorem hidden_radiation_return (d : Bool) :
    hiddenRadiation d=(basisState (0 : Qubit)).reindex unitBasisEquiv.symm := by
  unfold hiddenRadiation
  rw [hidden_pair_return,← basisState_tensor,density_tensor_marginal]

theorem hidden_diary_split : hiddenRadiation false=hiddenRadiation true ∧
    (false : Bool)≠true := by
  constructor
  · rw [hidden_radiation_return,hidden_radiation_return]
  · decide

theorem hidden_no_semantic : ¬Semantic hiddenRadiation := by
  intro h
  exact Bool.false_ne_true (h false true hidden_diary_split.1)

theorem hidden_no_native_code : ¬SixBirdsBH.Decoding.Status.Core.HasCode (Correct hiddenRadiation) := by
  rintro ⟨c,hc⟩
  exact hidden_no_semantic (correct_implies_semantic _ c hc)

/-- Explicit actual-word chart before emission and partial trace. -/
theorem hidden_word_return (d : Bool) :
    (((originalState d).reindex twoBasisEquiv.symm).encode (placedWordMatrix swapWord)
      (placedWord_isometry swapWord)).reindex twoBasisEquiv=hiddenPair d := by
  rw [density_reindex_encode]
  have hr : ((originalState d).reindex twoBasisEquiv.symm).reindex twoBasisEquiv=originalState d :=
    density_reindex_symm _ twoBasisEquiv.symm
  rw [hr]
  rfl

#print axioms hidden_pair_return
#print axioms hidden_radiation_return
#print axioms hidden_diary_split
#print axioms hidden_no_semantic
#print axioms hidden_no_native_code
#print axioms hidden_word_return
end SixBirdsBH.Decoding.Status.Native
