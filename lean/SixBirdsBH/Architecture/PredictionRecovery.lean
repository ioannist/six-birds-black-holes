import SixBirdsBH.Prediction.GridEnsemble
import SixBirdsBH.Examples.ScheduleControls

noncomputable section
open scoped Matrix ComplexOrder
namespace SixBirdsBH.Architecture
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Examples

abbrev OneDiaryWires := ClassicalWires Unit (Fin 0) (Fin 0)
def emittedDiarySchedule : LegalSchedule oneDiaryOrder := idleSchedule oneDiaryOrder
def diaryFlags (b : Bool) : Unit → Bool := fun _ => b
def emptyFormation : Fin 0 → Bool := fun _ => false
def emittedDiarySource (b : Bool) :=
  classicalScheduleInitial (Z:=Fin 0) (diaryFlags b) emptyFormation

/-- The actual emitted radiation, transported by the proved terminal wire map. -/
def emittedDiaryRadiation (b : Bool) : Density (Basis OneDiaryWires) :=
  ((emittedDiarySchedule.atCut (emittedDiarySource b) 1).marginalRight).reindex
    (wireBasisEquiv (terminalRadiation oneDiaryOrder))

theorem emittedDiaryRadiation_source (b : Bool) :
    emittedDiaryRadiation b=classicalConditioned (Z:=Fin 0) (diaryFlags b) emptyFormation := by
  unfold emittedDiaryRadiation LegalSchedule.atCut
  rw [terminal_radiation_density]
  change ((idleSchedule oneDiaryOrder).state (emittedDiarySource b) 1).marginalRight= _
  rw [idle_state]
  exact density_tensor_marginal _ _

def emittedDiarySpectral (b : Bool) : GridState 1 :=
  classicalGridObservation emittedDiarySchedule (terminalClock 1,(diaryFlags b,emptyFormation))

theorem emittedDiarySpectral_constant (b : Bool) :
    emittedDiarySpectral b=(terminalClock 1,(0 : EntropyGrid 1)) := by
  unfold emittedDiarySpectral classicalGridObservation classicalScheduleObservation
  have h := classical_schedule_terminal emittedDiarySchedule (diaryFlags b) emptyFormation
  simp only [terminalClock] at *
  simp [h,entropyIndex]

def oneDiaryTrueWord : Basis OneDiaryWires := flagWord (classicalFlags (diaryFlags true) emptyFormation)
def oneDiaryFalseWord : Basis OneDiaryWires := flagWord (classicalFlags (diaryFlags false) emptyFormation)

theorem diary_words_ne : oneDiaryFalseWord≠oneDiaryTrueWord := by
  intro h
  have he := congrFun h (Sum.inl ())
  norm_num [oneDiaryFalseWord,oneDiaryTrueWord,flagWord,classicalFlags,diaryFlags] at he

theorem oneDiaryWord_cases (w : Basis OneDiaryWires) : w=oneDiaryFalseWord ∨ w=oneDiaryTrueWord := by
  have hv : w (Sum.inl ())=0 ∨ w (Sum.inl ())=1 := by
    have := (w (Sum.inl ())).isLt
    have hn : (w (Sum.inl ())).val=0 ∨ (w (Sum.inl ())).val=1 := by omega
    exact hn.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
  rcases hv with hv | hv
  · left
    funext q
    rcases q with u | f | z
    · cases u
      simpa [oneDiaryFalseWord,flagWord,classicalFlags,diaryFlags] using hv
    · exact Fin.elim0 f
    · exact Fin.elim0 z
  · right
    funext q
    rcases q with u | f | z
    · cases u
      simpa [oneDiaryTrueWord,flagWord,classicalFlags,diaryFlags] using hv
    · exact Fin.elim0 f
    · exact Fin.elim0 z

def diaryMeasurementEffect (b : Bool) : CMatrix (Basis OneDiaryWires) (Basis OneDiaryWires) :=
  (basisState (if b then oneDiaryTrueWord else oneDiaryFalseWord)).matrix

theorem diaryMeasurement_positive (b : Bool) : (diaryMeasurementEffect b).PosSemidef :=
  (basisState _).positive

theorem diaryMeasurement_complete : diaryMeasurementEffect false+diaryMeasurementEffect true=1 := by
  ext i j
  rcases oneDiaryWord_cases i with rfl | rfl <;>
    rcases oneDiaryWord_cases j with rfl | rfl <;>
    norm_num [diaryMeasurementEffect,basisState,Density.pure,Matrix.vecMulVec,
      Matrix.one_apply,diary_words_ne,Ne.symm diary_words_ne]

/-- Probability of the named computational-basis projector on the radiation.
This uses the quantum measurement semantics already adopted by the model. -/
def diaryTrueProbability (ρ : Density (Basis OneDiaryWires)) : ℝ :=
  (ρ.matrix oneDiaryTrueWord oneDiaryTrueWord).re

theorem diaryTrueProbability_effect (ρ : Density (Basis OneDiaryWires)) :
    (Matrix.trace (ρ.matrix*diaryMeasurementEffect true)).re=diaryTrueProbability ρ := by
  simp [Matrix.trace,Matrix.mul_apply,diaryMeasurementEffect,basisState,Density.pure,
    Matrix.vecMulVec,diaryTrueProbability]

theorem emittedDiary_readout (b : Bool) :
    diaryTrueProbability (emittedDiaryRadiation b)=if b then 1 else 0 := by
  rw [emittedDiaryRadiation_source]
  cases b
  · have hn := Ne.symm diary_words_ne
    change ((basisState oneDiaryFalseWord).matrix oneDiaryTrueWord oneDiaryTrueWord).re=0
    norm_num [basisState,Density.pure,Matrix.vecMulVec,hn]
  · change ((basisState oneDiaryTrueWord).matrix oneDiaryTrueWord oneDiaryTrueWord).re=1
    norm_num [basisState,Density.pure,Matrix.vecMulVec]

theorem radiation_split_pair : emittedDiaryRadiation false≠emittedDiaryRadiation true := by
  intro h
  have he := congrArg diaryTrueProbability h
  rw [emittedDiary_readout,emittedDiary_readout] at he
  norm_num at he

/-- Strictness is against the actual spectral observation, not against full input. -/
theorem radiation_does_not_factor_through_spectrum :
    ¬∃ f : GridState 1 → Density (Basis OneDiaryWires),
      ∀ b,emittedDiaryRadiation b=f (emittedDiarySpectral b) := by
  rintro ⟨f,h⟩
  apply radiation_split_pair
  rw [h false,h true,emittedDiarySpectral_constant,emittedDiarySpectral_constant]

theorem full_input_control : ∃ f : Bool → Density (Basis OneDiaryWires),
    ∀ b,emittedDiaryRadiation b=f b := ⟨emittedDiaryRadiation,fun _ => rfl⟩

def enrichedDiaryView (b : Bool) : GridState 1 × Density (Basis OneDiaryWires) :=
  (emittedDiarySpectral b,emittedDiaryRadiation b)

theorem enrichment_retains_spectrum (b : Bool) : (enrichedDiaryView b).1=emittedDiarySpectral b := rfl

def enrichedDiaryDecoder (y : GridState 1 × Density (Basis OneDiaryWires)) : Bool :=
  decide (diaryTrueProbability y.2=1)

theorem enrichment_returns_diary (b : Bool) : enrichedDiaryDecoder (enrichedDiaryView b)=b := by
  cases b <;> simp [enrichedDiaryDecoder,enrichedDiaryView,emittedDiary_readout]

/-- A decoder on the reached enriched carrier is explicit; arbitrary outside
extensions are not used as evidence for physical decoder existence. -/
theorem enriched_image_returns_diary :
    ∃ decode : Set.range enrichedDiaryView → Bool,∀ b,
      decode ⟨enrichedDiaryView b,⟨b,rfl⟩⟩=b := by
  exact ⟨fun y => enrichedDiaryDecoder y.val,enrichment_returns_diary⟩

end SixBirdsBH.Architecture
