import SixBirdsBH.Decoding.MeasurementPrograms
import SixBirdsBH.Decoding.OneDiarySource

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery SixBirdsBH.Examples

theorem one_selected_physical {E : Type*} [Fintype E] [DecidableEq E]
    (ρ : Density (Basis OnePhysical × Basis E)) :
    (selectedDensity OneAccessSet ρ).reindex oneAccessQubit=ρ.marginalRight.reindex onePhysicalQubit := by
  letI : IsEmpty (Unselected OneAccessSet) := ⟨fun p => p.property (one_terminal_all p.val)⟩
  apply density_ext
  ext a b
  simp [selectedDensity,Density.reindex,Density.marginalRight,partialTraceRight,
    Matrix.submatrix_apply,Fintype.sum_prod_type,accessChart,oneAccessQubit,onePhysicalQubit,one_terminal_all]

/-- The source is the original emitted classical diary density in terminal
selected-wire coordinates. It is not an independently supplied plus/minus pair. -/
def oneClassicalRadiation (d : Qubit) : Density Qubit :=
  (classicalAccessDensity oneDiarySchedule (terminalClock 1) ∅
    (fun _ => decide (d=1)) (fun _ => false)).reindex oneAccessQubit

theorem one_classical_radiation_return (d : Qubit) : oneClassicalRadiation d=hadamardDiary d := by
  unfold oneClassicalRadiation classicalAccessDensity scheduleAccessDensity
  rw [one_selected_physical,oneDiarySchedule.state_physical_marginal,
    classicalScheduleInitial,density_tensor_marginal,density_reindex_encode]
  have hs : (classicalConditioned (Z:=Fin 0) (fun _ : Unit => decide (d=1))
      (fun _ : Fin 0 => false)).reindex onePhysicalQubit=basisState d := by
    rw [classicalConditioned,basisState_reindex]
    apply congrArg basisState
    fin_cases d <;> rfl
  rw [hs]
  apply density_ext
  change relocate onePhysicalQubit (oneDiarySchedule.cumulative 1)*(basisState d).matrix*
    (relocate onePhysicalQubit (oneDiarySchedule.cumulative 1))ᴴ=_
  rw [one_physical_hadamard]
  rfl

theorem original_diary_recorded_return (d : Qubit) :
    MeasurementAxis.x.instrument.recorded.apply (oneClassicalRadiation d)=
      (basisState d).tensor (oneClassicalRadiation d) := by
  rw [one_classical_radiation_return]
  exact hadamard_diary_record d

theorem original_diary_measurement_minimum (b : ℕ) :
    MeasurementAtRounds oneClassicalRadiation b ↔ 1≤b := by
  have he : oneClassicalRadiation=hadamardDiary := funext one_classical_radiation_return
  rw [he,hadamard_measurement_minimum]

def measurementExactWords : ℕ → Finset (List MeasurementAxis)
  | 0 => {[]}
  | n+1 => Finset.univ.biUnion (fun a => (measurementExactWords n).image (a::·))

theorem mem_measurementExactWords (w : List MeasurementAxis) (n : ℕ) :
    w∈measurementExactWords n ↔ w.length=n := by
  induction n generalizing w with
  | zero => simp [measurementExactWords]
  | succ n ih =>
    cases w with
    | nil => simp [measurementExactWords]
    | cons a w => simp [measurementExactWords,ih]

def measurementBoundedWords (b : ℕ) : Finset (List MeasurementAxis) :=
  (Finset.range (b+1)).biUnion measurementExactWords

theorem mem_measurementBoundedWords (w : List MeasurementAxis) (b : ℕ) :
    w∈measurementBoundedWords b ↔ w.length≤b := by
  simp only [measurementBoundedWords,Finset.mem_biUnion,Finset.mem_range,mem_measurementExactWords]
  constructor
  · rintro ⟨n,hn,rfl⟩; omega
  · intro h; exact ⟨w.length,by omega,rfl⟩

/-- Every free classical map is included; there is no semantic pruning. Width
is one, ancillas zero, primitive alphabet X/Z, and the full word is fixed first. -/
def MeasurementCode (b : ℕ) :=
  (w : {w : List MeasurementAxis // w∈measurementBoundedWords b}) × (MeasurementHistory w.val → Qubit)

instance measurementCodeFintype (b : ℕ) : Fintype (MeasurementCode b) := by
  unfold MeasurementCode
  exact inferInstance

theorem measurement_code_coverage (w : List MeasurementAxis) (decode : MeasurementHistory w → Qubit)
    (b : ℕ) (h : w.length≤b) :
    ∃ c : MeasurementCode b,c.1.val=w ∧ HEq c.2 decode :=
  ⟨⟨⟨w,(mem_measurementBoundedWords w b).mpr h⟩,decode⟩,rfl,HEq.rfl⟩

end SixBirdsBH.Decoding
