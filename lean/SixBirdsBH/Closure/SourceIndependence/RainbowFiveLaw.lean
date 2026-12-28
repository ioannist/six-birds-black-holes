import SixBirdsBH.Closure.SourceIndependence.RainbowFive
import SixBirdsBH.Closure.Translation.EntropyLaw

/-! Actual all-clock statistical rows, including terminal absorption, for
the n5 original source. The prior may correlate clock and catalog arbitrarily.
No desired row is a field of the source, context class or prior. -/
noncomputable section
namespace SixBirdsBH.Closure.SourceIndependence.RainbowFiveLaw
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Closure.Translation
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000

def classicalCoordinate (c : EvaporationClock 5) : EntropyGrid 5 :=
  ⟨min c.val (5-c.val),by omega⟩
def quantumCoordinate (c : EvaporationClock 5) : EntropyGrid 5 :=
  ⟨min c.val (5-c.val+1),by omega⟩

theorem classical_observation (x : EvaporationClock 5 × Fin 2) :
    EntropyLaw.observation RainbowFive.schedule RainbowFive.classicalInput x=
      (x.1,classicalCoordinate x.1) := by
  apply Prod.ext
  · rfl
  · exact Fin.ext (RainbowFive.classical_path_literal x.2 x.1)

theorem quantum_observation (x : EvaporationClock 5 × Unit) :
    EntropyLaw.observation RainbowFive.schedule (fun _ : Unit=>RainbowFive.quantumInput) x=
      (x.1,quantumCoordinate x.1) := by
  apply Prod.ext
  · rfl
  · exact Fin.ext (RainbowFive.quantum_path_literal x.2 x.1)

theorem classical_next (x : EvaporationClock 5 × Fin 2) :
    EntropyLaw.observation RainbowFive.schedule RainbowFive.classicalInput (scheduleMicroNext x)=
      islandNext 0 (EntropyLaw.observation RainbowFive.schedule RainbowFive.classicalInput x) := by
  rw [classical_observation,classical_observation]
  rcases x with ⟨c,d⟩
  fin_cases c <;> fin_cases d <;> decide

theorem quantum_next (x : EvaporationClock 5 × Unit) :
    EntropyLaw.observation RainbowFive.schedule (fun _ : Unit=>RainbowFive.quantumInput)
        (scheduleMicroNext x)=
      islandNext 1 (EntropyLaw.observation RainbowFive.schedule
        (fun _ : Unit=>RainbowFive.quantumInput) x) := by
  rw [quantum_observation,quantum_observation]
  rcases x with ⟨c,d⟩
  cases d
  fin_cases c <;> decide

theorem classical_law_zero (mu : FiniteLaw (EvaporationClock 5 × Fin 2)) :
    EntropyLaw.lawError RainbowFive.schedule RainbowFive.classicalInput mu (islandKernel 0)=0 :=
  (EntropyLaw.island_zero_iff _ _ mu 0).mpr (fun x _=>classical_next x)

theorem quantum_law_zero (mu : FiniteLaw (EvaporationClock 5 × Unit)) :
    EntropyLaw.lawError RainbowFive.schedule (fun _ : Unit=>RainbowFive.quantumInput)
      mu (islandKernel 1)=0 :=
  (EntropyLaw.island_zero_iff _ _ mu 1).mpr (fun x _=>quantum_next x)

theorem classical_hiddenness_zero (mu : FiniteLaw (EvaporationClock 5 × Fin 2)) :
    EntropyLaw.hiddenness RainbowFive.schedule RainbowFive.classicalInput mu=0 := by
  apply (EntropyLaw.hiddenness_zero_iff _ _ mu).mpr
  intro x z _ _ he
  rw [classical_next,classical_next,he]

theorem quantum_hiddenness_zero (mu : FiniteLaw (EvaporationClock 5 × Unit)) :
    EntropyLaw.hiddenness RainbowFive.schedule (fun _ : Unit=>RainbowFive.quantumInput) mu=0 := by
  apply (EntropyLaw.hiddenness_zero_iff _ _ mu).mpr
  intro x z _ _ he
  rw [quantum_next,quantum_next,he]

#print axioms classical_observation
#print axioms quantum_observation
#print axioms classical_next
#print axioms quantum_next
#print axioms classical_law_zero
#print axioms quantum_law_zero
#print axioms classical_hiddenness_zero
#print axioms quantum_hiddenness_zero

end SixBirdsBH.Closure.SourceIndependence.RainbowFiveLaw
