import SixBirdsBH.Prediction.GridMargins.Obstruction
import SixBirdsBH.Prediction.GridMargins.Hawk
import SixBirdsBH.Evaporation.FinalChannelSource.Law

noncomputable section
open scoped ENNReal
namespace SixBirdsBH.Prediction.GridMargins
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Information SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.FinalChannelSource SixBirdsBH.Evaporation.UniformNormalizerChannels

variable {D F Z : Type*} {n r : ℕ} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {order : ClassicalWires D F Z ≃ Fin (n+1)}

abbrev OriginalLabels (order : ClassicalWires D F Z ≃ Fin (n+1)) :=
  PhysicalNormalizerChannel (ClassicalWires D F Z) × SuffixChannels order

def originalSchedules (x : OriginalLabels order) : LegalSchedule order := sampledSchedule x.1 x.2

def originalClassicalLaw (order : ClassicalWires D F Z ≃ Fin (n+1)) :
    FiniteLaw (OriginalLabels order × ((D→Bool)×(F→Bool))) := FiniteLaw.uniform _

def originalQuantumLaw (order : ClassicalWires D F Z ≃ Fin (n+1)) :
    FiniteLaw (OriginalLabels order × (F→Bool)) := FiniteLaw.uniform _

/-- Original independent shrinking-hole schedule law and independent catalogue. -/
theorem original_classical_law_mass
    (x : OriginalLabels order × ((D→Bool)×(F→Bool))) :
    (originalClassicalLaw order).mass x=(scheduleLaw (order:=order)).mass x.1 *
      (FiniteLaw.uniform ((D→Bool)×(F→Bool))).mass x.2 := by
  simp [originalClassicalLaw,scheduleLaw,FiniteLaw.uniform,Fintype.card_prod,Nat.cast_mul,mul_inv] <;> ring

theorem original_quantum_law_mass (x : OriginalLabels order × (F→Bool)) :
    (originalQuantumLaw order).mass x=(scheduleLaw (order:=order)).mass x.1 *
      (FiniteLaw.uniform (F→Bool)).mass x.2 := by
  simp [originalQuantumLaw,scheduleLaw,FiniteLaw.uniform,Fintype.card_prod,Nat.cast_mul,mul_inv] <;> ring

/-- Actual uniform-schedule Bayes KL: its conditional Shannon term is retained. -/
theorem original_classical_KL (c : EvaporationClock (n+1)) (hc : c.val<n+1)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (misspecification ((originalClassicalLaw order).atClock c) (classicalHidden originalSchedules r)
      (fun h=>FiniteLaw.point (classicalHidden originalSchedules r (scheduleMicroNext h)))
      (kernel η hη hη1)).toReal=
    mismatchProbability ((originalClassicalLaw order).atClock c)
      (fun h=>FiniteLaw.point (classicalHidden originalSchedules r (scheduleMicroNext h)))
      (hawkNext ∘ classicalHidden originalSchedules r)*mismatchCost (r*(n+1)+1) η+
    (1-mismatchProbability ((originalClassicalLaw order).atClock c)
      (fun h=>FiniteLaw.point (classicalHidden originalSchedules r (scheduleMicroNext h)))
      (hawkNext ∘ classicalHidden originalSchedules r))*matchCost (r*(n+1)+1) η-
    conditionalEntropy ((originalClassicalLaw order).atClock c) (classicalHidden originalSchedules r)
      (fun h=>FiniteLaw.point (classicalHidden originalSchedules r (scheduleMicroNext h))) :=
  classical_hidden_KL originalSchedules (originalClassicalLaw order) c hc η hη hη1

theorem original_quantum_KL (c : EvaporationClock (n+1)) (hc : c.val<n+1)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (misspecification ((originalQuantumLaw order).atClock c) (quantumHidden originalSchedules r)
      (fun h=>FiniteLaw.point (quantumHidden originalSchedules r (scheduleMicroNext h)))
      (kernel η hη hη1)).toReal=
    mismatchProbability ((originalQuantumLaw order).atClock c)
      (fun h=>FiniteLaw.point (quantumHidden originalSchedules r (scheduleMicroNext h)))
      (hawkNext ∘ quantumHidden originalSchedules r)*mismatchCost (r*(n+1)+1) η+
    (1-mismatchProbability ((originalQuantumLaw order).atClock c)
      (fun h=>FiniteLaw.point (quantumHidden originalSchedules r (scheduleMicroNext h)))
      (hawkNext ∘ quantumHidden originalSchedules r))*matchCost (r*(n+1)+1) η-
    conditionalEntropy ((originalQuantumLaw order).atClock c) (quantumHidden originalSchedules r)
      (fun h=>FiniteLaw.point (quantumHidden originalSchedules r (scheduleMicroNext h))) :=
  quantum_hidden_KL originalSchedules (originalQuantumLaw order) c hc η hη hη1

theorem original_classical_last_KL (hr : 0<r) (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (misspecification ((originalClassicalLaw order).atClock (lastClock (n+1)))
      (classicalHidden originalSchedules r)
      (fun h=>FiniteLaw.point (classicalHidden originalSchedules r (scheduleMicroNext h)))
      (kernel η hη hη1)).toReal=Real.log ((r*(n+1)+1:ℕ)/η) :=
  classical_last_KL originalSchedules (originalClassicalLaw order) (by omega) hr η hη hη1

/-- Primary uniform normalizer schedules, with the actual original catalogue. -/
def uniformExampleLoss (j r : ℕ) (η : ℝ) (hη : 0<η) (hη1 : η<1) : ℝ≥0∞ :=
  misspecification ((originalClassicalLaw (exampleOrder j)).atClock (lastClock (j+1)))
    (classicalHidden (originalSchedules (order:=exampleOrder j)) r)
    (fun h=>FiniteLaw.point (classicalHidden (originalSchedules (order:=exampleOrder j)) r
      (scheduleMicroNext h))) (kernel η hη hη1)

theorem uniform_example_exact (j r : ℕ) (hr : 0<r)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (uniformExampleLoss j r η hη hη1).toReal=(exampleLoss j r η hη hη1).toReal := by
  rw [example_loss_exact j r hr η hη hη1]
  exact original_classical_last_KL (order:=exampleOrder j) hr η hη hη1

theorem original_grid_loss_diverges (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    Filter.Tendsto (fun j : ℕ=>(uniformExampleLoss 0 (j+1) η hη hη1).toReal)
      Filter.atTop Filter.atTop := by
  have he : (fun j : ℕ=>(uniformExampleLoss 0 (j+1) η hη hη1).toReal)=
      (fun j : ℕ=>(exampleLoss 0 (j+1) η hη hη1).toReal) :=
    funext (fun j=>uniform_example_exact 0 (j+1) (by omega) η hη hη1)
  rw [he]
  exact grid_loss_tends_infinity η hη hη1

theorem original_size_loss_diverges (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    Filter.Tendsto (fun j : ℕ=>(uniformExampleLoss j 1 η hη hη1).toReal)
      Filter.atTop Filter.atTop := by
  have he : (fun j : ℕ=>(uniformExampleLoss j 1 η hη hη1).toReal)=
      (fun j : ℕ=>(exampleLoss j 1 η hη hη1).toReal) :=
    funext (fun j=>uniform_example_exact j 1 (by omega) η hη hη1)
  rw [he]
  exact size_loss_tends_infinity η hη hη1

#print axioms original_classical_law_mass
#print axioms original_quantum_law_mass
#print axioms original_classical_KL
#print axioms original_quantum_KL
#print axioms original_classical_last_KL
#print axioms uniform_example_exact
#print axioms original_grid_loss_diverges
#print axioms original_size_loss_diverges
end SixBirdsBH.Prediction.GridMargins
