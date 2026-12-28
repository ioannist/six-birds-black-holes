import SixBirdsBH.Replica.Gravitational.CenteredEditSchedules

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.CenteredEdit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}

open MarkedLimit
variable {P Q G U V : ℝ} {X Y Z : Coupling D}


variable {s : Setup} {U : Type*}

/-- The syntax is independent of every covariance, limit and ensemble.
Energies and primaries are the insertions of the one before-input draw. -/
inductive Readout (U : Type*) where
  | energy
  | primary
  | coeff (z : U → ℂ) (bound : ∃ L, ∀ t, ‖z t‖ ≤ L)
  | evolution (z : U → ℂ) (bound : ∃ L, ∀ t, ‖z t‖ ≤ L)
  | add (f g : Readout U)
  | mul (f g : Readout U)
  | average (f : Readout U)
  | hh (f : Readout U) (b : U → ℝ) (bound : ∃ L, ∀ t, b t ∈ Icc 0 L)

def render : Readout U → U → Action
  | .energy, _ => multiplier (fun _ => Complex.ofReal)
  | .primary, _ => primary
  | .coeff z _, t => scale (fun _ => z t) unit
  | .evolution z _, t => heat (fun _ => z t)
  | .add f g, t => plus (render f t) (render g t)
  | .mul f g, t => times (render f t) (render g t)
  | .average f, t => average (render f t)
  | .hh f b _, t => hh (render f t) (fun _ => b t)

theorem realize (s : Setup) (bey : BeyTheorem24) (r : Readout U) :
    AllTimes s (render r) := by
  induction r with
  | energy => exact AllTimes.fixed (energy_covered s)
  | primary => exact AllTimes.fixed ⟨_,primary_paid s bey⟩
  | coeff z hb =>
    obtain ⟨L,hL⟩ := hb
    exact (AllTimes.fixed (U:=U) (unit_covered s)).scalar hL
  | evolution z hb =>
    obtain ⟨L,hL⟩ := hb
    exact AllTimes.heat s hL
  | add _ _ h j => exact h.add j
  | mul _ _ h j => exact h.mul j
  | average _ h => exact fun u => (h u).average
  | hh _ b hb h =>
    obtain ⟨L,hL⟩ := hb
    exact h.cap hL

theorem at_time (s : Setup) (bey : BeyTheorem24) (r : Readout U) (t : U) :
    Covered s (render r t) :=
  realize s bey r (fun _ => t)

#print axioms Readout
#print axioms render
#print axioms realize
#print axioms at_time
end SixBirdsBH.Replica.Gravitational.CenteredEdit
