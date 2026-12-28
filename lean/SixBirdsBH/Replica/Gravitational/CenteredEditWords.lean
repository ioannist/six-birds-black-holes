import SixBirdsBH.Replica.Gravitational.CenteredEditQuotient
import SixBirdsBH.Replica.Gravitational.CenteredEditMoment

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


variable {s : Setup}

def unit : Action := fun _ _ _ => 1
def scale (z : ℕ → ℂ) (f : Action) : Action := fun d E B => z d • f d E B
def selected (q : ℝ) : Action := fun _ _ B => selectedBohrCoupling q B

theorem unit_covered (s : Setup) : Covered s unit := by
  have he : unit = multiplier (fun _ _ => (1:ℂ)) := by
    funext d E B
    simp [unit,multiplier,diagOf]
  rw [he]
  exact ⟨_,scalar_paid s (z:=fun _ => 1) (fun _ => le_rfl)⟩

theorem Covered.scale {z : ℕ → ℂ} {f : Action} (hf : Covered s f)
    (hz : ∀ d, ‖z d‖ ≤ M) : Covered s (scale z f) := by
  have he : CenteredEdit.scale z f = CenteredEdit.times (multiplier (fun d _ => z d)) f := by
    funext d E B
    simp [CenteredEdit.scale,CenteredEdit.times,multiplier,diagOf,←smul_one_eq_diagonal]
  rw [he]
  exact Covered.times ⟨_,scalar_paid s hz⟩ hf

theorem selected_covered (s : Setup) (bey : BeyTheorem24) (q : ℝ) :
    Covered s (selected q) :=
  Covered.scale (f:=primary) (z:=fun _ => (selectedBohrCouplingScale q:ℂ))
    ⟨_,primary_paid s bey⟩ (fun _ => le_rfl)

def polynomial (q : ℝ) (w : List Bool) : Action := fun _ E B =>
  bohrEvalWord (diagonal fun i => (E i:ℂ)) (selectedBohrCoupling q B) w

theorem polynomial_covered (s : Setup) (bey : BeyTheorem24) (q : ℝ) (w : List Bool) :
    Covered s (polynomial q w) := by
  induction w with
  | nil => exact unit_covered s
  | cons a w ih =>
    cases a
    · exact (energy_covered s).times ih
    · exact (selected_covered s bey q).times ih

theorem polynomial_eq (s : Setup) (v : Edited.Side) (d : ℕ) (u : World) (w : List Bool) :
    value s (polynomial (canonicalHeatQ s.l) w) v d u =
      bohrTraceWord (Edited.level s v d u) (Edited.link s v d u) w := rfl

#print axioms unit
#print axioms scale
#print axioms selected
#print axioms unit_covered
#print axioms Covered.scale
#print axioms selected_covered
#print axioms polynomial
#print axioms polynomial_covered
#print axioms polynomial_eq
end SixBirdsBH.Replica.Gravitational.CenteredEdit
