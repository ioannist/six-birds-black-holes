import SixBirdsBH.Replica.Gravitational.CenteredEditWords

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


/-- Times are allowed to vary with size on the whole compact set.
The last arc has no following primary. -/
def arcs (u : ℕ → ℂ) : List (ℕ → ℂ) → Action
  | [] => heat u
  | z :: zs => times (times (heat z) primary) (arcs u zs)

theorem arcs_covered (s : Setup) (bey : BeyTheorem24)
    {u : ℕ → ℂ} (hu : ∀ d, ‖u d‖ ≤ L)
    {zs : List (ℕ → ℂ)} (hz : ∀ z ∈ zs, ∀ d, ‖z d‖ ≤ L) :
    Covered s (arcs u zs) := by
  induction zs with
  | nil => exact ⟨_,heat_paid s hu⟩
  | cons z zs ih =>
    have h : Covered s (heat z) := ⟨_,heat_paid s (hz z (.head _))⟩
    exact (h.times ⟨_,primary_paid s bey⟩).times (ih fun t ht => hz t (.tail _ ht))

def caps (f : Action) : List (ℕ → ℝ) → Action
  | [] => f
  | b :: bs => hh (caps f bs) b

theorem caps_covered {s : Setup} {f : Action} (hf : Covered s f)
    {bs : List (ℕ → ℝ)} (hb : ∀ b ∈ bs, ∀ d, b d ∈ Icc 0 L) :
    Covered s (caps f bs) := by
  induction bs with
  | nil => exact hf
  | cons b bs ih =>
    exact (ih fun t ht => hb t (.tail _ ht)).hh (hb b (.head _))

/-- The selected two-primary readout. The clock, boundary and
regulator scales multiply the numerator before the exact cap. -/
def two (κ : ℂ) (z t : ℕ → ℂ) (b : ℕ → ℝ) :=
  hh (scale (fun _ => κ) (times (times (heat z) primary) (times (heat t) primary))) b

theorem two_covered (s : Setup) (bey : BeyTheorem24) (κ : ℂ)
    {z t : ℕ → ℂ} {b : ℕ → ℝ} (hz : ∀ d, ‖z d‖ ≤ M)
    (ht : ∀ d, ‖t d‖ ≤ K) (hb : ∀ d, b d ∈ Icc 0 L) :
    Covered s (two κ z t b) := by
  have hp : Covered s primary := ⟨_, primary_paid s bey⟩
  have h : Covered s (heat z) := ⟨_,heat_paid s hz⟩
  have j : Covered s (heat t) := ⟨_,heat_paid s ht⟩
  exact (((h.times hp).times (j.times hp)).scale (z:=fun _ => κ) (fun _ => le_rfl)).hh hb

theorem two_eval (κ : ℂ) (z t : ℕ → ℂ) (b : ℕ → ℝ) (E : ListOf D) (B : Coupling D) :
    (two κ z t b D E B).trace =
      κ*((diagOf (flow (z D)) E * B)*(diagOf (flow (t D)) E * B)).trace /
        (partition (b D) E:ℂ) := by
  rw [two,quotient,scale,trace_smul]
  rfl

#print axioms arcs
#print axioms arcs_covered
#print axioms caps
#print axioms caps_covered
#print axioms two
#print axioms two_covered
#print axioms two_eval
end SixBirdsBH.Replica.Gravitational.CenteredEdit
