import SixBirdsBH.Replica.Gravitational.CenteredEditArcs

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


variable {s : Setup} {I U : Type*} {F G : U → I → RV} {K : U → I → I → ℂ}

variable {f g : U → Action}

def along (f : U → Action) (u : ℕ → U) : Action := fun d => f (u d) d
def AllTimes (s : Setup) (f : U → Action) : Prop := ∀ u, Covered s (along f u)

theorem AllTimes.fixed {a : Action} (h : Covered s a) : AllTimes (U:=U) s (fun _ => a) :=
  fun _ => h

theorem AllTimes.heat (s : Setup) {z : U → ℂ} (hz : ∀ t, ‖z t‖ ≤ L) :
    AllTimes s (fun t => heat (fun _ => z t)) :=
  fun u => ⟨_,heat_paid s (z:=fun d => z (u d)) (fun d => hz _)⟩

theorem AllTimes.add (hf : AllTimes s f) (hg : AllTimes s g) :
    AllTimes s (fun t => plus (f t) (g t)) := fun u => (hf u).plus (hg u)

theorem AllTimes.mul (hf : AllTimes s f) (hg : AllTimes s g) :
    AllTimes s (fun t => times (f t) (g t)) := fun u => (hf u).times (hg u)

theorem AllTimes.cap (hf : AllTimes s f) {b : U → ℝ} (hb : ∀ t, b t ∈ Icc 0 L) :
    AllTimes s (fun t => hh (f t) (fun _ => b t)) :=
  fun u => (hf u).hh (b:=fun d => b (u d)) (fun d => hb _)

theorem AllTimes.scalar (hf : AllTimes s f) {z : U → ℂ} (hz : ∀ t, ‖z t‖ ≤ L) :
    AllTimes s (fun t => scale (fun _ => z t) (f t)) :=
  fun u => (hf u).scale (z:=fun d => z (u d)) (fun d => hz _)

theorem AllTimes.two (s : Setup) (bey : BeyTheorem24)
    (κ : ℂ) {K' : ℝ} {z t : U → ℂ} {b : U → ℝ} (hz : ∀ u, ‖z u‖ ≤ M)
    (ht : ∀ u, ‖t u‖ ≤ K') (hb : ∀ u, b u ∈ Icc 0 L) :
    AllTimes s (fun u => two κ (fun _ => z u) (fun _ => t u) (fun _ => b u)) :=
  fun u => two_covered s bey κ (z:=fun d => z (u d)) (t:=fun d => t (u d))
    (b:=fun d => b (u d)) (fun _ => hz _) (fun _ => ht _) (fun _ => hb _)

#print axioms along
#print axioms AllTimes
#print axioms AllTimes.fixed
#print axioms AllTimes.heat
#print axioms AllTimes.add
#print axioms AllTimes.mul
#print axioms AllTimes.cap
#print axioms AllTimes.scalar
#print axioms AllTimes.two
end SixBirdsBH.Replica.Gravitational.CenteredEdit
