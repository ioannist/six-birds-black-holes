import SixBirdsBH.Replica.Gravitational.CenteredEditMarginal
import SixBirdsBH.Replica.Gravitational.CenteredEditLeading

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


variable {s : Setup} {I : Type*} {f : I → Action}

def joint (s : Setup) (f : I → Action) (v : Edited.Side) :=
  signs (fun i => value s (f i) v)

def old (s : Setup) (f : I → Action) (i : I × Bool) (d : ℕ) (w : Sample) :=
  if i.2 then star (original s (f i.1) d w) else original s (f i.1) d w

theorem old_eq (s : Setup) (f : I → Action) (i : I × Bool) (d : ℕ) (w : World) :
    joint s f .base i d w = old s f i d w.1 := by
  rcases i with ⟨i,_|_⟩ <;> rfl

theorem old_cov (s : Setup) (f : I → Action) (i j : I × Bool) (d : ℕ) :
    cov s (joint s f .base i) (joint s f .base j) d =
      exactCenteredCovC (s.μ d) (old s f i d) (old s f j d) := by
  unfold cov exactCenteredCovC
  simp only [old_eq,pullback]
  exact pullback s d (fun w => center (s.μ d) (old s f i d) w *
    star (center (s.μ d) (old s f j d) w))

theorem sign_link (h : ∀ i, Covered s (f i)) (bey : BeyTheorem24)
    (p : Bool) (i : I × Bool) : Link s (joint s f .base i) (joint s f (side p) i) :=
  with_signs (fun i => (h i).link bey p) i

/-- All placements and their adjoints, both directions, for every
subsequence, with no supplied expectation, bias or variance bounds. -/
theorem preserve (h : ∀ i, Covered s (f i)) (bey : BeyTheorem24)
    (p : Bool) (K : I × Bool → I × Bool → ℂ) (hn : Tendsto n atTop atTop)
    (hd : ∀ j, 2 ≤ n j) :
    (∀ i j, Tendsto (fun u =>
      exactCenteredCovC (s.μ (n u)) (old s f i (n u)) (old s f j (n u))) atTop (𝓝 (K i j))) ↔
      Fingerprint s (joint s f (side p)) n K := by
  rw [← fingerprint_iff (sign_link h bey p) hn hd]
  simp only [Fingerprint,old_cov]

#print axioms joint
#print axioms old
#print axioms old_eq
#print axioms old_cov
#print axioms sign_link
#print axioms preserve
end SixBirdsBH.Replica.Gravitational.CenteredEdit
