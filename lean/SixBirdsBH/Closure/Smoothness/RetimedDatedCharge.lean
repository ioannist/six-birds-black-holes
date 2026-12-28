import SixBirdsBH.Closure.Smoothness.RetimedNamedSource

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsQGGR SixBirdsBH.Evaporation WholeRadiationChart
open TaggedRadiationContact OccupiedContact
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 1500
variable {R I J : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
variable {D S : Type}
namespace Live

open NormalProgramme Powered
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords FilteredPortSource MatchedPortReadouts
  InstalledReadouts
open SpectralContact HeldDiary
open scoped Matrix.Norms.L2Operator

/-- One command in a pre-installed finite menu. Its actual
normalized proper-time gain includes the fixed overlap and width.
Dimensions may depend on the command. -/
structure Stroke where
  cell : Type
  finite : Fintype cell
  decidable : DecidableEq cell
  H : Square cell
  hermitian : H.IsHermitian
  gain : C(unitInterval, ℝ)
  phase : unitInterval → ℝ

attribute [local instance] Stroke.finite Stroke.decidable

variable {K : Type} [Fintype K]

def stockMass (a : K → Stroke) (w : ℝ) :=
  1+|w|+∑ k, ‖(a k).gain‖*‖(a k).H‖

namespace Stroke

def turn (a : Stroke) (q : unitInterval) :=
  SpectralContact.run a.H 0 (a.phase q)

def debit (a : Stroke) (q : unitInterval) (p : ℝ) (ρ : Density (R × a.cell)) :=
  Powered.fuel a.H (actuator ρ).matrix p (a.gain q)

def total (a : Stroke) (q : unitInterval) (p : ℝ) (ρ : Density (R × a.cell)) :=
  a.debit q p ρ + a.gain q * (eval (afterUnit ρ.matrix (a.turn q))
    ((1 : Square R) ⊗ₖ a.H)).re

theorem on_row (a : K → Stroke) (w : ℝ) (k : K) (q : unitInterval)
    (ρ : Density (R × (a k).cell)) (X : D → Square R) :
    let p := stockMass a w
    let r := a k
    (record (afterUnit ρ.matrix (r.turn q)) (other r.cell ∘ X)).read =
      (record ρ.matrix (other r.cell ∘ X)).read ∧
    |w| < (a k).debit q p ρ ∧ (a k).total q p ρ = p := by
  intro p r
  let U := (a k).turn q
  let A := (a k).H
  have hc : Commute A U := by
    unfold U turn SpectralContact.run
    rw [Complex.ofReal_zero,zero_smul,zero_add]
    exact ((Commute.refl A).smul_right _).exp_right
  have hu : Uᴴ*U = 1 :=
    (SpectralContact.unitary (a k).hermitian 0 ((a k).phase q)).1
  refine ⟨detach_both _ _ hu X,?_,?_⟩
  · have hh := Finset.single_le_sum (f:=fun i => ‖(a i).gain‖ * ‖(a i).H‖)
      (fun i _ => mul_nonneg (norm_nonneg (a i).gain) (norm_nonneg (a i).H)) (Finset.mem_univ k)
    have hg : |(a k).gain q| ≤ ‖(a k).gain‖ := by
      simpa only [Real.norm_eq_abs] using (a k).gain.norm_coe_le_norm q
    have ha := mul_le_mul hg (Powered.expectation (actuator ρ) (a k).H)
      (abs_nonneg _) (norm_nonneg _)
    rw [← abs_mul] at ha
    unfold debit fuel p stockMass
    linarith [(abs_le.mp ha).2]
  · change Powered.fuel A (actuator ρ).matrix p ((a k).gain q) +
      (a k).gain q * (eval (afterUnit ρ.matrix U) ((1 : Square R) ⊗ₖ A)).re = p
    rw [detach_held _ _ hu _ _ hc,drive_entry]
    exact sub_add_cancel _ _

end Stroke
end Live
end Source

#print axioms Source.Live.stockMass
#print axioms Source.Live.Stroke.turn
#print axioms Source.Live.Stroke.debit
#print axioms Source.Live.Stroke.total
#print axioms Source.Live.Stroke.on_row
end SixBirdsBH.Closure.Smoothness.NarrowStation
