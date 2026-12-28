import SixBirdsBH.Closure.Smoothness.GuardedTravel

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.ProtectedReader
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords WholeRadiationChart
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open Filter
open scoped Topology
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 1650000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {u d δ : ℝ}
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

open NormalProgramme NormalProgramme.Console
open SixBirdsBH.Decoding PhysicalProcessor SpectralContact

namespace Mail

open SixBirdsBH.Closure TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
attribute [local instance] Classical.propDecidable
variable {f cap a : ℕ} {Z V W Y : Type}
attribute [local instance] readSet readEq spentSet spentEq
open Contexts SixBirdsBH.Access.TerminalField

/-- The transported label lives in F along with every reference.
Only the independent orbital/guide coordinates can evolve in J. -/
theorem marginal (X : CMatrix (F × J) (F × J)) (U : CMatrix J J) (h : Uᴴ * U = 1) :
    let V := (1 : CMatrix F F) ⊗ₖ U
    partialTraceSpec (V * X * Vᴴ) = partialTraceSpec X := by
  intro V
  ext i j
  have he (Y : CMatrix (F × J) (F × J)) :
      ((Matrix.single j i (1:ℂ) ⊗ₖ (1 : CMatrix J J)) * Y).trace =
        partialTraceSpec Y i j := by
    simp [partialTraceSpec,Matrix.trace,Matrix.mul_apply,Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type,Matrix.single_apply,Matrix.one_apply,ite_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · simp
  exact (he _).symm.trans ((Powered.disconnected X (Matrix.single j i 1) U h).trans (he X))

/-- The full nominal comparison after a degenerate guide, with
arbitrary quantum correlation of the guide and the rest. -/
theorem withFlight (c : Legal) {h : ℕ} (hp : (capWord c).q ≤ h)
    (old : Option (Fin (capWord c).q))
    (X : CMatrix ((F × Tape c.2.val) × J) ((F × Tape c.2.val) × J))
    (U : CMatrix J J) (hu : Uᴴ * U = 1) :
    let V := (1 : CMatrix (F × Tape c.2.val) (F × Tape c.2.val)) ⊗ₖ U
    let B := duplicate F (transmit c hp old)
    receiving (project c hp old) (B * partialTraceSpec (V * X * Vᴴ) * Bᴴ) =
      localView (capWord c).label (partialTraceSpec X) := by
  intro V B
  rw [show partialTraceSpec (V * X * Vᴴ) = partialTraceSpec X from marginal X U hu]
  exact delivered _ _ _ _

/-- 116 rotations and three independent target preparations per
position. One n includes all other commands in the same suffix.
Identity on the degenerate labels contributes zero to this bill. -/
def recordsPrice (z : ℕ) := (116+3)*z

theorem charges (hu : 0 < u) (hs : u ≤ 1) (z other : ℕ)
    (ht : z ≤ 15+23) (hn : other + recordsPrice z ≤ 12000)
    (hN : pulseCount 1 1 budget + 12000 ≤ N) :
    let p := dial N hu hs
    recordsPrice z ≤ 4522 ∧
    0 < CalibratedPulses.flip p.b ∧ CalibratedPulses.flip p.b < 1/2 ∧
    ((other:ℝ) + (recordsPrice z:ℝ)) * (6*p.b) + 0 ≤ u := by
  intro p
  have hf := thermal p.pos p.cap
  refine ⟨by unfold recordsPrice; omega,hf.1,hf.2.1,?_⟩
  have h : (other:ℝ) + (recordsPrice z:ℝ) ≤ N := by
    exact_mod_cast (show other + recordsPrice z ≤ N by omega)
  rw [add_zero,show 6*p.b = share N u by change 6*(share N u/6) = _; ring]
  exact (mul_le_mul_of_nonneg_right h (allocate N hu hs).1.le).trans (allocate N hu hs).2.2

end Mail

#print axioms Mail.marginal
#print axioms Mail.withFlight
#print axioms Mail.charges
end SixBirdsBH.Closure.Smoothness.ProtectedReader
