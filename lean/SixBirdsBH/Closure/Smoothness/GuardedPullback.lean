import SixBirdsBH.Closure.Smoothness.ExecutedFaces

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

open SixBirdsBH.Access.TerminalField
open scoped ComplexOrder MatrixOrder
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Pull a pointer and a matrix unit all the way to the common
input. G includes *both* reference algebras and every eligible
physical pointer. No state-equality test occurs in the data. -/
structure Guard (C J A : Type) [CStarAlgebra A] [PartialOrder A] where
  ω : A →ₚ[ℂ] ℂ
  here : C → J → J → A
  bright : List (A →ₗ[ℂ] A)
  quiet : List (A →ₗ[ℂ] A)
  G : ℕ → Set A
  member : ∀ c i j, here c i j ∈ G 0
  timing : bright.length = quiet.length
  step : ∀ (i : ℕ) (ha : i < bright.length) (hb : i < quiet.length) (X : A), X ∈ G i →
    bright[i] X = quiet[i] X ∧ quiet[i] X ∈ G (i+1)

namespace Guard
variable {D S : Type} (g : Guard D S A)

def entry (p : List (A →ₗ[ℂ] A)) (c : D) (i j : S) :=
  g.ω (chronPullback p (g.here c j i))

/-- The basis can be a full countable Fock basis. -/
theorem equal : g.entry g.bright = g.entry g.quiet := by
  funext c i j
  exact (terminal_guarded_pullback_invariance.{0,0} g.ω _ _ g.G g.timing g.step).2.1 _
    (g.member c j i)

theorem compress (w : O → S) (c : D) :
    (fun i j => g.entry g.bright c (w i) (w j)) =
      (fun i j => g.entry g.quiet c (w i) (w j)) := by rw [g.equal]

end Guard

#print axioms Guard.equal
#print axioms Guard.compress
end SixBirdsBH.Closure.Smoothness.ProtectedReader
