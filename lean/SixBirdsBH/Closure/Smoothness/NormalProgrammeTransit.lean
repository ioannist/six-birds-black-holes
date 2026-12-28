import SixBirdsBH.Closure.Smoothness.NormalProgrammeInventory

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalProgramme
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1520000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords FilteredPortSource MatchedPortReadouts
  InstalledReadouts
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

open OrderedBareHistory HeldDiary OccupiedRecordReturn ProtectedSlots
open NormalRecordExtension NormalRecordRestriction
variable {G H L : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
variable {z : Full F (Port R) → G} (hz : Orthonormal ℂ z)
open scoped ComplexOrder MatrixOrder CStarAlgebra
variable {A : Type} [CStarAlgebra A] [PartialOrder A]
    {ν ω : A →ₚ[ℂ] ℂ}
namespace Guarded

/-- The true channel comparison on arbitrary joint input. The rows
are taken on its full purification with universal physical gains.
Neither a diagonal input nor an initial product basis is required. -/
structure Transit (H L : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (X Y : Density (Data F (Port R))) where
  μ : Tests Unit G →ₗ[ℂ] ℂ
  u : ℕ → Tests Unit G → ℝ
  start : u 0 = HeldDiary.source (z ∘ forget 0 ∘ inlet 0)
    X.matrix
  stop : u (banks F) = fun a => (μ a).re
  operations : ∀ i < banks F, HeldDiary.Passage H L (HeldDiary.budget (banks F)) (u (i+1)) (u i)
  f : ProtectedSlots.Word F
  r : ProtectedSlots.Word F
  normal : ∀ i j, Tendsto (fun n => cutResult hz μ f r n i j) atTop (𝓝 (Y.matrix i j))


theorem all_blocks (X₀ Y : Density (Data F (Port R))) (c : Transit hz H L X₀ Y) (n : ℕ) :
    traceNorm (cutResult hz c.μ c.f c.r n - X₀.matrix) ≤ captureCost F := by
  let X := X₀.matrix
  let W := ProtectedRecovery.lift (Qubit × Port R) (occupy (F:=F) (n:=n))
  have hp := serial (budget_pos _) (small _) c.u c.operations
  rw [c.start,c.stop] at hp
  have hh := compression_price (hz.comp _ (HeldDiary.inject n)) _ (code_fixed n) _ c.μ hp
  have ht : OccupiedRecordReturn.read (send c.f c.r (W*X*Wᴴ)) = X := by
    rw [ideal c.f c.r,logical]
  let Z := cut hz c.μ n
  have he := (ignore_waste (send c.f c.r Z) (send c.f c.r (W*X*Wᴴ))).trans
    ((OccupiedRecordReturn.same c.f c.r Z _).le.trans hh)
  rw [ht] at he
  rw [cutResult,HeldDiary.equal]
  exact he

theorem transport (X Y : Density (Data F (Port R))) (c : Transit hz H L X Y) :
    traceNorm (Y.matrix - X.matrix) ≤ captureCost F :=
  weak_return _ _ _ c.normal (all_blocks hz X Y c)

theorem through (X Y Y' : Density (Data F (Port R))) (c : Transit hz H L X Y)
    (π : CMatrix (Data F (Port R)) (Data F (Port R)) →⋆ₐ[ℂ] A)
    (hy : ∀ T, (ν (π T)).re = (T*Y.matrix).trace.re)
    (hy' : ∀ T, (ω (π T)).re = (T*Y'.matrix).trace.re)
    (g : Guard H (budget (banks F)) ν ω) :
    traceNorm (Y'.matrix-X.matrix) ≤ budget (banks F) + captureCost F :=
  (three _ _ _ (whole π Y Y' hy hy' g (budget_pos _)) (transport hz X Y c))

end Guarded

#print axioms Guarded.all_blocks
#print axioms Guarded.transport
#print axioms Guarded.through
end SixBirdsBH.Closure.Smoothness.NormalProgramme
