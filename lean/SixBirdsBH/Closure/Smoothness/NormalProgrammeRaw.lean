import SixBirdsBH.Closure.Smoothness.NormalProgrammeMark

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

def cutResult (μ : Tests Unit G →ₗ[ℂ] ℂ)
    (f r : ProtectedSlots.Word F) (n : ℕ) :=
  OccupiedRecordReturn.read (actual f r (cut hz μ n))

/-- The measured *full* stopped state is present at the inlet,
with the original diary, reference and fixed formation word. -/
structure Capture (H L : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (σ : Density (Port R)) (x : F → Qubit) (Y : Density (Data F (Port R))) where
  μ : Tests Unit G →ₗ[ℂ] ℂ
  u : ℕ → Tests Unit G → ℝ
  start : u 0 = HeldDiary.source (z ∘ forget 0 ∘ inlet 0)
    (bellInput (formation σ x).matrix)
  stop : u (banks F) = fun a => (μ a).re
  operations : ∀ i < banks F, HeldDiary.Passage H L (HeldDiary.budget (banks F)) (u (i+1)) (u i)
  f : ProtectedSlots.Word F
  r : ProtectedSlots.Word F
  normal : ∀ i j, Tendsto (fun n => cutResult hz μ f r n i j) atTop (𝓝 (Y.matrix i j))

def captureCost (F : Type) [Fintype F] :=
  2 * (banks F * (8 * HeldDiary.budget (banks F)))

theorem before_limit (σ : Density (Port R)) (x : F → Qubit)
    (Y : Density (Data F (Port R))) (c : Capture hz H L σ x Y) (n : ℕ) :
    traceNorm (cutResult hz c.μ c.f c.r n -
      bellInput (formation σ x).matrix) ≤ captureCost F := by
  let X := bellInput (formation σ x).matrix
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

#print axioms before_limit
end SixBirdsBH.Closure.Smoothness.NormalProgramme
