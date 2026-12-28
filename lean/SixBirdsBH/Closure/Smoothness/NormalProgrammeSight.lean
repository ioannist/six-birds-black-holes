import SixBirdsBH.Closure.Smoothness.NormalProgrammeClock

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

open scoped ComplexOrder MatrixOrder
local instance stageStar : CStarAlgebra (CMatrix O O) := {}

def Coeff (X : ℕ → CQ C O) (Y : CQ C O) :=
  ∀ c i j, Tendsto (fun n => X n c i j) atTop (𝓝 (Y c i j))

theorem vanish (X Y : ℕ → CQ C O) (Z : CQ C O) (hx : Coeff X Z) (hy : Coeff Y Z) :
    Tendsto (fun n => halfDistance (X n) (Y n)) atTop (𝓝 0) := by
  have hc : Continuous (traceNorm : CMatrix O O → ℝ) :=
    Complex.continuous_re.comp CFC.continuous_abs.matrix_trace
  have hh (c : C) : Tendsto (fun n => traceNorm (X n c - Y n c)) atTop (𝓝 0) := by
    have hu : Tendsto (fun n => X n c) atTop (𝓝 (Z c)) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hx c i j
    have hv : Tendsto (fun n => Y n c) atTop (𝓝 (Z c)) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hy c i j
    have hh := hc.continuousAt.tendsto.comp (hu.sub hv)
    simpa [Function.comp_def,traceNorm] using hh
  have ht := (tendsto_finset_sum Finset.univ fun c _ => hh c).const_mul ((1:ℝ)/2)
  simpa [halfDistance] using ht

theorem pad {X Y : CQ C O} {p : Accuracy} (h : Route p n X Y) (hn : n ≤ N) :
    Route p N X Y := by
  induction hn with
  | refl => exact h
  | step _ ih => exact Route.pad ih

/-- Only the individual field coefficients of the installed
experiments are needed in the continuum identification. -/
theorem normal {X Y : CQ C O} {X' Y' : ℕ → CQ C O}
    (h : ∀ i, Route (tune N) n (X' i) (Y' i)) (hn : n ≤ N)
    (hx : Coeff X' X) (hy : Coeff Y' Y) : Runs N X Y :=
  ⟨X',Y',fun i => pad (h i) hn,vanish _ _ X (fun _ _ _ => tendsto_const_nhds) hx,
    vanish _ _ Y hy (fun _ _ _ => tendsto_const_nhds)⟩

#print axioms vanish
#print axioms pad
#print axioms normal
end SixBirdsBH.Closure.Smoothness.NormalProgramme
