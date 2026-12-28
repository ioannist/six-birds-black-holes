import SixBirdsBH.Closure.Smoothness.NormalProgrammeLate
import SixBirdsBH.Closure.Smoothness.NormalProgrammeEarly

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

open AppendedHandler
variable {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Joint receipt with the same σ in the measured and bare arms.
The delivered handler, original data prefix, full block, actual
formation and actual diary cut may all have their own measured
errors, on one fixed padded clock. -/
theorem readings (ρ σ : Density (Port R)) (a : Resource U V ρ)
    (h : Carries N σ ρ)
    (M : Instrument (Port R) (Port R) Delivered K)
    (k : Runs N (blocks M σ) (appendIdeal (blocks (test R) σ)))
    (D : Density Qubit) (B : Density Flags)
    (hd : Carries N D (outer (ports σ)).marginalRight)
    (hb : Carries N B (outer (ports σ)))
    (x : F → Qubit) (Y : Density (Data F (Port R))) (c : Capture hz H L σ x Y)
    (Z : Density (Last F)) (hl : Carries N Z (Y.reindex mark).marginalRight) :
    7/10 < bellOverlap (ports σ).marginalRight ∧
    (∀ b, 1199/1620 - 4/250 < mass (AppendedHandler.yes b) (blocks M σ) ∧
      7/10 < mass (AppendedHandler.yes b) (blocks M σ)) ∧
    (2:ℝ)/3 - 1/128 < purity D ∧ (2:ℝ)/3 - 1/128 < purity B ∧
    (2:ℝ)/3 - 1/128 < purity B.marginalRight ∧
    (2:ℝ)/3 - 1/128 < purity (B.reindex (Equiv.prodComm _ _)).marginalRight ∧
    purity Z < 61/128 ∧ purity Z < purity B := by
  obtain ⟨hlap,hm⟩ := signal a h M k
  have ht := (stopped a h).2.1
  obtain ⟨_,_,hd',hb',hs,hf⟩ := early σ ht D B hd hb
  have hZ := (later hz σ x ht Y c Z hl).2
  exact ⟨hlap,fun b => (hm b).2.2.2,hd',hb',hs,hf,hZ,by linarith⟩

#print axioms readings
end SixBirdsBH.Closure.Smoothness.NormalProgramme
