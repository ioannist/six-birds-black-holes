import SixBirdsBH.Closure.Smoothness.NormalProgrammeMeasured
import SixBirdsBH.Closure.Smoothness.NormalProgrammeScript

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

variable [NormedAddCommGroup V] [InnerProductSpace ℂ V]

namespace NormalProgrammeWord

def lateCost (slots : ℕ) := 423 + slots * 141

def cap (padding slots : ℕ) := 9069 + slots * 141 + padding

theorem cover (padding slots : ℕ) :
    let N := cap padding slots
    196 ≤ N ∧ 9069 ≤ N ∧ 141 ≤ N ∧ 282 ≤ N ∧ lateCost slots ≤ N ∧ padding ≤ N ∧
    N * (6 * (tune N).b) ≤ allowance := by
  intro N
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (unfold N cap; first | omega | (unfold lateCost; omega))
  simp only [tune,JointWordErrors.dial,show 6*(share N allowance / 6) = share N allowance by ring]
  exact (allocate N (by norm_num [allowance] : 0 < allowance)
      (by norm_num [allowance])).2.2

/-- The measured terminal is the full historical instrument. The
first affirmative event retains both old success flags, the actual
six receipts and the true response of the processor. Its inclusion
in the checked, physically available affirmative event holds also
with arbitrary errors in the new copies.

The charged traces are expanded in check_normal_readout_execution.
The numbers are calculated ahead of the common pulse precision. -/
theorem executed (pad : ℕ)
    (ρ σ : Density (Port R)) (a : Resource U V ρ)
    (h : Change (cap pad (Fintype.card F)) 196 σ ρ)
    (M : Instrument (Port R) (Port R) Executed.FullRecord K)
    (k : Sequence (cap pad (Fintype.card F)) 9069 (blocks (Executed.group Executed.counted M) σ)
        (appendIdeal (blocks (test R) σ)))
    (D : Density Qubit) (B : Density Flags)
    (hd : Change (cap pad (Fintype.card F)) 141 D (outer (ports σ)).marginalRight)
    (hb : Change (cap pad (Fintype.card F)) 282 B (outer (ports σ)))
    (x : F → Qubit) (Y : Density (Data F (Port R))) (c : Capture hz H L σ x Y)
    (Z : Density (Last F)) (hl : Change (cap pad (Fintype.card F)) (lateCost (Fintype.card F)) Z (Y.reindex mark).marginalRight) :
    7/10 < bellOverlap (ports σ).marginalRight ∧
    1199/1620 - 4/250 < mass (yes true) (blocks (Executed.group Executed.counted M) σ) ∧
    7/10 < mass (yes true) (blocks (Executed.group Executed.counted M) σ) ∧
    7/10 < mass (yes true) (blocks (Executed.group Prod.snd M) σ) ∧
    (2:ℝ)/3 - 1/128 < purity D ∧ (2:ℝ)/3 - 1/128 < purity B ∧
    (2:ℝ)/3 - 1/128 < purity B.marginalRight ∧
    (2:ℝ)/3 - 1/128 < purity (B.reindex (Equiv.prodComm _ _)).marginalRight ∧
    purity Z < 61/128 ∧ purity Z < purity B := by
  obtain ⟨hs,hk,hu,hv,hw,_⟩ := cover pad (Fintype.card F)
  obtain ⟨ha,hp,hq⟩ := readings hz ρ σ a (on_cut h hs)
    (Executed.group Executed.counted M) (limit_cost k hk)
    D B (on_cut hd hu) (on_cut hb hv) x Y c Z (on_cut hl hw)
  exact ⟨ha,(hp true).1,(hp true).2,
         lt_of_lt_of_le (hp true).2 (Executed.inclusion M σ),hq⟩
end NormalProgrammeWord

#print axioms NormalProgrammeWord.cover
#print axioms NormalProgrammeWord.executed
end SixBirdsBH.Closure.Smoothness.NormalProgramme
