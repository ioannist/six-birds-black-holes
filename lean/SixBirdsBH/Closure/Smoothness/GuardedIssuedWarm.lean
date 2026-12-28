import SixBirdsBH.Closure.Smoothness.GuardedIssuedTape
import SixBirdsBH.Closure.Smoothness.GuardedRetimedBill
import SixBirdsBH.Closure.Smoothness.NormalProgrammeThermal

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
open Classical
variable {f cap a : ℕ} {Z V W Y : Type}
attribute [local instance] readSet readEq spentSet spentEq
open Contexts


open SixBirdsBH.Access.TerminalField

variable {E : J → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]

/-- Warm sectors are injected at the common entrance. I contains every
    non-console factor already prepared, including permanent references. -/
def injectCell (σ : Density I) (j : Cells E) : Density (I × Cells E) :=
  σ.tensor (basisState j)

def burn (p : Accuracy) (σ : Density I) (M : Instrument (I × Cells E) O C K) :=
  deliver M (Console.loaded (supply E p) (injectCell σ))

/-- The suffix acts physically on every sector, including an old missed
    pick or a bad finite register. There is no postselection or separate
    continuation oracle for a thermally excited device. -/
theorem one_suffix (hu : 0 < u) (hs : u ≤ 1) (hj : Fintype.card J ≤ N)
    (σ : Density I) (M : Instrument (I × Cells E) O C K) :
    halfDistance (burn (dial N hu hs) σ M)
      (deliver M (injectCell σ (fun _ => none)).matrix) ≤ u := by
  have ha := allocate N hu hs
  have hh := (Console.wrong (supply E (dial N hu hs)) (injectCell σ) M
    (fun _ => none)).trans (defects (E:=E) (dial N hu hs))
  simp only [dial,show 6*(share N u /6) = share N u by ring] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj :
    (Fintype.card J:ℝ) ≤ N) ha.1.le).trans ha.2.2)

theorem whole_price {r s : ℝ} (hu : 0 < u) (hs : u ≤ 1) (hj : Fintype.card J ≤ N)
    (σ : Density I) (M : Instrument (I × Cells E) O C K) {X W : CQ C O}
    (phys : physical X (burn (dial N hu hs) σ M) r)
    (clean : Executed.Program (dial N hu hs) (injectCell σ (fun _ => none)) M W n s)
    (bound : n ≤ N) (bill : r+s ≤ d) :
    halfDistance X W ≤ d + 2*u := by
  have ht := travel (Executed.compile clean)
  simp only [dial,show 6*(share N u /6) = share N u by ring] at ht
  have ha := allocate N hu hs
  have hb := (mul_le_mul_of_nonneg_right (by exact_mod_cast bound : (n:ℝ) ≤ N)
    ha.1.le).trans ha.2.2
  have hz := one_suffix hu hs hj σ M
  refine (triangle X (burn (dial N hu hs) σ M) W).trans
    ((add_le_add (physical_bound phys)
      ((triangle _ _ _).trans (add_le_add hz ht))).trans ?_)
  linarith

end Mail

#print axioms Mail.injectCell
#print axioms Mail.one_suffix
#print axioms Mail.whole_price
end SixBirdsBH.Closure.Smoothness.ProtectedReader
