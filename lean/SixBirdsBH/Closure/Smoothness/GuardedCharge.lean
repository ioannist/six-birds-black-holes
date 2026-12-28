import SixBirdsBH.Closure.Smoothness.GuardedCut
import SixBirdsBH.Closure.Smoothness.NormalProgrammeJointInput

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
open SixBirdsBH.Closure SixBirdsBH.Decoding TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
attribute [local instance] Classical.propDecidable
variable {f : ℕ} {L : Fin (f+5+1) → Type}
    [∀ t, Fintype (L t)] {cap : ℕ} {lim : Limits}

attribute [local instance] readSet readEq spentSet spentEq
variable (g : ∀ t, L t → inside f) (c : Contexts.Context (schedule f) cap (menu L) lim)
  {E : Fin (need c) → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
  {D : Cells E → Type} [∀ j, Fintype (D j)]
  (B : ∀ j, Instrument (Inlet f R) (Inlet f R) (Records g c) (D j)) (X : Density (Inlet f R))


def loaded (p : Accuracy) : CQ (Records g c) (Inlet f R) := by
  classical
  exact sectors (supply E p) (fun _ => none) (nativeLaw g c R) B X

def original (t n : ℕ) := screen t n (deliver (nativeLaw g c R) X.matrix)

theorem load_price (p : Accuracy) :
    halfDistance (loaded g c B X p) (deliver (nativeLaw g c R) X.matrix) ≤
      (need c:ℝ)*(6*p.b) := by
  classical
  have he := defects (E:=E) p
  rw [Fintype.card_fin] at he
  exact (driven _ _ _ _ _).trans he

theorem paid {t : ℕ} (hu : 0 < u) (hs : u ≤ 1) (hN : pulseCount cap f lim ≤ N)
    (Y : CQ (Records g c) (Image f t R n))
    (h : Executed.Working (dial N hu hs) N d Y
      (screen t n (loaded g c B X (dial N hu hs)))) :
    halfDistance Y (original g c X t n) ≤ d + 2*u := by
  have ht := record_bound (Executed.compiled h)
  have he := load_price g c B X (dial N hu hs)
  have hc : need c ≤ N :=
    (uniform c (A:=E) (fun _ => X) (nativeLaw g c R)).1.trans hN
  have hw := (read_price t n _ _).trans he
  simp only [dial,show 6*(share N u /6) = share N u by ring] at hw
  have ha := allocate N hu hs
  have hz := hw.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hc :
      (need c:ℝ) ≤ N) ha.1.le).trans ha.2.2)
  exact (triangle _ _ _).trans ((add_le_add ht hz).trans_eq (by ring))

#print axioms load_price
#print axioms paid
end SixBirdsBH.Closure.Smoothness.ProtectedReader
