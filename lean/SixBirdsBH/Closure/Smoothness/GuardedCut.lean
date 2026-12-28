import SixBirdsBH.Closure.Smoothness.GuardedTensor
import SixBirdsBH.Closure.Smoothness.NormalProgrammeReturn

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


abbrev Live (f t : ℕ) := Radiation (schedule f) t
abbrev Kept (f t : ℕ) (R : Type) := (Qubit × R) × Basis (Live f t)
abbrev Image (f t : ℕ) (R : Type) (n : ℕ) := (Qubit × R) × Ports (Live f t) n

def front (f t : ℕ) (R : Type) :
    Inlet f R ≃ Kept f t R × Basis (Hole (schedule f) t) :=
  (chart f R).trans ((Equiv.prodCongr (Equiv.refl _) (cutBasisEquiv
    (physicalCut (schedule f) t))).trans (Equiv.prodAssoc _ _ _).symm)

omit [Fintype R] [DecidableEq R] in
theorem released (x : Inlet f R) (t : ℕ) (i : Live f t) :
    (front f t R x).1 = ((x.1.1,x.1.2.1),fun j => put x j.val) ∧
    (front f t R x).1.2 i = put x i.val := by
  exact ⟨rfl,rfl⟩

def takeCut (t : ℕ) (X : CQ C (Inlet f R)) : CQ C (Kept f t R) :=
  fun i => partialTraceRight (relocate (front f t R) (X i))

theorem cut_price (t : ℕ) (X Y : CQ C (Inlet f R)) :
    halfDistance (takeCut t X) (takeCut t Y) ≤ halfDistance X Y := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
  apply Finset.sum_le_sum
  intro i _
  apply le_trans _ (partial_traceNorm_le (front f t R) (X i-Y i))
  apply le_of_eq
  congr 1
  ext a b
  simp [takeCut,partialTraceRight,relocate,Finset.sum_sub_distrib]

def printed (n : ℕ) (X : CQ C (R × Basis F)) : CQ C (R × Ports F n) :=
  let W := (1 : CMatrix R R) ⊗ₖ (writer F n).V
  fun i => W * X i * Wᴴ

theorem writer_test (n : ℕ) (X T : CQ C (R × Basis F)) (i : C) :
    FourDReadouts.partialTraceProtected (printed n X i) = FourDReadouts.partialTraceProtected (X i) ∧
    ((printed n T i) * (printed n X i)).trace = ((T i)*(X i)).trace :=
  (FourDReadouts.fourD_protected_isometric_retrieval_with_refs _
    (writer F n).iso (X i) (X i) (T i)).2.2.2

theorem writer_price (n : ℕ) (X Y : CQ C (R × Basis F)) :
    halfDistance (printed n X) (printed n Y) = halfDistance X Y := by
  unfold halfDistance
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simpa only [printed,Matrix.mul_sub,Matrix.sub_mul] using
    (FourDReadouts.fourD_protected_isometric_retrieval_with_refs _
      (writer F n).iso (X i) (Y i) (X i)).2.2.1

def screen (t n : ℕ) (X : CQ C (Inlet f R)) : CQ C (Image f t R n) :=
  printed n (takeCut t X)

theorem read_price (t n : ℕ) (X Y : CQ C (Inlet f R)) :
    halfDistance (screen t n X) (screen t n Y) ≤ halfDistance X Y := by
  rw [screen,screen,writer_price]
  exact cut_price t X Y

#print axioms released
#print axioms cut_price
#print axioms writer_test
#print axioms writer_price
#print axioms read_price
end SixBirdsBH.Closure.Smoothness.ProtectedReader
