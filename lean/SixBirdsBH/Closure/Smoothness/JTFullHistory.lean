import SixBirdsBH.Closure.Smoothness.JTGaugeChart
import SixBirdsBH.Closure.Smoothness.NormalProgrammeCatalogue

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.JTCollector
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open ProtectedSlots OccupiedNativeInlet OccupiedBank OccupiedContact
open OccupiedRecordReturn ProtectedRecovery CompletedFlaggedBell
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open ProtectedChartReturn HeldDiary
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
open SixBirdsBH.Instruments

open SixBirdsBH.Closure SixBirdsBH.Decoding TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
open NormalProgramme NormalProgramme.Console
attribute [local instance] Classical.propDecidable

namespace Gauge
variable (a : F → Parities J) (b : R → Parities J)
  {T W : Type} [Fintype W] [Fintype T]

def install (M : Instrument F R W T) :
    Instrument (F × Parities J) (R × Parities J) W T where
  op w k := encode a b (M.op w k)
  complete := by
    simp only [reverse,compose,sums,M.complete,identity]

def forget (X : Mat (F × Parities J)) : Mat F :=
  partialTraceRight ((columns a)ᴴ * X * columns a)

theorem through (K : CMatrix R F) (X : Mat (F × Parities J)) :
    forget b (encode a b K * X * (encode a b K)ᴴ) =
      K * forget a X * Kᴴ := by
  let Z := (columns a)ᴴ * X * columns a
  have hh : (columns b)ᴴ * (encode a b K * X * (encode a b K)ᴴ) * columns b =
      (K ⊗ₖ (1 : Mat (Parities J))) * Z * (Kᴴ ⊗ₖ (1 : Mat (Parities J))) := by
    rw [reverse]
    simp only [Z,encode,Matrix.mul_assoc,← Matrix.mul_assoc (columns b)ᴴ (columns b),
      (unit b).1,Matrix.one_mul,Matrix.mul_one]
  unfold forget
  rw [hh]
  change _ = K * partialTraceRight Z * Kᴴ
  ext i j
  simp [partialTraceRight,Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply,mul_ite,ite_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]

theorem record (M : Instrument F R W T) (w : W) (X : Mat (F × Parities J)) :
    forget b ((install a b M).branch w X) = M.branch w (forget a X) := by
  change forget b (∑ k, encode a b (M.op w k) * X * (encode a b (M.op w k))ᴴ) =
    ∑ k, M.op w k * forget a X * (M.op w k)ᴴ
  simp_rw [← through a b]
  simp only [forget,Matrix.mul_sum,Matrix.sum_mul]
  ext i j
  simp only [partialTraceRight,Matrix.sum_apply]
  exact Finset.sum_comm

/-- All hidden outcomes are retained by the instrument constructor.
This induction allows quantum continuations on the reached joint state. -/
theorem every {I : Type} {Ω D : I → Type} [∀ i, Fintype (Ω i)] [∀ i, Fintype (D i)]
    (M : ∀ i, Instrument F F (Ω i) (D i)) (w : List I) (h : History (Ω:=Ω) w)
    (X : Mat (F × Parities J)) :
    forget a (branchFold (fun i => install a a (M i)) w h X) =
    branchFold M w h (forget a X) := by
  induction w generalizing X with
  | nil => rfl
  | cons i w ih =>
    rw [branchFold,branchFold,ih,record]
end Gauge

#print axioms Gauge.install
#print axioms Gauge.forget
#print axioms Gauge.through
#print axioms Gauge.record
#print axioms Gauge.every
end SixBirdsBH.Closure.Smoothness.JTCollector
