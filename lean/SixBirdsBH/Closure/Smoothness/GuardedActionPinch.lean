import SixBirdsBH.Closure.Smoothness.GuardedActionApplication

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
open Executed

variable [Fintype Z] [DecidableEq Z] [DecidableEq C]


/-- Read the two classical legs on the diagonal and retain exactly one
    inaccessible copy. The input X can include a failed radio, coherent
    records, a reference or a mixed bath. -/
def pinchTape (F Z J : Type) [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
    [Fintype J] [DecidableEq J] (b : Z → I) :
    KrausFamily ((F × Z) × J) ((F × I) × Z) (Z × J) where
  op t := loadBit F b t.1 * strip F t.1 t.2
  complete := by
    have hc (z : Z) (j : J) :
        (loadBit F b z * strip F z j)ᴴ * (loadBit F b z * strip F z j) =
        (strip F z j)ᴴ * strip F z j := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (loadBit F b z)ᴴ,load_iso,Matrix.one_mul]
    simp only [Fintype.sum_prod_type,hc]
    exact (rawTape F Z J).complete

theorem seal_result (b : Z → I)
    (X : CMatrix ((F × Z) × J) ((F × Z) × J)) :
    krausMap (pinchTape F Z J b).op X = intake b (diagonalAt (partialTraceSpec X)) := by
  have he : diagonalAt (partialTraceSpec X) = deliver (rawTape F Z J) X :=
    funext fun z => Matrix.ext fun i j => (raw_blocks X z i j).symm
  rw [he]
  simp only [intake,deliver,Instrument.branch,krausMap,pinchTape,rawTape,Fintype.sum_prod_type,
    Matrix.conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]

theorem seal_real (label : Z → C) (X : CMatrix ((F × Z) × J) ((F × Z) × J)) :
    deliver (localRead F Z label) (krausMap (pinchTape F Z J id).op X) =
    deliver (localRead F J label) X := by
  rw [seal_result, delivered_chart, stopped, view_sum, Function.comp_id]

/-- At distant marks the received cells are the measured factors.
    The local cells belong to J and are erased on the real chart too. -/
theorem seal_received (label : Z → C) (X : CMatrix ((F × J) × Z) ((F × J) × Z)) :
    let τ := X.submatrix (fun i : (F × Z) × J => ((i.1.1,i.2),i.1.2))
      (fun i : (F × Z) × J => ((i.1.1,i.2),i.1.2))
    deliver (localRead F Z label) (krausMap (pinchTape F Z J id).op τ) =
      receiving label X := by
  intro τ
  rw [seal_real,stopped]
  funext c i j
  simp only [localView,partialTraceSpec,Matrix.of_apply,τ,Matrix.submatrix_apply,receiving]
  rw [Finset.sum_comm (f:=fun a : J => fun z : Z =>
    if label z = c then X ((i,a),z) ((j,a),z) else 0)]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hh : label z = c <;> simp [hh]

end Mail

#print axioms Mail.pinchTape
#print axioms Mail.seal_result
#print axioms Mail.seal_real
#print axioms Mail.seal_received
end SixBirdsBH.Closure.Smoothness.ProtectedReader
