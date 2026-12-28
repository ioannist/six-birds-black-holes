import SixBirdsBH.Closure.Smoothness.GuardedActionFold

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.ProtectedReader
open scoped ComplexOrder Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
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

/-- Z is the original pointer value, kept as a private index also
    when several different private labels give one arriving value. -/
def loadBit (F : Type) [DecidableEq F] (b : Z → I) (z : Z) :
    CMatrix ((F × I) × Z) F := basisEncoding fun x => ((x,b z),z)

theorem load_iso (b : Z → I) (z : Z) :
    (loadBit F b z)ᴴ * loadBit F b z = 1 :=
  basisEncoding_isometry _ (fun x y h => congrArg (fun u => u.1.1) h)

def intake (b : Z → I) (X : CQ Z F) :=
  ∑ z, loadBit F b z * X z * (loadBit F b z)ᴴ

def installed (b : Z → I) (X : CQ Z F) (hp : ∀ z, (X z).PosSemidef)
    (ht : ∑ z, (X z).trace = 1) : Density ((F × I) × Z) where
  matrix := intake b X
  positive := Matrix.posSemidef_sum _ fun z _ => (hp z).mul_mul_conjTranspose_same _
  trace_one := by
    rw [intake,Matrix.trace_sum]
    refine Eq.trans ?_ ht
    apply Finset.sum_congr rfl
    intro z _
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,load_iso,Matrix.one_mul]

theorem load_entry (b : Z → I) (X : CQ Z F) (z : Z) (i j : F) (w : I) :
    intake b X ((i,w),z) ((j,w),z) = if w = b z then X z i j else 0 := by
  have hh (t : Z) (u v : F) : loadBit F b t ((u,w),z) v =
      if z=t then if w=b z then if u=v then 1 else 0 else 0 else 0 := by
    by_cases h : z=t
    · subst t
      simp [loadBit,basisEncoding,eq_comm,ite_and]
      split_ifs <;> simp_all
    simp [loadBit,basisEncoding,h,Ne.symm h]
  rw [intake,Matrix.sum_apply,Finset.sum_eq_single z]
  · simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,hh,if_true]
    by_cases h : w=b z <;> simp [h,ite_mul,mul_ite,apply_ite]
  · intro y _ h
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,hh,Ne.symm h]
  · simp

theorem delivered_chart (b : Z → I) (read : I → C) (X : CQ Z F) :
    deliver (localRead F Z read) (intake b X) = Executed.merge (read ∘ b) X := by
  rw [Mail.stopped]
  funext c i j
  have hh (w : I) : (if read w = c then partialTraceSpec (intake b X) (i,w) (j,w) else 0) =
      ∑ z, if read w = c then intake b X ((i,w),z) ((j,w),z) else 0 := by
    by_cases h : read w = c <;> simp [h,partialTraceSpec]
  simp only [localView,hh,load_entry,Executed.merge,Matrix.sum_apply,Function.comp_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single (b z)]
  · by_cases h : read (b z) = c <;> simp [h]
  · intro w _ hw
    simp [hw]
  · simp

end Mail

#print axioms Mail.loadBit
#print axioms Mail.load_iso
#print axioms Mail.intake
#print axioms Mail.installed
#print axioms Mail.load_entry
#print axioms Mail.delivered_chart
end SixBirdsBH.Closure.Smoothness.ProtectedReader
