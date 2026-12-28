import SixBirdsBH.Prediction.EntropyAmbiguity.Source.Paths
import SixBirdsBH.Prediction.EntropyAmbiguity.Law
import SixBirdsBH.Prediction.EntropyConditional.Source
import SixBirdsBH.Evaporation.FinalChannelSource.Law

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
namespace SixBirdsBH.Prediction.EntropyAmbiguity.Source
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Information
open SixBirdsBH.Prediction.EntropyConditional SixBirdsBH.Examples
open SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsBH.Singularity.Crowding (TV TV_self)
open SixBirdsBH.Evaporation.FinalChannelSource (push_comp)

def leftSchedule (b : Bool) : LegalSchedule originalOrder4 := if b then scheduleB else scheduleA
def rightSchedule (b : Bool) : LegalSchedule originalOrder4 := if b then scheduleD else scheduleC

def bitIndex (b : Bool) : EntropyGrid 4 := ⟨if b then 1 else 0,by cases b <;> decide⟩

theorem bitIndex_injective : Function.Injective bitIndex := by
  intro a b h
  cases a <;> cases b <;> norm_num [bitIndex] at *

def actualLeftIndex (b : Bool) (t : EvaporationClock 4) : EntropyGrid 4 :=
  sourceIndex (leftSchedule b) originalZeroInput4 t

def actualRightIndex (b : Bool) (t : EvaporationClock 4) : EntropyGrid 4 :=
  sourceIndex (rightSchedule b) originalZeroInput4 t

theorem actual_left_index (b : Bool) (t : EvaporationClock 4) :
    actualLeftIndex b t=bitIndex (EntropyAmbiguity.leftBit b t) := by
  cases b <;> fin_cases t <;> apply Fin.ext <;>
    norm_num [actualLeftIndex,leftSchedule,sourceIndex,original_A_entropy,original_B_entropy,
      entropyIndex,bitIndex,EntropyAmbiguity.leftBit]

theorem actual_right_index (b : Bool) (t : EvaporationClock 4) :
    actualRightIndex b t=bitIndex (EntropyAmbiguity.rightBit b t) := by
  cases b <;> fin_cases t <;> apply Fin.ext <;>
    norm_num [actualRightIndex,rightSchedule,sourceIndex,original_C_entropy,original_D_entropy,
      entropyIndex,bitIndex,EntropyAmbiguity.rightBit]

theorem actual_index_source_exact (b : Bool) (t : EvaporationClock 4) :
    ((actualLeftIndex b t).val : ℝ)=(leftSchedule b).entropy originalZeroInput4 t.val ∧
    ((actualRightIndex b t).val : ℝ)=(rightSchedule b).entropy originalZeroInput4 t.val := by
  constructor
  · exact prepared_source_index_exact _ _ (classical_initial_prepared (fun _=>false) (fun _=>false)) _
  · exact prepared_source_index_exact _ _ (classical_initial_prepared (fun _=>false) (fun _=>false)) _

def actualLeftProfile (t : EvaporationClock 4) : FiniteLaw (EntropyGrid 4) :=
  fairBit.push (fun b=>actualLeftIndex b t)
def actualRightProfile (t : EvaporationClock 4) : FiniteLaw (EntropyGrid 4) :=
  fairBit.push (fun b=>actualRightIndex b t)

theorem actual_left_profile_bridge (t : EvaporationClock 4) :
    actualLeftProfile t=(EntropyAmbiguity.leftProfile t).push bitIndex := by
  unfold actualLeftProfile EntropyAmbiguity.leftProfile
  rw [push_comp]
  congr 1
  funext b
  exact actual_left_index b t

theorem actual_right_profile_bridge (t : EvaporationClock 4) :
    actualRightProfile t=(EntropyAmbiguity.rightProfile t).push bitIndex := by
  unfold actualRightProfile EntropyAmbiguity.rightProfile
  rw [push_comp]
  congr 1
  funext b
  exact actual_right_index b t

theorem actual_every_clock_marginal_equal (t : EvaporationClock 4) :
    actualLeftProfile t=actualRightProfile t := by
  rw [actual_left_profile_bridge,actual_right_profile_bridge,EntropyAmbiguity.every_clock_marginal_equal]

def actualLeftJoint : FiniteLaw (EntropyGrid 4 × EntropyGrid 4) :=
  trueJoint fairBit (fun b=>actualLeftIndex b 1) (fun b=>actualLeftIndex b 2)
def actualRightJoint : FiniteLaw (EntropyGrid 4 × EntropyGrid 4) :=
  trueJoint fairBit (fun b=>actualRightIndex b 1) (fun b=>actualRightIndex b 2)
def actualLeftRow (s : EntropyGrid 4) : FiniteLaw (EntropyGrid 4) :=
  trueRow fairBit (fun b=>actualLeftIndex b 1) (fun b=>actualLeftIndex b 2) s
def actualRightRow (s : EntropyGrid 4) : FiniteLaw (EntropyGrid 4) :=
  trueRow fairBit (fun b=>actualRightIndex b 1) (fun b=>actualRightIndex b 2) s

theorem actual_current_mass_half (s : Bool) :
    (actualLeftProfile 1).mass (bitIndex s)=1/2 ∧
    (actualRightProfile 1).mass (bitIndex s)=1/2 := by
  cases s <;> norm_num [actualLeftProfile,actualRightProfile,actual_left_index,actual_right_index,
    bitIndex,EntropyAmbiguity.leftBit,EntropyAmbiguity.rightBit,FiniteLaw.push,fairBit,Fintype.sum_bool]

theorem actual_left_row (s : Bool) : actualLeftRow (bitIndex s)=FiniteLaw.point (bitIndex s) := by
  apply FiniteLaw.ext
  intro z
  cases s <;> fin_cases z <;> norm_num [actualLeftRow,trueRow,actual_left_index,
    EntropyAmbiguity.leftBit,bitIndex,FiniteLaw.conditional,FiniteLaw.posterior,FiniteLaw.push,
    FiniteLaw.mixture,FiniteLaw.point,fairBit,Fintype.sum_bool]

theorem actual_right_row (s : Bool) : actualRightRow (bitIndex s)=FiniteLaw.point (bitIndex (!s)) := by
  apply FiniteLaw.ext
  intro z
  cases s <;> fin_cases z <;> norm_num [actualRightRow,trueRow,actual_right_index,
    EntropyAmbiguity.rightBit,bitIndex,FiniteLaw.conditional,FiniteLaw.posterior,FiniteLaw.push,
    FiniteLaw.mixture,FiniteLaw.point,fairBit,Fintype.sum_bool]

theorem actual_supported_row_TV_one (s : Bool) :
    TV (actualLeftRow (bitIndex s)) (actualRightRow (bitIndex s))=1 := by
  rw [actual_left_row,actual_right_row,TV_point]
  cases s <;> norm_num [FiniteLaw.point,bitIndex]

theorem actual_joint_abs_cell (a b : EntropyGrid 4) :
    |actualLeftJoint.mass (a,b)-actualRightJoint.mass (a,b)|=
      if a.val<2 ∧ b.val<2 then (1/2 : ℝ) else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [actualLeftJoint,actualRightJoint,trueJoint,FiniteLaw.push,fairBit,Fintype.sum_bool,
      actual_left_index,actual_right_index,EntropyAmbiguity.leftBit,EntropyAmbiguity.rightBit,
      bitIndex,Fin.ext_iff]

theorem actual_joint_TV_one : TV actualLeftJoint actualRightJoint=1 := by
  simp only [TV,Fintype.sum_prod_type,actual_joint_abs_cell]
  norm_num [Fin.sum_univ_succ]

theorem no_original_profile_row_reconstructor
    (F : (EvaporationClock 4→FiniteLaw (EntropyGrid 4))→EntropyGrid 4→FiniteLaw (EntropyGrid 4)) :
    ¬((∀s,F actualLeftProfile (bitIndex s)=actualLeftRow (bitIndex s)) ∧
      (∀s,F actualRightProfile (bitIndex s)=actualRightRow (bitIndex s))) := by
  rintro ⟨hL,hR⟩
  have hp : actualLeftProfile=actualRightProfile := funext actual_every_clock_marginal_equal
  have he : actualLeftRow (bitIndex false)=actualRightRow (bitIndex false) := by
    rw [← hL false,← hR false,hp]
  have h:=actual_supported_row_TV_one false
  rw [he,TV_self] at h
  norm_num at h

#print axioms bitIndex_injective
#print axioms actual_left_index
#print axioms actual_right_index
#print axioms actual_index_source_exact
#print axioms actual_left_profile_bridge
#print axioms actual_right_profile_bridge
#print axioms actual_every_clock_marginal_equal
#print axioms actual_current_mass_half
#print axioms actual_left_row
#print axioms actual_right_row
#print axioms actual_supported_row_TV_one
#print axioms actual_joint_TV_one
#print axioms no_original_profile_row_reconstructor
end SixBirdsBH.Prediction.EntropyAmbiguity.Source
