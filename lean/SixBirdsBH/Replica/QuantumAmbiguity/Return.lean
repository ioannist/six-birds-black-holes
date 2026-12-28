import SixBirdsBH.Replica.QuantumAmbiguity.Entropy
import SixBirdsBH.Replica.QuantumAmbiguity.Law
import SixBirdsBH.Replica.GeometricRows

/-!
Original quantum-source ambiguity returned to actual geometric and finite-host
laws. Every entropy index below is obtained from the proved physical source
evaluation. A fair local-code sample is retained across all five clocks.
One-time entropy laws do not specify the two-time law of this finite model.
-/

noncomputable section
open scoped BigOperators Matrix

namespace SixBirdsBH.Replica.QuantumAmbiguity

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.GeometricFrontier SixBirdsBH.Information
open SixBirdsBH.Examples SixBirdsBH.Prediction.EntropyConditional
open SixBirdsBH.Evaporation.FinalChannelSource (push_comp)
open SixBirdsBH.Singularity.Crowding (TV TV_self)

def leftVariant (b : Bool) : Variant := if b then .B else .A
def rightVariant (b : Bool) : Variant := if b then .D else .C

def actualLeftIndex (b : Bool) (t : EvaporationClock 4) : EntropyGrid 4 :=
  actualIndex (leftVariant b) t

def actualRightIndex (b : Bool) (t : EvaporationClock 4) : EntropyGrid 4 :=
  actualIndex (rightVariant b) t

theorem actual_left_index (b : Bool) (t : EvaporationClock 4) :
    actualLeftIndex b t = bitIndex (Law.leftBit b t) := by
  rw [actualLeftIndex,original_source_index]
  cases b <;> fin_cases t <;> rfl

theorem actual_right_index (b : Bool) (t : EvaporationClock 4) :
    actualRightIndex b t = bitIndex (Law.rightBit b t) := by
  rw [actualRightIndex,original_source_index]
  cases b <;> fin_cases t <;> rfl

theorem actual_index_source_exact (b : Bool) (t : EvaporationClock 4) :
    ((actualLeftIndex b t).val : ℝ) = (schedule (leftVariant b)).entropy source t.val ∧
    ((actualRightIndex b t).val : ℝ) = (schedule (rightVariant b)).entropy source t.val :=
  ⟨source_index_exact _ _,source_index_exact _ _⟩

def actualLeftProfile (t : EvaporationClock 4) : FiniteLaw (EntropyGrid 4) :=
  fairBit.push (fun b => actualLeftIndex b t)

def actualRightProfile (t : EvaporationClock 4) : FiniteLaw (EntropyGrid 4) :=
  fairBit.push (fun b => actualRightIndex b t)

theorem actual_left_profile_bridge (t : EvaporationClock 4) :
    actualLeftProfile t = (Law.leftProfile t).push bitIndex := by
  unfold actualLeftProfile Law.leftProfile
  rw [push_comp]
  congr 1
  funext b
  exact actual_left_index b t

theorem actual_right_profile_bridge (t : EvaporationClock 4) :
    actualRightProfile t = (Law.rightProfile t).push bitIndex := by
  unfold actualRightProfile Law.rightProfile
  rw [push_comp]
  congr 1
  funext b
  exact actual_right_index b t

theorem actual_every_clock_marginal_equal (t : EvaporationClock 4) :
    actualLeftProfile t = actualRightProfile t := by
  rw [actual_left_profile_bridge,actual_right_profile_bridge,Law.every_clock_marginal_equal]

def actualLeftJoint : FiniteLaw (EntropyGrid 4 × EntropyGrid 4) :=
  trueJoint fairBit (fun b => actualLeftIndex b 1) (fun b => actualLeftIndex b 2)

def actualRightJoint : FiniteLaw (EntropyGrid 4 × EntropyGrid 4) :=
  trueJoint fairBit (fun b => actualRightIndex b 1) (fun b => actualRightIndex b 2)

def actualLeftRow (s : EntropyGrid 4) : FiniteLaw (EntropyGrid 4) :=
  trueRow fairBit (fun b => actualLeftIndex b 1) (fun b => actualLeftIndex b 2) s

def actualRightRow (s : EntropyGrid 4) : FiniteLaw (EntropyGrid 4) :=
  trueRow fairBit (fun b => actualRightIndex b 1) (fun b => actualRightIndex b 2) s

theorem actual_current_mass_half (s : Bool) :
    (actualLeftProfile 1).mass (bitIndex s) = 1/2 ∧
    (actualRightProfile 1).mass (bitIndex s) = 1/2 := by
  cases s <;> norm_num [actualLeftProfile,actualRightProfile,actual_left_index,
    actual_right_index,Law.leftBit,Law.rightBit,
    SixBirdsBH.Prediction.EntropyAmbiguity.leftBit,
    SixBirdsBH.Prediction.EntropyAmbiguity.rightBit,
    bitIndex,FiniteLaw.push,fairBit,Fintype.sum_bool]

theorem actual_left_row (s : Bool) : actualLeftRow (bitIndex s) = FiniteLaw.point (bitIndex s) := by
  apply FiniteLaw.ext
  intro z
  cases s <;> fin_cases z <;> norm_num [actualLeftRow,trueRow,actual_left_index,
    Law.leftBit,SixBirdsBH.Prediction.EntropyAmbiguity.leftBit,bitIndex,
    FiniteLaw.conditional,FiniteLaw.posterior,FiniteLaw.push,FiniteLaw.mixture,
    FiniteLaw.point,fairBit,Fintype.sum_bool]

theorem actual_right_row (s : Bool) :
    actualRightRow (bitIndex s) = FiniteLaw.point (bitIndex (!s)) := by
  apply FiniteLaw.ext
  intro z
  cases s <;> fin_cases z <;> norm_num [actualRightRow,trueRow,actual_right_index,
    Law.rightBit,SixBirdsBH.Prediction.EntropyAmbiguity.rightBit,bitIndex,
    FiniteLaw.conditional,FiniteLaw.posterior,FiniteLaw.push,FiniteLaw.mixture,
    FiniteLaw.point,fairBit,Fintype.sum_bool]

theorem actual_supported_row_TV_one (s : Bool) :
    TV (actualLeftRow (bitIndex s)) (actualRightRow (bitIndex s)) = 1 := by
  rw [actual_left_row,actual_right_row,TV_point]
  cases s <;> norm_num [FiniteLaw.point,bitIndex]

theorem actual_joint_abs_cell (a b : EntropyGrid 4) :
    |actualLeftJoint.mass (a,b)-actualRightJoint.mass (a,b)| =
      if a.val<2 ∧ b.val<2 then (1/2 : ℝ) else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [actualLeftJoint,actualRightJoint,trueJoint,FiniteLaw.push,fairBit,
      Fintype.sum_bool,actual_left_index,actual_right_index,Law.leftBit,Law.rightBit,
      SixBirdsBH.Prediction.EntropyAmbiguity.leftBit,
      SixBirdsBH.Prediction.EntropyAmbiguity.rightBit,bitIndex,Fin.ext_iff]

theorem actual_joint_TV_one : TV actualLeftJoint actualRightJoint = 1 := by
  simp only [TV,Fintype.sum_prod_type,actual_joint_abs_cell]
  norm_num [Fin.sum_univ_succ]

theorem no_original_quantum_profile_row_reconstructor
    (F : (EvaporationClock 4 → FiniteLaw (EntropyGrid 4)) →
      EntropyGrid 4 → FiniteLaw (EntropyGrid 4)) :
    ¬ ((∀ s,F actualLeftProfile (bitIndex s) = actualLeftRow (bitIndex s)) ∧
       (∀ s,F actualRightProfile (bitIndex s) = actualRightRow (bitIndex s))) := by
  rintro ⟨hL,hR⟩
  have hp : actualLeftProfile = actualRightProfile := funext actual_every_clock_marginal_equal
  have he : actualLeftRow (bitIndex false) = actualRightRow (bitIndex false) := by
    rw [← hL false,← hR false,hp]
  have h := actual_supported_row_TV_one false
  rw [he,TV_self] at h
  norm_num at h

def variantWords (v : Variant) : LocalWords4 := ⟨rootWord v,leftWord v,[]⟩
def leftWords (b : Bool) : LocalWords4 := variantWords (leftVariant b)
def rightWords (b : Bool) : LocalWords4 := variantWords (rightVariant b)

theorem variant_geometric_index (v : Variant) (t : EvaporationClock 4) :
    geometricIndex4 (variantWords v) (quantumDFInput4 f0) t = actualIndex v t := by
  rw [geometric_index_return4,original_input_quantum4]
  rfl

theorem geometric_left_current (t : EvaporationClock 4) :
    geometricCurrent4 fairBit leftWords (quantumDFInput4 f0) t = actualLeftProfile t := by
  unfold geometricCurrent4 leftWords actualLeftProfile
  simp_rw [variant_geometric_index]
  rfl

theorem geometric_right_current (t : EvaporationClock 4) :
    geometricCurrent4 fairBit rightWords (quantumDFInput4 f0) t = actualRightProfile t := by
  unfold geometricCurrent4 rightWords actualRightProfile
  simp_rw [variant_geometric_index]
  rfl

theorem geometric_left_joint :
    geometricJoint4 fairBit leftWords (quantumDFInput4 f0) 1 = actualLeftJoint := by
  unfold geometricJoint4 leftWords
  simp_rw [variant_geometric_index]
  rfl

theorem geometric_right_joint :
    geometricJoint4 fairBit rightWords (quantumDFInput4 f0) 1 = actualRightJoint := by
  unfold geometricJoint4 rightWords
  simp_rw [variant_geometric_index]
  rfl

theorem geometric_left_row (s : EntropyGrid 4) :
    geometricRow4 fairBit leftWords (quantumDFInput4 f0) 1 s = actualLeftRow s := by
  unfold geometricRow4 leftWords
  simp_rw [variant_geometric_index]
  rfl

theorem geometric_right_row (s : EntropyGrid 4) :
    geometricRow4 fairBit rightWords (quantumDFInput4 f0) 1 s = actualRightRow s := by
  unfold geometricRow4 rightWords
  simp_rw [variant_geometric_index]
  rfl

/-- The actual quantum joint law is returned to the genuine finite channel
host under the pushed source law. This is not a uniform-channel claim. -/
theorem actual_left_finite_host_joint :
    actualLeftJoint = trueJoint (fairBit.push (fun b => geometricFinalChannel4 (leftWords b)))
      (finalReadout4 source 1) (finalReadout4 source 2) := by
  simpa only [geometric_left_joint,original_input_quantum4] using
    geometric_channel_joint_return4 fairBit leftWords (quantumDFInput4 f0) 1

theorem actual_right_finite_host_joint :
    actualRightJoint = trueJoint (fairBit.push (fun b => geometricFinalChannel4 (rightWords b)))
      (finalReadout4 source 1) (finalReadout4 source 2) := by
  simpa only [geometric_right_joint,original_input_quantum4] using
    geometric_channel_joint_return4 fairBit rightWords (quantumDFInput4 f0) 1

#print axioms leftVariant
#print axioms rightVariant
#print axioms actualLeftIndex
#print axioms actualRightIndex
#print axioms actual_left_index
#print axioms actual_right_index
#print axioms actual_index_source_exact
#print axioms actualLeftProfile
#print axioms actualRightProfile
#print axioms actual_left_profile_bridge
#print axioms actual_right_profile_bridge
#print axioms actual_every_clock_marginal_equal
#print axioms actualLeftJoint
#print axioms actualRightJoint
#print axioms actualLeftRow
#print axioms actualRightRow
#print axioms actual_current_mass_half
#print axioms actual_left_row
#print axioms actual_right_row
#print axioms actual_supported_row_TV_one
#print axioms actual_joint_abs_cell
#print axioms actual_joint_TV_one
#print axioms no_original_quantum_profile_row_reconstructor
#print axioms variantWords
#print axioms leftWords
#print axioms rightWords
#print axioms variant_geometric_index
#print axioms geometric_left_current
#print axioms geometric_right_current
#print axioms geometric_left_joint
#print axioms geometric_right_joint
#print axioms geometric_left_row
#print axioms geometric_right_row
#print axioms actual_left_finite_host_joint
#print axioms actual_right_finite_host_joint

end SixBirdsBH.Replica.QuantumAmbiguity
