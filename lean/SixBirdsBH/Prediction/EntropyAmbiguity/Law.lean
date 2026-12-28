import SixBirdsBH.Prediction.EntropyConditional.Rows
import SixBirdsBH.Examples.FiniteInformation

/-! The finite-law component of P202. The original quantum source evaluations
are separately computed certificates, not premises silently discharged here.
False/true encode the physical entropy values0/1 in the four public fixtures.
One hidden schedule bit is retained at all five clocks. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Prediction.EntropyAmbiguity
open SixBirdsBH.Information SixBirdsBH.Examples
open SixBirdsBH.Prediction.EntropyConditional
open SixBirdsBH.Singularity.Crowding (TV TV_self)

def leftBit (b : Bool) (t : Fin 5) : Bool :=
  if t.val = 1 ∨ t.val = 2 then b else false

def rightBit (b : Bool) (t : Fin 5) : Bool :=
  if t.val = 1 then b else if t.val = 2 then !b else false

def leftProfile (t : Fin 5) : FiniteLaw Bool := fairBit.push (fun b => leftBit b t)
def rightProfile (t : Fin 5) : FiniteLaw Bool := fairBit.push (fun b => rightBit b t)

theorem every_clock_marginal_equal (t : Fin 5) : leftProfile t = rightProfile t := by
  apply FiniteLaw.ext
  intro z
  fin_cases t <;> cases z <;>
    norm_num [leftProfile,rightProfile,leftBit,rightBit,FiniteLaw.push,fairBit,Fintype.sum_bool]

theorem complete_profile_equal : leftProfile = rightProfile :=
  funext every_clock_marginal_equal

def leftJoint : FiniteLaw (Bool × Bool) :=
  trueJoint fairBit (fun b => leftBit b 1) (fun b => leftBit b 2)

def rightJoint : FiniteLaw (Bool × Bool) :=
  trueJoint fairBit (fun b => rightBit b 1) (fun b => rightBit b 2)

def leftRow (s : Bool) : FiniteLaw Bool :=
  trueRow fairBit (fun b => leftBit b 1) (fun b => leftBit b 2) s

def rightRow (s : Bool) : FiniteLaw Bool :=
  trueRow fairBit (fun b => rightBit b 1) (fun b => rightBit b 2) s

theorem current_mass_half (s : Bool) : (leftProfile 1).mass s = 1/2 ∧
    (rightProfile 1).mass s = 1/2 := by
  cases s <;> norm_num [leftProfile,rightProfile,leftBit,rightBit,
    FiniteLaw.push,fairBit,Fintype.sum_bool]

theorem both_current_rows_supported (s : Bool) :
    0 < (leftProfile 1).mass s ∧ 0 < (rightProfile 1).mass s := by
  rw [(current_mass_half s).1,(current_mass_half s).2]
  norm_num

theorem left_joint_diagonal (a b : Bool) :
    leftJoint.mass (a,b) = if a = b then 1/2 else 0 := by
  cases a <;> cases b <;> norm_num [leftJoint,trueJoint,leftBit,
    FiniteLaw.push,fairBit,Fintype.sum_bool]

theorem right_joint_antidiagonal (a b : Bool) :
    rightJoint.mass (a,b) = if a = b then 0 else 1/2 := by
  cases a <;> cases b <;> norm_num [rightJoint,trueJoint,rightBit,
    FiniteLaw.push,fairBit,Fintype.sum_bool]

theorem left_row_exact (s : Bool) : leftRow s = FiniteLaw.point s := by
  apply FiniteLaw.ext
  intro z
  cases s <;> cases z <;> norm_num [leftRow,trueRow,leftBit,
    FiniteLaw.conditional,FiniteLaw.posterior,FiniteLaw.push,FiniteLaw.mixture,
    FiniteLaw.point,fairBit,Fintype.sum_bool]

theorem right_row_exact (s : Bool) : rightRow s = FiniteLaw.point (!s) := by
  apply FiniteLaw.ext
  intro z
  cases s <;> cases z <;> norm_num [rightRow,trueRow,rightBit,
    FiniteLaw.conditional,FiniteLaw.posterior,FiniteLaw.push,FiniteLaw.mixture,
    FiniteLaw.point,fairBit,Fintype.sum_bool]

theorem supported_row_TV_one (s : Bool) : TV (leftRow s) (rightRow s) = 1 := by
  rw [left_row_exact,right_row_exact]
  cases s <;> norm_num [TV,FiniteLaw.point,Fintype.sum_bool]

theorem joint_TV_one : TV leftJoint rightJoint = 1 := by
  norm_num [TV,Fintype.sum_prod_type,Fintype.sum_bool,left_joint_diagonal,right_joint_antidiagonal]

theorem rows_differ (s : Bool) : leftRow s ≠ rightRow s := by
  intro he
  have h := supported_row_TV_one s
  rw [he,TV_self] at h
  norm_num at h

/-- No function of all one-time entropy laws can reconstruct both actual
Bayes-row systems of the declared finite experiments. No computational or
continuity restriction is needed for this information obstruction. -/
theorem no_profile_row_reconstructor
    (F : (Fin 5 → FiniteLaw Bool) → Bool → FiniteLaw Bool) :
    ¬ ((∀ s, F leftProfile s = leftRow s) ∧
       (∀ s, F rightProfile s = rightRow s)) := by
  rintro ⟨hL,hR⟩
  have he : leftRow false = rightRow false := by
    rw [← hL false,← hR false,complete_profile_equal]
  exact rows_differ false he

/-- A source-independent resampling between clocks produces a THIRD joint
law; it is not the retained-source joint of either experiment. -/
def resampledJoint : FiniteLaw (Bool × Bool) where
  mass _ := 1/4
  nonneg _ := by norm_num
  total := by norm_num [Fintype.sum_prod_type,Fintype.sum_bool]

theorem resampling_changes_both :
    TV resampledJoint leftJoint = 1/2 ∧ TV resampledJoint rightJoint = 1/2 := by
  norm_num [TV,resampledJoint,Fintype.sum_prod_type,Fintype.sum_bool,
    left_joint_diagonal,right_joint_antidiagonal]

/-- A deterministic readout really DOES determine the pair; the ambiguity
statement does not claim otherwise. -/
theorem deterministic_control :
    trueJoint fairBit (fun _ => false) (fun _ => false) = FiniteLaw.point (false,false) := by
  apply FiniteLaw.ext
  rintro ⟨a,b⟩
  cases a <;> cases b <;> norm_num [trueJoint,FiniteLaw.push,FiniteLaw.point,
    fairBit,Fintype.sum_bool]

#print axioms every_clock_marginal_equal
#print axioms complete_profile_equal
#print axioms current_mass_half
#print axioms both_current_rows_supported
#print axioms left_joint_diagonal
#print axioms right_joint_antidiagonal
#print axioms left_row_exact
#print axioms right_row_exact
#print axioms supported_row_TV_one
#print axioms joint_TV_one
#print axioms rows_differ
#print axioms no_profile_row_reconstructor
#print axioms resampling_changes_both
#print axioms deterministic_control
end SixBirdsBH.Prediction.EntropyAmbiguity
