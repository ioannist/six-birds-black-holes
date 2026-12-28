import SixBirdsBH.Prediction.EntropyAmbiguity.Law

/-!
Finite-law endpoint for the new quantum source construction. The common late
entropy is one because the original Bell reference remains inaccessible.
Physical source/entropy evaluation is a separate earned return; no desired
path is supplied as a hypothesis of that return.
-/

noncomputable section
open scoped BigOperators

namespace SixBirdsBH.Replica.QuantumAmbiguity.Law

open SixBirdsQGGR SixBirdsBH.Information
open SixBirdsBH.Singularity.Crowding (TV TV_self)
open SixBirdsBH.Examples (fairBit)
open SixBirdsBH.Prediction.EntropyConditional

def leftBit (b : Bool) (t : Fin 5) : Bool :=
  if 3 ≤ t.val then true else SixBirdsBH.Prediction.EntropyAmbiguity.leftBit b t

def rightBit (b : Bool) (t : Fin 5) : Bool :=
  if 3 ≤ t.val then true else SixBirdsBH.Prediction.EntropyAmbiguity.rightBit b t

def leftProfile (t : Fin 5) : FiniteLaw Bool := fairBit.push (fun b => leftBit b t)
def rightProfile (t : Fin 5) : FiniteLaw Bool := fairBit.push (fun b => rightBit b t)

theorem every_clock_marginal_equal (t : Fin 5) : leftProfile t = rightProfile t := by
  apply FiniteLaw.ext
  intro z
  fin_cases t <;> cases z <;>
    norm_num [leftProfile,rightProfile,leftBit,rightBit,
      SixBirdsBH.Prediction.EntropyAmbiguity.leftBit,
      SixBirdsBH.Prediction.EntropyAmbiguity.rightBit,
      FiniteLaw.push,fairBit,Fintype.sum_bool]

theorem late_profile_one (t : Fin 5) (ht : 3 ≤ t.val) :
    leftProfile t = FiniteLaw.point true ∧ rightProfile t = FiniteLaw.point true := by
  constructor <;> apply FiniteLaw.ext <;> intro z <;> cases z <;>
    norm_num [leftProfile,rightProfile,leftBit,rightBit,ht,
      FiniteLaw.push,FiniteLaw.point,fairBit,Fintype.sum_bool]

def leftJoint : FiniteLaw (Bool × Bool) :=
  trueJoint fairBit (fun b => leftBit b 1) (fun b => leftBit b 2)

def rightJoint : FiniteLaw (Bool × Bool) :=
  trueJoint fairBit (fun b => rightBit b 1) (fun b => rightBit b 2)

def leftRow (s : Bool) : FiniteLaw Bool :=
  trueRow fairBit (fun b => leftBit b 1) (fun b => leftBit b 2) s

def rightRow (s : Bool) : FiniteLaw Bool :=
  trueRow fairBit (fun b => rightBit b 1) (fun b => rightBit b 2) s

theorem current_mass_half (s : Bool) :
    (leftProfile 1).mass s = 1/2 ∧ (rightProfile 1).mass s = 1/2 :=
  SixBirdsBH.Prediction.EntropyAmbiguity.current_mass_half s

theorem left_joint_diagonal (a b : Bool) :
    leftJoint.mass (a,b) = if a=b then 1/2 else 0 :=
  SixBirdsBH.Prediction.EntropyAmbiguity.left_joint_diagonal a b

theorem right_joint_antidiagonal (a b : Bool) :
    rightJoint.mass (a,b) = if a=b then 0 else 1/2 :=
  SixBirdsBH.Prediction.EntropyAmbiguity.right_joint_antidiagonal a b

theorem left_row_exact (s : Bool) : leftRow s = FiniteLaw.point s :=
  SixBirdsBH.Prediction.EntropyAmbiguity.left_row_exact s

theorem right_row_exact (s : Bool) : rightRow s = FiniteLaw.point (!s) :=
  SixBirdsBH.Prediction.EntropyAmbiguity.right_row_exact s

theorem supported_row_TV_one (s : Bool) : TV (leftRow s) (rightRow s) = 1 :=
  SixBirdsBH.Prediction.EntropyAmbiguity.supported_row_TV_one s

theorem joint_TV_one : TV leftJoint rightJoint = 1 :=
  SixBirdsBH.Prediction.EntropyAmbiguity.joint_TV_one

theorem no_profile_row_reconstructor
    (F : (Fin 5 → FiniteLaw Bool) → Bool → FiniteLaw Bool) :
    ¬ ((∀ s, F leftProfile s = leftRow s) ∧
       (∀ s, F rightProfile s = rightRow s)) := by
  rintro ⟨hL,hR⟩
  have hp : leftProfile = rightProfile := funext every_clock_marginal_equal
  have he : leftRow false = rightRow false := by
    rw [← hL false,← hR false,hp]
  have h := supported_row_TV_one false
  rw [he,TV_self] at h
  norm_num at h

theorem resampling_changes_both :
    TV SixBirdsBH.Prediction.EntropyAmbiguity.resampledJoint leftJoint = 1/2 ∧
    TV SixBirdsBH.Prediction.EntropyAmbiguity.resampledJoint rightJoint = 1/2 :=
  SixBirdsBH.Prediction.EntropyAmbiguity.resampling_changes_both

#print axioms leftBit
#print axioms rightBit
#print axioms leftProfile
#print axioms rightProfile
#print axioms every_clock_marginal_equal
#print axioms late_profile_one
#print axioms leftJoint
#print axioms rightJoint
#print axioms leftRow
#print axioms rightRow
#print axioms current_mass_half
#print axioms left_joint_diagonal
#print axioms right_joint_antidiagonal
#print axioms left_row_exact
#print axioms right_row_exact
#print axioms supported_row_TV_one
#print axioms joint_TV_one
#print axioms no_profile_row_reconstructor
#print axioms resampling_changes_both

end SixBirdsBH.Replica.QuantumAmbiguity.Law
