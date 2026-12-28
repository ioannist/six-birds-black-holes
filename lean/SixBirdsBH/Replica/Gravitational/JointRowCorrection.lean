import SixBirdsBH.Replica.Gravitational.JointRowConnected

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Joint
open Matrix Filter MeasureTheory MeasureTheory.Measure SixBirdsBH.Replica.Scrambling
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
set_option maxHeartbeats 650000


local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsHaarMeasure (frameHaar (I := I)) := by unfold frameHaar; infer_instance

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {C : Type*} [Fintype C]
variable {E A R : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
  [∀ u, Fintype (A u)] [∀ u, DecidableEq (A u)]
  [∀ u, Fintype (R u)] [∀ u, DecidableEq (R u)]
variable {u v w : C}

variable (j : A v) (Q : ∀ u, Matrix (Full A R v) (Full A R u) ℂ)
variable {M D : ℝ}

variable [DecidableEq C]
variable (F : ∀ u w, R u → R w → ℝ)
variable {r b : ℝ}

def retained (D : ℝ) (u w : C) :=
  if u ≠ v ∧ w ≠ v ∧ u ≠ w then connected Q F D u w else 0

def err (D : ℝ) (u w : C) :=
  tagged j Q F D u w - retained Q F D u w

def extra (D : ℝ) (u : C) := defect (D := D) j Q u u + size (R u)/D^2

structure Small (v : C) (F : ∀ u w, R u → R w → ℝ) (r b : ℝ) : Prop where
  nn : 0 ≤ r
  nn2 : 0 ≤ b
  loop : ∀ u i, F u u i i = 0
  fst : ∀ w i k, |F v w i k| ≤ r
  snd : ∀ u i k, |F u v i k| ≤ r
  both : ∀ u i k, |F u u i k| ≤ b

omit [DecidableEq C] in
theorem defect_symm (D : ℝ) (u w : C) :
    defect (D := D) j Q u w = defect (D := D) j Q w u := by
  simp only [defect,meanPair]
  rw [mul_comm (fraction R D u)]
  simp_rw [mul_comm (S j Q u _)]

omit [DecidableEq C] in
theorem extra_nn (D : ℝ) (u : C) : 0 ≤ extra j Q D u := by
  unfold extra defect size; positivity

variable {j Q F}
theorem Calibrated.err_le (h : Calibrated j Q D M) (hs : Small v F r b) (u w : C) :
    |err j Q F D u w| ≤
      (if u=v then r*defect (D := D) j Q v w else 0) +
      (if w=v then r*defect (D := D) j Q v u else 0) +
      (if w=u then b*extra j Q D u else 0) := by
  have hn := hs.nn
  by_cases hu : u=w
  · subst w
    rw [err,retained,if_neg (by simp),sub_zero,if_pos rfl]
    refine (repeated_bound j Q F (hs.loop u) (hs.both u) hs.nn2).trans ?_
    exact le_add_of_nonneg_left (by unfold defect;split_ifs <;> positivity)
  rw [if_neg (Ne.symm hu),add_zero]
  by_cases hv : u = v
  · subst u
    simp only [err,retained,ne_eq,not_true_eq_false,false_and,ite_false,sub_zero,
      if_neg (Ne.symm hu),add_zero]
    exact separated_bound j Q F hu (hs.fst _) hn
  by_cases hw : w = v
  · subst w
    rw [err,retained,if_neg (by simp),sub_zero,if_neg hv,if_pos rfl,zero_add,defect_symm]
    exact separated_bound j Q F hu (hs.snd _) hn
  rw [err,retained,if_pos ⟨hv,hw,hu⟩,h.exact F hv hw hu,_root_.sub_self,abs_zero,if_neg hv,if_neg hw,add_zero]

#print axioms defect_symm
#print axioms extra_nn
#print axioms Calibrated.err_le
end SixBirdsBH.Replica.Gravitational.Joint
