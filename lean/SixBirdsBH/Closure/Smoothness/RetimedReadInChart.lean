import SixBirdsBH.Closure.Smoothness.RetimedNumberChart

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
open scoped Matrix Kronecker Topology
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open ProtectedReader ProtectedReader.Narrow Retimed
open Source Source.Live
open Filter Set
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 2100000
variable {F R J C I Z : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype Z] [DecidableEq Z]

variable (A : CMatrix Z J)
variable (X : CMatrix ((R × C) × J) ((R × C) × J))

def readIn (A : CMatrix Z J) (X : CMatrix ((R × C) × J) ((R × C) × J)) :=
  applyCQWord [observe C Z] [enlarge A X]

theorem same_order :
    readIn A X = (applyCQWord [observe C J] [X]).map (enlarge A) := by
  simp only [readIn,applyCQWord,applyCQStep,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.map_map]
  apply List.map_congr_left
  intro i _
  exact pass_column A X ((1 : CMatrix R R) ⊗ₖ pointer ((Fintype.equivFin C).symm i))

def unlift : Fin (readIn A X).length ≃ Fin (applyCQWord [observe C J] [X]).length :=
  finCongr ((congrArg List.length (same_order A X)).trans (List.length_map _))

theorem same_block (i : Fin (readIn A X).length) :
    (readIn A X).get i =
      enlarge A ((applyCQWord [observe C J] [X]).get (unlift A X i)) := by
  have he (v : List (CMatrix ((R × C) × J) ((R × C) × J)))
      (w : List (CMatrix ((R × C) × Z) ((R × C) × Z)))
      (hw : w = v.map (enlarge A)) (i : Fin w.length) (j : Fin v.length)
      (h : i.val = j.val) : w.get i = enlarge A (v.get j) := by
    subst w
    simp [List.get_eq_getElem,h]
  exact he _ _ (same_order A X) i _ rfl

variable (Y : Fin (applyCQWord [observe C J] [X]).length →
    CMatrix ((R × C) × J) ((R × C) × J))

def idealIn (i : Fin (readIn A X).length) := enlarge A (Y (unlift A X i))

theorem same_price (h : Aᴴ * A = 1) :
    (1/2:ℝ) * ∑ i, traceNorm ((readIn A X).get i - idealIn A X Y i) ≤
    (1/2:ℝ) * ∑ j, traceNorm ((applyCQWord [observe C J] [X]).get j - Y j) := by
  rw [← Equiv.sum_comp (unlift A X) (fun j =>
    traceNorm ((applyCQWord [observe C J] [X]).get j - Y j))]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by norm_num)
  intro i _
  rw [same_block,idealIn]
  exact enlarge_price A h _ _

#print axioms readIn
#print axioms same_order
#print axioms unlift
#print axioms same_block
#print axioms idealIn
#print axioms same_price
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
