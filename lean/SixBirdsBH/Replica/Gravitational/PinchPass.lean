import SixBirdsBH.Replica.Gravitational.PinchSuffix

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open Finset

/-- The marked height scan extended to arbitrary spectator suffixes. -/
def tower {β : Type*} (A Y : β) (h : ℕ) := List.replicate h A ++ [Y]

theorem stack_earlier {β : Type*} (A Y : β) (h : ℕ)
    (j : Fin (tower A Y h).length) (hj : j.val < h) :
    (tower A Y h).get j = A ∧
      (tower A Y h).take j.val = List.replicate j.val A ∧
      (tower A Y h).eraseIdx j.val = tower A Y (h-1) := by
  have hL : j.val < (List.replicate h A).length := by simpa using hj
  unfold tower
  refine ⟨?_,?_,?_⟩
  · rw [List.get_eq_getElem,List.getElem_append_left hL,List.getElem_replicate]
  · rw [List.take_append_of_le_length hL.le,List.take_replicate,min_eq_left hj.le]
  · rw [List.eraseIdx_append_of_lt_length hL,List.eraseIdx_replicate,if_pos hj]

theorem stack_latest {β : Type*} (A Y : β) (h : ℕ)
    (j : Fin (tower A Y h).length) (hj : j.val = h) :
    (tower A Y h).get j = Y ∧
      (tower A Y h).take j.val = List.replicate h A ∧
      (tower A Y h).eraseIdx j.val = List.replicate h A := by
  have hL : (List.replicate h A).length = j.val := by simp [hj]
  unfold tower
  refine ⟨?_,?_,?_⟩
  · rw [List.get_eq_getElem,List.getElem_append_right hL.le]
    simp [hj]
  · rw [List.take_append_of_le_length hL.ge]
    simp [hj]
  · rw [List.eraseIdx_append_of_length_le hL.le]
    simp [hj]

theorem close {β : Type*} [DecidableEq β] (Q : β → β → ℝ)
    (A Y : β) (hAY : A ≠ Y) (w : List β) (hw : Y ∉ w) (h : ℕ) :
    replicaWickColourRec Q (tower A Y h) (Y :: w) =
      (Q Y A)^h * scan Q A w h := by
  rw [replicaWickColourRec,unseen Q Y _ (by simp) w hw,zero_add]
  let e : Fin (tower A Y h).length ≃ Fin (h+1) := finCongr (by simp [tower])
  rw [← e.symm.sum_comp,Fin.sum_univ_castSucc]
  have hsum : (∑ j : Fin h, (if (tower A Y h).get (e.symm j.castSucc) = Y then
        (List.map (Q ((tower A Y h).get (e.symm j.castSucc)))
          ((tower A Y h).take (e.symm j.castSucc).val)).prod else 0) *
      replicaWickColourRec Q ((tower A Y h).eraseIdx (e.symm j.castSucc).val)
        (w)) = 0 := by
    apply sum_eq_zero
    intro j _
    have hj : (e.symm j.castSucc).val < h := j.isLt
    rw [ (stack_earlier A Y h (e.symm j.castSucc) hj).1,if_neg hAY,zero_mul]
  rw [hsum,zero_add]
  have hlast : (e.symm (Fin.last h)).val = h := rfl
  obtain ⟨ha,hb,hc⟩ := stack_latest A Y h (e.symm (Fin.last h)) hlast
  rw [ha,hb,hc,if_pos rfl,List.map_replicate,List.prod_replicate];rfl

theorem cross {β : Type*} [DecidableEq β] (Q : β → β → ℝ)
    (A Y : β) (hAY : A ≠ Y) (w : List β) (hw : Y ∉ w) (left h : ℕ) :
    replicaWickColourRec Q (tower A Y h) (List.replicate left A ++ Y :: w) =
      ((canonicalQBankStep (Q A A))^[left] (fun t => (Q Y A)^t*scan Q A w t)) h := by
  induction left generalizing h with
  | zero => simpa using close Q A Y hAY w hw h
  | succ left ih =>
    rw [List.replicate_succ,List.cons_append,replicaWickColourRec,Function.iterate_succ_apply',canonicalQBankStep]
    have ho : A :: tower A Y h = tower A Y (h+1) := rfl
    rw [ho,ih,add_right_inj]
    let e : Fin (tower A Y h).length ≃ Fin (h+1) := finCongr (by simp [tower])
    rw [← e.symm.sum_comp,Fin.sum_univ_castSucc]
    have hlast : (e.symm (Fin.last h)).val = h := rfl
    have hlast' := (stack_latest A Y h (e.symm (Fin.last h)) hlast).1
    simp only [hlast',if_neg hAY.symm,zero_mul,add_zero]
    have hf (j : Fin h) :
        (if (tower A Y h).get (e.symm j.castSucc) = A then
          (List.map (Q ((tower A Y h).get (e.symm j.castSucc)))
            ((tower A Y h).take (e.symm j.castSucc).val)).prod else 0) *
        replicaWickColourRec Q ((tower A Y h).eraseIdx (e.symm j.castSucc).val)
          (List.replicate left A ++ Y :: w) =
        (Q A A)^j.val *
          ((canonicalQBankStep (Q A A))^[left] (fun t => (Q Y A)^t*scan Q A w t)) (h-1) := by
      have hj : (e.symm j.castSucc).val < h := j.isLt
      obtain ⟨ha,hb,hc⟩ := stack_earlier A Y h (e.symm j.castSucc) hj
      have he : (e.symm j.castSucc).val = j.val := rfl
      rw [ha,hb,hc,if_pos rfl,List.map_replicate,List.prod_replicate,he,ih]
    simp_rw [hf,← sum_mul,Fin.sum_univ_eq_sum_range]

#print axioms close
#print axioms cross
end SixBirdsBH.Replica.Gravitational.Pinch
