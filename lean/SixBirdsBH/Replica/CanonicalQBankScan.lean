import SixBirdsBH.Replica.SynchronizedScanColourRec
import Mathlib.Logic.Function.Iterate

/-! Closing-order Wick evaluation with a single marked interaction
chord. The height multiplier uses the shared cut in the source. -/
noncomputable section
open Finset
open scoped BigOperators

namespace SixBirdsBH.Replica

def canonicalQBankStep {R : Type*} [Semiring R] (q : R) (F : ℕ → R) (h : ℕ) : R :=
  F (h+1)+(∑ j ∈ range h, q^j)*F (h-1)

def canonicalQBankTail {R : Type*} [Semiring R] (q : R) (n : ℕ) : ℕ → R :=
  (canonicalQBankStep q)^[n] (fun h => if h=0 then 1 else 0)

def canonicalQBankTwoPoint {R : Type*} [Semiring R] (q r : R) (left right : ℕ) : R :=
  ((canonicalQBankStep q)^[left] (fun h => r^h * canonicalQBankTail q right h)) 0

private theorem scan_missing_colour {β : Type*} [DecidableEq β] (Q : β → β → ℝ)
    (A Y : β) (hAY : A ≠ Y) (pending : List β) (hY : Y ∈ pending) (n : ℕ) :
    replicaWickColourRec Q pending (List.replicate n A) = 0 := by
  induction n generalizing pending with
  | zero =>
    have h : pending.isEmpty = false := by cases pending <;> simp_all
    simp [replicaWickColourRec,h]
  | succ n ih =>
    rw [List.replicate_succ,replicaWickColourRec,ih (A :: pending) (List.mem_cons_of_mem _ hY),zero_add]
    apply sum_eq_zero
    intro j _
    split_ifs with hj
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hY
      have hn : i.val ≠ j.val := by
        intro he
        have he' : i = j := Fin.ext he
        exact hAY (hj.symm.trans (he' ▸ hi))
      rw [ih _ (List.mem_eraseIdx_iff_getElem.mpr ⟨i.val,i.isLt,hn,hi⟩),mul_zero]
    · rw [zero_mul]

theorem canonical_q_scan_pure_tail {β : Type*} [DecidableEq β] (Q : β → β → ℝ)
    (A : β) (n h : ℕ) :
    replicaWickColourRec Q (List.replicate h A) (List.replicate n A) = canonicalQBankTail (Q A A) n h := by
  induction n generalizing h with
  | zero =>
    cases h <;> simp [replicaWickColourRec,canonicalQBankTail,Function.iterate_zero_apply]
  | succ n ih =>
    rw [List.replicate_succ,replicaWickColourRec,← List.replicate_succ,ih]
    unfold canonicalQBankTail
    rw [Function.iterate_succ_apply',canonicalQBankStep]
    rw [add_right_inj]
    let e : Fin (List.replicate h A).length ≃ Fin h := finCongr List.length_replicate
    rw [← e.symm.sum_comp]
    have hp (j : Fin h) :
        (if (List.replicate h A).get (e.symm j) = A then
          (List.map (Q ((List.replicate h A).get (e.symm j))) ((List.replicate h A).take (e.symm j).val)).prod
         else 0) * replicaWickColourRec Q ((List.replicate h A).eraseIdx (e.symm j).val) (List.replicate n A) =
        (Q A A)^j.val*canonicalQBankTail (Q A A) n (h-1) := by
      have h' : (e.symm j).val = j.val := rfl
      simp [List.get_eq_getElem,h',List.eraseIdx_replicate,ih]
    simp_rw [hp,← sum_mul,Fin.sum_univ_eq_sum_range,canonicalQBankTail]

private def markedBankStack {β : Type*} (A Y : β) (h : ℕ) := List.replicate h A ++ [Y]

private theorem marked_stack_earlier {β : Type*} (A Y : β) (h : ℕ)
    (j : Fin (markedBankStack A Y h).length) (hj : j.val < h) :
    (markedBankStack A Y h).get j = A ∧
      (markedBankStack A Y h).take j.val = List.replicate j.val A ∧
      (markedBankStack A Y h).eraseIdx j.val = markedBankStack A Y (h-1) := by
  have hL : j.val < (List.replicate h A).length := by simpa using hj
  unfold markedBankStack
  refine ⟨?_,?_,?_⟩
  · rw [List.get_eq_getElem,List.getElem_append_left hL,List.getElem_replicate]
  · rw [List.take_append_of_le_length hL.le,List.take_replicate,min_eq_left hj.le]
  · rw [List.eraseIdx_append_of_lt_length hL,List.eraseIdx_replicate,if_pos hj]

private theorem marked_stack_latest {β : Type*} (A Y : β) (h : ℕ)
    (j : Fin (markedBankStack A Y h).length) (hj : j.val = h) :
    (markedBankStack A Y h).get j = Y ∧
      (markedBankStack A Y h).take j.val = List.replicate h A ∧
      (markedBankStack A Y h).eraseIdx j.val = List.replicate h A := by
  have hL : (List.replicate h A).length = j.val := by simp [hj]
  unfold markedBankStack
  refine ⟨?_,?_,?_⟩
  · rw [List.get_eq_getElem,List.getElem_append_right hL.le]
    simp [hj]
  · rw [List.take_append_of_le_length hL.ge]
    simp [hj]
  · rw [List.eraseIdx_append_of_length_le hL.le]
    simp [hj]

private theorem scan_close_marked {β : Type*} [DecidableEq β] (Q : β → β → ℝ)
    (A Y : β) (hAY : A ≠ Y) (right h : ℕ) :
    replicaWickColourRec Q (markedBankStack A Y h) (Y :: List.replicate right A) =
      (Q Y A)^h * canonicalQBankTail (Q A A) right h := by
  rw [replicaWickColourRec,scan_missing_colour Q A Y hAY _ (by simp),zero_add]
  let e : Fin (markedBankStack A Y h).length ≃ Fin (h+1) := finCongr (by simp [markedBankStack])
  rw [← e.symm.sum_comp,Fin.sum_univ_castSucc]
  have hsum : (∑ j : Fin h, (if (markedBankStack A Y h).get (e.symm j.castSucc) = Y then
        (List.map (Q ((markedBankStack A Y h).get (e.symm j.castSucc)))
          ((markedBankStack A Y h).take (e.symm j.castSucc).val)).prod else 0) *
      replicaWickColourRec Q ((markedBankStack A Y h).eraseIdx (e.symm j.castSucc).val)
        (List.replicate right A)) = 0 := by
    apply sum_eq_zero
    intro j _
    have hj : (e.symm j.castSucc).val < h := j.isLt
    rw [ (marked_stack_earlier A Y h (e.symm j.castSucc) hj).1,if_neg hAY,zero_mul]
  rw [hsum,zero_add]
  have hlast : (e.symm (Fin.last h)).val = h := rfl
  obtain ⟨ha,hb,hc⟩ := marked_stack_latest A Y h (e.symm (Fin.last h)) hlast
  rw [ha,hb,hc,if_pos rfl,List.map_replicate,List.prod_replicate,canonical_q_scan_pure_tail]

private theorem scan_marked_middle {β : Type*} [DecidableEq β] (Q : β → β → ℝ)
    (A Y : β) (hAY : A ≠ Y) (left right h : ℕ) :
    replicaWickColourRec Q (markedBankStack A Y h) (List.replicate left A ++ Y :: List.replicate right A) =
      ((canonicalQBankStep (Q A A))^[left] (fun t => (Q Y A)^t*canonicalQBankTail (Q A A) right t)) h := by
  induction left generalizing h with
  | zero => simpa using scan_close_marked Q A Y hAY right h
  | succ left ih =>
    rw [List.replicate_succ,List.cons_append,replicaWickColourRec,Function.iterate_succ_apply',canonicalQBankStep]
    have ho : A :: markedBankStack A Y h = markedBankStack A Y (h+1) := rfl
    rw [ho,ih,add_right_inj]
    let e : Fin (markedBankStack A Y h).length ≃ Fin (h+1) := finCongr (by simp [markedBankStack])
    rw [← e.symm.sum_comp,Fin.sum_univ_castSucc]
    have hlast : (e.symm (Fin.last h)).val = h := rfl
    have hlast' := (marked_stack_latest A Y h (e.symm (Fin.last h)) hlast).1
    simp only [hlast',if_neg hAY.symm,zero_mul,add_zero]
    have hf (j : Fin h) :
        (if (markedBankStack A Y h).get (e.symm j.castSucc) = A then
          (List.map (Q ((markedBankStack A Y h).get (e.symm j.castSucc)))
            ((markedBankStack A Y h).take (e.symm j.castSucc).val)).prod else 0) *
        replicaWickColourRec Q ((markedBankStack A Y h).eraseIdx (e.symm j.castSucc).val)
          (List.replicate left A ++ Y :: List.replicate right A) =
        (Q A A)^j.val *
          ((canonicalQBankStep (Q A A))^[left] (fun t => (Q Y A)^t*canonicalQBankTail (Q A A) right t)) (h-1) := by
      have hj : (e.symm j.castSucc).val < h := j.isLt
      obtain ⟨ha,hb,hc⟩ := marked_stack_earlier A Y h (e.symm j.castSucc) hj
      have he : (e.symm j.castSucc).val = j.val := rfl
      rw [ha,hb,hc,if_pos rfl,List.map_replicate,List.prod_replicate,he,ih]
    simp_rw [hf,← sum_mul,Fin.sum_univ_eq_sum_range]

/-- The native two-insertion word is the q-Hermite height transfer
with one marked crossing multiplier at the same cut. -/
theorem canonical_q_scan_two_insertions {β : Type*} [DecidableEq β] (Q : β → β → ℝ)
    (A Y : β) (hAY : A ≠ Y) (left right : ℕ) :
    replicaWickColourRec Q [] (Y :: List.replicate left A ++ Y :: List.replicate right A) =
      canonicalQBankTwoPoint (Q A A) (Q Y A) left right := by
  change replicaWickColourRec Q [] (Y :: (List.replicate left A ++ Y :: List.replicate right A)) = _
  rw [replicaWickColourRec]
  simp only [List.length_nil,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  exact scan_marked_middle Q A Y hAY left right 0

#print axioms canonical_q_scan_pure_tail
#print axioms canonical_q_scan_two_insertions

end SixBirdsBH.Replica
