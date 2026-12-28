import SixBirdsBH.Replica.CanonicalQBankScan

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open Finset
variable {ι : Type*} [DecidableEq ι] (Q : ι → ι → ℝ) (A Y : ι) (hAY : A ≠ Y)

/-- A still-open letter cannot be lost in a suffix which omits it. -/
theorem unseen (p : List ι) (hy : Y ∈ p) (w : List ι) (hw : Y ∉ w) :
    replicaWickColourRec Q p w = 0 := by
  induction w generalizing p with
  | nil =>
    have h : p.isEmpty = false := by cases p <;> simp_all
    simp [replicaWickColourRec,h]
  | cons x w ih =>
    have hne : Y ≠ x := fun he => hw (by simp [he])
    have h : Y ∉ w := fun hy => hw (List.mem_cons_of_mem _ hy)
    rw [replicaWickColourRec,ih _ (List.mem_cons_of_mem _ hy) h,zero_add]
    apply sum_eq_zero
    intro j _
    split_ifs with hj
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hy
      have hn : i.val ≠ j.val := by
        intro he
        have he' : i = j := Fin.ext he
        exact hne (hi.symm.trans (he' ▸ hj))
      rw [ih _ (List.mem_eraseIdx_iff_getElem.mpr ⟨i.val,i.isLt,hn,hi⟩) h,mul_zero]
    · rw [zero_mul]

def scan (w : List ι) (h : ℕ) := replicaWickColourRec Q (List.replicate h A) w
def bracket (q : ℝ) (h : ℕ) := ∑ j ∈ range h, q^j

theorem single (w : List ι) (h : ℕ) :
    scan Q A (A :: w) h = scan Q A w (h+1) + bracket (Q A A) h * scan Q A w (h-1) := by
  rw [scan,replicaWickColourRec,← List.replicate_succ,←scan,add_right_inj]
  let e : Fin (List.replicate h A).length ≃ Fin h := finCongr List.length_replicate
  rw [← e.symm.sum_comp,bracket,← Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have h' : (e.symm j).val = j.val := rfl
  simp [List.get_eq_getElem,h',List.eraseIdx_replicate,scan]

#print axioms unseen
#print axioms single
end SixBirdsBH.Replica.Gravitational.Pinch
