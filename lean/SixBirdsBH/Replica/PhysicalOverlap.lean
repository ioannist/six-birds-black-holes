import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Uniform supports at the actual finite bank size. The overlap price
counts intersections before any crossing-sign approximation. -/
noncomputable section
open Finset
open scoped BigOperators

namespace SixBirdsBH.Replica

private abbrev FixedSupport (I : Type*) (k : ℕ) := {s : Finset I // s.card = k}

private def supportPerm {I : Type*} [DecidableEq I] (k : ℕ) (e : Equiv.Perm I) :
    FixedSupport I k ≃ FixedSupport I k where
  toFun s := ⟨s.val.map e.toEmbedding, by simpa using s.property⟩
  invFun s := ⟨s.val.map e.symm.toEmbedding, by simpa using s.property⟩
  left_inv s := by ext i; simp
  right_inv s := by ext i; simp

private theorem support_membership_counts_eq {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) (i j : I) :
    (∑ s : FixedSupport I k, if i ∈ s.val then (1 : ℕ) else 0) =
      ∑ s : FixedSupport I k, if j ∈ s.val then 1 else 0 := by
  let e := Equiv.swap i j
  have h := (supportPerm k e).sum_comp (fun s => if j ∈ s.val then (1 : ℕ) else 0)
  simpa [supportPerm, e, Equiv.swap_apply_right] using h

/-- Every fixed label has inclusion frequency exactly k divided by the
bank size. The multiplied form also covers an empty bank. -/
theorem uniform_support_inclusion_count {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) (i : I) :
    Fintype.card I * (∑ s : FixedSupport I k, if i ∈ s.val then (1 : ℕ) else 0) =
      Fintype.card (FixedSupport I k) * k := by
  calc
    _ = ∑ j : I, ∑ s : FixedSupport I k, if j ∈ s.val then (1 : ℕ) else 0 := by
      simp_rw [fun j => support_membership_counts_eq k j i]
      simp
    _ = ∑ s : FixedSupport I k, ∑ j : I, if j ∈ s.val then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      simp_rw [← Finset.sum_filter]
      have h (s : FixedSupport I k) : s.val.card = k := s.property
      simp [Finset.filter_mem_eq_inter, h]

/-- The number of size-k supports meeting a fixed support s, times the
bank size, is at most the total support count times k times the size of s.
This is the union bound with the exact one-label inclusion count. -/
theorem uniform_support_overlap_count {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) (s : Finset I) :
    Fintype.card I * (∑ t : FixedSupport I k, if Disjoint s t.val then (0 : ℕ) else 1) ≤
      s.card * Fintype.card (FixedSupport I k) * k := by
  have hb (t : FixedSupport I k) : (if Disjoint s t.val then (0 : ℕ) else 1) ≤
      ∑ i ∈ s, if i ∈ t.val then (1 : ℕ) else 0 := by
    by_cases h : Disjoint s t.val
    · simp [h]
    · rw [if_neg h]
      obtain ⟨i,his,hit⟩ := Finset.not_disjoint_iff.mp h
      have h := Finset.single_le_sum (f := fun i => if i ∈ t.val then (1 : ℕ) else 0)
        (fun i (_ : i ∈ s) => Nat.zero_le _) his
      simpa [hit] using h
  calc
    _ ≤ Fintype.card I * ∑ t : FixedSupport I k, ∑ i ∈ s, if i ∈ t.val then (1 : ℕ) else 0 :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun t _ => hb t))
    _ = ∑ i ∈ s, Fintype.card I * ∑ t : FixedSupport I k, if i ∈ t.val then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm, Finset.mul_sum]
    _ = _ := by
      simp_rw [uniform_support_inclusion_count]
      simp [Nat.mul_assoc]

#print axioms uniform_support_inclusion_count
#print axioms uniform_support_overlap_count

end SixBirdsBH.Replica
