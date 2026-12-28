import SixBirdsBH.Replica.SynchronizedPairingScan
import SixBirdsBH.Replica.SynchronizedCrossingEndpoints

/-! Closing a pair charges precisely the still-open pairs above its
opening in the stack. This is the ordered crossing product of the
original joint Wick trace. -/
noncomputable section
open Finset
open scoped BigOperators

namespace SixBirdsBH.Replica

def replicaPairingCrossWeight {α β : Type*} [LinearOrder α] (Q : β → β → ℝ) (C : α → β)
    (p : List (α × α)) : ℝ :=
  ∏ e ∈ p.toFinset, ∏ f ∈ p.toFinset, if replicaOrientedCrossing e f then Q (C e.1) (C f.1) else 1

def replicaPairingColourWeight {α β : Type*} [LinearOrder α] (Q : β → β → ℝ) (C : α → β)
    (p : List (α × α)) : ℝ := by
  classical
  exact if ∀ e ∈ p, C e.1 = C e.2 then replicaPairingCrossWeight Q C p else 0

def replicaScanMoment {α β : Type*} [LinearOrder α] (Q : β → β → ℝ) (C : α → β)
    (pending current : List α) : ℝ :=
  ((replicaPairingScan pending current).map (replicaPairingColourWeight Q C)).sum

private theorem scan_stack_prefix {α : Type*} [LinearOrder α] (pending : List α)
    (hdesc : pending.Pairwise (· > ·)) (j : Fin pending.length) (a : α) :
    a ∈ pending.take j.val ↔ a ∈ pending ∧ pending.get j < a := by
  have ho (i k : Fin pending.length) (hik : i < k) : pending.get k < pending.get i :=
    (List.pairwise_iff_getElem.mp hdesc) i.val k.val i.isLt k.isLt hik
  constructor
  · intro hm
    obtain ⟨i,hi,he⟩ := List.mem_take_iff_getElem.mp hm
    have h₀ : i < pending.length := (lt_min_iff.mp hi).2
    have h₁ : i < j.val := (lt_min_iff.mp hi).1
    exact ⟨List.mem_of_mem_take hm, he ▸ ho ⟨i,h₀⟩ j h₁⟩
  · rintro ⟨hm,hgt⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
    have hgt' : pending.get j < pending.get i := hi ▸ hgt
    have hlt : i < j := by
      rcases lt_trichotomy i j with h | rfl | h
      · exact h
      · exact (lt_irrefl _ hgt').elim
      · exact (lt_asymm hgt' (ho j i h)).elim
    exact List.mem_take_iff_getElem.mpr ⟨i.val,lt_min hlt i.isLt,hi⟩

private theorem scan_crossing_prefix {α : Type*} [LinearOrder α] (pending xs : List α)
    (x : α) (j : Fin pending.length) (hdesc : pending.Pairwise (· > ·))
    (hcur : (x :: xs).Pairwise (· < ·)) (hprev : ∀ a ∈ pending, ∀ b ∈ x :: xs, a < b)
    (p : List (α × α)) (hp : ReplicaScanSpec (pending.eraseIdx j.val) xs p) :
    ((p.toFinset.filter (replicaOrientedCrossing (pending.get j,x))).image Prod.fst) =
      (pending.take j.val).toFinset := by
  classical
  have hx := (List.pairwise_cons.mp hcur).1
  ext a
  simp only [mem_image,mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨f,⟨hf,hcross⟩,rfl⟩
    have hmem : f.1 ∈ pending.eraseIdx j.val ++ xs := hp.endpoints.mem_iff.mp
      (List.mem_flatMap.mpr ⟨f,hf,by simp⟩)
    apply (scan_stack_prefix pending hdesc j f.1).mpr
    refine ⟨?_,hcross.1⟩
    rcases List.mem_append.mp hmem with h | h
    · exact List.mem_of_mem_eraseIdx h
    · exact (lt_asymm hcross.2.1 (hx _ h)).elim
  · intro ha
    have hprefix := (scan_stack_prefix pending hdesc j a).mp ha
    obtain ⟨i,hi,he⟩ := List.mem_take_iff_getElem.mp ha
    have hi₀ := (lt_min_iff.mp hi).1
    have hpending : a ∈ pending.eraseIdx j.val := List.mem_eraseIdx_iff_getElem.mpr
      ⟨i,(lt_min_iff.mp hi).2,hi₀.ne,he⟩
    have hmem : a ∈ replicaScanEndpoints p := hp.endpoints.mem_iff.mpr (List.mem_append_left _ hpending)
    obtain ⟨f,hf,hm⟩ := List.mem_flatMap.mp hmem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with heq | heq
    · have hcross : replicaOrientedCrossing (pending.get j,x) f := by
        change pending.get j < f.1 ∧ f.1 < x ∧ x < f.2
        rw [← heq]
        exact ⟨hprefix.2,hprev _ hprefix.1 x List.mem_cons_self,hx _ (hp.closing _ hf)⟩
      exact ⟨f,⟨hf,hcross⟩,heq.symm⟩
    · exact (lt_asymm (hprev a hprefix.1 x List.mem_cons_self) (heq ▸ hx _ (hp.closing _ hf))).elim

private theorem scan_crossing_head_weight {α β : Type*} [LinearOrder α] (Q : β → β → ℝ) (C : α → β)
    (pending xs : List α) (x : α) (j : Fin pending.length) (hdesc : pending.Pairwise (· > ·))
    (hcur : (x :: xs).Pairwise (· < ·)) (hprev : ∀ a ∈ pending, ∀ b ∈ x :: xs, a < b)
    (p : List (α × α)) (hp : ReplicaScanSpec (pending.eraseIdx j.val) xs p) :
    (∏ f ∈ p.toFinset, if replicaOrientedCrossing (pending.get j,x) f then Q (C (pending.get j)) (C f.1) else 1) =
      ((pending.take j.val).map (fun a => Q (C (pending.get j)) (C a))).prod := by
  classical
  have hN : pending.Nodup := hdesc.imp (fun h => ne_of_gt h)
  have hd := (List.pairwise_cons.mp hcur).2.imp (fun h => ne_of_lt h)
  have hn : (pending.eraseIdx j.val ++ xs).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_append]
    exact ⟨hN.sublist (List.eraseIdx_sublist _ _),hd,fun a ha b hb =>
      (hprev a (List.mem_of_mem_eraseIdx ha) b (List.mem_cons_of_mem _ hb)).ne⟩
  have hpN := hp.endpoints.nodup_iff.mpr hn
  have hpp := (List.nodup_flatMap.mp hpN).2
  have hfirst : (p.map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply hpp.imp
    intro a b hab he
    exact List.disjoint_left.mp hab (show a.1 ∈ [a.1,a.2] by simp) (by rw [he]; simp)
  rw [← prod_filter,← List.prod_toFinset _ (hN.sublist (List.take_sublist _ _)),
    ← scan_crossing_prefix pending xs x j hdesc hcur hprev p hp]
  exact (prod_image (s := p.toFinset.filter (replicaOrientedCrossing (pending.get j,x)))
    (f := fun a => Q (C (pending.get j)) (C a)) (fun a ha b hb h => List.inj_on_of_nodup_map hfirst
      (List.mem_toFinset.mp (mem_filter.mp ha).1) (List.mem_toFinset.mp (mem_filter.mp hb).1) h)).symm

theorem replica_scan_cross_weight_close {α β : Type*} [LinearOrder α] (Q : β → β → ℝ) (C : α → β)
    (pending xs : List α) (x : α) (j : Fin pending.length) (hdesc : pending.Pairwise (· > ·))
    (hcur : (x :: xs).Pairwise (· < ·)) (hprev : ∀ a ∈ pending, ∀ b ∈ x :: xs, a < b)
    (p : List (α × α)) (hp : ReplicaScanSpec (pending.eraseIdx j.val) xs p) :
    replicaPairingCrossWeight Q C ((pending.get j,x) :: p) =
      ((pending.take j.val).map (fun a => Q (C (pending.get j)) (C a))).prod * replicaPairingCrossWeight Q C p := by
  let e := (pending.get j,x)
  have hnot : e ∉ p.toFinset := by
    intro h
    exact lt_irrefl x ((List.pairwise_cons.mp hcur).1 _ (hp.closing _ (List.mem_toFinset.mp h)))
  have hnof (f : α × α) (hf : f ∈ p.toFinset) : ¬replicaOrientedCrossing f e := fun h =>
    lt_asymm h.2.2 ((List.pairwise_cons.mp hcur).1 _ (hp.closing _ (List.mem_toFinset.mp hf)))
  have hnee : ¬replicaOrientedCrossing e e := fun h => lt_irrefl _ h.1
  unfold replicaPairingCrossWeight
  simp only [List.toFinset_cons]
  rw [prod_insert hnot, prod_insert hnot, if_neg hnee,one_mul,
    scan_crossing_head_weight Q C pending xs x j hdesc hcur hprev p hp]
  congr 1
  apply prod_congr rfl
  intro f hf
  rw [prod_insert hnot,if_neg (hnof f hf),one_mul]

theorem replica_scan_moment_zero_step {α β : Type*} [LinearOrder α] (Q : β → β → ℝ) (C : α → β)
    (pending : List α) : replicaScanMoment Q C pending [] = if pending.isEmpty then 1 else 0 := by
  classical
  by_cases hp : pending.isEmpty <;>
    simp [replicaScanMoment,replicaPairingScan,replicaPairingColourWeight,replicaPairingCrossWeight,hp]

/-- Exact scan recurrence, retaining every factor from a closing
pair to each later opener that is still in the stack. -/
theorem replica_scan_moment_step {α β : Type*} [LinearOrder α] [DecidableEq β]
    (Q : β → β → ℝ) (C : α → β) (pending xs : List α) (x : α)
    (hdesc : pending.Pairwise (· > ·)) (hcur : (x :: xs).Pairwise (· < ·))
    (hprev : ∀ a ∈ pending, ∀ b ∈ x :: xs, a < b) :
    replicaScanMoment Q C pending (x :: xs) = replicaScanMoment Q C (x :: pending) xs +
      ∑ j : Fin pending.length,
        (if C (pending.get j) = C x then ((pending.take j.val).map (fun a => Q (C (pending.get j)) (C a))).prod else 0)*
        replicaScanMoment Q C (pending.eraseIdx j.val) xs := by
  classical
  unfold replicaScanMoment
  rw [replicaPairingScan,List.map_append,List.sum_append,add_right_inj]
  rw [List.map_flatten,List.sum_flatten,List.map_ofFn,List.map_ofFn,List.sum_ofFn]
  apply sum_congr rfl
  intro j _
  let e := (pending.get j,x)
  let G := ((pending.take j.val).map (fun a => Q (C (pending.get j)) (C a))).prod
  let g : ℝ := if C (pending.get j) = C x then G else 0
  simp only [Function.comp_apply,List.map_map]
  change (((replicaPairingScan (pending.eraseIdx j.val) xs).map
      (fun p => replicaPairingColourWeight Q C (e :: p))).sum) =
      g*((replicaPairingScan (pending.eraseIdx j.val) xs).map (replicaPairingColourWeight Q C)).sum
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hprev' : ∀ a ∈ pending.eraseIdx j.val, ∀ b ∈ xs, a < b := fun a ha b hb =>
    hprev a (List.mem_of_mem_eraseIdx ha) b (List.mem_cons_of_mem _ hb)
  have h := replica_pairing_scan_sound _ _ (List.pairwise_cons.mp hcur).2 hprev' _ hp
  have hW := replica_scan_cross_weight_close Q C pending xs x j hdesc hcur hprev p h
  have he : (∀ f ∈ e :: p, C f.1 = C f.2) ↔ C (pending.get j) = C x ∧ ∀ f ∈ p, C f.1 = C f.2 := by
    simp [e]
  by_cases h₁ : C (pending.get j) = C x
  · by_cases h₂ : ∀ f ∈ p, C f.1 = C f.2
    · have hmatch := he.mpr ⟨h₁,h₂⟩
      simp only [replicaPairingColourWeight,if_pos hmatch,if_pos h₂,g,if_pos h₁]
      exact hW
    · have hmatch : ¬∀ f ∈ e :: p, C f.1 = C f.2 := fun h => h₂ (he.mp h).2
      simp only [replicaPairingColourWeight,if_neg hmatch,if_neg h₂,mul_zero]
  · have hmatch : ¬∀ f ∈ e :: p, C f.1 = C f.2 := fun h => h₁ (he.mp h).1
    simp only [replicaPairingColourWeight,if_neg hmatch,g,if_neg h₁,zero_mul]

#print axioms replica_scan_cross_weight_close
#print axioms replica_scan_moment_step

end SixBirdsBH.Replica
