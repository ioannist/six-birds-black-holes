import SixBirdsBH.Replica.SynchronizedWeightedScan

/-! The closing-order computation with positional indices erased only
after the crossing products have been identified. -/
noncomputable section
open Finset
open scoped BigOperators

namespace SixBirdsBH.Replica

def replicaWickColourRec {β : Type*} [DecidableEq β] (Q : β → β → ℝ) (pending : List β) : List β → ℝ
  | [] => if pending.isEmpty then 1 else 0
  | x :: xs => replicaWickColourRec Q (x :: pending) xs +
      ∑ j : Fin pending.length,
        (if pending.get j = x then ((pending.take j.val).map (Q (pending.get j))).prod else 0) *
          replicaWickColourRec Q (pending.eraseIdx j.val) xs

theorem replica_scan_moment_eq_colour_rec {α β : Type*} [LinearOrder α] [DecidableEq β]
    (Q : β → β → ℝ) (C : α → β) (pending current : List α)
    (hdesc : pending.Pairwise (· > ·)) (hcur : current.Pairwise (· < ·))
    (hprev : ∀ a ∈ pending, ∀ b ∈ current, a < b) :
    replicaScanMoment Q C pending current = replicaWickColourRec Q (pending.map C) (current.map C) := by
  induction current generalizing pending with
  | nil => rw [replica_scan_moment_zero_step]; simp [replicaWickColourRec]
  | cons x xs ih =>
    have hs := List.pairwise_cons.mp hcur
    have hdesc' : (x :: pending).Pairwise (· > ·) :=
      List.pairwise_cons.mpr ⟨fun a ha => hprev a ha x List.mem_cons_self,hdesc⟩
    have hprev' : ∀ a ∈ x :: pending, ∀ b ∈ xs, a < b := by
      intro a ha b hb
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hs.1 _ hb
      · exact hprev a ha b (List.mem_cons_of_mem _ hb)
    rw [replica_scan_moment_step Q C pending xs x hdesc hcur hprev,
      ih (x :: pending) hdesc' hs.2 hprev']
    simp only [List.map_cons]
    rw [replicaWickColourRec,add_right_inj]
    let e : Fin pending.length ≃ Fin (pending.map C).length := finCongr (List.length_map C).symm
    rw [← e.sum_comp]
    apply sum_congr rfl
    intro j _
    have hprev₁ : ∀ a ∈ pending.eraseIdx j.val, ∀ b ∈ xs, a < b := fun a ha b hb =>
      hprev a (List.mem_of_mem_eraseIdx ha) b (List.mem_cons_of_mem _ hb)
    rw [ih _ (hdesc.sublist (List.eraseIdx_sublist _ _)) hs.2 hprev₁]
    simp [e,List.get_eq_getElem,← List.map_take,List.eraseIdx_map,List.map_map,Function.comp_def]

theorem replica_opening_sum_eq_scan {α β : Type*} [LinearOrder α] (Q : β → β → ℝ) (C : α → β)
    (current : List α) (hcur : current.Pairwise (· < ·)) :
    ((replicaPairings current).map (replicaPairingColourWeight Q C)).sum =
      replicaScanMoment Q C [] current := by
  classical
  let ψ (p : List (α × α)) := p.mergeSort (fun e f => e.2 ≤ f.2)
  let ev := replicaPairingScanEquiv current hcur
  have hψ (p : List (α × α)) (hp : p ∈ replicaPairings current) : (ev ⟨p,hp⟩).val = ψ p := rfl
  have hperm : ((replicaPairings current).map ψ).Perm (replicaPairingScan [] current) := by
    have hL : ((replicaPairings current).map ψ).Nodup := by
      apply (replica_pairings_nodup _ (hcur.imp fun h => ne_of_lt h)).map_on
      intro p hp q hq he
      have heq : ev ⟨p,hp⟩ = ev ⟨q,hq⟩ := Subtype.ext (hψ _ hp ▸ hψ _ hq ▸ he)
      exact congrArg Subtype.val (ev.injective heq)
    refine (List.perm_ext_iff_of_nodup hL (replica_pairing_scan_nodup [] _ (by simp) hcur (by simp))).mpr ?_
    intro p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact hψ _ hq ▸ (ev ⟨q,hq⟩).property
    · intro hp
      obtain ⟨q,hq⟩ := ev.surjective ⟨p,hp⟩
      exact List.mem_map.mpr ⟨q.val,q.property,(hψ q.val q.property).symm.trans (congrArg Subtype.val hq)⟩
  have hW (p : List (α × α)) : replicaPairingColourWeight Q C (ψ p) = replicaPairingColourWeight Q C p := by
    have hp : (ψ p).Perm p := List.mergeSort_perm _ _
    have he : (ψ p).toFinset = p.toFinset := by ext a; simpa only [List.mem_toFinset] using hp.mem_iff
    unfold replicaPairingColourWeight replicaPairingCrossWeight
    simp_rw [hp.mem_iff,he]
  have h := (hperm.map (replicaPairingColourWeight Q C)).sum_eq
  rw [List.map_map] at h
  simpa only [Function.comp_def,hW,replicaScanMoment] using h

#print axioms replica_scan_moment_eq_colour_rec
#print axioms replica_opening_sum_eq_scan

end SixBirdsBH.Replica
