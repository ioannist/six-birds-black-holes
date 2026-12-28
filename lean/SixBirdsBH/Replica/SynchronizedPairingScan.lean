import SixBirdsBH.Replica.SynchronizedPairingOrder

/-! A left-to-right enumeration of the same ordered pair partitions.
The outstanding opening positions are kept in chronological stack order. -/

namespace SixBirdsBH.Replica

def replicaPairingScan {α : Type*} (pending : List α) : List α → List (List (α × α))
  | [] => if pending.isEmpty then [[]] else []
  | x :: xs => replicaPairingScan (x :: pending) xs ++
      (List.ofFn fun j : Fin pending.length =>
        (replicaPairingScan (pending.eraseIdx j.val) xs).map fun p => (pending.get j,x) :: p).flatten

def replicaScanEndpoints {α : Type*} (p : List (α × α)) : List α :=
  p.flatMap fun e => [e.1,e.2]

structure ReplicaScanSpec {α : Type*} [LT α] (pending current : List α) (p : List (α × α)) : Prop where
  endpoints : (replicaScanEndpoints p).Perm (pending ++ current)
  oriented : ∀ e ∈ p, e.1 < e.2
  closing : ∀ e ∈ p, e.2 ∈ current
  ordered : p.Pairwise (fun e f => e.2 < f.2)

private theorem scan_move_head {α : Type*} (x : α) (pending current : List α) :
    List.Perm ((x :: pending) ++ current) (pending ++ x :: current) :=
  List.perm_middle.symm

private theorem scan_close_head {α : Type*} (x : α) (pending current : List α) (j : Fin pending.length) :
    List.Perm (pending.get j :: x :: pending.eraseIdx j.val ++ current) (pending ++ x :: current) := by
  have h₀ : (x :: pending.eraseIdx j.val ++ current).Perm (pending.eraseIdx j.val ++ x :: current) :=
    scan_move_head x (pending.eraseIdx j.val) current
  exact (h₀.cons _).trans ((List.getElem_cons_eraseIdx_perm j.isLt).append_right _)

private theorem scan_endpoint_mem {α : Type*} (p : List (α × α)) (e : α × α) (he : e ∈ p) :
    e.1 ∈ replicaScanEndpoints p := List.mem_flatMap.mpr ⟨e,he,by simp⟩

theorem replica_pairing_scan_sound {α : Type*} [LinearOrder α]
    (pending current : List α) (hcur : current.Pairwise (· < ·))
    (hprev : ∀ a ∈ pending, ∀ b ∈ current, a < b)
    (p : List (α × α)) (hp : p ∈ replicaPairingScan pending current) :
    ReplicaScanSpec pending current p := by
  induction current generalizing pending p with
  | nil =>
    cases pending <;> simp [replicaPairingScan] at hp
    subst p
    exact ⟨by simp [replicaScanEndpoints],by simp,by simp,by simp⟩
  | cons x xs ih =>
    rw [replicaPairingScan,List.mem_append] at hp
    have hc := List.pairwise_cons.mp hcur
    rcases hp with hp | hp
    · have hprev' : ∀ a ∈ x :: pending, ∀ b ∈ xs, a < b := by
        intro a ha b hb
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hc.1 b hb
        · exact hprev a ha b (List.mem_cons_of_mem _ hb)
      have h := ih (x :: pending) hc.2 hprev' p hp
      exact ⟨h.endpoints.trans (scan_move_head _ _ _),h.oriented,
        fun e he => List.mem_cons_of_mem _ (h.closing e he),h.ordered⟩
    · obtain ⟨_,hs,hp⟩ := List.mem_flatten.mp hp
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hs
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
      have hprev' : ∀ a ∈ pending.eraseIdx j.val, ∀ b ∈ xs, a < b := fun a ha b hb =>
        hprev a ((List.eraseIdx_sublist _ _).subset ha) b (List.mem_cons_of_mem _ hb)
      have h := ih (pending.eraseIdx j.val) hc.2 hprev' p hp'
      refine ⟨?_,?_,?_,List.pairwise_cons.mpr ⟨fun e he => hc.1 _ (h.closing e he),h.ordered⟩⟩
      · exact ((h.endpoints.cons x).cons _).trans (scan_close_head _ _ _ j)
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hprev _ (List.get_mem _ _) _ List.mem_cons_self
        · exact h.oriented _ he
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h.closing _ he)

theorem replica_pairing_scan_complete {α : Type*} [LinearOrder α]
    (pending current : List α) (hcur : current.Pairwise (· < ·)) (p : List (α × α))
    (hp : ReplicaScanSpec pending current p) : p ∈ replicaPairingScan pending current := by
  induction current generalizing pending p with
  | nil =>
    have h₀ : p = [] := List.eq_nil_iff_forall_not_mem.mpr fun e he => List.not_mem_nil (hp.closing e he)
    subst p
    have h₁ : pending = [] := List.nil_perm.mp (by simpa [replicaScanEndpoints] using hp.endpoints)
    simp [h₁,replicaPairingScan]
  | cons x xs ih =>
    have hs := List.pairwise_cons.mp hcur
    rw [replicaPairingScan,List.mem_append]
    by_cases hclose : ∃ e ∈ p, e.2 = x
    · obtain ⟨e,he,hx⟩ := hclose
      obtain ⟨a,p,rfl,ha⟩ : ∃ a : α, ∃ p' : List (α × α), p = (a,x) :: p' ∧ a < x := by
        cases p with
        | nil => simp at he
        | cons f p =>
          have hf : f.2 = x := by
            by_contra hf
            have h₁ := List.mem_cons.mp (hp.closing f List.mem_cons_self)
            rcases h₁ with heq | hm
            · exact hf heq
            · have het : e ∈ p := by
                rcases List.mem_cons.mp he with hfe | hm'
                · exact (hf (hfe ▸ hx)).elim
                · exact hm'
              have hlt : f.2 < x := hx ▸ (List.pairwise_cons.mp hp.ordered).1 e het
              exact lt_asymm hlt (hs.1 f.2 hm)
          exact ⟨f.1,p,by cases f; simp_all, hf ▸ hp.oriented f List.mem_cons_self⟩
      have hmem : a ∈ pending := by
        have h : a ∈ pending ++ x :: xs :=
          hp.endpoints.mem_iff.mp (scan_endpoint_mem _ (a,x) List.mem_cons_self)
        rcases List.mem_append.mp h with h | h
        · exact h
        · rcases List.mem_cons.mp h with rfl | h
          · exact (lt_irrefl _ ha).elim
          · exact (lt_asymm ha (hs.1 _ h)).elim
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp hmem
      have hEnds : (replicaScanEndpoints p).Perm (pending.eraseIdx j.val ++ xs) := by
        have h := hp.endpoints.trans (scan_close_head x pending xs j).symm
        change (a :: x :: replicaScanEndpoints p).Perm (pending.get j :: x :: pending.eraseIdx j.val ++ xs) at h
        rw [hj] at h
        exact (List.perm_cons x).mp ((List.perm_cons a).mp h)
      have hq : ReplicaScanSpec (pending.eraseIdx j.val) xs p := by
        refine ⟨hEnds,fun f hf => hp.oriented f (List.mem_cons_of_mem _ hf),?_,(List.pairwise_cons.mp hp.ordered).2⟩
        intro f hf
        rcases List.mem_cons.mp (hp.closing f (List.mem_cons_of_mem _ hf)) with h | h
        · exact (lt_irrefl _ (h ▸ (List.pairwise_cons.mp hp.ordered).1 f hf)).elim
        · exact h
      apply Or.inr
      exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,List.mem_map.mpr
        ⟨p,ih _ hs.2 p hq,by rw [hj]⟩⟩
    · apply Or.inl
      refine ih (x :: pending) hs.2 p ⟨hp.endpoints.trans (scan_move_head _ _ _).symm,
        hp.oriented,?_,hp.ordered⟩
      intro e he
      rcases List.mem_cons.mp (hp.closing e he) with h | h
      · exact (hclose ⟨e,he,h⟩).elim
      · exact h

theorem replica_pairing_scan_nodup {α : Type*} [LinearOrder α]
    (pending current : List α) (hN : pending.Nodup) (hcur : current.Pairwise (· < ·))
    (hprev : ∀ a ∈ pending, ∀ b ∈ current, a < b) : (replicaPairingScan pending current).Nodup := by
  induction current generalizing pending with
  | nil => by_cases hp : pending.isEmpty <;> simp [replicaPairingScan,hp]
  | cons x xs ih =>
    have hsort := List.pairwise_cons.mp hcur
    have hx : x ∉ pending := fun h => lt_irrefl _ (hprev x h _ List.mem_cons_self)
    have hprev' : ∀ a ∈ x :: pending, ∀ b ∈ xs, a < b := by
      intro a ha b hb
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hsort.1 _ hb
      · exact hprev a ha b (List.mem_cons_of_mem _ hb)
    have hN₀ := ih (x :: pending) (List.nodup_cons.mpr ⟨hx,hN⟩) hsort.2 hprev'
    let tail (j : Fin pending.length) :=
      (replicaPairingScan (pending.eraseIdx j.val) xs).map fun p => (pending.get j,x) :: p
    have hN₁ : (List.ofFn tail).flatten.Nodup := by
      refine List.nodup_flatten.mpr ⟨?_,?_⟩
      · intro w hw
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
        apply List.Nodup.map (fun _ _ h => List.cons_injective h)
        refine ih _ (hN.sublist (List.eraseIdx_sublist _ _)) hsort.2 ?_
        exact fun a ha b hb => hprev a ((List.eraseIdx_sublist _ _).subset ha) b (List.mem_cons_of_mem _ hb)
      · rw [List.ofFn_eq_map,List.pairwise_map]
        apply (List.nodup_finRange pending.length).imp
        intro i j hij
        apply List.disjoint_left.mpr
        intro p hi hj
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
        obtain ⟨b,_,h⟩ := List.mem_map.mp hj
        have he : pending.get j = pending.get i := congrArg Prod.fst (List.cons.inj h).1
        exact hij (Fin.ext (hN.getElem_inj_iff.mp he).symm)
    rw [replicaPairingScan,List.nodup_iff_pairwise_ne,List.pairwise_append]
    refine ⟨hN₀,hN₁,?_⟩
    intro p hp q hq he
    subst q
    obtain ⟨_,hs,hq⟩ := List.mem_flatten.mp hq
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hs
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hq
    have hh := replica_pairing_scan_sound _ _ hsort.2 hprev' _ hp
    exact lt_irrefl _ (hsort.1 _ (hh.closing _ List.mem_cons_self))

private theorem pair_slot_sorted {α : Type*} [LinearOrder α] (slot : α × α → α)
    (hslot : ∀ e : α × α, slot e ∈ [e.1,e.2]) (p : List (α × α)) (hp : (replicaScanEndpoints p).Nodup) :
    (p.mergeSort (fun e f => slot e ≤ slot f)).Pairwise (fun e f => slot e < slot f) := by
  let ordered := p.mergeSort (fun e f => slot e ≤ slot f)
  have hP : ordered.Perm p := List.mergeSort_perm _ _
  have hn : (replicaScanEndpoints ordered).Nodup := (hP.flatMap_right _).nodup_iff.mpr hp
  have hd := (List.nodup_flatMap.mp hn).2
  have hne : ordered.Pairwise (fun a b => slot a ≠ slot b) := by
    apply hd.imp
    intro a b h he
    exact List.disjoint_left.mp h (hslot a) (he.symm ▸ hslot b)
  have hle : ordered.Pairwise (fun a b => slot a ≤ slot b) := by
    have h := List.pairwise_mergeSort
      (le := fun (e f : α × α) => decide (slot e ≤ slot f))
      (fun _ _ _ a b => decide_eq_true (le_trans (of_decide_eq_true a) (of_decide_eq_true b)))
      (fun a b => by rcases le_total (slot a) (slot b) with h | h <;> simp [h]) p
    simpa only [List.pairwise_iff_getElem,decide_eq_true_eq] using h
  exact (List.pairwise_and_iff.mpr ⟨hle,hne⟩).imp fun h => lt_of_le_of_ne h.1 h.2

/-- Opening-order and closing-order enumeration of the same pair
partitions are in bijection. Sorting changes only the pair order. -/
def replicaPairingScanEquiv {α : Type*} [LinearOrder α] (l : List α) (hl : l.Pairwise (· < ·)) :
    {p // p ∈ replicaPairings l} ≃ {p // p ∈ replicaPairingScan [] l} := by
  let orientL (p : List (α × α)) := p.mergeSort (fun e f => e.1 ≤ f.1)
  let orientR (p : List (α × α)) := p.mergeSort (fun e f => e.2 ≤ f.2)
  have hL (p : List (α × α)) : (orientL p).Perm p := List.mergeSort_perm _ _
  have hR (p : List (α × α)) : (orientR p).Perm p := List.mergeSort_perm _ _
  have hlN : l.Nodup := hl.imp (fun h => ne_of_lt h)
  let toClosing : {p // p ∈ replicaPairings l} → {p // p ∈ replicaPairingScan [] l} := fun p => ⟨orientR p.val, by
    have hp := replica_pairing_perm _ _ p.property
    have hpair := replica_pairings_ordered _ hl _ p.property
    have he := ((hR p.val).flatMap_right _).trans hp
    refine replica_pairing_scan_complete [] _ hl _ ⟨he,?_,?_,?_⟩
    · exact fun f hf => hpair.1 _ ((hR _).mem_iff.mp hf)
    · intro f hf
      exact he.mem_iff.mp (List.mem_flatMap.mpr ⟨f,hf,by simp⟩)
    · exact pair_slot_sorted Prod.snd (fun e => by simp) _ (hp.nodup_iff.mpr hlN)⟩
  let toOpening : {p // p ∈ replicaPairingScan [] l} → {p // p ∈ replicaPairings l} := fun p => ⟨orientL p.val, by
    have hp := replica_pairing_scan_sound [] l hl (by simp) _ p.property
    have he := ((hL p.val).flatMap_right _).trans hp.endpoints
    refine replica_pairings_complete_ordered _ hl _ he ?_ ?_
    · exact fun f hf => hp.oriented _ ((hL _).mem_iff.mp hf)
    · exact pair_slot_sorted Prod.fst (fun e => by simp) _ (hp.endpoints.nodup_iff.mpr hlN)⟩
  refine ⟨toClosing,toOpening,?_,?_⟩
  · intro p
    apply Subtype.ext
    have h : (orientL (orientR p.val)).Perm p.val := (hL _).trans (hR _)
    have hp := replica_pairing_perm _ _ p.property
    have hn : (replicaScanEndpoints (orientR p.val)).Nodup :=
      (((hR p.val).flatMap_right _).trans hp).nodup_iff.mpr hlN
    exact h.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim)
      (pair_slot_sorted Prod.fst (fun e => by simp) _ hn)
      (replica_pairings_ordered _ hl _ p.property).2
  · intro p
    apply Subtype.ext
    have h : (orientR (orientL p.val)).Perm p.val := (hR _).trans (hL _)
    have hp := replica_pairing_scan_sound [] l hl (by simp) _ p.property
    have hn : (replicaScanEndpoints (orientL p.val)).Nodup :=
      (((hL p.val).flatMap_right _).trans hp.endpoints).nodup_iff.mpr hlN
    exact h.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim)
      (pair_slot_sorted Prod.snd (fun e => by simp) _ hn) hp.ordered

theorem replica_pairing_scan_equiv_perm {α : Type*} [LinearOrder α] (l : List α)
    (hl : l.Pairwise (· < ·)) (p : {p // p ∈ replicaPairings l}) :
    (replicaPairingScanEquiv l hl p).val.Perm p.val := List.mergeSort_perm _ _

#print axioms replica_pairing_scan_sound
#print axioms replica_pairing_scan_complete
#print axioms replica_pairing_scan_nodup
#print axioms replicaPairingScanEquiv

end SixBirdsBH.Replica
