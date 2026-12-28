import SixBirdsBH.Replica.PhysicalGaussianPairing
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort

/-! Ordered endpoint characterization of the actual positional Wick
enumerator. This allows reindexing at a synchronized cut without changing
pairing multiplicities. -/

namespace SixBirdsBH.Replica

private def pairingEndpointList {α : Type*} (p : List (α × α)) : List α :=
  p.flatMap fun e => [e.1,e.2]

private theorem pair_endpoint_mem {α : Type*} (p : List (α × α)) (e : α × α) (he : e ∈ p) :
    e.1 ∈ pairingEndpointList p ∧ e.2 ∈ pairingEndpointList p :=
  ⟨List.mem_flatMap.mpr ⟨e,he,by simp⟩, List.mem_flatMap.mpr ⟨e,he,by simp⟩⟩

theorem replica_pairings_ordered {α : Type*} [LinearOrder α]
    (l : List α) (hl : l.Pairwise (· < ·)) (p : List (α × α)) (hp : p ∈ replicaPairings l) :
    (∀ e ∈ p, e.1 < e.2) ∧ p.Pairwise (fun a b => a.1 < b.1) := by
  cases he : l with
  | nil =>
    rw [he,replicaPairings] at hp
    cases List.mem_singleton.mp hp
    simp
  | cons a xs =>
    rw [he,replicaPairings] at hp
    obtain ⟨_, hb, hp⟩ := List.mem_flatten.mp hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have hs := List.pairwise_cons.mp (he ▸ hl)
    have htail := replica_pairings_ordered (xs.eraseIdx i.val)
      (hs.2.sublist (List.eraseIdx_sublist _ _)) q hq
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, htail.2⟩⟩
    · intro e hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hs.1 _ (List.get_mem _ _)
      · exact htail.1 _ hm
    · intro e hm
      apply hs.1
      apply (List.eraseIdx_sublist _ _).subset
      exact (replica_pairing_perm _ _ hq).mem_iff.mp (pair_endpoint_mem _ _ hm).1
termination_by l.length
decreasing_by
  rw [he]
  exact Nat.lt_succ_of_le (List.length_eraseIdx_le _ _)

/-- A partition of the ordered positions into disjoint oriented pairs,
sorted by their left endpoint, occurs in the positional enumeration. -/
theorem replica_pairings_complete_ordered {α : Type*} [LinearOrder α]
    (l : List α) (hl : l.Pairwise (· < ·)) (p : List (α × α))
    (hp : (p.flatMap fun e => [e.1,e.2]).Perm l)
    (hor : ∀ e ∈ p, e.1 < e.2) (hord : p.Pairwise (fun a b => a.1 < b.1)) :
    p ∈ replicaPairings l := by
  cases he : p with
  | nil =>
    have hz : l = [] := List.nil_perm.mp (by simpa [he] using hp)
    simp [hz,replicaPairings]
  | cons e q =>
    cases e with
    | mk a b =>
      have hab := hor (a,b) (he ▸ List.mem_cons_self)
      have hperm : (a :: b :: pairingEndpointList q).Perm l := by simpa [he,pairingEndpointList] using hp
      cases hlx : l with
      | nil => simp [hlx] at hperm
      | cons x xs =>
        rw [hlx] at hperm
        have hsort := List.pairwise_cons.mp (hlx ▸ hl)
        have hmin : ∀ z ∈ a :: b :: pairingEndpointList q, a ≤ z := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact le_rfl
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hab.le
          obtain ⟨f,hf,hz⟩ := List.mem_flatMap.mp hz
          have hf₀ := (List.pairwise_cons.mp (he ▸ hord)).1 _ hf
          have hf₁ := hor f (he ▸ List.mem_cons_of_mem _ hf)
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
          rcases hz with rfl | rfl
          · exact hf₀.le
          · exact (hf₀.trans hf₁).le
        have hax : a = x := le_antisymm (hmin x (hperm.mem_iff.mpr List.mem_cons_self)) (by
          rcases List.mem_cons.mp (hperm.mem_iff.mp List.mem_cons_self) with h | h
          · exact h.symm.le
          · exact (hsort.1 _ h).le)
        subst x
        have htail : (b :: pairingEndpointList q).Perm xs := (List.perm_cons _).mp hperm
        obtain ⟨i,hi⟩ := List.mem_iff_get.mp (htail.mem_iff.mp List.mem_cons_self)
        have hp' : (pairingEndpointList q).Perm (xs.eraseIdx i.val) := by
          apply (List.perm_cons b).mp
          exact htail.trans (hi ▸ (List.getElem_cons_eraseIdx_perm i.isLt).symm)
        have hq := replica_pairings_complete_ordered (xs.eraseIdx i.val)
          (hsort.2.sublist (List.eraseIdx_sublist _ _)) q hp'
          (fun f hf => hor f (he ▸ List.mem_cons_of_mem _ hf)) (List.pairwise_cons.mp (he ▸ hord)).2
        rw [replicaPairings]
        apply List.mem_flatten.mpr
        exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_map.mpr ⟨q,hq,by rw [hi]⟩⟩
termination_by l.length
decreasing_by
  rw [hlx]
  exact Nat.lt_succ_of_le (List.length_eraseIdx_le _ _)

theorem replica_pairings_nodup {α : Type*} (l : List α) (hl : l.Nodup) :
    (replicaPairings l).Nodup := by
  cases he : l with
  | nil => simp [replicaPairings]
  | cons a xs =>
    have hxs : xs.Nodup := (List.nodup_cons.mp (he ▸ hl)).2
    rw [replicaPairings, List.nodup_flatten]
    constructor
    · intro v hv
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      exact (replica_pairings_nodup (xs.eraseIdx i.val)
        (hxs.sublist (List.eraseIdx_sublist _ _))).map (fun _ _ h => List.cons_injective h)
    · rw [List.ofFn_eq_map,List.pairwise_map]
      apply (List.nodup_finRange xs.length).imp
      intro i j hij
      apply List.disjoint_left.mpr
      intro v hi hj
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
      obtain ⟨q,hq,heq⟩ := List.mem_map.mp hj
      have hget : xs.get j = xs.get i := congrArg Prod.snd (List.cons.inj heq).1
      exact hij (Fin.ext ((hxs.getElem_inj_iff).mp hget).symm)
termination_by l.length
decreasing_by
  rw [he]
  exact Nat.lt_succ_of_le (List.length_eraseIdx_le _ _)

private theorem pair_first_nodup {α : Type*} (p : List (α × α)) (h : (pairingEndpointList p).Nodup) :
    (p.map Prod.fst).Nodup := by
  induction p with
  | nil => simp
  | cons e p ih =>
    change (e.1 :: e.2 :: pairingEndpointList p).Nodup at h
    rw [List.nodup_cons] at h
    refine List.nodup_cons.mpr ⟨?_,ih (List.nodup_cons.mp h.2).2⟩
    intro hm
    obtain ⟨e',he',heq⟩ := List.mem_map.mp hm
    exact h.1 (List.mem_cons_of_mem _ (heq ▸ (pair_endpoint_mem _ _ he').1))

def replicaColourPositions {α : Type*} {c : ℕ} (C : α → Fin c) (l : List α) (i : Fin c) :=
  l.filter fun a => C a == i

private theorem partition_positions {α : Type*} {c : ℕ} (C : α → Fin c) (l : List α) (hl : l.Nodup) :
    ((List.finRange c).flatMap (replicaColourPositions C l)).Perm l := by
  have hD : ((List.finRange c).flatMap (replicaColourPositions C l)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun i _ => hl.filter _,?_⟩
    apply (List.nodup_finRange c).imp
    intro i j hij
    apply List.disjoint_left.mpr
    intro a hi hj
    simp only [replicaColourPositions,List.mem_filter,beq_iff_eq] at hi hj
    exact hij (hi.2.symm.trans hj.2)
  apply (List.perm_ext_iff_of_nodup hD hl).mpr
  intro a
  simp only [List.mem_flatMap,replicaColourPositions,List.mem_finRange,true_and,List.mem_filter,beq_iff_eq]
  exact ⟨fun ⟨_,h,_⟩ => h, fun h => ⟨C a,h,rfl⟩⟩

private theorem restrict_endpoints {α : Type*} {c : ℕ} (C : α → Fin c) (i : Fin c)
    (p : List (α × α)) (h : ∀ e ∈ p, C e.1 = C e.2) :
    pairingEndpointList (p.filter fun e => C e.1 == i) =
      replicaColourPositions C (pairingEndpointList p) i := by
  induction p with
  | nil => simp [pairingEndpointList,replicaColourPositions]
  | cons e p ih =>
    have he := h e List.mem_cons_self
    have ht := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    by_cases h₁ : C e.1 = i
    · have h₂ : C e.2 = i := he.symm.trans h₁
      simpa [List.filter_cons,h₁,h₂,pairingEndpointList,replicaColourPositions] using ht
    · have h₂ : C e.2 ≠ i := fun h₂ => h₁ (he.trans h₂)
      simpa [List.filter_cons,h₁,h₂,pairingEndpointList,replicaColourPositions] using ht

/-- Restriction to a colour class is a bijection of the actual Wick
pairings satisfying every same-colour constraint. The inverse merges
the restricted pairings in the original endpoint order. -/
noncomputable def replicaColourPairingEquiv {α : Type*} [LinearOrder α] {c : ℕ}
    (C : α → Fin c) (l : List α) (hl : l.Pairwise (· < ·)) :
    {p // p ∈ replicaPairings l ∧ ∀ e ∈ p, C e.1 = C e.2} ≃
      ((i : Fin c) → {p // p ∈ replicaPairings (replicaColourPositions C l i)}) := by
  classical
  let restrict : {p // p ∈ replicaPairings l ∧ ∀ e ∈ p, C e.1 = C e.2} →
      ((i : Fin c) → {p // p ∈ replicaPairings (replicaColourPositions C l i)}) := fun p i =>
    ⟨p.val.filter (fun e => C e.1 == i), by
      have h := replica_pairings_ordered l hl p.val p.property.1
      refine replica_pairings_complete_ordered _ (hl.filter _) _ ?_
        (fun e he => h.1 e (List.mem_filter.mp he).1) (h.2.filter _)
      change (pairingEndpointList (p.val.filter fun e => C e.1 == i)).Perm (replicaColourPositions C l i)
      rw [restrict_endpoints C i p.val p.property.2]
      exact (replica_pairing_perm _ _ p.property.1).filter _⟩
  apply Equiv.ofBijective restrict
  have hlN : l.Nodup := hl.imp (fun h => ne_of_lt h)
  constructor
  · intro p q h
    apply Subtype.ext
    have hp := replica_pairings_ordered l hl p.val p.property.1
    have hq := replica_pairings_ordered l hl q.val q.property.1
    have hperm : p.val.Perm q.val := by
      refine (List.perm_ext_iff_of_nodup (hp.2.imp fun h => fun he => (ne_of_lt h) (congrArg Prod.fst he))
        (hq.2.imp fun h => fun he => (ne_of_lt h) (congrArg Prod.fst he))).mpr ?_
      intro e
      have he := congrArg Subtype.val (congrFun h (C e.1))
      change (p.val.filter fun f => C f.1 == C e.1) = (q.val.filter fun f => C f.1 == C e.1) at he
      have hm := List.Perm.mem_iff (a := e) (List.Perm.of_eq he)
      simpa using hm
    exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim) hp.2 hq.2
  · intro f
    let p : List (α × α) := (List.finRange c).flatMap fun i => (f i).val
    let q := p.mergeSort fun (e e' : α × α) => e.1 ≤ e'.1
    have hqp : q.Perm p := List.mergeSort_perm _ _
    have fibres (i : Fin c) (e : α × α) (he : e ∈ (f i).val) : C e.1 = i ∧ C e.2 = i := by
      have hp := replica_pairing_perm _ _ (f i).property
      have hEnds := pair_endpoint_mem _ _ he
      have h₁ := List.mem_filter.mp (hp.mem_iff.mp hEnds.1)
      have h₂ := List.mem_filter.mp (hp.mem_iff.mp hEnds.2)
      exact ⟨beq_iff_eq.mp h₁.2,beq_iff_eq.mp h₂.2⟩
    have hEnds : (pairingEndpointList q).Perm l := by
      refine (hqp.flatMap_right _).trans ?_
      change (((List.finRange c).flatMap fun i => (f i).val).flatMap
        fun e => [e.1,e.2]).Perm l
      rw [List.flatMap_assoc]
      exact (List.Perm.flatMap_left _ (fun i _ => replica_pairing_perm _ _ (f i).property)).trans
        (partition_positions C l hlN)
    have hqN := pair_first_nodup q (hEnds.nodup_iff.mpr hlN)
    have hqle : q.Pairwise (fun e e' => e.1 ≤ e'.1) := by
      have hh := List.pairwise_mergeSort
        (le := fun (e e' : α × α) => decide (e.1 ≤ e'.1))
        (fun _ _ _ a b => decide_eq_true (le_trans (of_decide_eq_true a) (of_decide_eq_true b)))
        (fun a b => by rcases le_total a.1 b.1 with h | h <;> simp [h]) p
      simpa only [List.pairwise_iff_getElem,decide_eq_true_eq] using hh
    have hqord : q.Pairwise (fun e e' => e.1 < e'.1) := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hqN
      exact (List.pairwise_and_iff.mpr ⟨hqle,hqN⟩).imp fun h => lt_of_le_of_ne h.1 h.2
    have horient : ∀ e ∈ q, e.1 < e.2 := by
      intro e he
      obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp (hqp.mem_iff.mp he)
      exact (replica_pairings_ordered _ (hl.filter _) _ (f i).property).1 _ hi
    let g : {p // p ∈ replicaPairings l ∧ ∀ e ∈ p, C e.1 = C e.2} := ⟨q,
      replica_pairings_complete_ordered _ hl _ hEnds horient hqord, by
        intro e he
        obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp (hqp.mem_iff.mp he)
        exact (fibres i e hi).1.trans (fibres i e hi).2.symm⟩
    refine ⟨g,?_⟩
    funext i
    apply Subtype.ext
    change (q.filter fun e => C e.1 == i) = (f i).val
    have hFilt := hqord.filter (fun e => C e.1 == i)
    have hOrd := (replica_pairings_ordered _ (hl.filter _) _ (f i).property).2
    have hperm : (q.filter fun e => C e.1 == i).Perm (f i).val := by
      refine (List.perm_ext_iff_of_nodup (hFilt.imp fun h => fun he => (ne_of_lt h) (congrArg Prod.fst he))
        (hOrd.imp fun h => fun he => (ne_of_lt h) (congrArg Prod.fst he))).mpr ?_
      intro e
      constructor
      · intro he
        obtain ⟨e_mem,hcolour⟩ := List.mem_filter.mp he
        obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp (hqp.mem_iff.mp e_mem)
        have hji := (fibres j e hj).1.symm.trans (beq_iff_eq.mp hcolour)
        exact hji ▸ hj
      · intro he
        exact List.mem_filter.mpr ⟨hqp.mem_iff.mpr (List.mem_flatMap.mpr ⟨i,by simp,he⟩),
          beq_iff_eq.mpr (fibres i e he).1⟩
    exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim) hFilt hOrd

#print axioms replica_pairings_ordered
#print axioms replica_pairings_complete_ordered
#print axioms replica_pairings_nodup
#print axioms replicaColourPairingEquiv

@[simp] theorem replica_colour_pairing_apply {α : Type*} [LinearOrder α] {c : ℕ}
    (C : α → Fin c) (l : List α) (hl : l.Pairwise (· < ·))
    (p : {p // p ∈ replicaPairings l ∧ ∀ e ∈ p, C e.1 = C e.2}) (i : Fin c) :
    (replicaColourPairingEquiv C l hl p i).val = (p.val.filter fun e => C e.1 == i) := rfl

end SixBirdsBH.Replica
