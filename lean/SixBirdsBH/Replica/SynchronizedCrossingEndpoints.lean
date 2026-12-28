import SixBirdsBH.Replica.SynchronizedReplicaMoments
import SixBirdsBH.Replica.SynchronizedPairingOrder

/-! Endpoint order characterizes the crossing weights of the same
synchronized trace that comes from the signed spin construction. -/

namespace SixBirdsBH.Replica

theorem replica_finRange_pairwise_lt (k : ℕ) : (List.finRange k).Pairwise (· < ·) := by
  change (List.ofFn (id : Fin k → Fin k)).Pairwise (· < ·)
  exact List.pairwise_ofFn.mpr (fun _ _ h => h)

/-- Restricting the ordered word to two chords tests their strict
geometric alternation. In particular this test is unaffected by
discarding all other-colour endpoints. -/
theorem synchronized_crossing_iff_endpoints {k : ℕ} (p : SynchronizedPairing k)
    (i j : Fin p.val.length) :
    (i,j) ∈ synchronizedCrossings (List.ofFn (synchronizedPairAt p)) ↔
      i < j ∧ (p.val.get i).1 < (p.val.get j).1 ∧
        (p.val.get j).1 < (p.val.get i).2 ∧ (p.val.get i).2 < (p.val.get j).2 := by
  simp only [synchronizedCrossings,Finset.mem_filter,Finset.mem_univ,true_and]
  apply and_congr_right
  intro hij
  let e := replicaPairingEndpoints p.val p.property
  let a := e (i,false)
  let b := e (i,true)
  let c := e (j,false)
  let d := e (j,true)
  have ho := replica_pairings_ordered _ (replica_finRange_pairwise_lt k) p.val p.property
  have hab : a < b := ho.1 _ (List.get_mem _ _)
  have hcd : c < d := ho.1 _ (List.get_mem _ _)
  have hac : a < c := (List.pairwise_iff_getElem.mp ho.2) i.val j.val i.isLt j.isLt hij
  have hbc : b ≠ c := e.injective.ne (by simp)
  have hbd : b ≠ d := e.injective.ne (by simp [hij.ne])
  have had := hac.trans hcd
  have hAt (j : Fin p.val.length) (b : Bool) : synchronizedPairAt p (e (j,b)) = j :=
    synchronized_pair_at_endpoint p j b
  have he (z : Fin k) (j : Fin p.val.length) :
      synchronizedPairAt p z = j ↔ z = e (j,false) ∨ z = e (j,true) := by
    constructor
    · intro h
      cases ht : e.symm z with
      | mk x b =>
        have hx : x = j := by
          change (e.symm z).1 = j at h
          simpa only [ht] using h
        have hz : z = e (j,b) := by rw [← hx,← ht,e.apply_symm_apply]
        cases b
        · exact Or.inl hz
        · exact Or.inr hz
    · rintro (rfl | rfl) <;> exact hAt _ _
  let pos := (List.finRange k).filter (fun z => decide (synchronizedPairAt p z = i ∨ synchronizedPairAt p z = j))
  have hp : pos.Perm [a,b,c,d] := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange k).filter _) ?_).mpr ?_
    · simp [hab.ne,hbc,hbd,hac.ne,had.ne,hcd.ne]
    · intro z
      simp [he,a,b,c,d,or_assoc]
  have hSort (xs : List (Fin k)) (hp' : xs.Perm [a,b,c,d]) (hs' : xs.Pairwise (· < ·)) :
      pos = xs :=
    (hp.trans hp'.symm).eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim)
      ((replica_finRange_pairwise_lt k).filter _) hs'
  change (((List.ofFn (synchronizedPairAt p)).filter fun z => decide (z = i ∨ z = j)) = [i,j,i,j] ∨
    ((List.ofFn (synchronizedPairAt p)).filter fun z => decide (z = i ∨ z = j)) = [j,i,j,i]) ↔
    a < c ∧ c < b ∧ b < d
  have hw : ((List.ofFn (synchronizedPairAt p)).filter fun z => decide (z = i ∨ z = j)) =
      pos.map (synchronizedPairAt p) := by
    rw [List.ofFn_eq_map,List.filter_map]
    rfl
  rw [hw]
  rcases lt_or_gt_of_ne hbc with h | h
  · have hs : pos = [a,b,c,d] := hSort _ (List.Perm.refl _) (by
      simp [List.pairwise_cons,hab,hac,had,h,h.trans hcd,hcd])
    rw [hs]
    simp [hAt,a,b,c,d,hij.ne,not_lt_of_ge h.le]
  · rcases lt_or_gt_of_ne hbd with h' | h'
    · have hp' : [a,c,b,d].Perm [a,b,c,d] := (List.Perm.swap b c [d]).cons a
      have hs : pos = [a,c,b,d] := hSort _ hp' (by
        simp [List.pairwise_cons,hac,hab,had,h,hcd,h'])
      rw [hs]
      simp [hAt,a,b,c,d,hac,h,h']
    · have hp' : [a,c,d,b].Perm [a,b,c,d] :=
        ((List.Perm.swap b d []).cons c).cons a |>.trans ((List.Perm.swap b c [d]).cons a)
      have hs : pos = [a,c,d,b] := hSort _ hp' (by
        simp [List.pairwise_cons,hac,had,hab,hcd,h,h'])
      rw [hs]
      simp [hAt,a,b,c,d,hij.ne,Ne.symm hij.ne,not_lt_of_ge h'.le]

/-- The two pairs cross with the first pair opening first. -/
def replicaOrientedCrossing {α : Type*} [LT α] (e f : α × α) : Prop :=
  e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2

instance {α : Type*} [LinearOrder α] (e f : α × α) : Decidable (replicaOrientedCrossing e f) := by
  unfold replicaOrientedCrossing
  infer_instance

/-- The two-fold product counts one factor per crossing, using only
the endpoints of the paired positions. -/
theorem synchronized_crossing_product_endpoints {k c : ℕ} (p : SynchronizedPairing k)
    (Q : Fin c → Fin c → ℝ) (C : Fin k → Fin c) :
    (∏ x ∈ synchronizedCrossings (List.ofFn (synchronizedPairAt p)),
      Q (synchronizedPairColour p C x.1) (synchronizedPairColour p C x.2)) =
    ∏ e ∈ p.val.toFinset, ∏ f ∈ p.val.toFinset,
      if replicaOrientedCrossing e f then Q (C e.1) (C f.1) else 1 := by
  classical
  let g (i : Fin p.val.length) := p.val.get i
  let w (e f : Fin k × Fin k) := if replicaOrientedCrossing e f then Q (C e.1) (C f.1) else 1
  have ho := (replica_pairings_ordered _ (replica_finRange_pairwise_lt k) _ p.property).2
  have hn : p.val.Nodup := ho.imp (fun h eq => (ne_of_lt h) (congrArg Prod.fst eq))
  have hg : Function.Injective g := fun _ _ h => Fin.ext (hn.getElem_inj_iff.mp h)
  have he : Finset.univ.image g = p.val.toFinset := by
    ext e
    simp only [Finset.mem_image,Finset.mem_univ,true_and,List.mem_toFinset]
    exact List.mem_iff_get.symm
  have hor (i j : Fin p.val.length) : replicaOrientedCrossing (g i) (g j) → i < j := by
    intro hc
    rcases lt_trichotomy i j with hij | hij | hij
    · exact hij
    · subst j
      exact (lt_irrefl _ hc.1).elim
    · exact (lt_asymm hc.1 ((List.pairwise_iff_getElem.mp ho) j.val i.val j.isLt i.isLt hij)).elim
  have hc : synchronizedCrossings (List.ofFn (synchronizedPairAt p)) =
      Finset.univ.filter (fun x => replicaOrientedCrossing (g x.1) (g x.2)) := by
    ext x
    rcases x with ⟨i,j⟩
    simp only [synchronized_crossing_iff_endpoints,Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_iff_right_of_imp (hor i j)
  rw [hc,Finset.prod_filter,← Finset.univ_product_univ,Finset.prod_product]
  simp only [synchronizedPairColour,replica_pairing_endpoints_false]
  change (∏ i : Fin p.val.length, ∏ j : Fin p.val.length, w (g i) (g j)) =
    ∏ e ∈ p.val.toFinset, ∏ f ∈ p.val.toFinset, w e f
  rw [← he, Finset.prod_image (fun _ _ _ _ h => hg h)]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_image (fun _ _ _ _ h => hg h)]

#print axioms synchronized_crossing_iff_endpoints
#print axioms synchronized_crossing_product_endpoints

end SixBirdsBH.Replica
