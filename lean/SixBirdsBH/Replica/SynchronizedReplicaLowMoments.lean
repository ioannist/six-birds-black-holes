import SixBirdsBH.Replica.SynchronizedReplicaTrace

/-! Exact low-order marginals of the same synchronized trace. -/
noncomputable section
open Finset
open scoped BigOperators

namespace SixBirdsBH.Replica

private theorem second_pairings_list :
    replicaPairings (List.finRange 2) = [[(0,1)]] := by
  change replicaPairings ([0,1] : List (Fin 2)) = _
  simp [replicaPairings,List.ofFn_succ]

private theorem fourth_pairings_list :
    replicaPairings (List.finRange 4) = [[(0,1),(2,3)],[(0,2),(1,3)],[(0,3),(1,2)]] := by
  change replicaPairings ([0,1,2,3] : List (Fin 4)) = _
  simp [replicaPairings,List.ofFn_succ]

private abbrev secondPair : SynchronizedPairing 2 := ⟨[(0,1)],by simp [second_pairings_list]⟩
private abbrev separatedPairs : SynchronizedPairing 4 := ⟨[(0,1),(2,3)],by simp [fourth_pairings_list]⟩
private abbrev crossedPairs : SynchronizedPairing 4 := ⟨[(0,2),(1,3)],by simp [fourth_pairings_list]⟩
private abbrev nestedPairs : SynchronizedPairing 4 := ⟨[(0,3),(1,2)],by simp [fourth_pairings_list]⟩

private theorem second_pairings :
    (replicaPairings (List.finRange 2)).attach = [secondPair] := by
  apply List.map_injective_iff.mpr Subtype.val_injective
  simpa only [List.attach_map_subtype_val,List.map_cons,List.map_nil] using second_pairings_list

private theorem fourth_pairings :
    (replicaPairings (List.finRange 4)).attach = [separatedPairs,crossedPairs,nestedPairs] := by
  apply List.map_injective_iff.mpr Subtype.val_injective
  simpa only [List.attach_map_subtype_val,List.map_cons,List.map_nil] using fourth_pairings_list

private theorem synchronized_pair_at_spec {k : ℕ} (p : SynchronizedPairing k)
    (w : Fin k → Fin p.val.length)
    (h₀ : ∀ i, w (p.val.get i).1 = i) (h₁ : ∀ i, w (p.val.get i).2 = i) :
    synchronizedPairAt p = w := by
  let e := replicaPairingEndpoints p.val p.property
  funext j
  cases h : e.symm j with
  | mk i b =>
    have hj : e (i,b) = j := by rw [← h,Equiv.apply_symm_apply]
    change replicaPairingEndpoints p.val p.property (i,b) = j at hj
    rw [← hj,synchronized_pair_at_endpoint]
    cases b
    · rw [replica_pairing_endpoints_false,h₀]
    · rw [replica_pairing_endpoints_true,h₁]

private theorem separated_pairs_word :
    List.ofFn (synchronizedPairAt separatedPairs) = [0,0,1,1] := by
  rw [synchronized_pair_at_spec separatedPairs ![0,0,1,1]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)]
  decide

private theorem crossed_pairs_word :
    List.ofFn (synchronizedPairAt crossedPairs) = [0,1,0,1] := by
  rw [synchronized_pair_at_spec crossedPairs ![0,1,0,1]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)]
  decide

private theorem nested_pairs_word :
    List.ofFn (synchronizedPairAt nestedPairs) = [0,1,1,0] := by
  rw [synchronized_pair_at_spec nestedPairs ![0,1,1,0]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)]
  decide

theorem synchronized_trace_second {c : ℕ} (Q : Fin c → Fin c → ℝ) (a : Fin c) :
    synchronizedTrace Q ((FreeAlgebra.ι ℝ a)^2) = 1 := by
  have hw := synchronized_trace_word Q [a,a]
  have hw' : synchronizedPolynomialWord [a,a] = (FreeAlgebra.ι ℝ a)^2 := by
    simp [synchronizedPolynomialWord,pow_two]
  rw [← hw',hw]
  unfold synchronizedMixedMoment
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
  rw [second_pairings]
  have hm : synchronizedPairMatches secondPair ([a,a] : List (Fin c)).get := by
    rw [synchronized_pair_matches_iff]
    intro i
    fin_cases i
    rfl
  have hc : synchronizedCrossings (List.ofFn (synchronizedPairAt secondPair)) = ∅ := by
    letI : Subsingleton (Fin secondPair.val.length) := by change Subsingleton (Fin 1); infer_instance
    ext x
    have h : x.1 = x.2 := Subsingleton.elim _ _
    simp [synchronizedCrossings,h]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hm,if_true]
  rw [hc,Finset.prod_empty,add_zero]

theorem synchronized_trace_fourth {c : ℕ} (Q : Fin c → Fin c → ℝ) (a : Fin c) :
    synchronizedTrace Q ((FreeAlgebra.ι ℝ a)^4) = 2+Q a a := by
  have hw := synchronized_trace_word Q [a,a,a,a]
  have hw' : synchronizedPolynomialWord [a,a,a,a] = (FreeAlgebra.ι ℝ a)^4 := by
    simp [synchronizedPolynomialWord,pow_succ,mul_assoc]
  rw [← hw',hw]
  unfold synchronizedMixedMoment
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
  rw [fourth_pairings]
  have hm (p : SynchronizedPairing 4) : synchronizedPairMatches p ([a,a,a,a] : List (Fin c)).get := by
    have hget (i : Fin 4) : ([a,a,a,a] : List (Fin c)).get i = a := by fin_cases i <;> rfl
    intro j
    rw [synchronizedPairColour,hget,hget]
  have h₀ : synchronizedCrossings ([0,0,1,1] : List (Fin 2)) = ∅ := by decide
  have h₁ : synchronizedCrossings ([0,1,0,1] : List (Fin 2)) = {(0,1)} := by decide
  have h₂ : synchronizedCrossings ([0,1,1,0] : List (Fin 2)) = ∅ := by decide
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hm,if_true]
  rw [separated_pairs_word,crossed_pairs_word,nested_pairs_word,h₀,h₁,h₂,prod_empty,prod_singleton,
    prod_empty]
  have hleft : synchronizedPairColour crossedPairs ([a,a,a,a] : List (Fin c)).get 0 = a := by rfl
  have hright : synchronizedPairColour crossedPairs ([a,a,a,a] : List (Fin c)).get 1 = a := by rfl
  rw [hleft,hright]
  ring

#print axioms synchronized_trace_second
#print axioms synchronized_trace_fourth

end SixBirdsBH.Replica
