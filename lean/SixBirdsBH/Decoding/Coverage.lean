import SixBirdsBH.Decoding.Language

namespace SixBirdsBH.Decoding
open scoped BigOperators

theorem oneGate_card : Fintype.card OneGate=7 := by decide

theorem oneExactCodes_card (d : ℕ) : (oneExactCodes d).card=7^d := by
  induction d with
  | zero => simp [oneExactCodes]
  | succ d ih =>
    have hd : (↑(Finset.univ : Finset OneGate) : Set OneGate).PairwiseDisjoint
        (fun g => (oneExactCodes d).image (g::·)) := by
      intro g _ h _ hne
      apply Finset.disjoint_left.mpr
      intro w hwg hwh
      obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hwg
      obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hwh
      exact hne (List.cons.inj (hu.trans hv.symm)).1
    have hc (g : OneGate) : ((oneExactCodes d).image (g::·)).card=(oneExactCodes d).card :=
      Finset.card_image_of_injective _ (by intro u v h; exact (List.cons.inj h).2)
    rw [oneExactCodes,Finset.card_biUnion hd]
    simp [hc,ih,oneGate_card,pow_succ,Nat.mul_comm]

theorem oneBoundedCodes_card (d : ℕ) :
    (oneBoundedCodes d).card=∑ k∈Finset.range (d+1),7^k := by
  have hd : (↑(Finset.range (d+1)) : Set ℕ).PairwiseDisjoint oneExactCodes := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro w hwi hwj
    exact hne (((mem_oneExactCodes w i).mp hwi).symm.trans ((mem_oneExactCodes w j).mp hwj))
  rw [oneBoundedCodes,Finset.card_biUnion hd]
  simp only [oneExactCodes_card]

theorem bounded_zero_codes : oneBoundedCodes 0={[]} := by
  simp [oneBoundedCodes,oneExactCodes]

theorem bounded_three_card : (oneBoundedCodes 3).card=400 := by
  rw [oneBoundedCodes_card]
  norm_num [Finset.sum_range_succ]

end SixBirdsBH.Decoding
